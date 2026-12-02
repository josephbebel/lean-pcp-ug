import UniqueGames.ConstantRegime.CompressedQary.Core.InnerFrontier

/-!
# UniqueGames.ConstantRegime.CompressedQary.Core.AcceptedEdgeList

Accepted-edge list-cover transfer for the compressed `q`-ary Route B frontier.

The soundness transfer assumes that accepted compressed edges are covered, up to a bounded
uncovered mass, by a bounded list of folded global long-code proof families. A separate sampler
domination assumption bounds sampled acceptance by long-code verifier acceptance. These
hypotheses give a compressed-value bound and a compressed UG gap output.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Weighted average over the edges of a finite `Games.Unique.UG`, normalized by total edge mass. -/
def ugWeightedEdgeAvg
    {V Label E : Type*} [Fintype E]
    (G : Games.Unique.UG V Label E) (f : E → ℝ) : ℝ :=
  (∑ e : E, (G.w e : ℝ) * f e) / (G.tot : ℝ)

/-- Real-valued satisfaction indicator for one UG edge. -/
def ugSatIndicator
    {V Label E : Type*} [DecidableEq Label]
    (G : Games.Unique.UG V Label E) (ℓ : V → Label) (e : E) : ℝ :=
  if G.sat ℓ e then 1 else 0

lemma ugSatIndicator_nonneg
    {V Label E : Type*} [DecidableEq Label]
    (G : Games.Unique.UG V Label E) (ℓ : V → Label) (e : E) :
    0 ≤ ugSatIndicator G ℓ e := by
  unfold ugSatIndicator
  split <;> norm_num

lemma ugSatWeight_coe_eq_sum_weight_mul_satIndicator
    {V Label E : Type*} [Fintype V] [Fintype E] [DecidableEq Label]
    (G : Games.Unique.UG V Label E) (ℓ : V → Label) :
    (G.satWeight ℓ : ℝ) =
      ∑ e : E, (G.w e : ℝ) * ugSatIndicator G ℓ e := by
  classical
  unfold Games.Unique.UG.satWeight ugSatIndicator
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases hsat : G.sat ℓ e
  · simp [hsat]
  · simp [hsat]

lemma ugWeightedEdgeAvg_satIndicator_eq_val
    {V Label E : Type*} [Fintype V] [Fintype E] [DecidableEq Label]
    (G : Games.Unique.UG V Label E) (ℓ : V → Label)
    (hpos : 0 < (G.tot : ℝ)) :
    ugWeightedEdgeAvg G (ugSatIndicator G ℓ) = G.val ℓ := by
  rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := G) (ℓ := ℓ) hpos]
  rw [ugWeightedEdgeAvg, ugSatWeight_coe_eq_sum_weight_mul_satIndicator]

lemma ugWeightedEdgeAvg_mono
    {V Label E : Type*} [Fintype E]
    (G : Games.Unique.UG V Label E) {f g : E → ℝ}
    (hpos : 0 < (G.tot : ℝ))
    (hle : ∀ e, f e ≤ g e) :
    ugWeightedEdgeAvg G f ≤ ugWeightedEdgeAvg G g := by
  unfold ugWeightedEdgeAvg
  have hsum :
      ∑ e : E, (G.w e : ℝ) * f e ≤ ∑ e : E, (G.w e : ℝ) * g e := by
    refine Finset.sum_le_sum ?_
    intro e _
    exact mul_le_mul_of_nonneg_left (hle e) (NNReal.coe_nonneg (G.w e))
  exact div_le_div_of_nonneg_right hsum (le_of_lt hpos)

lemma ugWeightedEdgeAvg_add
    {V Label E : Type*} [Fintype E]
    (G : Games.Unique.UG V Label E) (f g : E → ℝ) :
    ugWeightedEdgeAvg G (fun e => f e + g e) =
      ugWeightedEdgeAvg G f + ugWeightedEdgeAvg G g := by
  unfold ugWeightedEdgeAvg
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  ring

lemma ugWeightedEdgeAvg_finsetSum
    {V Label E ι : Type*} [Fintype E]
    (G : Games.Unique.UG V Label E) (s : Finset ι) (f : ι → E → ℝ) :
    ugWeightedEdgeAvg G (fun e => s.sum (fun i => f i e)) =
      s.sum (fun i => ugWeightedEdgeAvg G (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [ugWeightedEdgeAvg]
  | insert i s his ih =>
      rw [Finset.sum_insert his]
      rw [← ih]
      rw [← ugWeightedEdgeAvg_add]
      refine congrArg (ugWeightedEdgeAvg G) ?_
      funext e
      simp [Finset.sum_insert his]

/--
Accepted-edge list-cover data for a compressed `q`-ary gadget.

The fields `lcLeftVertex`, `lcRightVertex`, `lcLeftQuery`, and `lcRightQuery` identify the
underlying long-code verifier edge sampled by each compressed edge.  `listCover` explains the
accepted compressed edge set by a bounded list of folded global proofs, and `samplerDomination`
compares the compressed edge sampler with the expanded long-code verifier sampler.
-/
structure LongCodeCompressedQaryAcceptedEdgeListTransfer
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D)
    (q : ℕ) [NeZero q] (ρ : ℚ)
    (L : ℕ) (α σ : ℝ) where
  Vc : Type
  Ec : Type
  Labelc : Type
  fintypeVc : Fintype Vc
  fintypeEc : Fintype Ec
  fintypeLabelc : Fintype Labelc
  decidableEqLabelc : DecidableEq Labelc
  game : Games.Unique.UG Vc Labelc Ec
  gameTotPos : 0 < (letI : Fintype Ec := fintypeEc; (game.tot : ℝ))
  lcLeftVertex : Ec → G.V
  lcRightVertex : Ec → G.V
  lcLeftQuery : Ec → LongCodePoint q (n + 1)
  lcRightQuery : Ec → LongCodePoint q (n + 1)
  honest :
    ∀ labU : G.U → Fin (n + 1), ∀ labV : G.V → Fin (n + 1),
      longCodeOuterValue G labU labV = 1 →
        ∃ ℓ : Vc → Labelc,
          letI : Fintype Vc := fintypeVc
          letI : Fintype Ec := fintypeEc
          letI : DecidableEq Labelc := decidableEqLabelc
          1 - α < game.val ℓ
  listCover :
    ∀ ℓ : Vc → Labelc,
      ∃ Fs : Fin L → LongCodeProofFamily (q := q) G,
        (∀ r v, LongCodeFolded (q := q) (R := n + 1) (Fs r v)) ∧
        (letI : Fintype Ec := fintypeEc
         letI : DecidableEq Labelc := decidableEqLabelc
         ugWeightedEdgeAvg game
            (fun e =>
              if game.sat ℓ e ∧
                  ∀ r : Fin L,
                    ¬ (Fs r (lcLeftVertex e) (lcLeftQuery e) =
                      Fs r (lcRightVertex e) (lcRightQuery e))
              then 1 else 0)
          ≤ α)
  samplerDomination :
    ∀ F : LongCodeProofFamily (q := q) G,
      (∀ v, LongCodeFolded (q := q) (R := n + 1) (F v)) →
        (letI : Fintype Ec := fintypeEc
         ugWeightedEdgeAvg game
            (fun e =>
              if F (lcLeftVertex e) (lcLeftQuery e) =
                  F (lcRightVertex e) (lcRightQuery e)
              then 1 else 0)
          ≤ longCodeVerifierAcceptance (q := q) G (ρ : ℝ) F + σ)
  cardinalityBound : ℕ
  vertexCardBound : Fintype.card Vc ≤ cardinalityBound
  labelCardBound : Fintype.card Labelc ≤ cardinalityBound
  edgeCardBound : Fintype.card Ec ≤ cardinalityBound

namespace LongCodeCompressedQaryAcceptedEdgeListTransfer

variable {n D : ℕ} [NeZero D]
variable {G : LongCodeOuter (n + 1) D}
variable {q : ℕ} [NeZero q] {ρ : ℚ}
variable {L : ℕ} {α σ : ℝ}

def lcAccepts
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (F : LongCodeProofFamily (q := q) G) (e : T.Ec) : Prop :=
  F (T.lcLeftVertex e) (T.lcLeftQuery e) =
    F (T.lcRightVertex e) (T.lcRightQuery e)

/-- `lcAccepts` is a `def`-wrapped equality in `LongCodeValue q = ZMod q`, which has a real
`DecidableEq`; instance resolution cannot see through the wrapper, so register the unfolded
instance explicitly.  Without it `lcAcceptIndicator` silently uses `Classical.propDecidable`. -/
instance lcAcceptsDecidable
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (F : LongCodeProofFamily (q := q) G) (e : T.Ec) :
    Decidable (T.lcAccepts F e) :=
  inferInstanceAs
    (Decidable
      (F (T.lcLeftVertex e) (T.lcLeftQuery e) = F (T.lcRightVertex e) (T.lcRightQuery e)))

def lcAcceptIndicator
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (F : LongCodeProofFamily (q := q) G) (e : T.Ec) : ℝ :=
  if T.lcAccepts F e then 1 else 0

def acceptedUncoveredIndicator
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (ℓ : T.Vc → T.Labelc)
    (Fs : Fin L → LongCodeProofFamily (q := q) G) (e : T.Ec) : ℝ :=
  let : DecidableEq T.Labelc := T.decidableEqLabelc
  if T.game.sat ℓ e ∧ ∀ r : Fin L, ¬ T.lcAccepts (Fs r) e then 1 else 0

def acceptedUncoveredMass
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (ℓ : T.Vc → T.Labelc)
    (Fs : Fin L → LongCodeProofFamily (q := q) G) : ℝ :=
  letI : Fintype T.Ec := T.fintypeEc
  ugWeightedEdgeAvg T.game (T.acceptedUncoveredIndicator ℓ Fs)

def sampledLongCodeAcceptance
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (F : LongCodeProofFamily (q := q) G) : ℝ :=
  letI : Fintype T.Ec := T.fintypeEc
  ugWeightedEdgeAvg T.game (T.lcAcceptIndicator F)

lemma listCover_uncoveredMass_le
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (ℓ : T.Vc → T.Labelc) :
    ∃ Fs : Fin L → LongCodeProofFamily (q := q) G,
      (∀ r v, LongCodeFolded (q := q) (R := n + 1) (Fs r v)) ∧
      T.acceptedUncoveredMass ℓ Fs ≤ α := by
  rcases T.listCover ℓ with ⟨Fs, hfold, hmass⟩
  refine ⟨Fs, hfold, ?_⟩
  let : Fintype T.Ec := T.fintypeEc
  let : DecidableEq T.Labelc := T.decidableEqLabelc
  have heq :
      T.acceptedUncoveredMass ℓ Fs =
        ugWeightedEdgeAvg T.game
          (fun e =>
            if T.game.sat ℓ e ∧
                ∀ r : Fin L,
                  ¬ (Fs r (T.lcLeftVertex e) (T.lcLeftQuery e) =
                    Fs r (T.lcRightVertex e) (T.lcRightQuery e))
            then 1 else 0) := by
    unfold acceptedUncoveredMass acceptedUncoveredIndicator lcAccepts
    apply congrArg
    funext e
    by_cases h :
        T.game.sat ℓ e ∧
          ∀ r : Fin L,
            ¬ (Fs r (T.lcLeftVertex e) (T.lcLeftQuery e) =
              Fs r (T.lcRightVertex e) (T.lcRightQuery e))
    · simp [h]
    · simp [h]
  rw [heq]
  exact hmass

lemma samplerDomination_sampledLongCodeAcceptance_le
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (F : LongCodeProofFamily (q := q) G)
    (hfold : ∀ v, LongCodeFolded (q := q) (R := n + 1) (F v)) :
    T.sampledLongCodeAcceptance F ≤
      longCodeVerifierAcceptance (q := q) G (ρ : ℝ) F + σ := by
  let : Fintype T.Ec := T.fintypeEc
  have heq :
      T.sampledLongCodeAcceptance F =
        ugWeightedEdgeAvg T.game
          (fun e =>
            if F (T.lcLeftVertex e) (T.lcLeftQuery e) =
                F (T.lcRightVertex e) (T.lcRightQuery e)
            then 1 else 0) := by
    unfold sampledLongCodeAcceptance lcAcceptIndicator lcAccepts
    apply congrArg
    funext e
    by_cases h :
        F (T.lcLeftVertex e) (T.lcLeftQuery e) =
          F (T.lcRightVertex e) (T.lcRightQuery e)
    · simp [h]
    · simp [h]
  rw [heq]
  exact T.samplerDomination F hfold

lemma lcAcceptIndicator_nonneg
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (F : LongCodeProofFamily (q := q) G) (e : T.Ec) :
    0 ≤ T.lcAcceptIndicator F e := by
  unfold lcAcceptIndicator
  split <;> norm_num

lemma acceptedUncoveredIndicator_nonneg
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (ℓ : T.Vc → T.Labelc)
    (Fs : Fin L → LongCodeProofFamily (q := q) G) (e : T.Ec) :
    0 ≤ T.acceptedUncoveredIndicator ℓ Fs e := by
  unfold acceptedUncoveredIndicator
  positivity

/--
Pointwise finite indicator cover:
an accepted compressed edge is either uncovered by the whole list, or accepted by at least one
listed long-code proof family.
-/
lemma indicator_sat_le_uncovered_add_sum_lc_accept
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (ℓ : T.Vc → T.Labelc)
    (Fs : Fin L → LongCodeProofFamily (q := q) G) (e : T.Ec) :
    letI : DecidableEq T.Labelc := T.decidableEqLabelc
    ugSatIndicator T.game ℓ e ≤
      T.acceptedUncoveredIndicator ℓ Fs e +
        ∑ r : Fin L, T.lcAcceptIndicator (Fs r) e := by
  classical
  let : DecidableEq T.Labelc := T.decidableEqLabelc
  by_cases hsat : T.game.sat ℓ e
  · by_cases hnone : ∀ r : Fin L, ¬ T.lcAccepts (Fs r) e
    · have hsum_nonneg :
          0 ≤ ∑ r : Fin L, T.lcAcceptIndicator (Fs r) e := by
        exact Finset.sum_nonneg fun r _ => T.lcAcceptIndicator_nonneg (Fs r) e
      simp [ugSatIndicator, acceptedUncoveredIndicator, hsat, hnone, hsum_nonneg]
    · push Not at hnone
      rcases hnone with ⟨r0, hr0⟩
      have hnot_uncovered :
          ¬ (T.game.sat ℓ e ∧ ∀ r : Fin L, ¬ T.lcAccepts (Fs r) e) := by
        intro h
        exact h.2 r0 hr0
      have hone_le_sum :
          1 ≤ ∑ r : Fin L, T.lcAcceptIndicator (Fs r) e := by
        have hterm_nonneg :
            ∀ r ∈ (Finset.univ : Finset (Fin L)),
              0 ≤ T.lcAcceptIndicator (Fs r) e := by
          intro r _
          exact T.lcAcceptIndicator_nonneg (Fs r) e
        have hterm : T.lcAcceptIndicator (Fs r0) e = 1 := by
          simp [lcAcceptIndicator, hr0]
        calc
          (1 : ℝ) = T.lcAcceptIndicator (Fs r0) e := hterm.symm
          _ ≤ ∑ r : Fin L, T.lcAcceptIndicator (Fs r) e :=
            Finset.single_le_sum hterm_nonneg (Finset.mem_univ r0)
      have huncovered_nonneg : 0 ≤ T.acceptedUncoveredIndicator ℓ Fs e :=
        T.acceptedUncoveredIndicator_nonneg ℓ Fs e
      simp [ugSatIndicator, hsat]
      linarith
  · have hsum_nonneg :
        0 ≤ ∑ r : Fin L, T.lcAcceptIndicator (Fs r) e := by
      exact Finset.sum_nonneg fun r _ => T.lcAcceptIndicator_nonneg (Fs r) e
    have huncovered_nonneg : 0 ≤ T.acceptedUncoveredIndicator ℓ Fs e :=
      T.acceptedUncoveredIndicator_nonneg ℓ Fs e
    simp [ugSatIndicator, hsat, add_nonneg huncovered_nonneg hsum_nonneg]

lemma compressed_value_le_uncoveredMass_add_sum_sampledAccept
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (ℓ : T.Vc → T.Labelc)
    (Fs : Fin L → LongCodeProofFamily (q := q) G) :
    letI : Fintype T.Vc := T.fintypeVc
    letI : Fintype T.Ec := T.fintypeEc
    letI : DecidableEq T.Labelc := T.decidableEqLabelc
    T.game.val ℓ ≤
      T.acceptedUncoveredMass ℓ Fs +
        ∑ r : Fin L, T.sampledLongCodeAcceptance (Fs r) := by
  classical
  let : Fintype T.Vc := T.fintypeVc
  let : Fintype T.Ec := T.fintypeEc
  let : DecidableEq T.Labelc := T.decidableEqLabelc
  have hpoint :
      ∀ e : T.Ec,
        ugSatIndicator T.game ℓ e ≤
          T.acceptedUncoveredIndicator ℓ Fs e +
            ∑ r : Fin L, T.lcAcceptIndicator (Fs r) e := by
    intro e
    exact T.indicator_sat_le_uncovered_add_sum_lc_accept ℓ Fs e
  have havg :
      ugWeightedEdgeAvg T.game (ugSatIndicator T.game ℓ) ≤
        ugWeightedEdgeAvg T.game
          (fun e =>
            T.acceptedUncoveredIndicator ℓ Fs e +
              ∑ r : Fin L, T.lcAcceptIndicator (Fs r) e) := by
    exact ugWeightedEdgeAvg_mono T.game T.gameTotPos hpoint
  have hlinear :
      ugWeightedEdgeAvg T.game
          (fun e =>
            T.acceptedUncoveredIndicator ℓ Fs e +
              ∑ r : Fin L, T.lcAcceptIndicator (Fs r) e)
        =
      T.acceptedUncoveredMass ℓ Fs +
        ∑ r : Fin L, T.sampledLongCodeAcceptance (Fs r) := by
    rw [ugWeightedEdgeAvg_add]
    rw [ugWeightedEdgeAvg_finsetSum]
    rfl
  have hval :
      T.game.val ℓ = ugWeightedEdgeAvg T.game (ugSatIndicator T.game ℓ) := by
    exact (ugWeightedEdgeAvg_satIndicator_eq_val T.game ℓ T.gameTotPos).symm
  rw [hval]
  exact le_trans havg (le_of_eq hlinear)

theorem compressed_value_le_alpha_add_L_sigma_add_sum_longCodeAccept
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    (ℓ : T.Vc → T.Labelc) :
    letI : Fintype T.Vc := T.fintypeVc
    letI : Fintype T.Ec := T.fintypeEc
    letI : DecidableEq T.Labelc := T.decidableEqLabelc
    ∃ Fs : Fin L → LongCodeProofFamily (q := q) G,
      (∀ r v, LongCodeFolded (q := q) (R := n + 1) (Fs r v)) ∧
      T.game.val ℓ ≤
        α + (L : ℝ) * σ +
          ∑ r : Fin L, longCodeVerifierAcceptance (q := q) G (ρ : ℝ) (Fs r) := by
  classical
  let : Fintype T.Vc := T.fintypeVc
  let : Fintype T.Ec := T.fintypeEc
  let : DecidableEq T.Labelc := T.decidableEqLabelc
  rcases T.listCover_uncoveredMass_le ℓ with ⟨Fs, hfold, huncovered⟩
  refine ⟨Fs, hfold, ?_⟩
  have hbase := T.compressed_value_le_uncoveredMass_add_sum_sampledAccept ℓ Fs
  have hsample_sum :
      ∑ r : Fin L, T.sampledLongCodeAcceptance (Fs r) ≤
        ∑ r : Fin L, (longCodeVerifierAcceptance (q := q) G (ρ : ℝ) (Fs r) + σ) := by
    refine Finset.sum_le_sum ?_
    intro r _
    exact T.samplerDomination_sampledLongCodeAcceptance_le (Fs r) (hfold r)
  have hsum_rewrite :
      (∑ r : Fin L, (longCodeVerifierAcceptance (q := q) G (ρ : ℝ) (Fs r) + σ)) =
        (∑ r : Fin L, longCodeVerifierAcceptance (q := q) G (ρ : ℝ) (Fs r)) +
          (L : ℝ) * σ := by
    rw [Finset.sum_add_distrib]
    simp [mul_comm]
  linarith

theorem compressed_qary_small_delta_soundness_of_acceptedEdgeListTransfer
    {ε δ α σ : ℝ}
    [Nonempty G.U] [DecidableEq G.U]
    (hδ : 0 < δ)
    (L : ℕ) (hL : 0 < L)
    (params : LongCodeRealChainUGInnerParameters ε (δ / (2 * (L : ℝ))))
    (T :
      letI : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
      LongCodeCompressedQaryAcceptedEdgeListTransfer G (params.q : ℕ) params.ρ L α σ)
    (hbudget : α + (L : ℝ) * σ ≤ δ / 2)
    (houter :
      ∀ ν : ℝ, 0 < ν →
        ∀ labU : G.U → Fin (n + 1), ∀ labV : G.V → Fin (n + 1),
          longCodeOuterValue G labU labV < ν) :
    letI : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
    ∀ ℓ : T.Vc → T.Labelc,
      letI : Fintype T.Vc := T.fintypeVc
      letI : Fintype T.Ec := T.fintypeEc
      letI : DecidableEq T.Labelc := T.decidableEqLabelc
      T.game.val ℓ ≤ δ := by
  classical
  let : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
  intro ℓ
  let : Fintype T.Vc := T.fintypeVc
  let : Fintype T.Ec := T.fintypeEc
  let : DecidableEq T.Labelc := T.decidableEqLabelc
  have hden_pos : 0 < (2 : ℝ) * (L : ℝ) := by
    positivity
  have hδLC : 0 < δ / (2 * (L : ℝ)) := div_pos hδ hden_pos
  rcases longCodeVerifierAcceptance_soundness_of_realChainWolff_withParameters
      (G := G) hδLC params with
    ⟨ν, hν_pos, hLCsound⟩
  rcases T.compressed_value_le_alpha_add_L_sigma_add_sum_longCodeAccept ℓ with
    ⟨Fs, hfold, htransfer⟩
  have hLC_each :
      ∀ r : Fin L,
        longCodeVerifierAcceptance (q := (params.q : ℕ)) G (params.ρ : ℝ) (Fs r)
          ≤ δ / (2 * (L : ℝ)) := by
    intro r
    exact hLCsound (houter ν hν_pos) (Fs r) (hfold r)
  have hsum_le :
      (∑ r : Fin L,
          longCodeVerifierAcceptance (q := (params.q : ℕ)) G (params.ρ : ℝ) (Fs r))
        ≤
      ∑ _r : Fin L, δ / (2 * (L : ℝ)) := by
    exact Finset.sum_le_sum fun r _ => hLC_each r
  have hsum_const :
      (∑ _r : Fin L, δ / (2 * (L : ℝ))) = δ / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul]
    have hL_ne : (L : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt hL
    field_simp [hL_ne]
  linarith

/-- Package an accepted-edge list-transfer instance as a generic compressed UG output. -/
def toCompressedOutput
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    {p : Prop} {εOut δOut : ℝ}
    (hα_complete : α ≤ εOut)
    (hpToOuter :
      p →
        ∃ labU : G.U → Fin (n + 1), ∃ labV : G.V → Fin (n + 1),
          longCodeOuterValue G labU labV = 1)
    (hsound :
      ¬ p →
        ∀ ℓ : T.Vc → T.Labelc,
          letI : Fintype T.Vc := T.fintypeVc
          letI : Fintype T.Ec := T.fintypeEc
          letI : DecidableEq T.Labelc := T.decidableEqLabelc
          T.game.val ℓ ≤ δOut) :
    LongCodeCompressedUGGapOutput p εOut δOut where
  V := T.Vc
  Label := T.Labelc
  E := T.Ec
  fintypeV := T.fintypeVc
  fintypeLabel := T.fintypeLabelc
  fintypeE := T.fintypeEc
  game := T.game
  completeness := by
    intro hp
    rcases hpToOuter hp with ⟨labU, labV, hval⟩
    rcases T.honest labU labV hval with ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    exact lt_of_le_of_lt (sub_le_sub_left hα_complete 1) hℓ
  soundness := by
    intro hno ℓ
    let : Fintype T.Vc := T.fintypeVc
    let : Fintype T.Ec := T.fintypeEc
    let : DecidableEq T.Labelc := T.decidableEqLabelc
    exact hsound hno ℓ

theorem toCompressedOutput_sizeBounds
    (T : LongCodeCompressedQaryAcceptedEdgeListTransfer G q ρ L α σ)
    {p : Prop} {εOut δOut : ℝ}
    (hα_complete : α ≤ εOut)
    (hpToOuter :
      p →
        ∃ labU : G.U → Fin (n + 1), ∃ labV : G.V → Fin (n + 1),
          longCodeOuterValue G labU labV = 1)
    (hsound :
      ¬ p →
        ∀ ℓ : T.Vc → T.Labelc,
          letI : Fintype T.Vc := T.fintypeVc
          letI : Fintype T.Ec := T.fintypeEc
          letI : DecidableEq T.Labelc := T.decidableEqLabelc
          T.game.val ℓ ≤ δOut) :
    LongCodeCompressedUGGapOutputSizeBounds
      (T.toCompressedOutput hα_complete hpToOuter hsound) T.cardinalityBound := by
  constructor
  · exact T.vertexCardBound
  · exact T.labelCardBound
  · exact T.edgeCardBound

end LongCodeCompressedQaryAcceptedEdgeListTransfer

end

end UniqueGames.ConstantRegime
