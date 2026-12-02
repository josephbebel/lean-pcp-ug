import Games.FeigeKilian.McKayWormald.Lemma35.CapacityNonemptiness
import Games.FeigeKilian.McKayWormald.Lemma35.WFixedResidualCorrection

/-!
# McKay--Wormald: the `W(R)` anchor ratio

This file proves equation (2) in the proof of Lemma 3.5 of McKay--Wormald (*Asymptotic
enumeration by degree sequence of graphs with degrees `o(n^(1/2))`*): for distinct
`w₀, w ∈ W(R)` with nonempty fibres, the ratio of the fibres over `R + vw₀` and `R + vw` is
`p(w₀) / p(w) · (1 + δ)` with `|δ| ≤ 80 Γ / M`, where `p` is the residual-port weight. The
fixed-residual factorization is kept with its signed errors, and only the positive common
factor `p(v)` is cancelled.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For distinct `w₀, w ∈ W(R)`, adding the edge `vw` does not make `v` adjacent to `w₀`, and
vice versa. -/
theorem mckayWormaldLemma35_W_ordered_cross_nonadjacent
    {n : ℕ} (R : SimpleGraph (Fin n)) (v w₀ w : Fin n)
    (hneq : w₀ ≠ w)
    (hw₀ : w₀ ≠ v ∧ ¬ R.Adj v w₀)
    (hw : w ≠ v ∧ ¬ R.Adj v w) :
    (¬ (R ⊔ SimpleGraph.edge v w).Adj v w₀) ∧
      ¬ (R ⊔ SimpleGraph.edge v w₀).Adj v w := by
  constructor
  · intro h
    rw [SimpleGraph.sup_adj] at h
    rcases h with hR | hE
    · exact hw₀.2 hR
    · rcases (SimpleGraph.edge_adj v w v w₀).mp hE |>.1 with hE | hE
      · exact hneq hE.2
      · exact hw.1 hE.1.symm
  · intro h
    rw [SimpleGraph.sup_adj] at h
    rcases h with hR | hE
    · exact hw.2 hR
    · rcases (SimpleGraph.edge_adj v w₀ v w).mp hE |>.1 with hE | hE
      · exact hneq hE.2.symm
      · exact hw₀.1 hE.1.symm

/-- If the fibres over `R + vw₀` and `R + vw` are nonempty, then `v`, `w₀` and `w` each have at
least two residual ports. -/
theorem mckayWormaldLemma35_W_ordered_capacity_lower
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v w₀ w : Fin n}
    {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hw₀ : w₀ ≠ v ∧ ¬ R.1.Adj v w₀)
    (hw : w ≠ v ∧ ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hidouble₀ : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card)
    (hidouble : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hfiber₀ : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀)))
    (hfiber : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w))) :
    2 ≤ d - 2 * R.1.degree v ∧
      2 ≤ d - 2 * R.1.degree w₀ ∧
        2 ≤ d - 2 * R.1.degree w := by
  have hidouble₀' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w₀).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble₀
  have hidouble' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble
  have hports₀ := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (Ne.symm hw₀.1) hw₀.2 hiell hidouble₀' hit hfiber₀
  have hports := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (Ne.symm hw.1) hw.2 hiell hidouble' hit hfiber
  have hqv : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hports.1
  have hqw₀ : 2 ≤ d - 2 * R.1.degree w₀ := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hports₀.2
  have hqw : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hports.2
  exact ⟨hqv, hqw₀, hqw⟩

/-- Adding one non-edge to a residual graph gives a graph with `delta = i.2.1.1` edges, for each of
the two edges `ab`, `xx'` and for both decidability instances in use. -/
theorem mckayWormaldLemma35_W_double_edge_counts
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n}
    {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (a b x x' : Fin n)
    (hab : b ≠ a ∧ ¬ R.1.Adj a b)
    (hxx : x' ≠ x ∧ ¬ R.1.Adj x x') :
    ((i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge a b).edgeFinset.card) ∧
      ((i.2.1.1 : ℕ) =
        (R.1 ⊔ SimpleGraph.edge x x').edgeFinset.card) ∧
        ((i.2.1.1 : ℕ) =
          (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge a b)
            (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge a b)
              Sym2.instFintype
              (fun u z => propDecidable
                ((R.1 ⊔ SimpleGraph.edge a b).Adj u z)))).card) ∧
          ((i.2.1.1 : ℕ) =
            (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge x x')
              (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge x x')
                Sym2.instFintype
                (fun a b => propDecidable
                  ((R.1 ⊔ SimpleGraph.edge x x').Adj a b)))).card) := by
  have hcard₀ : (R.1 ⊔ SimpleGraph.edge a b).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hab.2 (Ne.symm hab.1)
  have hcard : (R.1 ⊔ SimpleGraph.edge x x').edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hxx.2 (Ne.symm hxx.1)
  have hidouble₀ : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge a b).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge a b).edgeFinset.card := hcard₀.symm
  have hidouble : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge x x').edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge x x').edgeFinset.card := hcard.symm
  have hidouble₀' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge a b)
            (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge a b)
              Sym2.instFintype
              (fun u z => propDecidable ((R.1 ⊔ SimpleGraph.edge a b).Adj u z)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble₀
  have hidouble' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge x x')
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge x x')
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge x x').Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble
  exact ⟨hidouble₀, hidouble, hidouble₀', hidouble'⟩

/-- Under the mass side conditions and `g_max² ≤ Γ`, both optional one-edge main terms lie in
`[0, Γ / M]`. -/
theorem mckayWormaldLemma35_W_optional_mainTerm_bounds_raw
    {n d M : ℕ} {v w x x' : Fin n}
    (R : SimpleGraph (Fin n))
    (hvwlt : v < w) (hxxlt : x < x')
    (hD1 : ¬ (R ⊔ SimpleGraph.edge x x').Adj v w)
    (hD2 : ¬ (R ⊔ SimpleGraph.edge v w).Adj x x')
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hmassOptional₀ :
      2 * (2 * (R ⊔ SimpleGraph.edge x x').edgeFinset.card +
        mckayWormaldLemma35_W_commonGamma d R v w x x' +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable
              ((SimpleGraph.edge v w).Adj a b)))).card) ≤ M)
    (hmassOptional :
      2 * (2 * (R ⊔ SimpleGraph.edge v w).edgeFinset.card +
        mckayWormaldLemma35_W_commonGamma d R v w x x' +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable
              ((SimpleGraph.edge x x').Adj a b)))).card) ≤ M)
    (hGammaBound :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤
        mckayWormaldLemma35_W_commonGamma d R v w x x') :
    0 ≤ mckayWormaldLemma35_W_optionalB0 d R v w x x' ∧
      mckayWormaldLemma35_W_optionalB0 d R v w x x' ≤
        (mckayWormaldLemma35_W_commonGamma d R v w x x' : ℝ) / M ∧
      0 ≤ mckayWormaldLemma35_W_optionalB d R v w x x' ∧
        mckayWormaldLemma35_W_optionalB d R v w x x' ≤
          (mckayWormaldLemma35_W_commonGamma d R v w x x' : ℝ) / M := by
  have hmassOptional₀' :
      2 * (2 *
          (@SimpleGraph.edgeFinset (Fin n) (R ⊔ SimpleGraph.edge x x')
            (@SimpleGraph.fintypeEdgeSet (Fin n) (R ⊔ SimpleGraph.edge x x')
              Sym2.instFintype
              (fun a b => propDecidable
                ((R ⊔ SimpleGraph.edge x x').Adj a b)))).card +
        mckayWormaldLemma35_W_commonGamma d R v w x x' +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))).card) ≤ M := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hmassOptional₀
  have hmassOptional' :
      2 * (2 *
          (@SimpleGraph.edgeFinset (Fin n) (R ⊔ SimpleGraph.edge v w)
            (@SimpleGraph.fintypeEdgeSet (Fin n) (R ⊔ SimpleGraph.edge v w)
              Sym2.instFintype
              (fun a b => propDecidable
                ((R ⊔ SimpleGraph.edge v w).Adj a b)))).card +
        mckayWormaldLemma35_W_commonGamma d R v w x x' +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card) ≤ M := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hmassOptional
  have hbounds :=
    mckayWormaldLemma35_fixedResidual_optionalMainTerm_nonneg_le
      (n := n) (d := d) (M := M)
      (Gamma₁ := mckayWormaldLemma35_W_commonGamma d R v w x x')
      (Gamma₂ := mckayWormaldLemma35_W_commonGamma d R v w x x')
      (R ⊔ SimpleGraph.edge x x') (R ⊔ SimpleGraph.edge v w)
      x x' v w hxxlt (ne_of_lt hvwlt) hD1 hD2 hM hport
      hmassOptional₀' hmassOptional' hGammaBound hGammaBound
  simpa [mckayWormaldLemma35_W_optionalB0, mckayWormaldLemma35_W_optionalB] using hbounds

/-- Equation (2) of Lemma 3.5 for edges `ab` and `xx'` with `a < b`, `x < x'`: the ratio of the
fibres over `R + xx'` and `R + ab` is `p(x)p(x') / (p(a)p(b)) · (1 + δ)` with
`|δ| ≤ 80 Γ / M`. -/
theorem mckayWormaldLemma35_W_fixedResidual_anchor_ratio_ordered_pairs
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n}
    {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (a b x x' : Fin n)
    (hab : a < b) (hxx : x < x')
    (hRab : ¬ R.1.Adj a b) (hRxx : ¬ R.1.Adj x x')
    (hDtarget : ¬ (R.1 ⊔ SimpleGraph.edge a b).Adj x x')
    (hDanchor : ¬ (R.1 ⊔ SimpleGraph.edge x x').Adj a b)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber1 : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge a b)))
    (hfiber2 : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge x x')))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hqa : 2 ≤ d - 2 * R.1.degree a)
    (hqb : 2 ≤ d - 2 * R.1.degree b)
    (hmass :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 a b x x' + 3) ≤ M)
    (hsmall :
      16 * mckayWormaldLemma35_W_commonGamma d R.1 a b x x' ≤ M) :
    ∃ δ : ℝ,
      mckayWormaldLemma35_W_fiberCard i
          (R.1 ⊔ SimpleGraph.edge x x') /
        mckayWormaldLemma35_W_fiberCard i
          (R.1 ⊔ SimpleGraph.edge a b) =
        (mckayWormaldLemma35_W_weight d R.1 x *
            mckayWormaldLemma35_W_weight d R.1 x') /
          (mckayWormaldLemma35_W_weight d R.1 a *
            mckayWormaldLemma35_W_weight d R.1 b) * (1 + δ) ∧
        |δ| ≤
          80 * (mckayWormaldLemma35_W_commonGamma d R.1 a b x x' : ℝ) / M := by
  let N₀ : ℝ := Fintype.card
    (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge x x'))
  let N : ℝ := Fintype.card
    (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge a b))
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let Gamma := mckayWormaldLemma35_W_commonGamma d R.1 a b x x'
  change ∃ δ : ℝ,
    N₀ / N = (p x * p x') / (p a * p b) * (1 + δ) ∧
      |δ| ≤ 80 * (Gamma : ℝ) / M
  have hab' : b ≠ a ∧ ¬ R.1.Adj a b :=
    ⟨Ne.symm (ne_of_lt hab), hRab⟩
  have hxx' : x' ≠ x ∧ ¬ R.1.Adj x x' :=
    ⟨Ne.symm (ne_of_lt hxx), hRxx⟩
  obtain ⟨hidouble1, hidouble2, hidouble1', hidouble2'⟩ :=
    mckayWormaldLemma35_W_double_edge_counts R a b x x' hab' hxx'
  have hpa : 0 < p a := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree a)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree a)))
  have hpb : 0 < p b := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree b)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree b)))
  have hpab : 0 < p a * p b := mul_pos hpa hpb
  have hscale : 2 * R.1.edgeFinset.card + 2 ≤ M := by
    have hGammaNat := Nat.zero_le Gamma
    omega
  have hmain := mckayWormaldLemma35_doubleProfile_mainTerm_endpoint_product
    (d := d) R.1 a b x x' hab (ne_of_lt hxx) hRab hRxx
  have hAtarget := mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity
    R.1 a b hab hRab hqa hqb hport hscale
  have hmassBounds :=
    mckayWormaldLemma35_W_fixedResidual_optionalMass_bounds_ordered
      R.1 a b x x' hab hxx hRab hRxx hmass
  dsimp only at hmassBounds
  obtain ⟨hmassOptional₀, hmassOptional, hGammaBound⟩ := hmassBounds
  obtain ⟨hB₀, hB₀le, hB, hBle⟩ :=
    mckayWormaldLemma35_W_optional_mainTerm_bounds_raw
      R.1 hab hxx hDanchor hDtarget hM hport
      hmassOptional₀ hmassOptional hGammaBound
  have hmassRaw :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge a b))
          (fun _ : Fin n => d) + 3) ≤ M := by
    simpa [mckayWormaldLemma35_W_commonGamma] using hmass
  have hsmallRaw :
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge a b))
          (fun _ : Fin n => d) ≤ M := by
    simpa [mckayWormaldLemma35_W_commonGamma] using hsmall
  obtain ⟨e₁, e₂, f₁, f₂, hfactor, he₁, he₂, hf₁, hf₂, hcorr⟩ :=
    mckayWormaldLemma35_fixedResidual_signedCorrection_bound_of_mass
      i R.1 a b x x' hab hxx hRab hRxx hDtarget hDanchor hiell hidouble1
      hidouble2 hit hfiber1 hfiber2 hM hport hg hmassRaw hsmallRaw
  let c₀ : ℝ := (1 + e₁) *
      (1 +
        mckayWormaldLemma35_W_optionalB0 d R.1 a b x x' * (1 + f₁))
  let c : ℝ := (1 + e₂) *
      (1 +
        mckayWormaldLemma35_W_optionalB d R.1 a b x x' * (1 + f₂))
  let δ : ℝ := c₀ / c - 1
  have hc : 0 < c := by
    dsimp [c]
    exact mckayWormaldLemma35_signedCorrectionFactor_pos
      hM hsmall he₂ hf₂ hB
  have hrel :
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph R.1)
          (mckayWormaldDoubleEdgeMultigraph a b) (fun _ : Fin n => d) *
          (p x * p x') =
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph R.1)
          (mckayWormaldDoubleEdgeMultigraph x x') (fun _ : Fin n => d) *
          (p a * p b) := by
    simpa [p] using hmain
  refine ⟨δ, ?_, ?_⟩
  · dsimp [δ]
    refine mckayWormaldLemma35_signedCorrection_ratio ?_ hrel hAtarget hpab hc
    dsimp only [N₀, N, c₀, c]
    unfold mckayWormaldLemma35_W_optionalB0 mckayWormaldLemma35_W_optionalB
    simpa only [mul_assoc] using hfactor
  · dsimp only [δ, c₀, c, Gamma]
    exact hcorr

/-- Equation (2) of Lemma 3.5: for distinct `w₀, w ∈ W(R)` with nonempty fibres, the ratio of the
fibres over `R + vw₀` and `R + vw` is `p(w₀) / p(w) · (1 + δ)` with `|δ| ≤ 80 Γ / M`. -/
theorem mckayWormaldLemma35_W_fixedResidual_anchor_ratio
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n}
    {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ w : Fin n)
    (hneq : w₀ ≠ w)
    (hw₀ : w₀ ∈ mckayWormaldLemma35W R)
    (hw : w ∈ mckayWormaldLemma35W R)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber₀ : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀)))
    (hfiber : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hmass :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ + 3) ≤ M)
    (hsmall :
      16 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ ≤ M) :
    ∃ δ : ℝ,
      mckayWormaldLemma35_W_fiberCard i
          (R.1 ⊔ SimpleGraph.edge v w₀) /
        mckayWormaldLemma35_W_fiberCard i
          (R.1 ⊔ SimpleGraph.edge v w) =
        mckayWormaldLemma35_W_weight d R.1 w₀ /
          mckayWormaldLemma35_W_weight d R.1 w * (1 + δ) ∧
        |δ| ≤
          80 * (mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ : ℝ) / M := by
  let N₀ : ℝ := Fintype.card
    (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀))
  let N : ℝ := Fintype.card
    (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w))
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let Gamma := mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀
  change ∃ δ : ℝ,
    N₀ / N = p w₀ / p w * (1 + δ) ∧
      |δ| ≤ 80 * (Gamma : ℝ) / M
  have hw₀' : w₀ ≠ v ∧ ¬ R.1.Adj v w₀ :=
    (Finset.mem_filter.mp hw₀).2
  have hw' : w ≠ v ∧ ¬ R.1.Adj v w :=
    (Finset.mem_filter.mp hw).2
  obtain ⟨hidouble₀, hidouble, _, _⟩ :=
    mckayWormaldLemma35_W_double_edge_counts R v w₀ v w hw₀' hw'
  obtain ⟨hDtarget, hDanchor⟩ := mckayWormaldLemma35_W_ordered_cross_nonadjacent
    R.1 v w₀ w hneq hw₀' hw'
  obtain ⟨hqv, hqw₀, hqw⟩ := mckayWormaldLemma35_W_ordered_capacity_lower
    R hw₀' hw' hiell hit hidouble₀ hidouble hfiber₀ hfiber
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw₀ : 0 < p w₀ := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w₀)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w₀)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hRvw₀ : ¬ R.1.Adj v w₀ := hw₀'.2
  have hRw₀v : ¬ R.1.Adj w₀ v := by
    intro h
    exact hRvw₀ ((R.1.adj_comm w₀ v).mp h)
  have hRvw : ¬ R.1.Adj v w := hw'.2
  have hRwv : ¬ R.1.Adj w v := by
    intro h
    exact hRvw ((R.1.adj_comm w v).mp h)
  have htargetGraph :
      R.1 ⊔ SimpleGraph.edge w v = R.1 ⊔ SimpleGraph.edge v w := by
    rw [SimpleGraph.edge_comm w v]
  have hanchorGraph :
      R.1 ⊔ SimpleGraph.edge w₀ v = R.1 ⊔ SimpleGraph.edge v w₀ := by
    rw [SimpleGraph.edge_comm w₀ v]
  have hDtargetSwap : ¬ (R.1 ⊔ SimpleGraph.edge v w).Adj w₀ v := by
    intro h
    exact hDtarget ((R.1 ⊔ SimpleGraph.edge v w).adj_comm w₀ v |>.mp h)
  have hDanchorSwap : ¬ (R.1 ⊔ SimpleGraph.edge v w₀).Adj w v := by
    intro h
    exact hDanchor ((R.1 ⊔ SimpleGraph.edge v w₀).adj_comm w v |>.mp h)
  have hfiberTargetSwap : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge w v)) := by
    simpa only [htargetGraph] using hfiber
  have hfiberAnchorSwap : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge w₀ v)) := by
    simpa only [hanchorGraph] using hfiber₀
  have hGammaTargetSwap :
      mckayWormaldLemma35_W_commonGamma d R.1 w v v w₀ =
        mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ := by
    unfold mckayWormaldLemma35_W_commonGamma
    rw [SimpleGraph.edge_comm w v]
  have hGammaAnchorSwap :
      mckayWormaldLemma35_W_commonGamma d R.1 v w w₀ v =
        mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ := by
    unfold mckayWormaldLemma35_W_commonGamma
    rw [SimpleGraph.edge_comm w₀ v]
  have hGammaBothSwap :
      mckayWormaldLemma35_W_commonGamma d R.1 w v w₀ v =
        mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ := by
    unfold mckayWormaldLemma35_W_commonGamma
    rw [SimpleGraph.edge_comm w₀ v, SimpleGraph.edge_comm w v]
  have hmassTargetSwap :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 w v v w₀ + 3) ≤ M := by
    rw [hGammaTargetSwap]
    exact hmass
  have hsmallTargetSwap :
      16 * mckayWormaldLemma35_W_commonGamma d R.1 w v v w₀ ≤ M := by
    rw [hGammaTargetSwap]
    exact hsmall
  have hmassAnchorSwap :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 v w w₀ v + 3) ≤ M := by
    rw [hGammaAnchorSwap]
    exact hmass
  have hsmallAnchorSwap :
      16 * mckayWormaldLemma35_W_commonGamma d R.1 v w w₀ v ≤ M := by
    rw [hGammaAnchorSwap]
    exact hsmall
  have hmassBothSwap :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 w v w₀ v + 3) ≤ M := by
    rw [hGammaBothSwap]
    exact hmass
  have hsmallBothSwap :
      16 * mckayWormaldLemma35_W_commonGamma d R.1 w v w₀ v ≤ M := by
    rw [hGammaBothSwap]
    exact hsmall
  have hvw₀_or : v < w₀ ∨ w₀ < v := lt_or_gt_of_ne (Ne.symm hw₀'.1)
  have hvw_or : v < w ∨ w < v := lt_or_gt_of_ne (Ne.symm hw'.1)
  rcases hvw₀_or with hvw₀lt | hw₀vlt
  · rcases hvw_or with hvwlt | hwvlt
    · obtain ⟨δ, hEq, hδ⟩ :=
        mckayWormaldLemma35_W_fixedResidual_anchor_ratio_ordered_pairs
          (R := R) (a := v) (b := w) (x := v) (x' := w₀)
          hvwlt hvw₀lt hRvw hRvw₀ hDtarget hDanchor hiell hit hfiber hfiber₀
          hM hport hg hqv hqw hmass hsmall
      refine ⟨δ, ?_, ?_⟩
      · calc
          N₀ / N = (p v * p w₀) / (p v * p w) * (1 + δ) := by
            simpa only [N₀, N, p, mckayWormaldLemma35_W_fiberCard,
              mckayWormaldLemma35_W_weight] using hEq
          _ = p w₀ / p w * (1 + δ) := by
            field_simp [ne_of_gt hpv, ne_of_gt hpw]
      · simpa only [Gamma] using hδ
    · obtain ⟨δ, hEq, hδ⟩ :=
        mckayWormaldLemma35_W_fixedResidual_anchor_ratio_ordered_pairs
          (R := R) (a := w) (b := v) (x := v) (x' := w₀)
          hwvlt hvw₀lt hRwv hRvw₀
          (by
            rw [htargetGraph]
            exact hDtarget)
          hDanchorSwap hiell hit hfiberTargetSwap hfiber₀ hM hport hg hqw hqv
          hmassTargetSwap hsmallTargetSwap
      refine ⟨δ, ?_, ?_⟩
      · calc
          N₀ / N = (p v * p w₀) / (p w * p v) * (1 + δ) := by
            simpa only [N₀, N, p, htargetGraph, mckayWormaldLemma35_W_fiberCard,
              mckayWormaldLemma35_W_weight] using hEq
          _ = p w₀ / p w * (1 + δ) := by
            field_simp [ne_of_gt hpv, ne_of_gt hpw]
      · simpa only [Gamma, hGammaTargetSwap] using hδ
  · rcases hvw_or with hvwlt | hwvlt
    · obtain ⟨δ, hEq, hδ⟩ :=
        mckayWormaldLemma35_W_fixedResidual_anchor_ratio_ordered_pairs
          (R := R) (a := v) (b := w) (x := w₀) (x' := v)
          hvwlt hw₀vlt hRvw hRw₀v hDtargetSwap
          (by
            rw [hanchorGraph]
            exact hDanchor)
          hiell hit hfiber hfiberAnchorSwap hM hport hg hqv hqw hmassAnchorSwap
          hsmallAnchorSwap
      refine ⟨δ, ?_, ?_⟩
      · calc
          N₀ / N = (p w₀ * p v) / (p v * p w) * (1 + δ) := by
            simpa only [N₀, N, p, hanchorGraph, mckayWormaldLemma35_W_fiberCard,
              mckayWormaldLemma35_W_weight] using hEq
          _ = p w₀ / p w * (1 + δ) := by
            field_simp [ne_of_gt hpv, ne_of_gt hpw]
      · simpa only [Gamma, hGammaAnchorSwap] using hδ
    · obtain ⟨δ, hEq, hδ⟩ :=
        mckayWormaldLemma35_W_fixedResidual_anchor_ratio_ordered_pairs
          (R := R) (a := w) (b := v) (x := w₀) (x' := v)
          hwvlt hw₀vlt hRwv hRw₀v
          (by
            rw [htargetGraph]
            exact hDtargetSwap)
          (by
            rw [hanchorGraph]
            exact hDanchorSwap)
          hiell hit hfiberTargetSwap hfiberAnchorSwap hM hport hg hqw hqv
          hmassBothSwap hsmallBothSwap
      refine ⟨δ, ?_, ?_⟩
      · calc
          N₀ / N = (p w₀ * p v) / (p w * p v) * (1 + δ) := by
            simpa only [N₀, N, p, htargetGraph, hanchorGraph,
              mckayWormaldLemma35_W_fiberCard, mckayWormaldLemma35_W_weight] using hEq
          _ = p w₀ / p w * (1 + δ) := by
            field_simp [ne_of_gt hpv, ne_of_gt hpw]
      · simpa only [Gamma, hGammaBothSwap] using hδ

end
end
end Games.FeigeKilian
