import UniqueGames.ConstantRegime.CompressedQary.Payload.Bundle

/-!
# UniqueGames.ConstantRegime.CompressedQary.Payload.BundleSoundness

Generic soundness transfer for corrected payload-bundle compressed gadgets.

The only compressed-gadget-specific hypothesis is accepted-payload list cover.  The analytic or
base-game soundness remains entirely in the base finite UG `H`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace PayloadBundleUG

variable {V Label E : Type} [Fintype V] [Fintype E] [DecidableEq Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}
variable {L : ℕ} {α δ₀ δ ε₀ ε : ℝ}

/--
Indicator for accepted compressed edges that are not explained by any listed payload labeling.
-/
def acceptedPayloadUncoveredIndicator
    (S : PayloadBundleUG H K)
    (ℓ : S.View → TableLabel Label K)
    (Fs : Fin L → V → Label) (c : S.EdgeC) : ℝ :=
  if S.game.sat ℓ c ∧ ∀ r : Fin L, ¬ S.payloadSat (Fs r) c then 1 else 0

/-- Compressed-edge mass of accepted edges not explained by the payload list. -/
def acceptedPayloadUncoveredMass
    (S : PayloadBundleUG H K)
    (ℓ : S.View → TableLabel Label K)
    (Fs : Fin L → V → Label) : ℝ :=
  letI : Fintype S.EdgeC := S.fintypeEdgeC
  ugEdgeWeightedAvg S.game (S.acceptedPayloadUncoveredIndicator ℓ Fs)

/-- Accepted-payload list cover: every compressed labeling has a bounded list of payload
explanations covering all but `α` accepted compressed-edge mass. -/
def AcceptedPayloadListCover
    (S : PayloadBundleUG H K) (L : ℕ) (α : ℝ) : Prop :=
  ∀ ℓ : S.View → TableLabel Label K,
    ∃ Fs : Fin L → V → Label,
      S.acceptedPayloadUncoveredMass ℓ Fs ≤ α

lemma acceptedPayloadUncoveredIndicator_nonneg
    (S : PayloadBundleUG H K)
    (ℓ : S.View → TableLabel Label K)
    (Fs : Fin L → V → Label) (c : S.EdgeC) :
    0 ≤ S.acceptedPayloadUncoveredIndicator ℓ Fs c := by
  unfold acceptedPayloadUncoveredIndicator
  split <;> norm_num

/--
Pointwise finite indicator cover:
an accepted compressed edge is either uncovered by the whole payload list, or explained by at
least one payload labeling.
-/
lemma indicator_sat_le_uncovered_add_sum_payloadSat
    (S : PayloadBundleUG H K)
    (ℓ : S.View → TableLabel Label K)
    (Fs : Fin L → V → Label) (c : S.EdgeC) :
    ugEdgeSatIndicator S.game ℓ c ≤
      S.acceptedPayloadUncoveredIndicator ℓ Fs c +
        ∑ r : Fin L, S.payloadSatIndicator (Fs r) c := by
  classical
  by_cases hsat : S.game.sat ℓ c
  · by_cases hnone : ∀ r : Fin L, ¬ S.payloadSat (Fs r) c
    · have hsum_nonneg :
          0 ≤ ∑ r : Fin L, S.payloadSatIndicator (Fs r) c := by
        exact Finset.sum_nonneg fun r _ => S.payloadSatIndicator_nonneg (Fs r) c
      simp [ugEdgeSatIndicator, acceptedPayloadUncoveredIndicator, hsat, hnone, hsum_nonneg]
    · push Not at hnone
      rcases hnone with ⟨r0, hr0⟩
      have hone_le_sum :
          1 ≤ ∑ r : Fin L, S.payloadSatIndicator (Fs r) c := by
        have hterm_nonneg :
            ∀ r ∈ (Finset.univ : Finset (Fin L)),
              0 ≤ S.payloadSatIndicator (Fs r) c := by
          intro r _
          exact S.payloadSatIndicator_nonneg (Fs r) c
        have hterm : S.payloadSatIndicator (Fs r0) c = 1 := by
          simp [payloadSatIndicator, hr0]
        calc
          (1 : ℝ) = S.payloadSatIndicator (Fs r0) c := hterm.symm
          _ ≤ ∑ r : Fin L, S.payloadSatIndicator (Fs r) c :=
            Finset.single_le_sum hterm_nonneg (Finset.mem_univ r0)
      have huncovered_nonneg : 0 ≤ S.acceptedPayloadUncoveredIndicator ℓ Fs c :=
        S.acceptedPayloadUncoveredIndicator_nonneg ℓ Fs c
      simp [ugEdgeSatIndicator, hsat]
      linarith
  · have hsum_nonneg :
        0 ≤ ∑ r : Fin L, S.payloadSatIndicator (Fs r) c := by
      exact Finset.sum_nonneg fun r _ => S.payloadSatIndicator_nonneg (Fs r) c
    have huncovered_nonneg : 0 ≤ S.acceptedPayloadUncoveredIndicator ℓ Fs c :=
      S.acceptedPayloadUncoveredIndicator_nonneg ℓ Fs c
    simp [ugEdgeSatIndicator, hsat, add_nonneg huncovered_nonneg hsum_nonneg]

lemma value_le_uncoveredMass_add_sum_sampledPayloadAcceptance
    (S : PayloadBundleUG H K)
    (ℓ : S.View → TableLabel Label K)
    (Fs : Fin L → V → Label) :
    letI : Fintype S.View := S.fintypeView
    letI : Fintype S.EdgeC := S.fintypeEdgeC
    S.game.val ℓ ≤
      S.acceptedPayloadUncoveredMass ℓ Fs +
        ∑ r : Fin L, S.sampledPayloadAcceptance (Fs r) := by
  classical
  let : Fintype S.View := S.fintypeView
  let : Fintype S.EdgeC := S.fintypeEdgeC
  have hpoint :
      ∀ c : S.EdgeC,
        ugEdgeSatIndicator S.game ℓ c ≤
          S.acceptedPayloadUncoveredIndicator ℓ Fs c +
            ∑ r : Fin L, S.payloadSatIndicator (Fs r) c := by
    intro c
    exact S.indicator_sat_le_uncovered_add_sum_payloadSat ℓ Fs c
  have havg :
      ugEdgeWeightedAvg S.game (ugEdgeSatIndicator S.game ℓ) ≤
        ugEdgeWeightedAvg S.game
          (fun c =>
            S.acceptedPayloadUncoveredIndicator ℓ Fs c +
              ∑ r : Fin L, S.payloadSatIndicator (Fs r) c) := by
    exact ugEdgeWeightedAvg_mono S.game S.gameTotPos hpoint
  have hlinear :
      ugEdgeWeightedAvg S.game
          (fun c =>
            S.acceptedPayloadUncoveredIndicator ℓ Fs c +
              ∑ r : Fin L, S.payloadSatIndicator (Fs r) c)
        =
      S.acceptedPayloadUncoveredMass ℓ Fs +
        ∑ r : Fin L, S.sampledPayloadAcceptance (Fs r) := by
    rw [ugEdgeWeightedAvg_add]
    rw [ugEdgeWeightedAvg_finsetSum]
    rfl
  have hval :
      S.game.val ℓ = ugEdgeWeightedAvg S.game (ugEdgeSatIndicator S.game ℓ) := by
    exact (ugEdgeWeightedAvg_satIndicator_eq_val S.game ℓ S.gameTotPos).symm
  rw [hval]
  exact le_trans havg (le_of_eq hlinear)

theorem value_le_alpha_add_L_mul_sigma_add_sum_base_values
    (S : PayloadBundleUG H K)
    (hcover : AcceptedPayloadListCover S L α)
    (ℓ : S.View → TableLabel Label K) :
    let : Fintype S.View := S.fintypeView
    let : Fintype S.EdgeC := S.fintypeEdgeC
    ∃ Fs : Fin L → V → Label,
      S.game.val ℓ
        ≤
      α + (L : ℝ) * S.payloadDominationError +
        ∑ r : Fin L, H.val (Fs r) := by
  classical
  let : Fintype S.View := S.fintypeView
  let : Fintype S.EdgeC := S.fintypeEdgeC
  rcases hcover ℓ with ⟨Fs, huncovered⟩
  refine ⟨Fs, ?_⟩
  have hbase := S.value_le_uncoveredMass_add_sum_sampledPayloadAcceptance ℓ Fs
  have hsample_sum :
      ∑ r : Fin L, S.sampledPayloadAcceptance (Fs r) ≤
        ∑ r : Fin L, (H.val (Fs r) + S.payloadDominationError) := by
    refine Finset.sum_le_sum ?_
    intro r _
    exact S.samplerDomination_sampledPayloadAcceptance_le (Fs r)
  have hsum_rewrite :
      (∑ r : Fin L, (H.val (Fs r) + S.payloadDominationError)) =
        (∑ r : Fin L, H.val (Fs r)) + (L : ℝ) * S.payloadDominationError := by
    rw [Finset.sum_add_distrib]
    simp [mul_comm]
  linarith

theorem soundness_of_listCover
    (S : PayloadBundleUG H K)
    (hcover : AcceptedPayloadListCover S L α)
    (hbase : ∀ F : V → Label, H.val F ≤ δ₀)
    (hbudget : α + (L : ℝ) * (S.payloadDominationError + δ₀) ≤ δ) :
    letI : Fintype S.View := S.fintypeView
    letI : Fintype S.EdgeC := S.fintypeEdgeC
    ∀ ℓ : S.View → TableLabel Label K,
      S.game.val ℓ ≤ δ := by
  classical
  let : Fintype S.View := S.fintypeView
  let : Fintype S.EdgeC := S.fintypeEdgeC
  intro ℓ
  rcases S.value_le_alpha_add_L_mul_sigma_add_sum_base_values hcover ℓ with ⟨Fs, hval⟩
  have hsum_base :
      ∑ r : Fin L, H.val (Fs r) ≤ (L : ℝ) * δ₀ := by
    calc
      ∑ r : Fin L, H.val (Fs r) ≤ ∑ _r : Fin L, δ₀ := by
        refine Finset.sum_le_sum ?_
        intro r _
        exact hbase (Fs r)
      _ = (L : ℝ) * δ₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [nsmul_eq_mul]
  have hbudget' :
      α + (L : ℝ) * S.payloadDominationError + (L : ℝ) * δ₀ ≤ δ := by
    nlinarith [hbudget]
  linarith

/-- Completeness lift from base labelings to local-table labelings. -/
def CompletenessLift
    (S : PayloadBundleUG H K) (ε₀ ε : ℝ) : Prop :=
  ∀ F : V → Label,
    1 - ε₀ < H.val F →
      ∃ ℓ : S.View → TableLabel Label K,
        letI : Fintype S.View := S.fintypeView
        letI : Fintype S.EdgeC := S.fintypeEdgeC
        1 - ε < S.game.val ℓ

/--
Package a payload-bundle transfer as a native compressed UG gap output once the base game has a
YES/NO gap and the payload-list budget closes.
-/
def toCompressedOutput_of_baseGap_and_listCover
    [Fintype Label]
    (S : PayloadBundleUG H K)
    {p : Prop}
    (hcompleteLift : S.CompletenessLift ε₀ ε)
    (hcover : AcceptedPayloadListCover S L α)
    (hbudget : α + (L : ℝ) * (S.payloadDominationError + δ₀) ≤ δ)
    (hbaseComplete : p → ∃ F : V → Label, 1 - ε₀ < H.val F)
    (hbaseSound : ¬ p → ∀ F : V → Label, H.val F ≤ δ₀) :
    LongCodeCompressedUGGapOutput p ε δ where
  V := S.View
  Label := TableLabel Label K
  E := S.EdgeC
  fintypeV := S.fintypeView
  fintypeLabel := by
    unfold TableLabel
    infer_instance
  fintypeE := S.fintypeEdgeC
  game := S.game
  completeness := by
    intro hp
    rcases hbaseComplete hp with ⟨F, hF⟩
    exact hcompleteLift F hF
  soundness := by
    intro hno ℓ
    let : Fintype S.View := S.fintypeView
    let : Fintype S.EdgeC := S.fintypeEdgeC
    exact S.soundness_of_listCover hcover (hbaseSound hno) hbudget ℓ

theorem toCompressedOutput_of_baseGap_and_listCover_sizeBounds
    [Fintype Label]
    (S : PayloadBundleUG H K)
    {p : Prop}
    (hcompleteLift : S.CompletenessLift ε₀ ε)
    (hcover : AcceptedPayloadListCover S L α)
    (hbudget : α + (L : ℝ) * (S.payloadDominationError + δ₀) ≤ δ)
    (hbaseComplete : p → ∃ F : V → Label, 1 - ε₀ < H.val F)
    (hbaseSound : ¬ p → ∀ F : V → Label, H.val F ≤ δ₀)
    (B : ℕ)
    (hView :
      letI : Fintype S.View := S.fintypeView
      Fintype.card S.View ≤ B)
    (hLabel : Fintype.card (Fin K → Label) ≤ B)
    (hEdge :
      letI : Fintype S.EdgeC := S.fintypeEdgeC
      Fintype.card S.EdgeC ≤ B) :
    LongCodeCompressedUGGapOutputSizeBounds
      (S.toCompressedOutput_of_baseGap_and_listCover hcompleteLift hcover hbudget
        hbaseComplete hbaseSound) B := by
  constructor
  · exact hView
  · exact hLabel
  · exact hEdge

end PayloadBundleUG

end

end UniqueGames.ConstantRegime
