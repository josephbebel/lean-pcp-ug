import UniqueGames.ConstantRegime.DHKBridge.Supported.RouteEpsilon
import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.HonestCompleteness
import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.ProjectionMass

/-!
# Good-candidate additive decoded output (note `q2b.md` §9, §14, §16)

The clean replacement for the normalized `MixedGrassmannUG.ListProjectionDecodedOutput`: a per-labeling
bundle of the **additive** common-index decoder seam (candidate decoder, good set, sampled-edge
candidate explanation relation, endpoint card bounds, and the analytic `hAccept` fact
with a *free* error `εDHK`).  The full-acceptance event and its projection-value identity are
canonical, while explanation-to-list compatibility follows from the retained good-candidate
witness and the endpoint lists use canonical zero dummy labels.  From such a bundle the
repaired common-restriction game's NO-case value is bounded by the constant gap `1 − (3/4)·wP` via
the εDHK engine (`SupportedRouteEpsilon`).

* `supported_auxiliaryCommonRestrictionGame_val_le_constantGap_eps` — the repaired-game scalar
  consumer in loose-hypothesis form.
* `GoodCandidateDecodedOutput` — the bundle.
* `GoodCandidateDecodedOutput.val_le_constantGap` — the bound consumed from the bundle.
-/

namespace UniqueGames.ConstantRegime
namespace GoodCandidateDecodedOutput

open PCP.DHK
open ConstantRegime.SupportedSemantics
open ConstantRegime.AffineProjectionQuotientEdge

noncomputable section

local instance instFactNatPrimeTwo_goodCandidate : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_goodCandidate : NeZero 2 :=
  ⟨by decide⟩

variable {D r R : ℕ}
variable (G : AffineProjectionOuter 2 D)
variable [DecidableEq G.U] [DecidableEq G.V]

/-- A sampled edge is explained when some candidate in `Good` supplies its explanation relation. -/
def explainedByGood {Candidate : Type*} (Good : Finset Candidate)
    (explainedBy : Candidate → ProjectionSampledEdge G r → Prop) :
    ProjectionSampledEdge G r → Prop :=
  fun e => ∃ i ∈ Good, explainedBy i e

omit [DecidableEq G.U] [DecidableEq G.V] in
/-- A candidate-generated left endpoint list has at most one more element than `Good`. -/
theorem LUlist_card_le_good_card_add_one {Candidate : Type*} (Good : Finset Candidate)
    (candLabU : Candidate → G.LeftLabeling) (u : G.U) :
    (LUlist G Good candLabU (0 : G.LeftLabeling) u).card ≤ Good.card + 1 := by
  unfold LUlist
  exact le_trans (Finset.card_insert_le _ _)
    (Nat.add_le_add_right Finset.card_image_le 1)

omit [DecidableEq G.U] [DecidableEq G.V] in
/-- A candidate-generated right endpoint list has at most one more element than `Good`. -/
theorem LVlist_card_le_good_card_add_one {Candidate : Type*} (Good : Finset Candidate)
    (candLabV : Candidate → G.RightLabeling) (v : G.V) :
    (LVlist G Good candLabV (0 : G.RightLabeling) v).card ≤ Good.card + 1 := by
  unfold LVlist
  exact le_trans (Finset.card_insert_le _ _)
    (Nat.add_le_add_right Finset.card_image_le 1)

/--
**Per-labeling repaired-game NO-case constant gap.**

The analytic error is a free `εDHK` (additive), with budget
`χ + sList + εDHK ≤ 1/4`.  The repaired common-restriction component values are routed through the
aggregate εDHK engine
`SupportedRouteEpsilon.supportedRoute_mixedValue_le_constantGap_eps_of_projectionBound`. -/
theorem supported_auxiliaryCommonRestrictionGame_val_le_constantGap_eps
    {Candidate : Type*} [DecidableEq Candidate]
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    (Dec : CandidateDecoder (Candidate := Candidate) G)
    {K : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (explainedBy : Candidate → ProjectionSampledEdge G r → Prop)
    {NU NV : ℕ} {εDHK χ sList : ℝ}
    (hVL1 :
      (auxiliaryLeftCommonRestrictionGame
        (G := G) (r := r) hρ leftBaseWeight).val ℓ ≤ 1)
    (hVR1 :
      (auxiliaryRightCommonRestrictionGame
        (G := G) (r := r) hρ rightBaseWeight).val ℓ ≤ 1)
    (hAccept :
      CompatibleEdgeMass.weightedMass
          (projectionSampledWeight (G := G) (r := r) ιA hρ)
          (auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ) ≤
        CompatibleEdgeMass.weightedMass
          (projectionSampledWeight (G := G) (r := r) ιA hρ)
          (explainedByGood G Good explainedBy) + εDHK)
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r)
            (LUlist G Good (candLabU G Dec) lam0U)
            (LVlist G Good (candLabV G Dec) lam0V)) ≤ χ)
    (houterSound : G.ListSound NU NV sList)
    (hLU : ∀ u, (LUlist G Good (candLabU G Dec) lam0U u).card ≤ NU)
    (hLV : ∀ v, (LVlist G Good (candLabV G Dec) lam0V v).card ≤ NV)
    (hbudget : χ + sList + εDHK ≤ 1 / 4) :
    (auxiliaryCommonRestrictionMixedGrassmannChosenUG
        (G := G) (r := r) (K := K) hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ
      ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 4 := by
  rw [auxiliaryCommonRestrictionMixedGrassmannChosenUG_value_eq_chosenWeights
      (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight hleftBase hrightBase ℓ]
  have hExplainedSubset : ∀ e : ProjectionSampledEdge G r,
      explainedByGood G Good explainedBy e →
        listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V) e.base := by
    intro e he
    rcases he with ⟨i, hi, _⟩
    exact explained_imp_listProjectionCompatible G Dec Good lam0U lam0V e.base hi
  have hprojection :
      (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ ≤
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)) + εDHK := by
    calc
      (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ =
          CompatibleEdgeMass.weightedMass
            (projectionSampledWeight (G := G) (r := r) ιA hρ)
            (auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ) :=
        auxiliaryProjectionGame_value_eq_sampledMass (G := G) (r := r) ιA hρ ℓ
      _ ≤ CompatibleEdgeMass.weightedMass
            (projectionSampledWeight (G := G) (r := r) ιA hρ)
            (explainedByGood G Good explainedBy) + εDHK := hAccept
      _ ≤ CompatibleEdgeMass.weightedMass
            (projectionSampledWeight (G := G) (r := r) ιA hρ)
            (fun e : ProjectionSampledEdge G r =>
              listProjectionCompatible
                (leftValueList G Good (candLabU G Dec) lam0U)
                (rightValueList G Good (candLabV G Dec) lam0V) e.base) + εDHK :=
          by
            have hmono :=
              CompatibleEdgeMass.weightedMass_mono
                (projectionSampledWeight (G := G) (r := r) ιA hρ) hExplainedSubset
            linarith
      _ = CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible
              (leftValueList G Good (candLabU G Dec) lam0U)
              (rightValueList G Good (candLabV G Dec) lam0V)) + εDHK := by
          exact congrArg (fun x : ℝ => x + εDHK)
            (projectionSampledWeight_weightedMass_basePredicate
              (G := G) (r := r) ιA hρ
              (listProjectionCompatible
                (leftValueList G Good (candLabU G Dec) lam0U)
                (rightValueList G Good (candLabV G Dec) lam0V)))
  have hengine :=
    ConstantRegime.SupportedRouteEpsilon.supportedRoute_mixedValue_le_constantGap_eps_of_projectionBound
      (G := G) (r := r) Dec Good lam0U lam0V
      (NU := NU) (NV := NV) (εDHK := εDHK)
      (projectionValue := (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ)
      (leftConsistencyValue :=
        (auxiliaryLeftCommonRestrictionGame
          (G := G) (r := r) hρ leftBaseWeight).val ℓ)
      (rightConsistencyValue :=
        (auxiliaryRightCommonRestrictionGame
          (G := G) (r := r) hρ rightBaseWeight).val ℓ)
      (χ := χ) (sList := sList) (K := K)
      hK0 hVL1 hVR1 hprojection hcollision houterSound hLU hLV hbudget
  simpa [MixedGrassmannUG.value, mixedGrassmannUGChosenWeights,
    mixedGrassmannChosenProjectionWeight, mixedGrassmannChosenSideWeight] using hengine

/-! ## The additive decoded-output bundle -/

/--
**Good-candidate additive decoded output** at a fixed labeling `ℓ` (note `q2b.md` §14).  Bundles the
common-index decoder seam: every good candidate is a valid global proof vector (via `Dec`), the
candidate-generated endpoint lists have bounded card, and the additive projection interface
`hAccept` holds with analytic error `εDHK`.  The canonical `auxiliaryProjectionSampledSat` event
supplies the projection-value identity directly, and the retained candidate witness supplies
explanation-to-list compatibility. -/
structure _root_.UniqueGames.ConstantRegime.GoodCandidateDecodedOutput
    {D r R : ℕ} (G : AffineProjectionOuter 2 D)
    [DecidableEq G.U] [DecidableEq G.V]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (εDHK : ℝ) (NU NV : ℕ) where
  /-- The candidate index type. -/
  Candidate : Type
  /-- Decidable equality on candidates. -/
  [decEqCandidate : DecidableEq Candidate]
  /-- The candidate decoder: every candidate is a valid global outer proof vector. -/
  Dec : CandidateDecoder (Candidate := Candidate) G
  /-- The good candidate set. -/
  Good : Finset Candidate
  /-- Candidate-indexed explanation relation on the sampled projection-edge space. -/
  explainedBy : Candidate → ProjectionSampledEdge G r → Prop
  /-- The one global candidate-card bound consumed by both endpoint-list bounds. -/
  hGoodCard : Good.card + 1 ≤ min NU NV
  /-- Additive weak-explained bound. -/
  hAccept :
      CompatibleEdgeMass.weightedMass
        (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ) ≤
      CompatibleEdgeMass.weightedMass
        (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (explainedByGood G Good explainedBy) + εDHK

attribute [instance] ConstantRegime.GoodCandidateDecodedOutput.decEqCandidate

/-- The decoded output's global candidate bound implies its left endpoint card bound. -/
theorem _root_.UniqueGames.ConstantRegime.GoodCandidateDecodedOutput.hLU
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    [DecidableEq G.U] [DecidableEq G.V]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    {εDHK : ℝ} {NU NV : ℕ}
    (out : ConstantRegime.GoodCandidateDecodedOutput G ιA hρ ℓ εDHK NU NV) :
    ∀ u, (LUlist G out.Good (candLabU G out.Dec) (0 : G.LeftLabeling) u).card ≤ NU := by
  intro u
  exact le_trans
    (LUlist_card_le_good_card_add_one G out.Good (candLabU G out.Dec) u)
    ((Nat.le_min.mp out.hGoodCard).1)

/-- The decoded output's global candidate bound implies its right endpoint card bound. -/
theorem _root_.UniqueGames.ConstantRegime.GoodCandidateDecodedOutput.hLV
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    [DecidableEq G.U] [DecidableEq G.V]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    {εDHK : ℝ} {NU NV : ℕ}
    (out : ConstantRegime.GoodCandidateDecodedOutput G ιA hρ ℓ εDHK NU NV) :
    ∀ v, (LVlist G out.Good (candLabV G out.Dec) (0 : G.RightLabeling) v).card ≤ NV := by
  intro v
  exact le_trans
    (LVlist_card_le_good_card_add_one G out.Good (candLabV G out.Dec) v)
    ((Nat.le_min.mp out.hGoodCard).2)

/--
**NO-case constant gap from an additive decoded output.**  Given the bundle `out` at `ℓ`, plus the
collision and outer-list-soundness budgets and the consistency-value normalizations, the repaired
common-restriction game value at `ℓ` is at most `1 − (3/4)·wP`. -/
theorem val_le_constantGap
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    {K : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    {εDHK : ℝ} {NU NV : ℕ}
    (out : ConstantRegime.GoodCandidateDecodedOutput G ιA hρ ℓ εDHK NU NV)
    {χ sList : ℝ}
    (hVL1 :
      (auxiliaryLeftCommonRestrictionGame
        (G := G) (r := r) hρ leftBaseWeight).val ℓ ≤ 1)
    (hVR1 :
      (auxiliaryRightCommonRestrictionGame
        (G := G) (r := r) hρ rightBaseWeight).val ℓ ≤ 1)
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r)
            (LUlist G out.Good (candLabU G out.Dec) (0 : G.LeftLabeling))
            (LVlist G out.Good (candLabV G out.Dec) (0 : G.RightLabeling))) ≤ χ)
    (houterSound : G.ListSound NU NV sList)
    (hbudget : χ + sList + εDHK ≤ 1 / 4) :
    (auxiliaryCommonRestrictionMixedGrassmannChosenUG
        (G := G) (r := r) (K := K) hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ
      ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 4 :=
  supported_auxiliaryCommonRestrictionGame_val_le_constantGap_eps G out.Dec hK0 ιA hρ
    leftBaseWeight rightBaseWeight hleftBase hrightBase ℓ out.Good
    (0 : G.LeftLabeling) (0 : G.RightLabeling)
    out.explainedBy hVL1 hVR1 out.hAccept
    hcollision houterSound out.hLU out.hLV hbudget

end

end GoodCandidateDecodedOutput
end UniqueGames.ConstantRegime
