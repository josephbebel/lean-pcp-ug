import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.EdgeDegree
import UniqueGames.ConstantRegime.InfluenceList.Projection.LabelCoverGap
import UniqueGames.ConstantRegime.InfluenceList.Projection.LabelCoverNativeUG
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterReduction
import UniqueGames.ConstantRegime.InfluenceList.EdgeLocal.Mixture

/-!
# Affine projection outers with successor-shaped right label count

The padded projection/Mossel endpoint is stated for right coordinate count
`N + 1`.  An affine projection outer only exposes `rightCoordCard` as a
positive natural.  This file builds the same finite projection outer with right
label count written definitionally as `(rightCoordCard - 1) + 1`, avoiding a
large reindexing layer in the analytic files.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass

noncomputable section

namespace AffineProjectionOuter

variable {qOuter deg : ℕ} [NeZero qOuter] (G : AffineProjectionOuter qOuter deg)

/-- The right label cardinality written as a successor, using nonemptiness. -/
abbrev rightSuccCoordCard : ℕ :=
  (G.rightCoordCard - 1) + 1

theorem rightSuccCoordCard_eq_rightCoordCard :
    G.rightSuccCoordCard = G.rightCoordCard := by
  exact Nat.succ_pred_eq_of_pos G.rightCoordCard_pos

instance instNeZeroRightSuccCoordCard : NeZero G.rightSuccCoordCard :=
  ⟨by
    rw [G.rightSuccCoordCard_eq_rightCoordCard]
    exact Nat.ne_of_gt G.rightCoordCard_pos⟩

/-- Interpret a successor-shaped right finite coordinate as an affine right label. -/
def rightSuccFinToLabel : Fin G.rightSuccCoordCard ≃ AffineLabelSpace qOuter G.b :=
  (Equiv.cast (congrArg Fin G.rightSuccCoordCard_eq_rightCoordCard)).trans
    G.rightFinToLabel

/-- Convert an affine right label to its successor-shaped finite coordinate. -/
def rightLabelToSuccFin (y : AffineLabelSpace qOuter G.b) :
    Fin G.rightSuccCoordCard :=
  (G.rightSuccFinToLabel).symm y

@[simp]
theorem rightSuccFinToLabel_rightLabelToSuccFin
    (y : AffineLabelSpace qOuter G.b) :
    G.rightSuccFinToLabel (G.rightLabelToSuccFin y) = y := by
  exact (G.rightSuccFinToLabel).apply_symm_apply y

@[simp]
theorem rightLabelToSuccFin_rightSuccFinToLabel
    (j : Fin G.rightSuccCoordCard) :
    G.rightLabelToSuccFin (G.rightSuccFinToLabel j) = j := by
  exact (G.rightSuccFinToLabel).symm_apply_apply j

/--
The finite projection induced by an affine projection edge, with the right
endpoint expressed using successor-shaped coordinates.
-/
def finiteProjectionSuccRight (u : G.U) (k : Fin deg) :
    Fin G.leftCoordCard → Fin G.rightSuccCoordCard :=
  fun i => G.rightLabelToSuccFin ((G.proj u k).eval (G.leftFinToLabel i))

/--
The affine projection outer as a bipartite projection outer whose right
coordinate count is definitionally `(rightCoordCard - 1) + 1`.
-/
def toSuccRightProjectionOuter [Nonempty G.U] [NeZero deg] :
    ProjectionOuter G.leftCoordCard G.rightSuccCoordCard G.leftCoordCard where
  U := G.U
  V := G.V
  E := G.U × Fin deg
  uFintype := G.uFintype
  vFintype := G.vFintype
  eFintype := inferInstance
  eNonempty := by
    rcases ‹Nonempty G.U› with ⟨u⟩
    exact ⟨(u, ⟨0, Nat.pos_of_neZero deg⟩)⟩
  source := fun e => e.1
  target := fun e => G.edgeVertex e.1 e.2
  proj := fun e => G.finiteProjectionSuccRight e.1 e.2
  multiplicity := by
    intro e j
    have hcard :
        (Finset.univ.filter fun i : Fin G.leftCoordCard =>
          G.finiteProjectionSuccRight e.1 e.2 i = j).card
          ≤ Fintype.card (Fin G.leftCoordCard) :=
      Finset.card_le_univ _
    simpa using hcard

/-- Convert a deterministic affine right labeling to successor-shaped finite coordinates. -/
def rightSuccLabelingToFin (labV : G.RightLabeling) :
    G.V → Fin G.rightSuccCoordCard :=
  fun v => G.rightLabelToSuccFin (labV v)

/-- Convert a deterministic successor-shaped finite right labeling back to affine labels. -/
def finSuccRightLabelingToAffine
    (labV : G.V → Fin G.rightSuccCoordCard) : G.RightLabeling :=
  fun v => G.rightSuccFinToLabel (labV v)

/-- Successor-right finite-coordinate edge satisfaction is exactly affine edge satisfaction. -/
theorem toSuccRightProjectionOuter_edgeSatisfied_iff
    [Nonempty G.U] [NeZero deg]
    (labU : G.LeftLabeling) (labV : G.RightLabeling) (u : G.U) (k : Fin deg) :
    (G.toSuccRightProjectionOuter).edgeSatisfied
        (G.leftLabelingToFin labU) (G.rightSuccLabelingToFin labV) (u, k)
      ↔
    (G.proj u k).eval (labU u) = labV (G.edgeVertex u k) := by
  constructor
  · intro h
    have h' := congrArg G.rightSuccFinToLabel h
    simpa [ProjectionOuter.edgeSatisfied, toSuccRightProjectionOuter,
      finiteProjectionSuccRight, leftLabelingToFin, rightSuccLabelingToFin,
      leftLabelToFin, rightLabelToSuccFin] using h'
  · intro h
    simp [ProjectionOuter.edgeSatisfied, toSuccRightProjectionOuter,
      finiteProjectionSuccRight, leftLabelingToFin, rightSuccLabelingToFin,
      leftLabelToFin, rightLabelToSuccFin, h]

/-- Successor-right finite-coordinate edge satisfaction converts back to affine satisfaction. -/
theorem toSuccRightProjectionOuter_edgeSatisfied_iff_of_fin
    [Nonempty G.U] [NeZero deg]
    (labU : G.U → Fin G.leftCoordCard)
    (labV : G.V → Fin G.rightSuccCoordCard)
    (u : G.U) (k : Fin deg) :
    (G.toSuccRightProjectionOuter).edgeSatisfied labU labV (u, k)
      ↔
    (G.proj u k).eval (G.leftFinToLabel (labU u))
        =
      G.rightSuccFinToLabel (labV (G.edgeVertex u k)) := by
  constructor
  · intro h
    have h' := congrArg G.rightSuccFinToLabel h
    simpa [ProjectionOuter.edgeSatisfied, toSuccRightProjectionOuter,
      finiteProjectionSuccRight] using h'
  · intro h
    have h' := congrArg G.rightLabelToSuccFin h
    simpa [ProjectionOuter.edgeSatisfied, toSuccRightProjectionOuter,
      finiteProjectionSuccRight] using h'

/-- Deterministic value is preserved by the successor-right bridge. -/
theorem toSuccRightProjectionOuter_value_eq
    [Nonempty G.U] [NeZero deg]
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    (G.toSuccRightProjectionOuter).value
        (G.leftLabelingToFin labU) (G.rightSuccLabelingToFin labV)
      =
    G.value labU labV := by
  classical
  unfold ProjectionOuter.value value edgeSatisfied
  apply avg_congr
  intro uk
  have hiff := G.toSuccRightProjectionOuter_edgeSatisfied_iff
    labU labV uk.1 uk.2
  by_cases hproj :
      (G.toSuccRightProjectionOuter).edgeSatisfied
        (G.leftLabelingToFin labU) (G.rightSuccLabelingToFin labV) uk
  · have haff := hiff.mp hproj
    simp [hproj, haff]
  · have haff : (G.proj uk.1 uk.2).eval (labU uk.1) ≠
        labV (G.edgeVertex uk.1 uk.2) := by
      intro h
      exact hproj (hiff.mpr h)
    simp [hproj, haff]

/-- Deterministic successor-right finite-coordinate value converts back to affine value. -/
theorem toSuccRightProjectionOuter_value_eq_of_fin
    [Nonempty G.U] [NeZero deg]
    (labU : G.U → Fin G.leftCoordCard)
    (labV : G.V → Fin G.rightSuccCoordCard) :
    (G.toSuccRightProjectionOuter).value labU labV
      =
    G.value
      (G.finLeftLabelingToAffine labU)
      (G.finSuccRightLabelingToAffine labV) := by
  classical
  unfold ProjectionOuter.value value edgeSatisfied
  apply avg_congr
  intro uk
  have hiff := G.toSuccRightProjectionOuter_edgeSatisfied_iff_of_fin
    labU labV uk.1 uk.2
  by_cases hproj : (G.toSuccRightProjectionOuter).edgeSatisfied labU labV uk
  · have haff := hiff.mp hproj
    simp [hproj, haff, finLeftLabelingToAffine, finSuccRightLabelingToAffine]
  · have haff :
        (G.proj uk.1 uk.2).eval (G.leftFinToLabel (labU uk.1)) ≠
          G.rightSuccFinToLabel (labV (G.edgeVertex uk.1 uk.2)) := by
      intro h
      exact hproj (hiff.mpr h)
    simp [hproj, haff, finLeftLabelingToAffine, finSuccRightLabelingToAffine]

/-- Convert successor-shaped finite right lists to affine right lists. -/
def rightSuccFinListsToAffine
    (LV : G.V → Finset (Fin G.rightSuccCoordCard)) :
    G.V → Finset (AffineLabelSpace qOuter G.b) :=
  fun v => (LV v).image G.rightSuccFinToLabel

/-- Projection-list satisfaction is exactly affine-list satisfaction for the successor-right bridge. -/
theorem toSuccRightProjectionOuter_listSatisfied_iff
    [Nonempty G.U] [NeZero deg]
    (LU : G.U → Finset (Fin G.leftCoordCard))
    (LV : G.V → Finset (Fin G.rightSuccCoordCard))
    (u : G.U) (k : Fin deg) :
    (G.toSuccRightProjectionOuter).listSatisfied LU LV (u, k)
      ↔
    G.listSatisfied
      (G.leftFinListsToAffine LU) (G.rightSuccFinListsToAffine LV) u k := by
  constructor
  · rintro ⟨i, hi, hproj_mem⟩
    refine ⟨G.leftFinToLabel i, ?_,
      G.rightSuccFinToLabel (G.finiteProjectionSuccRight u k i), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨G.finiteProjectionSuccRight u k i, hproj_mem, rfl⟩
    · simp [finiteProjectionSuccRight]
  · rintro ⟨lamU, hlamU, lamV, hlamV, hmap⟩
    rcases Finset.mem_image.mp hlamU with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hlamV with ⟨j, hj, rfl⟩
    refine ⟨i, hi, ?_⟩
    have hproj : G.finiteProjectionSuccRight u k i = j := by
      have h' := congrArg G.rightLabelToSuccFin hmap
      simpa [finiteProjectionSuccRight] using h'
    change G.finiteProjectionSuccRight u k i ∈ LV (G.edgeVertex u k)
    simpa [hproj] using hj

/-- List value is preserved by the successor-right bridge. -/
theorem toSuccRightProjectionOuter_listValue_eq
    [Nonempty G.U] [NeZero deg]
    (LU : G.U → Finset (Fin G.leftCoordCard))
    (LV : G.V → Finset (Fin G.rightSuccCoordCard)) :
    (G.toSuccRightProjectionOuter).listValue LU LV
      =
    G.listValue (G.leftFinListsToAffine LU) (G.rightSuccFinListsToAffine LV) := by
  classical
  unfold ProjectionOuter.listValue listValue
  apply avg_congr
  intro uk
  have hiff := G.toSuccRightProjectionOuter_listSatisfied_iff LU LV uk.1 uk.2
  by_cases hproj : (G.toSuccRightProjectionOuter).listSatisfied LU LV uk
  · have haff := hiff.mp hproj
    simp [hproj, haff]
  · have haff :
        ¬ G.listSatisfied
          (G.leftFinListsToAffine LU) (G.rightSuccFinListsToAffine LV) uk.1 uk.2 := by
      intro h
      exact hproj (hiff.mpr h)
    simp [hproj, haff]

/-- Affine list soundness transfers to the successor-right projection outer. -/
theorem toSuccRightProjectionOuter_listSound
    [Nonempty G.U] [NeZero deg] {NU NV : ℕ} {ν : ℝ}
    (hSound : G.ListSound NU NV ν) :
    (G.toSuccRightProjectionOuter).ListSound NU NV ν := by
  classical
  intro LU LV hLU hLV
  have hLU_aff :
      ∀ u, ((G.leftFinListsToAffine LU) u).card ≤ NU := by
    intro u
    exact le_trans Finset.card_image_le (hLU u)
  have hLV_aff :
      ∀ v, ((G.rightSuccFinListsToAffine LV) v).card ≤ NV := by
    intro v
    exact le_trans Finset.card_image_le (hLV v)
  calc
    (G.toSuccRightProjectionOuter).listValue LU LV
        =
      G.listValue (G.leftFinListsToAffine LU) (G.rightSuccFinListsToAffine LV) :=
        G.toSuccRightProjectionOuter_listValue_eq LU LV
    _ ≤ ν := hSound _ _ hLU_aff hLV_aff

/--
Ordinary affine soundness gives bounded-list soundness for the successor-right
projection outer.
-/
theorem toSuccRightProjectionOuter_listSound_of_affineOrdinarySound
    [Nonempty G.U] [NeZero deg] (NU NV : ℕ) {s ν : ℝ}
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hbudget : (NU : ℝ) * (NV : ℝ) * s ≤ ν) :
    (G.toSuccRightProjectionOuter).ListSound NU NV ν :=
  G.toSuccRightProjectionOuter_listSound
    (AffineProjectionOuter.ListSound.of_ordinarySound
      (G := G) NU NV hSound hbudget)

/--
The successor-right projection outer has left degree at most `deg`, and
inherits the affine right-degree bound.
-/
theorem toSuccRightProjectionOuter_edgeDegreeBounds_of_rightDegreeBound
    [Nonempty G.U] [NeZero deg] {B : ℕ}
    (hright : G.RightDegreeBound B) :
    (G.toSuccRightProjectionOuter).EdgeDegreeBounds deg B := by
  classical
  constructor
  · intro u
    have hcard :
        Fintype.card
            {e : G.U × Fin deg // (G.toSuccRightProjectionOuter).source e = u}
          ≤ Fintype.card (Fin deg) := by
      refine Fintype.card_le_of_embedding ?_
      refine
        { toFun := fun e => e.1.2
          inj' := ?_ }
      intro a b hab
      apply Subtype.ext
      apply Prod.ext
      · have ha : a.1.1 = u := by
          simpa [AffineProjectionOuter.toSuccRightProjectionOuter] using a.2
        have hb : b.1.1 = u := by
          simpa [AffineProjectionOuter.toSuccRightProjectionOuter] using b.2
        rw [ha, hb]
      · exact hab
    have hleft :
        (G.toSuccRightProjectionOuter.leftIncidentEdges u).card =
          Fintype.card
            {e : G.U × Fin deg // (G.toSuccRightProjectionOuter).source e = u} := by
      change
        (Finset.univ.filter
            (fun e : G.U × Fin deg => (G.toSuccRightProjectionOuter).source e = u)).card =
          Fintype.card
            {e : G.U × Fin deg // (G.toSuccRightProjectionOuter).source e = u}
      rw [← Finset.card_subtype
        (fun e : G.U × Fin deg => (G.toSuccRightProjectionOuter).source e = u)
        (Finset.univ : Finset (G.U × Fin deg))]
      simp
    rw [hleft]
    simpa using hcard
  · intro v
    change
      (Finset.univ.filter
          (fun e : G.U × Fin deg => G.edgeVertex e.1 e.2 = v)).card ≤ B
    simpa [ProjectionOuter.rightIncidentEdges, AffineProjectionOuter.rightIncidences,
      AffineProjectionOuter.toSuccRightProjectionOuter] using hright v

/--
Affine projection outer completeness gives native projection Unique Game
completeness for the successor-right projection outer.
-/
theorem toSuccRightProjectionOuter_nativeUG_completeness_of_affineCompleteness
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ epsOut : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hepsOut : 0 ≤ epsOut)
    (hOuterComplete :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - epsOut ≤ G.value labU labV) :
    ∃ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
        ≤ ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ := by
  rcases hOuterComplete with ⟨labU, labV, houter⟩
  let projOuter := G.toSuccRightProjectionOuter
  let labU' : projOuter.U → Fin G.leftCoordCard := G.leftLabelingToFin labU
  let labV' : projOuter.V → Fin G.rightSuccCoordCard := G.rightSuccLabelingToFin labV
  let F := projOuter.dictatorProofFamily (q := q) labU' labV'
  refine ⟨projOuter.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F, ?_⟩
  have hprojOuter :
      1 - epsOut ≤ projOuter.value labU' labV' := by
    dsimp [projOuter, labU', labV']
    rw [G.toSuccRightProjectionOuter_value_eq labU labV]
    exact houter
  have hdict :
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
        ≤ projOuter.foldedProjectionInnerValue (q := q) ρ F := by
    exact projOuter.dictator_foldedProjectionInnerValue_ge_one_sub_losses
      (q := q) hρ hepsOut labU' labV' hprojOuter
  calc
    1 - epsOut - longCodeDictatorCompletenessLoss q ρ
        ≤ projOuter.foldedProjectionInnerValue (q := q) ρ F := hdict
    _ =
        (projOuter.nativeFoldedProjectionUG (q := q) hρ).val
          (projOuter.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F) := by
          exact (projOuter.nativeFoldedProjectionUG_value_of_foldedProofFamily
            (q := q) hρ F).symm

/--
YES/NO native Unique Game bounds for a fixed affine projection outer, using
the successor-right edge-local projection endpoint and the mixture
maximal-correlation parameter.
-/
theorem toSuccRightProjectionOuter_nativeUG_gapBounds_of_uniformProductOverlap_mixture_affineOrdinarySound
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν epsOut s : ℝ} {B : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
        r)
    (hright : G.RightDegreeBound B)
    (hOrdinarySound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hOuterComplete :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - epsOut ≤ G.value labU labV)
    (hepsOut : 0 ≤ epsOut) :
    ∃ Lblock : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ {NU NV : ℕ},
        (deg : ℝ) * (G.leftCoordCard : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NU : ℝ) →
        (B : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NV : ℝ) →
        (NU : ℝ) * (NV : ℝ) * s ≤ ν →
        qaryGaussianBenchmark q r + η ≤ 1 →
          (∃ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
            1 - epsOut - longCodeDictatorCompletenessLoss q ρ
              ≤ ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ) ∧
          (∀ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
            ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
              ≤
            (qaryGaussianBenchmark q r + η) +
              (1 - (qaryGaussianBenchmark q r + η)) * ν) := by
  rcases ProjectionOuter.exists_nativeFoldedProjectionUG_value_le_of_uniformProductOverlap_mixture_edgeLocal_listSound
      (G := G.toSuccRightProjectionOuter) hρ0 hρ1 hη Hprod with
    ⟨Lblock, Θ, hΘ_pos, hsound⟩
  refine ⟨Lblock, Θ, hΘ_pos, ?_⟩
  intro NU NV hNU hNV hbudget hτ_le_one
  constructor
  · exact G.toSuccRightProjectionOuter_nativeUG_completeness_of_affineCompleteness
      (q := q) (ρ := ρ) (epsOut := epsOut)
      ⟨hρ0, le_of_lt hρ1⟩ hepsOut hOuterComplete
  · intro ℓ
    exact hsound
      (G.toSuccRightProjectionOuter_edgeDegreeBounds_of_rightDegreeBound
        (deg := deg) hright)
      (G.toSuccRightProjectionOuter_listSound_of_affineOrdinarySound
        NU NV hOrdinarySound hbudget)
      hNU hNV hτ_le_one ℓ

/--
Compiler-shaped fixed-outer form of the successor-right edge-local endpoint.
The analytic theorem and right-degree bound choose `Lblock, Θ`; completeness
and ordinary soundness are supplied only in their respective YES/NO branches.
-/
theorem toSuccRightProjectionOuter_nativeUG_gapCompiler_of_uniformProductOverlap_mixture
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν epsOut s : ℝ} {B : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
        r)
    (hright : G.RightDegreeBound B)
    (hepsOut : 0 ≤ epsOut) :
    ∃ Lblock : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ {NU NV : ℕ},
        (deg : ℝ) * (G.leftCoordCard : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NU : ℝ) →
        (B : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NV : ℝ) →
        (NU : ℝ) * (NV : ℝ) * s ≤ ν →
        qaryGaussianBenchmark q r + η ≤ 1 →
          ((∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
              1 - epsOut ≤ G.value labU labV) →
            ∃ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ) ∧
          ((∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
              G.value labU labV ≤ s) →
            ∀ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
              ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
                ≤
              (qaryGaussianBenchmark q r + η) +
                (1 - (qaryGaussianBenchmark q r + η)) * ν) := by
  rcases ProjectionOuter.exists_nativeFoldedProjectionUG_value_le_of_uniformProductOverlap_mixture_edgeLocal_listSound
      (G := G.toSuccRightProjectionOuter) hρ0 hρ1 hη Hprod with
    ⟨Lblock, Θ, hΘ_pos, hsound⟩
  refine ⟨Lblock, Θ, hΘ_pos, ?_⟩
  intro NU NV hNU hNV hbudget hτ_le_one
  constructor
  · intro hOuterComplete
    exact G.toSuccRightProjectionOuter_nativeUG_completeness_of_affineCompleteness
      (q := q) (ρ := ρ) (epsOut := epsOut)
      ⟨hρ0, le_of_lt hρ1⟩ hepsOut hOuterComplete
  · intro hOrdinarySound ℓ
    exact hsound
      (G.toSuccRightProjectionOuter_edgeDegreeBounds_of_rightDegreeBound
        (deg := deg) hright)
      (G.toSuccRightProjectionOuter_listSound_of_affineOrdinarySound
        NU NV hOrdinarySound hbudget)
      hNU hNV hτ_le_one ℓ

end AffineProjectionOuter

namespace AffineProjectionOuterGapReductionFamily

universe u v w

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/--
Source-instance form of the successor-right edge-local mixture compiler.

This closes the affine/source API gap left by the syntactic `N + 1` right
coordinate in the padded theorem.  The remaining parameter-order issue is
visible in the hypotheses: after choosing an outer soundness target `s`, the
caller must provide list sizes `NU,NV` satisfying both the inner decoder bounds
and `NU * NV * s ≤ ν`.
-/
theorem nativeSuccRightProjectionUG_gap_of_uniformProductOverlap_mixture
    (F : AffineProjectionOuterGapReductionFamily.{u, v, w} qOuter Source IsYes)
    {ε s ρ r η ν : ℝ} {q : ℕ} [NeZero q]
    (hε : 0 < ε) (hs : 0 < s) (φ : Source)
    [Nonempty (F.outer ε s hε hs φ).U]
    [NeZero (F.reduce ε s hε hs φ).1]
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q
          (F.outer ε s hε hs φ).leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound
          (F.outer ε s hε hs φ).leftCoordCard ρ)
        r) :
    ∃ B : ℕ, ∃ Lblock : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ {NU NV : ℕ},
        ((F.reduce ε s hε hs φ).1 : ℝ) *
            ((F.outer ε s hε hs φ).leftCoordCard : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NU : ℝ) →
        (B : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NV : ℝ) →
        (NU : ℝ) * (NV : ℝ) * s ≤ ν →
        qaryGaussianBenchmark q r + η ≤ 1 →
          (IsYes φ →
            ∃ ℓ :
              ((F.outer ε s hε hs φ).toSuccRightProjectionOuter).NativeFoldedVertex q →
                LongCodeValue q,
              1 - ε - longCodeDictatorCompletenessLoss q ρ
                ≤ (((F.outer ε s hε hs φ).toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ) ∧
          (¬ IsYes φ →
            ∀ ℓ :
              ((F.outer ε s hε hs φ).toSuccRightProjectionOuter).NativeFoldedVertex q →
                LongCodeValue q,
              (((F.outer ε s hε hs φ).toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
                ≤
              (qaryGaussianBenchmark q r + η) +
                (1 - (qaryGaussianBenchmark q r + η)) * ν) := by
  rcases F.rightDegreeBound ε s hε hs with ⟨B, hB⟩
  let G := F.outer ε s hε hs φ
  have hcompiler :=
    G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_uniformProductOverlap_mixture
      (q := q) (ρ := ρ) (r := r) (η := η) (ν := ν)
      (epsOut := ε) (s := s) (B := B)
      hρ0 hρ1 hη Hprod (hB φ) (le_of_lt hε)
  rcases hcompiler with ⟨Lblock, Θ, hΘ_pos, hmain⟩
  refine ⟨B, Lblock, Θ, hΘ_pos, ?_⟩
  intro NU NV hNU hNV hbudget hτ_le_one
  have hbranches := hmain hNU hNV hbudget hτ_le_one
  constructor
  · intro hyes
    exact hbranches.1 (F.completeness ε s hε hs φ hyes)
  · intro hno
    exact hbranches.2 (F.soundness ε s hε hs φ hno)

end AffineProjectionOuterGapReductionFamily

end

end UniqueGames.ConstantRegime
