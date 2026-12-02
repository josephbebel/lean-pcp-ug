import UniqueGames.InfluenceList.Projection.LabelCoverSampler
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Outer

/-!
# Affine projection outers as bipartite projection outers

This file connects the existing affine-projection PCP/Label-Cover spine to the
new bipartite `ProjectionOuter` interface used by the projection-aware Mossel
compiler.  The affine label spaces are finite, so we coordinatize them by
`Fin (Fintype.card ...)`; the edge maps are then ordinary finite projections.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionOuter

variable {q deg : ℕ} [NeZero q] (G : AffineProjectionOuter q deg)

/-- Number of left affine labels, used as the left long-code coordinate count. -/
abbrev leftCoordCard : ℕ :=
  Fintype.card (AffineLabelSpace q G.a)

/-- Number of right affine labels, used as the right long-code coordinate count. -/
abbrev rightCoordCard : ℕ :=
  Fintype.card (AffineLabelSpace q G.b)

/-- The left affine label space is nonempty, hence has positive cardinality. -/
theorem leftCoordCard_pos : 0 < G.leftCoordCard := by
  unfold leftCoordCard AffineLabelSpace
  exact Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩

/-- The right affine label space is nonempty, hence has positive cardinality. -/
theorem rightCoordCard_pos : 0 < G.rightCoordCard := by
  unfold rightCoordCard AffineLabelSpace
  exact Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩

instance instNeZeroLeftCoordCard : NeZero G.leftCoordCard :=
  ⟨Nat.ne_of_gt G.leftCoordCard_pos⟩

instance instNeZeroRightCoordCard : NeZero G.rightCoordCard :=
  ⟨Nat.ne_of_gt G.rightCoordCard_pos⟩

/-- Interpret a left finite coordinate as an affine left label. -/
def leftFinToLabel : Fin G.leftCoordCard ≃ AffineLabelSpace q G.a :=
  (Fintype.equivFin (AffineLabelSpace q G.a)).symm

/-- Interpret a right finite coordinate as an affine right label. -/
def rightFinToLabel : Fin G.rightCoordCard ≃ AffineLabelSpace q G.b :=
  (Fintype.equivFin (AffineLabelSpace q G.b)).symm

/-- Convert a left affine label to its finite coordinate. -/
def leftLabelToFin (x : AffineLabelSpace q G.a) : Fin G.leftCoordCard :=
  (G.leftFinToLabel).symm x

/-- Convert a right affine label to its finite coordinate. -/
def rightLabelToFin (y : AffineLabelSpace q G.b) : Fin G.rightCoordCard :=
  (G.rightFinToLabel).symm y

@[simp]
theorem leftFinToLabel_leftLabelToFin (x : AffineLabelSpace q G.a) :
    G.leftFinToLabel (G.leftLabelToFin x) = x := by
  simp [leftLabelToFin, leftFinToLabel]

@[simp]
theorem rightFinToLabel_rightLabelToFin (y : AffineLabelSpace q G.b) :
    G.rightFinToLabel (G.rightLabelToFin y) = y := by
  simp [rightLabelToFin, rightFinToLabel]

@[simp]
theorem leftLabelToFin_leftFinToLabel (i : Fin G.leftCoordCard) :
    G.leftLabelToFin (G.leftFinToLabel i) = i := by
  simp [leftLabelToFin, leftFinToLabel]

@[simp]
theorem rightLabelToFin_rightFinToLabel (j : Fin G.rightCoordCard) :
    G.rightLabelToFin (G.rightFinToLabel j) = j := by
  simp [rightLabelToFin, rightFinToLabel]

/--
The finite projection induced by an affine projection edge after coordinatizing
the left and right affine label spaces.
-/
def finiteProjection (u : G.U) (k : Fin deg) :
    Fin G.leftCoordCard → Fin G.rightCoordCard :=
  fun i => G.rightLabelToFin ((G.proj u k).eval (G.leftFinToLabel i))

/--
The affine projection outer as a finite bipartite projection outer.  We record
the coarse but uniform multiplicity bound `leftCoordCard`, which is enough for
the projection-list soundness thresholding argument.
-/
def toProjectionOuter [Nonempty G.U] [NeZero deg] :
    ProjectionOuter G.leftCoordCard G.rightCoordCard G.leftCoordCard where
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
  proj := fun e => G.finiteProjection e.1 e.2
  multiplicity := by
    intro e j
    have hcard :
        (Finset.univ.filter fun i : Fin G.leftCoordCard =>
          G.finiteProjection e.1 e.2 i = j).card
          ≤ Fintype.card (Fin G.leftCoordCard) :=
      Finset.card_le_univ _
    simpa using hcard

/-- Convert a deterministic affine left labeling to finite coordinates. -/
def leftLabelingToFin (labU : G.LeftLabeling) :
    G.U → Fin G.leftCoordCard :=
  fun u => G.leftLabelToFin (labU u)

/-- Convert a deterministic affine right labeling to finite coordinates. -/
def rightLabelingToFin (labV : G.RightLabeling) :
    G.V → Fin G.rightCoordCard :=
  fun v => G.rightLabelToFin (labV v)

/-- Convert a deterministic finite left labeling back to affine labels. -/
def finLeftLabelingToAffine (labU : G.U → Fin G.leftCoordCard) :
    G.LeftLabeling :=
  fun u => G.leftFinToLabel (labU u)

/-- Convert a deterministic finite right labeling back to affine labels. -/
def finRightLabelingToAffine (labV : G.V → Fin G.rightCoordCard) :
    G.RightLabeling :=
  fun v => G.rightFinToLabel (labV v)

/-- Finite-coordinate edge satisfaction is exactly affine edge satisfaction. -/
theorem toProjectionOuter_edgeSatisfied_iff
    [Nonempty G.U] [NeZero deg]
    (labU : G.LeftLabeling) (labV : G.RightLabeling) (u : G.U) (k : Fin deg) :
    (G.toProjectionOuter).edgeSatisfied
        (G.leftLabelingToFin labU) (G.rightLabelingToFin labV) (u, k)
      ↔
    (G.proj u k).eval (labU u) = labV (G.edgeVertex u k) := by
  constructor
  · intro h
    have h' := congrArg G.rightFinToLabel h
    simpa [ProjectionOuter.edgeSatisfied, toProjectionOuter, finiteProjection,
      leftLabelingToFin, rightLabelingToFin, leftLabelToFin, rightLabelToFin] using h'
  · intro h
    simp [ProjectionOuter.edgeSatisfied, toProjectionOuter, finiteProjection,
      leftLabelingToFin, rightLabelingToFin, leftLabelToFin, rightLabelToFin, h]

/-- Finite-coordinate edge satisfaction converts back to affine edge satisfaction. -/
theorem toProjectionOuter_edgeSatisfied_iff_of_fin
    [Nonempty G.U] [NeZero deg]
    (labU : G.U → Fin G.leftCoordCard) (labV : G.V → Fin G.rightCoordCard)
    (u : G.U) (k : Fin deg) :
    (G.toProjectionOuter).edgeSatisfied labU labV (u, k)
      ↔
    (G.proj u k).eval (G.leftFinToLabel (labU u))
        =
      G.rightFinToLabel (labV (G.edgeVertex u k)) := by
  constructor
  · intro h
    have h' := congrArg G.rightFinToLabel h
    simpa [ProjectionOuter.edgeSatisfied, toProjectionOuter, finiteProjection] using h'
  · intro h
    have h' := congrArg G.rightLabelToFin h
    simpa [ProjectionOuter.edgeSatisfied, toProjectionOuter, finiteProjection] using h'

/-- Deterministic value is preserved by the affine-to-projection bridge. -/
theorem toProjectionOuter_value_eq
    [Nonempty G.U] [NeZero deg]
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    (G.toProjectionOuter).value
        (G.leftLabelingToFin labU) (G.rightLabelingToFin labV)
      =
    G.value labU labV := by
  classical
  unfold ProjectionOuter.value value edgeSatisfied
  apply avg_congr
  intro uk
  have hiff := G.toProjectionOuter_edgeSatisfied_iff labU labV uk.1 uk.2
  by_cases hproj :
      (G.toProjectionOuter).edgeSatisfied
        (G.leftLabelingToFin labU) (G.rightLabelingToFin labV) uk
  · have haff := hiff.mp hproj
    simp [hproj, haff]
  · have haff : (G.proj uk.1 uk.2).eval (labU uk.1) ≠
        labV (G.edgeVertex uk.1 uk.2) := by
      intro h
      exact hproj (hiff.mpr h)
    simp [hproj, haff]

/-- Deterministic finite-coordinate value converts back to affine value. -/
theorem toProjectionOuter_value_eq_of_fin
    [Nonempty G.U] [NeZero deg]
    (labU : G.U → Fin G.leftCoordCard) (labV : G.V → Fin G.rightCoordCard) :
    (G.toProjectionOuter).value labU labV
      =
    G.value (G.finLeftLabelingToAffine labU) (G.finRightLabelingToAffine labV) := by
  classical
  unfold ProjectionOuter.value value edgeSatisfied
  apply avg_congr
  intro uk
  have hiff := G.toProjectionOuter_edgeSatisfied_iff_of_fin labU labV uk.1 uk.2
  by_cases hproj : (G.toProjectionOuter).edgeSatisfied labU labV uk
  · have haff := hiff.mp hproj
    simp [hproj, haff, finLeftLabelingToAffine, finRightLabelingToAffine]
  · have haff :
        (G.proj uk.1 uk.2).eval (G.leftFinToLabel (labU uk.1)) ≠
          G.rightFinToLabel (labV (G.edgeVertex uk.1 uk.2)) := by
      intro h
      exact hproj (hiff.mpr h)
    simp [hproj, haff, finLeftLabelingToAffine, finRightLabelingToAffine]

/-- Convert finite left lists to affine left lists. -/
def leftFinListsToAffine
    (LU : G.U → Finset (Fin G.leftCoordCard)) :
    G.U → Finset (AffineLabelSpace q G.a) :=
  fun u => (LU u).image G.leftFinToLabel

/-- Convert finite right lists to affine right lists. -/
def rightFinListsToAffine
    (LV : G.V → Finset (Fin G.rightCoordCard)) :
    G.V → Finset (AffineLabelSpace q G.b) :=
  fun v => (LV v).image G.rightFinToLabel

/-- Projection-list satisfaction is exactly affine-list satisfaction under the coordinate bridge. -/
theorem toProjectionOuter_listSatisfied_iff
    [Nonempty G.U] [NeZero deg]
    (LU : G.U → Finset (Fin G.leftCoordCard))
    (LV : G.V → Finset (Fin G.rightCoordCard))
    (u : G.U) (k : Fin deg) :
    (G.toProjectionOuter).listSatisfied LU LV (u, k)
      ↔
    G.listSatisfied
      (G.leftFinListsToAffine LU) (G.rightFinListsToAffine LV) u k := by
  constructor
  · rintro ⟨i, hi, hproj_mem⟩
    refine ⟨G.leftFinToLabel i, ?_, G.rightFinToLabel (G.finiteProjection u k i), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · exact Finset.mem_image.mpr ⟨G.finiteProjection u k i, hproj_mem, rfl⟩
    · simp [finiteProjection]
  · rintro ⟨lamU, hlamU, lamV, hlamV, hmap⟩
    rcases Finset.mem_image.mp hlamU with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hlamV with ⟨j, hj, rfl⟩
    refine ⟨i, hi, ?_⟩
    have hproj : G.finiteProjection u k i = j := by
      have h' := congrArg G.rightLabelToFin hmap
      simpa [finiteProjection] using h'
    change G.finiteProjection u k i ∈ LV (G.edgeVertex u k)
    simpa [hproj] using hj

/-- List value is preserved by the affine-to-projection bridge. -/
theorem toProjectionOuter_listValue_eq
    [Nonempty G.U] [NeZero deg]
    (LU : G.U → Finset (Fin G.leftCoordCard))
    (LV : G.V → Finset (Fin G.rightCoordCard)) :
    (G.toProjectionOuter).listValue LU LV
      =
    G.listValue (G.leftFinListsToAffine LU) (G.rightFinListsToAffine LV) := by
  classical
  unfold ProjectionOuter.listValue listValue
  apply avg_congr
  intro uk
  have hiff := G.toProjectionOuter_listSatisfied_iff LU LV uk.1 uk.2
  by_cases hproj : (G.toProjectionOuter).listSatisfied LU LV uk
  · have haff := hiff.mp hproj
    simp [hproj, haff]
  · have haff :
        ¬ G.listSatisfied
          (G.leftFinListsToAffine LU) (G.rightFinListsToAffine LV) uk.1 uk.2 := by
      intro h
      exact hproj (hiff.mpr h)
    simp [hproj, haff]

/-- Affine list soundness transfers to the finite projection outer. -/
theorem toProjectionOuter_listSound
    [Nonempty G.U] [NeZero deg] {NU NV : ℕ} {ν : ℝ}
    (hSound : G.ListSound NU NV ν) :
    (G.toProjectionOuter).ListSound NU NV ν := by
  classical
  intro LU LV hLU hLV
  have hLU_aff :
      ∀ u, ((G.leftFinListsToAffine LU) u).card ≤ NU := by
    intro u
    exact le_trans Finset.card_image_le (hLU u)
  have hLV_aff :
      ∀ v, ((G.rightFinListsToAffine LV) v).card ≤ NV := by
    intro v
    exact le_trans Finset.card_image_le (hLV v)
  calc
    (G.toProjectionOuter).listValue LU LV
        =
      G.listValue (G.leftFinListsToAffine LU) (G.rightFinListsToAffine LV) :=
        G.toProjectionOuter_listValue_eq LU LV
    _ ≤ ν := hSound _ _ hLU_aff hLV_aff

/--
Ordinary affine soundness gives bounded-list soundness for the finite
projection outer, via the existing affine ordinary-to-list theorem.
-/
theorem toProjectionOuter_listSound_of_affineOrdinarySound
    [Nonempty G.U] [NeZero deg] (NU NV : ℕ) {s ν : ℝ}
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hbudget : (NU : ℝ) * (NV : ℝ) * s ≤ ν) :
    (G.toProjectionOuter).ListSound NU NV ν :=
  G.toProjectionOuter_listSound
    (AffineProjectionOuter.ListSound.of_ordinarySound
      (G := G) NU NV hSound hbudget)

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
