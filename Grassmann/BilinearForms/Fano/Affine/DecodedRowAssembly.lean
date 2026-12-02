import Grassmann.BilinearForms.Fano.Affine.SemanticConflictCharge

/-!
# Exact row alignment after affine Fano decoding

The disagreement between the semantic active pattern and the decoded row functional `a` takes
only the values `2k/21`, where `k` is the number of selected semantic extension lines missed by
`a` (`fanoAffineJointActivePatternDisagreementRate_eq_missCount`). So a disagreement below `2/21`
is zero, and then the local row directions are aligned with `a`
(`FanoAffineDecodedRowAlignment`): if `a = 0` every semantic plane cross is rowless, and otherwise
the plane `a^⊥` is rowless and every other plane `n` has as row direction the restriction of `a`.
Rowless plane crosses are pure column sketches and extend to pure-column crosses on `F₂^{3×q}`
that agree with the overlap sketches. The main result
`exists_fanoAffineLocalCrosses_with_exactDecodedRowAlignment_and_jointError` gives, when
`2700 · 2^q · (42 · highRankTail g)^{1/4} < 2/21`, local crosses with this alignment and with the
joint overlap and slice error bounds.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The perpendicular operation on nonzero binary two-vectors is injective. -/
theorem perpendicularTwoVector_injective :
    Function.Injective perpendicularTwoVector := by
  intro u v huv
  apply Subtype.ext
  have hvalues : (perpendicularTwoVector u).1 = (perpendicularTwoVector v).1 :=
    congrArg Subtype.val huv
  funext i
  fin_cases i
  · have hi := congrFun hvalues 1
    simpa [perpendicularTwoVector] using hi
  · have hi := congrFun hvalues 0
    simpa [perpendicularTwoVector] using hi

/-- The decoder disagreement is a multiple of `2/21`, so if it is less than `2/21` it is zero. -/
theorem decodedActivePatternDisagreementRate_eq_zero_of_lt_two_div_twenty_one
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (herror :
      fanoAffineJointActivePatternDisagreementRate g localCross
          (fanoAffineJointDecodedRowNormal g localCross) < (2 : ℝ) / 21) :
    fanoAffineJointActivePatternDisagreementRate g localCross
        (fanoAffineJointDecodedRowNormal g localCross) = 0 := by
  let misses := fanoExplicitLineMissCount
    (fanoSemanticLineConfig g localCross)
    (fanoVectorCode (fanoAffineJointDecodedRowNormal g localCross))
  have hformula := fanoAffineJointActivePatternDisagreementRate_eq_missCount
    g localCross (fanoAffineJointDecodedRowNormal g localCross)
  have hmisses : misses = 0 := by
    by_contra hne
    have honeNat : 1 ≤ misses := Nat.one_le_iff_ne_zero.mpr hne
    have honeReal : (1 : ℝ) ≤ (misses : ℝ) := by
      exact_mod_cast honeNat
    rw [hformula] at herror
    change 2 * (misses : ℝ) / 21 < (2 : ℝ) / 21 at herror
    linarith
  rw [hformula]
  change 2 * (misses : ℝ) / 21 = 0
  rw [hmisses]
  norm_num

/-- If the decoder disagreement is zero, a point `x` of a plane is semantically active iff
`⟨a, x⟩ = 1` for the decoded row functional `a`. -/
theorem semanticActive_iff_decodedRowActive_of_decodedError_eq_zero
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (herror :
      fanoAffineJointActivePatternDisagreementRate g localCross
        (fanoAffineJointDecodedRowNormal g localCross) = 0)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    x ∈ fanoAffineJointSemanticActivePoints g localCross n ↔
      dotProduct (fanoAffineJointDecodedRowNormal g localCross) x.1.1 = 1 := by
  let a := fanoAffineJointDecodedRowNormal g localCross
  let planeError : NonzeroVector 3 → ℝ := fun m ↦
    Probability.avg (fun y : FanoPlanePoint m ↦
      if (y ∈ fanoAffineJointSemanticActivePoints g localCross m) ≠
          (dotProduct a y.1.1 = 1) then 1 else 0)
  have hplaneNonneg : ∀ m, 0 ≤ planeError m := by
    intro m
    unfold planeError
    apply Probability.avg_nonneg
    intro y
    split <;> norm_num
  have hplaneZero : ∀ m, planeError m = 0 := by
    apply (Probability.avg_eq_zero_iff_of_nonneg planeError hplaneNonneg).mp
    exact herror
  have hpointNonneg : ∀ y : FanoPlanePoint n,
      0 ≤ (if (y ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
          (dotProduct a y.1.1 = 1) then 1 else 0 : ℝ) := by
    intro y
    split <;> norm_num
  have hpointZero : ∀ y : FanoPlanePoint n,
      (if (y ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
          (dotProduct a y.1.1 = 1) then 1 else 0 : ℝ) = 0 := by
    apply (Probability.avg_eq_zero_iff_of_nonneg _ hpointNonneg).mp
    exact hplaneZero n
  change x ∈ fanoAffineJointSemanticActivePoints g localCross n ↔
    dotProduct a x.1.1 = 1
  by_contra hnot
  have hne :
      (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
        (dotProduct a x.1.1 = 1) := by
    intro heq
    exact hnot (Iff.of_eq heq)
  have hxzero := hpointZero x
  rw [ite_eq_left hne] at hxzero
  norm_num at hxzero

/-- For `n ≠ a`, a point `x` of the plane `n` satisfies `⟨a, x⟩ = 1` iff it is not the common
point of the planes `n` and `a`. -/
theorem dotProduct_eq_one_iff_ne_fanoPlaneCommonPoint
    (n a : NonzeroVector 3) (hna : n ≠ a) (x : FanoPlanePoint n) :
    dotProduct a.1 x.1.1 = 1 ↔ x.1 ≠ fanoPlaneCommonPoint n a hna := by
  constructor
  · intro hone heq
    have hzero : dotProduct a.1 (fanoPlaneCommonPoint n a hna).1 = 0 :=
      (mem_fanoPlane_iff a _).mp (fanoPlaneCommonPoint_mem_right n a hna)
    have honeCommon : dotProduct a.1 (fanoPlaneCommonPoint n a hna).1 = 1 := by
      rw [← heq]
      exact hone
    exact zero_ne_one (hzero.symm.trans honeCommon)
  · intro hne
    rcases f2_eq_zero_or_one (dotProduct a.1 x.1.1) with hzero | hone
    · have hxa : x.1.1 ∈ fanoPlane a := (mem_fanoPlane_iff a _).mpr hzero
      exact False.elim (hne (eq_fanoPlaneCommonPoint_of_mem n a x.1 hna x.2 hxa))
    · exact hone

/-- A generalized cross with no row direction agrees pointwise with a pure column sketch. A row
sketch with zero direction is a constant column sketch, and a mixed cross always has a row
direction. -/
theorem Cross.exists_columnSketch_eq_of_rowDirection_eq_none
    {p q : ℕ} (G : Cross p q) (hrow : G.rowDirection? = none) :
    ∃ (v : Fin q → F2) (psi : (Fin p → F2) → Sign),
      ∀ T, G T = Cross.columnSketch v psi T := by
  cases G with
  | rowSketch u phi =>
      by_cases hu : u = 0
      · refine ⟨0, fun _ ↦ phi 0, ?_⟩
        intro T
        simp [Cross.eval, hu, rowReadout]
      · simp [Cross.rowDirection?, hu] at hrow
  | columnSketch v psi =>
      exact ⟨v, psi, fun _ ↦ rfl⟩
  | mixedCross u v hu hv sigma phi psi =>
      simp [Cross.rowDirection?] at hrow

/-- Extension of a column label `psi` on `F₂²` to `F₂³` along the affine Fano slice based at
`T₀`: a vector `y` with `y + T₀ v` in the plane `n` gets the label of its plane coordinates, and
every other `y` gets the value `1`. Only the values on the slice matter. -/
def fanoAffineColumnSketchExtension {q : ℕ}
    (n : NonzeroVector 3) (T₀ : MatrixSpace 3 q) (v : Fin q → F2)
    (psi : (Fin 2 → F2) → Sign) (y : Fin 3 → F2) : Sign :=
  if h : y + columnReadout T₀ v ∈ fanoPlane n then
    psi ((fanoPlaneCoordinateEquiv n).symm
      ⟨y + columnReadout T₀ v, h⟩)
  else
    ⟨1, Or.inr rfl⟩

/-- The pure-column cross on `F₂^{3×q}` obtained by extending a local column sketch `(v, psi)`
of the plane `n` along its jointly selected affine slice. -/
def fanoAffineJointAmbientColumnExtension {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (v : Fin q → F2)
    (psi : (Fin 2 → F2) → Sign) : Cross 3 q :=
  Cross.columnSketch v
    (fanoAffineColumnSketchExtension n
      (fanoAffineJointAmbientPoint g localCross +
        (fanoPlaneFrame n).1 *
          fanoAffineJointSelectedPlaneCoordinate g localCross n)
      v psi)

/-- On an affine Fano slice, adding the base column readout `T₀ v` to the column readout gives
the plane-coordinate embedding of the local column readout. -/
theorem columnReadout_affineFanoSlice_add_base
    {q : ℕ} (n : NonzeroVector 3) (T₀ : MatrixSpace 3 q)
    (Z : MatrixSpace 2 q) (v : Fin q → F2) :
    columnReadout (T₀ + (fanoPlaneFrame n).1 * Z) v + columnReadout T₀ v =
      fanoPlaneCoordinateEmbedding n (columnReadout Z v) := by
  rw [columnReadout_add]
  have hmul :
      columnReadout ((fanoPlaneFrame n).1 * Z) v =
        fanoPlaneCoordinateEmbedding n (columnReadout Z v) := by
    calc
      columnReadout ((fanoPlaneFrame n).1 * Z) v =
          columnReadout (fanoPlaneFrame n).1 (columnReadout Z v) :=
        (Matrix.mulVec_mulVec v (fanoPlaneFrame n).1 Z).symm
      _ = twoRowVectorLift (fanoPlaneFrame n) (columnReadout Z v) := rfl
      _ = fanoPlaneCoordinateEmbedding n (columnReadout Z v) :=
        twoRowVectorLift_fanoPlaneFrame n (columnReadout Z v)
  rw [hmul]
  ext i
  change columnReadout T₀ v i +
      fanoPlaneCoordinateEmbedding n (columnReadout Z v) i +
        columnReadout T₀ v i =
    fanoPlaneCoordinateEmbedding n (columnReadout Z v) i
  calc
    _ = columnReadout T₀ v i + columnReadout T₀ v i +
        fanoPlaneCoordinateEmbedding n (columnReadout Z v) i := by
      abel
    _ = _ := by
      rw [f2_add_self, zero_add]

/-- On the affine Fano slice, the extended pure-column cross agrees with the local pure-column
sketch. -/
theorem fanoAffineColumnSketchExtension_apply
    {q : ℕ} (n : NonzeroVector 3) (T₀ : MatrixSpace 3 q)
    (v : Fin q → F2) (psi : (Fin 2 → F2) → Sign)
    (Z : MatrixSpace 2 q) :
    Cross.columnSketch v (fanoAffineColumnSketchExtension n T₀ v psi)
        (T₀ + (fanoPlaneFrame n).1 * Z) =
      Cross.columnSketch v psi Z := by
  have hread := columnReadout_affineFanoSlice_add_base n T₀ Z v
  simp only [Cross.eval]
  unfold fanoAffineColumnSketchExtension
  rw [dite_eq_left]
  · congr 1
    apply (fanoPlaneCoordinateEquiv n).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    exact hread
  · rw [hread]
    exact (fanoPlaneCoordinateEquiv n (columnReadout Z v)).property

/-- If the semantic cross of plane `n` is the column sketch `(v, psi)`, the extended pure-column
cross agrees with the selected overlap sketch of `n` on the line through every point of `n`. -/
theorem fanoAffineColumnSketchExtension_overlap_apply
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (v : Fin q → F2)
    (psi : (Fin 2 → F2) → Sign)
    (hrepresentation : ∀ Z,
      fanoAffineJointSemanticPlaneCross g localCross n Z =
        Cross.columnSketch v psi Z)
    (x : FanoPlanePoint n) (z : Fin q → F2) :
    let T := fanoAffineJointAmbientPoint g localCross
    let X := fanoAffineJointSelectedPlaneCoordinate g localCross n
    Cross.columnSketch v
        (fanoAffineColumnSketchExtension n
          (T + (fanoPlaneFrame n).1 * X) v psi)
        (T + outerProduct x.1.1 z) =
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n x z := by
  let T := fanoAffineJointAmbientPoint g localCross
  let X := fanoAffineJointSelectedPlaneCoordinate g localCross n
  let plane := (fanoPlaneFrame n).1 * X
  let line := outerProduct x.1.1 z
  have hplaneSelf : plane + plane = 0 := by
    ext i j
    simp [plane, f2_add_self]
  have hmatrix :
      (T + plane) + (fanoPlaneFrame n).1 *
          (X + outerProduct (fanoPlanePointCoordinate n x).1 z) =
        T + line := by
    rw [Matrix.mul_add, fanoPlaneFrame_mul_pointOuterProduct]
    change (T + plane) + (plane + line) = T + line
    calc
      (T + plane) + (plane + line) = T + (plane + plane) + line := by
        abel
      _ = T + line := by
        rw [hplaneSelf, add_zero]
  have hext := fanoAffineColumnSketchExtension_apply n (T + plane) v psi
    (X + outerProduct (fanoPlanePointCoordinate n x).1 z)
  rw [hmatrix] at hext
  calc
    Cross.columnSketch v
        (fanoAffineColumnSketchExtension n (T + plane) v psi)
        (T + line) =
        Cross.columnSketch v psi
          (X + outerProduct (fanoPlanePointCoordinate n x).1 z) := hext
    _ = fanoAffineJointSemanticPlaneCross g localCross n
          (X + outerProduct (fanoPlanePointCoordinate n x).1 z) :=
      (hrepresentation _).symm
    _ = fanoAffineJointSemanticPlaneOverlapSketch g localCross n x z := rfl
    _ = fanoAffineJointSelectedPlaneOverlapSketch g localCross n x z :=
      congrFun
        (fanoAffineJointSemanticPlaneOverlapSketch_eq_selected
          g localCross n x) z

/-- Row alignment with the decoded row functional `a`: either `a = 0` and every semantic plane
cross is rowless, or `a ≠ 0`, the semantic cross of the plane `a^⊥` is rowless, and every other
plane `n` has as row direction the restriction of `a` to `n`. -/
def FanoAffineDecodedRowAlignment
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : Prop :=
  let a := fanoAffineJointDecodedRowNormal g localCross
  (a = 0 ∧ ∀ n : NonzeroVector 3,
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none) ∨
    ∃ ha : a ≠ 0,
      (fanoAffineJointSemanticPlaneCross g localCross ⟨a, ha⟩).rowDirection? = none ∧
      ∀ (n : NonzeroVector 3) (hna : n ≠ ⟨a, ha⟩),
        (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
          some (fanoPlaneRestrictedRowDirection n ⟨a, ha⟩ hna)

/-- If the decoder disagreement is zero, the semantic plane crosses are row-aligned with the
decoded functional. -/
theorem fanoAffineDecodedRowAlignment_of_decodedError_eq_zero
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (herror :
      fanoAffineJointActivePatternDisagreementRate g localCross
        (fanoAffineJointDecodedRowNormal g localCross) = 0) :
    FanoAffineDecodedRowAlignment g localCross := by
  let a := fanoAffineJointDecodedRowNormal g localCross
  have hmatch : ∀ (n : NonzeroVector 3) (x : FanoPlanePoint n),
      x ∈ fanoAffineJointSemanticActivePoints g localCross n ↔
        dotProduct a x.1.1 = 1 := by
    intro n x
    exact semanticActive_iff_decodedRowActive_of_decodedError_eq_zero
      g localCross herror n x
  unfold FanoAffineDecodedRowAlignment
  change (a = 0 ∧ ∀ n : NonzeroVector 3,
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none) ∨
    ∃ ha : a ≠ 0,
      (fanoAffineJointSemanticPlaneCross g localCross ⟨a, ha⟩).rowDirection? = none ∧
      ∀ (n : NonzeroVector 3) (hna : n ≠ ⟨a, ha⟩),
        (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
          some (fanoPlaneRestrictedRowDirection n ⟨a, ha⟩ hna)
  by_cases haZero : a = 0
  · left
    refine ⟨haZero, ?_⟩
    intro n
    cases hrow : (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? with
    | none => rfl
    | some u =>
        have hactive := fanoAffineJointSemanticActivePoints_eq_erase_perpendicular
          g localCross n u hrow
        have hempty : fanoAffineJointSemanticActivePoints g localCross n = ∅ := by
          ext x
          rw [hmatch n x, haZero]
          simp
        rw [hempty] at hactive
        have hcard := congrArg Finset.card hactive
        rw [Finset.card_empty, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, card_fanoPlanePoint] at hcard
        norm_num at hcard
  · right
    refine ⟨haZero, ?_, ?_⟩
    · let aVector : NonzeroVector 3 := ⟨a, haZero⟩
      cases hrow :
          (fanoAffineJointSemanticPlaneCross g localCross aVector).rowDirection? with
      | none => rfl
      | some u =>
          have hactive := fanoAffineJointSemanticActivePoints_eq_erase_perpendicular
            g localCross aVector u hrow
          have hempty :
              fanoAffineJointSemanticActivePoints g localCross aVector = ∅ := by
            ext x
            rw [hmatch aVector x]
            have hxZero : dotProduct a x.1.1 = 0 :=
              (mem_fanoPlane_iff aVector _).mp x.2
            simp [hxZero]
          rw [hempty] at hactive
          have hcard := congrArg Finset.card hactive
          rw [Finset.card_empty, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, card_fanoPlanePoint] at hcard
          norm_num at hcard
    · intro n hna
      let aVector : NonzeroVector 3 := ⟨a, haZero⟩
      obtain ⟨y, hy⟩ := fanoPairFunctional_surjective hna (0, 1)
      have hyn : dotProduct n.1 y = 0 := congrArg Prod.fst hy
      have hya : dotProduct a y = 1 := congrArg Prod.snd hy
      have hyNonzero : y ≠ 0 := by
        intro hyZero
        rw [hyZero] at hya
        simp [dotProduct] at hya
      let x : FanoPlanePoint n :=
        ⟨⟨y, hyNonzero⟩, (mem_fanoPlane_iff n y).mpr hyn⟩
      have hxActive : x ∈ fanoAffineJointSemanticActivePoints g localCross n :=
        (hmatch n x).mpr hya
      cases hrow : (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? with
      | none =>
          have hempty :=
            fanoAffineJointSemanticActivePoints_eq_empty_of_rowDirection_eq_none
              g localCross n hrow
          rw [hempty] at hxActive
          simp at hxActive
      | some u =>
          have hlocal := fanoAffineJointSemanticActivePoints_eq_erase_perpendicular
            g localCross n u hrow
          let commonPoint : FanoPlanePoint n :=
            ⟨fanoPlaneCommonPoint n aVector hna,
              fanoPlaneCommonPoint_mem_left n aVector hna⟩
          have htarget : fanoAffineJointSemanticActivePoints g localCross n =
              Finset.univ.erase commonPoint := by
            ext z
            rw [hmatch n z, Finset.mem_erase]
            simp only [Finset.mem_univ, and_true]
            change dotProduct aVector.1 z.1.1 = 1 ↔
              z ≠ commonPoint
            constructor
            · intro hactive hpoint
              have hne :=
                (dotProduct_eq_one_iff_ne_fanoPlaneCommonPoint
                  n aVector hna z).mp hactive
              exact hne (congrArg Subtype.val hpoint)
            · intro hpoint
              apply (dotProduct_eq_one_iff_ne_fanoPlaneCommonPoint
                n aVector hna z).mpr
              intro hval
              apply hpoint
              apply Subtype.ext
              exact hval
          have herase :
              Finset.univ.erase
                  (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u)) =
                Finset.univ.erase commonPoint :=
            hlocal.symm.trans htarget
          have hpoint := (Finset.erase_inj Finset.univ (Finset.mem_univ _)).mp herase
          have htargetPoint :
              fanoPlanePointCoordinateEquiv n
                  (perpendicularTwoVector
                    (fanoPlaneRestrictedRowDirection n aVector hna)) =
                ⟨fanoPlaneCommonPoint n aVector hna,
                  fanoPlaneCommonPoint_mem_left n aVector hna⟩ := by
            apply Subtype.ext
            exact fanoPlanePointCoordinateEquiv_perpendicular_restrictedRowDirection
              n aVector hna
          have hperpendicular :
              perpendicularTwoVector u = perpendicularTwoVector
                (fanoPlaneRestrictedRowDirection n aVector hna) := by
            apply (fanoPlanePointCoordinateEquiv n).injective
            exact hpoint.trans htargetPoint.symm
          have hu : u = fanoPlaneRestrictedRowDirection n aVector hna :=
            perpendicularTwoVector_injective hperpendicular
          exact congrArg some hu

/-- Under row alignment, either `a = 0` and every semantic plane cross is a pure column sketch,
or `a ≠ 0`, the semantic cross of the plane `a^⊥` is a pure column sketch, and every other plane
has the restriction of `a` as row direction. -/
theorem FanoAffineDecodedRowAlignment.columnSketchAnchorDichotomy
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross) :
    let a := fanoAffineJointDecodedRowNormal g localCross
    (a = 0 ∧ ∀ n : NonzeroVector 3,
        ∃ (v : Fin q → F2) (psi : (Fin 2 → F2) → Sign),
          ∀ T, fanoAffineJointSemanticPlaneCross g localCross n T =
            Cross.columnSketch v psi T) ∨
      ∃ (ha : a ≠ 0) (v : Fin q → F2) (psi : (Fin 2 → F2) → Sign),
        (∀ T, fanoAffineJointSemanticPlaneCross g localCross ⟨a, ha⟩ T =
          Cross.columnSketch v psi T) ∧
        ∀ (n : NonzeroVector 3) (hna : n ≠ ⟨a, ha⟩),
          (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
            some (fanoPlaneRestrictedRowDirection n ⟨a, ha⟩ hna) := by
  unfold FanoAffineDecodedRowAlignment at halignment
  rcases halignment with ⟨ha, hallRowless⟩ | ⟨ha, hanchorRowless, hothers⟩
  · left
    refine ⟨ha, ?_⟩
    intro n
    exact Cross.exists_columnSketch_eq_of_rowDirection_eq_none
      (fanoAffineJointSemanticPlaneCross g localCross n) (hallRowless n)
  · right
    obtain ⟨v, psi, hanchor⟩ :=
      Cross.exists_columnSketch_eq_of_rowDirection_eq_none
        (fanoAffineJointSemanticPlaneCross g localCross ⟨_, ha⟩) hanchorRowless
    exact ⟨ha, v, psi, hanchor, hothers⟩

/-- Under row alignment, the rowless plane crosses extend to pure-column crosses on
`F₂^{3×q}`, which agree with them on the selected affine slices and with the overlap sketches:
all seven planes if `a = 0`, and the plane `a^⊥` if `a ≠ 0`, with the other six planes having the
restriction of `a` as row direction. -/
theorem FanoAffineDecodedRowAlignment.affineColumnSliceExtensionDichotomy
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross) :
    let a := fanoAffineJointDecodedRowNormal g localCross
    let T₀ := fun n : NonzeroVector 3 ↦
      fanoAffineJointAmbientPoint g localCross +
        (fanoPlaneFrame n).1 *
          fanoAffineJointSelectedPlaneCoordinate g localCross n
    (a = 0 ∧ ∀ n : NonzeroVector 3,
        ∃ (v : Fin q → F2) (psi : (Fin 2 → F2) → Sign),
          (∀ Z,
              Cross.columnSketch v
                  (fanoAffineColumnSketchExtension n (T₀ n) v psi)
                  (T₀ n + (fanoPlaneFrame n).1 * Z) =
                fanoAffineJointSemanticPlaneCross g localCross n Z) ∧
            ∀ (x : FanoPlanePoint n) (z : Fin q → F2),
              Cross.columnSketch v
                  (fanoAffineColumnSketchExtension n (T₀ n) v psi)
                  (fanoAffineJointAmbientPoint g localCross + outerProduct x.1.1 z) =
                fanoAffineJointSelectedPlaneOverlapSketch g localCross n x z) ∨
      ∃ (ha : a ≠ 0) (v : Fin q → F2) (psi : (Fin 2 → F2) → Sign),
        ((∀ Z,
            Cross.columnSketch v
                (fanoAffineColumnSketchExtension ⟨a, ha⟩ (T₀ ⟨a, ha⟩) v psi)
                (T₀ ⟨a, ha⟩ + (fanoPlaneFrame ⟨a, ha⟩).1 * Z) =
              fanoAffineJointSemanticPlaneCross g localCross ⟨a, ha⟩ Z) ∧
          ∀ (x : FanoPlanePoint ⟨a, ha⟩) (z : Fin q → F2),
            Cross.columnSketch v
                (fanoAffineColumnSketchExtension ⟨a, ha⟩ (T₀ ⟨a, ha⟩) v psi)
                (fanoAffineJointAmbientPoint g localCross + outerProduct x.1.1 z) =
              fanoAffineJointSelectedPlaneOverlapSketch
                g localCross ⟨a, ha⟩ x z) ∧
        ∀ (n : NonzeroVector 3) (hna : n ≠ ⟨a, ha⟩),
          (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
            some (fanoPlaneRestrictedRowDirection n ⟨a, ha⟩ hna) := by
  let T₀ := fun n : NonzeroVector 3 ↦
    fanoAffineJointAmbientPoint g localCross +
      (fanoPlaneFrame n).1 *
        fanoAffineJointSelectedPlaneCoordinate g localCross n
  rcases halignment.columnSketchAnchorDichotomy g localCross with
    ⟨ha, hall⟩ | ⟨ha, v, psi, hanchor, hothers⟩
  · left
    refine ⟨ha, ?_⟩
    intro n
    obtain ⟨v, psi, hlocal⟩ := hall n
    refine ⟨v, psi, ?_, ?_⟩
    · intro Z
      exact (fanoAffineColumnSketchExtension_apply n (T₀ n) v psi Z).trans
        (hlocal Z).symm
    · intro x z
      exact fanoAffineColumnSketchExtension_overlap_apply
        g localCross n v psi hlocal x z
  · right
    refine ⟨ha, v, psi, ⟨?_, ?_⟩, hothers⟩
    · intro Z
      exact (fanoAffineColumnSketchExtension_apply
        ⟨_, ha⟩ (T₀ ⟨_, ha⟩) v psi Z).trans (hanchor Z).symm
    · intro x z
      exact fanoAffineColumnSketchExtension_overlap_apply
        g localCross ⟨_, ha⟩ v psi hanchor x z

/-- If `a = 0`, choose a pure-column extension for each of the seven planes. Their pairwise
disagreement on common lines equals that of the selected overlap sketches, so it is at most twice
the joint selected overlap error. -/
theorem FanoAffineDecodedRowAlignment.exists_zeroBranchColumnExtensions_pairwise_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross)
    (hzero : fanoAffineJointDecodedRowNormal g localCross = 0) :
    ∃ (v : NonzeroVector 3 → Fin q → F2)
        (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign),
      (∀ (n : NonzeroVector 3) (Z : MatrixSpace 2 q),
        fanoAffineJointSemanticPlaneCross g localCross n Z =
          Cross.columnSketch (v n) (psi n) Z) ∧
      let extensionFamily :
          (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q :=
        fun n x z ↦
          fanoAffineJointAmbientColumnExtension g localCross n (v n) (psi n)
            (fanoAffineJointAmbientPoint g localCross + outerProduct x.1.1 z)
      fanoAveragePairwiseSketchDisagreement extensionFamily ≤
        2 * fanoAffineJointSelectedOverlapError g localCross := by
  have hallRowless : ∀ n : NonzeroVector 3,
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none := by
    unfold FanoAffineDecodedRowAlignment at halignment
    rcases halignment with ⟨_, hall⟩ | ⟨hnonzero, _⟩
    · exact hall
    · exact False.elim (hnonzero hzero)
  have hexists : ∀ n : NonzeroVector 3,
      ∃ (v : Fin q → F2) (psi : (Fin 2 → F2) → Sign),
        ∀ Z, fanoAffineJointSemanticPlaneCross g localCross n Z =
          Cross.columnSketch v psi Z := by
    intro n
    exact Cross.exists_columnSketch_eq_of_rowDirection_eq_none
      (fanoAffineJointSemanticPlaneCross g localCross n) (hallRowless n)
  choose v psi hrepresentation using hexists
  refine ⟨v, psi, hrepresentation, ?_⟩
  let extensionFamily :
      (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q :=
    fun n x z ↦
      fanoAffineJointAmbientColumnExtension g localCross n (v n) (psi n)
        (fanoAffineJointAmbientPoint g localCross + outerProduct x.1.1 z)
  have hfamily :
      extensionFamily = fanoAffineJointSelectedOverlapFamily g localCross := by
    funext n x z
    unfold extensionFamily fanoAffineJointAmbientColumnExtension
    exact fanoAffineColumnSketchExtension_overlap_apply
      g localCross n (v n) (psi n) (hrepresentation n) x z
  change fanoAveragePairwiseSketchDisagreement extensionFamily ≤
    2 * fanoAffineJointSelectedOverlapError g localCross
  rw [hfamily]
  exact fanoAffineJointSelectedOverlapPairwiseDisagreement_le g localCross

/-- Each of the `63` ordered (point, plane, plane) overlap distances is at most `63` times the
average pairwise disagreement. -/
theorem hammingDistance_fanoLocalLabelAtPoint_le_sixty_three_mul_pairwise
    {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    hammingDistance (fanoLocalLabelAtPoint sketch x n)
        (fanoLocalLabelAtPoint sketch x m) ≤
      63 * fanoAveragePairwiseSketchDisagreement sketch := by
  let distance : FanoPlanesThroughPoint x → ℝ := fun k ↦
    hammingDistance (fanoLocalLabelAtPoint sketch x n)
      (fanoLocalLabelAtPoint sketch x k)
  have hdistanceNonneg : ∀ k, 0 ≤ distance k := by
    intro k
    exact hammingDistance_nonneg _ _
  have hm := Probability.value_le_card_mul_avg_of_nonneg distance hdistanceNonneg m
  rw [card_fanoPlanesThroughPoint] at hm
  have hrowNonneg : ∀ y : FanoPlanesThroughPoint x,
      0 ≤ fanoSketchDisagreementRow sketch x y := by
    intro y
    unfold fanoSketchDisagreementRow
    apply Probability.avg_nonneg
    intro k
    exact hammingDistance_nonneg _ _
  have hn := Probability.value_le_card_mul_avg_of_nonneg
    (fanoSketchDisagreementRow sketch x) hrowNonneg n
  rw [card_fanoPlanesThroughPoint] at hn
  have hpointNonneg : ∀ y : NonzeroVector 3,
      0 ≤ fanoPointPairwiseSketchDisagreement sketch y := by
    intro y
    unfold fanoPointPairwiseSketchDisagreement
    apply Probability.avg_nonneg
    intro k
    unfold fanoSketchDisagreementRow
    apply Probability.avg_nonneg
    intro l
    exact hammingDistance_nonneg _ _
  have hx := Probability.value_le_card_mul_avg_of_nonneg
    (fanoPointPairwiseSketchDisagreement sketch) hpointNonneg x
  rw [card_nonzeroVector_three] at hx
  change distance m ≤ 63 * fanoAveragePairwiseSketchDisagreement sketch
  change distance m ≤ 3 * fanoSketchDisagreementRow sketch x n at hm
  calc
    distance m ≤ 3 * fanoSketchDisagreementRow sketch x n := hm
    _ ≤ 3 * (3 * fanoPointPairwiseSketchDisagreement sketch x) := by
      exact mul_le_mul_of_nonneg_left hn (by norm_num)
    _ ≤ 3 * (3 *
        (7 * fanoAveragePairwiseSketchDisagreement sketch)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hx (by norm_num)) (by norm_num)
    _ = 63 * fanoAveragePairwiseSketchDisagreement sketch := by
      ring

/-- If `a ≠ 0`, the pure-column extension of the plane `a^⊥` agrees with its overlap sketches,
and on the common line with every other plane `n` it is within Hamming distance
`126 · fanoAffineJointSelectedOverlapError` of the overlap sketch of `n`, where
`126 = 63 · 2`. -/
theorem FanoAffineDecodedRowAlignment.exists_nonzeroBranchColumnAnchor_pairwise_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross)
    (hnonzero : fanoAffineJointDecodedRowNormal g localCross ≠ 0) :
    let a := fanoAffineJointDecodedRowNormal g localCross
    ∃ (ha : a ≠ 0) (v : Fin q → F2) (psi : (Fin 2 → F2) → Sign),
      (∀ Z, fanoAffineJointSemanticPlaneCross g localCross ⟨a, ha⟩ Z =
        Cross.columnSketch v psi Z) ∧
      (∀ (x : FanoPlanePoint ⟨a, ha⟩) (z : Fin q → F2),
        fanoAffineJointAmbientColumnExtension g localCross ⟨a, ha⟩ v psi
            (fanoAffineJointAmbientPoint g localCross + outerProduct x.1.1 z) =
          fanoAffineJointSelectedPlaneOverlapSketch
            g localCross ⟨a, ha⟩ x z) ∧
      ∀ (n : NonzeroVector 3) (hna : n ≠ ⟨a, ha⟩),
        (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
            some (fanoPlaneRestrictedRowDirection n ⟨a, ha⟩ hna) ∧
          hammingDistance
              (fun z ↦
                fanoAffineJointAmbientColumnExtension
                  g localCross ⟨a, ha⟩ v psi
                  (fanoAffineJointAmbientPoint g localCross +
                    outerProduct (fanoPlaneCommonPoint n ⟨a, ha⟩ hna).1 z))
              (fanoAffineJointSelectedPlaneOverlapSketch g localCross n
                ⟨fanoPlaneCommonPoint n ⟨a, ha⟩ hna,
                  fanoPlaneCommonPoint_mem_left n ⟨a, ha⟩ hna⟩) ≤
            126 * fanoAffineJointSelectedOverlapError g localCross := by
  unfold FanoAffineDecodedRowAlignment at halignment
  rcases halignment with ⟨hzero, _⟩ | ⟨ha, hanchorRowless, hothers⟩
  · exact False.elim (hnonzero hzero)
  · obtain ⟨v, psi, hrepresentation⟩ :=
      Cross.exists_columnSketch_eq_of_rowDirection_eq_none
        (fanoAffineJointSemanticPlaneCross g localCross ⟨_, ha⟩) hanchorRowless
    refine ⟨ha, v, psi, hrepresentation, ?_, ?_⟩
    · intro x z
      unfold fanoAffineJointAmbientColumnExtension
      exact fanoAffineColumnSketchExtension_overlap_apply
        g localCross ⟨_, ha⟩ v psi hrepresentation x z
    · intro n hna
      refine ⟨hothers n hna, ?_⟩
      let aVector : NonzeroVector 3 := ⟨_, ha⟩
      let common := fanoPlaneCommonPoint n aVector hna
      let anchorPoint : FanoPlanePoint aVector :=
        ⟨common, fanoPlaneCommonPoint_mem_right n aVector hna⟩
      let otherPoint : FanoPlanePoint n :=
        ⟨common, fanoPlaneCommonPoint_mem_left n aVector hna⟩
      have hanchorLine :
          (fun z ↦
            fanoAffineJointAmbientColumnExtension g localCross aVector v psi
              (fanoAffineJointAmbientPoint g localCross + outerProduct common.1 z)) =
            fanoAffineJointSelectedPlaneOverlapSketch
              g localCross aVector anchorPoint := by
        funext z
        unfold fanoAffineJointAmbientColumnExtension
        exact fanoAffineColumnSketchExtension_overlap_apply
          g localCross aVector v psi hrepresentation anchorPoint z
      have hpair :=
        hammingDistance_fanoLocalLabelAtPoint_le_sixty_three_mul_pairwise
          (fanoAffineJointSelectedOverlapFamily g localCross) common
          (⟨aVector, fanoPlaneCommonPoint_mem_right n aVector hna⟩ :
            FanoPlanesThroughPoint common)
          (⟨n, fanoPlaneCommonPoint_mem_left n aVector hna⟩ :
            FanoPlanesThroughPoint common)
      change hammingDistance
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross aVector anchorPoint)
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross n otherPoint) ≤
        63 * fanoAveragePairwiseSketchDisagreement
          (fanoAffineJointSelectedOverlapFamily g localCross) at hpair
      rw [hanchorLine]
      calc
        hammingDistance
            (fanoAffineJointSelectedPlaneOverlapSketch
              g localCross aVector anchorPoint)
            (fanoAffineJointSelectedPlaneOverlapSketch
              g localCross n otherPoint) ≤
            63 * fanoAveragePairwiseSketchDisagreement
              (fanoAffineJointSelectedOverlapFamily g localCross) := hpair
        _ ≤ 63 * (2 * fanoAffineJointSelectedOverlapError g localCross) := by
          exact mul_le_mul_of_nonneg_left
            (fanoAffineJointSelectedOverlapPairwiseDisagreement_le g localCross)
            (by norm_num)
        _ = 126 * fanoAffineJointSelectedOverlapError g localCross := by
          ring

/-- If the decoder disagreement is less than `2/21`, the semantic plane crosses are row-aligned
with the decoded functional. -/
theorem fanoAffineDecodedRowAlignment_of_decodedError_lt_two_div_twenty_one
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (herror :
      fanoAffineJointActivePatternDisagreementRate g localCross
          (fanoAffineJointDecodedRowNormal g localCross) < (2 : ℝ) / 21) :
    FanoAffineDecodedRowAlignment g localCross := by
  exact fanoAffineDecodedRowAlignment_of_decodedError_eq_zero g localCross
    (decodedActivePatternDisagreementRate_eq_zero_of_lt_two_div_twenty_one
      g localCross herror)

/-- If `2700 · 2^q · (42 · highRankTail g)^{1/4} < 2/21`, there are local crosses whose joint
overlap error plus slice error is at most `900 · (42 · highRankTail g)^{1/4}`, whose decoder
disagreement plus `3 · 2^q` times the slice error is at most
`2700 · 2^q · (42 · highRankTail g)^{1/4}`, and which are row-aligned with the decoded
functional. -/
theorem exists_fanoAffineLocalCrosses_with_exactDecodedRowAlignment_and_jointError
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (hsmall :
      2700 * (2 : ℝ) ^ q * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) < (2 : ℝ) / 21) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointSelectedOverlapError g localCross +
          fanoAffineJointSelectedSliceError g localCross ≤
        900 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) ∧
      fanoAffineJointActivePatternDisagreementRate g localCross
            (fanoAffineJointDecodedRowNormal g localCross) +
          3 * (2 : ℝ) ^ q * fanoAffineJointSelectedSliceError g localCross ≤
        2700 * (2 : ℝ) ^ q * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) ∧
      FanoAffineDecodedRowAlignment g localCross := by
  obtain ⟨localCross, hjoint⟩ :=
    exists_fanoAffineLocalCrosses_jointOverlap_add_sliceError_le g
  have hdecoder :=
    decodedActivePatternDisagreementRate_le_three_mul_two_pow_mul_overlapError
      g localCross
  have hcombined :
      fanoAffineJointActivePatternDisagreementRate g localCross
            (fanoAffineJointDecodedRowNormal g localCross) +
          3 * (2 : ℝ) ^ q * fanoAffineJointSelectedSliceError g localCross ≤
        2700 * (2 : ℝ) ^ q * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
    calc
      fanoAffineJointActivePatternDisagreementRate g localCross
              (fanoAffineJointDecodedRowNormal g localCross) +
            3 * (2 : ℝ) ^ q * fanoAffineJointSelectedSliceError g localCross ≤
          3 * (2 : ℝ) ^ q * fanoAffineJointSelectedOverlapError g localCross +
            3 * (2 : ℝ) ^ q * fanoAffineJointSelectedSliceError g localCross := by
        exact add_le_add hdecoder (le_refl _)
      _ = 3 * (2 : ℝ) ^ q *
          (fanoAffineJointSelectedOverlapError g localCross +
            fanoAffineJointSelectedSliceError g localCross) := by
        ring
      _ ≤ 3 * (2 : ℝ) ^ q *
          (900 * Real.sqrt (Real.sqrt
            (42 * highRankTail (fun T ↦ (g T : ℝ))))) := by
        exact mul_le_mul_of_nonneg_left hjoint (by positivity)
      _ = 2700 * (2 : ℝ) ^ q * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
        ring
  refine ⟨localCross, hjoint, hcombined, ?_⟩
  apply fanoAffineDecodedRowAlignment_of_decodedError_lt_two_div_twenty_one
  have hsliceNonneg : 0 ≤ fanoAffineJointSelectedSliceError g localCross :=
    fanoAffineJointSelectedSliceError_nonneg g localCross
  have hdecoderLeCombined :
      fanoAffineJointActivePatternDisagreementRate g localCross
          (fanoAffineJointDecodedRowNormal g localCross) ≤
        fanoAffineJointActivePatternDisagreementRate g localCross
            (fanoAffineJointDecodedRowNormal g localCross) +
          3 * (2 : ℝ) ^ q * fanoAffineJointSelectedSliceError g localCross := by
    have hscaledNonneg :
        0 ≤ 3 * (2 : ℝ) ^ q * fanoAffineJointSelectedSliceError g localCross :=
      mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hsliceNonneg
    linarith
  exact hdecoderLeCombined.trans_lt (hcombined.trans_lt hsmall)

/-- If `2700 · 2^q · (42 · highRankTail g)^{1/4} < 2/21`, there are local crosses whose decoder
disagreement plus `3 · 2^q` times the slice error is at most
`2700 · 2^q · (42 · highRankTail g)^{1/4}` and which are row-aligned with the decoded
functional. -/
theorem exists_fanoAffineLocalCrosses_with_exactDecodedRowAlignment
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (hsmall :
      2700 * (2 : ℝ) ^ q * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) < (2 : ℝ) / 21) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointActivePatternDisagreementRate g localCross
            (fanoAffineJointDecodedRowNormal g localCross) +
          3 * (2 : ℝ) ^ q * fanoAffineJointSelectedSliceError g localCross ≤
        2700 * (2 : ℝ) ^ q * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) ∧
      FanoAffineDecodedRowAlignment g localCross := by
  obtain ⟨localCross, _, hbound, halignment⟩ :=
    exists_fanoAffineLocalCrosses_with_exactDecodedRowAlignment_and_jointError g hsmall
  exact ⟨localCross, hbound, halignment⟩

end
end Grassmann.BilinearForms
