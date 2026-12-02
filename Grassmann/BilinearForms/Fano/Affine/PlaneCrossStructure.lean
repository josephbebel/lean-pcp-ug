import Grassmann.BilinearForms.Fano.Affine.PlaneSelection
import Grassmann.BilinearForms.Fano.ProfileClassification

/-!
# Constructor structure on affine Fano overlap lines

This file analyses the restriction of a generalized cross `G : Cross p q` to an affine row line
`z ↦ X + d zᵀ` (`Cross.affineRowLineRestriction`). The line is *active* when `G` has a row
direction `u` with `⟨u, d⟩ = 1`. On an inactive line the restriction is constant or a function of
one nonzero column parity `⟨z, v⟩`, where `v` is the column direction stored in `G`
(`Cross.affineRowLineRestriction_constant_or_storedColumnParity_of_not_active`). Every two-row
cross has an inactive direction, so the selected cross of each Fano plane has a point whose
overlap sketch is constant or a column parity; selecting that point costs a factor three, which
gives the bound `1800 · (42 · highRankTail g)^{1/4}`
(`exists_fanoAffineLocalCrosses_selectedStructuredOverlapError_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The restriction `z ↦ G (X + d zᵀ)` of a generalized cross to an affine rank-one row line. -/
def Cross.affineRowLineRestriction {p q : ℕ} (G : Cross p q)
    (X : MatrixSpace p q) (d : NonzeroVector p) : FanoRowSketch q :=
  fun z ↦ G (X + outerProduct d.1 z)

/-- The affine row line with direction `d` is active for `G` when `G` has a row direction `u`
(`rowDirection? = some u`) with `⟨u, d⟩ = 1`, so that moving along the line changes the row
readout seen by `G`. -/
def Cross.AffineRowLineActive {p q : ℕ} (G : Cross p q)
    (d : NonzeroVector p) : Prop :=
  ∃ u : NonzeroVector p,
    G.rowDirection? = some u ∧ dotProduct u.1 d.1 = 1

/-- A one-row sign function on `F₂^q` is constant. -/
def IsConstantRowSketch {q : ℕ} (f : FanoRowSketch q) : Prop :=
  ∃ value : Sign, ∀ z, f z = value

/-- A one-row sign function on `F₂^q` is a function of one parity `⟨z, v⟩` with `v ≠ 0`. -/
def IsColumnParityRowSketch {q : ℕ} (f : FanoRowSketch q) : Prop :=
  ∃ v : NonzeroVector q, ∃ profile : F2 → Sign,
    ∀ z, f z = profile (dotProduct z v.1)

/-- A one-row sign function is a function of the parity `⟨z, v⟩`, where `v` is the column
direction stored in `G` (`columnDirection? = some v`). -/
def Cross.IsStoredColumnParityRowSketch {p q : ℕ} (G : Cross p q)
    (f : FanoRowSketch q) : Prop :=
  ∃ v : NonzeroVector q, G.columnDirection? = some v ∧
    ∃ profile : F2 → Sign, ∀ z, f z = profile (dotProduct z v.1)

/-- On an inactive affine row line, a generalized cross restricts to a constant function or to a
function of the parity along its stored column direction. -/
theorem Cross.affineRowLineRestriction_constant_or_storedColumnParity_of_not_active
    {p q : ℕ} (G : Cross p q) (X : MatrixSpace p q)
    (d : NonzeroVector p) (hinactive : ¬G.AffineRowLineActive d) :
    IsConstantRowSketch (G.affineRowLineRestriction X d) ∨
      G.IsStoredColumnParityRowSketch (G.affineRowLineRestriction X d) := by
  cases G with
  | rowSketch u phi =>
      by_cases hu : u = 0
      · left
        refine ⟨phi 0, ?_⟩
        intro z
        apply congrArg phi
        ext j
        simp [hu, rowReadout_apply]
      · have hpair : dotProduct u d.1 = 0 := by
          rcases f2_eq_zero_or_one (dotProduct u d.1) with hzero | hone
          · exact hzero
          · exact False.elim (hinactive ⟨⟨u, hu⟩, by simp [Cross.rowDirection?, hu], hone⟩)
        left
        refine ⟨phi (rowReadout u X), ?_⟩
        intro z
        apply congrArg phi
        rw [rowReadout_add, rowReadout_outerProduct, hpair]
        ext j
        simp
  | columnSketch v psi =>
      by_cases hv : v = 0
      · left
        refine ⟨psi 0, ?_⟩
        intro z
        apply congrArg psi
        ext i
        simp [hv, columnReadout_apply]
      · right
        refine ⟨⟨v, hv⟩, ?_,
          fun bit ↦ psi (columnReadout X v + fun i ↦ bit * d.1 i), ?_⟩
        · simp [Cross.columnDirection?, hv]
        intro z
        simp [Cross.affineRowLineRestriction, columnReadout_add,
          columnReadout_outerProduct]
  | mixedCross u v hu hv sigma phi psi =>
      have hpair : dotProduct u d.1 = 0 := by
        rcases f2_eq_zero_or_one (dotProduct u d.1) with hzero | hone
        · exact hzero
        · exact False.elim (hinactive ⟨⟨u, hu⟩, rfl, hone⟩)
      by_cases hbranch : dotProduct v (rowReadout u X) = sigma
      · left
        refine ⟨phi (rowReadout u X), ?_⟩
        intro z
        have hrow : rowReadout u (X + outerProduct d.1 z) = rowReadout u X := by
          rw [rowReadout_add, rowReadout_outerProduct]
          rw [hpair]
          ext j
          simp
        rw [Cross.affineRowLineRestriction]
        rw [Cross.mixedCross_apply_of_branch_eq]
        · exact congrArg phi hrow
        · rw [hrow]
          exact hbranch
      · right
        refine ⟨⟨v, hv⟩, rfl,
          fun bit ↦ psi (columnReadout X v + fun i ↦ bit * d.1 i), ?_⟩
        intro z
        have hrow : rowReadout u (X + outerProduct d.1 z) = rowReadout u X := by
          rw [rowReadout_add, rowReadout_outerProduct]
          rw [hpair]
          ext j
          simp
        rw [Cross.affineRowLineRestriction]
        rw [Cross.mixedCross_apply_of_branch_ne]
        · rw [columnReadout_add, columnReadout_outerProduct]
        · rw [hrow]
          exact hbranch

/-- On an inactive affine row line, a generalized cross restricts to a constant function or to a
function of one nonzero column parity. -/
theorem Cross.affineRowLineRestriction_constant_or_columnParity_of_not_active
    {p q : ℕ} (G : Cross p q) (X : MatrixSpace p q)
    (d : NonzeroVector p) (hinactive : ¬G.AffineRowLineActive d) :
    IsConstantRowSketch (G.affineRowLineRestriction X d) ∨
      IsColumnParityRowSketch (G.affineRowLineRestriction X d) := by
  rcases G.affineRowLineRestriction_constant_or_storedColumnParity_of_not_active
      X d hinactive with hconstant | ⟨v, _hdirection, profile, hprofile⟩
  · exact Or.inl hconstant
  · exact Or.inr ⟨v, profile, hprofile⟩

/-- The coordinate isomorphism of a Fano plane restricts to a bijection between the nonzero
vectors of `F₂²` and the three nonzero points of the plane. -/
def fanoPlanePointCoordinateEquiv (n : NonzeroVector 3) :
    NonzeroVector 2 ≃ FanoPlanePoint n where
  toFun d := by
    let xPlane := fanoPlaneCoordinateEquiv n d.1
    have hx : (xPlane.1 : Fin 3 → F2) ≠ 0 := by
      intro hzero
      apply d.2
      apply (fanoPlaneCoordinateEquiv n).injective
      apply Subtype.ext
      simpa [xPlane] using hzero
    exact ⟨⟨xPlane.1, hx⟩, xPlane.2⟩
  invFun := fanoPlanePointCoordinate n
  left_inv d := by
    apply Subtype.ext
    unfold fanoPlanePointCoordinate
    simp
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change ((fanoPlaneCoordinateEquiv n)
      (fanoPlanePointCoordinate n x).1).1 = x.1.1
    unfold fanoPlanePointCoordinate
    simp

/-- The perpendicular `(u₁, u₀)` of a nonzero vector `u = (u₀, u₁) ∈ F₂²`, again nonzero. -/
def perpendicularTwoVector (u : NonzeroVector 2) : NonzeroVector 2 := by
  let d : Fin 2 → F2 := ![u.1 1, u.1 0]
  refine ⟨d, ?_⟩
  intro hd
  apply u.2
  funext i
  fin_cases i
  · have h := congrFun hd 1
    simpa [d] using h
  · have h := congrFun hd 0
    simpa [d] using h

/-- A vector of `F₂²` is orthogonal to its perpendicular. -/
theorem dotProduct_perpendicularTwoVector (u : NonzeroVector 2) :
    dotProduct u.1 (perpendicularTwoVector u).1 = 0 := by
  simp only [dotProduct, perpendicularTwoVector, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm (u.1 1) (u.1 0)]
  exact f2_add_self _

/-- Every two-row cross has a nonzero direction `d ∈ F₂²` whose affine row lines are inactive. -/
theorem Cross.exists_inactive_affineRowLine {q : ℕ} (G : Cross 2 q) :
    ∃ d : NonzeroVector 2, ¬G.AffineRowLineActive d := by
  cases hdirection : G.rowDirection? with
  | none =>
      refine ⟨twoRowFirst, ?_⟩
      rintro ⟨u, hu, _hpair⟩
      rw [hdirection] at hu
      cases hu
  | some u =>
      refine ⟨perpendicularTwoVector u, ?_⟩
      rintro ⟨w, hw, hpair⟩
      have hwu : w = u := Option.some.inj (hw.symm.trans hdirection)
      subst w
      rw [dotProduct_perpendicularTwoVector] at hpair
      exact zero_ne_one hpair

/-- The selected cross of each Fano plane has a point at which its overlap sketch is constant or
a function of one nonzero column parity. -/
theorem exists_fanoAffineSelectedPlane_structuredOverlap {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    ∃ x : FanoPlanePoint n,
      IsConstantRowSketch (fanoAffineSelectedPlaneOverlapSketch localCross n x) ∨
        IsColumnParityRowSketch
          (fanoAffineSelectedPlaneOverlapSketch localCross n x) := by
  obtain ⟨d, hd⟩ :=
    (fanoAffineSelectedPlaneCross localCross n).exists_inactive_affineRowLine
  let x := fanoPlanePointCoordinateEquiv n d
  refine ⟨x, ?_⟩
  have hcoordinate : fanoPlanePointCoordinate n x = d := by
    exact (fanoPlanePointCoordinateEquiv n).left_inv d
  have hclassification :=
    Cross.affineRowLineRestriction_constant_or_columnParity_of_not_active
      (fanoAffineSelectedPlaneCross localCross n)
      (fanoAffineSelectedPlaneCoordinate localCross n) d hd
  have hoverlap : fanoAffineSelectedPlaneOverlapSketch localCross n x =
      (fanoAffineSelectedPlaneCross localCross n).affineRowLineRestriction
        (fanoAffineSelectedPlaneCoordinate localCross n) d := by
    funext z
    simp [fanoAffineSelectedPlaneOverlapSketch,
      Cross.affineRowLineRestriction, hcoordinate]
  rw [hoverlap]
  exact hclassification

/-- A point of the Fano plane `n` at which the overlap sketch of the selected cross is constant or
a column parity. -/
def fanoAffineSelectedStructuredPoint {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : FanoPlanePoint n :=
  Classical.choose (exists_fanoAffineSelectedPlane_structuredOverlap localCross n)

/-- The overlap sketch at `fanoAffineSelectedStructuredPoint` is constant or a column parity. -/
theorem fanoAffineSelectedStructuredPoint_spec {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    IsConstantRowSketch
        (fanoAffineSelectedPlaneOverlapSketch localCross n
          (fanoAffineSelectedStructuredPoint localCross n)) ∨
      IsColumnParityRowSketch
        (fanoAffineSelectedPlaneOverlapSketch localCross n
          (fanoAffineSelectedStructuredPoint localCross n)) :=
  Classical.choose_spec
    (exists_fanoAffineSelectedPlane_structuredOverlap localCross n)

/-- Average over the seven Fano planes of the Hamming distance between the overlap sketch at the
selected structured point and the synchronized point sketch there. -/
def fanoAffineSelectedStructuredOverlapError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    let x := fanoAffineSelectedStructuredPoint localCross n
    hammingDistance
      (fanoAffineSelectedPlaneOverlapSketch localCross n x)
      (fanoAffineSynchronizedPointSketch localCross x.1))

/-- Using one of the three points of each plane costs at most a factor three:
`fanoAffineSelectedStructuredOverlapError ≤ 3 · fanoAffineSelectedPlanePointSketchError`. -/
theorem fanoAffineSelectedStructuredOverlapError_le {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineSelectedStructuredOverlapError localCross ≤
      3 * fanoAffineSelectedPlanePointSketchError localCross := by
  unfold fanoAffineSelectedStructuredOverlapError
    fanoAffineSelectedPlanePointSketchError
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        let x := fanoAffineSelectedStructuredPoint localCross n
        hammingDistance
          (fanoAffineSelectedPlaneOverlapSketch localCross n x)
          (fanoAffineSynchronizedPointSketch localCross x.1)) ≤
        Probability.avg (fun n : NonzeroVector 3 ↦
          3 * Probability.avg (fun x : FanoPlanePoint n ↦
            hammingDistance
              (fanoAffineSelectedPlaneOverlapSketch localCross n x)
              (fanoAffineSynchronizedPointSketch localCross x.1))) := by
      apply Probability.avg_le_avg
      intro n
      let selected := fanoAffineSelectedStructuredPoint localCross n
      let error : FanoPlanePoint n → ℝ := fun x ↦
        hammingDistance
          (fanoAffineSelectedPlaneOverlapSketch localCross n x)
          (fanoAffineSynchronizedPointSketch localCross x.1)
      change error selected ≤ 3 * Probability.avg error
      calc
        error selected ≤ ∑ x, error x := by
          apply Finset.single_le_sum
          · intro x _hx
            exact hammingDistance_nonneg _ _
          · exact Finset.mem_univ selected
        _ = 3 * Probability.avg error := by
          unfold Probability.avg
          rw [card_fanoPlanePoint]
          ring
    _ = 3 * Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            hammingDistance
              (fanoAffineSelectedPlaneOverlapSketch localCross n x)
              (fanoAffineSynchronizedPointSketch localCross x.1))) := by
      rw [Probability.avg_mul_left]

/-- There is a family of affine-local crosses for which the structured overlap sketch of each
Fano plane (constant or a column parity) is within average Hamming distance
`1800 · (42 · highRankTail g)^{1/4}` of the synchronized point sketch. -/
theorem exists_fanoAffineLocalCrosses_selectedStructuredOverlapError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineSelectedStructuredOverlapError localCross ≤
        1800 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, herror⟩ :=
    exists_fanoAffineLocalCrosses_selectedPlanePointSketchError_le g
  refine ⟨localCross, ?_⟩
  calc
    fanoAffineSelectedStructuredOverlapError localCross ≤
        3 * fanoAffineSelectedPlanePointSketchError localCross :=
      fanoAffineSelectedStructuredOverlapError_le localCross
    _ ≤ 3 * (600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ))))) := by
      exact mul_le_mul_of_nonneg_left herror (by norm_num)
    _ = 1800 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
      ring

end
end Grassmann.BilinearForms
