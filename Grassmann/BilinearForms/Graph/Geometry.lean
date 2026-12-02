import Mathlib.LinearAlgebra.Prod
import Grassmann.BilinearForms.JointRowReadout

/-!
# Ambient finite geometry of binary bilinear forms

This file formalizes the graph coordinatization used in Section 3 of the paper
"Boolean Degree-One Functions on Binary Bilinear Forms Graphs".  A matrix `T : F₂^{p × q}`
determines the `q`-dimensional graph subspace `Γ_T = {(T y, y)}` inside
`F₂^p ⊕ F₂^q`.  Point incidence is identified with a column readout, while
containment in a hyperplane with equation `⟨u,x⟩ + ⟨w,y⟩ = 0` is identified
with a row readout.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The distinguished left summand `L ≅ F₂^p`. -/
abbrev BilinearLeftSpace (p : ℕ) := Fin p → F2

/-- The complementary right summand `W ≅ F₂^q`. -/
abbrev BilinearRightSpace (q : ℕ) := Fin q → F2

/-- The ambient direct sum `L ⊕ W`, represented as a product. -/
abbrev BilinearAmbientSpace (p q : ℕ) := BilinearLeftSpace p × BilinearRightSpace q

/-- The linear graph parametrization `y ↦ (T y, y)`. -/
def bilinearMatrixGraphLift {p q : ℕ} (T : MatrixSpace p q) :
    BilinearRightSpace q →ₗ[F2] BilinearAmbientSpace p q :=
  T.mulVecLin.prod LinearMap.id

@[simp] theorem bilinearMatrixGraphLift_apply {p q : ℕ} (T : MatrixSpace p q)
    (y : BilinearRightSpace q) :
    bilinearMatrixGraphLift T y = (columnReadout T y, y) := by
  rfl

/-- The graph subspace `Γ_T = {(T y, y) : y ∈ W}`. -/
def bilinearMatrixGraph {p q : ℕ} (T : MatrixSpace p q) :
    Submodule F2 (BilinearAmbientSpace p q) where
  carrier := {point | T.mulVecLin point.2 = point.1}
  zero_mem' := by
    simp
  add_mem' {x y} hx hy := by
    change T.mulVecLin (x.2 + y.2) = x.1 + y.1
    rw [map_add, hx, hy]
  smul_mem' scalar x hx := by
    change T.mulVecLin (scalar • x.2) = scalar • x.1
    rw [map_smul, hx]

@[simp] theorem mem_bilinearMatrixGraph_iff {p q : ℕ} (T : MatrixSpace p q)
    (point : BilinearAmbientSpace p q) :
    point ∈ bilinearMatrixGraph T ↔ columnReadout T point.2 = point.1 := by
  rfl

/-- The graph subspace is exactly the range of its graph parametrization. -/
theorem bilinearMatrixGraph_eq_range {p q : ℕ} (T : MatrixSpace p q) :
    bilinearMatrixGraph T = LinearMap.range (bilinearMatrixGraphLift T) := by
  ext point
  constructor
  · intro hpoint
    refine ⟨point.2, ?_⟩
    apply Prod.ext
    · exact hpoint
    · rfl
  · rintro ⟨y, rfl⟩
    rfl

/-- The graph parametrization is injective through its right coordinate. -/
theorem bilinearMatrixGraphLift_injective {p q : ℕ} (T : MatrixSpace p q) :
    Function.Injective (bilinearMatrixGraphLift T) := by
  intro y y' hyy'
  exact congrArg Prod.snd hyy'

/-- The graph `Γ_T` has dimension `q`. -/
theorem finrank_bilinearMatrixGraph {p q : ℕ} (T : MatrixSpace p q) :
    Module.finrank F2 (bilinearMatrixGraph T) = q := by
  rw [bilinearMatrixGraph_eq_range,
    LinearMap.finrank_range_of_inj (bilinearMatrixGraphLift_injective T)]
  simp

/-- The distinguished copy of `L` inside `L ⊕ W`. -/
def bilinearDistinguishedLeft (p q : ℕ) : Submodule F2 (BilinearAmbientSpace p q) where
  carrier := {point | point.2 = 0}
  zero_mem' := rfl
  add_mem' hx hy := by
    change _ + _ = 0
    rw [hx, hy, add_zero]
  smul_mem' scalar x hx := by
    change scalar • x.2 = 0
    rw [hx, smul_zero]

@[simp] theorem mem_bilinearDistinguishedLeft_iff {p q : ℕ}
    (point : BilinearAmbientSpace p q) :
    point ∈ bilinearDistinguishedLeft p q ↔ point.2 = 0 := by
  rfl

/-- Every matrix graph is disjoint from the distinguished left summand. -/
theorem bilinearMatrixGraph_disjoint_distinguishedLeft {p q : ℕ}
    (T : MatrixSpace p q) :
    Disjoint (bilinearMatrixGraph T) (bilinearDistinguishedLeft p q) := by
  rw [Submodule.disjoint_def]
  intro point hgraph hleft
  apply Prod.ext
  · have hright : point.2 = 0 := hleft
    have hleftZero : point.1 = 0 := by
      rw [← hgraph, hright]
      exact map_zero T.mulVecLin
    exact hleftZero
  · exact hleft

/-- A projective point outside `L`.  Over `F₂`, its unique nonzero vector
representative has a nonzero right coordinate. -/
structure BilinearOutsidePoint (p q : ℕ) where
  left : BilinearLeftSpace p
  right : BilinearRightSpace q
  right_ne_zero : right ≠ 0

namespace BilinearOutsidePoint

/-- The ambient vector representing an outside point. -/
def ambient {p q : ℕ} (point : BilinearOutsidePoint p q) :
    BilinearAmbientSpace p q :=
  (point.left, point.right)

/-- An outside point does not belong to the distinguished left summand. -/
theorem ambient_not_mem_distinguishedLeft {p q : ℕ}
    (point : BilinearOutsidePoint p q) :
    point.ambient ∉ bilinearDistinguishedLeft p q := by
  exact point.right_ne_zero

/-- The graph `Γ_T` contains `(c,v)` exactly when `T v = c`. -/
theorem ambient_mem_bilinearMatrixGraph_iff {p q : ℕ}
    (point : BilinearOutsidePoint p q) (T : MatrixSpace p q) :
    point.ambient ∈ bilinearMatrixGraph T ↔
      columnReadout T point.right = point.left := by
  rfl

end BilinearOutsidePoint

/-- A hyperplane whose restriction to `L` has nonzero normal `u`; its equation is
`⟨u,x⟩ + ⟨w,y⟩ = 0`. -/
structure BilinearAmbientHyperplane (p q : ℕ) where
  leftNormal : NonzeroVector p
  rightNormal : BilinearRightSpace q

namespace BilinearAmbientHyperplane

/-- The linear equation defining an ambient hyperplane. -/
def functional {p q : ℕ} (H : BilinearAmbientHyperplane p q) :
    BilinearAmbientSpace p q →ₗ[F2] F2 :=
  (dotFunctional H.leftNormal.1).coprod (dotFunctional H.rightNormal)

@[simp] theorem functional_apply {p q : ℕ} (H : BilinearAmbientHyperplane p q)
    (point : BilinearAmbientSpace p q) :
    H.functional point =
      dotProduct H.leftNormal.1 point.1 + dotProduct H.rightNormal point.2 := by
  rfl

/-- The kernel of the defining equation. -/
def subspace {p q : ℕ} (H : BilinearAmbientHyperplane p q) :
    Submodule F2 (BilinearAmbientSpace p q) :=
  LinearMap.ker H.functional

@[simp] theorem mem_subspace_iff {p q : ℕ} (H : BilinearAmbientHyperplane p q)
    (point : BilinearAmbientSpace p q) :
    point ∈ H.subspace ↔
      dotProduct H.leftNormal.1 point.1 + dotProduct H.rightNormal point.2 = 0 := by
  rfl

/-- On the distinguished left summand, the hyperplane equation restricts to
the kernel of `u`. -/
theorem left_point_mem_subspace_iff {p q : ℕ} (H : BilinearAmbientHyperplane p q)
    (x : BilinearLeftSpace p) :
    (x, 0) ∈ H.subspace ↔ dotProduct H.leftNormal.1 x = 0 := by
  simp [subspace, functional]

/-- The graph `Γ_T` lies in the hyperplane `⟨u,x⟩ + ⟨w,y⟩ = 0`
exactly when its row readout `rowReadout u T` is `w`. -/
theorem bilinearMatrixGraph_le_subspace_iff {p q : ℕ}
    (H : BilinearAmbientHyperplane p q) (T : MatrixSpace p q) :
    bilinearMatrixGraph T ≤ H.subspace ↔
      rowReadout H.leftNormal.1 T = H.rightNormal := by
  constructor
  · intro hcontainment
    apply dotFunctional_injective
    apply LinearMap.ext
    intro y
    have hgraph : (columnReadout T y, y) ∈ bilinearMatrixGraph T := by
      rfl
    have hhyperplane := hcontainment hgraph
    have heq :
        dotProduct H.leftNormal.1 (columnReadout T y) =
          dotProduct H.rightNormal y :=
      (f2_add_eq_zero_iff_eq _ _).mp hhyperplane
    rw [dotFunctional_apply, dotFunctional_apply,
      dotProduct_comm (rowReadout H.leftNormal.1 T) y,
      dotProduct_rowReadout_eq_dotProduct_columnReadout]
    exact heq
  · intro hrow point hpoint
    have hleft : point.1 = columnReadout T point.2 := hpoint.symm
    change dotProduct H.leftNormal.1 point.1 +
      dotProduct H.rightNormal point.2 = 0
    rw [hleft, ← dotProduct_rowReadout_eq_dotProduct_columnReadout,
      dotProduct_comm point.2, hrow, f2_add_self]

end BilinearAmbientHyperplane

end
end Grassmann.BilinearForms
