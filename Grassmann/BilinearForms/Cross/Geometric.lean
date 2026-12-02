import Grassmann.BilinearForms.ExactClassification

/-!
# Geometric form of generalized crosses

In the formulation of Filmus and Ihringer ("Boolean degree 1 functions on some classical
association schemes"), a mixed generalized cross is given by two labels, one on each of two
complementary affine hyperplanes. The algebraic `Cross` type instead stores arbitrary
extensions of those labels to the full row and column readout spaces. This file proves that the
two presentations define the same sign functions
(`isGeometricGeneralizedCross_iff_isGeneralizedCross`) and restates the exact degree-one
classification and the rank-one walk equality case in geometric form.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Generalized-cross data with the mixed labels defined only on the affine hyperplanes
where they are evaluated.  Pure row and pure column sketches are separate degenerate
cases, as in the Filmus--Ihringer classification. -/
inductive GeometricCross (p q : ℕ) where
  /-- A sign function depending only on one row readout. -/
  | rowSketch (u : Fin p → F2) (φ : (Fin q → F2) → Sign)
  /-- A sign function depending only on one column readout. -/
  | columnSketch (v : Fin q → F2) (ψ : (Fin p → F2) → Sign)
  /-- A mixed cross, labeled on two complementary dot-product fibers. -/
  | mixedCross (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
      (σ : F2) (φ : DotFiber v σ → Sign) (ψ : DotFiber u (σ + 1) → Sign)

namespace GeometricCross

/-- Evaluation of geometric generalized-cross data on a matrix: in the mixed case, `φ` reads the
row readout `uᵀT` when `⟨v, uᵀT⟩ = σ`, and `ψ` reads the column readout `Tv` otherwise. -/
def eval {p q : ℕ} : GeometricCross p q → MatrixSpace p q → Sign
  | rowSketch u φ, T => φ (rowReadout u T)
  | columnSketch v ψ, T => ψ (columnReadout T v)
  | mixedCross u v _ _ σ φ ψ, T =>
      if hbranch : dotProduct v (rowReadout u T) = σ then
        φ ⟨rowReadout u T, hbranch⟩
      else
        ψ ⟨columnReadout T v, by
          have hrow : dotProduct v (rowReadout u T) = σ + 1 :=
            (f2_eq_add_one_iff_ne _ _).mpr hbranch
          exact (dotProduct_rowReadout_eq_dotProduct_columnReadout u v T).symm.trans hrow⟩

instance {p q : ℕ} : CoeFun (GeometricCross p q)
    (fun _ ↦ MatrixSpace p q → Sign) :=
  ⟨eval⟩

/-- Extend geometric fiber labels off their fibers to obtain algebraic `Cross` data. -/
def toCross {p q : ℕ} : GeometricCross p q → Cross p q
  | rowSketch u φ => Cross.rowSketch u φ
  | columnSketch v ψ => Cross.columnSketch v ψ
  | mixedCross u v hu hv σ φ ψ =>
      Cross.mixedCross u v hu hv σ
        (extendDotFiberSign v σ φ) (extendDotFiberSign u (σ + 1) ψ)

/-- Extending the two affine-hyperplane labels does not change evaluation. -/
@[simp] theorem toCross_apply {p q : ℕ} (G : GeometricCross p q)
    (T : MatrixSpace p q) :
    G.toCross T = G T := by
  cases G with
  | rowSketch u φ =>
      rfl
  | columnSketch v ψ =>
      rfl
  | mixedCross u v hu hv σ φ ψ =>
      by_cases hbranch : dotProduct v (rowReadout u T) = σ
      · simp [toCross, Cross.eval, eval, extendDotFiberSign, hbranch]
      · have hrow : dotProduct v (rowReadout u T) = σ + 1 :=
          (f2_eq_add_one_iff_ne _ _).mpr hbranch
        have hcolumn : dotProduct u (columnReadout T v) = σ + 1 :=
          (dotProduct_rowReadout_eq_dotProduct_columnReadout u v T).symm.trans hrow
        simp [toCross, Cross.eval, eval, extendDotFiberSign, hbranch, hcolumn]

/-- Restrict algebraic mixed-branch functions to the affine hyperplanes where they are
used. -/
def ofCross {p q : ℕ} : Cross p q → GeometricCross p q
  | Cross.rowSketch u φ => rowSketch u φ
  | Cross.columnSketch v ψ => columnSketch v ψ
  | Cross.mixedCross u v hu hv σ φ ψ =>
      mixedCross u v hu hv σ (fun z ↦ φ z.1) (fun c ↦ ψ c.1)

/-- Restricting algebraic mixed-branch functions preserves evaluation. -/
@[simp] theorem ofCross_apply {p q : ℕ} (G : Cross p q) (T : MatrixSpace p q) :
    ofCross G T = G T := by
  cases G with
  | rowSketch u φ =>
      rfl
  | columnSketch v ψ =>
      rfl
  | mixedCross u v hu hv σ φ ψ =>
      by_cases hbranch : dotProduct v (rowReadout u T) = σ
      · simp [ofCross, Cross.eval, eval, hbranch]
      · simp [ofCross, Cross.eval, eval, hbranch]

end GeometricCross

/-- A sign function is a geometric generalized cross when it is represented by labels on
the two complementary affine hyperplanes, or by a pure row/column sketch. -/
def IsGeometricGeneralizedCross {p q : ℕ} (g : MatrixSpace p q → Sign) : Prop :=
  ∃ G : GeometricCross p q, ∀ T, g T = G T

/-- The geometric fiber presentation and the full-readout algebraic presentation
represent exactly the same sign functions. -/
theorem isGeometricGeneralizedCross_iff_isGeneralizedCross
    {p q : ℕ} (g : MatrixSpace p q → Sign) :
    IsGeometricGeneralizedCross g ↔ IsGeneralizedCross g := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.toCross, ?_⟩
    intro T
    rw [GeometricCross.toCross_apply]
    exact hG T
  · rintro ⟨G, hG⟩
    refine ⟨GeometricCross.ofCross G, ?_⟩
    intro T
    rw [GeometricCross.ofCross_apply]
    exact hG T

/-- Exact classification in geometric form: for `p ≥ 1`, a sign function on `F₂^{p×q}` has
Boolean matrix degree one iff it is a geometric generalized cross. -/
theorem isBooleanMatrixDegreeOne_iff_isGeometricGeneralizedCross
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign) :
    IsBooleanMatrixDegreeOne g ↔ IsGeometricGeneralizedCross g := by
  rw [isGeometricGeneralizedCross_iff_isGeneralizedCross]
  exact isBooleanMatrixDegreeOne_iff_isGeneralizedCross p hp q g

/-- For `p ≥ 1` and balanced `g`, the rank-one matrix walk acceptance of `g` equals `3/4` iff
`g` is a geometric generalized cross. -/
theorem rankOneMatrixWalkAcceptance_eq_three_quarters_iff_isGeometricGeneralizedCross
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign)
    (hbalanced : Probability.avg (fun T ↦ (g T : ℝ)) = 0) :
    rankOneMatrixWalkAcceptance g = 3 / 4 ↔ IsGeometricGeneralizedCross g := by
  rw [isGeometricGeneralizedCross_iff_isGeneralizedCross]
  exact rankOneMatrixWalkAcceptance_eq_three_quarters_iff_isGeneralizedCross
    p hp q g hbalanced

end
end Grassmann.BilinearForms
