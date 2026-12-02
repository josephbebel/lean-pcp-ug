import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Calculus.Gradient.Basic
import Gaussian.OU.Generator

/-!
# Gradients and carré du champ on Euclidean Gaussian space

The coordinate gradient `eGrad` and its norm `eGradNorm` for functions on `GaussianSpaceEuc n`,
the Ornstein–Uhlenbeck generator `ouGeneratorEuc`, and the carré du champ operators `Γ` and `Γ₂`
used in the Bakry–Ledoux proof of Bobkov's functional inequality.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-! ### Coordinate gradients -/

/-- The coordinate gradient of a function on `GaussianSpaceEuc n`: `gradient'` of `f` read in the
coordinate model `Fin n → ℝ`.

Working in the coordinate model lets the `gradient'` API (componentwise `fderiv` along
coordinate updates) apply. The L2 norm of this vector is the Euclidean gradient norm.
-/
@[reducible] noncomputable def eGrad {n : ℕ}
    (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : Fin n → ℝ :=
  gradient' (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) x.ofLp

/-- L2 norm of the coordinate gradient. -/
noncomputable def eGradNorm {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  Real.sqrt (∑ i : Fin n, (eGrad f x i)^2)

/-- At `t = 0`, the gradient norm of `P_0 f` equals the gradient norm of `f`. -/
lemma eGradNorm_ornsteinUhlenbeckEuc_zero {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    eGradNorm (ornsteinUhlenbeckEuc n 0 f) x = eGradNorm f x := by
  simp only [ornsteinUhlenbeckEuc_zero]

/-! ### Carré du champ calculus

The Ornstein–Uhlenbeck generator and the carré du champ operators `Γ` and `Γ₂` used in the
Bakry–Ledoux proof of Bobkov's functional inequality.
-/

/-- The Ornstein–Uhlenbeck generator `L = Δ - x·∇` on Euclidean Gaussian space.

For a smooth function `f`, `(Lf)(x) = Δf(x) - x · ∇f(x)`, computed by `ouGenerator` in the
coordinate model. This is the infinitesimal generator of the Ornstein–Uhlenbeck semigroup:
`∂_t P_t f = L P_t f`. -/
noncomputable def ouGeneratorEuc {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  -- Laplacian minus x · ∇f
  let coords := x.ofLp
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  -- `ouGenerator` on the coordinate model
  ouGenerator g coords

/-- The carré du champ operator on Euclidean Gaussian space, defined as `Γ(f, g) = ∇f · ∇g`.

For the Ornstein–Uhlenbeck generator this agrees with the general definition
`Γ(f, g) = ½(L(fg) - f·Lg - g·Lf)`. -/
noncomputable def carreduChampEuc {n : ℕ} (f g : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  ∑ i : Fin n, eGrad f x i * eGrad g x i

/-- The carré du champ of f with itself: `Γ(f) = Γ(f, f) = |∇f|²`. -/
noncomputable def carreduChampSelfEuc {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  carreduChampEuc f f x

/-- The carré du champ is nonnegative since it's a sum of squares. -/
lemma carreduChampSelfEuc_nonneg {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    0 ≤ carreduChampSelfEuc f x := by
  simp only [carreduChampSelfEuc, carreduChampEuc]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

/-- The iterated carré du champ `Γ₂(f) = ½(L Γ(f) - 2Γ(f, Lf))` on Euclidean Gaussian space.

It measures the curvature of the diffusion; for the Gaussian measure `Γ₂(f) ≥ Γ(f)` (the
Bakry–Émery condition `CD(1, ∞)`). -/
noncomputable def carreduChamp2Euc {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  -- Γ₂(f) = ½(L(Γ(f)) - 2Γ(f, Lf))
  let gamma_f : GaussianSpaceEuc n → ℝ := fun y => carreduChampSelfEuc f y
  let Lf : GaussianSpaceEuc n → ℝ := fun y => ouGeneratorEuc f y
  (1/2) * (ouGeneratorEuc gamma_f x - 2 * carreduChampEuc f Lf x)



end Gaussian
