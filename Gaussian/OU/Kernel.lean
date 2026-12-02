import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.GroupTheory.MonoidLocalization.Basic

import Gaussian.OU.NormBounds
import Gaussian.OU.PowerCoeff
import Gaussian.Measure.Density

/-!
# Ornstein–Uhlenbeck parameters, path and kernel density

The parameters `ouRho t = e^{-t}` and `ouSigma t = √(1 - e^{-2t})` with their bounds, the
Mehler path `ouPath s x z = ouRho s • x + ouSigma s • z` and its norm bounds, and the kernel
density `ouKernelDensity t x y` of `P_t` with respect to Lebesgue measure.
-/

namespace Gaussian
variable {n : ℕ}

/-! ## Ornstein–Uhlenbeck parameters (ρ, σ) -/

/-- The contraction parameter `ρ = exp(-t)` of the Ornstein–Uhlenbeck semigroup. -/
noncomputable def ouRho (t : ℝ) : ℝ := Real.exp (-t)

/-- The noise parameter `σ = √(1 - exp(-2t))` of the Ornstein–Uhlenbeck semigroup. -/
noncomputable def ouSigma (t : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-2 * t))

/-- `ρ = exp(-t) > 0` always. -/
lemma ouRho_pos (t : ℝ) : 0 < ouRho t := Real.exp_pos _

/-- `ρ = exp(-t) ≤ 1` when `t > 0`. -/
lemma ouRho_le_one (t : ℝ) (ht : 0 < t) : ouRho t ≤ 1 := by
  unfold ouRho
  have h : -t < 0 := by linarith
  exact le_of_lt (Real.exp_lt_one_iff.mpr h)

/-- `ρ = exp(-t) < 1` when `t > 0`. -/
lemma ouRho_lt_one (t : ℝ) (ht : 0 < t) : ouRho t < 1 := by
  unfold ouRho
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- `|ρ| ≤ 1` when `t > 0`. -/
lemma ouRho_abs_le_one (t : ℝ) (ht : 0 < t) : |ouRho t| ≤ 1 := by
  rw [abs_of_pos (ouRho_pos t)]
  exact ouRho_le_one t ht

/-- `σ = √(1 - exp(-2t)) ≥ 0` always. -/
lemma ouSigma_nonneg (t : ℝ) : 0 ≤ ouSigma t := Real.sqrt_nonneg _

/-- `σ = √(1 - exp(-2t)) ≤ 1` when `t ≥ 0`. -/
lemma ouSigma_le_one (t : ℝ) (_ht : 0 ≤ t) : ouSigma t ≤ 1 := by
  unfold ouSigma
  have h1 : 1 - Real.exp (-2 * t) ≤ 1 := by linarith [Real.exp_pos (-2 * t)]
  calc Real.sqrt (1 - Real.exp (-2 * t)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
    _ = 1 := Real.sqrt_one

/-- `|σ| ≤ 1` when `t ≥ 0`. -/
lemma ouSigma_abs_le_one (t : ℝ) (ht : 0 ≤ t) : |ouSigma t| ≤ 1 := by
  rw [abs_of_nonneg (ouSigma_nonneg t)]
  exact ouSigma_le_one t ht

/-- `σ > 0` when `t > 0`. -/
lemma ouSigma_pos {t : ℝ} (ht : 0 < t) : 0 < ouSigma t := by
  unfold ouSigma
  apply Real.sqrt_pos_of_pos
  have h : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- The Mehler path `ouPath s x z = ρ(s) x + σ(s) z`: `P_s f(x)` is the Gaussian average of
`f (ouPath s x Z)` over `Z ~ N(0, I)`. -/
noncomputable def ouPath (s : ℝ) (x z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ouRho s * x i + ouSigma s * z i

lemma ouPath_eq (s : ℝ) (x z : Fin n → ℝ) :
    ouPath (n := n) s x z = ouSigma s • z + ouRho s • x := by
  ext i
  simp [ouPath, Pi.add_apply, Pi.smul_apply, add_comm]

lemma hasFDerivAt_ouPath (s : ℝ) (x z : Fin n → ℝ) :
    HasFDerivAt (fun w : Fin n → ℝ => ouPath (n := n) s x w)
      (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) z := by
  -- `w ↦ ouSigma s • w + ouRho s • x` is affine with linear part `ouSigma s • 1`.
  have hlin :
      HasFDerivAt (fun w : Fin n → ℝ => ouSigma s • w)
        (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) z := by
    -- A continuous linear map has derivative equal to itself.
    simpa using ((ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).hasFDerivAt : _)
  have hconst :
      HasFDerivAt (fun _ : Fin n → ℝ => ouRho s • x)
        (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) z := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (ouRho s • x) z)
  -- rewrite the function as `ouSigma s • w + ouRho s • x`
  have : (fun w : Fin n → ℝ => ouPath (n := n) s x w) =
      fun w : Fin n → ℝ => ouSigma s • w + ouRho s • x := by
    funext w; simp [ouPath_eq, add_comm]
  -- combine linear + constant
  simpa [this] using hlin.const_add (ouRho s • x)

lemma ouPath_norm_le_of_nonneg {s : ℝ} (hs : 0 ≤ s) (x z : Fin n → ℝ) :
    ‖ouPath (n := n) s x z‖ ≤ ‖x‖ + ‖z‖ := by
  -- Use the generic bound `‖ρ•x + σ•z‖ ≤ ‖x‖ + ‖z‖` once we show `|ρ|,|σ| ≤ 1`.
  have hρ : |ouRho s| ≤ 1 := by
    have hρ_pos : 0 < ouRho s := by
      simp [ouRho, Real.exp_pos]
    have hρ_le : ouRho s ≤ 1 := by
      -- `exp(-s) ≤ 1` when `0 ≤ s`.
      have : -s ≤ 0 := by linarith
      simpa [ouRho] using (Real.exp_le_one_iff.mpr this)
    simpa [abs_of_pos hρ_pos] using hρ_le
  have hσ : |ouSigma s| ≤ 1 := by
    have hσ_nn : 0 ≤ ouSigma s := by
      simp [ouSigma, Real.sqrt_nonneg]
    rw [abs_of_nonneg hσ_nn]
    -- `sqrt u ≤ 1` when `u ≤ 1`.
    have hle : 1 - Real.exp (-2 * s) ≤ 1 := by linarith [Real.exp_pos (-2 * s)]
    simpa [ouSigma] using Real.sqrt_le_one.mpr hle
  have hpath : ouPath (n := n) s x z = ouRho s • x + ouSigma s • z := by
    ext i
    simp [ouPath, Pi.smul_apply]
  -- Apply the norm bound.
  simpa [hpath] using (norm_ou_path_le (E := (Fin n → ℝ)) (ρ := ouRho s) (σ := ouSigma s) hρ hσ x z)

lemma ouSigma_ne_zero {t : ℝ} (ht : 0 < t) : ouSigma t ≠ 0 :=
  ne_of_gt (ouSigma_pos ht)

lemma ouRho_sq (s : ℝ) : (ouRho s) ^ 2 = Real.exp (-2 * s) := by
  -- (exp(-s))^2 = exp(-2s)
  simp [ouRho, pow_two, ← Real.exp_add]
  ring_nf

lemma ouSigma_sq_of_nonneg {s : ℝ} (hs : 0 ≤ s) : (ouSigma s) ^ 2 = 1 - (ouRho s) ^ 2 := by
  have harg : 0 ≤ 1 - Real.exp (-2 * s) := by
    -- `exp (-2*s) ≤ 1` when `0 ≤ s`.
    have hs' : -2 * s ≤ 0 := by nlinarith
    have hexp : Real.exp (-2 * s) ≤ 1 := (Real.exp_le_one_iff).2 hs'
    exact sub_nonneg.mpr hexp
  have hrho : (Real.exp (-s)) ^ 2 = Real.exp (-2 * s) := by
    -- `(exp (-s))^2 = exp (-2*s)`
    simp [pow_two, ← Real.exp_add]
    ring_nf
  -- Expand and rewrite explicitly (avoids simp rewriting `-2*s` into `-(2*s)`).
  unfold ouSigma ouRho
  calc
    (Real.sqrt (1 - Real.exp (-2 * s))) ^ 2
        = 1 - Real.exp (-2 * s) := Real.sq_sqrt harg
    _ = 1 - (Real.exp (-s)) ^ 2 := by
          -- rewrite `exp (-2*s)` as `(exp (-s))^2`
          rw [← hrho]

/-- For `t > 0`, `‖ρ(t) x + σ(t) z‖ ≤ ‖x‖ + ‖z‖`. -/
lemma norm_ou_path_le_sum' {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (ht : 0 < t) (x z : E) :
    ‖ouRho t • x + ouSigma t • z‖ ≤ ‖x‖ + ‖z‖ :=
  norm_ou_path_le_sum (ouRho t) (ouSigma t)
    (ouRho_abs_le_one t ht) (ouSigma_abs_le_one t (le_of_lt ht)) x z

/-- The coordinate version on `Fin n → ℝ`: if `|ρ|, |σ| ≤ 1` then
`‖fun l => ρ * y l + σ * z l‖ ≤ ‖y‖ + ‖z‖`. -/
lemma norm_ou_path_pi_le {n : ℕ} (ρ σ : ℝ) (hρ : |ρ| ≤ 1) (hσ : |σ| ≤ 1)
    (y z : Fin n → ℝ) :
    ‖fun l => ρ * y l + σ * z l‖ ≤ ‖y‖ + ‖z‖ := by
  -- This is `‖ρ • y + σ • z‖` in the product space.
  have h_eq : (fun l => ρ * y l + σ * z l) = ρ • y + σ • z := by
    ext l; simp [Pi.smul_apply]
  rw [h_eq]
  exact norm_ou_path_le_sum ρ σ hρ hσ y z

/-- `‖ρy + σz‖^m ≤ c_m * (‖y‖^m + ‖z‖^m)` when `|ρ|, |σ| ≤ 1` and `m ≥ 0`, where
`c_m = powerCoeff m`. -/
lemma norm_ou_path_rpow_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ σ : ℝ) (hρ : |ρ| ≤ 1) (hσ : |σ| ≤ 1) (m : ℝ) (hm : 0 ≤ m) (x z : E) :
    ‖ρ • x + σ • z‖^m ≤ powerCoeff m * (‖x‖^m + ‖z‖^m) := by
  have h_norm := norm_ou_path_le_sum ρ σ hρ hσ x z
  calc ‖ρ • x + σ • z‖^m ≤ (‖x‖ + ‖z‖)^m :=
      Real.rpow_le_rpow (norm_nonneg _) h_norm hm
    _ ≤ powerCoeff m * (‖x‖^m + ‖z‖^m) := norm_rpow_add_le_powerCoeff_mul m hm x z

/-- The identity `ρ² + σ² = 1`. -/
lemma ouRho_sq_add_ouSigma_sq (t : ℝ) (_ht : 0 ≤ t) : (ouRho t)^2 + (ouSigma t)^2 = 1 := by
  unfold ouRho ouSigma
  have h_exp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_sq : Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 = 1 - Real.exp (-2 * t) := by
    apply Real.sq_sqrt
    linarith
  rw [h_sq]
  have h_exp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [h_exp]
  ring

/-- The `n`-dimensional Ornstein–Uhlenbeck transition kernel density `K_t(x, y)`.

For `t > 0`, this is the density of the distribution of `ρx + σZ` where `Z ~ N(0, I)`: the
product of one-dimensional Gaussian densities with mean `ρxᵢ` and variance `σ²`. -/
noncomputable def ouKernelDensity {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  let ρ := Gaussian.ouRho t
  let σsq := (Gaussian.ouSigma t)^2
  ∏ i : Fin n, gaussianDensity1D (ρ * x i) σsq (y i)

/-- The OU kernel density is non-negative. -/
lemma ouKernelDensity_nonneg {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) :
    0 ≤ ouKernelDensity t x y := by
  unfold ouKernelDensity gaussianDensity1D
  apply Finset.prod_nonneg
  intro i _
  apply mul_nonneg
  · apply inv_nonneg.mpr
    apply Real.sqrt_nonneg
  · exact Real.exp_nonneg _

/-- For t > 0, the OU kernel density is positive. -/
lemma ouKernelDensity_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    0 < ouKernelDensity t x y := by
  unfold ouKernelDensity gaussianDensity1D
  apply Finset.prod_pos
  intro i _
  apply mul_pos
  · apply inv_pos.mpr
    apply Real.sqrt_pos_of_pos
    apply mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos)
    have hσ := Gaussian.ouSigma_pos ht
    exact sq_pos_of_pos hσ
  · exact Real.exp_pos _
end Gaussian
