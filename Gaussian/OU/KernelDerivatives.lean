import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Gaussian.OU.Kernel
import Gaussian.Calculus.Arithmetic
import Gaussian.Calculus.ExpDecay

/-!
# Time derivatives of the Mehler path

Derivatives in `t` of `ρ(t) = e^{-t}`, `σ(t)² = 1 - e^{-2t}` and `σ(t)`, and of the path
`s ↦ ρ(s) x + σ(s) z` appearing in Mehler's formula `P_t f(x) = E_z[f(ρ(t) x + σ(t) z)]`.
-/

namespace Gaussian
/-- The derivative of ρ(t) = exp(-t) is -exp(-t). -/
lemma hasDerivAt_rho (t : ℝ) : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  have h : HasDerivAt (fun s => -s) (-1) t := hasDerivAt_neg t
  exact h.exp.congr_deriv (by ring)

/-- The derivative of σ(t)² = 1 - exp(-2t) is 2·exp(-2t). -/
lemma hasDerivAt_sigma_sq (t : ℝ) :
    HasDerivAt (fun s => 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
  -- d/dt(1 - exp(-2t)) = 0 - exp(-2t) * (-2) = 2 * exp(-2t)
  have h1 : HasDerivAt (fun s => -2 * s) (-2) t := by
    have h := hasDerivAt_id t
    have h' := h.const_mul (-2 : ℝ)
    simp only [id_eq] at h'
    simpa using h'
  have h2 : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := h1.exp
  have h3 := (hasDerivAt_const t (1 : ℝ)).sub h2
  exact h3.congr_deriv (by ring)

/-- For t > 0, the derivative of σ(t) = √(1 - exp(-2t)) is exp(-2t) / √(1 - exp(-2t)). -/
lemma hasDerivAt_sigma (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => Real.sqrt (1 - Real.exp (-2 * s)))
               (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) t := by
  have h_pos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_t_pos ht
  have h_ne : 1 - Real.exp (-2 * t) ≠ 0 := ne_of_gt h_pos
  have h := (hasDerivAt_sigma_sq t).sqrt h_ne
  convert h using 1
  have h_sqrt_ne : Real.sqrt (1 - Real.exp (-2 * t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h_pos)
  field_simp [h_sqrt_ne]

lemma hasDerivAt_ouRho (s : ℝ) :
    HasDerivAt (fun r => ouRho r) (-ouRho s) s := by
  -- `d/ds exp(-s) = -exp(-s)`.
  exact hasDerivAt_rho s

lemma hasDerivAt_ouSigma {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => ouSigma r) (Real.exp (-2 * s) / ouSigma s) s := by
  simpa [ouSigma] using hasDerivAt_sigma s hs

/-- The time derivative `-ρ(s) x + (e^{-2s} / σ(s)) z` of the Ornstein–Uhlenbeck path
`s ↦ ρ(s) x + σ(s) z`, valid for `s > 0` (see `hasDerivAt_ouPath`). -/
noncomputable def ouPathDeriv (s : ℝ) (x z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (-ouRho s) * x i + (Real.exp (-2 * s) / ouSigma s) * z i

lemma hasDerivAt_ouPath_apply {s : ℝ} (hs : 0 < s) (x z : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun r => ouPath (n := n) r x z i) (ouPathDeriv (n := n) s x z i) s := by
  -- Expand `ouPath` as `ρ(s) * x_i + σ(s) * z_i` and differentiate termwise.
  have hρ : HasDerivAt (fun r => ouRho r * x i) ((-ouRho s) * x i) s := by
    simpa [mul_assoc] using (hasDerivAt_ouRho (s := s)).mul_const (x i)
  have hσ : HasDerivAt (fun r => ouSigma r * z i) ((Real.exp (-2 * s) / ouSigma s) * z i) s := by
    simpa [mul_assoc] using (hasDerivAt_ouSigma (s := s) hs).mul_const (z i)
  change HasDerivAt ((fun r => ouRho r * x i) + fun r => ouSigma r * z i)
    (ouPathDeriv (n := n) s x z i) s
  exact hρ.add hσ

/-- For `s > 0`, the path `r ↦ ouPath r x z = ρ(r) x + σ(r) z` has derivative
`ouPathDeriv s x z` at `s`. -/
lemma hasDerivAt_ouPath {s : ℝ} (hs : 0 < s) (x z : Fin n → ℝ) :
    HasDerivAt (fun r => ouPath (n := n) r x z) (ouPathDeriv (n := n) s x z) s := by
  -- `HasDerivAt` into a Pi type is coordinatewise.
  rw [hasDerivAt_pi]
  intro i
  simpa using hasDerivAt_ouPath_apply (n := n) (s := s) hs x z i

lemma ouPathDeriv_eq (s : ℝ) (x z : Fin n → ℝ) :
    ouPathDeriv (n := n) s x z =
      (-ouRho s) • x + (Real.exp (-2 * s) / ouSigma s) • z := by
  ext i
  simp [ouPathDeriv, Pi.add_apply, Pi.smul_apply]
end Gaussian
