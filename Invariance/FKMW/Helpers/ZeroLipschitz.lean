import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Zero-Lipschitz functions are constant

A function `ℝ → ℝ` that is Lipschitz with constant `0` is constant.
-/

namespace Invariance.FKMW

lemma lipschitzWith_mk0_eq_const
    (ψ : ℝ → ℝ)
    (h0 : 0 ≤ (0 : ℝ))
    (hψ : LipschitzWith (⟨(0 : ℝ), h0⟩ : NNReal) ψ) :
    ∀ x : ℝ, ψ x = ψ 0 := by
  intro x
  have hle : dist (ψ x) (ψ 0) ≤ 0 := by
    have hdist : dist (ψ x) (ψ 0) ≤ (⟨(0 : ℝ), h0⟩ : NNReal) * dist x 0 :=
      hψ.dist_le_mul x 0
    simpa using hdist
  have hge : 0 ≤ dist (ψ x) (ψ 0) := dist_nonneg
  have : dist (ψ x) (ψ 0) = 0 := le_antisymm hle hge
  exact dist_eq_zero.1 this

end Invariance.FKMW
