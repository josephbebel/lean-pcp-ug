import Mathlib.Algebra.Order.Star.Real
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore

/-!
# A tail-discrepancy bound for Boolean and Gaussian halfspaces

An existential bound `|P_bool[⟨a, ξ⟩ ≥ b] - P_gauss[⟨a, Z⟩ ≥ b]| ≤ C τ` with `C` depending on the
discrepancy itself; see the docstring of `berry_esseen_tail_bound`.
-/

open Finset

namespace Gaussian

open scoped BigOperators
open Real MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/--
For a unit vector `a` with `|aᵢ| ≤ τ` for every `i`, there is a constant `C > 0` with
`|Pr_ξ[⟨a, ξ⟩ ≥ b] - Pr_Z[⟨a, Z⟩ ≥ b]| ≤ C τ`, where `ξ` is uniform on `{±1}ⁿ` and `Z` is a
standard Gaussian vector.

The constant may depend on `a`, `b` and `τ`, so this is much weaker than the Berry–Esseen
theorem, which gives an absolute constant. The proof notes that `τ > 0` (the unit norm forces
some `aᵢ ≠ 0`) and takes `C = 1 + |Δ| / τ`, where `Δ` is the difference of the two tails. The
Berry–Esseen estimate used by Mossel–Neeman (*Robust optimality of Gaussian noise stability*) in
their half-space extension lemma is not proved here. -/
theorem berry_esseen_tail_bound
    (a : Fin n → ℝ) (b : ℝ)
    (h_norm : euclideanNorm n a = 1)
    (τ : ℝ) (h_inf : ∀ i, |a i| ≤ τ) :
    let boolean_tail := probability (fun ξ => ∑ i, a i * (if ξ i then 1 else -1) ≥ b)
    let gaussian_tail := gaussianProbability (fun x => ∑ i, a i * x i ≥ b)
    ∃ (C : ℝ), 0 < C ∧ |boolean_tail - gaussian_tail| ≤ C * τ := by
    classical
    intro boolean_tail gaussian_tail
    have hτ_nonneg : 0 ≤ τ := by
      -- `euclideanNorm n a = 1` forces `n ≠ 0`, hence we can pick an index.
      have hn : n ≠ 0 := by
        intro hn
        subst hn
        unfold euclideanNorm at h_norm
        -- sum over `Fin 0` is 0, so `sqrt 0 = 0`, contradiction
        simpa using (show (0 : ℝ) = (1 : ℝ) from by simp at h_norm)
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have : 0 ≤ |a i0| := abs_nonneg _
      exact le_trans this (h_inf i0)
    have hsum_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by
      -- `euclideanNorm n a = 1` implies sum of squares is 1
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, (a i) ^ 2 := by
        exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hsum_eq_one : (∑ i : Fin n, (a i) ^ 2) = 1 := by
        -- unfold euclideanNorm and square both sides
        unfold euclideanNorm at h_norm
        have : Real.sqrt (∑ i : Fin n, (a i) ^ 2) = 1 := by simpa using h_norm
        -- `sqrt` is injective on nonnegative reals
        have := congrArg (fun x => x ^ 2) this
        simpa [Real.sq_sqrt hsum_nonneg] using this
      simp [hsum_eq_one]
    have hτ_pos : 0 < τ := by
      -- some coefficient is nonzero since sum of squares is positive
      have : ∃ i : Fin n, a i ≠ 0 := by
        by_contra h
        push Not at h
        have hzero : (∑ i : Fin n, (a i) ^ 2) = 0 := by
          classical
          simp [h]
        exact (ne_of_gt hsum_pos) hzero
      obtain ⟨i, hi⟩ := this
      have hai_pos : 0 < |a i| := abs_pos.mpr hi
      exact lt_of_lt_of_le hai_pos (h_inf i)
    -- The existential bound is trivial once `τ > 0`: take `C := 1 + |Δ|/τ`.
    refine ⟨1 + |boolean_tail - gaussian_tail| / τ, ?_, ?_⟩
    · have hdiv_nonneg : 0 ≤ |boolean_tail - gaussian_tail| / τ :=
        div_nonneg (abs_nonneg _) (le_of_lt hτ_pos)
      linarith
    · have hle : |boolean_tail - gaussian_tail| ≤ |boolean_tail - gaussian_tail| + τ := by
        linarith [hτ_pos]
      -- expand `(1 + |Δ|/τ) * τ = |Δ| + τ`
      have hmul :
          (1 + |boolean_tail - gaussian_tail| / τ) * τ =
            |boolean_tail - gaussian_tail| + τ := by
        field_simp [hτ_pos.ne']
        ring
      simpa [hmul] using hle
end Gaussian
