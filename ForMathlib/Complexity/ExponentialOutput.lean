import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponential output length

A family with polynomially sized inputs and exponentially long outputs
rules out a polynomial output-length bound.
-/

namespace ForMathlib

open Turing.MultiTapeTM Asymptotics Filter

theorem not_polyBounded_pow {b : ℕ} (hb : 1 < b) :
    ¬ PolyBounded id (fun n : ℕ => b ^ n) := by
  intro h
  obtain ⟨d, hd⟩ := h.exists_le_self_pow
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hsmall :
      (fun n : ℕ => (n : ℝ) ^ d) =o[atTop] (fun n : ℕ => (b : ℝ) ^ n) :=
    isLittleO_pow_const_const_pow_of_one_lt d hbR
  have hlarge :
      (fun n : ℕ => (b : ℝ) ^ n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ d) := by
    refine IsBigO.of_bound (d : ℝ) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hd n hn
  apply hsmall.not_isBigO _ hlarge
  exact (eventually_ge_atTop (1 : ℕ)).frequently.mono fun n hn => by
    positivity

/-- An exponential lower bound along a polynomially sized family excludes a polynomial bound
on all inputs. -/
theorem not_polyBounded_of_exponential_family {X : Type*} {size cost : X → ℕ}
    (family : ℕ → X) {b : ℕ} (hb : 1 < b)
    (hsize : PolyBounded id (fun n => size (family n)))
    (hlower : ∀ n, b ^ n ≤ cost (family n)) :
    ¬ PolyBounded size cost :=
  fun h => not_polyBounded_pow hb ((h.comp hsize).mono hlower)

end ForMathlib
