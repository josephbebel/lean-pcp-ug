import Slice.BKM.Gap.Basic
import Slice.FKN.MainTheorems
import Probability.Average.Fubini

/-!
# The BKM multislice as a Filmus multislice

The BKM (Braverman–Khot–Minzer) balanced multislice, the words of length `6n` over `Fin 3` using
each colour `2n` times, is the three-colour multislice `Slice.FKN.Multislice (6 * n) 3` with
weights `balancedWeights n`, to which Filmus's FKN (Friedgut–Kalai–Naor) theorem for the
multislice `Slice.FKN.fkn_multislice` applies. This file gives the identification `bkmToFkn` and
states the Boolean part of that theorem for indicators of subsets of the BKM multislice
(`fkn_multislice_bkm_indicator`).
-/

noncomputable section

open scoped BigOperators

namespace Slice.BKM.Gap

/-- The common color multiplicity in the BKM balanced multislice. -/
def balancedWeights (n : ℕ) : Fin 3 → ℕ := fun _ => 2 * n

/-- The BKM multislice and the Filmus multislice with weights `balancedWeights n` are the same
subtype of `Fin (6 * n) → Fin 3`. -/
def bkmToFkn (n : ℕ) :
    MultiSlice n ≃ Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) :=
  { toFun := fun x => ⟨x.1, by
      intro a
      simpa [balancedWeights] using x.2 a⟩
    invFun := fun u => ⟨u.1, by
      intro a
      simpa [balancedWeights] using u.2 a⟩
    left_inv := by
      intro x
      rfl
    right_inv := by
      intro u
      rfl }

/-- The three BKM color classes exhaust the `6 * n` coordinates. -/
theorem balancedWeights_sum (n : ℕ) :
    ∑ a : Fin 3, balancedWeights n a = 6 * n := by
  simp [balancedWeights]
  ring

/-- The BKM weights are `1/4`-balanced in the sense of `Slice.FKN.IsBalanced`. -/
theorem balancedWeights_balanced (n : ℕ) :
    Slice.FKN.IsBalanced (6 * n) 3 (balancedWeights n) (1 / 4 : ℝ) := by
  intro a
  simp only [balancedWeights]
  norm_num [Nat.cast_mul]
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]

/-- The corresponding Filmus multislice is nonempty. -/
theorem balancedWeights_nonempty (n : ℕ) :
    Nonempty (Slice.FKN.Multislice (6 * n) 3 (balancedWeights n)) :=
  Slice.FKN.Multislice.nonempty (balancedWeights_sum n)

/-- The indicator of a subset of the BKM multislice, as a function on the Filmus multislice. -/
def bkmIndicatorOnFkn (n : ℕ) (A : Finset (MultiSlice n)) :
    Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ :=
  fun u => if (bkmToFkn n).symm u ∈ A then 1 else 0

theorem isBooleanFun_bkmIndicatorOnFkn (n : ℕ) (A : Finset (MultiSlice n)) :
    Slice.FKN.IsBooleanFun (bkmIndicatorOnFkn n A) := by
  intro u
  by_cases hu : (bkmToFkn n).symm u ∈ A <;> simp [bkmIndicatorOnFkn, hu]

theorem bkmIndicatorOnFkn_comp (n : ℕ) (A : Finset (MultiSlice n))
    (x : MultiSlice n) :
    bkmIndicatorOnFkn n A (bkmToFkn n x) = indicatorFn n A x := by
  simp [bkmIndicatorOnFkn, indicatorFn]

/-! The multislice FKN theorem `Slice.FKN.fkn_multislice` is used as stated. The theorem below
specializes it to the BKM multislice and reindexes the uniform average. -/

/-- **The multislice FKN theorem for BKM indicators.**

There are `N` and `K > 0` such that for `n ≥ N`, every subset `A` of the BKM multislice whose
indicator has degree-one residual `ε` (`Slice.FKN.degreeOneResidualSq`) is close to a Boolean
dictator `g`: `E_x[(1_A(x) - g(x))²] ≤ 4ε + Kε²`. The dictator is identified with a BKM
coordinate-colour set by `fkn_boolean_dictator_to_bkm_dictator`.
-/
theorem fkn_multislice_bkm_indicator :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧
      ∀ (n : ℕ), N ≤ n →
        ∀ (A : Finset (MultiSlice n)) (ε : ℝ),
          Slice.FKN.degreeOneResidualSq (6 * n) 3 (balancedWeights n)
              (bkmIndicatorOnFkn n A) = ε →
          ∃ g : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ,
            Slice.FKN.IsBooleanDictator g ∧
              Probability.avg (fun x : MultiSlice n =>
                (indicatorFn n A x - g (bkmToFkn n x)) ^ 2) ≤
                4 * ε + K * ε ^ 2 := by
  obtain ⟨N₀, K, hK, hFKN⟩ :=
    Slice.FKN.fkn_multislice 3 (by omega) (1 / 4 : ℝ) (by norm_num)
  refine ⟨N₀, K, hK, ?_⟩
  intro n hn A ε hε
  have hN : N₀ ≤ 6 * n := by omega
  have hFKN' := hFKN (6 * n) (balancedWeights n) hN
    (balancedWeights_sum n) (balancedWeights_balanced n)
  obtain ⟨_, hBoolean⟩ := hFKN'
  obtain ⟨g, hg, herror⟩ := hBoolean (bkmIndicatorOnFkn n A) ε
    (isBooleanFun_bkmIndicatorOnFkn n A) hε
  refine ⟨g, hg, ?_⟩
  calc
    Probability.avg (fun x : MultiSlice n =>
        (indicatorFn n A x - g (bkmToFkn n x)) ^ 2) =
        Probability.avg (fun x : MultiSlice n =>
          (bkmIndicatorOnFkn n A (bkmToFkn n x) - g (bkmToFkn n x)) ^ 2) := by
      apply congrArg Probability.avg
      funext x
      rw [bkmIndicatorOnFkn_comp]
    _ = Probability.avg (fun u =>
        (bkmIndicatorOnFkn n A u - g u) ^ 2) := by
      simpa using Probability.avg_equiv (bkmToFkn n)
        (fun u => (bkmIndicatorOnFkn n A u - g u) ^ 2)
    _ ≤ 4 * ε + K * ε ^ 2 := herror

end Slice.BKM.Gap
