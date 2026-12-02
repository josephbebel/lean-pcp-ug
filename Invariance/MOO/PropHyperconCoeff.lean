import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Degree-`d` cubic-moment bound from noisy hypercontractivity

An abstract form of the core step of the hypercontractivity proposition for low-degree
polynomials in Section 3.2 of Mossel–O'Donnell–Oleszkiewicz (MOO), "Noise stability of functions
with low influences: invariance and optimality". If a coefficient-indexed third-moment functional
satisfies a noisy `L² → L³` estimate with parameter `η`, and the `L²` functional is diagonal in the
coefficients, then every polynomial of degree at most `d` satisfies the cubic-moment bound with
constant `η^{-3d}` (`Invariance.MOO.cubicMoment_le_of_noisy23`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Let `moment3`, `moment2` be functionals on coefficient vectors `ι → ℂ` with
`moment2 a = ∑_{i ∈ s} |a i|²`, and suppose the noisy estimate
`moment3 (η^{deg i} a i)ᵢ ≤ (moment2 a)^{3/2}` holds for all `a`, where `0 < η ≤ 1`. Then every `c`
with `deg i ≤ d` for `i ∈ s` satisfies `moment3 c ≤ η^{-3d} (moment2 c)^{3/2}`. -/
theorem _root_.Invariance.MOO.cubicMoment_le_of_noisy23
    {ι : Type*} [Fintype ι]
    (s : Finset ι) (deg : ι → ℕ) (d : ℕ)
    (moment3 moment2 : (ι → ℂ) → ℝ)
    (η : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hnoise :
      ∀ a : ι → ℂ,
        moment3 (fun i => (((η ^ deg i : ℝ) : ℂ) * a i))
          ≤ (moment2 a) ^ (3 / 2 : ℝ))
    (hdiag :
      ∀ a : ι → ℂ,
        moment2 a = Finset.sum s (fun i => Complex.normSq (a i)))
    (c : ι → ℂ)
    (hdeg : ∀ i ∈ s, deg i ≤ d) :
    moment3 c
      ≤
    ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
  let a : ι → ℂ := fun i => ((((η ^ deg i)⁻¹ : ℝ) : ℂ) * c i)
  have hscale : (fun i => (((η ^ deg i : ℝ) : ℂ) * a i)) = c := by
    funext i
    dsimp [a]
    have hpow_ne : (η ^ deg i : ℝ) ≠ 0 := pow_ne_zero _ (ne_of_gt hη0)
    have hmulR : (η ^ deg i : ℝ) * (η ^ deg i)⁻¹ = 1 := by
      field_simp [hpow_ne]
    have hmulC :
        (((η ^ deg i : ℝ) : ℂ) * (((η ^ deg i)⁻¹ : ℝ) : ℂ)) = 1 := by
      exact_mod_cast hmulR
    calc
      (((η ^ deg i : ℝ) : ℂ) * ((((η ^ deg i)⁻¹ : ℝ) : ℂ) * c i))
          = ((((η ^ deg i : ℝ) : ℂ) * (((η ^ deg i)⁻¹ : ℝ) : ℂ)) * c i) := by ring
      _ = 1 * c i := by rw [hmulC]
      _ = c i := by simp
  have hηinv_ge_one : 1 ≤ (η⁻¹ : ℝ) := by
    exact (one_le_inv₀ hη0).2 hη1
  have hterm_bound :
      ∀ i ∈ s,
        Complex.normSq (a i)
          ≤
        ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i) := by
    intro i hi
    have hdeg_le : deg i ≤ d := hdeg i hi
    have hηinv_nonneg : 0 ≤ (η⁻¹ : ℝ) := inv_nonneg.2 (le_of_lt hη0)
    have hpow_le :
        (η⁻¹ : ℝ) ^ deg i ≤ (η⁻¹ : ℝ) ^ d := by
      exact pow_le_pow_right₀ hηinv_ge_one hdeg_le
    have hsquare_le :
        (((η ^ deg i)⁻¹ : ℝ) ^ (2 : ℕ))
          ≤
        ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) := by
      calc
        (((η ^ deg i)⁻¹ : ℝ) ^ (2 : ℕ))
            = ((η⁻¹ : ℝ) ^ (2 * deg i : ℕ)) := by
                rw [inv_pow, ← pow_mul, Nat.mul_comm, ← inv_pow]
        _ ≤ ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) := by
              exact pow_le_pow_right₀ hηinv_ge_one (Nat.mul_le_mul_left 2 hdeg_le)
    calc
      Complex.normSq (a i)
          = (((η ^ deg i)⁻¹ : ℝ) ^ (2 : ℕ)) * Complex.normSq (c i) := by
              dsimp [a]
              rw [Complex.normSq_mul, Complex.normSq_ofReal]
              ring
      _ ≤ ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i) := by
            exact mul_le_mul_of_nonneg_right hsquare_le (Complex.normSq_nonneg _)
  have hmoment2_nonneg :
      0 ≤ moment2 c := by
    rw [hdiag c]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hmoment2_a_le :
      moment2 a
        ≤
      ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c := by
    rw [hdiag a]
    calc
      Finset.sum s (fun i => Complex.normSq (a i))
          ≤
      Finset.sum s (fun i => ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i)) := by
            exact Finset.sum_le_sum fun i hi => hterm_bound i hi
      _ = ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Finset.sum s (fun i => Complex.normSq (c i)) := by
            rw [Finset.mul_sum]
      _ = ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c := by rw [hdiag c]
  have hmoment2_a_nonneg : 0 ≤ moment2 a := by
    rw [hdiag a]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hpow_eval :
      ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ))
        =
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
    have hηinv_nonneg : 0 ≤ (η⁻¹ : ℝ) := inv_nonneg.2 (le_of_lt hη0)
    calc
      ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ))
          =
      (((η⁻¹ : ℝ) ^ (2 * d : ℕ)) ^ (3 / 2 : ℝ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
            rw [Real.mul_rpow (pow_nonneg hηinv_nonneg _) hmoment2_nonneg]
      _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
            congr 1
            calc
              (((η⁻¹ : ℝ) ^ (2 * d : ℕ)) ^ (3 / 2 : ℝ))
                  =
                ((η⁻¹ : ℝ) ^ ((2 * d : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
                    rw [← Real.rpow_natCast]
              _ = (η⁻¹ : ℝ) ^ (((2 * d : ℕ) : ℝ) * (3 / 2 : ℝ)) := by
                    rw [← Real.rpow_mul hηinv_nonneg]
              _ = (η⁻¹ : ℝ) ^ ((3 * d : ℕ) : ℝ) := by
                    congr 1
                    norm_num [Nat.cast_mul]
                    ring
              _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) := by
                    rw [Real.rpow_natCast]
  calc
    moment3 c
        = moment3 (fun i => (((η ^ deg i : ℝ) : ℂ) * a i)) := by rw [hscale]
    _ ≤ (moment2 a) ^ (3 / 2 : ℝ) := hnoise a
    _ ≤ ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ)) := by
          exact Real.rpow_le_rpow hmoment2_a_nonneg hmoment2_a_le (by positivity)
    _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := hpow_eval

end

end
end UniqueGames
