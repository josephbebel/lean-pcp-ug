import Invariance.Mossel.MIST.Replacement.SummedBudget
import UniqueGames.LongCodeMOO.Coordinates.ReplacementChain

/-!
# Summing the one-coordinate `ζ_λ` replacement errors

The finite-to-Gaussian replacement in the proof of Theorem 6.3 of Mossel, *Gaussian bounds for
noise correlation of functions* replaces one coordinate block at a time. This file sums the
one-step error bounds: if step `i` changes the expectation of `ζ_λ` by at most
`(40 / λ) / 6 · 3 k · propBddCjAlphaFactor α d · I_i √I_i` (`gaussianBlockZetaStepInfluenceBudget`),
where `I_i` is the degree-`d` influence of coordinate `i`, then the whole replacement changes it
by at most the sum of these bounds. Under `I_i ≤ τ` for all `i` and low-degree variance at most
`1`, the sum is at most `A^d λ⁻¹ √τ` with `A = gaussianBlockZetaCjAbsorbBase α k`, independently
of the number of coordinates.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/-- The error bound `(40 / λ) / 6 · 3 k · propBddCjAlphaFactor α d · I_i √I_i` for the
replacement of coordinate `i`, where `I_i` is the degree-`d` influence of `Q` at `i`. -/
def gaussianBlockZetaStepInfluenceBudget
    (Q : VectorMultilinearCoefficientModel n m k)
    (α lam : ℝ) (d : ℕ) (i : Fin n) : ℝ :=
  (40 / lam) / 6 *
    (3 * ((k : ℝ) * propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))))

/--
The sum over `i` of `gaussianBlockZetaStepInfluenceBudget α lam d i` equals
`summedGaussianBlockZetaInfluenceBudget α lam d`.
-/
theorem sum_gaussianBlockZetaStepInfluenceBudget_eq_summedGaussianBlockZetaInfluenceBudget
    (Q : VectorMultilinearCoefficientModel n m k)
    (α lam : ℝ) (d : ℕ) :
    (∑ i : Fin n, Q.gaussianBlockZetaStepInfluenceBudget α lam d i)
      =
    Q.summedGaussianBlockZetaInfluenceBudget α lam d := by
  let c : ℝ := (40 / lam) / 6
  let a : ℝ := (k : ℝ) * propBddCjAlphaFactor α d
  let I : Fin n → ℝ :=
    fun i => Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)
  calc
    (∑ i : Fin n, Q.gaussianBlockZetaStepInfluenceBudget α lam d i)
        =
      ∑ i : Fin n, c * (3 * (a * I i)) := by
        rfl
    _ = c * (3 * (a * ∑ i : Fin n, I i)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum]
    _ = Q.summedGaussianBlockZetaInfluenceBudget α lam d := by
        rfl

/--
Telescoping: if `|E (i + 1) - E i|` is at most the step bound
`gaussianBlockZetaStepInfluenceBudget α lam d i` for every `i < n`, then `|E n - E 0|` is at most
`summedGaussianBlockZetaInfluenceBudget α lam d`. Here `E t` is the expectation after the first
`t` coordinates have been replaced.
-/
theorem abs_gaussianBlockZetaHybridEndpoints_le_summedBudget
    (Q : VectorMultilinearCoefficientModel n m k)
    (E : ℕ → ℝ) (α lam : ℝ) (d : ℕ)
    (hstep : ∀ i : Fin n,
      |E ((i : ℕ) + 1) - E (i : ℕ)|
        ≤ Q.gaussianBlockZetaStepInfluenceBudget α lam d i) :
    |E n - E 0| ≤ Q.summedGaussianBlockZetaInfluenceBudget α lam d := by
  have htelescope :=
    UniqueGames.abs_sub_le_sum_range_succ E n
  let stepNat : ℕ → ℝ := fun t =>
    if ht : t < n then
      Q.gaussianBlockZetaStepInfluenceBudget α lam d ⟨t, ht⟩
    else 0
  have hsum_steps :
      Finset.sum (Finset.range n) (fun t => |E (t + 1) - E t|)
        ≤
      Finset.sum (Finset.range n) stepNat := by
    refine Finset.sum_le_sum ?_
    intro t ht
    have htn : t < n := Finset.mem_range.mp ht
    simpa [stepNat, htn] using hstep ⟨t, htn⟩
  have hsum_eq :
      Finset.sum (Finset.range n) stepNat
        =
      ∑ i : Fin n, Q.gaussianBlockZetaStepInfluenceBudget α lam d i := by
    calc
      Finset.sum (Finset.range n) stepNat
          =
        ∑ i : Fin n, stepNat i := by
          exact (Fin.sum_univ_eq_sum_range stepNat n).symm
      _ =
        ∑ i : Fin n, Q.gaussianBlockZetaStepInfluenceBudget α lam d i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hi_lt : (i : ℕ) < n := i.isLt
          simp [stepNat, hi_lt]
  calc
    |E n - E 0|
        ≤ Finset.sum (Finset.range n) (fun t => |E (t + 1) - E t|) :=
        htelescope
    _ ≤
      Finset.sum (Finset.range n) stepNat :=
        hsum_steps
    _ =
      ∑ i : Fin n, Q.gaussianBlockZetaStepInfluenceBudget α lam d i :=
        hsum_eq
    _ =
      Q.summedGaussianBlockZetaInfluenceBudget α lam d := by
        exact
          Q.sum_gaussianBlockZetaStepInfluenceBudget_eq_summedGaussianBlockZetaInfluenceBudget
            α lam d

/--
If every step obeys its bound `gaussianBlockZetaStepInfluenceBudget`, every degree-`d` influence
is at most `τ` and the degree-`d` variance is at most `1`, then for `λ > 0`
`|E n - E 0| ≤ A^d λ⁻¹ √τ` with `A = gaussianBlockZetaCjAbsorbBase α k`, independently of `n`.
-/
theorem abs_gaussianBlockZetaHybridEndpoints_le_absorbBase_pow
    (Q : VectorMultilinearCoefficientModel n m k)
    (E : ℕ → ℝ) {α τ lam : ℝ} (hlam : 0 < lam) (d : ℕ)
    (hstep : ∀ i : Fin n,
      |E ((i : ℕ) + 1) - E (i : ℕ)|
        ≤ Q.gaussianBlockZetaStepInfluenceBudget α lam d i)
    (hsmall : ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1) :
    |E n - E 0| ≤
      gaussianBlockZetaCjAbsorbBase α k ^ d *
        ((1 / lam) * Real.sqrt τ) := by
  exact
    (Q.abs_gaussianBlockZetaHybridEndpoints_le_summedBudget
      E α lam d hstep).trans
      (Q.summedGaussianBlockZetaInfluenceBudget_le_absorbBase_pow
        hlam d hsmall hvar)

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
