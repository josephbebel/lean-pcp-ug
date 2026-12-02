import Gaussian.Borell.Common
import Gaussian.NoiseStability.BorellDefs
import Gaussian.Calculus.Arithmetic
open Finset

/-!
# Normalizing a halfspace to a unit normal

The normalization used in the argument of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*: scaling `(a,b)` by a positive factor does not change the halfspace
`{x | ⟨a,x⟩ ≥ b}`. With `σ := √(∑ i, (a i)^2)`, `aN := a / σ` and `bN := b / σ`, we have
`∑ i, (aN i)^2 = 1` and the same halfspace (`halfspaceSet_normalize_eq`,
`exists_normalized_halfspace_params`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- The (unshifted) Gaussian halfspace set `{x | ∑ i, a i * x i ≥ b}`. -/
def halfspaceSet (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i : Fin n, a i * x i ≥ b}

/-- Normalization scale `σ := √(∑ i, (a i)^2)`. -/
def halfspaceSigma (a : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (a i) ^ 2)

/-- Normalized halfspace direction `aN := a / σ`. -/
def halfspaceNormal (a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => a i / halfspaceSigma (n := n) a

/-- Normalized threshold `bN := b / σ`. -/
def halfspaceThreshold (a : Fin n → ℝ) (b : ℝ) : ℝ :=
  b / halfspaceSigma (n := n) a

lemma halfspaceSigma_pos (a : Fin n → ℝ) (ha : a ≠ 0) :
    0 < halfspaceSigma (n := n) a := by
  have hsum_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by
    simpa [pow_two] using (sum_sq_pos_of_ne_zero (n := n) a ha)
  simpa [halfspaceSigma] using Real.sqrt_pos.2 hsum_pos

lemma halfspaceSigma_ne_zero (a : Fin n → ℝ) (ha : a ≠ 0) :
    halfspaceSigma (n := n) a ≠ 0 :=
  ne_of_gt (halfspaceSigma_pos (n := n) a ha)

lemma halfspaceNormal_sum_sq (a : Fin n → ℝ) (ha : a ≠ 0) :
    ∑ i : Fin n, (halfspaceNormal (n := n) a i) ^ 2 = 1 := by
  -- This is the standard computation: `∑ (a_i/σ)^2 = (∑ a_i^2) / σ^2 = 1`.
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (a i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hσ_ne : halfspaceSigma (n := n) a ≠ 0 := halfspaceSigma_ne_zero (n := n) a ha
  have hσ_sq : (halfspaceSigma (n := n) a) ^ 2 = ∑ i : Fin n, (a i) ^ 2 := by
    dsimp [halfspaceSigma]
    simpa [pow_two] using (Real.sq_sqrt hsum_nonneg)
  have hσsq_ne : (halfspaceSigma (n := n) a) ^ 2 ≠ 0 := pow_ne_zero 2 hσ_ne
  calc
    ∑ i : Fin n, (halfspaceNormal (n := n) a i) ^ 2
        = ∑ i : Fin n, (a i) ^ 2 / (halfspaceSigma (n := n) a) ^ 2 := by
            simp [halfspaceNormal, halfspaceSigma, div_pow]
    _ = (∑ i : Fin n, (a i) ^ 2) / (halfspaceSigma (n := n) a) ^ 2 := by
            -- pull the constant denominator out of the sum
            calc
              (∑ i : Fin n, (a i) ^ 2 / (halfspaceSigma (n := n) a) ^ 2)
                  = ∑ i : Fin n, (a i) ^ 2 * ((halfspaceSigma (n := n) a) ^ 2)⁻¹ := by
                      simp [div_eq_mul_inv]
              _ = (∑ i : Fin n, (a i) ^ 2) * ((halfspaceSigma (n := n) a) ^ 2)⁻¹ := by
                      simpa using
                        (Finset.sum_mul (s := Finset.univ) (f := fun i : Fin n => (a i) ^ 2)
                          (a := ((halfspaceSigma (n := n) a) ^ 2)⁻¹)).symm
              _ = (∑ i : Fin n, (a i) ^ 2) / (halfspaceSigma (n := n) a) ^ 2 := by
                      simp [div_eq_mul_inv]
    _ = 1 := by
            simp [hσ_sq.symm, div_self hσsq_ne]

lemma halfspaceNormal_sum_mul (a : Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, halfspaceNormal (n := n) a i * x i) =
      (∑ i : Fin n, a i * x i) / halfspaceSigma (n := n) a := by
  calc
    (∑ i : Fin n, halfspaceNormal (n := n) a i * x i)
        = ∑ i : Fin n, (a i / halfspaceSigma (n := n) a) * x i := by
            simp [halfspaceNormal]
    _ = ∑ i : Fin n, (a i * x i) / halfspaceSigma (n := n) a := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [div_mul_eq_mul_div]
    _ = (∑ i : Fin n, a i * x i) / halfspaceSigma (n := n) a := by
            calc
              (∑ i : Fin n, (a i * x i) / halfspaceSigma (n := n) a)
                  = ∑ i : Fin n, (a i * x i) * (halfspaceSigma (n := n) a)⁻¹ := by
                      simp [div_eq_mul_inv]
              _ = (∑ i : Fin n, a i * x i) * (halfspaceSigma (n := n) a)⁻¹ := by
                      simpa using
                        (Finset.sum_mul (s := Finset.univ) (f := fun i : Fin n => a i * x i)
                          (a := (halfspaceSigma (n := n) a)⁻¹)).symm
              _ = (∑ i : Fin n, a i * x i) / halfspaceSigma (n := n) a := by
                      simp [div_eq_mul_inv]

/-- For `a ≠ 0`, `{⟨a/σ, x⟩ ≥ b/σ} = {⟨a, x⟩ ≥ b}` with `σ = halfspaceSigma a`. -/
lemma halfspaceSet_normalize_eq (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0) :
    halfspaceSet (n := n) (halfspaceNormal (n := n) a) (halfspaceThreshold (n := n) a b) =
      halfspaceSet (n := n) a b := by
  classical
  have hσ_pos : 0 < halfspaceSigma (n := n) a := halfspaceSigma_pos (n := n) a ha
  ext x
  -- Reduce to comparing the scaled inequality `·/σ`.
  constructor
  · intro hx
    have hx' : b / halfspaceSigma (n := n) a ≤ (∑ i : Fin n, a i * x i) / halfspaceSigma (n := n) a := by
      simpa [halfspaceSet, halfspaceThreshold, ge_iff_le, halfspaceNormal_sum_mul] using hx
    have : b ≤ ∑ i : Fin n, a i * x i := (div_le_div_iff_of_pos_right hσ_pos).1 hx'
    simpa [halfspaceSet, ge_iff_le] using this
  · intro hx
    have hx' : b ≤ ∑ i : Fin n, a i * x i := by
      simpa [halfspaceSet, ge_iff_le] using hx
    have : b / halfspaceSigma (n := n) a ≤ (∑ i : Fin n, a i * x i) / halfspaceSigma (n := n) a :=
      (div_le_div_iff_of_pos_right hσ_pos).2 hx'
    simpa [halfspaceSet, halfspaceThreshold, ge_iff_le, halfspaceNormal_sum_mul] using this

/--
Every halfspace `{x | ∑ i, a i * x i ≥ b}` with `a ≠ 0` has a presentation `{x | ⟨aN, x⟩ ≥ bN}`
with `∑ (aN i)^2 = 1`; the proof takes `aN = a / σ`, `bN = b / σ`, `σ = √(∑ a_i^2)`.
-/
theorem exists_normalized_halfspace_params
    (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0) :
    ∃ aN bN : _, (∑ i : Fin n, (aN i) ^ 2 = 1) ∧
      halfspaceSet (n := n) aN bN = halfspaceSet (n := n) a b := by
  refine ⟨halfspaceNormal (n := n) a, halfspaceThreshold (n := n) a b, ?_, ?_⟩
  · simpa using halfspaceNormal_sum_sq (n := n) a ha
  · simpa using halfspaceSet_normalize_eq (n := n) a b ha
end
end Gaussian.RobustBorell
