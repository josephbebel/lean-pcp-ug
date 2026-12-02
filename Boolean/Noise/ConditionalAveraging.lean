import Boolean.Noise.Coordinate

/-!
# Conditional averaging on the Boolean cube

For a coordinate `i`, the conditional averaging operator is

  (C_i g)(x) = (g(x) + g(flipAt i x)) / 2.

We record:
* invariance of the uniform average under `C_i` (`avg_Ccoord`), and
* the L² contraction inequality `E[(C_i g)^2] ≤ E[g^2]` (`avg_sq_Ccoord_le`).

These identities are used in tensorization arguments for Bonami's `2 → 4` inequality.
-/

namespace Boolean.Cube

noncomputable section
open Classical

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Noise

/-- Conditional averaging over coordinate `i`. -/
def Ccoord (i : ι) (g : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => (g x + g (flipAt (ι := ι) i x)) / 2

@[simp] lemma Ccoord_apply (i : ι) (g : Ω ι → ℝ) (x : Ω ι) :
    Ccoord (ι := ι) i g x = (g x + g (flipAt (ι := ι) i x)) / 2 := rfl

/-- Conditional averaging preserves the uniform average: `E[C_i g] = E[g]`. -/
lemma avg_Ccoord (i : ι) (g : Ω ι → ℝ) :
    avg (Ccoord (ι := ι) i g) = avg g := by
  classical
  let σ : Ω ι → Ω ι := flipAt (ι := ι) i
  have hσ : Function.Involutive σ := flipAt_involutive (ι := ι) i
  -- From symmetrization: `∑ g = (1/2) * ∑ (g + g∘σ)`.
  have hs : (∑ x : Ω ι, g x) = (1 / 2 : ℝ) * ∑ x : Ω ι, (g x + g (σ x)) :=
    sum_symm_by_involution (σ := σ) hσ g
  -- Therefore `∑ (g + g∘σ) = 2 * ∑ g`.
  have hsum : (∑ x : Ω ι, (g x + g (σ x))) = 2 * ∑ x : Ω ι, g x := by
    have := congrArg (fun t : ℝ => (2 : ℝ) * t) hs
    simpa [mul_assoc, σ] using this.symm
  unfold avg Ccoord
  calc
    (1 : ℝ) / Fintype.card (Ω ι) * ∑ x : Ω ι, (Ccoord (ι := ι) i g x)
        = (1 : ℝ) / Fintype.card (Ω ι) * ∑ x : Ω ι, ((g x + g (σ x)) / 2) := by
            rfl
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ((1 / 2 : ℝ) * ∑ x : Ω ι, (g x + g (σ x))) := by
          simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum, Finset.sum_mul]
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ((1 / 2 : ℝ) * (2 * ∑ x : Ω ι, g x)) := by
          simp [hsum]
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ∑ x : Ω ι, g x := by ring

/-- Conditional averaging is an `L²` contraction: `E[(C_i g)²] ≤ E[g²]`. -/
lemma avg_sq_Ccoord_le (i : ι) (g : Ω ι → ℝ) :
    avg (fun x => (Ccoord (ι := ι) i g x) ^ 2) ≤ avg (fun x => (g x) ^ 2) := by
  classical
  let σ : Ω ι → Ω ι := flipAt (ι := ι) i
  have hσ : Function.Involutive σ := flipAt_involutive (ι := ι) i
  -- Pointwise: ((a+b)/2)^2 ≤ (a^2 + b^2)/2.
  have hpoint : ∀ x : Ω ι,
      ((g x + g (σ x)) / 2) ^ 2 ≤ ((g x) ^ 2 + (g (σ x)) ^ 2) / 2 := by
    intro x
    have : (g x + g (σ x)) ^ 2 ≤ 2 * ((g x) ^ 2 + (g (σ x)) ^ 2) := by
      nlinarith [sq_nonneg (g x - g (σ x))]
    have h4 : ((g x + g (σ x)) / 2) ^ 2 = (g x + g (σ x)) ^ 2 / 4 := by ring
    have h4' : ((g x) ^ 2 + (g (σ x)) ^ 2) / 2
        = (2 * ((g x) ^ 2 + (g (σ x)) ^ 2)) / 4 := by ring
    rw [h4, h4']
    exact (div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (4 : ℝ)))
  have havg :
      avg (fun x => ((g x + g (σ x)) / 2) ^ 2)
        ≤ avg (fun x => ((g x) ^ 2 + (g (σ x)) ^ 2) / 2) :=
    avg_le_avg hpoint
  -- `avg (g∘σ)^2 = avg g^2` by involution symmetry.
  have hs2 :
      (∑ x : Ω ι, (g x) ^ 2) =
        (1 / 2 : ℝ) * ∑ x : Ω ι, ((g x) ^ 2 + (g (σ x)) ^ 2) :=
    sum_symm_by_involution (σ := σ) hσ (fun x => (g x) ^ 2)
  have hsum2 :
      (∑ x : Ω ι, ((g x) ^ 2 + (g (σ x)) ^ 2)) = 2 * ∑ x : Ω ι, (g x) ^ 2 := by
    have := congrArg (fun t : ℝ => (2 : ℝ) * t) hs2
    simpa [mul_assoc, σ] using this.symm
  have hrhs :
      avg (fun x => ((g x) ^ 2 + (g (flipAt (ι := ι) i x)) ^ 2) / 2) = avg (fun x => (g x) ^ 2) := by
    have :
        avg (fun x => ((g x) ^ 2 + (g (σ x)) ^ 2) / 2) = avg (fun x => (g x) ^ 2) := by
      unfold avg
      calc
        (1 : ℝ) / Fintype.card (Ω ι) * ∑ x : Ω ι, (((g x) ^ 2 + (g (σ x)) ^ 2) / 2)
            = (1 : ℝ) / Fintype.card (Ω ι) * ((1 / 2 : ℝ) * ∑ x : Ω ι, ((g x) ^ 2 + (g (σ x)) ^ 2)) := by
                simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum, Finset.sum_mul]
        _ = (1 : ℝ) / Fintype.card (Ω ι) * ((1 / 2 : ℝ) * (2 * ∑ x : Ω ι, (g x) ^ 2)) := by
              simp [hsum2]
        _ = (1 : ℝ) / Fintype.card (Ω ι) * ∑ x : Ω ι, (g x) ^ 2 := by ring
    simpa [σ] using this
  have hL :
      avg (fun x => (Ccoord (ι := ι) i g x) ^ 2)
        = avg (fun x => ((g x + g (σ x)) / 2) ^ 2) := by
    rfl
  rw [hL]
  have := le_trans havg (le_of_eq (by
    simpa [σ] using hrhs))
  simpa using this

end Noise

end

end Boolean.Cube
