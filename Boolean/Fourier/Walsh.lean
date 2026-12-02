import Probability.Average.Basic
import Boolean.Fourier.Basis

/-!
# Walsh characters on the Boolean cube

Basic identities for the Walsh characters `χ_A` on `Ω ι = ι → Bool` under the uniform measure:
`χ_A² = 1`, the product rule `χ_A χ_B = χ_{A Δ B}`, orthonormality, and the pointwise Fourier
expansion `f = ∑_A f̂(A) χ_A`.
-/

namespace Boolean.Cube

open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spin of coordinate `i` at `x`: `-1` if `x i = true` and `1` otherwise. -/
@[simp] def spin (x : Ω ι) (i : ι) : ℝ := if x i then (-1 : ℝ) else (1 : ℝ)

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma spin_sq (x : Ω ι) (i : ι) : spin x i ^ 2 = 1 := by
  -- `(-1)^2 = 1` and `1^2 = 1`
  by_cases h : x i <;> simp [spin, h]

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma χ_empty : χ (∅ : Finset ι) = (fun _ : Ω ι => (1 : ℝ)) := by
  funext x; simp [χ]

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma χ_sq (A : Finset ι) (x : Ω ι) : χ A x ^ 2 = 1 := by
  unfold χ
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Finset.prod_const_one (s := A)]
  congr 1
  funext i
  rw [sq]
  exact sgn_sq (x i)

omit [Fintype ι] in
/-- `χ_A · χ_B = χ_{A Δ B}` pointwise. -/
lemma χ_mul (A B : Finset ι) :
  (fun x => χ A x * χ B x) = (fun x => χ (A ∆ B) x) := by
  funext x
  unfold χ
  classical
  -- Coordinates in `A ∩ B` appear twice on the left and contribute `sgn² = 1`.
  -- Use partition: A = (A \ B) ∪ (A ∩ B), B = (B \ A) ∪ (A ∩ B)
  conv_lhs => arg 1; rw [show A = (A \ B) ∪ (A ∩ B) by ext; simp]
  conv_lhs => arg 2; rw [show B = (B \ A) ∪ (A ∩ B) by ext; simp; tauto]
  rw [Finset.prod_union (Finset.disjoint_sdiff_inter A B)]
  rw [Finset.prod_union (by rw [Finset.disjoint_iff_inter_eq_empty]; ext; simp; tauto)]
  rw [mul_mul_mul_comm]
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => sgn_sq (x i)), Finset.prod_const_one, mul_one]
  rw [show A ∆ B = (A \ B) ∪ (B \ A) by ext; simp [Finset.mem_symmDiff]]
  symm
  apply Finset.prod_union
  rw [Finset.disjoint_iff_inter_eq_empty]; ext; simp

/-- Orthonormality of the Walsh characters under the uniform measure. -/
lemma χ_orthonormal (A B : Finset ι) :
  avg (fun x => χ A x * χ B x) = (if A = B then 1 else 0) := by
  have := chi_orthonormal A B
  unfold ip at this
  exact this

/-- Fourier expansion: `f x = ∑_A f̂(A) χ_A(x)` for every `x`. The proof expands `f x` with the
`dirichlet_kernel` identity `∑_A χ_A(y) χ_A(x) = 2^|ι| · [y = x]`. -/
lemma fourier_expand (f : Ω ι → ℝ) :
  (fun x => f x) = (fun x => ∑ A : Finset ι, fhat f A * χ A x) := by
  funext x
  unfold fhat ip avg
  show f x = ∑ A, ((1 : ℝ) / Fintype.card (Ω ι) * ∑ y, f y * χ A y) * χ A x
  have hcard := card_Omega_real (ι := ι)
  have hcard_ne : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc f x
      = (1 : ℝ) / Fintype.card (Ω ι) * (f x * (2 : ℝ) ^ Fintype.card ι) := by
          rw [← hcard]; field_simp [hcard_ne]
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ∑ y : Ω ι, f y * if y = x then (2 : ℝ) ^ Fintype.card ι else 0 := by
          congr 1
          symm
          trans (∑ y : Ω ι, if y = x then f y * (2 : ℝ) ^ Fintype.card ι else 0)
          · apply Finset.sum_congr rfl
            intro y _
            split_ifs with h
            · rfl
            · ring
          · rw [Finset.sum_ite_eq']
            simp
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ∑ y : Ω ι, f y * (∑ A, χ A y * χ A x) := by
          congr 1
          apply Finset.sum_congr rfl
          intro y _
          congr 1
          rw [dirichlet_kernel y x]
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ∑ y : Ω ι, ∑ A, (f y * χ A y * χ A x) := by
          congr 1
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          congr 1
          ext A
          ring
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ∑ A, ∑ y : Ω ι, (f y * χ A y * χ A x) := by
          congr 1; exact Finset.sum_comm
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ∑ A, (∑ y : Ω ι, f y * χ A y) * χ A x := by
          congr 1
          apply Finset.sum_congr rfl
          intro A _
          rw [← Finset.sum_mul]
    _ = ∑ A, ((1 : ℝ) / Fintype.card (Ω ι) * ∑ y : Ω ι, f y * χ A y) * χ A x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro A _
          ring


end Boolean.Cube
