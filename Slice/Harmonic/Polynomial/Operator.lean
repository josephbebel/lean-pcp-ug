import Slice.Harmonic.Polynomial.Restrict
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The harmonic operator on multilinear polynomials

Defines `harmonicOp`, the coefficientwise form of `∑_i ∂/∂x_i` on multilinear polynomials, and
the up operator `upOp`; proves the multilinearity and discrete-derivative identities for
evaluation, and that `harmonicOp` matches the discrete harmonicity sum
(`harmonicOp_eval`). Also defines the submodules `harmonicSubmodule` and `degreeLeSubmodule`.
-/

open Slice.MultilinearPoly
open Finset

noncomputable section

namespace Slice

open scoped BigOperators

/-! ### Harmonic operator on multilinear polynomials -/

namespace MultilinearPoly
open Boolean

open scoped BigOperators

/-- The linear map sending a coefficient function `Finset (Fin n) → ℝ` to the multilinear
polynomial with those coefficients. It is surjective, which gives finite-dimensionality of
`MultilinearPoly n`. -/
noncomputable def fromCoeff (n : ℕ) : (Finset (Fin n) → ℝ) →ₗ[ℝ] MultilinearPoly n where
  toFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma fromCoeff_surjective (n : ℕ) : Function.Surjective (fromCoeff n) := by
  intro p
  refine ⟨p.coeff, ?_⟩
  cases p
  rfl

instance (n : ℕ) : FiniteDimensional ℝ (MultilinearPoly n) := by
  classical
  have : FiniteDimensional ℝ (Finset (Fin n) → ℝ) := by infer_instance
  refine LinearMap.finiteDimensional_of_surjective (fromCoeff n) ?_
  exact LinearMap.range_eq_top.2 (fromCoeff_surjective n)

/-- Product over a set with one element updated: if `i ∉ S`, update doesn't affect the product. -/
lemma prod_update_of_not_mem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (hi : i ∉ S) : ∏ j ∈ S, Function.update x i t j = ∏ j ∈ S, x j := by
  apply Finset.prod_congr rfl
  intro j hj
  exact Function.update_of_ne (ne_of_mem_of_not_mem hj hi) t x

/-- Product over a set with one element updated: if `i ∈ S`, factor out `t`. -/
lemma prod_update_of_mem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (hi : i ∈ S) : ∏ j ∈ S, Function.update x i t j = t * ∏ j ∈ S.erase i, x j := by
  conv_lhs => rw [← Finset.insert_erase hi]
  rw [Finset.prod_insert (Finset.notMem_erase i S)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact Function.update_of_ne (Finset.ne_of_mem_erase hj) t x

/-- Discrete derivative identity for multilinear polynomials:
`p.eval(update x i 1) - p.eval(update x i 0)` sums only monomials containing `i`. -/
theorem eval_update_sub_eval_update {n : ℕ} (p : MultilinearPoly n) (x : Fin n → ℝ) (i : Fin n) :
    p.eval (Function.update x i 1) - p.eval (Function.update x i 0) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        p.coeff S * ∏ j ∈ S.erase i, x j := by
  classical
  unfold MultilinearPoly.eval
  rw [← Finset.sum_sub_distrib]
  -- Rewrite each summand.
  have h_term : ∀ S : Finset (Fin n),
      p.coeff S * ∏ j ∈ S, Function.update x i 1 j -
      p.coeff S * ∏ j ∈ S, Function.update x i 0 j =
        if i ∈ S then p.coeff S * ∏ j ∈ S.erase i, x j else 0 := by
    intro S
    by_cases hi : i ∈ S
    · simp [hi, prod_update_of_mem]
    · simp [hi, prod_update_of_not_mem]
  simp_rw [h_term]
  rw [Finset.sum_ite]
  simp

/-- Multilinearity identity under evaluation:
`eval(update x i t) = (1-t) eval(update x i 0) + t eval(update x i 1)`. -/
theorem eval_update {n : ℕ} (p : MultilinearPoly n) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    p.eval (Function.update x i t) =
      (1 - t) * p.eval (Function.update x i 0) + t * p.eval (Function.update x i 1) := by
  classical
  unfold MultilinearPoly.eval
  -- Prove by termwise case split on whether `i ∈ S`.
  have h_term : ∀ S : Finset (Fin n),
      p.coeff S * ∏ j ∈ S, Function.update x i t j =
        (1 - t) * (p.coeff S * ∏ j ∈ S, Function.update x i 0 j) +
          t * (p.coeff S * ∏ j ∈ S, Function.update x i 1 j) := by
    intro S
    by_cases hi : i ∈ S
    · -- i ∈ S: factor out the updated coordinate.
      have ht : ∏ j ∈ S, Function.update x i t j = t * ∏ j ∈ S.erase i, x j :=
        prod_update_of_mem (S := S) (x := x) (i := i) (t := t) hi
      have h0 : ∏ j ∈ S, Function.update x i 0 j = 0 * ∏ j ∈ S.erase i, x j :=
        prod_update_of_mem (S := S) (x := x) (i := i) (t := 0) hi
      have h1 : ∏ j ∈ S, Function.update x i 1 j = 1 * ∏ j ∈ S.erase i, x j :=
        prod_update_of_mem (S := S) (x := x) (i := i) (t := 1) hi
      simp [ht, h0, h1]
      ring
    · -- i ∉ S: updates do not affect the product.
      have ht : ∏ j ∈ S, Function.update x i t j = ∏ j ∈ S, x j :=
        prod_update_of_not_mem (S := S) (x := x) (i := i) (t := t) hi
      have h0 : ∏ j ∈ S, Function.update x i 0 j = ∏ j ∈ S, x j :=
        prod_update_of_not_mem (S := S) (x := x) (i := i) (t := 0) hi
      have h1 : ∏ j ∈ S, Function.update x i 1 j = ∏ j ∈ S, x j :=
        prod_update_of_not_mem (S := S) (x := x) (i := i) (t := 1) hi
      simp [ht, h0, h1]
      ring
  have := congrArg (fun z => ∑ S : Finset (Fin n), z S) (funext h_term)
  simpa [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, add_assoc, add_left_comm,
    add_comm] using this

/-- The harmonic operator on multilinear polynomials, defined on coefficients by

`(harmonicOp p).coeff T = ∑_{i ∉ T} p.coeff (insert i T)`.

This corresponds to the polynomial `∑_i ∂p/∂x_i` when partial derivatives are interpreted
as discrete derivatives (valid for multilinear polynomials).
-/
noncomputable def harmonicOp {n : ℕ} : MultilinearPoly n →ₗ[ℝ] MultilinearPoly n where
  toFun p :=
    ⟨fun T =>
      ∑ i : Fin n, if i ∈ T then 0 else p.coeff (insert i T)⟩
  map_add' p q := by
    ext T
    classical
    -- Split the summand pointwise, then use `sum_add_distrib`.
    have hsplit :
        ∀ i : Fin n,
          (if i ∈ T then (0 : ℝ) else p.coeff (insert i T) + q.coeff (insert i T)) =
            (if i ∈ T then (0 : ℝ) else p.coeff (insert i T)) +
            (if i ∈ T then (0 : ℝ) else q.coeff (insert i T)) := by
      intro i
      by_cases hi : i ∈ T <;> simp [hi]
    calc
      (∑ i : Fin n, if i ∈ T then 0 else (p + q).coeff (insert i T))
          = ∑ i : Fin n, if i ∈ T then 0 else p.coeff (insert i T) + q.coeff (insert i T) := by
              apply Finset.sum_congr rfl
              intro i _
              by_cases hi : i ∈ T <;> simp [hi]
      _ = ∑ i : Fin n,
            ((if i ∈ T then (0 : ℝ) else p.coeff (insert i T)) +
              (if i ∈ T then (0 : ℝ) else q.coeff (insert i T))) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hsplit i
      _ = (∑ i : Fin n, if i ∈ T then 0 else p.coeff (insert i T)) +
            ∑ i : Fin n, if i ∈ T then 0 else q.coeff (insert i T) := by
              simp [Finset.sum_add_distrib]
  map_smul' a p := by
    ext T
    classical
    -- Pull out the scalar from the sum.
    have hsplit :
        ∀ i : Fin n,
          (if i ∈ T then (0 : ℝ) else (a • p).coeff (insert i T)) =
            a * (if i ∈ T then (0 : ℝ) else p.coeff (insert i T)) := by
      intro i
      by_cases hi : i ∈ T <;> simp [hi]
    calc
      (∑ i : Fin n, if i ∈ T then 0 else (a • p).coeff (insert i T))
          = ∑ i : Fin n, a * (if i ∈ T then (0 : ℝ) else p.coeff (insert i T)) := by
              apply Finset.sum_congr rfl
              intro i _
              simp
      _ = a * ∑ i : Fin n, (if i ∈ T then (0 : ℝ) else p.coeff (insert i T)) := by
              simp [Finset.mul_sum]

@[simp] lemma harmonicOp_coeff {n : ℕ} (p : MultilinearPoly n) (T : Finset (Fin n)) :
    (harmonicOp (n := n) p).coeff T = ∑ i : Fin n, if i ∈ T then 0 else p.coeff (insert i T) := rfl

/-- The "up operator" on multilinear polynomials, defined on coefficients by

`(upOp p).coeff S = ∑_{i ∈ S} p.coeff (S.erase i)`.

With respect to the coefficient dot product, it is the transpose of `harmonicOp`. -/
noncomputable def upOp {n : ℕ} : MultilinearPoly n →ₗ[ℝ] MultilinearPoly n where
  toFun p :=
    ⟨fun S => S.sum (fun i => p.coeff (S.erase i))⟩
  map_add' p q := by
    classical
    ext S
    simp [Finset.sum_add_distrib]
  map_smul' a p := by
    classical
    ext S
    simp [Finset.mul_sum]

@[simp] lemma upOp_coeff {n : ℕ} (p : MultilinearPoly n) (S : Finset (Fin n)) :
    (upOp (n := n) p).coeff S = S.sum (fun i => p.coeff (S.erase i)) := rfl

/-- `harmonicOp` matches the discrete harmonicity sum when evaluating a polynomial. -/
lemma harmonicOp_eval {n : ℕ} (p : MultilinearPoly n) (x : Fin n → ℝ) :
    (harmonicOp (n := n) p).eval x =
      ∑ i : Fin n, (p.eval (Function.update x i 1) - p.eval (Function.update x i 0)) := by
  classical
  -- Rewrite each discrete derivative using `eval_update_sub_eval_update`, then reindex
  -- by `T = S.erase i` (so `S = insert i T` and `i ∉ T`).
  have hpartial : ∀ i : Fin n,
      p.eval (Function.update x i 1) - p.eval (Function.update x i 0) =
        ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => i ∈ S),
          p.coeff S * ∏ j ∈ S.erase i, x j := by
    intro i
    simpa using (eval_update_sub_eval_update (p := p) (x := x) (i := i))

  -- For fixed `i`, reindex subsets `S` with `i ∈ S` by `T = S.erase i` with `i ∉ T`.
  have hreindex_one (i : Fin n) :
      (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => i ∈ S),
          p.coeff S * ∏ j ∈ S.erase i, x j) =
        ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin n) => i ∉ T),
          p.coeff (insert i T) * ∏ j ∈ T, x j := by
    classical
    -- Use `sum_bij` between the two filtered finsets.
    refine Finset.sum_bij
      (fun S _ => S.erase i) ?map ?inj ?surj ?val
    · intro S hS
      -- `S.erase i` satisfies `i ∉` and is of course a finset of `Fin n`.
      have hiS : i ∈ S := by
        simpa [Finset.mem_filter] using (Finset.mem_filter.mp hS).2
      have : i ∉ S.erase i := by simp
      simp [Finset.mem_filter, this]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hi₁ : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hi₂ : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      -- Reconstruct via `insert_erase`.
      have hrec₁ : insert i (S₁.erase i) = S₁ := Finset.insert_erase hi₁
      have hrec₂ : insert i (S₂.erase i) = S₂ := Finset.insert_erase hi₂
      have : insert i (S₁.erase i) = insert i (S₂.erase i) := by simp [hEq]
      simpa [hrec₁, hrec₂] using this
    · intro T hT
      -- Given `T` with `i ∉ T`, take `S = insert i T`.
      have hiT : i ∉ T := (Finset.mem_filter.mp hT).2
      refine ⟨insert i T, ?_, ?_⟩
      · simp [Finset.mem_filter, hiT]
      · -- (insert i T).erase i = T
        simp [hiT]
    · intro S hS
      have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
      -- Show summands match after the map `S ↦ S.erase i`.
      simp [Finset.insert_erase hiS]

  -- RHS = ∑ i, ∑ T with i ∉ T, p.coeff(insert i T) * ∏_{j∈T} x j.
  have hRHS :
      (∑ i : Fin n, (p.eval (Function.update x i 1) - p.eval (Function.update x i 0))) =
        ∑ i : Fin n, ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin n) => i ∉ T),
          p.coeff (insert i T) * ∏ j ∈ T, x j := by
    simp_rw [hpartial]
    apply Finset.sum_congr rfl
    intro i _
    simp [hreindex_one i]

  -- Swap the order of summation: the inner sum over `i` is the `harmonicOp` coefficient.
  have hSwap :
      (∑ i : Fin n, ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin n) => i ∉ T),
          p.coeff (insert i T) * ∏ j ∈ T, x j) =
        ∑ T : Finset (Fin n),
          (∑ i : Fin n, if i ∈ T then 0 else p.coeff (insert i T)) * ∏ j ∈ T, x j := by
    classical
    -- Turn the filtered inner sum into an `if` over all T.
    have hIf :
        (∑ i : Fin n, ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin n) => i ∉ T),
            p.coeff (insert i T) * ∏ j ∈ T, x j) =
          ∑ i : Fin n, ∑ T : Finset (Fin n),
            (if i ∈ T then 0 else p.coeff (insert i T) * ∏ j ∈ T, x j) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Finset.sum_filter]
    calc
      (∑ i : Fin n, ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin n) => i ∉ T),
          p.coeff (insert i T) * ∏ j ∈ T, x j)
          = ∑ i : Fin n, ∑ T : Finset (Fin n),
              (if i ∈ T then 0 else p.coeff (insert i T) * ∏ j ∈ T, x j) := hIf
      _ = ∑ T : Finset (Fin n), ∑ i : Fin n,
              (if i ∈ T then 0 else p.coeff (insert i T) * ∏ j ∈ T, x j) := by
              simpa using (Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
                (t := (Finset.univ : Finset (Finset (Fin n))))
                (f := fun i T => if i ∈ T then 0 else p.coeff (insert i T) * ∏ j ∈ T, x j))
      _ = ∑ T : Finset (Fin n),
            (∑ i : Fin n, if i ∈ T then 0 else p.coeff (insert i T)) * ∏ j ∈ T, x j := by
              apply Finset.sum_congr rfl
              intro T _
              -- Factor `∏_{j∈T} x j` out of the inner sum.
              -- Each summand is either 0 or `p.coeff (insert i T) * prodT`.
              simp [Finset.mul_sum, mul_comm]

  rw [hRHS]
  rw [hSwap]
  simp [MultilinearPoly.harmonicOp, MultilinearPoly.eval]

/-- Submodule of harmonic multilinear polynomials: `harmonicOp p = 0`. -/
noncomputable def harmonicSubmodule (n : ℕ) : Submodule ℝ (MultilinearPoly n) :=
  LinearMap.ker (harmonicOp (n := n))

/-- Submodule of multilinear polynomials of degree at most `d`: all coefficients on sets of size
greater than `d` vanish. -/
noncomputable def degreeLeSubmodule (n d : ℕ) : Submodule ℝ (MultilinearPoly n) where
  carrier := {p | MultilinearPoly.hasDegreeAtMost p d}
  zero_mem' := by
    intro S hS
    simp
  add_mem' hp hq := by
    intro S hS
    simp [MultilinearPoly.hasDegreeAtMost] at hp hq
    simp [hp S hS, hq S hS]
  smul_mem' a p hp := by
    intro S hS
    simp [MultilinearPoly.hasDegreeAtMost] at hp
    simp [hp S hS]


end MultilinearPoly
end Slice
