import Mathlib

/-!
# Polynomial division and alternating binomial sums for Wilson's eigenvalues

Two elementary facts used in the analysis of Wilson's eigenvalues:

* `pole_peel`: a real polynomial `P` of degree `≥ 1` can be written as
  `P(x) = P(-a) + (x + a) R(x)` with `deg R = deg P - 1` and the same leading coefficient;
* `alt_sum_inv`: the partial-fraction identity
  `∑_{i ≤ m} (-1)^i C(m,i) / (x + i) = m! / ∏_{i ≤ m} (x + i)`, valid when no `x + i` vanishes.
-/

open Polynomial

namespace Invariance.FKMW

section

namespace Applications

noncomputable section

/-- Division by `x + a`: a real polynomial `P` of degree at least `1` equals
`P(-a) + (x + a) R(x)` for some `R` of degree `deg P - 1` with the same leading coefficient. -/
lemma pole_peel (P : ℝ[X]) (hP : 1 ≤ P.natDegree) (a : ℝ) :
    ∃ R : ℝ[X], R.natDegree = P.natDegree - 1 ∧ R.leadingCoeff = P.leadingCoeff ∧
      ∀ x : ℝ, P.eval x = P.eval (-a) + (x + a) * R.eval x := by
  set c : ℝ := P.eval (-a) with hc
  have hroot : IsRoot (P - C c) (-a) := by simp [IsRoot, hc]
  have hmonic : (X - C (-a) : ℝ[X]).Monic := monic_X_sub_C _
  refine ⟨(P - C c) /ₘ (X - C (-a)), ?_, ?_, ?_⟩
  · have h := mul_divByMonic_eq_iff_isRoot.mpr hroot
    have hdeg : (P - C c).natDegree = P.natDegree := natDegree_sub_C
    have := natDegree_divByMonic (P - C c) hmonic
    rw [hdeg, natDegree_X_sub_C] at this
    exact this
  · have h := mul_divByMonic_eq_iff_isRoot.mpr hroot
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP
    have hlt : (C c : ℝ[X]).degree < P.degree := by
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_eq_natDegree hP0]; exact_mod_cast hP
    have hlc : (P - C c).leadingCoeff = P.leadingCoeff := leadingCoeff_sub_of_degree_lt hlt
    have key : (P - C c).leadingCoeff = ((P - C c) /ₘ (X - C (-a))).leadingCoeff := by
      conv_lhs => rw [← h]
      rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
    rw [← hlc, key]
  · intro x
    have h := mul_divByMonic_eq_iff_isRoot.mpr hroot
    have := congrArg (eval x) h
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    linarith


open Finset in
/-- Pascal's rule applied to the alternating sum `∑_i (-1)^i C(m,i) / (x + i)`: the sum for `m + 1`
is the sum for `m` at `x` minus the sum for `m` at `x + 1`. -/
lemma alt_sum_pascal (m : ℕ) (x : ℝ) :
    ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) / (x + i) =
      ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (x + i) -
        ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (x + 1 + i) := by
  rw [sum_range_succ' _ (m + 1)]
  have e1 : ∀ i ∈ range (m + 1),
      (-1 : ℝ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℝ) / (x + ((i + 1 : ℕ) : ℝ)) =
        (-1 : ℝ) ^ (i + 1) * (m.choose i : ℝ) / (x + 1 + i) +
        (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) / (x + ((i + 1 : ℕ) : ℝ)) := by
    intro i _
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have : x + ((i + 1 : ℕ) : ℝ) = x + 1 + i := by push_cast; ring
    rw [this]; ring
  rw [sum_congr rfl e1, sum_add_distrib]
  have e2 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * (m.choose i : ℝ) / (x + 1 + i) =
      -∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (x + 1 + i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring
  have e3 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) /
        (x + ((i + 1 : ℕ) : ℝ)) + (-1 : ℝ) ^ 0 * (((m + 1).choose 0 : ℕ) : ℝ) / (x + ((0 : ℕ) : ℝ)) =
      ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (x + i) := by
    rw [sum_range_succ' (fun i => (-1 : ℝ) ^ i * (m.choose i : ℝ) / (x + i)) m, sum_range_succ]
    simp
  rw [e2]
  linarith [e3]

open Finset in
/-- Partial-fraction identity: if `x + i ≠ 0` for all `i ≤ m`, then
`∑_{i ≤ m} (-1)^i C(m,i) / (x + i) = m! / ∏_{i ≤ m} (x + i)`. Proved by induction on `m` using
`alt_sum_pascal`. -/
lemma alt_sum_inv (m : ℕ) : ∀ x : ℝ, (∀ i ≤ m, x + i ≠ 0) →
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (x + i) =
      (m.factorial : ℝ) / ∏ i ∈ range (m + 1), (x + i) := by
  induction m with
  | zero =>
    intro x hx
    have := hx 0 le_rfl
    simp
  | succ m ih =>
    intro x hx
    have hx1 : ∀ i ≤ m, x + i ≠ 0 := fun i hi => hx i (by omega)
    have hx2 : ∀ i ≤ m, x + 1 + i ≠ 0 := by
      intro i hi h
      have := hx (i + 1) (by omega)
      apply this; push_cast; linarith
    rw [alt_sum_pascal, ih x hx1, ih (x + 1) hx2]
    have hP1 : ∏ i ∈ range (m + 1 + 1), (x + (i : ℝ)) = (∏ i ∈ range (m + 1), (x + i)) * (x + (m + 1 : ℕ)) := by
      rw [prod_range_succ]
    have hP2 : ∏ i ∈ range (m + 1 + 1), (x + (i : ℝ)) = x * ∏ i ∈ range (m + 1), (x + 1 + i) := by
      rw [prod_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
      rw [mul_comm]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      ring
    have h0 : x + 0 ≠ 0 := by simpa using hx 0 (Nat.zero_le _)
    have hm1 : x + ((m + 1 : ℕ) : ℝ) ≠ 0 := hx (m + 1) le_rfl
    have hA : ∏ i ∈ range (m + 1), (x + (i : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => hx i (by have := mem_range.mp hi; omega)
    have hB : ∏ i ∈ range (m + 1), (x + 1 + (i : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => hx2 i (by have := mem_range.mp hi; omega)
    have hx0 : x ≠ 0 := by simpa using h0
    rw [Nat.factorial_succ]
    have hshift : ∏ i ∈ range (m + 1), (x + 1 + (i : ℝ)) =
        (∏ i ∈ range (m + 1), (x + (i : ℝ))) * (x + ((m + 1 : ℕ) : ℝ)) / x := by
      rw [← hP1, hP2]; field_simp
    rw [hshift, hP1]
    push_cast at hm1 ⊢
    field_simp
    ring

end

end Applications

end

end Invariance.FKMW
