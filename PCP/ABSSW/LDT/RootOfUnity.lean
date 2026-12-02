import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Root-of-unity cancellation for the low-degree test

The scalar identities behind the root-of-unity low-degree test of Amireddy–Behera–Srinivasan–
Sudan–Willumsgaard (A simple algebraic proof of the PCP theorem, ECCC TR26-134): the two
equations (2) and (3) of Fact 2.7, and Fact 2.8, which says that in characteristic two, for even
`c`, a polynomial of degree at most `c` evaluated at `u` equals the sum of its values at the `c + 1`
points `u + ζ^i v`, `ζ` a primitive `(c + 1)`-th root of unity. The file also shows that a
finite field has a primitive `k`-th root of unity whenever `k ∣ |F| - 1`.
-/

namespace PCP.ABSSW
section

noncomputable section

/-- A finite field contains a primitive `k`-th root of unity whenever `k` divides the
order `|F| - 1` of its unit group. Section 7 uses this to obtain the roots of unity for the
low-degree test and for the three-colouring encoding. -/
theorem exists_isPrimitiveRoot_of_dvd_card_sub_one {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (hdiv : k ∣ Fintype.card F - 1) :
    ∃ zeta : F, IsPrimitiveRoot zeta k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have horder : orderOf g = Fintype.card F - 1 := by
    calc
      orderOf g = Nat.card Fˣ := hg
      _ = Fintype.card Fˣ := Nat.card_eq_fintype_card
      _ = Fintype.card F - 1 := Fintype.card_units F
  let zeta : Fˣ := g ^ (orderOf g / k)
  refine ⟨zeta, IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_pow_orderOf_div
  · rw [horder]
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt Fintype.one_lt_card)
  · rw [horder]
    exact hdiv

/-- Fact 2.7 equation (3): if `ζ` is a primitive `(c + 1)`-th root of unity and
`0 < j < c + 1`, then `∑_{i=0}^{c} (ζ^j)^i = 0`. -/
theorem rootOfUnity_nonconstant_power_sum_eq_zero {F : Type*} [Field F]
    {c j : ℕ} {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hjpos : 0 < j) (hj : j < c + 1) :
    (∑ i ∈ Finset.range (c + 1), (zeta ^ j) ^ i) = 0 := by
  rw [geom_sum_eq (hzeta.pow_ne_one_of_pos_of_lt hjpos.ne' hj)]
  rw [← pow_mul, Nat.mul_comm j (c + 1), pow_mul, hzeta.pow_eq_one]
  simp

/-- Fact 2.7 equation (2): in characteristic two, `c + 2 = 0` in `F` when `c` is even. The
number `c + 2` counts the line samples, the `c + 1` root samples together with the
distinguished point. -/
theorem charTwo_even_degree_sample_count_eq_zero {F : Type*} [Field F]
    [CharP F 2] {c : ℕ} (hc : Even c) :
    ((c + 2 : ℕ) : F) = 0 := by
  rw [CharP.cast_eq_zero_iff F]
  obtain ⟨k, hk⟩ := hc
  rw [hk]
  omega

/-- Fact 2.8 for one monomial: in characteristic two, for even `c`, `j ≤ c` and `ζ` a
primitive `(c + 1)`-th root of unity, `∑_{i=1}^{c+1} (u + ζ^i v)^j = u^j`. The sum is
indexed by `i ∈ range (c + 1)` with exponent `i + 1`, matching the paper's
`i = 1, ..., c + 1`. -/
theorem rootOfUnity_monomial_eval_eq_sum {F : Type*} [Field F] [CharP F 2]
    {c j : ℕ} (hc : Even c) {zeta u v : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (hj : j ≤ c) :
    ∑ i ∈ Finset.range (c + 1), (u + zeta ^ (i + 1) * v) ^ j = u ^ j := by
  rw [show (fun i => (u + zeta ^ (i + 1) * v) ^ j) =
    fun i => ∑ k ∈ Finset.range (j + 1),
      u ^ k * (zeta ^ (i + 1) * v) ^ (j - k) * (j.choose k : F) by
      funext i
      rw [add_pow]]
  rw [Finset.sum_comm]
  rw [show (fun k => ∑ i ∈ Finset.range (c + 1),
    u ^ k * (zeta ^ (i + 1) * v) ^ (j - k) * (j.choose k : F)) =
    fun k => (u ^ k * v ^ (j - k) * (j.choose k : F)) *
      ∑ i ∈ Finset.range (c + 1), (zeta ^ (j - k)) ^ (i + 1) by
      funext k
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_pow, ← pow_mul, Nat.mul_comm (i + 1) (j - k)]
      ring]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    mul_one]
  have hsmall :
      ∑ k ∈ Finset.range j, u ^ k * v ^ (j - k) * (j.choose k : F) *
        ∑ i ∈ Finset.range (c + 1), (zeta ^ (j - k)) ^ (i + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k < j := Finset.mem_range.mp hk
    have hpos : 0 < j - k := Nat.sub_pos_of_lt hkj
    have hlt : j - k < c + 1 := by omega
    rw [show (∑ i ∈ Finset.range (c + 1), (zeta ^ (j - k)) ^ (i + 1)) = 0 by
      rw [show (fun i => (zeta ^ (j - k)) ^ (i + 1)) =
        fun i => zeta ^ (j - k) * (zeta ^ (j - k)) ^ i by
          funext i
          rw [pow_succ]
          ac_rfl]
      rw [← Finset.mul_sum,
        rootOfUnity_nonconstant_power_sum_eq_zero hzeta hpos hlt]
      simp]
    simp
  rw [hsmall, zero_add]
  simp only [one_pow]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcount : ((c + 1 : ℕ) : F) = 1 := by
    have hzero := charTwo_even_degree_sample_count_eq_zero (F := F) hc
    rw [show c + 2 = (c + 1) + 1 by omega, Nat.cast_add] at hzero
    have hzero' : ((c + 1 : ℕ) : F) + 1 = 0 := by
      simpa only [Nat.cast_one] using hzero
    calc
      ((c + 1 : ℕ) : F) = -1 := eq_neg_iff_add_eq_zero.mpr hzero'
      _ = 1 := by
        apply (eq_neg_iff_add_eq_zero.mpr ?_).symm
        rw [one_add_one_eq_two]
        exact CharP.cast_eq_zero F 2
  simp [hcount]

/-- Fact 2.8: in characteristic two, for even `c`, a polynomial `p` of degree at most `c` and
`ζ` a primitive `(c + 1)`-th root of unity, `p(u) = ∑_{i=1}^{c+1} p(u + ζ^i v)`. The proof
applies `rootOfUnity_monomial_eval_eq_sum` to each monomial of `p`. -/
theorem rootOfUnity_polynomial_eval_eq_sum {F : Type*} [Field F] [CharP F 2]
    {c : ℕ} (hc : Even c) {zeta u v : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (p : Polynomial F)
    (hp : p.natDegree ≤ c) :
    p.eval u = ∑ i ∈ Finset.range (c + 1), p.eval (u + zeta ^ (i + 1) * v) := by
  rw [p.as_sum_support]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hnle : n ≤ c := (Polynomial.le_natDegree_of_mem_supp n hn).trans hp
  rw [← Finset.mul_sum, rootOfUnity_monomial_eval_eq_sum hc hzeta hnle]

end

end
end PCP.ABSSW
