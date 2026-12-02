import ForMathlib.Data.Nat.DescFactorialRatio
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic
open Finset

namespace ForMathlib

open BigOperators Real
open scoped Nat

/-!
# Binomial and descending-factorial identities

Elementary identities and bounds relating `Nat.choose`, `Nat.descFactorial` (written `(n)_J`)
and products of real differences, used in harmonic analysis on the slice (the `r`-subsets of an
`n`-set): the ratio identity `C(n-J,r-J) / C(n,r) = (r)_J / (n)_J` and its product form,
`C(n-2d,r-d) / C(n,r) = (r)_d (n-r)_d / (n)_{2d}`, and the deviation bounds
`k^d / (k)_d ≤ 1 + d²/k` and `|n^{2d} / (n)_{2d} - 1| ≤ 4d²/n`.
-/

/-! ### Falling-factorial products and their inverse ratios -/

/-- For `d ≤ k`, `∏_{i<d} (k - i) = (k)_d` in `ℝ`. -/
lemma prod_sub_eq_descFactorial {k d : ℕ} (hdk : d ≤ k) :
    (∏ i ∈ Finset.range d, (k - i : ℝ)) = (k.descFactorial d : ℝ) := by
  rw [falling_factorial_eq_prod]
  simp only [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' : i < d := Finset.mem_range.mp hi
  have hik : i ≤ k := Nat.le_of_lt (Nat.lt_of_lt_of_le hi' hdk)
  rw [Nat.cast_sub hik]

/-- Product of natural subtraction casts equals product of real subtraction. -/
lemma prod_nat_sub_cast_eq {r d : ℕ} (hr : d ≤ r) :
    (∏ i ∈ Finset.range d, ((r - i : ℕ) : ℝ)) =
      ∏ i ∈ Finset.range d, ((r : ℝ) - (i : ℝ)) := by
  apply Finset.prod_congr rfl
  intro i hi
  have hi_lt : i < d := Finset.mem_range.mp hi
  have hi_le_r : i ≤ r := le_trans (le_of_lt hi_lt) hr
  exact Nat.cast_sub hi_le_r

/-- Product of natural subtraction casts for `(n - r - i)` equals product of real subtraction. -/
lemma prod_nat_sub_sub_cast_eq {n r d : ℕ} (hrn : r ≤ n) (hr' : d ≤ n - r) :
    (∏ i ∈ Finset.range d, ((n - r - i : ℕ) : ℝ)) =
      ∏ i ∈ Finset.range d, ((n : ℝ) - (r : ℝ) - (i : ℝ)) := by
  apply Finset.prod_congr rfl
  intro i hi
  have hi_lt : i < d := Finset.mem_range.mp hi
  have hi_le_nr : i ≤ n - r := le_trans (le_of_lt hi_lt) hr'
  have h1 : ((n - r - i : ℕ) : ℝ) = ((n - r : ℕ) : ℝ) - (i : ℝ) :=
    Nat.cast_sub hi_le_nr
  have h2 : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  rw [h1, h2]

/-- Product of natural subtraction casts for `(n - i)` equals product of real subtraction. -/
lemma prod_nat_sub_n_cast_eq {n d : ℕ} (hd : d ≤ n) :
    (∏ i ∈ Finset.range d, ((n - i : ℕ) : ℝ)) =
      ∏ i ∈ Finset.range d, ((n : ℝ) - (i : ℝ)) := by
  apply Finset.prod_congr rfl
  intro i hi
  have hi_lt : i < d := Finset.mem_range.mp hi
  have hi_le_n : i ≤ n := le_trans (le_of_lt hi_lt) hd
  exact Nat.cast_sub hi_le_n

/-- If `d^2 ≤ k`, then `k^d / (k)_d ≤ 1 + d^2/k`. -/
lemma pow_div_descFactorial_le_one_add_sq_div {k d : ℕ} (hk : 0 < k) (hd : d ^ 2 ≤ k) :
    ((k : ℝ) ^ d) / (k.descFactorial d : ℝ) ≤ 1 + (d : ℝ) ^ 2 / k := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_neR : (k : ℝ) ≠ 0 := ne_of_gt hk_posR
  have hdk : d ≤ k := by
    by_contra h
    push Not at h
    have : k < d := h
    have : k < d ^ 2 := Nat.lt_of_lt_of_le this (Nat.le_self_pow (by omega : 2 ≠ 0) d)
    omega
  set x : ℝ := (k.descFactorial d : ℝ) / (k : ℝ) ^ d
  have hx_upper : x ≤ 1 := by
    simpa [x] using (falling_factorial_ratio_upper (k := k) hk hdk)
  have hx_lower : 1 - (d : ℝ) ^ 2 / (2 * k) ≤ x := by
    simpa [x] using (falling_factorial_ratio_lower_half (k := k) (d := d) hk hd)
  set ε : ℝ := (d : ℝ) ^ 2 / (2 * k)
  have hε_pos : 0 ≤ ε := by
    have : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
    exact div_nonneg this (by positivity)
  have hε_small : ε ≤ 1 / 2 := by
    have hdR : (d : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hd
    have hk2_pos : (0 : ℝ) < (2 : ℝ) * k := by positivity
    have : (d : ℝ) ^ 2 / ((2 : ℝ) * k) ≤ (k : ℝ) / ((2 : ℝ) * k) :=
      div_le_div_of_nonneg_right hdR (le_of_lt hk2_pos)
    have hk_div : (k : ℝ) / ((2 : ℝ) * k) = (1 / 2 : ℝ) := by
      field_simp [hk_neR]
    exact le_trans (by simpa only [ε] using this) (by simp only [hk_div, one_div, Std.le_refl])
  have hinv_err : |(1 / x) - 1| ≤ (d : ℝ) ^ 2 / k := by
    have h :=
      near_one_inv_error (x := x) (ε := ε) (hx_lower := by simpa [ε] using hx_lower)
        (hx_upper := hx_upper) hε_pos (by simpa [ε] using hε_small)
    have h2ε : (2 : ℝ) * ε = (d : ℝ) ^ 2 / k := by
      simp only [div_eq_mul_inv, mul_comm, mul_inv_rev, mul_left_comm, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, mul_inv_cancel₀, mul_one, ε]
    simpa [h2ε] using h
  have hinv_le : (1 / x) ≤ 1 + (d : ℝ) ^ 2 / k := by
    have : (1 / x) - 1 ≤ (d : ℝ) ^ 2 / k := by
      exact (abs_le.mp hinv_err).2
    linarith
  have : (1 / x) = ((k : ℝ) ^ d) / (k.descFactorial d : ℝ) := by
    simp only [div_eq_mul_inv, mul_comm, mul_inv_rev, inv_inv, mul_one, x]
  simpa only [ge_iff_le, this] using hinv_le

/-- If `0 < n` and `(2d)² ≤ n`, then `|n^{2d} / (n)_{2d} - 1| ≤ 4d²/n`. -/
lemma inverse_falling_factorial_deviation {n d : ℕ} (hn : 0 < n)
    (hd_sq : (2 * d) ^ 2 ≤ n) :
    |((n : ℝ) ^ (2 * d) / (n.descFactorial (2 * d) : ℝ)) - 1| ≤
      4 * (d : ℝ) ^ 2 / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_2d_le : 2 * d ≤ n := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have h_sq : 2 * d ≤ (2 * d) ^ 2 :=
        Nat.le_self_pow (by norm_num : 2 ≠ 0) (2 * d)
      exact Nat.le_trans h_sq hd_sq
  have h_fwd_lower := falling_factorial_ratio_lower_half (k := n) (d := 2 * d) hn hd_sq
  have h_fwd_upper := falling_factorial_ratio_upper hn h_2d_le
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h_eps_small : (2 : ℝ) * (d : ℝ) ^ 2 / n ≤ 1 / 2 := by
    have h_cast : (((2 * d) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_sq
    have h_cast' : ((2 : ℝ) * (d : ℝ)) ^ 2 ≤ n := by
      simpa [pow_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h_cast
    have h4d2_le_n : (4 : ℝ) * (d : ℝ) ^ 2 ≤ n := by
      have h_eq : ((2 : ℝ) * (d : ℝ)) ^ 2 = (4 : ℝ) * (d : ℝ) ^ 2 := by ring
      simpa [h_eq] using h_cast'
    have h4d2_div : (4 : ℝ) * (d : ℝ) ^ 2 / n ≤ 1 :=
      (div_le_one hn_pos).2 h4d2_le_n
    have hscale : (2 : ℝ) * (d : ℝ) ^ 2 / n =
        (1 / 2 : ℝ) * ((4 : ℝ) * (d : ℝ) ^ 2 / n) := by ring
    rw [hscale]
    have := mul_le_mul_of_nonneg_left h4d2_div (by norm_num : 0 ≤ (1 / 2 : ℝ))
    simpa using this
  have h_fwd_lower' : 1 - (2 : ℝ) * (d : ℝ) ^ 2 / n ≤
      (n.descFactorial (2 * d) : ℝ) / (n : ℝ) ^ (2 * d) := by
    have h_eq : ((2 * d : ℝ) ^ 2) / (2 * n) = (2 : ℝ) * (d : ℝ) ^ 2 / n := by
      field_simp [hn_ne]
    simpa [h_eq] using h_fwd_lower
  have h_inv_eq : (n : ℝ) ^ (2 * d) / (n.descFactorial (2 * d) : ℝ) =
      1 / ((n.descFactorial (2 * d) : ℝ) / (n : ℝ) ^ (2 * d)) := by
    field_simp
  rw [h_inv_eq]
  have h_eps_pos : 0 ≤ (2 : ℝ) * (d : ℝ) ^ 2 / n := by positivity
  have h_inv := near_one_inv_error h_fwd_lower' h_fwd_upper h_eps_pos h_eps_small
  calc
    |1 / ((n.descFactorial (2 * d) : ℝ) / (n : ℝ) ^ (2 * d)) - 1|
        ≤ 2 * ((2 : ℝ) * (d : ℝ) ^ 2 / n) := h_inv
    _ = 4 * (d : ℝ) ^ 2 / n := by ring

/-! ### Choose/descending-factorial identities -/

/-- Binomial identity: `C(n,J) * C(n-J,r-J) = C(n,r) * C(r,J)`. -/
lemma choose_mul_choose_eq {n r J : ℕ} (hJ : J ≤ r) (hrn : r ≤ n) :
    Nat.choose n J * Nat.choose (n - J) (r - J) = Nat.choose n r * Nat.choose r J := by
  have h1 : n - J - (r - J) = n - r := by omega
  have h2 : r - J ≤ n - J := Nat.sub_le_sub_right hrn J
  have hJn : J ≤ n := hJ.trans hrn
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos J)
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (r - J))
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - r))
  have eq1 : Nat.choose n J * J.factorial * (n - J).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hJn
  have eq2 : Nat.choose (n - J) (r - J) * (r - J).factorial *
        (n - J - (r - J)).factorial = (n - J).factorial :=
    Nat.choose_mul_factorial_mul_factorial h2
  have eq3 : Nat.choose n r * r.factorial * (n - r).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrn
  have eq4 : Nat.choose r J * J.factorial * (r - J).factorial = r.factorial :=
    Nat.choose_mul_factorial_mul_factorial hJ
  have lhs_eq :
      Nat.choose n J * Nat.choose (n - J) (r - J) * J.factorial *
          (r - J).factorial * (n - r).factorial = n.factorial := by
    calc
      Nat.choose n J * Nat.choose (n - J) (r - J) * J.factorial *
            (r - J).factorial * (n - r).factorial
          = Nat.choose n J * J.factorial *
              (Nat.choose (n - J) (r - J) * (r - J).factorial *
                (n - r).factorial) := by ring
      _ = Nat.choose n J * J.factorial *
              (Nat.choose (n - J) (r - J) * (r - J).factorial *
                (n - J - (r - J)).factorial) := by rw [h1]
      _ = Nat.choose n J * J.factorial * (n - J).factorial := by rw [eq2]
      _ = n.factorial := eq1
  have rhs_eq :
      Nat.choose n r * Nat.choose r J * J.factorial *
          (r - J).factorial * (n - r).factorial = n.factorial := by
    calc
      Nat.choose n r * Nat.choose r J * J.factorial *
            (r - J).factorial * (n - r).factorial
          = Nat.choose n r * (n - r).factorial *
              (Nat.choose r J * J.factorial * (r - J).factorial) := by ring
      _ = Nat.choose n r * (n - r).factorial * r.factorial := by rw [eq4]
      _ = Nat.choose n r * r.factorial * (n - r).factorial := by ring
      _ = n.factorial := eq3
  rw [lhs_eq, rhs_eq]

/-- For `J ≤ r ≤ n`, `(r)_J / (n)_J = C(n-J,r-J) / C(n,r)`. -/
lemma descFactorial_ratio_eq_choose_ratio {n r J : ℕ} (hJ : J ≤ r) (hrn : r ≤ n) :
    (r.descFactorial J : ℝ) / n.descFactorial J =
      (Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have hJn : J ≤ n := hJ.trans hrn
  have h_choose_nJ_pos : 0 < Nat.choose n J := Nat.choose_pos hJn
  have h_choose_nr_pos : 0 < Nat.choose n r := Nat.choose_pos hrn
  rw [Nat.cast_mul, Nat.cast_mul]
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J))]
  have key := choose_mul_choose_eq hJ hrn
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr h_choose_nJ_pos.ne')
                     (Nat.cast_ne_zero.mpr h_choose_nr_pos.ne')]
  have h := key.symm
  calc
    (Nat.choose r J : ℝ) * Nat.choose n r
        = Nat.choose n r * Nat.choose r J := by ring
    _ = Nat.choose n J * Nat.choose (n - J) (r - J) := by exact_mod_cast h
    _ = Nat.choose (n - J) (r - J) * Nat.choose n J := by ring

/-- Cast of natural subtraction equals real subtraction when valid. -/
lemma nat_sub_cast_eq_real_sub {a b : ℕ} (h : b ≤ a) (i : ℕ) (hi : i < b) :
    ((a - i : ℕ) : ℝ) = (a : ℝ) - i := by
  rw [Nat.cast_sub (hi.le.trans h)]

/-- For `J ≤ r ≤ n`, the probability `C(n-J,r-J) / C(n,r)` that a uniformly random `r`-subset of
an `n`-set contains a fixed `J`-set equals `∏_{i<J} (r - i) / (n - i)`. -/
lemma slice_prob_eq_prod {n r J : ℕ} (hJ : J ≤ r) (hrn : r ≤ n) :
    (Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r =
      ∏ i ∈ Finset.range J, ((r - i : ℕ) : ℝ) / (n - i) := by
  have h_nr_pos : (0 : ℝ) < Nat.choose n r := Nat.cast_pos.mpr (Nat.choose_pos hrn)
  cases' Nat.eq_zero_or_pos J with hJ0 hJ_pos
  · simp only [hJ0, Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
    exact div_self (ne_of_gt h_nr_pos)
  rw [← descFactorial_ratio_eq_choose_ratio hJ hrn]
  rw [falling_factorial_eq_prod, falling_factorial_eq_prod]
  simp only [Finset.prod_natCast]
  rw [Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hin : i ≤ n := (hi.le.trans hJ).trans hrn
  exact Nat.cast_sub hin

/-- For `d ≤ r ≤ n` and `d ≤ n - r`, `C(n-2d,r-d) · (n)_{2d} = C(n,r) · (r)_d · (n-r)_d`. -/
lemma choose_mul_descFactorial_eq {n r d : ℕ} (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r) :
    Nat.choose (n - 2 * d) (r - d) * n.descFactorial (2 * d) =
      Nat.choose n r * r.descFactorial d * (n - r).descFactorial d := by
  have hrdn : r + d ≤ n := by
    have h := Nat.add_le_add_left hd' r
    simpa [Nat.add_sub_of_le hrn] using h
  have h2d_le_n : 2 * d ≤ n := by
    have hdd_le : d + d ≤ r + d := Nat.add_le_add_right hd d
    have hdd_le' : 2 * d ≤ r + d := by simpa [two_mul] using hdd_le
    exact le_trans hdd_le' hrdn
  have hk : r - d ≤ n - 2 * d := by
    have hr_le : r ≤ n - d := Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hrdn)
    have h := Nat.sub_le_sub_right hr_le d
    simpa [Nat.sub_sub, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hsub : (n - 2 * d) - (r - d) = n - r - d := by omega
  have hchoose_small :
      Nat.choose (n - 2 * d) (r - d) * (r - d)! * (n - r - d)! = (n - 2 * d)! := by
    simpa [hsub, Nat.mul_assoc] using (Nat.choose_mul_factorial_mul_factorial hk)
  have hn_fac : (n - 2 * d)! * n.descFactorial (2 * d) = (n)! :=
    Nat.factorial_mul_descFactorial h2d_le_n
  have hchoose_small' :
      (r - d)! * (n - r - d)! *
          (Nat.choose (n - 2 * d) (r - d) * n.descFactorial (2 * d)) = (n)! := by
    have := congrArg (fun t : ℕ => t * n.descFactorial (2 * d)) hchoose_small
    have :
        Nat.choose (n - 2 * d) (r - d) * (r - d)! * (n - r - d)! *
            n.descFactorial (2 * d) = (n)! := by
      simpa [Nat.mul_assoc, hn_fac] using this
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
  have hchoose_big :
      Nat.choose n r * (r)! * (n - r)! = (n)! :=
    Nat.choose_mul_factorial_mul_factorial hrn
  have hr_fac : (r - d)! * r.descFactorial d = (r)! :=
    Nat.factorial_mul_descFactorial hd
  have hnr_fac : (n - r - d)! * (n - r).descFactorial d = (n - r)! := by
    simpa [Nat.sub_sub, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.factorial_mul_descFactorial (n := n - r) (k := d) hd')
  have hchoose_big' :
      (r - d)! * (n - r - d)! *
          (Nat.choose n r * r.descFactorial d * (n - r).descFactorial d) = (n)! := by
    have :
        Nat.choose n r * ((r - d)! * r.descFactorial d) *
            ((n - r - d)! * (n - r).descFactorial d) = (n)! := by
      simpa [hr_fac, hnr_fac, Nat.mul_assoc] using hchoose_big
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
  have hfac_pos : 0 < (r - d)! * (n - r - d)! :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hfac_eq :
      (r - d)! * (n - r - d)! *
          (Nat.choose (n - 2 * d) (r - d) * n.descFactorial (2 * d)) =
        (r - d)! * (n - r - d)! *
          (Nat.choose n r * r.descFactorial d * (n - r).descFactorial d) := by
    simp [hchoose_small', hchoose_big']
  exact Nat.mul_left_cancel hfac_pos hfac_eq

/-- For `d ≤ r ≤ n` and `d ≤ n - r`, `C(n-2d,r-d) / C(n,r) = (r)_d (n-r)_d / (n)_{2d}`. -/
lemma choose_ratio_eq_descFactorial_ratio {n r d : ℕ} (hrn : r ≤ n) (hd : d ≤ r)
    (hd' : d ≤ n - r) :
    ((Nat.choose (n - 2 * d) (r - d) : ℝ) / (Nat.choose n r : ℝ)) =
      ((r.descFactorial d : ℝ) * ((n - r).descFactorial d : ℝ)) /
        (n.descFactorial (2 * d) : ℝ) := by
  classical
  have h2d_le_n : 2 * d ≤ n := by
    have h := Nat.add_le_add hd hd'
    simpa [two_mul, Nat.add_sub_of_le hrn] using h
  have hchoose_ne : (Nat.choose n r : ℝ) ≠ 0 := by
    have : 0 < Nat.choose n r := Nat.choose_pos hrn
    exact_mod_cast (ne_of_gt this)
  have hdesc_ne : (n.descFactorial (2 * d) : ℝ) ≠ 0 := by
    have : 0 < n.descFactorial (2 * d) := Nat.descFactorial_pos.mpr h2d_le_n
    exact_mod_cast (ne_of_gt this)
  have hnat : Nat.choose (n - 2 * d) (r - d) * n.descFactorial (2 * d) =
      Nat.choose n r * r.descFactorial d * (n - r).descFactorial d :=
    choose_mul_descFactorial_eq (n := n) (r := r) (d := d) hrn hd hd'
  have hnat' :
      (Nat.choose (n - 2 * d) (r - d) : ℝ) * (n.descFactorial (2 * d) : ℝ) =
        (Nat.choose n r : ℝ) * (r.descFactorial d : ℝ) *
          ((n - r).descFactorial d : ℝ) := by
    exact_mod_cast hnat
  field_simp [hchoose_ne, hdesc_ne]
  simpa [mul_assoc, mul_left_comm, mul_comm] using hnat'

end ForMathlib
