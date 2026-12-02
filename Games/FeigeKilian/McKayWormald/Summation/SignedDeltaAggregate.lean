import Games.FeigeKilian.McKayWormald.Summation.DSwitchingRatioChain

/-!
# McKay--Wormald: signed factorial moments in the `delta` aggregate

The `d`-switching contribution in Lemma 5.1 of McKay--Wormald is not controlled by a uniform
rectangle bound: once the signed correction is kept, the factorial weight `a^delta / delta!`
has to be summed against `1`, `delta` and `delta²`.  This file proves the corresponding finite
moment identities for truncated exponential series.  The estimate of the exponential remainder
is not part of this file.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The truncated first factorial moment:
`∑_{k ≤ m} k a^k / k! = a ∑_{k < m} a^k / k!`. -/
theorem mckayWormald_factorial_first_moment
    (a : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (k : ℝ) * a ^ k / (Nat.factorial k : ℝ)) =
      a * (∑ k ∈ Finset.range m,
        a ^ k / (Nat.factorial k : ℝ)) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hlast :
          ((m + 1 : ℕ) : ℝ) * a ^ (m + 1) /
              (Nat.factorial (m + 1) : ℝ) =
            a * a ^ m / (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ]
        have hfac : (Nat.factorial m : ℝ) ≠ 0 := by positivity
        field_simp [hfac]
        push_cast
        ring
      rw [hlast]
      ring

/-- The truncated second factorial moment:
`∑_{k ≤ m} k² a^k / k! = a² ∑_{k < m - 1} a^k / k! + a ∑_{k < m} a^k / k!`.  The cutoff `m - 1`
is exact, so the finite tail stays visible. -/
theorem mckayWormald_factorial_second_moment
    (a : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (k : ℝ) ^ 2 * a ^ k / (Nat.factorial k : ℝ)) =
      a ^ 2 * (∑ k ∈ Finset.range (m - 1),
        a ^ k / (Nat.factorial k : ℝ)) +
      a * (∑ k ∈ Finset.range m,
        a ^ k / (Nat.factorial k : ℝ)) := by
  induction m with
  | zero =>
      norm_num [Finset.sum_range_succ]
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        norm_num [Finset.sum_range_succ]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        have hm_succ : m - 1 + 1 = m := by omega
        have hfacm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
        have hfacm1 : (Nat.factorial (m - 1) : ℝ) ≠ 0 := by positivity
        have hfacrelNat : Nat.factorial m = m * Nat.factorial (m - 1) := by
          calc
            Nat.factorial m = Nat.factorial (m - 1 + 1) := by rw [hm_succ]
            _ = (m - 1 + 1) * Nat.factorial (m - 1) := by
              rw [Nat.factorial_succ]
            _ = m * Nat.factorial (m - 1) := by rw [hm_succ]
        have hfacrel : (Nat.factorial m : ℝ) =
            (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
          exact_mod_cast hfacrelNat
        have hp0 : a ^ m = a * a ^ (m - 1) := by
          calc
            a ^ m = a ^ (m - 1 + 1) := by congr 1; omega
            _ = a ^ (m - 1) * a := by rw [pow_succ]
            _ = a * a ^ (m - 1) := by ring
        have hp1 : a ^ (m + 1) = a ^ 2 * a ^ (m - 1) := by
          calc
            a ^ (m + 1) = a ^ (2 + (m - 1)) := by congr 1; omega
            _ = a ^ 2 * a ^ (m - 1) := by rw [pow_add]
        have hlast :
            ((m + 1 : ℕ) : ℝ) ^ 2 * a ^ (m + 1) /
                (Nat.factorial (m + 1) : ℝ) =
              a ^ 2 * a ^ (m - 1) / (Nat.factorial (m - 1) : ℝ) +
                a * a ^ m / (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ, hp1, hp0]
          field_simp [hfacm, hfacm1]
          simp [hfacrel, Nat.cast_mul]
          ring
        have hsum :
            (∑ k ∈ Finset.range m,
              a ^ k / (Nat.factorial k : ℝ)) =
              (∑ k ∈ Finset.range (m - 1),
                a ^ k / (Nat.factorial k : ℝ)) +
                a ^ (m - 1) / (Nat.factorial (m - 1) : ℝ) := by
          calc
            (∑ k ∈ Finset.range m,
              a ^ k / (Nat.factorial k : ℝ)) =
                ∑ k ∈ Finset.range (m - 1 + 1),
                  a ^ k / (Nat.factorial k : ℝ) := by rw [hm_succ]
            _ = _ := by rw [Finset.sum_range_succ]
        rw [hlast, hsum]
        ring

/-- The truncated exponential series weighted by a quadratic correction `1 + b k + c k²`, expressed
through the first and second factorial moments.  This is the algebraic step before the paper's
exponential remainder estimate. -/
theorem mckayWormald_factorial_quadratic_correction_fold
    (a b c : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2)) =
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ)) +
      b * a * (∑ k ∈ Finset.range m,
        a ^ k / (Nat.factorial k : ℝ)) +
      c * (a ^ 2 * (∑ k ∈ Finset.range (m - 1),
        a ^ k / (Nat.factorial k : ℝ)) +
        a * (∑ k ∈ Finset.range m,
          a ^ k / (Nat.factorial k : ℝ))) := by
  have hfirst := mckayWormald_factorial_first_moment a m
  have hsecond := mckayWormald_factorial_second_moment a m
  have h1 :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) * 1) =
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) := by
    simp
  have h2 :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) * (b * (k : ℝ))) =
        b * (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) * a ^ k / (Nat.factorial k : ℝ)) := by
    calc
      (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * (b * (k : ℝ))) =
          ∑ k ∈ Finset.range (m + 1),
            b * ((k : ℝ) * a ^ k / (Nat.factorial k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = b * (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) * a ^ k / (Nat.factorial k : ℝ)) := by
        rw [Finset.mul_sum]
  have h3 :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) * (c * (k : ℝ) ^ 2)) =
        c * (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) ^ 2 * a ^ k / (Nat.factorial k : ℝ)) := by
    calc
      (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * (c * (k : ℝ) ^ 2)) =
          ∑ k ∈ Finset.range (m + 1),
            c * ((k : ℝ) ^ 2 * a ^ k / (Nat.factorial k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = c * (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) ^ 2 * a ^ k / (Nat.factorial k : ℝ)) := by
        rw [Finset.mul_sum]
  calc
    (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2)) =
        (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * 1) +
        (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * (b * (k : ℝ))) +
        (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * (c * (k : ℝ) ^ 2)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [h1, h2, h3, hfirst, hsecond]; ring

end
end
end Games.FeigeKilian
