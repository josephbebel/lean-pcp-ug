import Mathlib

/-!
# A geometric sum of exponents

An elementary estimate used in the induction step of the conditional hypercontractive inequality
of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on spaces of linear maps*
(EKL, §6): for `q ≥ 2` and nonnegative `M k`, the sum over `0 < i + j + k ≤ d` of
`q^{100(d - (i+j+k))² + 27d(i+j+k) + 14dk} M k` is at most `q^{100d²} q^{-28d} ∑_{k ≤ d} M k`
(`switching_scalar_residual_le`). It is applied in the proof of
`Grassmann.EKL.switching_native_fixed_outer_le`. -/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

/-- For `q ≥ 2` and `M ≥ 0`, the sum over `0 < i+j+k ≤ d` of
`q^{100(d-(i+j+k))² + 27d(i+j+k) + 6dk + 8dk} M k` is at most
`q^{100d²} q^{-28d} ∑_{k ≤ d} M k`. -/
lemma switching_scalar_residual_le
    (q : ℝ) (d : ℕ) (hq : 2 ≤ q) (M : ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) :
    (∑ k ∈ Finset.range (d + 1),
      ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1),
          if 0 < i + j + k ∧ i + j + k ≤ d then
            q ^ (100 * (d - (i + j + k)) ^ 2 +
                27 * d * (i + j + k) + 6 * d * k + 8 * d * k) * M k
          else 0) ≤
      q ^ (100 * d ^ 2) * q ^ (-(28 * d : ℤ)) *
        ∑ k ∈ Finset.range (d + 1), M k := by
  classical
  by_cases hd : d = 0
  · subst d
    simp [hM]
  have hdpos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hqone : 1 ≤ q := le_trans (by norm_num) hq
  have hqpow : (d + 1 : ℝ) ≤ q ^ d := by
    have htwo : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
      intro n
      induction n with
      | zero => intro hn; omega
      | succ n ih =>
        intro hn
        by_cases hn0 : n = 0
        · simp [hn0]
        · have hprev := ih (by omega)
          calc
            n + 1 + 1 ≤ 2 * (n + 1) := by omega
            _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hprev
            _ = 2 ^ (n + 1) := by ring
    have hqpow' : (2 : ℝ) ^ d ≤ q ^ d := by
      exact pow_le_pow_left₀ (by norm_num) hq d
    exact le_trans (by exact_mod_cast htwo d hdpos) hqpow'
  have hterm (i j k : ℕ)
      (hi : i ∈ Finset.range (d + 1))
      (hj : j ∈ Finset.range (d + 1))
      (hk : k ∈ Finset.range (d + 1))
      (hspos : 0 < i + j + k) (hsd : i + j + k ≤ d) :
      q ^ (100 * (d - (i + j + k)) ^ 2 +
          27 * d * (i + j + k) + 6 * d * k + 8 * d * k) ≤
        q ^ (100 * d ^ 2) * q ^ (-(59 * d * (i + j + k) : ℤ)) := by
    have hks : k ≤ i + j + k := by omega
    have hineq := show
        100 * (d - (i + j + k)) ^ 2 + 27 * d * (i + j + k) +
            6 * d * k + 8 * d * k + 59 * d * (i + j + k) ≤ 100 * d ^ 2 by
      have hsub := Nat.sub_add_cancel hsd
      have hk' := Nat.mul_le_mul_left (14 * d) hks
      have hs' := Nat.mul_le_mul_left (i + j + k) hsd
      nlinarith
    have hexp :
        ((100 * (d - (i + j + k)) ^ 2 + 27 * d * (i + j + k) +
            6 * d * k + 8 * d * k : ℕ) : ℤ) ≤
          (100 * d ^ 2 : ℕ) + -(59 * d * (i + j + k) : ℤ) := by
      push_cast
      nlinarith [hineq]
    calc
      _ = q ^ ((100 * (d - (i + j + k)) ^ 2 + 27 * d * (i + j + k) +
          6 * d * k + 8 * d * k : ℕ) : ℤ) := by rw [← zpow_natCast]
      _ ≤ q ^ ((100 * d ^ 2 : ℕ) + -(59 * d * (i + j + k) : ℤ)) :=
        zpow_le_zpow_right₀ hqone hexp
      _ = q ^ (100 * d ^ 2) * q ^ (-(59 * d * (i + j + k) : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hqpos)]
  have hres (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :
      (∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1),
          if 0 < i + j + k ∧ i + j + k ≤ d then
            q ^ (100 * (d - (i + j + k)) ^ 2 +
                27 * d * (i + j + k) + 6 * d * k + 8 * d * k)
          else 0) ≤
      q ^ (100 * d ^ 2) * q ^ (-(28 * d * (k + 1) : ℤ)) := by
    have hsingle (i j : ℕ) (hi : i ∈ Finset.range (d + 1))
        (hj : j ∈ Finset.range (d + 1)) :
        (if 0 < i + j + k ∧ i + j + k ≤ d then
            q ^ (100 * (d - (i + j + k)) ^ 2 +
                27 * d * (i + j + k) + 6 * d * k + 8 * d * k)
          else 0) ≤
          q ^ (100 * d ^ 2) * q ^ (-(59 * d * max 1 k : ℤ)) := by
      by_cases hs : 0 < i + j + k ∧ i + j + k ≤ d
      · rw [if_pos hs]
        have h := hterm i j k hi hj hk hs.1 hs.2
        have hmle : max 1 k ≤ i + j + k := by
          apply max_le
          · omega
          · omega
        have hneg : q ^ (-(59 * d * (i + j + k) : ℤ)) ≤
            q ^ (-(59 * d * max 1 k : ℤ)) := by
          apply zpow_le_zpow_right₀ hqone
          have hmul := Nat.mul_le_mul_left (59 * d) hmle
          have hmul' : (59 * d * max 1 k : ℤ) ≤
              (59 * d * (i + j + k) : ℕ) := by
            exact_mod_cast hmul
          push_cast
          nlinarith
        exact h.trans (mul_le_mul_of_nonneg_left hneg (by positivity))
      · rw [if_neg hs]
        positivity
    have hsum :
        (∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            if 0 < i + j + k ∧ i + j + k ≤ d then
              q ^ (100 * (d - (i + j + k)) ^ 2 +
                27 * d * (i + j + k) + 6 * d * k + 8 * d * k)
            else 0) ≤
        ((d + 1 : ℝ) ^ 2) * (q ^ (100 * d ^ 2) *
          q ^ (-(59 * d * max 1 k : ℤ))) := by
      calc
        _ ≤ ∑ i ∈ Finset.range (d + 1),
            ∑ j ∈ Finset.range (d + 1),
              q ^ (100 * d ^ 2) * q ^ (-(59 * d * max 1 k : ℤ)) := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          exact hsingle i j hi hj
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring
    have hcount : (d + 1 : ℝ) ^ 2 ≤ q ^ (2 * d) := by
      calc
        (d + 1 : ℝ) ^ 2 ≤ (q ^ d) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hqpow 2
        _ = q ^ (d * 2) := by rw [← pow_mul]
        _ = q ^ (2 * d) := by congr 1; omega
    have hpowbound :
        ((d + 1 : ℝ) ^ 2) * (q ^ (100 * d ^ 2) *
          q ^ (-(59 * d * max 1 k : ℤ))) ≤
          q ^ (100 * d ^ 2) * q ^ (-(28 * d * (k + 1) : ℤ)) := by
      calc
        _ ≤ q ^ (2 * d) * (q ^ (100 * d ^ 2) *
            q ^ (-(59 * d * max 1 k : ℤ))) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = q ^ (100 * d ^ 2) *
            q ^ ((2 * d : ℕ) + (-(59 * d * max 1 k : ℤ))) := by
          calc
            q ^ (2 * d) * (q ^ (100 * d ^ 2) *
            q ^ (-(59 * d * max 1 k : ℤ))) =
                q ^ (100 * d ^ 2) *
                  (q ^ (2 * d) * q ^ (-(59 * d * max 1 k : ℤ))) := by ring
            _ = _ := by
              rw [← zpow_natCast q (2 * d), ← zpow_add₀ (ne_of_gt hqpos)]
        _ ≤ q ^ (100 * d ^ 2) *
            q ^ (-(28 * d * (k + 1) : ℤ)) := by
          apply mul_le_mul_of_nonneg_left
          · apply zpow_le_zpow_right₀ hqone
            have hexp :
                (2 * (d : ℤ)) + -(59 * d * max 1 k : ℤ) ≤
                  -(28 * d * (k + 1) : ℤ) := by
              by_cases hk0 : k = 0
              · simp [hk0]
                have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hdpos
                nlinarith
              · have hk' : (1 : ℤ) ≤ k := by
                  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk0)
                have hkNat : 1 ≤ k := by exact_mod_cast hk'
                rw [Nat.max_eq_right hkNat]
                have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hdpos
                nlinarith
            exact hexp
          · positivity
    exact hsum.trans hpowbound
  calc
    _ = ∑ k ∈ Finset.range (d + 1),
        ((∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            if 0 < i + j + k ∧ i + j + k ≤ d then
              q ^ (100 * (d - (i + j + k)) ^ 2 +
                  27 * d * (i + j + k) + 6 * d * k + 8 * d * k)
            else 0) * M k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hif (i j : ℕ) :
          (if 0 < i + j + k ∧ i + j + k ≤ d then
              q ^ (100 * (d - (i + j + k)) ^ 2 +
                  27 * d * (i + j + k) + 6 * d * k + 8 * d * k) * M k
            else 0) =
            (if 0 < i + j + k ∧ i + j + k ≤ d then
              q ^ (100 * (d - (i + j + k)) ^ 2 +
                  27 * d * (i + j + k) + 6 * d * k + 8 * d * k)
            else 0) * M k := by
        split_ifs <;> ring
      simp_rw [hif]
      simp only [Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range (d + 1),
        (q ^ (100 * d ^ 2) * q ^ (-(28 * d * (k + 1) : ℤ))) * M k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hres k hk) (hM k)
    _ ≤ q ^ (100 * d ^ 2) * q ^ (-(28 * d : ℤ)) *
        ∑ k ∈ Finset.range (d + 1), M k := by
      have hweight (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :
          q ^ (100 * d ^ 2) * q ^ (-(28 * d * (k + 1) : ℤ)) ≤
            q ^ (100 * d ^ 2) * q ^ (-(28 * d : ℤ)) := by
        apply mul_le_mul_of_nonneg_left
        · apply zpow_le_zpow_right₀ hqone
          nlinarith [show 0 ≤ k from by omega]
        · positivity
      calc
        _ ≤ ∑ k ∈ Finset.range (d + 1),
            (q ^ (100 * d ^ 2) * q ^ (-(28 * d : ℤ))) * M k := by
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_right (hweight k hk) (hM k)
        _ = q ^ (100 * d ^ 2) * q ^ (-(28 * d : ℤ)) *
            ∑ k ∈ Finset.range (d + 1), M k := by
          rw [Finset.mul_sum]
        _ ≤ _ := by
          have hm : 0 ≤ ∑ k ∈ Finset.range (d + 1), M k :=
            Finset.sum_nonneg (fun k hk => hM k)
          have hc : 0 ≤ q ^ (100 * d ^ 2) * q ^ (-(28 * d : ℤ)) := by
            positivity
          exact le_rfl

end Grassmann.EKL
