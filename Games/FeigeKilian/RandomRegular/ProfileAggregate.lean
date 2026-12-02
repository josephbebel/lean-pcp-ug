import Games.FeigeKilian.RandomRegular.WeightedUnionBound

/-!
# Feige–Kilian: the fixed-degree profile sum tends to zero

For `d = 162` and `k = 80`, the term `feigeKilianProfileTerm n q` bounds the contribution of all
vertex sets of size `q` to the probability of a bad set in the configuration model. For `q > 0` it
is at most `100 (q / n) (1 / 300)^q`, and the `q = 0` term is at most `1 / (162 n)`. Summing,
the total over `q ≤ n / 162` is `O(1 / n)` (`feigeKilian_profile_sum_fixed_degree_tendsto`), which
gives the random-regular expanders of Section 5.1 of Feige–Kilian.
-/

open scoped BigOperators
open Filter
open Topology

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The contribution of the vertex sets of size `q` for `d = 162`, `k = 80`: `C(n, q)` times twice
the probability that a uniform pairing of the `162 n` ports has exactly `10 q + 1` pairs inside the
`162 q` ports of a fixed set of size `q`. -/
def feigeKilianProfileTerm (n q : ℕ) : ℝ :=
  (Nat.choose n q : ℝ) *
    (2 * configurationPairingProfileProbability
      (n * 162) (q * 162) (80 * q / 8 + 1))

/-- For `0 < q ≤ n / 162`, `feigeKilianProfileTerm n q ≤ 100 (q / n) (1 / 300)^q`. The first bad
index is `10 q + 1`; the bound combines the power tail of the profile probability with
`choose_mul_pow_div_three_le`. -/
theorem feigeKilian_profile_term_le_geometric
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (hqdiv : q ≤ n / 162) :
    feigeKilianProfileTerm n q ≤
      100 * (q / (n : ℝ)) * ((1 : ℝ) / 300) ^ q := by
  unfold feigeKilianProfileTerm
  have hqn : 162 * q ≤ n := by omega
  have hN : 2 ∣ n * 162 := by
    refine ⟨n * 81, ?_⟩
    omega
  have haHalf : q * 162 ≤ (n * 162) / 2 := by omega
  have hinternal : 2 * (10 * q + 1) ≤ q * 162 := by omega
  have hspacing : 4 * (10 * q + 1) + 4 ≤ n * 162 := by omega
  have hjEq : 80 * q / 8 + 1 = 10 * q + 1 := by omega
  have hP :
      configurationPairingProfileProbability (n * 162) (q * 162)
          (10 * q + 1) ≤
        ((q * 162).descFactorial (2 * (10 * q + 1)) : ℝ) /
          (((10 * q + 1).factorial : ℝ) *
            ((n * 162 : ℕ) : ℝ) ^ (10 * q + 1)) := by
    exact configurationPairingProfileProbability_le_descFactorial_over_factorial_pow
      hN haHalf hinternal hspacing
  have htail :=
    configurationPairingProfileProbability_le_power_tail
      (N := n * 162) (a := q * 162) (j := 10 * q + 1)
      (by omega) (by omega) hP
  have hbaseExpanded :
      3 * (q * 162 : ℝ) ^ 2 /
          ((10 * q + 1 : ℝ) * (n * 162 : ℝ)) ≤
        3 * 162 * q / (10 * n : ℝ) := by
    have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hleft : 0 < ((10 * q + 1 : ℝ) * (n * 162 : ℝ)) := by positivity
    have hright : 0 < (10 * n : ℝ) := by positivity
    apply (div_le_div_iff₀ hleft hright).2
    nlinarith
  have hbase :
      3 * ((q * 162 : ℕ) : ℝ) ^ 2 /
          (((10 * q + 1 : ℕ) : ℝ) * ((n * 162 : ℕ) : ℝ)) ≤
        3 * 162 * (q : ℝ) / (10 * (n : ℝ)) := by
    simpa [Nat.cast_mul, Nat.cast_add] using hbaseExpanded
  have hleft : 0 ≤
      3 * ((q * 162 : ℕ) : ℝ) ^ 2 /
        (((10 * q + 1 : ℕ) : ℝ) * ((n * 162 : ℕ) : ℝ)) := by
    have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hpowmono :
      ∀ m : ℕ,
        (3 * ((q * 162 : ℕ) : ℝ) ^ 2 /
            (((10 * q + 1 : ℕ) : ℝ) * ((n * 162 : ℕ) : ℝ))) ^ m ≤
          (3 * 162 * (q : ℝ) / (10 * (n : ℝ))) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, pow_succ]
        have hrightpow :
            0 ≤ (3 * 162 * (q : ℝ) / (10 * (n : ℝ))) ^ m := by
          have hqreal : (0 : ℝ) ≤ q := by positivity
          have hnreal : (0 : ℝ) ≤ n := by positivity
          positivity
        exact mul_le_mul ih hbase hleft hrightpow
  have htail' :
      configurationPairingProfileProbability (n * 162) (q * 162)
          (10 * q + 1) ≤
        (3 * 162 * (q : ℝ) / (10 * (n : ℝ))) ^ (10 * q + 1) :=
    htail.trans (hpowmono (10 * q + 1))
  have hchoose :
      (Nat.choose n q : ℝ) ≤ (3 * (n : ℝ) / q) ^ q := by
    have hweighted := choose_mul_pow_div_three_le (n := n) (q := q) hq
    have hdenpos : 0 < ((q : ℝ) / 3) ^ q := by positivity
    calc
      (Nat.choose n q : ℝ) ≤
          (n : ℝ) ^ q / ((q : ℝ) / 3) ^ q := by
            exact (le_div_iff₀ hdenpos).2 hweighted
      _ = (3 * (n : ℝ) / q) ^ q := by
            have hqreal : (q : ℝ) ≠ 0 := by
              exact_mod_cast (show q ≠ 0 by omega)
            rw [← div_pow]
            field_simp [hqreal]
  have hqOverN : (q / (n : ℝ)) ≤ (1 : ℝ) / 162 := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hnreal).2
    have hqnreal : (162 : ℝ) * q ≤ n := by exact_mod_cast hqn
    nlinarith
  have hinnerBound :
      3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9 ≤
        (1 : ℝ) / 300 := by
    have hpow : ∀ m : ℕ, (q / (n : ℝ)) ^ m ≤ ((1 : ℝ) / 162) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, pow_succ]
          exact mul_le_mul ih hqOverN (by positivity) (by positivity)
    calc
      3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9 ≤
          3 * ((243 : ℝ) / 5) ^ 10 * ((1 : ℝ) / 162) ^ 9 :=
        mul_le_mul_of_nonneg_left (hpow 9) (by positivity)
      _ ≤ (1 : ℝ) / 300 := by norm_num
  have hfactor :
      (3 * (n : ℝ) / q) ^ q *
          (2 * ((243 : ℝ) / 5 * (q / (n : ℝ))) ^ (10 * q + 1)) =
        ((486 : ℝ) / 5) * (q / (n : ℝ)) *
          (3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9) ^ q := by
    have hinner :
        (3 * (n : ℝ) / q) * (((243 : ℝ) / 5) * (q / (n : ℝ))) ^ 10 =
          3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9 := by
      field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast (show q ≠ 0 by omega),
        show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
    calc
      (3 * (n : ℝ) / q) ^ q *
            (2 * ((243 : ℝ) / 5 * (q / (n : ℝ))) ^ (10 * q + 1)) =
          2 * (((243 : ℝ) / 5) * (q / (n : ℝ))) *
            ((3 * (n : ℝ) / q) ^ q *
              (((243 : ℝ) / 5) * (q / (n : ℝ))) ^ (10 * q)) := by
                rw [pow_add]
                ring
      _ = 2 * (((243 : ℝ) / 5) * (q / (n : ℝ))) *
            (((3 * (n : ℝ) / q) *
              (((243 : ℝ) / 5) * (q / (n : ℝ))) ^ 10) ^ q) := by
                rw [pow_mul, ← mul_pow]
      _ = ((486 : ℝ) / 5) * (q / (n : ℝ)) *
            (3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9) ^ q := by
                rw [hinner]
                ring
  have hbaseEq :
      3 * 162 * (q : ℝ) / (10 * (n : ℝ)) =
        ((243 : ℝ) / 5) * ((q : ℝ) / (n : ℝ)) := by
    field_simp
    ring
  have hproduct :
      (Nat.choose n q : ℝ) *
          (2 * configurationPairingProfileProbability
            (n * 162) (q * 162) (10 * q + 1)) ≤
        (3 * (n : ℝ) / q) ^ q *
          (2 * (3 * 162 * (q : ℝ) / (10 * (n : ℝ))) ^ (10 * q + 1)) := by
    calc
      (Nat.choose n q : ℝ) *
          (2 * configurationPairingProfileProbability
            (n * 162) (q * 162) (10 * q + 1)) ≤
        (Nat.choose n q : ℝ) *
          (2 * (3 * 162 * (q : ℝ) / (10 * (n : ℝ))) ^ (10 * q + 1)) := by
            gcongr
      _ ≤ (3 * (n : ℝ) / q) ^ q *
          (2 * (3 * 162 * (q : ℝ) / (10 * (n : ℝ))) ^ (10 * q + 1)) := by
            gcongr
  calc
    (Nat.choose n q : ℝ) *
        (2 * configurationPairingProfileProbability
          (n * 162) (q * 162) (80 * q / 8 + 1)) =
      (Nat.choose n q : ℝ) *
        (2 * configurationPairingProfileProbability
          (n * 162) (q * 162) (10 * q + 1)) := by rw [hjEq]
    _ ≤ (3 * (n : ℝ) / q) ^ q *
          (2 * ((243 : ℝ) / 5 * (q / (n : ℝ))) ^ (10 * q + 1)) := by
            simpa only [hbaseEq] using hproduct
    _ = ((486 : ℝ) / 5) * (q / (n : ℝ)) *
          (3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9) ^ q := hfactor
    _ ≤ 100 * (q / (n : ℝ)) * ((1 : ℝ) / 300) ^ q := by
      have hcoef : ((486 : ℝ) / 5) ≤ 100 := by norm_num
      have hpowinner : ∀ m : ℕ,
          (3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9) ^ m ≤
            ((1 : ℝ) / 300) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ, pow_succ]
            have hrightpow : 0 ≤ ((1 : ℝ) / 300) ^ m := by positivity
            exact mul_le_mul ih hinnerBound (by positivity) hrightpow
      have hx : 0 ≤ (q / (n : ℝ)) := by positivity
      have hz : 0 ≤
          (3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9) ^ q := by
        positivity
      have hfirst :
          ((486 : ℝ) / 5) * (q / (n : ℝ)) *
              (3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9) ^ q ≤
            100 * (q / (n : ℝ)) *
              (3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9) ^ q := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef hx) hz
      have h100x : 0 ≤ 100 * (q / (n : ℝ)) :=
        mul_nonneg (by norm_num) hx
      have hsecond :
          100 * (q / (n : ℝ)) *
              (3 * ((243 : ℝ) / 5) ^ 10 * (q / (n : ℝ)) ^ 9) ^ q ≤
            100 * (q / (n : ℝ)) * ((1 : ℝ) / 300) ^ q :=
        mul_le_mul_of_nonneg_left (hpowinner q) h100x
      exact hfirst.trans hsecond

/-- The normalized profile formula at `a = 0`, `j = 1` equals `1 / (4 (N / 2 + 1))`. Because the
factorial formula uses truncated subtraction, this value is positive although no pair lies inside
the empty set; the `q = 0` term of the sum is therefore `O(1 / n)` rather than `0`, and is handled
separately. -/
theorem feigeKilian_profile_zero_formula {N : ℕ} :
    configurationPairingProfileProbability N 0 1 =
      (1 : ℝ) / (4 * ((N / 2 : ℕ) + 1)) := by
  unfold configurationPairingProfileProbability configurationPairingProfile
  simp only [Nat.zero_sub, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, pow_one]
  have hfacS :
      ((N / 2 + 1).factorial : ℚ) =
        ((N / 2 + 1 : ℕ) : ℚ) * ((N / 2).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ (N / 2)
  rw [hfacS]
  norm_num [Nat.cast_add, Nat.cast_one, Nat.add_comm]
  have hfacN : (N.factorial : ℚ) ≠ 0 := by positivity
  have hfacHalf : ((N / 2).factorial : ℚ) ≠ 0 := by positivity
  have hpow : (2 : ℚ) ^ (N / 2) ≠ 0 := by positivity
  have hnum : ((N / 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hfacN, hfacHalf, hpow, hnum]
  ring

/-- The `q = 0` term is at most `1 / (162 n)`. -/
theorem feigeKilian_profile_zero_term_le {n : ℕ} (hn : 0 < n) :
    feigeKilianProfileTerm n 0 ≤ 1 / (162 * (n : ℝ)) := by
  unfold feigeKilianProfileTerm
  have hzero :
      2 * configurationPairingProfileProbability (n * 162) 0 1 ≤
        (1 : ℝ) / ((n * 162 : ℕ) : ℝ) := by
    rw [feigeKilian_profile_zero_formula]
    have hNreal : (0 : ℝ) < ((n * 162 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n * 162 by omega)
    have hden : (0 : ℝ) < 4 * (((n * 162) / 2 : ℕ) + 1) := by positivity
    have hrewrite :
        2 * (1 / (4 * (((n * 162) / 2 : ℕ) + 1) : ℝ)) =
          2 / (4 * (((n * 162) / 2 : ℕ) + 1) : ℝ) := by ring
    rw [hrewrite]
    apply (div_le_div_iff₀ hden hNreal).2
    norm_num
    have hNat : n * 162 ≤ 2 * ((n * 162) / 2 + 1) := by omega
    have hReal :
        ((n * 162 : ℕ) : ℝ) ≤
          2 * (((((n * 162) / 2 : ℕ) : ℝ)) + 1) := by
      exact_mod_cast hNat
    norm_num [Nat.cast_mul] at hReal ⊢
    nlinarith
  simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hzero

/-- For `d = 162`, `k = 80`, the sum `∑_{q ≤ n / 162} feigeKilianProfileTerm n q` tends to zero.
The positive-size terms are bounded by `100 / n` times the convergent series `∑ q (1 / 300)^q`, and
the `q = 0` term by `1 / (162 n)`. The sum over vertex sets is rewritten in this form by
`feigeKilian_profile_probability_sum_by_card`. -/
theorem feigeKilian_profile_sum_fixed_degree_tendsto :
    Tendsto
      (fun n : ℕ =>
        ∑ q ∈ Finset.range (n / 162 + 1), feigeKilianProfileTerm n q)
      atTop (𝓝 0) := by
  let r : ℝ := 1 / 300
  let gshift : ℕ → ℝ :=
    fun k => ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)
  let B : ℝ := 1 / 162 + 100 * (∑' k : ℕ, gshift k)
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    norm_num
  have hgeom : Summable (fun q : ℕ => (q : ℝ) * r ^ q) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hshift : Summable gshift := by
    dsimp [gshift]
    have h := (summable_nat_add_iff (G := ℝ) 1).2 hgeom
    simpa [add_comm] using h
  have hfinite {m : ℕ} :
      (∑ k ∈ Finset.range m, gshift k) ≤ ∑' k : ℕ, gshift k :=
    Summable.sum_le_tsum (Finset.range m)
      (by intro k hk; dsimp [gshift]; positivity) hshift
  have hsum_bound {n : ℕ} (hn : 0 < n) :
      ∑ q ∈ Finset.range (n / 162 + 1), feigeKilianProfileTerm n q ≤
        B / (n : ℝ) := by
    have hzero := feigeKilian_profile_zero_term_le hn
    have hpos :
        (∑ k ∈ Finset.range (n / 162), feigeKilianProfileTerm n (k + 1)) ≤
          (100 / (n : ℝ)) * (∑' k : ℕ, gshift k) := by
      have hsum :
          (∑ k ∈ Finset.range (n / 162), feigeKilianProfileTerm n (k + 1)) ≤
            ∑ k ∈ Finset.range (n / 162), (100 / (n : ℝ)) * gshift k := by
        apply Finset.sum_le_sum
        intro k hk
        have hklt : k < n / 162 := by simpa using hk
        have hterm := feigeKilian_profile_term_le_geometric
          (n := n) (q := k + 1) hn (by omega) (by omega)
        calc
          feigeKilianProfileTerm n (k + 1) ≤
              100 * ((k + 1 : ℕ) / (n : ℝ)) * r ^ (k + 1) := by
                simpa [gshift, r] using hterm
          _ = (100 / (n : ℝ)) * gshift k := by
                dsimp [gshift]
                ring
      calc
        (∑ k ∈ Finset.range (n / 162), feigeKilianProfileTerm n (k + 1)) ≤
            ∑ k ∈ Finset.range (n / 162), (100 / (n : ℝ)) * gshift k := hsum
        _ = (100 / (n : ℝ)) *
              (∑ k ∈ Finset.range (n / 162), gshift k) := by
          rw [Finset.mul_sum]
        _ ≤ (100 / (n : ℝ)) * (∑' k : ℕ, gshift k) :=
          mul_le_mul_of_nonneg_left hfinite (by positivity)
    rw [Finset.sum_range_succ']
    calc
      (∑ k ∈ Finset.range (n / 162), feigeKilianProfileTerm n (k + 1)) +
            feigeKilianProfileTerm n 0 ≤
          (100 / (n : ℝ)) * (∑' k : ℕ, gshift k) +
            1 / (162 * (n : ℝ)) := add_le_add hpos hzero
      _ = B / (n : ℝ) := by
        dsimp [B]
        ring
  have hupper : ∀ᶠ n : ℕ in atTop,
      (∑ q ∈ Finset.range (n / 162 + 1), feigeKilianProfileTerm n q) ≤
        B / (n : ℝ) :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => hsum_bound hn⟩
  have hBdiv : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).div_atTop
      tendsto_natCast_atTop_atTop
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ ∑ q ∈ Finset.range (n / 162 + 1), feigeKilianProfileTerm n q := by
    filter_upwards [] with n
    apply Finset.sum_nonneg
    intro q hq
    unfold feigeKilianProfileTerm
    unfold configurationPairingProfileProbability configurationPairingProfile
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hBdiv hnonneg hupper

end
end
end Games.FeigeKilian
