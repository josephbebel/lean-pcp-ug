import Games.FeigeKilian.RandomRegular.Transfer
import Games.FeigeKilian.RandomRegular.PairingCount
import Games.FeigeKilian.Configuration.Code

/-!
# Feige–Kilian: the fixed-set profile probability

`configurationPairingProfile N a j` counts the pairings of `N` points in which a fixed set of `a`
points contains exactly `j` internal pairs. Dividing by the number of all pairings gives the
profile probability. This file bounds it by the union bound over choices of `j` disjoint internal
pairs, `a^{(2j)} / (j! N^j)` with `a^{(2j)}` the descending factorial, as long as
`4 j + 4 ≤ N` (`configurationPairingProfileProbability_le_descFactorial_over_factorial_pow`), and,
using Stirling's lower bound `j! ≥ (j / 3)^j`, by the power tail `(3 a² / (j N))^j`
(`configurationPairingProfileProbability_le_power_tail`). It also bounds the finite graph-side bad
mass of the union bound by these profile probabilities.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The probability that a uniform pairing of `N` points has exactly `j` pairs inside a fixed set
of `a` points: `configurationPairingProfile N a j` divided by `N! / ((N/2)! 2^(N/2))`. This reading
holds for `2 j ≤ a ≤ N / 2`; outside that range the factorial formula uses truncated subtraction
and need not vanish (see `feigeKilian_profile_zero_formula`). -/
def configurationPairingProfileProbability (N a j : ℕ) : ℝ :=
  ((configurationPairingProfile N a j : ℚ) : ℝ) /
    (((N.factorial : ℚ) /
      ((N / 2).factorial * (2 : ℚ) ^ (N / 2))) : ℚ)

/-- The profile with its first factorial ratio `a! / (a - 2j)!` written as the descending factorial
`a^{(2j)}`. -/
theorem configurationPairingProfile_eq_descFactorial
    {N a j : ℕ} (hinternal : 2 * j ≤ a) :
    configurationPairingProfile N a j =
      (a.descFactorial (2 * j) : ℚ) * (Nat.factorial (N - a) : ℚ) /
        ((Nat.factorial j : ℚ) * (2 : ℚ) ^ j *
          (Nat.factorial (N / 2 - a + j) : ℚ) *
          (2 : ℚ) ^ (N / 2 - a + j)) := by
  unfold configurationPairingProfile
  have hfac := Nat.factorial_mul_descFactorial hinternal
  have hfac' :
      (Nat.factorial (a - 2 * j) : ℚ) *
          (a.descFactorial (2 * j) : ℚ) =
        (Nat.factorial a : ℚ) := by
    exact_mod_cast hfac
  have hfac0 : (Nat.factorial (a - 2 * j) : ℚ) ≠ 0 := by positivity
  field_simp [hfac0]
  nlinarith [hfac']

/-- `2^c M^{(c)} ≤ (2M)^{(c)}` for descending factorials. It compares choices of internal pairs with
choices among all pairs. -/
theorem descFactorial_double_lower (M c : ℕ) :
    2 ^ c * M.descFactorial c ≤ (2 * M).descFactorial c := by
  induction c with
  | zero =>
      simp
  | succ c ih =>
      by_cases hc : c ≤ M
      · rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        have hfactor : 2 * (M - c) ≤ 2 * M - c := by omega
        have hmul := Nat.mul_le_mul hfactor ih
        calc
          2 ^ (c + 1) * M.descFactorial (c + 1) =
              (2 * (M - c)) * (2 ^ c * M.descFactorial c) := by
                rw [Nat.descFactorial_succ, pow_succ]
                ring
          _ ≤ (2 * M - c) * (2 * M).descFactorial c := hmul
      · have hzero : M.descFactorial (c + 1) = 0 := by
          rw [Nat.descFactorial_eq_zero_iff_lt]
          omega
        rw [hzero]
        exact Nat.zero_le _

/-- The factorial form of `descFactorial_double_lower`: `2^c M! (2M - c)! ≤ (2M)! (M - c)!` for
`c ≤ M`. -/
theorem factorial_double_lower {M c : ℕ} (hc : c ≤ M) :
    2 ^ c * M.factorial * (2 * M - c).factorial ≤
      (2 * M).factorial * (M - c).factorial := by
  have hdesc := descFactorial_double_lower M c
  have hM := Nat.factorial_mul_descFactorial hc
  have h2M : c ≤ 2 * M := by omega
  have h2 := Nat.factorial_mul_descFactorial h2M (n := 2 * M) (k := c)
  have hdesc' :
      2 ^ c * M.descFactorial c * (M - c).factorial *
          (2 * M - c).factorial ≤
        (2 * M).descFactorial c * (M - c).factorial *
          (2 * M - c).factorial := by
    simpa [mul_assoc] using
      (Nat.mul_le_mul_right ((M - c).factorial * (2 * M - c).factorial) hdesc)
  calc
    2 ^ c * M.factorial * (2 * M - c).factorial =
        2 ^ c * ((M - c).factorial * M.descFactorial c) *
          (2 * M - c).factorial := by rw [hM]
    _ = 2 ^ c * M.descFactorial c * (M - c).factorial *
          (2 * M - c).factorial := by ring
    _ ≤ (2 * M).descFactorial c * (M - c).factorial *
          (2 * M - c).factorial := hdesc'
    _ = ((2 * M - c).factorial * (2 * M).descFactorial c) *
          (M - c).factorial := by ring
    _ = (2 * M).factorial * (M - c).factorial := by rw [h2]

/-- For even `N` with `4 j + 4 ≤ N`, `N^j (N/2)^{(j)} ≤ N^{(2j)}`. Each pair of complementary
factors of the descending factorial contributes a factor at least `N` times one of
`(N/2)^{(j)}`. -/
theorem descFactorial_twoJ_lower_of_quarter_range
    {N j : ℕ} (hN : 2 ∣ N) (hj : 4 * j + 4 ≤ N) :
    N ^ j * (N / 2).descFactorial j ≤
      N.descFactorial (2 * j) := by
  induction j with
  | zero =>
      simp
  | succ j ih =>
      have hhalf : 2 * (N / 2) = N := by
        omega
      have hC : N / 2 ≤ N - 2 * j - 1 := by omega
      have hpair :
          N * (N / 2 - j) ≤ (N - 2 * j) * (N - 2 * j - 1) := by
        have hmul :=
          Nat.mul_le_mul_left (2 * (N / 2 - j)) hC
        calc
          N * (N / 2 - j) =
              (2 * (N / 2 - j)) * (N / 2) := by
                calc
                  N * (N / 2 - j) =
                      (2 * (N / 2)) * (N / 2 - j) := by rw [hhalf]
                  _ = (2 * (N / 2 - j)) * (N / 2) := by ring
          _ ≤ (2 * (N / 2 - j)) * (N - 2 * j - 1) := hmul
          _ = (N - 2 * j) * (N - 2 * j - 1) := by
            congr 1
            omega
      have hdesc :
          N.descFactorial (2 * (j + 1)) =
            (N - 2 * j) * (N - 2 * j - 1) *
              N.descFactorial (2 * j) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
        simp only [Nat.descFactorial_succ]
        have hsub : N - (2 * j + 1) = N - 2 * j - 1 := by omega
        rw [hsub]
        ring
      have hih := ih (by omega)
      calc
        N ^ (j + 1) * (N / 2).descFactorial (j + 1) =
            (N ^ j * (N / 2).descFactorial j) *
              (N * (N / 2 - j)) := by
              rw [pow_succ, Nat.descFactorial_succ]
              ring
        _ ≤ N.descFactorial (2 * j) *
              ((N - 2 * j) * (N - 2 * j - 1)) :=
          Nat.mul_le_mul hih hpair
        _ = N.descFactorial (2 * (j + 1)) := by
          rw [hdesc]
          ring

/-- The fixed-set union bound: for even `N`, `a ≤ N / 2` and `2 j ≤ a`, the profile probability is
at most the expected number of families of `j` disjoint pairs inside the `a` points that all
occur in the pairing, `a^{(2j)} (N - 2j)! (N/2)! / (j! (N/2 - j)! N!)`. -/
theorem configurationPairingProfile_div_total_le_disjointPairingUnionBound
    {N a j : ℕ} (hN : 2 ∣ N) (haHalf : a ≤ N / 2)
    (hinternal : 2 * j ≤ a) :
    configurationPairingProfile N a j /
        ((N.factorial : ℚ) /
          ((N / 2).factorial * (2 : ℚ) ^ (N / 2))) ≤
      ((a.descFactorial (2 * j) : ℚ) * (N - 2 * j).factorial *
          (N / 2).factorial) /
        ((j.factorial : ℚ) * (N / 2 - j).factorial * N.factorial) := by
  rw [configurationPairingProfile_eq_descFactorial hinternal]
  have hNhalf : 2 * (N / 2) = N := by omega
  have hc : a - 2 * j ≤ N / 2 - j := by omega
  have hkey := factorial_double_lower (M := N / 2 - j) (c := a - 2 * j) hc
  have hkey' :
      2 ^ (a - 2 * j) * (N / 2 - j).factorial *
          (N - a).factorial ≤
        (N - 2 * j).factorial * (N / 2 - a + j).factorial := by
    have hna : N - a = 2 * (N / 2 - j) - (a - 2 * j) := by omega
    have hnaj : N / 2 - a + j = (N / 2 - j) - (a - 2 * j) := by omega
    have hn2j : N - 2 * j = 2 * (N / 2 - j) := by omega
    rw [hna, hnaj, hn2j] at *
    nlinarith [hkey]
  let D : ℚ := (a.descFactorial (2 * j) : ℚ)
  let A : ℚ := (N - a).factorial
  let X : ℚ := (j.factorial : ℚ) * 2 ^ j *
      (N / 2 - a + j).factorial * 2 ^ (N / 2 - a + j)
  let Z : ℚ := (j.factorial : ℚ) * (N / 2 - j).factorial * N.factorial
  let Y : ℚ := D * (N - 2 * j).factorial * (N / 2).factorial
  let W : ℚ := (N / 2).factorial * 2 ^ (N / 2)
  have hT : 0 < (N.factorial : ℚ) / W := by
    dsimp [W]
    positivity
  have hZ : 0 < Z := by positivity
  have hX : 0 < X := by positivity
  have hW : 0 < W := by positivity
  have hleft : (D * A / X) * Z = (D * A * Z) / X := by
    ring
  have hright :
      Y * ((N.factorial : ℚ) / W) = (Y * (N.factorial : ℚ)) / W := by
    ring
  change (D * A / X) / ((N.factorial : ℚ) / W) ≤ Y / Z
  apply (div_le_div_iff₀ hT hZ).2
  rw [hleft, hright]
  apply (div_le_div_iff₀ hX hW).2
  have hkeyQ :
      (2 : ℚ) ^ (a - 2 * j) * (N / 2 - j).factorial *
          (N - a).factorial ≤
        (N - 2 * j).factorial * (N / 2 - a + j).factorial := by
    exact_mod_cast hkey'
  have hpowexp :
      N / 2 = j + (N / 2 - a + j) + (a - 2 * j) := by omega
  have hpow :
      (2 : ℚ) ^ (N / 2) =
        (2 : ℚ) ^ j * (2 : ℚ) ^ (N / 2 - a + j) *
          (2 : ℚ) ^ (a - 2 * j) := by
    calc
      (2 : ℚ) ^ (N / 2) =
          (2 : ℚ) ^ (j + (N / 2 - a + j) + (a - 2 * j)) := by
            exact congrArg (fun x : ℕ => (2 : ℚ) ^ x) hpowexp
      _ = (2 : ℚ) ^ j * (2 : ℚ) ^ (N / 2 - a + j) *
          (2 : ℚ) ^ (a - 2 * j) := by
            rw [pow_add, pow_add]
  let C : ℚ := D * (j.factorial : ℚ) * N.factorial *
      (N / 2).factorial * 2 ^ j * 2 ^ (N / 2 - a + j)
  have hC : 0 ≤ C := by positivity
  have hmul := mul_le_mul_of_nonneg_left hkeyQ hC
  calc
    D * A * Z * W =
        C * ((2 : ℚ) ^ (a - 2 * j) *
          (N / 2 - j).factorial * (N - a).factorial) := by
      dsimp [C, Z, W]
      rw [hpow]
      ring
    _ ≤ C * ((N - 2 * j).factorial *
          (N / 2 - a + j).factorial) := hmul
    _ = Y * (N.factorial : ℚ) * X := by
      dsimp [C, Y, X]
      ring

/-- For even `N`, `a ≤ N / 2`, `2 j ≤ a` and `4 j + 4 ≤ N`, the profile probability is at most
`a^{(2j)} / (j! N^j)`. This combines
`configurationPairingProfile_div_total_le_disjointPairingUnionBound` with
`descFactorial_twoJ_lower_of_quarter_range`. -/
theorem configurationPairingProfile_div_total_le_descFactorial_over_factorial_pow
    {N a j : ℕ} (hN : 2 ∣ N) (haHalf : a ≤ N / 2)
    (hinternal : 2 * j ≤ a) (hspacing : 4 * j + 4 ≤ N) :
    configurationPairingProfile N a j /
        ((N.factorial : ℚ) /
          ((N / 2).factorial * (2 : ℚ) ^ (N / 2))) ≤
      (a.descFactorial (2 * j) : ℚ) /
        ((j.factorial : ℚ) * (N : ℚ) ^ j) := by
  have hbase :=
    configurationPairingProfile_div_total_le_disjointPairingUnionBound
      hN haHalf hinternal
  have hjhalf : j ≤ N / 2 := by omega
  have h2jN : 2 * j ≤ N := by omega
  have hfacHalf := Nat.factorial_mul_descFactorial hjhalf
  have hfacN := Nat.factorial_mul_descFactorial h2jN (n := N) (k := 2 * j)
  have hfacHalfR :
      ((N / 2 - j).factorial : ℚ) * (N / 2).descFactorial j =
        (N / 2).factorial := by
    exact_mod_cast hfacHalf
  have hfacNR :
      ((N - 2 * j).factorial : ℚ) *
          (N.descFactorial (2 * j) : ℚ) = N.factorial := by
    exact_mod_cast hfacN
  have hpos1 : (0 : ℚ) < (N / 2 - j).factorial := by positivity
  have hpos2 : (0 : ℚ) < N.descFactorial (2 * j) := by
    exact_mod_cast Nat.descFactorial_pos.mpr h2jN
  have hpos3 : (0 : ℚ) < (N / 2).descFactorial j := by
    exact_mod_cast Nat.descFactorial_pos.mpr hjhalf
  have hpos4 : (0 : ℚ) < (N - 2 * j).factorial := by positivity
  have hEq :
      ((a.descFactorial (2 * j) : ℚ) * (N - 2 * j).factorial *
            (N / 2).factorial) /
          ((j.factorial : ℚ) * (N / 2 - j).factorial * N.factorial) =
        ((a.descFactorial (2 * j) : ℚ) * (N / 2).descFactorial j) /
          ((j.factorial : ℚ) * N.descFactorial (2 * j)) := by
    field_simp [ne_of_gt hpos1, ne_of_gt hpos2, ne_of_gt hpos3,
      ne_of_gt hpos4]
    rw [← hfacHalfR, ← hfacNR]
    ring
  have hratioNat := descFactorial_twoJ_lower_of_quarter_range hN hspacing
  have hratio :
      (N : ℚ) ^ j * ((N / 2).descFactorial j : ℚ) ≤
        (N.descFactorial (2 * j) : ℚ) := by
    exact_mod_cast hratioNat
  have hNpos : (0 : ℚ) < (N : ℚ) ^ j := by
    have hNnat : 0 < N := by omega
    positivity
  have hratioDiv :
      ((N / 2).descFactorial j : ℚ) /
          (N.descFactorial (2 * j) : ℚ) ≤
        1 / (N : ℚ) ^ j := by
    apply (div_le_div_iff₀ hpos2 hNpos).2
    nlinarith [hratio]
  have hcoeff : (0 : ℚ) ≤
      (a.descFactorial (2 * j) : ℚ) / (j.factorial : ℚ) := by
    positivity
  calc
    configurationPairingProfile N a j /
        ((N.factorial : ℚ) /
          ((N / 2).factorial * (2 : ℚ) ^ (N / 2))) ≤
        ((a.descFactorial (2 * j) : ℚ) * (N / 2).descFactorial j) /
          ((j.factorial : ℚ) * N.descFactorial (2 * j)) := by
      exact hbase.trans_eq hEq
    _ = ((a.descFactorial (2 * j) : ℚ) / (j.factorial : ℚ)) *
        ((N / 2).descFactorial j / N.descFactorial (2 * j)) := by
          ring
    _ ≤ ((a.descFactorial (2 * j) : ℚ) / (j.factorial : ℚ)) *
        (1 / (N : ℚ) ^ j) :=
      mul_le_mul_of_nonneg_left hratioDiv hcoeff
    _ = (a.descFactorial (2 * j) : ℚ) /
        ((j.factorial : ℚ) * (N : ℚ) ^ j) := by
          ring

/-- The bound of `configurationPairingProfile_div_total_le_descFactorial_over_factorial_pow` for
the real-valued `configurationPairingProfileProbability`. -/
theorem configurationPairingProfileProbability_le_descFactorial_over_factorial_pow
    {N a j : ℕ} (hN : 2 ∣ N) (haHalf : a ≤ N / 2)
    (hinternal : 2 * j ≤ a) (hspacing : 4 * j + 4 ≤ N) :
    configurationPairingProfileProbability N a j ≤
      ((a.descFactorial (2 * j) : ℝ)) /
        ((j.factorial : ℝ) * (N : ℝ) ^ j) := by
  have hq :=
    configurationPairingProfile_div_total_le_descFactorial_over_factorial_pow
      hN haHalf hinternal hspacing
  have hqReal :
      (((configurationPairingProfile N a j /
          ((N.factorial : ℚ) /
            ((N / 2).factorial * (2 : ℚ) ^ (N / 2))) : ℚ) : ℝ)) ≤
        ((((a.descFactorial (2 * j) : ℚ) /
          ((j.factorial : ℚ) * (N : ℚ) ^ j)) : ℚ) : ℝ) := by
    exact_mod_cast hq
  unfold configurationPairingProfileProbability
  norm_num at hqReal ⊢
  exact hqReal

/-- The natural-number floor `simpleGraphBadFloorBound n d k q` used in the graph union bound,
multiplied by the fiber size `(d!)^n` and divided by the number of pairings, is at most twice the
first bad profile probability for sets of size `q`. -/
theorem simpleGraphBadFloorBound_fiber_div_pairingTotal_le_profileProbability
    {n d k q : ℕ} (hN : 2 ∣ n * d) :
    (((simpleGraphBadFloorBound n d k q : ℕ) : ℝ) *
        ((Nat.factorial d) ^ n : ℝ)) /
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      2 * configurationPairingProfileProbability
        (n * d) (q * d) (k * q / 8 + 1) := by
  by_cases hstart : k * q / 8 + 1 ≤ (q * d) / 2
  · have hfloorarg :
        (0 : ℝ) ≤
          (((2 * configurationPairingProfile (n * d) (q * d)
              (k * q / 8 + 1)) /
              (((Nat.factorial d) ^ n : ℕ) : ℚ) : ℚ) : ℝ) := by
      unfold configurationPairingProfile
      positivity
    have hfloor :
        ((simpleGraphBadFloorBound n d k q : ℕ) : ℝ) ≤
          (((2 * configurationPairingProfile (n * d) (q * d)
              (k * q / 8 + 1)) /
              (((Nat.factorial d) ^ n : ℕ) : ℚ) : ℚ) : ℝ) := by
      unfold simpleGraphBadFloorBound
      rw [ite_eq_left hstart]
      exact Nat.floor_le hfloorarg
    have hF : (0 : ℝ) < ((Nat.factorial d) ^ n : ℝ) := by positivity
    have htotalQ : (0 : ℚ) <
        Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
      rw [finitePairingOn_product_card_cast_eq_internalPairingFactor hN]
      positivity
    have htotal : (0 : ℝ) <
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      exact_mod_cast htotalQ
    have hmul := mul_le_mul_of_nonneg_right hfloor (le_of_lt hF)
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt htotal)
    have hcancel :
        (((2 * configurationPairingProfile (n * d) (q * d)
              (k * q / 8 + 1)) /
              (((Nat.factorial d) ^ n : ℕ) : ℚ) : ℚ) : ℝ) *
            ((Nat.factorial d) ^ n : ℝ) =
          2 * (((configurationPairingProfile (n * d) (q * d)
              (k * q / 8 + 1) : ℚ) : ℝ)) := by
      norm_num
      field_simp
    rw [hcancel] at hdiv
    have htotalEqQ :
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ) =
          (n * d).factorial /
            ((n * d / 2).factorial * (2 : ℚ) ^ (n * d / 2)) :=
      finitePairingOn_product_card_cast_eq_internalPairingFactor hN
    have htotalEq :
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
          (((n * d).factorial /
            ((n * d / 2).factorial * (2 : ℚ) ^ (n * d / 2)) : ℚ) : ℝ) := by
      exact_mod_cast htotalEqQ
    rw [htotalEq] at hdiv ⊢
    simpa [configurationPairingProfileProbability, div_eq_mul_inv, mul_assoc] using hdiv
  · simp [simpleGraphBadFloorBound, hstart]
    unfold configurationPairingProfileProbability configurationPairingProfile
    positivity

/-- The normalized configuration bad mass `configurationUniformBoundPairingRatio n d k m` is at most
`∑_{q ≤ m} C(n, q)` times the sum over `q ≤ m` of twice the first bad profile probabilities. The
second sum bounds the maximum over `q` taken in `simpleGraphBadUniformBound`, so the asymptotic
estimate has to control the whole sum. -/
theorem configurationUniformBoundPairingRatio_le_chooseSum_mul_profileProbabilitySum
    {n d k m : ℕ} (hN : 2 ∣ n * d) :
    configurationUniformBoundPairingRatio n d k m ≤
      (((∑ q ∈ Finset.range (m + 1), Nat.choose n q : ℕ) : ℝ)) *
        (∑ q ∈ Finset.range (m + 1),
          2 * configurationPairingProfileProbability
            (n * d) (q * d) (k * q / 8 + 1)) := by
  let S : ℕ := ∑ q ∈ Finset.range (m + 1), Nat.choose n q
  let f : ℕ → ℕ := simpleGraphBadFloorBound n d k
  let B : ℕ := (Finset.range (m + 1)).sup f
  let F : ℕ := (Nat.factorial d) ^ n
  let P : ℕ := Fintype.card (FinitePairingOn (Fin n × Fin d))
  have hsup : B ≤ ∑ q ∈ Finset.range (m + 1), f q := by
    refine Finset.sup_le ?_
    intro q hq
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq
  have hsupR : (B : ℝ) ≤
      ∑ q ∈ Finset.range (m + 1), (f q : ℝ) := by
    exact_mod_cast hsup
  have hP : (0 : ℝ) < P := by
    dsimp [P]
    have hq : (0 : ℚ) <
        Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
      rw [finitePairingOn_product_card_cast_eq_internalPairingFactor hN]
      positivity
    exact_mod_cast hq
  have hFP : (0 : ℝ) ≤ (F : ℝ) / P := by positivity
  have hB :
      (B : ℝ) * (F : ℝ) / P ≤
        ∑ q ∈ Finset.range (m + 1), (((f q : ℝ) * (F : ℝ)) / P) := by
    have hmul := mul_le_mul_of_nonneg_right hsupR hFP
    calc
      (B : ℝ) * (F : ℝ) / P = (B : ℝ) * ((F : ℝ) / P) := by ring
      _ ≤ (∑ q ∈ Finset.range (m + 1), (f q : ℝ)) *
          ((F : ℝ) / P) := hmul
      _ = ∑ q ∈ Finset.range (m + 1), (((f q : ℝ) * (F : ℝ)) / P) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q hq
        ring
  have hsum :
      (∑ q ∈ Finset.range (m + 1), (((f q : ℝ) * (F : ℝ)) / P)) ≤
        ∑ q ∈ Finset.range (m + 1),
          2 * configurationPairingProfileProbability
            (n * d) (q * d) (k * q / 8 + 1) := by
    apply Finset.sum_le_sum
    intro q hq
    simpa [f, F, P] using
      (simpleGraphBadFloorBound_fiber_div_pairingTotal_le_profileProbability
        (n := n) (d := d) (k := k) (q := q) hN)
  have hS : (0 : ℝ) ≤ S := by positivity
  have hglobal := mul_le_mul_of_nonneg_left hB hS
  have hsource :
      configurationUniformBoundPairingRatio n d k m =
        (S : ℝ) * ((B : ℝ) * (F : ℝ) / P) := by
    unfold configurationUniformBoundPairingRatio
    dsimp [S, B, F, P, f]
    simp [simpleGraphBadUniformBound]
    ring
  rw [hsource]
  exact hglobal.trans (mul_le_mul_of_nonneg_left hsum hS)

/-- `(n / 3)^n ≤ n!` for `n > 0`, from Stirling's lower bound `√(2πn) (n/e)^n ≤ n!` and
`e < 3`. -/
theorem factorial_lower_pow_three {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
  have hbase : (n : ℝ) / 3 ≤ (n : ℝ) / Real.exp 1 := by
    have he : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
    have hnreal : (0 : ℝ) ≤ n := by positivity
    have hden : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
    apply (div_le_div_iff₀ (by norm_num) hden).2
    nlinarith
  have hpow : ∀ m : ℕ, ((n : ℝ) / 3) ^ m ≤ ((n : ℝ) / Real.exp 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hbase (by positivity) (by positivity)
  exact (hpow n).trans (by
    have hnreal : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hrad : (0 : ℝ) ≤ 2 * Real.pi * (n : ℝ) := by positivity
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) := by
      apply (Real.le_sqrt (by norm_num) hrad).2
      nlinarith [Real.pi_gt_three]
    have hpow' : (0 : ℝ) ≤ ((n : ℝ) / Real.exp 1) ^ n := by positivity
    calc
      ((n : ℝ) / Real.exp 1) ^ n =
          1 * ((n : ℝ) / Real.exp 1) ^ n := by ring
      _ ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) *
            ((n : ℝ) / Real.exp 1) ^ n :=
        mul_le_mul_of_nonneg_right hsqrt hpow'
      _ ≤ (n.factorial : ℝ) := Stirling.le_factorial_stirling n)

/-- `C(n, q) (q / 3)^q ≤ n^q` for `q > 0`. -/
theorem choose_mul_pow_div_three_le {n q : ℕ} (hq : 0 < q) :
    (Nat.choose n q : ℝ) * ((q : ℝ) / 3) ^ q ≤ (n : ℝ) ^ q := by
  have hchoose := Nat.choose_le_pow_div (α := ℝ) q n
  have hfac : ((q : ℝ) / 3) ^ q ≤ (q.factorial : ℝ) :=
    factorial_lower_pow_three hq
  have hdiv :
      ((n : ℝ) ^ q / (q.factorial : ℝ)) * ((q : ℝ) / 3) ^ q ≤
        (n : ℝ) ^ q := by
    calc
      ((n : ℝ) ^ q / (q.factorial : ℝ)) * ((q : ℝ) / 3) ^ q =
          ((n : ℝ) ^ q * ((q : ℝ) / 3) ^ q) / (q.factorial : ℝ) := by ring
      _ ≤ ((n : ℝ) ^ q * (q.factorial : ℝ)) / (q.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hfac (by positivity)
        · positivity
      _ = (n : ℝ) ^ q := by field_simp
  exact (mul_le_mul_of_nonneg_right hchoose (by positivity)).trans hdiv

/-- If the profile probability is at most `a^{(2j)} / (j! N^j)` (as in
`configurationPairingProfileProbability_le_descFactorial_over_factorial_pow`), then it is at most
`(3 a² / (j N))^j`, using `a^{(2j)} ≤ a^{2j}` and `j! ≥ (j / 3)^j`. -/
theorem configurationPairingProfileProbability_le_power_tail
    {N a j : ℕ} (hNpos : 0 < N) (hj : 0 < j)
    (hP :
      configurationPairingProfileProbability N a j ≤
        ((a.descFactorial (2 * j) : ℝ)) /
          ((j.factorial : ℝ) * (N : ℝ) ^ j)) :
    configurationPairingProfileProbability N a j ≤
      ((3 : ℝ) * (a : ℝ) ^ 2 / ((j : ℝ) * (N : ℝ))) ^ j := by
  have hdesc : (a.descFactorial (2 * j) : ℝ) ≤ (a : ℝ) ^ (2 * j) := by
    exact_mod_cast Nat.descFactorial_le_pow a (2 * j)
  have hfac : ((j : ℝ) / 3) ^ j ≤ (j.factorial : ℝ) :=
    factorial_lower_pow_three hj
  have hdenleft : 0 < ((j : ℝ) / 3) ^ j * (N : ℝ) ^ j := by positivity
  have hdenright : 0 < (j.factorial : ℝ) * (N : ℝ) ^ j := by positivity
  calc
    configurationPairingProfileProbability N a j ≤
        ((a : ℝ) ^ (2 * j)) /
          ((j.factorial : ℝ) * (N : ℝ) ^ j) := by
      exact hP.trans (div_le_div_of_nonneg_right hdesc (by positivity))
    _ ≤ ((a : ℝ) ^ (2 * j)) /
          (((j : ℝ) / 3) ^ j * (N : ℝ) ^ j) := by
      apply (div_le_div_iff₀ hdenright hdenleft).2
      have hden : ((j : ℝ) / 3) ^ j * (N : ℝ) ^ j ≤
          (j.factorial : ℝ) * (N : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      nlinarith
    _ = ((3 : ℝ) * (a : ℝ) ^ 2 / ((j : ℝ) * (N : ℝ))) ^ j := by
      calc
        ((a : ℝ) ^ (2 * j)) /
              (((j : ℝ) / 3) ^ j * (N : ℝ) ^ j) =
            ((a : ℝ) ^ (2 * j)) /
              (((j : ℝ) ^ j / 3 ^ j) * (N : ℝ) ^ j) := by rw [div_pow]
        _ = (3 ^ j * (a : ℝ) ^ (2 * j)) /
              ((j : ℝ) ^ j * (N : ℝ) ^ j) := by
              have hjreal : (j : ℝ) ≠ 0 := by
                exact_mod_cast (show j ≠ 0 by omega)
              have hnreal : (N : ℝ) ≠ 0 := by
                exact_mod_cast (show N ≠ 0 by omega)
              field_simp [hjreal, hnreal]
        _ = ((3 * (a : ℝ) ^ 2) ^ j) / (((j : ℝ) * (N : ℝ)) ^ j) := by
              rw [mul_pow, mul_pow]
              rw [← pow_mul]
        _ = ((3 : ℝ) * (a : ℝ) ^ 2 / ((j : ℝ) * (N : ℝ))) ^ j := by
              rw [div_pow]

end
end
end Games.FeigeKilian
