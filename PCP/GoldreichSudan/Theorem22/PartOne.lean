import PCP.GoldreichSudan.Headline

/-!
# Goldreich–Sudan Theorem 2.2(1): density of the good block-code family

Part 1 of Theorem 2.2 of Goldreich–Sudan (*Locally Testable Codes and PCPs of Almost-Linear
Length*), including the density statement: for every large `N` there is a code in the family with
information length `K` in `(N, exp((log N)^0.51) N)`. Here `K = choose(m + m^m, m)/(m^m + 1)`,
the real-valued information length of `PCP/GoldreichSudan/ERRATA.md` E28; the message set is
not padded. Density follows from a bound on `log K(m+1) - log K(m)` that keeps the cancellation
of the leading logarithmic terms.
-/

namespace PCP.GoldreichSudan
section
open scoped Topology

/-- For `m ≥ 8` with `log m ≥ 2`, `log K(m+1) - log K(m) ≤ 6 m log m`, where
`K(m) = messageLength m (m^m)` is the Part-1 information length. -/
theorem partOne_logMessageLength_succ_le {m : ℕ}
    (hm : 8 ≤ m) (hlog : 2 ≤ Real.log (m : ℝ)) :
    Real.log (messageLength (m + 1) ((m + 1) ^ (m + 1))) -
      Real.log (messageLength m (m ^ m)) ≤ 6 * (m : ℝ) * Real.log (m : ℝ) := by
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hlogStep : Real.log ((m : ℝ) + 1) ≤ Real.log (m : ℝ) + 1 / (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
    rw [Real.log_div (by positivity) hmpos.ne'] at h
    have heq : ((m : ℝ) + 1) / m - 1 = 1 / (m : ℝ) := by field_simp; ring
    rw [heq] at h
    linarith
  have hupper := logK_upper (m := m + 1) (by omega)
  have hlower := logK_lower (m := m) (by omega)
  push_cast at hupper
  have hcoef : 0 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
  have hstep := mul_le_mul_of_nonneg_left hlogStep hcoef
  have hcancel : ((m : ℝ) ^ 2 - 1) * (1 / (m : ℝ)) ≤ m := by
    rw [mul_one_div]
    apply (div_le_iff₀ hmpos).2
    nlinarith
  have hmain :
      Real.log (messageLength (m + 1) ((m + 1) ^ (m + 1))) -
        Real.log (messageLength m (m ^ m)) ≤
          2 * (m : ℝ) * Real.log m + 3 * m + 4 := by
    nlinarith [hstep, hcancel]
  nlinarith

/-- Eventually `K(m+1) < exp((log K(m))^0.51) * K(m)`: consecutive Part-1 information lengths are
within the paper's density factor. -/
theorem eventually_partOne_messageLength_succ_lt :
    ∀ᶠ m : ℕ in Filter.atTop,
      messageLength (m + 1) ((m + 1) ^ (m + 1)) <
        Real.exp (Real.log (messageLength m (m ^ m)) ^ (0.51 : ℝ)) *
          messageLength m (m ^ m) := by
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrowth := theorem22_part1_logK_tendsto.eventually
    (theorem22_part1_subcritical_growth 8 0.51 (by norm_num) (by norm_num))
  filter_upwards [hgrowth, hlogtend.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop 8] with m hgrowth hlog hm
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  let S := Real.log (messageLength m (m ^ m))
  have hlower := logK_lower (m := m) (by omega)
  have hcoef : 0 ≤ (m : ℝ) * m - 2 * m - 1 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hlog hcoef
  have hsquare : (m : ℝ) ^ 2 ≤ S := by dsimp [S]; nlinarith [hprod]
  have hSpos : 0 < S := by nlinarith [sq_nonneg (m : ℝ)]
  have hsqrt : (m : ℝ) ≤ Real.sqrt S := by
    rw [← Real.sqrt_sq hmpos.le]
    exact Real.sqrt_le_sqrt hsquare
  have hmS : (m : ℝ) ≤ S := by nlinarith
  have hlogs : Real.log (m : ℝ) ≤ Real.log S := Real.log_le_log hmpos hmS
  have hcompare : (m : ℝ) * Real.log m ≤ Real.sqrt S * Real.log S :=
    mul_le_mul hsqrt hlogs (by linarith) (Real.sqrt_nonneg S)
  have hstep := partOne_logMessageLength_succ_le hm (by linarith)
  have hstrict : Real.log (messageLength (m + 1) ((m + 1) ^ (m + 1))) - S <
      S ^ (0.51 : ℝ) := by
    change 8 * Real.sqrt S * Real.log S ≤ S ^ (0.51 : ℝ) at hgrowth
    change Real.log (messageLength (m + 1) ((m + 1) ^ (m + 1))) - S ≤
      6 * (m : ℝ) * Real.log m at hstep
    nlinarith [mul_pos hmpos (show 0 < Real.log (m : ℝ) by linarith)]
  calc
    messageLength (m + 1) ((m + 1) ^ (m + 1)) =
        Real.exp (Real.log (messageLength (m + 1) ((m + 1) ^ (m + 1)))) :=
      (Real.exp_log (messageLength_pos _ _)).symm
    _ < Real.exp (S ^ (0.51 : ℝ) + S) := Real.exp_lt_exp.mpr (by linarith)
    _ = Real.exp (S ^ (0.51 : ℝ)) * messageLength m (m ^ m) := by
      rw [Real.exp_add, Real.exp_log (messageLength_pos _ _)]


/-- For every threshold `H`, every sufficiently large `N` has some `m ≥ H` with
`N < K(m) < exp((log N)^0.51) * N`. -/
theorem eventually_partOne_messageLength_dense (H : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ m : ℕ, H ≤ m ∧
      (N : ℝ) < messageLength m (m ^ m) ∧
      messageLength m (m ^ m) <
        Real.exp (Real.log (N : ℝ) ^ (0.51 : ℝ)) * (N : ℝ) := by
  have hKtend : Filter.Tendsto (fun m : ℕ => messageLength m (m ^ m))
      Filter.atTop Filter.atTop := by
    have h := Real.tendsto_exp_atTop.comp theorem22_part1_logK_tendsto
    simp only [Function.comp_def, Real.exp_log (messageLength_pos _ _)] at h
    exact h
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    (eventually_partOne_messageLength_succ_lt.and (hKtend.eventually_ge_atTop 1))
  let T := max H J
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (messageLength T (T ^ T))] with N hN
  have hex : ∃ m : ℕ, T ≤ m ∧ (N : ℝ) < messageLength m (m ^ m) :=
    ((Filter.eventually_ge_atTop T).and (hKtend.eventually_gt_atTop (N : ℝ))).exists
  let m := Nat.find hex
  have hm : T ≤ m ∧ (N : ℝ) < messageLength m (m ^ m) := Nat.find_spec hex
  have hTm : T < m := by
    refine lt_of_le_of_ne hm.1 ?_
    intro heq
    subst m
    rw [← heq] at hm
    linarith [hm.2]
  have hprev : T ≤ m - 1 := by omega
  have hprevN : messageLength (m - 1) ((m - 1) ^ (m - 1)) ≤ (N : ℝ) := by
    by_contra! h
    have hmin := Nat.find_min' hex ⟨hprev, h⟩
    change m ≤ m - 1 at hmin
    omega
  have hprevJ : J ≤ m - 1 := (le_max_right H J).trans hprev
  obtain ⟨hsucc, hOne⟩ := hJ (m - 1) hprevJ
  have hpred : m - 1 + 1 = m := by omega
  rw [hpred] at hsucc
  refine ⟨m, (le_max_left H J).trans hm.1, hm.2, hsucc.trans_le ?_⟩
  have hlog := Real.log_le_log (messageLength_pos _ _) hprevN
  have hpow := Real.rpow_le_rpow (Real.log_nonneg hOne) hlog (by norm_num : (0 : ℝ) ≤ 0.51)
  exact mul_le_mul (Real.exp_le_exp.mpr hpow) hprevN
    (messageLength_pos _ _).le (Real.exp_pos _).le

/-- Theorem 2.2(1) with density, at a fixed slack `0 < γ < 1`. For every `c > 1/2`, every large `N`
has some `m` with `N < K(m) < exp((log N)^0.51) N` and a field `GF(2^{kPP})` of size in
`[8192 m^m, 16384 m^m)`, together with `n` lines (`n` within `1` above `(640/γ) |F|^m log |F|` and
at most `exp((log K)^c) K`) whose truncated block code is linear, has relative distance at least
`9/10`, and has a two-query tester with perfect completeness satisfying `RejectsFar` with
constant `1/4096` and slack `γ`. The information length `K` is the real-valued ratio of
`PCP/GoldreichSudan/ERRATA.md` E28. -/
theorem theorem22_part1_dense_fixedSlack (c γ : ℝ)
    (hc : 1 / 2 < c) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ m : ℕ, (N : ℝ) < messageLength m (m ^ m) ∧
        messageLength m (m ^ m) <
          Real.exp (Real.log (N : ℝ) ^ (0.51 : ℝ)) * (N : ℝ) ∧
          ∃ kPP : ℕ, ∃ _hkPP : kPP ≠ 0,
            letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
            letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
            8192 * m ^ m ≤ Fintype.card (GaloisField 2 kPP) ∧
              Fintype.card (GaloisField 2 kPP) < 16384 * m ^ m ∧
              (Fintype.card (GaloisField 2 kPP) : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
              ∃ n : ℕ, 0 < n ∧
                truncLength (640 / γ) (Fintype.card (GaloisField 2 kPP)) m ≤ (n : ℝ) ∧
                (n : ℝ) ≤ truncLength (640 / γ) (Fintype.card (GaloisField 2 kPP)) m + 1 ∧
                (n : ℝ) ≤ Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) *
                  messageLength m (m ^ m) ∧
                (((m ^ m : ℕ) : ℝ) + 1) * Real.log (Fintype.card (GaloisField 2 kPP)) ≤
                  Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) ∧
                ∃ R : Fin n → Line (GaloisField 2 kPP) m,
                  BlockCode.IsBlockLinearCode (truncBlockCode (d := m ^ m) R) ∧
                  BlockCode.codewords (truncBlockCode (d := m ^ m) R) =
                    truncCodewords (d := m ^ m) R ∧
                  (∀ x y : Fin (Fintype.card (ExpLE m (m ^ m))) → GaloisField 2 kPP,
                    x ≠ y → (9 / 10 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                      ((truncBlockCode (m ^ m) R).encode x)
                      ((truncBlockCode (m ^ m) R).encode y)) ∧
                  (paperRegularizedTruncTester (d := m ^ m) R).PerfectCompleteness
                    (truncCodewords (d := m ^ m) R) ∧
                  (paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
                    (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  obtain ⟨H, hfamily⟩ := Filter.eventually_atTop.mp
    (theorem22_part1_fixedSlack c γ hc hγ hγ1)
  filter_upwards [eventually_partOne_messageLength_dense H] with N hdense
  obtain ⟨m, hm, hLower, hUpper⟩ := hdense
  exact ⟨m, hLower, hUpper, hfamily m hm⟩

/-- **Theorem 2.2(1)**, including density. For every `c > 1/2` there are slacks `γ N ∈ (0, 1)` with
`γ N → 0` such that every large `N` admits the code of `theorem22_part1_dense_fixedSlack` at slack
`γ N`: information length `K ∈ (N, exp((log N)^0.51) N)`, relative distance at least `9/10`, output
length at most `exp((log K)^c) K`, the alphabet bound, and a two-query tester. `K` is the
real-valued information length, not an integer block count. -/
theorem theorem22_part1_dense (c : ℝ) (hc : 1 / 2 < c) :
    ∃ γ : ℕ → ℝ, (∀ N, 0 < γ N ∧ γ N < 1) ∧
      Filter.Tendsto γ Filter.atTop (nhds 0) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ∃ m : ℕ, (N : ℝ) < messageLength m (m ^ m) ∧
          messageLength m (m ^ m) <
            Real.exp (Real.log (N : ℝ) ^ (0.51 : ℝ)) * (N : ℝ) ∧
            ∃ kPP : ℕ, ∃ _hkPP : kPP ≠ 0,
              letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
              letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
              8192 * m ^ m ≤ Fintype.card (GaloisField 2 kPP) ∧
                Fintype.card (GaloisField 2 kPP) < 16384 * m ^ m ∧
                (Fintype.card (GaloisField 2 kPP) : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
                ∃ n : ℕ, 0 < n ∧
                  truncLength (640 / (γ N)) (Fintype.card (GaloisField 2 kPP)) m ≤ (n : ℝ) ∧
                  (n : ℝ) ≤ truncLength (640 / (γ N)) (Fintype.card (GaloisField 2 kPP)) m + 1 ∧
                  (n : ℝ) ≤ Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) *
                    messageLength m (m ^ m) ∧
                  (((m ^ m : ℕ) : ℝ) + 1) * Real.log (Fintype.card (GaloisField 2 kPP)) ≤
                    Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) ∧
                  ∃ R : Fin n → Line (GaloisField 2 kPP) m,
                    BlockCode.IsBlockLinearCode (truncBlockCode (d := m ^ m) R) ∧
                    BlockCode.codewords (truncBlockCode (d := m ^ m) R) =
                      truncCodewords (d := m ^ m) R ∧
                    (∀ x y : Fin (Fintype.card (ExpLE m (m ^ m))) → GaloisField 2 kPP,
                      x ≠ y → (9 / 10 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                        ((truncBlockCode (m ^ m) R).encode x)
                        ((truncBlockCode (m ^ m) R).encode y)) ∧
                    (paperRegularizedTruncTester (d := m ^ m) R).PerfectCompleteness
                      (truncCodewords (d := m ^ m) R) ∧
                    (paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
                      (truncCodewords (d := m ^ m) R) (1 / 4096) (γ N) := by
  exact exists_vanishingSlack_of_eventually _
    (fun γ hγ hγ1 => theorem22_part1_dense_fixedSlack c γ hc hγ hγ1)

end
end PCP.GoldreichSudan
