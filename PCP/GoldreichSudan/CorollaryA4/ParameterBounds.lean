import Probability.Events.Basic
import Probability.Events.Logic
import Probability.Events.Zero
import PCP.GoldreichSudan.Codes.TruncatedFS
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PCP.GoldreichSudan

open scoped BigOperators
open scoped Topology

noncomputable section

theorem headline_subcritical_growth_scratch (A c : ℝ) (hA : 0 < A) (hc : 1 / 2 < c) :
    ∀ᶠ S : ℝ in Filter.atTop,
      A * Real.sqrt S * Real.log S ≤ S ^ c := by
  let ε : ℝ := (c - 1 / 2) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hpow : ∀ᶠ S : ℝ in Filter.atTop, A / ε ≤ S ^ ε := by
    exact (tendsto_rpow_atTop hε).eventually_ge_atTop _
  filter_upwards [hpow, Filter.eventually_ge_atTop (Real.exp 1)] with S hpow hS
  have hSpos : 0 < S := lt_of_lt_of_le (Real.exp_pos 1) hS
  have hlogSpos : 0 < Real.log S := by
    apply Real.log_pos
    have : (1 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact lt_of_lt_of_le this hS
  have hlogSone : (1 : ℝ) ≤ Real.log S := by
    have h := Real.log_le_log (Real.exp_pos 1) hS
    simpa using h
  have hlogS : Real.log S ≤ S ^ ε / ε :=
    Real.log_le_rpow_div hSpos.le hε
  have hterm : A * Real.sqrt S * Real.log S ≤
      A * Real.sqrt S * (S ^ ε / ε) := by
    exact mul_le_mul_of_nonneg_left hlogS (by positivity)
  calc
    A * Real.sqrt S * Real.log S ≤
        A * Real.sqrt S * (S ^ ε / ε) := hterm
    _ = (A / ε) * (S ^ (1 / 2 : ℝ) * S ^ ε) := by
      rw [Real.sqrt_eq_rpow]
      ring
    _ = (A / ε) * S ^ ((1 / 2 : ℝ) + ε) := by
      rw [Real.rpow_add hSpos]
    _ ≤ S ^ ε * S ^ ((1 / 2 : ℝ) + ε) := by
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = S ^ ((1 / 2 : ℝ) + ε + ε) := by
      calc
        S ^ ε * S ^ ((1 / 2 : ℝ) + ε) =
            S ^ ((1 / 2 : ℝ) + ε) * S ^ ε := by ring
        _ = S ^ (((1 / 2 : ℝ) + ε) + ε) :=
          (Real.rpow_add hSpos _ _).symm
    _ = S ^ c := by
      congr 1
      dsimp [ε]
      ring

theorem headline_logK_tendsto_scratch :
    Filter.Tendsto (fun m : ℕ => Real.log (messageLength m (m ^ m)))
      Filter.atTop Filter.atTop := by
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [hlogtend.eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 : ℝ),
    Filter.eventually_ge_atTop 2] with m hlog hm hmn
  have hlow := logK_lower hmn
  have hcoef : 0 ≤ (m : ℝ) * (m : ℝ) - 2 * (m : ℝ) - 1 := by
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hlog hcoef
  nlinarith [hprod]

theorem headline_alphabet_core_scratch (c : ℝ) (hc : 1 / 2 < c) :
    ∀ᶠ m : ℕ in Filter.atTop,
      2 * (m : ℝ) * Real.log m + 15 ≤
        (Real.log (messageLength m (m ^ m))) ^ c := by
  let δ : ℝ := (2 * c - 1) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hpow : ∀ᶠ m : ℕ in Filter.atTop,
      2 / δ + 15 ≤ (m : ℝ) ^ δ := by
    exact ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow, hlogtend.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop 8] with m hpow hlogm hm
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlogmBound : Real.log (m : ℝ) ≤ (m : ℝ) ^ δ / δ :=
    Real.log_natCast_le_rpow_div m hδ
  have hbasePow : 1 ≤ (m : ℝ) ^ (1 + δ) := by
    simpa using Real.one_le_rpow hmR (by positivity : 0 ≤ (1 + δ))
  have hmain : 2 * (m : ℝ) * Real.log m + 15 ≤
      (2 / δ + 15) * (m : ℝ) ^ (1 + δ) := by
    have hpowNonneg : 0 ≤ (m : ℝ) ^ δ := by positivity
    have hmul : 2 * (m : ℝ) * Real.log m ≤
        (2 / δ) * (m : ℝ) ^ (1 + δ) := by
      have hmul' := mul_le_mul_of_nonneg_left hlogmBound
        (by positivity : 0 ≤ 2 * (m : ℝ))
      have hrpow : (m : ℝ) * (m : ℝ) ^ δ = (m : ℝ) ^ (1 + δ) := by
        calc
          (m : ℝ) * (m : ℝ) ^ δ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ δ := by
            rw [Real.rpow_one]
          _ = (m : ℝ) ^ (1 + δ) := (Real.rpow_add (by positivity) _ _).symm
      calc
        2 * (m : ℝ) * Real.log m ≤
            (2 * (m : ℝ)) * ((m : ℝ) ^ δ / δ) := by simpa [mul_assoc] using hmul'
        _ = (2 / δ) * ((m : ℝ) * (m : ℝ) ^ δ) := by ring
        _ = (2 / δ) * (m : ℝ) ^ (1 + δ) := by rw [hrpow]
    nlinarith [hmul, hbasePow]
  have hpowProduct : (2 / δ + 15) * (m : ℝ) ^ (1 + δ) ≤
      (m : ℝ) ^ (1 + δ) * (m : ℝ) ^ δ := by
    calc
      (2 / δ + 15) * (m : ℝ) ^ (1 + δ) ≤
          (m : ℝ) ^ δ * (m : ℝ) ^ (1 + δ) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (m : ℝ) ^ (1 + δ) * (m : ℝ) ^ δ := by ring
  have hpowSum : (m : ℝ) ^ (1 + δ) * (m : ℝ) ^ δ =
      (m : ℝ) ^ (1 + 2 * δ) := by
    rw [← Real.rpow_add (by positivity : 0 < (m : ℝ))]
    congr 1
    ring
  have hlow := logK_lower (show 2 ≤ m by omega)
  have hlogm4 : (4 : ℝ) ≤ Real.log m := hlogm
  have hcoef : 0 ≤ (m : ℝ) * (m : ℝ) - 2 * (m : ℝ) - 1 := by
    have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hlogm4 hcoef
  have hxm : 8 * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    exact mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm)
      (by positivity)
  have hquad : (m : ℝ) ^ 2 ≤
      4 * ((m : ℝ) * (m : ℝ) - 2 * (m : ℝ) - 1) - 2 := by
    nlinarith [hxm]
  have hSsquareNat : (m : ℝ) ^ 2 ≤ Real.log (messageLength m (m ^ m)) := by
    nlinarith [hprod, hlow, hquad]
  have hSsquare : (m : ℝ) ^ (2 : ℝ) ≤ Real.log (messageLength m (m ^ m)) := by
    convert hSsquareNat using 1 <;> norm_num [Real.rpow_natCast]
  have hSc : (m : ℝ) ^ (2 * c) ≤
      (Real.log (messageLength m (m ^ m))) ^ c := by
    calc
      (m : ℝ) ^ (2 * c) = ((m : ℝ) ^ (2 : ℝ)) ^ c :=
        Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)) _ _
      _ ≤ (Real.log (messageLength m (m ^ m))) ^ c :=
        Real.rpow_le_rpow (by positivity) hSsquare (by linarith)
  have hExponent : 1 + 2 * δ = 2 * c := by
    dsimp [δ]
    ring
  calc
    2 * (m : ℝ) * Real.log m + 15 ≤
        (2 / δ + 15) * (m : ℝ) ^ (1 + δ) := hmain
    _ ≤ (m : ℝ) ^ (1 + δ) * (m : ℝ) ^ δ := hpowProduct
    _ = (m : ℝ) ^ (1 + 2 * δ) := hpowSum
    _ = (m : ℝ) ^ (2 * c) := by rw [hExponent]
    _ ≤ (Real.log (messageLength m (m ^ m))) ^ c := hSc

theorem headline_alphabet_bound_scratch (c : ℝ) (hc : 1 / 2 < c) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      (((m ^ m : ℕ) : ℝ) + 1) * Real.log q ≤
        Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) := by
  have hcore := headline_alphabet_core_scratch c hc
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcore, hlogtend.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop 2] with m hcore hlogm hm
  intro q hm2 hqLower hqUpper
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hqUpperR : (q : ℝ) ≤ (16384 : ℝ) * (m : ℝ) ^ m := by
    exact_mod_cast hqUpper
  have hmPow : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ hmR
  have hqOne : (1 : ℝ) < (q : ℝ) := by
    have hbase : (1 : ℝ) < 8192 * (m : ℝ) ^ m := by nlinarith
    exact lt_of_lt_of_le hbase hqLowerR
  have hqpos : 0 < (q : ℝ) := lt_trans (by norm_num) hqOne
  have hlog16384 : Real.log (16384 : ℝ) ≤ 14 := by
    calc
      Real.log (16384 : ℝ) = (14 : ℝ) * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith) (by norm_num)
      _ = 14 := by norm_num
  have hlogq : Real.log (q : ℝ) ≤ 14 + (m : ℝ) * Real.log m := by
    have h := Real.log_le_log hqpos hqUpperR
    have hprod : Real.log ((16384 : ℝ) * (m : ℝ) ^ m) =
        Real.log 16384 + (m : ℝ) * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rw [hprod] at h
    nlinarith [hlog16384]
  have hcast : ((m ^ m : ℕ) : ℝ) = (m : ℝ) ^ m := by
    push_cast
    ring
  have hsmall : ((m ^ m : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) ^ m := by
    rw [hcast]
    nlinarith
  have hlogFirst : Real.log (((m ^ m : ℕ) : ℝ) + 1) ≤
      1 + (m : ℝ) * Real.log m := by
    have h := Real.log_le_log (by positivity) hsmall
    have hprod : Real.log (2 * (m : ℝ) ^ m) =
        Real.log 2 + (m : ℝ) * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rw [hprod] at h
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    nlinarith
  have hlogqpos : 0 < Real.log (q : ℝ) := Real.log_pos hqOne
  have hloglogq : Real.log (Real.log (q : ℝ)) ≤ Real.log (q : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hlogqpos
    linarith
  have hLpos : 0 < (((m ^ m : ℕ) : ℝ) + 1) * Real.log q := by positivity
  have hlogL : Real.log ((((m ^ m : ℕ) : ℝ) + 1) * Real.log q) =
      Real.log (((m ^ m : ℕ) : ℝ) + 1) + Real.log (Real.log q) := by
    rw [Real.log_mul (by positivity) hlogqpos.ne']
  have hlogLbound : Real.log ((((m ^ m : ℕ) : ℝ) + 1) * Real.log q) ≤
      15 + 2 * (m : ℝ) * Real.log m := by
    rw [hlogL]
    nlinarith [hlogFirst, hlogq, hloglogq]
  have hlogLfinal : Real.log ((((m ^ m : ℕ) : ℝ) + 1) * Real.log q) ≤
      (Real.log (messageLength m (m ^ m))) ^ c := by
    calc
      Real.log ((((m ^ m : ℕ) : ℝ) + 1) * Real.log q) ≤
          2 * (m : ℝ) * Real.log m + 15 := by
            linarith
      _ ≤ (Real.log (messageLength m (m ^ m))) ^ c := hcore
  exact Real.le_exp_of_log_le hlogLfinal

/- The first-stage finite polynomial union bound at the corrected field scale. -/
theorem headline_firstStageBudget_scratch (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      (q : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
          Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m)) ≤ 1 / 2 := by
  have hgeom := eventually_pow_mul_geom_le_one (60 / γ) 2
    (ρ := (1 / 4096 : ℝ)) (by positivity) (by norm_num)
  have hpow : ∀ᶠ m : ℕ in Filter.atTop,
      30 * Real.log 2 / γ ≤ (8192 : ℝ) ^ m := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 8192 by norm_num)
    exact ht.eventually_ge_atTop _
  filter_upwards [hgeom, hpow, Filter.eventually_ge_atTop 14] with m hgeom hmPow hm14
  intro q hm2 hqLower hqUpper
  have hm1 : 1 ≤ m := by omega
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmRpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1R
  have hlogm_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmRpos
    linarith
  have hmlepow : (m : ℝ) ≤ (m : ℝ) ^ m := by
    calc
      (m : ℝ) = (m : ℝ) ^ 1 := by simp
      _ ≤ (m : ℝ) ^ m := pow_le_pow_right₀ hm1R hm1
  have hmsum : (m : ℝ) + (m : ℝ) ^ m ≤ 2 * (m : ℝ) ^ m := by
    nlinarith
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hqUpperR : (q : ℝ) ≤ 16384 * (m : ℝ) ^ m := by
    exact_mod_cast hqUpper
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : (0 : ℝ) < 8192 * (m : ℝ) ^ m := by positivity
    exact lt_of_lt_of_le this hqLowerR
  have hqone : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hchoose : Nat.choose (m + m ^ m) (m ^ m) ≤ (m + m ^ m) ^ m := by
    calc
      Nat.choose (m + m ^ m) (m ^ m) = Nat.choose (m + m ^ m) m := by
        simpa using (Nat.choose_symm (n := m + m ^ m) (k := m) (by omega))
      _ ≤ (m + m ^ m) ^ m := Nat.choose_le_pow _ _
  have hchooseR :
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) ≤
        ((m : ℝ) + (m : ℝ) ^ m) ^ m := by
    exact_mod_cast hchoose
  have hA :
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) ≤
        (2 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by
    calc
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ)
          ≤ ((m : ℝ) + (m : ℝ) ^ m) ^ m := hchooseR
      _ ≤ (2 * (m : ℝ) ^ m) ^ m :=
        pow_le_pow_left₀ (by positivity) hmsum m
      _ = (2 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by
        rw [mul_pow, ← pow_mul]
  have hlog16384 : Real.log (16384 : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
    calc
      Real.log (16384 : ℝ) = Real.log ((2 : ℝ) ^ 14) := by norm_num
      _ = (14 : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * Real.log (m : ℝ) := by
        gcongr
      _ ≤ (m : ℝ) * Real.log (m : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm14) hlogm0
  have hlogq : Real.log (q : ℝ) ≤ 2 * (m : ℝ) * Real.log (m : ℝ) := by
    calc
      Real.log (q : ℝ) ≤ Real.log (16384 * (m : ℝ) ^ m) :=
        Real.log_le_log hqpos hqUpperR
      _ = Real.log (16384 : ℝ) + (m : ℝ) * Real.log (m : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 2 * (m : ℝ) * Real.log (m : ℝ) := by
        nlinarith [hlog16384]
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
  have hU0 : 0 ≤ (2 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by positivity
  have hlogfactor : 2 * (m : ℝ) * Real.log (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    nlinarith [hlogm_le_m, hmRpos]
  have hAlog :
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ) ≤
        2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) := by
    calc
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ)
          ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right hA hlogq0
      _ ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) *
          (2 * (m : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogq hU0
      _ ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) * (2 * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogfactor hU0
      _ = 2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) := by ring
  have h4096pos : (0 : ℝ) < (4096 : ℝ) ^ m := by positivity
  have hgeom' : (60 / γ) * (m : ℝ) ^ 2 ≤ (4096 : ℝ) ^ m := by
    calc
      (60 / γ) * (m : ℝ) ^ 2 =
          ((60 / γ) * (m : ℝ) ^ 2 * (1 / 4096 : ℝ) ^ m) *
            (4096 : ℝ) ^ m := by
        rw [one_div_pow]
        field_simp
      _ ≤ 1 * (4096 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hgeom (le_of_lt h4096pos)
      _ = (4096 : ℝ) ^ m := by ring
  have hgeom'' : 2 * (m : ℝ) ^ 2 ≤ (γ / 30) * (4096 : ℝ) ^ m := by
    calc
      2 * (m : ℝ) ^ 2 = (γ / 30) * ((60 / γ) * (m : ℝ) ^ 2) := by
        field_simp
        ring
      _ ≤ (γ / 30) * (4096 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hgeom' (by positivity)
  have hbase : 0 ≤ (2 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by positivity
  have hbaseBudget :
      2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) ≤
        (γ / 30) * (4096 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) :=
    mul_le_mul_of_nonneg_right hgeom'' hbase
  have hqPow :
      (8192 : ℝ) ^ m * (m : ℝ) ^ (m * m) ≤ (q : ℝ) ^ m := by
    calc
      (8192 : ℝ) ^ m * (m : ℝ) ^ (m * m) =
          (8192 * (m : ℝ) ^ m) ^ m := by
            rw [mul_pow, ← pow_mul]
      _ ≤ (q : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hqLowerR m
  have h4096two : (4096 : ℝ) ^ m * (2 : ℝ) ^ m = (8192 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  have hbudget :
      2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) ≤
        (γ / 30) * (q : ℝ) ^ m := by
    calc
      2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) ≤
          (γ / 30) * (4096 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) :=
        hbaseBudget
      _ = (γ / 30) * ((4096 : ℝ) ^ m * (2 : ℝ) ^ m *
          (m : ℝ) ^ (m * m)) := by ring
      _ = (γ / 30) * ((8192 : ℝ) ^ m * (m : ℝ) ^ (m * m)) := by
        rw [h4096two]
      _ ≤ (γ / 30) * (q : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hqPow (by positivity)
  have hexponent :
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ) -
          (1 / 15 : ℝ) * γ * (q : ℝ) ^ m ≤
        -Real.log 2 := by
    have hqPow8192 : (8192 : ℝ) ^ m ≤ (q : ℝ) ^ m := by
      have hq8192 : (8192 : ℝ) ≤ (q : ℝ) := by
        have hmPowOne : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ hm1R
        nlinarith [hqLowerR]
      exact pow_le_pow_left₀ (by norm_num) hq8192 m
    have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2le : Real.log 2 ≤ (γ / 30) * (q : ℝ) ^ m := by
      calc
        Real.log 2 = (γ / 30) * (30 * Real.log 2 / γ) := by field_simp
        _ ≤ (γ / 30) * (8192 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hmPow (by positivity)
        _ ≤ (γ / 30) * (q : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hqPow8192 (by positivity)
    nlinarith [hAlog, hbudget, hlog2le]
  have hqpow_exp :
      (q : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) =
        Real.exp ((Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos]
    ring
  have hwhole :
      (q : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
          Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m)) =
        Real.exp ((Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ) -
          (1 / 15 : ℝ) * γ * (q : ℝ) ^ m) := by
    rw [hqpow_exp, ← Real.exp_add]
    congr 1
  rw [hwhole]
  calc
    Real.exp ((Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ) -
        (1 / 15 : ℝ) * γ * (q : ℝ) ^ m) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr hexponent
    _ = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num

theorem headline_fieldSize_parameter_one_scratch :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      (q : ℝ) < Real.exp ((m : ℝ) ^ m) := by
  filter_upwards [Filter.eventually_ge_atTop 14] with m hm14
  intro q hm2 hqLower hqUpper
  have hm1 : 1 ≤ m := by omega
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm14R : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm14
  have hmRpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hqUpperR : (q : ℝ) ≤ 16384 * (m : ℝ) ^ m := by
    exact_mod_cast hqUpper
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : (0 : ℝ) < 8192 * (m : ℝ) ^ m := by positivity
    exact lt_of_lt_of_le this hqLowerR
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1R
  have hlogm_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmRpos
    linarith
  have hlog16384 : Real.log (16384 : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
    calc
      Real.log (16384 : ℝ) = Real.log ((2 : ℝ) ^ 14) := by norm_num
      _ = (14 : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * Real.log (m : ℝ) := by
        gcongr
      _ ≤ (m : ℝ) * Real.log (m : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm14) hlogm0
  have hlogq : Real.log (q : ℝ) ≤ 2 * (m : ℝ) * Real.log (m : ℝ) := by
    calc
      Real.log (q : ℝ) ≤ Real.log (16384 * (m : ℝ) ^ m) :=
        Real.log_le_log hqpos hqUpperR
      _ = Real.log (16384 : ℝ) + (m : ℝ) * Real.log (m : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 2 * (m : ℝ) * Real.log (m : ℝ) := by
        nlinarith [hlog16384]
  have hlogfactor : 2 * (m : ℝ) * Real.log (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    nlinarith [hlogm_le_m, hmRpos]
  have hm3lt : 2 * (m : ℝ) ^ 2 < (m : ℝ) ^ 3 := by
    have hdiff : 0 < (m : ℝ) - 2 := by linarith [hm14R]
    have hmul : 0 < ((m : ℝ) - 2) * (m : ℝ) ^ 2 :=
      mul_pos hdiff (by positivity)
    nlinarith [hmul]
  have hm3le : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ m := by
    exact pow_le_pow_right₀ hm1R (by omega)
  have hlogq_lt : Real.log (q : ℝ) < (m : ℝ) ^ m := by
    nlinarith [hlogq, hlogfactor, hm3lt, hm3le]
  exact Real.lt_exp_of_log_lt hlogq_lt

theorem headline_prime_parameter_one_scratch :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ q : ℕ, Nat.Prime q ∧
        8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
          (q : ℝ) < Real.exp ((m : ℝ) ^ m) := by
  filter_upwards [eventually_fieldSize_parameter_one, Filter.eventually_ge_atTop 2] with m hfield hm2
  have hbase : 0 < 8192 * m ^ m := by positivity
  obtain ⟨q, hqprime, hqLower, hqUpper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (8192 * m ^ m) (Nat.ne_of_gt hbase)
  have hqLower' : 8192 * m ^ m ≤ q := Nat.le_of_lt hqLower
  have hqUpper' : q ≤ 16384 * m ^ m := by
    calc
      q ≤ 2 * (8192 * m ^ m) := hqUpper
      _ = 16384 * m ^ m := by ring
  refine ⟨q, hqprime, hqLower', hqUpper', ?_⟩
  exact hfield q hm2 hqLower' hqUpper'

theorem headline_truncLength_window_bound_scratch {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      truncLength C q m ≤ C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2) := by
  filter_upwards [Filter.eventually_ge_atTop 14] with m hm14
  intro q hmq hqLower hqUpper
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmq
  have hmR14 : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm14
  have hqposN : 0 < q := lt_of_lt_of_le (by positivity) hqLower
  have hq1 : 1 ≤ q := hqposN
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqposN
  have hqR : (q : ℝ) ≤ 16384 * (m : ℝ) ^ m := by
    exact_mod_cast hqUpper
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmR
    linarith
  have hlog16384 : Real.log (16384 : ℝ) ≤ 14 := by
    calc
      Real.log (16384 : ℝ) = (14 : ℝ) * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by norm_num)
      _ = 14 := by norm_num
  have hlogq : Real.log (q : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have h := Real.log_le_log hqpos hqR
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    have hprod : (m : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hlogm (by positivity)
    have hsum : Real.log (16384 : ℝ) + (m : ℝ) * Real.log (m : ℝ)
        ≤ 14 + (m : ℝ) * (m : ℝ) := add_le_add hlog16384 hprod
    have hfinal : 14 + (m : ℝ) * (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      nlinarith [hmR14]
    exact h.trans (hsum.trans hfinal)
  have hpow : (q : ℝ) ^ m ≤ (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by
    calc
      (q : ℝ) ^ m ≤ (16384 * (m : ℝ) ^ m) ^ m :=
        pow_le_pow_left₀ (le_of_lt hqpos) hqR m
      _ = (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by
        rw [mul_pow, ← pow_mul]
  calc
    truncLength C q m = C * ((q : ℝ) ^ m * Real.log q) := by
      rw [truncLength]
      ring
    _ ≤ C * (((16384 : ℝ) ^ m * (m : ℝ) ^ (m * m)) * (2 * (m : ℝ) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      exact mul_le_mul hpow hlogq (by positivity) (by positivity)
    _ = C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2) := by
      rw [pow_add]
      ring

theorem headline_parameterSetting_one_window_scratch (C : ℝ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ,
      2 ≤ m → 8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      truncLength C q m ≤
        Real.exp (C' * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m))))
          * messageLength m (m ^ m) := by
  refine ⟨8, by norm_num, ?_⟩
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogtend.eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log C),
    Filter.eventually_ge_atTop 14,
    truncLength_parameter_one_window_bound hC] with m hL hM hlogC hm14 hbound
  intro q hmq hq1 hq2
  have hm2 : 2 ≤ m := by omega
  have hM0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hL0 : 0 < Real.log m := by linarith
  have hk : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hsq2 : Real.sqrt (Real.log m) * Real.sqrt (Real.log m) = Real.log m :=
    Real.mul_self_sqrt hL0.le
  have hsqge2 : (2 : ℝ) ≤ Real.sqrt (Real.log m) :=
    by nlinarith [Real.sqrt_nonneg (Real.log m)]
  have hn := hbound q hmq hq1 hq2
  have hNpos : (0 : ℝ) < C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2) := by
    positivity
  have hlogN : Real.log (C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2))
      = Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
        + ((m : ℝ) * (m : ℝ) + 2) * Real.log m := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2mul : (m : ℝ) * Real.log 2 ≤ (m : ℝ) := by
    simpa using
      (mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ (m : ℝ) by positivity))
  have hlog16384 : Real.log (16384 : ℝ) ≤ 14 := by
    calc
      Real.log (16384 : ℝ) = (14 : ℝ) * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by norm_num)
      _ = 14 := by norm_num
  have hlog16384mul : (m : ℝ) * Real.log 16384 ≤ 14 * (m : ℝ) := by
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hlog16384 (show (0 : ℝ) ≤ (m : ℝ) by positivity))
  have hL' : (4 : ℝ) ≤ Real.log (m : ℝ) := by exact hL
  have hM' : (8 : ℝ) ≤ (m : ℝ) := by exact hM
  have hML4 : 4 * (m : ℝ) ≤ (m : ℝ) * Real.log m := by
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hL' (show (0 : ℝ) ≤ (m : ℝ) by positivity))
  have hL8 : 8 * Real.log m ≤ (m : ℝ) * Real.log m :=
    mul_le_mul_of_nonneg_right hM' hL0.le
  have hML32 : (32 : ℝ) ≤ (m : ℝ) * Real.log m := by
    calc
      (32 : ℝ) = 8 * 4 := by norm_num
      _ ≤ (m : ℝ) * Real.log m :=
        mul_le_mul hM' hL' (by norm_num) (by positivity)
  have hsurplus : Real.log C + 3 + 14 * (m : ℝ) + 3 * Real.log m
      ≤ 14 * ((m : ℝ) * Real.log m) := by
    nlinarith [hlogC, hML4, hL8, hML32]
  have hSlow := logK_lower hm2
  have hShalf : (m : ℝ) * (m : ℝ) * Real.log m / 2
      ≤ Real.log (messageLength m (m ^ m)) := by
    have h1 : (2 * (m : ℝ) + 1) * Real.log m ≤ ((m : ℝ) * (m : ℝ) / 3) * Real.log m :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL0.le
    have h2 : (2 : ℝ) ≤ (m : ℝ) * (m : ℝ) * Real.log m / 6 := by nlinarith
    nlinarith [hSlow, h1, h2]
  have hSpos : 0 < Real.log (messageLength m (m ^ m)) := by nlinarith
  have hsqrtS : (m : ℝ) * Real.sqrt (Real.log m) / 2
      ≤ Real.sqrt (Real.log (messageLength m (m ^ m))) := by
    rw [show (m : ℝ) * Real.sqrt (Real.log m) / 2
        = Real.sqrt (((m : ℝ) * Real.sqrt (Real.log m) / 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have : ((m : ℝ) * Real.sqrt (Real.log m) / 2) ^ 2
        = (m : ℝ) * (m : ℝ) * Real.log m / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hL0.le]
      ring
    rw [this]
    nlinarith
  have hlogS : 2 * Real.log m ≤ Real.log (Real.log (messageLength m (m ^ m))) := by
    have hsq : (m : ℝ) * (m : ℝ) ≤ Real.log (messageLength m (m ^ m)) := by nlinarith
    have := Real.log_le_log (by positivity) hsq
    rw [show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring, Real.log_pow] at this
    push_cast at this
    linarith
  have hX : 16 * ((m : ℝ) * Real.log m)
      ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
        * Real.log (Real.log (messageLength m (m ^ m))) := by
    have h1 : 8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)
        ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m))) := by linarith
    have hA : (8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)) * (2 * Real.log m)
        ≤ (8 * Real.sqrt (Real.log (messageLength m (m ^ m))))
          * Real.log (Real.log (messageLength m (m ^ m))) :=
      mul_le_mul h1 hlogS (by positivity) (by positivity)
    have hB : 16 * ((m : ℝ) * Real.log m)
        ≤ (8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)) * (2 * Real.log m) := by
      nlinarith [mul_nonneg (mul_nonneg hM0.le hL0.le) (sub_nonneg.mpr hsqge2)]
    linarith [hA, hB]
  have hNstep : Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
        + ((m : ℝ) * (m : ℝ) + 2) * Real.log m
      ≤ Real.log C + 1 + 14 * (m : ℝ) + 2 * Real.log m
        + (m : ℝ) * (m : ℝ) * Real.log m := by
    calc
      Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
          + ((m : ℝ) * (m : ℝ) + 2) * Real.log m
          = Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
              + ((m : ℝ) * (m : ℝ) * Real.log m + 2 * Real.log m) := by ring
      _ ≤ Real.log C + 1 + 14 * (m : ℝ) + 2 * Real.log m
          + (m : ℝ) * (m : ℝ) * Real.log m := by
        linarith only [hlog2, hlog16384mul]
  have hkey : Real.log (C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2))
      ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
          * Real.log (Real.log (messageLength m (m ^ m)))
        + Real.log (messageLength m (m ^ m)) := by
    calc
      Real.log (C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2))
          = Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
              + ((m : ℝ) * (m : ℝ) + 2) * Real.log m := hlogN
      _ ≤ Real.log C + 1 + 14 * (m : ℝ) + 2 * Real.log m
          + (m : ℝ) * (m : ℝ) * Real.log m := hNstep
      _ ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m)))
          + Real.log (messageLength m (m ^ m)) := by
        linarith only [hSlow, hX, hsurplus]
  calc
    truncLength C q m ≤ C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2) := hn
    _ = Real.exp (Real.log (C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2))) :=
      (Real.exp_log hNpos).symm
    _ ≤ Real.exp (8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m)))
          + Real.log (messageLength m (m ^ m))) := Real.exp_le_exp.mpr hkey
    _ = Real.exp (8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m))))
          * messageLength m (m ^ m) := by
      rw [Real.exp_add, Real.exp_log hk]

/- The exact finite tester can be transported to the heterogeneous block-code boundary. -/
example {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d n : ℕ} {R : Fin n → Line F m} {γ : ℝ}
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) (1 / 4096) γ)
    (hn : 0 < n) (hγ : γ ≤ (1 / 4096 : ℝ) / (2 * (n : ℝ))) :
    BlockCode.LocallyTestable (truncBlockCode d R) 2 := by
  exact truncBlockCode_locallyTestable_of_rejectsFar hR hn hγ

/- The prime-field/eventual-line-family composition at the additive-slack boundary. -/
example (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
  ∀ᶠ m : ℕ in Filter.atTop,
      ∃ q : ℕ, ∃ hqprime : Nat.Prime q,
        letI : Fact (Nat.Prime q) := ⟨hqprime⟩
        8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
          (q : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            ∃ R : Fin n → Line (ZMod q) m,
              (truncTester (d := m ^ m) R).RejectsFar
                (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  filter_upwards [eventually_primeField_parameter_one,
    eventually_firstStageBudget_parameter_one γ hγ,
    Filter.eventually_ge_atTop 2] with m hprime hfirst hm2
  obtain ⟨q, hqprime, hqLower, hqUpper, hqSize⟩ := hprime
  letI : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hfield : (8192 : ℝ) * (m ^ m : ℕ) ≤ Fintype.card (ZMod q) := by
    simpa [ZMod.card] using (show (8192 : ℝ) * (m ^ m : ℕ) ≤ q by
      exact_mod_cast hqLower)
  have hfieldSize : (Fintype.card (ZMod q) : ℝ) < Real.exp ((m : ℝ) ^ m) := by
    simpa [ZMod.card] using hqSize
  have hfirst' : (Fintype.card (ZMod q) : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
      Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card (ZMod q) : ℝ) ^ m)) ≤ 1 / 2 := by
    simpa [ZMod.card] using hfirst q hm2 hqLower hqUpper
  obtain ⟨N, hN⟩ := lemma3_1_eventually_in_lineCount (ZMod q) m (m ^ m) γ hγ
    hfield hfieldSize hfirst'
  refine ⟨q, hqprime, hqLower, hqUpper, hqSize, N, ?_⟩
  intro n hnN
  have hbad := hN n hnN
  by_contra hnone
  push_neg at hnone
  have hgoodZero : Probability.eventProb (fun R : Fin n → Line (ZMod q) m =>
      (truncTester (d := m ^ m) R).RejectsFar
        (truncCodewords (d := m ^ m) R) (1 / 4096) γ) = 0 :=
    (Probability.eventProb_eq_zero_iff_forall_not _).2 hnone
  have hbadOne := Probability.eventProb_not_eq_one_sub
    (fun R : Fin n → Line (ZMod q) m =>
      (truncTester (d := m ^ m) R).RejectsFar
        (truncCodewords (d := m ^ m) R) (1 / 4096) γ)
  rw [hgoodZero, sub_zero] at hbadOne
  rw [hbadOne] at hbad
  linarith

/- The paper-scale ceiling selector for the fixed additive-slack boundary. -/
example (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ q : ℕ, ∃ hqprime : Nat.Prime q,
        letI : Fact (Nat.Prime q) := ⟨hqprime⟩
        8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
          (q : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
          ∃ n : ℕ, 0 < n ∧
            truncLength (320 / γ) q m ≤ (n : ℝ) ∧
            (n : ℝ) ≤ truncLength (320 / γ) q m + 1 ∧
            ∃ R : Fin n → Line (ZMod q) m,
              (truncTester (d := m ^ m) R).RejectsFar
                (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  let Q₁ : ℕ := ⌈(135 / γ ^ 2 : ℝ)⌉₊
  let Q₂ : ℕ := ⌈Real.exp (γ / 320)⌉₊
  let Q : ℕ := max Q₁ Q₂
  have hQ₁ : (135 / γ ^ 2 : ℝ) ≤ (Q₁ : ℝ) := by
    dsimp [Q₁]
    exact Nat.le_ceil _
  have hQ₂ : Real.exp (γ / 320) ≤ (Q₂ : ℝ) := by
    dsimp [Q₂]
    exact Nat.le_ceil _
  filter_upwards [eventually_primeField_parameter_one,
    eventually_firstStageBudget_parameter_one γ hγ,
    Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop Q] with
      m hprime hfirst hm2 hmQ
  obtain ⟨q, hqprime, hqLower, hqUpper, hqSize⟩ := hprime
  letI : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt hm2)
  have hmlepow : (m : ℝ) ≤ (m : ℝ) ^ m := by
    calc
      (m : ℝ) = (m : ℝ) ^ 1 := by simp
      _ ≤ (m : ℝ) ^ m := pow_le_pow_right₀ hm1R (by omega)
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hQq : (Q : ℝ) ≤ (q : ℝ) := by
    have hQm : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmQ
    have hscale : (m : ℝ) ^ m ≤ (8192 : ℝ) * (m : ℝ) ^ m := by
      calc
        (m : ℝ) ^ m = 1 * (m : ℝ) ^ m := by ring
        _ ≤ (8192 : ℝ) * (m : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hQm.trans (hmlepow.trans (hscale.trans hqLowerR))
  have hQ₁q : (Q₁ : ℝ) ≤ (q : ℝ) := by
    have hQ₁Q : Q₁ ≤ Q := by
      dsimp [Q]
      exact le_max_left _ _
    have hQqNat : Q ≤ q := by
      exact_mod_cast hQq
    exact_mod_cast (hQ₁Q.trans hQqNat)
  have hQ₂q : (Q₂ : ℝ) ≤ (q : ℝ) := by
    have hQ₂Q : Q₂ ≤ Q := by
      dsimp [Q]
      exact le_max_right _ _
    have hQqNat : Q ≤ q := by
      exact_mod_cast hQq
    exact_mod_cast (hQ₂Q.trans hQqNat)
  have hqLarge : (135 / γ ^ 2 : ℝ) ≤ (q : ℝ) := hQ₁.trans (hQ₁q)
  have hqExp : Real.exp (γ / 320) ≤ (q : ℝ) := hQ₂.trans hQ₂q
  have hqTwo : (2 : ℝ) ≤ (q : ℝ) := by
    have htwo : (2 : ℝ) ≤ 135 / γ ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
      have hγsq : γ ^ 2 ≤ γ := by nlinarith [hγ, hγ1]
      nlinarith [hγsq]
    exact htwo.trans hqLarge
  have hlogq : γ / 320 ≤ Real.log (q : ℝ) := by
    have hmono := Real.log_le_log (Real.exp_pos (γ / 320)) hqExp
    simpa using hmono
  let C : ℝ := 320 / γ
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hCten : (1 : ℝ) ≤ C / 10 := by
    dsimp [C]
    have h : (1 : ℝ) ≤ 32 / γ := by
      apply (le_div_iff₀ hγ).mpr
      nlinarith [hγ1]
    convert h using 1 <;> ring
  have hCLog : (1 : ℝ) ≤ C * Real.log (q : ℝ) := by
    calc
      (1 : ℝ) = C * (γ / 320) := by
        dsimp [C]
        field_simp
      _ ≤ C * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogq hC.le
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hqTwo
  have hqMpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  let n : ℕ := ⌈truncLength C q m⌉₊
  have htruncPos : 0 < truncLength C q m := by
    unfold truncLength
    exact mul_pos (mul_pos hC hqMpos) (by linarith [hlogq])
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.ceil_pos.mpr htruncPos
  have hnLower : truncLength C q m ≤ (n : ℝ) := by
    dsimp [n]
    exact Nat.le_ceil _
  have hnUpper : (n : ℝ) ≤ truncLength C q m + 1 := by
    dsimp [n]
    exact (Nat.ceil_lt_add_one htruncPos.le).le
  let x : ℝ := (n : ℝ) / (q : ℝ) ^ m
  have hxLower : C * Real.log (q : ℝ) ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hqMpos).mpr
    calc
      C * Real.log (q : ℝ) * (q : ℝ) ^ m = truncLength C q m := by
        unfold truncLength
        ring
      _ ≤ (n : ℝ) := hnLower
  have hxOne : (1 : ℝ) ≤ x := hCLog.trans hxLower
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hxOne
  have hscaled : Real.log (q : ℝ) ≤ x / 10 := by
    have hCLogTen : Real.log (q : ℝ) ≤ (C / 10) * Real.log (q : ℝ) :=
      by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hCten (le_of_lt (by linarith [hlogq])))
    have hxscaled : (C / 10) * Real.log (q : ℝ) ≤ x / 10 := by
      nlinarith [hxLower]
    exact hCLogTen.trans hxscaled
  have hexpNeg : Real.exp (-x / 10) ≤ (q : ℝ)⁻¹ := by
    have harg : -x / 10 ≤ -Real.log (q : ℝ) := by linarith
    calc
      Real.exp (-x / 10) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr harg
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
  have hinvQ : (q : ℝ)⁻¹ ≤ γ ^ 2 / 135 := by
    calc
      (q : ℝ)⁻¹ = 1 / (q : ℝ) := by simp [one_div]
      _ ≤ 1 / (135 / γ ^ 2) :=
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 135 / γ ^ 2) hqLarge
      _ = γ ^ 2 / 135 := by field_simp
  have hincidence :
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
          ((γ / 10) * x) ≤ γ / 3 := by
    have hratio : (2 * x + 5 / 2) / x ≤ (9 / 2 : ℝ) := by
      apply (div_le_iff₀ hxpos).mpr
      nlinarith [hxOne]
    have hrewrite :
        ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := by
      field_simp [hγ.ne', hxpos.ne'] <;> ring
    calc
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := hrewrite
      _ ≤ (10 / γ) * (9 / 2) * Real.exp (-x / 10) := by
        gcongr
      _ = (45 / γ) * Real.exp (-x / 10) := by ring
      _ ≤ (45 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (45 / γ) * (q : ℝ)⁻¹ ≤ (45 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ = γ / 3 := by field_simp; ring
  have huncovered :
      (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
          (γ / 10) ≤ γ / 3 := by
    have hrewrite :
        (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
            (γ / 10) = (20 / γ) * Real.exp (-x / 10) := by
      dsimp [x]
      field_simp [hγ.ne', hqMpos.ne'] <;> ring
    calc
      (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
            (γ / 10) = (20 / γ) * Real.exp (-x / 10) := hrewrite
      _ ≤ (20 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (20 / γ) * (q : ℝ)⁻¹ ≤ (20 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ ≤ γ / 3 := by
            have hcoef : (20 : ℝ) / 135 ≤ 1 / 3 := by norm_num
            calc
              (20 / γ) * (γ ^ 2 / 135) = (20 / 135) * γ := by
                field_simp [hγ.ne']
              _ ≤ (1 / 3) * γ := mul_le_mul_of_nonneg_right hcoef hγ.le
              _ = γ / 3 := by ring
  have hsampled :
      (q : ℝ) ^ (q ^ m) * Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) ≤ γ / 3 := by
    have hqpowExp : (q : ℝ) ^ (q ^ m) =
        Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos]
      congr 1
      ring
    have hnSample : (q ^ m : ℕ) * Real.log (q : ℝ) ≤
        (1 / 160 : ℝ) * γ * (n : ℝ) - Real.log (q : ℝ) := by
      have hqmOne : (1 : ℝ) ≤ (q : ℝ) ^ m := by
        have hqOne : (1 : ℝ) ≤ (q : ℝ) := by linarith [hqTwo]
        exact (one_le_pow₀ hqOne : (1 : ℝ) ≤ (q : ℝ) ^ m)
      have hqmlog : Real.log (q : ℝ) ≤ (q ^ m : ℕ) * Real.log (q : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        have hlogqNonneg : 0 ≤ Real.log (q : ℝ) := by
          linarith [hlogq, hγ]
        have hqlog := mul_le_mul_of_nonneg_right hqmOne hlogqNonneg
        simpa only [one_mul, hcast] using hqlog
      have hnC : C * (q : ℝ) ^ m * Real.log (q : ℝ) ≤ (n : ℝ) := by
        simpa [truncLength] using hnLower
      have hgammaC : (2 : ℝ) = (1 / 160 : ℝ) * γ * C := by
        dsimp [C]
        field_simp
        norm_num
      have hmain : (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        calc
          (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) =
              (1 / 160 : ℝ) * γ * (C * (q : ℝ) ^ m * Real.log (q : ℝ)) := by
                rw [hgammaC]
                ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hnC (by positivity)
      have hmain' : (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        calc
          (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) =
              (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) := by
                rw [hcast]
                ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) := hmain
      have hsum : (q ^ m : ℕ) * Real.log (q : ℝ) + Real.log (q : ℝ) ≤
          2 * ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
        nlinarith [hqmlog]
      have hsum' := hsum.trans hmain'
      linarith
    rw [hqpowExp, ← Real.exp_add]
    have hwhole :
        (q ^ m : ℕ) * Real.log (q : ℝ) -
            (1 / 160 : ℝ) * γ * (n : ℝ) ≤ -Real.log (q : ℝ) := by
      linarith
    calc
      Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ) -
          (1 / 160 : ℝ) * γ * (n : ℝ)) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr hwhole
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
      _ ≤ γ ^ 2 / 135 := hinvQ
      _ ≤ γ / 3 := by nlinarith [hγ]
  have hfield : (8192 : ℝ) * (m ^ m : ℕ) ≤ Fintype.card (ZMod q) := by
    simpa [ZMod.card] using (show (8192 : ℝ) * (m ^ m : ℕ) ≤ q by
      exact_mod_cast hqLower)
  have hfieldSize : (Fintype.card (ZMod q) : ℝ) < Real.exp ((m : ℝ) ^ m) := by
    simpa [ZMod.card] using hqSize
  have hfirst' : (Fintype.card (ZMod q) : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
      Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card (ZMod q) : ℝ) ^ m)) ≤ 1 / 2 := by
    simpa [ZMod.card] using hfirst q hm2 hqLower hqUpper
  have hbad := lemma3_1_of_tail_budget (F := ZMod q) (m := m) (d := m ^ m) (n := n)
    γ hγ hnpos hfield hfieldSize hfirst'
      (by simpa [ZMod.card, x] using hincidence)
      (by simpa [ZMod.card] using huncovered)
      (by simpa [ZMod.card] using hsampled)
  have hgood : ∃ R : Fin n → Line (ZMod q) m,
      (truncTester (d := m ^ m) R).RejectsFar
        (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
    by_contra hnone
    push_neg at hnone
    have hgoodZero : Probability.eventProb (fun R : Fin n → Line (ZMod q) m =>
        (truncTester (d := m ^ m) R).RejectsFar
          (truncCodewords (d := m ^ m) R) (1 / 4096) γ) = 0 :=
      (Probability.eventProb_eq_zero_iff_forall_not _).2 hnone
    have hbadOne := Probability.eventProb_not_eq_one_sub
      (fun R : Fin n → Line (ZMod q) m =>
        (truncTester (d := m ^ m) R).RejectsFar
          (truncCodewords (d := m ^ m) R) (1 / 4096) γ)
    rw [hgoodZero, sub_zero] at hbadOne
    have hmono :=
      (Probability.eventProb_mono fun _ h =>
        Or.inl h : Probability.eventProb (fun R : Fin n → Line (ZMod q) m =>
            ¬ (truncTester (d := m ^ m) R).RejectsFar
              (truncCodewords (d := m ^ m) R) (1 / 4096) γ) ≤ _).trans hbad
    rw [hbadOne] at hmono
    exact (not_le_of_gt hγ1) hmono
  refine ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, ?_, ?_, hgood⟩
  · simpa [C] using hnLower
  · simpa [C] using hnUpper

/- The paper-scale selector packaged at the heterogeneous block-code boundary. -/
example (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        ∃ q : ℕ, ∃ hqprime : Nat.Prime q,
          letI : Fact (Nat.Prime q) := ⟨hqprime⟩
          8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
            (q : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
            ∃ n : ℕ, 0 < n ∧
              truncLength (320 / γ) q m ≤ (n : ℝ) ∧
              (n : ℝ) ≤ truncLength (320 / γ) q m + 1 ∧
              truncLength (320 / γ) q m ≤
                Real.exp (A * Real.sqrt (Real.log (messageLength m (m ^ m))) *
                  Real.log (Real.log (messageLength m (m ^ m)))) *
                  messageLength m (m ^ m) ∧
              ∃ R : Fin n → Line (ZMod q) m,
                BlockCode.IsBlockLinearCode (truncBlockCode (d := m ^ m) R) ∧
                BlockCode.codewords (truncBlockCode (d := m ^ m) R) =
                  truncCodewords (d := m ^ m) R ∧
                (truncTester (d := m ^ m) R).RejectsFar
                  (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  let C : ℝ := 320 / γ
  have hC : 0 < C := by
    dsimp [C]
    positivity
  obtain ⟨A, hA, hwindow⟩ := parameterSetting_one_window C hC
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_primeField_parameter_one_paperScale_good_truncTester γ hγ hγ1,
    hwindow, Filter.eventually_ge_atTop 2] with m hsel hrate hm2
  obtain ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, hnLower, hnUpper, hgood⟩ := hsel
  letI : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hrate' : truncLength (320 / γ) q m ≤
      Real.exp (A * Real.sqrt (Real.log (messageLength m (m ^ m))) *
        Real.log (Real.log (messageLength m (m ^ m)))) * messageLength m (m ^ m) := by
    simpa [C] using hrate q hm2 hqLower hqUpper
  obtain ⟨R, hR⟩ := hgood
  refine ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, hnLower, hnUpper, hrate', R, ?_, ?_, hR⟩
  · exact truncBlockCode_isBlockLinearCode (d := m ^ m) R
  · exact truncBlockCode_codewords_eq (d := m ^ m) R

/- The corrected headline endpoint: the message scale is the paper's real block-normalized
   parameter, while the tester conclusion remains the additive-slack `RejectsFar` statement. -/
theorem theorem22_part1_blockFamily_asymptotic_scratch (c γ : ℝ)
    (hc : 1 / 2 < c) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ q : ℕ, ∃ hqprime : Nat.Prime q,
        letI : Fact (Nat.Prime q) := ⟨hqprime⟩
        8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
          (q : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
          ∃ n : ℕ, 0 < n ∧
            truncLength (320 / γ) q m ≤ (n : ℝ) ∧
            (n : ℝ) ≤ truncLength (320 / γ) q m + 1 ∧
            truncLength (320 / γ) q m ≤
              Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) *
                messageLength m (m ^ m) ∧
            (((m ^ m : ℕ) : ℝ) + 1) * Real.log q ≤
              Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) ∧
            ∃ R : Fin n → Line (ZMod q) m,
              BlockCode.IsBlockLinearCode (truncBlockCode (d := m ^ m) R) ∧
              BlockCode.codewords (truncBlockCode (d := m ^ m) R) =
                truncCodewords (d := m ^ m) R ∧
              (truncTester (d := m ^ m) R).RejectsFar
                (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  obtain ⟨A, hA, hfamily⟩ :=
    eventually_primeField_parameter_one_paperScale_blockFamily γ hγ hγ1
  have hgrowthBase := headline_subcritical_growth_scratch A c hA hc
  have hgrowth := headline_logK_tendsto_scratch.eventually hgrowthBase
  have halphabet := headline_alphabet_bound_scratch c hc
  filter_upwards [hfamily, hgrowth, halphabet, Filter.eventually_ge_atTop 2] with
      m hfamily hgrowth halphabet hm2
  obtain ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, hnLower, hnUpper, hrate,
    R, hRlin, hRwords, hRfar⟩ := hfamily
  letI : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hKpos : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hrateExp :
      Real.exp (A * Real.sqrt (Real.log (messageLength m (m ^ m))) *
          Real.log (Real.log (messageLength m (m ^ m)))) *
          messageLength m (m ^ m) ≤
        Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) *
          messageLength m (m ^ m) := by
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hgrowth) hKpos.le
  have hrate' := hrate.trans hrateExp
  have halphabet' := halphabet q hm2 hqLower hqUpper
  refine ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, hnLower, hnUpper,
    hrate', halphabet', R, hRlin, hRwords, hRfar⟩

/-! A degree-compatible version of the §3.2 parameter endpoint. -/

theorem messageLength_pred_compare_scratch (m e : ℕ) (hm : 2 ≤ m) (he : 1 < e) :
    messageLength m (m ^ e - 1) ≤ messageLength m (m ^ e) ∧
      messageLength m (m ^ e) ≤ 2 * messageLength m (m ^ e - 1) := by
  let D : ℕ := m ^ e
  have hD : 1 ≤ D := by
    dsimp [D]
    exact one_le_pow₀ (by omega)
  have hchoose := Nat.choose_mul_succ_eq (m + D - 1) m
  have hidx : m + D - 1 + 1 = m + D := by omega
  have hsub : m + D - m = D := by omega
  rw [hidx, hsub] at hchoose
  have hchooseR :
      (Nat.choose (m + D - 1) m : ℝ) * (m + D) =
        (Nat.choose (m + D) m : ℝ) * D := by
    exact_mod_cast hchoose
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (Nat.zero_lt_of_lt hD)
  have hD1pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hsum : m + (D - 1) = m + D - 1 := by omega
  have hDm : D - 1 + 1 = D := by omega
  have hDmR : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast hDm
  have hratio :
      messageLength m D = messageLength m (D - 1) * ((m : ℝ) + D) / (D + 1) := by
    unfold messageLength
    rw [hsum, hDmR]
    field_simp [hDpos.ne', hD1pos.ne']
    nlinarith [hchooseR]
  have hratio_lower : (1 : ℝ) ≤ ((m : ℝ) + D) / (D + 1) := by
    apply (le_div_iff₀ hD1pos).2
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hratio_upper : ((m : ℝ) + D) / (D + 1) ≤ 2 := by
    apply (div_le_iff₀ hD1pos).2
    have hmD : (m : ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast (Nat.le_pow (show 0 < e by omega))
    linarith
  have hleft : messageLength m (D - 1) ≤ messageLength m D := by
    rw [hratio]
    have hM : 0 ≤ messageLength m (D - 1) := (messageLength_pos _ _).le
    have hmul := mul_le_mul_of_nonneg_left hratio_lower hM
    have hmul' : messageLength m (D - 1) ≤
        messageLength m (D - 1) * (((m : ℝ) + D) / (D + 1)) := by
      simpa using hmul
    exact hmul'.trans_eq (by ring)
  have hright : messageLength m D ≤ 2 * messageLength m (D - 1) := by
    rw [hratio]
    have hM : 0 ≤ messageLength m (D - 1) := (messageLength_pos _ _).le
    have hmul := mul_le_mul_of_nonneg_right hratio_upper hM
    calc
      messageLength m (D - 1) * ((m : ℝ) + D) / (D + 1) =
          (((m : ℝ) + D) / (D + 1)) * messageLength m (D - 1) := by ring
      _ ≤ 2 * messageLength m (D - 1) := by exact hmul
  have hpred : m ^ e - 1 = D - 1 := by simp [D]
  have hbase : m ^ e = D := by rfl
  constructor
  · simpa [hbase, hpred] using hleft
  · simpa [hbase, hpred] using hright

end

end PCP.GoldreichSudan
