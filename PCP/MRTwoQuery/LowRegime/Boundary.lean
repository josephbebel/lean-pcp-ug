import PCP.MRTwoQuery.Statements.Core
import PCP.MRTwoQuery.Section9.BinaryDomain
import PCP.MRTwoQuery.LowRegime.BandAssembly
import PCP.Polynomial.AffineSubstitution

/-!
# Affine projection graphs and parameter bounds for low-error PCPs
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK

/--
If `max card 2 ≤ (1 / ε + 2)^p`, then `log card ≤ p * errorLogScale ε` (with `logNatSize`
stabilized at `2`). Applied to the `B`-side alphabet `F` of the manifold-vs-point construction,
once the field is chosen with `max |F| 2 ≤ (1 / ε + 2)^p`.
-/
theorem theorem5LowRegime_logNatSize_le_errorLogScale_of_max_card_le_rpow
    {ε p : ℝ} {card : ℕ} (hε : 0 < ε)
    (hcard : (((Nat.max card 2 : ℕ) : ℝ)) ≤
      Real.rpow (PCP.inverseErrorScale ε + 2) p) :
    PCP.logNatSize card ≤ p * errorLogScale ε := by
  have hbase_pos : 0 < PCP.inverseErrorScale ε + 2 := by
    unfold PCP.inverseErrorScale
    positivity
  have hleft_pos : 0 < (((Nat.max card 2 : ℕ) : ℝ)) := by
    positivity
  unfold PCP.logNatSize errorLogScale
  calc
    Real.log (((Nat.max card 2 : ℕ) : ℝ))
        ≤ Real.log (Real.rpow (PCP.inverseErrorScale ε + 2) p) :=
          Real.log_le_log hleft_pos hcard
    _ = p * Real.log (PCP.inverseErrorScale ε + 2) :=
          Real.log_rpow hbase_pos p

/--
The same bound for `2 ≤ card`: `card ≤ (1 / ε + 2)^p` gives `log card ≤ p * errorLogScale ε`.
This is the form for the `B`-side alphabet `Σ_B = F` of the manifold-vs-point construction.
-/
theorem theorem5LowRegime_logNatSize_le_errorLogScale_of_card_le_rpow
    {ε p : ℝ} {card : ℕ} (hε : 0 < ε) (hcard_two : 2 ≤ card)
    (hcard : (card : ℝ) ≤ Real.rpow (PCP.inverseErrorScale ε + 2) p) :
    PCP.logNatSize card ≤ p * errorLogScale ε := by
  refine theorem5LowRegime_logNatSize_le_errorLogScale_of_max_card_le_rpow
    (ε := ε) (p := p) (card := card) hε ?_
  have hmax : card.max 2 = card := Nat.max_eq_left hcard_two
  simpa [hmax] using hcard

/--
For `0 < ε < 1`, `errorLogScale ε ≤ 3 / ε`. Used in the `A`-side alphabet bound: a number of
coefficients polynomial in `1 / ε`, times `log |F|`, is still polynomial in `1 / ε`.
-/
theorem theorem5LowRegime_errorLogScale_le_three_inverseErrorScale
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    errorLogScale ε ≤ 3 * PCP.inverseErrorScale ε := by
  set x : ℝ := PCP.inverseErrorScale ε with hx
  have hx_pos : 0 < x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    positivity
  have hx_ge_one : 1 ≤ x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    rw [le_div_iff₀ hε0]
    linarith
  have hlog : Real.log (x + 2) ≤ x + 2 := Real.log_le_self (by linarith)
  have hbase : x + 2 ≤ 3 * x := by nlinarith
  calc
    errorLogScale ε = Real.log (x + 2) := by rw [hx]; rfl
    _ ≤ x + 2 := hlog
    _ ≤ 3 * x := hbase
    _ = 3 * PCP.inverseErrorScale ε := by rw [hx]

/--
The floor condition `ε ≤ 1 / (log n)^β` (with `n ≥ 2`, `β > 0`) implies
`log n ≤ (1 / ε)^(1 / β)`. Used to show that the Reed–Muller degree of the Section 3.3
construction is polynomial in `1 / ε`.
-/
theorem theorem5LowRegime_log_le_inverseError_rpow_of_floor
    {ε β : ℝ} {n : ℕ} (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hβ0 : 0 < β)
    (hfloor : ε ≤ 1 / Real.rpow (Real.log n) β) :
    Real.log n ≤ Real.rpow (PCP.inverseErrorScale ε) (1 / β) := by
  have hlogn_pos : (0 : ℝ) < Real.log n := by
    apply Real.log_pos
    exact_mod_cast hn2
  have hpow_pos : (0 : ℝ) < Real.rpow (Real.log n) β :=
    Real.rpow_pos_of_pos hlogn_pos β
  have hpow_le_inv : Real.rpow (Real.log n) β ≤ PCP.inverseErrorScale ε := by
    have hmul : ε * Real.rpow (Real.log n) β ≤ 1 := (le_div_iff₀ hpow_pos).mp hfloor
    unfold PCP.inverseErrorScale
    rw [le_div_iff₀ hε0]
    simpa [mul_comm] using hmul
  have hexp_nonneg : 0 ≤ 1 / β := by positivity
  have hraise :
      Real.rpow (Real.rpow (Real.log n) β) (1 / β) ≤
        Real.rpow (PCP.inverseErrorScale ε) (1 / β) :=
    Real.rpow_le_rpow hpow_pos.le hpow_le_inv hexp_nonneg
  have hleft : Real.rpow (Real.rpow (Real.log n) β) (1 / β) = Real.log n := by
    calc
      Real.rpow (Real.rpow (Real.log n) β) (1 / β)
          = Real.rpow (Real.log n) (β * (1 / β)) := by
            exact (Real.rpow_mul hlogn_pos.le β (1 / β)).symm
      _ = Real.log n := by
        have hβne : β ≠ 0 := ne_of_gt hβ0
        field_simp [hβne]
        exact Real.rpow_one (Real.log n)
  rw [← hleft]
  exact hraise

/--
For `0 < ε < 1` there is a prime `p ≥ 2` with `max p 2 ≤ (1 / ε + 2)^3` and
`log p ≤ 3 * errorLogScale ε` (by Bertrand's postulate). So the field `ZMod p` is an alphabet of
`O(log(1 / ε))` bits, as the `B` side of the Section 3.3 construction requires.
-/
theorem theorem5LowRegime_exists_prime_with_alphabet_envelope
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ p ∧
      (((Nat.max p 2 : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) ∧
      PCP.logNatSize p ≤ 3 * errorLogScale ε := by
  set x : ℝ := PCP.inverseErrorScale ε + 2 with hx
  let M : ℕ := ⌈x⌉₊
  have hx_pos : 0 < x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    positivity
  have hx_gt_three : 3 < x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    have hdiv_gt : 1 < (1 : ℝ) / ε := by
      rw [one_lt_div₀ hε0]
      exact hε1
    linarith
  have hM_ne : M ≠ 0 := by
    have hM_pos : 0 < M := Nat.ceil_pos.mpr hx_pos
    exact ne_of_gt hM_pos
  obtain ⟨p, hp_prime, _hp_gt, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul M hM_ne
  have hp_two : 2 ≤ p := hp_prime.two_le
  have hp_le_real : (p : ℝ) ≤ 2 * (M : ℝ) := by
    exact_mod_cast hp_le
  have hM_le : (M : ℝ) ≤ x + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (le_of_lt hx_pos))
  have hp_le_x : (p : ℝ) ≤ 2 * (x + 1) := by
    nlinarith
  have hx_cube_bound : 2 * (x + 1) ≤ Real.rpow x (3 : ℝ) := by
    have hx_ge_two : 2 ≤ x := by linarith
    have hlinear : 2 * (x + 1) ≤ 3 * x := by nlinarith
    have hsquare : 3 ≤ x * x := by nlinarith
    have hcube : 3 * x ≤ x * x * x := by nlinarith
    calc
      2 * (x + 1) ≤ 3 * x := hlinear
      _ ≤ x * x * x := hcube
      _ = x ^ (3 : ℕ) := by
        ring
      _ = Real.rpow x (3 : ℝ) := (Real.rpow_natCast x 3).symm
  have hcard : (((Nat.max p 2 : ℕ) : ℝ)) ≤
      Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) := by
    have hmax : Nat.max p 2 = p := Nat.max_eq_left hp_two
    rw [hmax, ← hx]
    exact le_trans hp_le_x hx_cube_bound
  refine ⟨p, hp_prime, hp_two, hcard, ?_⟩
  exact theorem5LowRegime_logNatSize_le_errorLogScale_of_max_card_le_rpow
    (ε := ε) (p := (3 : ℝ)) (card := p) hε0 hcard

/--
For `p ≥ 2` and `n ≥ 1` there is a dimension `m` with `n ≤ p^m ≤ p * n` (the least `m` with
`n ≤ p^m`). So a proof of length `n` embeds into `F^m` with `|F|^m` at most `|F|` times `n`.
-/
theorem theorem5LowRegime_exists_gridDimension (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∃ m : ℕ, n ≤ p ^ m ∧ p ^ m ≤ p * n := by
  let m := Nat.clog p n
  have hp_lt : 1 < p := by omega
  refine ⟨m, Nat.le_pow_clog hp_lt n, ?_⟩
  exact pow_clog_le_mul_self hp_lt hn

/--
If `p^m ≤ p * n` (with `p ≥ 2`, `n ≥ 1`), then `m ≤ 1 + log n / log p`: for a fixed field size
the Reed–Muller dimension grows like `log n`.
-/
theorem theorem5LowRegime_gridDimension_le_one_add_log_div_log
    {p m n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (hgrid : p ^ m ≤ p * n) :
    (m : ℝ) ≤ 1 + Real.log n / Real.log p := by
  have hp_pos_nat : 0 < p := by omega
  have hn_pos_nat : 0 < n := by omega
  have hpR_pos : (0 : ℝ) < p := by exact_mod_cast hp_pos_nat
  have hnR_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hpowR_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hp_pos_nat m
  have hgridR : ((p ^ m : ℕ) : ℝ) ≤ ((p * n : ℕ) : ℝ) := by
    exact_mod_cast hgrid
  have hlog_le :
      Real.log ((p ^ m : ℕ) : ℝ) ≤ Real.log ((p * n : ℕ) : ℝ) :=
    Real.log_le_log hpowR_pos hgridR
  have hlog_pow : Real.log ((p ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log p := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlog_mul : Real.log ((p * n : ℕ) : ℝ) = Real.log p + Real.log n := by
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hpR_pos) (ne_of_gt hnR_pos)]
  have hm_log : (m : ℝ) * Real.log p ≤ Real.log p + Real.log n := by
    rw [hlog_pow, hlog_mul] at hlog_le
    exact hlog_le
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  calc
    (m : ℝ) = ((m : ℝ) * Real.log p) / Real.log p := by
      field_simp [ne_of_gt hlogp_pos]
    _ ≤ (Real.log p + Real.log n) / Real.log p :=
      div_le_div_of_nonneg_right hm_log hlogp_pos.le
    _ = 1 + Real.log n / Real.log p := by
      field_simp [ne_of_gt hlogp_pos]

/--
From the field bound `max p 2 ≤ (1/ε+2)^3`, the grid bound `p^m ≤ p*n`, and the floor
`ε ≤ 1/(log n)^β`, the grid interpolation degree satisfies
`m*(p-1) ≤ 3 * (1/ε + 2)^(3 + 1/β)`, a polynomial in `1/ε`.
-/
theorem theorem5LowRegime_gridDegree_le_three_mul_errorBase
    {ε β : ℝ} {p m n : ℕ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β)
    (hp : 2 ≤ p)
    (hp_card :
      (((Nat.max p 2 : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ))
    (hgrid : p ^ m ≤ p * n)
    (hfloor : ε ≤ 1 / Real.rpow (Real.log n) β) :
    (((m * (p - 1) : ℕ) : ℝ)) ≤
      3 * Real.rpow (PCP.inverseErrorScale ε + 2) (3 + 1 / β) := by
  set x : ℝ := PCP.inverseErrorScale ε with hx
  set base : ℝ := x + 2 with hbase
  set a : ℝ := 1 / β with ha
  have hx_pos : 0 < x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    positivity
  have hx_ge_one : 1 ≤ x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    rw [le_div_iff₀ hε0]
    linarith
  have hbase_pos : 0 < base := by
    rw [hbase]
    linarith
  have hbase_ge_x : x ≤ base := by
    rw [hbase]
    linarith
  have ha_nonneg : 0 ≤ a := by
    rw [ha]
    positivity
  have hy_ge_one : 1 ≤ Real.rpow x a := by
    calc
      (1 : ℝ) = Real.rpow x (0 : ℝ) := (Real.rpow_zero x).symm
      _ ≤ Real.rpow x a := Real.rpow_le_rpow_of_exponent_le hx_ge_one ha_nonneg
  have hlog_bound :
      Real.log n ≤ Real.rpow x a := by
    rw [hx, ha]
    exact theorem5LowRegime_log_le_inverseError_rpow_of_floor hn2 hε0 hβ0 hfloor
  have hdim :
      (m : ℝ) ≤ 1 + Real.log n / Real.log p :=
    theorem5LowRegime_gridDimension_le_one_add_log_div_log hp (by omega) hgrid
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_ge_log2 : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have hinv_logp_le_inv_log2 : 1 / Real.log p ≤ 1 / Real.log 2 :=
    one_div_le_one_div_of_le hlog2_pos hlogp_ge_log2
  have hlogn_nonneg : 0 ≤ Real.log n := by
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hdim_log2 : (m : ℝ) ≤ 1 + Real.log n / Real.log 2 := by
    have hdiv_le : Real.log n / Real.log p ≤ Real.log n / Real.log 2 := by
      calc
        Real.log n / Real.log p = Real.log n * (1 / Real.log p) := by ring_nf
        _ ≤ Real.log n * (1 / Real.log 2) :=
          mul_le_mul_of_nonneg_left hinv_logp_le_inv_log2 hlogn_nonneg
        _ = Real.log n / Real.log 2 := by ring_nf
    linarith
  have hinv_log2_le_two : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith [Real.log_two_gt_d9]
  have hlog_div_le : Real.log n / Real.log 2 ≤ 2 * Real.rpow x a := by
    have hstep : Real.log n / Real.log 2 ≤ Real.rpow x a / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_bound hlog2_pos.le
    calc
      Real.log n / Real.log 2 ≤ Real.rpow x a / Real.log 2 := hstep
      _ = Real.rpow x a * (1 / Real.log 2) := by ring_nf
      _ ≤ Real.rpow x a * 2 :=
        mul_le_mul_of_nonneg_left hinv_log2_le_two (Real.rpow_nonneg hx_pos.le _)
      _ = 2 * Real.rpow x a := by ring_nf
  have hm_le_x : (m : ℝ) ≤ 3 * Real.rpow x a := by
    linarith
  have hy_le_base : Real.rpow x a ≤ Real.rpow base a :=
    Real.rpow_le_rpow hx_pos.le hbase_ge_x ha_nonneg
  have hm_le_base : (m : ℝ) ≤ 3 * Real.rpow base a := by
    calc
      (m : ℝ) ≤ 3 * Real.rpow x a := hm_le_x
      _ ≤ 3 * Real.rpow base a :=
        mul_le_mul_of_nonneg_left hy_le_base (by norm_num)
  have hp_le_base : (p : ℝ) ≤ Real.rpow base (3 : ℝ) := by
    have hp_le_max : (p : ℝ) ≤ (((Nat.max p 2 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.le_max_left p 2
    rw [hbase, hx]
    exact le_trans hp_le_max hp_card
  have hdeg_to_mp : (((m * (p - 1) : ℕ) : ℝ)) ≤ (m : ℝ) * (p : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left m (Nat.sub_le p 1)
  have hprod :
      (m : ℝ) * (p : ℝ) ≤
        (3 * Real.rpow base a) * Real.rpow base (3 : ℝ) :=
    mul_le_mul hm_le_base hp_le_base (Nat.cast_nonneg p)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hbase_pos.le _))
  have hsplit :
      (3 * Real.rpow base a) * Real.rpow base (3 : ℝ) =
        3 * Real.rpow base (3 + a) := by
    calc
      (3 * Real.rpow base a) * Real.rpow base (3 : ℝ)
          = 3 * (Real.rpow base a * Real.rpow base (3 : ℝ)) := by ring_nf
      _ = 3 * Real.rpow base (a + 3) := by
        exact congrArg (fun t => 3 * t) (Real.rpow_add hbase_pos a 3).symm
      _ = 3 * Real.rpow base (3 + a) := by
        congr 1
        ring_nf
  calc
    (((m * (p - 1) : ℕ) : ℝ)) ≤ (m : ℝ) * (p : ℝ) := hdeg_to_mp
    _ ≤ (3 * Real.rpow base a) * Real.rpow base (3 : ℝ) := hprod
    _ = 3 * Real.rpow base (3 + a) := hsplit
    _ = 3 * Real.rpow (PCP.inverseErrorScale ε + 2) (3 + 1 / β) := by
      rw [hbase, hx, ha]

/--
Under the same hypotheses, `4 + m*(p-1) ≤ (1/ε + 2)^(5 + 1/β)`. The Section 3.3 manifold labels
are four-variate polynomials, and this bounds `w + degree` for `w = 4`.
-/
theorem theorem5LowRegime_four_add_gridDegree_le_errorBase
    {ε β : ℝ} {p m n : ℕ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β)
    (hp : 2 ≤ p)
    (hp_card :
      (((Nat.max p 2 : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ))
    (hgrid : p ^ m ≤ p * n)
    (hfloor : ε ≤ 1 / Real.rpow (Real.log n) β) :
    (((4 + m * (p - 1) : ℕ) : ℝ)) ≤
      Real.rpow (PCP.inverseErrorScale ε + 2) (5 + 1 / β) := by
  set x : ℝ := PCP.inverseErrorScale ε with hx
  set base : ℝ := x + 2 with hbase
  set a : ℝ := 1 / β with ha
  have hx_ge_one : 1 ≤ x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    rw [le_div_iff₀ hε0]
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hbase_pos : 0 < base := by
    rw [hbase]
    linarith
  have hbase_ge_two : 2 ≤ base := by
    rw [hbase]
    linarith
  have hbase_ge_one : 1 ≤ base := by linarith
  have ha_nonneg : 0 ≤ a := by
    rw [ha]
    positivity
  have hB_ge_one : 1 ≤ Real.rpow base (3 + a) := by
    calc
      (1 : ℝ) = Real.rpow base (0 : ℝ) := (Real.rpow_zero base).symm
      _ ≤ Real.rpow base (3 + a) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge_one (by linarith)
  have hB_nonneg : 0 ≤ Real.rpow base (3 + a) :=
    Real.rpow_nonneg hbase_pos.le _
  have hdeg :
      (((m * (p - 1) : ℕ) : ℝ)) ≤ 3 * Real.rpow base (3 + a) := by
    rw [hbase, hx, ha]
    exact theorem5LowRegime_gridDegree_le_three_mul_errorBase
      hn2 hε0 hε1 hβ0 hp hp_card hgrid hfloor
  have hfour :
      (((4 + m * (p - 1) : ℕ) : ℝ)) ≤ 4 + 3 * Real.rpow base (3 + a) := by
    calc
      (((4 + m * (p - 1) : ℕ) : ℝ))
          = 4 + (((m * (p - 1) : ℕ) : ℝ)) := by norm_num
      _ ≤ 4 + 3 * Real.rpow base (3 + a) := by linarith
  have hto_sevenB : 4 + 3 * Real.rpow base (3 + a) ≤
      7 * Real.rpow base (3 + a) := by
    nlinarith [hB_ge_one]
  have hbase_sq_ge_seven : (7 : ℝ) ≤ Real.rpow base (2 : ℝ) := by
    rw [show Real.rpow base (2 : ℝ) = base ^ (2 : ℕ) from Real.rpow_natCast base 2]
    nlinarith
  have hsevenB_le :
      7 * Real.rpow base (3 + a) ≤
        Real.rpow base (3 + a) * Real.rpow base (2 : ℝ) := by
    calc
      7 * Real.rpow base (3 + a) ≤
          Real.rpow base (2 : ℝ) * Real.rpow base (3 + a) :=
        mul_le_mul_of_nonneg_right hbase_sq_ge_seven hB_nonneg
      _ = Real.rpow base (3 + a) * Real.rpow base (2 : ℝ) := by ring
  have hsplit :
      Real.rpow base (3 + a) * Real.rpow base (2 : ℝ) =
        Real.rpow base (5 + a) := by
    calc
      Real.rpow base (3 + a) * Real.rpow base (2 : ℝ)
          = Real.rpow base ((3 + a) + 2) := (Real.rpow_add hbase_pos (3 + a) 2).symm
      _ = Real.rpow base (5 + a) := by
        congr 1
        ring
  calc
    (((4 + m * (p - 1) : ℕ) : ℝ)) ≤
        4 + 3 * Real.rpow base (3 + a) := hfour
    _ ≤ 7 * Real.rpow base (3 + a) := hto_sevenB
    _ ≤ Real.rpow base (3 + a) * Real.rpow base (2 : ℝ) := hsevenB_le
    _ = Real.rpow base (5 + a) := hsplit
    _ = Real.rpow (PCP.inverseErrorScale ε + 2) (5 + 1 / β) := by
      rw [hbase, hx, ha]

/--
For `p ≥ 2` and `n ≥ 1` there are a dimension `m` and an injection of the `n` proof positions
into `(ZMod p)^m` with `n ≤ p^m ≤ p * n`. This refines `theorem5LowRegime_exists_gridDimension`
to the placement needed by the low-degree extension.
-/
theorem theorem5LowRegime_exists_gridEmbedding (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∃ m : ℕ, ∃ pointOf : Fin n → (Fin m → ZMod p),
      Function.Injective pointOf ∧ n ≤ p ^ m ∧ p ^ m ≤ p * n := by
  obtain ⟨m, hlow, hhigh⟩ := theorem5LowRegime_exists_gridDimension p n hp hn
  have hpNZ : NeZero p := ⟨by omega⟩
  let : NeZero p := hpNZ
  have hcard : Fintype.card (Fin m → ZMod p) = p ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hleCard : n ≤ Fintype.card (Fin m → ZMod p) := by
    rw [hcard]
    exact hlow
  let pointOf : Fin n → (Fin m → ZMod p) :=
    fun i => (Fintype.equivFin (Fin m → ZMod p)).symm (Fin.castLE hleCard i)
  refine ⟨m, pointOf, ?_, hlow, hhigh⟩
  intro i j hij
  have hcast :
      Fin.castLE hleCard i = Fin.castLE hleCard j :=
    (Fintype.equivFin (Fin m → ZMod p)).symm.injective hij
  exact Fin.castLE_injective hleCard hcast

/--
If `max p 2 ≤ (1/ε + 2)^3` and `p^m ≤ p * n`, then the grid has size `p^m ≤ n * (1 / ε + 2)^3`.
-/
theorem theorem5LowRegime_gridCard_le_input_mul_errorPoly
    {ε : ℝ} {p m n : ℕ}
    (hp_card :
      (((Nat.max p 2 : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ))
    (hgrid : p ^ m ≤ p * n) :
    ((p ^ m : ℕ) : ℝ) ≤
      (n : ℝ) * Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) := by
  have hp_le :
      (p : ℝ) ≤ Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) := by
    exact le_trans (by exact_mod_cast Nat.le_max_left p 2) hp_card
  have hgridR : ((p ^ m : ℕ) : ℝ) ≤ ((p * n : ℕ) : ℝ) := by
    exact_mod_cast hgrid
  calc
    ((p ^ m : ℕ) : ℝ) ≤ ((p * n : ℕ) : ℝ) := hgridR
    _ = (p : ℝ) * (n : ℝ) := by norm_num
    _ ≤ Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hp_le (Nat.cast_nonneg n)
    _ = (n : ℝ) * Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) := by ring

/--
Over a prime field `ZMod p` and for `n ≥ 1` there is a dimension `m` with `p^m ≤ p * n` and
`RMInterpolationData` for degree `m * (p - 1)`, the interpolation data of the Reed–Muller/Hadamard
domain of §9.6: every value vector on the `n` embedded proof positions has a multivariate
polynomial extension of degree `m * (|F| - 1)`.
-/
theorem theorem5LowRegime_exists_rmInterpolationData
    (p n : ℕ) [Fact (Nat.Prime p)] (hn : 1 ≤ n) :
    ∃ m : ℕ,
      ∃ _ :
          ConcreteInnerRMHad.RMInterpolationData (ZMod p) (m * (p - 1)) m n,
        n ≤ p ^ m ∧ p ^ m ≤ p * n := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  let : NeZero p := ⟨Nat.ne_of_gt hp_prime.pos⟩
  obtain ⟨m, points, hpoints_inj, hlow, hhigh⟩ :=
    theorem5LowRegime_exists_gridEmbedding p n hp_prime.two_le hn
  refine ⟨m, ?_, hlow, hhigh⟩
  simpa [Finset.card_univ, ZMod.card] using
    (ConcreteInnerRMHad.rmInterpolationDataOfGrid
      (F := ZMod p) (H := (Finset.univ : Finset (ZMod p))) (m := m)
      (n := n) points (by intro j i; simp) hpoints_inj)

/--
The `A`-side alphabet of the Section 3.3 construction assigns one field coefficient to each
monomial in `w` variables of bounded degree (`w = 4`). Its logarithmic size is at most the number
of such monomials times `log |F|`; this is the form of the `leftAlphabet` bound of Theorem 10.
-/
theorem theorem5LowRegime_logCoeffAlphabet_le_monomials_mul_logField
    (w degree : ℕ)
    [DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex w degree)]
    (F : Type*) [Fintype F] (hF_two : 2 ≤ Fintype.card F) :
    PCP.logNatSize
        (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree → F))
      ≤ (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree) : ℝ) *
        PCP.logNatSize (Fintype.card F) := by
  let ι := RMHadTransportAlgebra.boundedMonomialIndex w degree
  let q := Fintype.card F
  let M := Fintype.card ι
  have hM_pos : 0 < M := by
    dsimp [M, ι]
    rw [RMHadTransportAlgebra.boundedMonomialIndex_card]
    exact Nat.choose_pos (by omega : w ≤ w + degree)
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hq_one : 1 ≤ q := by omega
  have hq_pow_two : 2 ≤ q ^ M :=
    hF_two.trans (le_self_pow hq_one hM_ne)
  have hfun_card : Fintype.card (ι → F) = q ^ M := by
    dsimp [ι, q, M]
    rw [Fintype.card_fun]
  have hfun_two : 2 ≤ Fintype.card (ι → F) := by
    rw [hfun_card]
    exact hq_pow_two
  have hmax_fun :
      Nat.max (Fintype.card (ι → F)) 2 = Fintype.card (ι → F) :=
    Nat.max_eq_left hfun_two
  have hmax_field : Nat.max (Fintype.card F) 2 = Fintype.card F :=
    Nat.max_eq_left hF_two
  unfold PCP.logNatSize
  rw [hmax_fun, hmax_field, hfun_card, Nat.cast_pow, Real.log_pow]

/--
The number of monomials in `w` variables of degree at most `degree` is at most
`(w + degree)^w` (stars and bars, and `choose ≤ power`). So the manifold-side alphabet size is
polynomial in the degree.
-/
theorem theorem5LowRegime_boundedMonomialCount_le_pow (w degree : ℕ) :
    (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree) : ℝ) ≤
      ((w + degree : ℕ) : ℝ) ^ w := by
  rw [RMHadTransportAlgebra.boundedMonomialIndex_card]
  exact_mod_cast Nat.choose_le_pow (w + degree) w

/--
For `0 < ε < 1` there is a prime `p` with `max p 2 ≤ (1/ε + 2)^3` such that, over `F = ZMod p`,
the point alphabet has logarithmic size at most `3 * errorLogScale ε` and the alphabet of
coefficient tables (one field element per bounded monomial) has logarithmic size at most
`(w + degree)^w * (9 / ε)`. This is the asymmetric alphabet split of Section 3.3 before the
degree of the construction is substituted.
-/
theorem theorem5LowRegime_exists_prime_with_coeffAlphabet_envelope
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (w degree : ℕ)
    [DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex w degree)] :
    ∃ p : ℕ, ∃ hpNZ : NeZero p, Nat.Prime p ∧ 2 ≤ p ∧
      (((Nat.max p 2 : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) ∧
      (let : NeZero p := hpNZ
       PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε) ∧
      (let : NeZero p := hpNZ
       PCP.logNatSize
            (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree → ZMod p))
          ≤ (((w + degree : ℕ) : ℝ) ^ w) *
            (9 * PCP.inverseErrorScale ε)) := by
  obtain ⟨p, hp_prime, hp_two, hp_card, hp_log⟩ :=
    theorem5LowRegime_exists_prime_with_alphabet_envelope hε0 hε1
  have hpNZ : NeZero p := ⟨Nat.ne_of_gt hp_prime.pos⟩
  let : NeZero p := hpNZ
  have hpoint :
      PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε := by
    rw [ZMod.card]
    exact hp_log
  refine ⟨p, hpNZ, hp_prime, hp_two, hp_card, hpoint, ?_⟩
  have hZmod_two : 2 ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact hp_two
  have hcoeff :=
    theorem5LowRegime_logCoeffAlphabet_le_monomials_mul_logField
      w degree (ZMod p) hZmod_two
  have hmonomials := theorem5LowRegime_boundedMonomialCount_le_pow w degree
  have hfield :
      PCP.logNatSize (Fintype.card (ZMod p)) ≤
        9 * PCP.inverseErrorScale ε := by
    calc
      PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε := hpoint
      _ ≤ 3 * (3 * PCP.inverseErrorScale ε) := by
        exact mul_le_mul_of_nonneg_left
          (theorem5LowRegime_errorLogScale_le_three_inverseErrorScale hε0 hε1) (by norm_num)
      _ = 9 * PCP.inverseErrorScale ε := by ring
  have hfield_nonneg : 0 ≤ PCP.logNatSize (Fintype.card (ZMod p)) := by
    unfold PCP.logNatSize
    exact Real.log_nonneg (by
      exact_mod_cast
        (le_trans (by norm_num : 1 ≤ (2 : ℕ))
          (Nat.le_max_right (Fintype.card (ZMod p)) 2)))
  exact le_trans hcoeff
    (mul_le_mul hmonomials hfield hfield_nonneg (by positivity))

/--
Over a fixed `ZMod p` with `p ≥ 2`: if the point alphabet has logarithmic size at most
`3 * errorLogScale ε` and `w + degree ≤ (1 / ε + 2)^r`, then the coefficient-table alphabet has
logarithmic size at most `9 * 3^(r*w+1) * (1/ε)^(r*w+1)`.
-/
theorem theorem5LowRegime_logCoeffAlphabet_le_polyEnvelope_of_degree
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p w degree : ℕ} [NeZero p]
    [DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex w degree)]
    {r : ℝ} (hr_nonneg : 0 ≤ r)
    (hp_two : 2 ≤ p)
    (hpoint :
      PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε)
    (hdegree :
      (((w + degree : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) r) :
    PCP.logNatSize
        (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree → ZMod p))
      ≤ (9 * Real.rpow 3 (r * (w : ℝ) + 1)) *
        Real.rpow (PCP.inverseErrorScale ε) (r * (w : ℝ) + 1) := by
  have hZmod_two : 2 ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact hp_two
  have hcoeff :=
    theorem5LowRegime_logCoeffAlphabet_le_monomials_mul_logField
      w degree (ZMod p) hZmod_two
  have hmonomials := theorem5LowRegime_boundedMonomialCount_le_pow w degree
  have hfield :
      PCP.logNatSize (Fintype.card (ZMod p)) ≤
        9 * PCP.inverseErrorScale ε := by
    calc
      PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε := hpoint
      _ ≤ 3 * (3 * PCP.inverseErrorScale ε) := by
        exact mul_le_mul_of_nonneg_left
          (theorem5LowRegime_errorLogScale_le_three_inverseErrorScale hε0 hε1) (by norm_num)
      _ = 9 * PCP.inverseErrorScale ε := by ring
  set x : ℝ := PCP.inverseErrorScale ε with hx
  set base : ℝ := x + 2 with hbase_def
  set a : ℝ := r * (w : ℝ) + 1 with ha_def
  have hx_pos : 0 < x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    positivity
  have hx_ge_one : 1 ≤ x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    rw [le_div_iff₀ hε0]
    linarith
  have hbase_pos : 0 < base := by
    rw [hbase_def]
    linarith
  have hbase_nonneg : 0 ≤ base := hbase_pos.le
  have hbase_le : base ≤ 3 * x := by
    rw [hbase_def]
    nlinarith
  have ha_nonneg : 0 ≤ a := by
    rw [ha_def]
    nlinarith [mul_nonneg hr_nonneg (Nat.cast_nonneg w)]
  have hdegree_base : (((w + degree : ℕ) : ℝ)) ≤ Real.rpow base r := by
    rw [hbase_def, hx]
    exact hdegree
  have hdegree_nonneg : 0 ≤ (((w + degree : ℕ) : ℝ)) := by positivity
  have hpow_degree :
      (((w + degree : ℕ) : ℝ)) ^ w ≤ Real.rpow base (r * (w : ℝ)) := by
    calc
      (((w + degree : ℕ) : ℝ)) ^ w ≤ (Real.rpow base r) ^ w :=
        pow_le_pow_left₀ hdegree_nonneg hdegree_base w
      _ = Real.rpow base (r * (w : ℝ)) :=
        (Real.rpow_mul_natCast hbase_nonneg r w).symm
  have hfieldLog_nonneg : 0 ≤ PCP.logNatSize (Fintype.card (ZMod p)) := by
    unfold PCP.logNatSize
    exact Real.log_nonneg (by
      exact_mod_cast
        (le_trans (by norm_num : 1 ≤ (2 : ℕ))
          (Nat.le_max_right (Fintype.card (ZMod p)) 2)))
  have hcoeff_pow :
      PCP.logNatSize
          (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree → ZMod p))
        ≤ (((w + degree : ℕ) : ℝ) ^ w) *
          PCP.logNatSize (Fintype.card (ZMod p)) := by
    exact le_trans hcoeff
      (mul_le_mul_of_nonneg_right hmonomials hfieldLog_nonneg)
  have hfield_le : 9 * x ≤ 9 * base := by
    rw [hbase_def]
    nlinarith
  have hfield_nonneg : 0 ≤ 9 * x := by positivity
  have hbase_pow_nonneg : 0 ≤ Real.rpow base (r * (w : ℝ)) :=
    Real.rpow_nonneg hbase_nonneg _
  have hraw :
      (((w + degree : ℕ) : ℝ) ^ w) * (9 * x) ≤
        Real.rpow base (r * (w : ℝ)) * (9 * base) :=
    mul_le_mul hpow_degree hfield_le hfield_nonneg hbase_pow_nonneg
  have hbase_to_x :
      Real.rpow base a ≤
        Real.rpow 3 a * Real.rpow x a := by
    calc
      Real.rpow base a ≤ Real.rpow (3 * x) a :=
        Real.rpow_le_rpow hbase_nonneg hbase_le ha_nonneg
      _ = Real.rpow 3 a * Real.rpow x a :=
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx_pos.le
  have hcombine :
      Real.rpow base (r * (w : ℝ)) * (9 * base) ≤
        (9 * Real.rpow 3 a) * Real.rpow x a := by
    have hsplit :
        Real.rpow base (r * (w : ℝ)) * (9 * base) =
          9 * Real.rpow base a := by
      have hbase_one : Real.rpow base (1 : ℝ) = base := Real.rpow_one base
      have hbase_add :
          Real.rpow base (r * (w : ℝ)) * Real.rpow base (1 : ℝ) =
            Real.rpow base (r * (w : ℝ) + 1) :=
        (Real.rpow_add hbase_pos (r * (w : ℝ)) 1).symm
      rw [ha_def]
      calc
        Real.rpow base (r * (w : ℝ)) * (9 * base)
            = 9 * (Real.rpow base (r * (w : ℝ)) * base) := by ring
        _ = 9 * (Real.rpow base (r * (w : ℝ)) * Real.rpow base (1 : ℝ)) := by
          exact congrArg (fun t => 9 * (Real.rpow base (r * (w : ℝ)) * t))
            hbase_one.symm
        _ = 9 * Real.rpow base (r * (w : ℝ) + 1) := by
          exact congrArg (fun t => 9 * t) hbase_add
    rw [hsplit]
    calc
      9 * Real.rpow base a ≤ 9 * (Real.rpow 3 a * Real.rpow x a) :=
        mul_le_mul_of_nonneg_left hbase_to_x (by norm_num)
      _ = (9 * Real.rpow 3 a) * Real.rpow x a := by ring
  calc
    PCP.logNatSize
        (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree → ZMod p))
        ≤ (((w + degree : ℕ) : ℝ) ^ w) *
          PCP.logNatSize (Fintype.card (ZMod p)) := hcoeff_pow
    _ ≤ (((w + degree : ℕ) : ℝ) ^ w) * (9 * PCP.inverseErrorScale ε) :=
      mul_le_mul_of_nonneg_left hfield (by positivity)
    _ = (((w + degree : ℕ) : ℝ) ^ w) * (9 * x) := by rw [hx]
    _ ≤ Real.rpow base (r * (w : ℝ)) * (9 * base) := hraw
    _ ≤ (9 * Real.rpow 3 a) * Real.rpow x a := hcombine
    _ = (9 * Real.rpow 3 (r * (w : ℝ) + 1)) *
        Real.rpow (PCP.inverseErrorScale ε) (r * (w : ℝ) + 1) := by
      rw [ha_def, hx]

/--
If `w + degree ≤ (1 / ε + 2)^r`, there is a prime `p` such that, over `ZMod p`, the coefficient
alphabet has logarithmic size at most `C * (1 / ε)^q` with `C = 9 * 3^(r*w+1)` and `q = r*w+1`
(the form required by Theorem 10), while the point alphabet has logarithmic size at most
`3 * errorLogScale ε`. Both bounds hold for the same field.
-/
theorem theorem5LowRegime_exists_prime_with_coeffAlphabet_polyEnvelope
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (w degree : ℕ)
    [DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex w degree)]
    {r : ℝ} (hr_nonneg : 0 ≤ r)
    (hdegree :
      (((w + degree : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) r) :
    ∃ p : ℕ, ∃ hpNZ : NeZero p, Nat.Prime p ∧ 2 ≤ p ∧
      (((Nat.max p 2 : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) ∧
      (let : NeZero p := hpNZ
       PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε) ∧
      (let : NeZero p := hpNZ
       PCP.logNatSize
            (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree → ZMod p))
          ≤ (9 * Real.rpow 3 (r * (w : ℝ) + 1)) *
            Real.rpow (PCP.inverseErrorScale ε) (r * (w : ℝ) + 1)) := by
  obtain ⟨p, hpNZ, hp_prime, hp_two, hp_card, hpoint, hcoeff⟩ :=
    theorem5LowRegime_exists_prime_with_coeffAlphabet_envelope hε0 hε1 w degree
  let : NeZero p := hpNZ
  refine ⟨p, hpNZ, hp_prime, hp_two, hp_card, hpoint, ?_⟩
  set x : ℝ := PCP.inverseErrorScale ε with hx
  set base : ℝ := x + 2 with hbase_def
  set a : ℝ := r * (w : ℝ) + 1 with ha_def
  have hx_pos : 0 < x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    positivity
  have hx_ge_one : 1 ≤ x := by
    rw [hx]
    unfold PCP.inverseErrorScale
    rw [le_div_iff₀ hε0]
    linarith
  have hbase_pos : 0 < base := by
    rw [hbase_def]
    linarith
  have hbase_nonneg : 0 ≤ base := hbase_pos.le
  have hbase_le : base ≤ 3 * x := by
    rw [hbase_def]
    nlinarith
  have ha_nonneg : 0 ≤ a := by
    rw [ha_def]
    nlinarith [mul_nonneg hr_nonneg (Nat.cast_nonneg w)]
  have hdegree_base : (((w + degree : ℕ) : ℝ)) ≤ Real.rpow base r := by
    rw [hbase_def, hx]
    exact hdegree
  have hdegree_nonneg : 0 ≤ (((w + degree : ℕ) : ℝ)) := by positivity
  have hpow_degree :
      (((w + degree : ℕ) : ℝ)) ^ w ≤ Real.rpow base (r * (w : ℝ)) := by
    calc
      (((w + degree : ℕ) : ℝ)) ^ w ≤ (Real.rpow base r) ^ w :=
        pow_le_pow_left₀ hdegree_nonneg hdegree_base w
      _ = Real.rpow base (r * (w : ℝ)) :=
        (Real.rpow_mul_natCast hbase_nonneg r w).symm
  have hfield_le : 9 * x ≤ 9 * base := by
    rw [hbase_def]
    nlinarith
  have hfield_nonneg : 0 ≤ 9 * x := by positivity
  have hbase_pow_nonneg : 0 ≤ Real.rpow base (r * (w : ℝ)) :=
    Real.rpow_nonneg hbase_nonneg _
  have hraw :
      (((w + degree : ℕ) : ℝ) ^ w) * (9 * x) ≤
        Real.rpow base (r * (w : ℝ)) * (9 * base) :=
    mul_le_mul hpow_degree hfield_le hfield_nonneg hbase_pow_nonneg
  have hbase_to_x :
      Real.rpow base a ≤
        Real.rpow 3 a * Real.rpow x a := by
    calc
      Real.rpow base a ≤ Real.rpow (3 * x) a :=
        Real.rpow_le_rpow hbase_nonneg hbase_le ha_nonneg
      _ = Real.rpow 3 a * Real.rpow x a :=
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx_pos.le
  have hcombine :
      Real.rpow base (r * (w : ℝ)) * (9 * base) ≤
        (9 * Real.rpow 3 a) * Real.rpow x a := by
    have hsplit :
        Real.rpow base (r * (w : ℝ)) * (9 * base) =
          9 * Real.rpow base a := by
      have hbase_one : Real.rpow base (1 : ℝ) = base := Real.rpow_one base
      have hbase_add :
          Real.rpow base (r * (w : ℝ)) * Real.rpow base (1 : ℝ) =
            Real.rpow base (r * (w : ℝ) + 1) :=
        (Real.rpow_add hbase_pos (r * (w : ℝ)) 1).symm
      rw [ha_def]
      calc
        Real.rpow base (r * (w : ℝ)) * (9 * base)
            = 9 * (Real.rpow base (r * (w : ℝ)) * base) := by ring
        _ = 9 * (Real.rpow base (r * (w : ℝ)) * Real.rpow base (1 : ℝ)) := by
          exact congrArg (fun t => 9 * (Real.rpow base (r * (w : ℝ)) * t))
            hbase_one.symm
        _ = 9 * Real.rpow base (r * (w : ℝ) + 1) := by
          exact congrArg (fun t => 9 * t) hbase_add
    rw [hsplit]
    calc
      9 * Real.rpow base a ≤ 9 * (Real.rpow 3 a * Real.rpow x a) :=
        mul_le_mul_of_nonneg_left hbase_to_x (by norm_num)
      _ = (9 * Real.rpow 3 a) * Real.rpow x a := by ring
  calc
    PCP.logNatSize
        (Fintype.card (RMHadTransportAlgebra.boundedMonomialIndex w degree → ZMod p))
        ≤ (((w + degree : ℕ) : ℝ) ^ w) *
          (9 * PCP.inverseErrorScale ε) := hcoeff
    _ = (((w + degree : ℕ) : ℝ) ^ w) * (9 * x) := by rw [hx]
    _ ≤ Real.rpow base (r * (w : ℝ)) * (9 * base) := hraw
    _ ≤ (9 * Real.rpow 3 a) * Real.rpow x a := hcombine
    _ = (9 * Real.rpow 3 (r * (w : ℝ) + 1)) *
        Real.rpow (PCP.inverseErrorScale ε) (r * (w : ℝ) + 1) := by
      rw [ha_def, hx]

/--
Parameters of the four-dimensional manifold-vs-point construction of Section 3.3. For `n ≥ 2`,
`0 < ε < 1` and `ε ≤ 1 / (log n)^β` there are a prime `p` and a dimension `m` with
`n ≤ p^m ≤ p * n` and `p^m ≤ n * (1/ε + 2)^3`, interpolation data for degree `m * (p - 1)`, and
the alphabet bounds required by Theorem 10: point labels in `ZMod p` with logarithmic size at
most `3 * errorLogScale ε`, and four-variate coefficient tables with logarithmic size polynomial
in `1 / ε`.
-/
theorem theorem5LowRegime_exists_fourDimRMParameterPackage
    {ε β : ℝ} {n : ℕ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β)
    (hfloor : ε ≤ 1 / Real.rpow (Real.log n) β) :
    ∃ p : ℕ, ∃ hpPrime : Nat.Prime p, ∃ hpNZ : NeZero p, ∃ m : ℕ,
      let : Fact (Nat.Prime p) := ⟨hpPrime⟩
      let : NeZero p := hpNZ
      let : DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex 4 (m * (p - 1))) :=
        Classical.decEq _
      ∃ _ : ConcreteInnerRMHad.RMInterpolationData (ZMod p) (m * (p - 1)) m n,
        2 ≤ p ∧
        (((Nat.max p 2 : ℕ) : ℝ)) ≤
          Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) ∧
        n ≤ p ^ m ∧ p ^ m ≤ p * n ∧
        ((p ^ m : ℕ) : ℝ) ≤
          (n : ℝ) * Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) ∧
        PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε ∧
        PCP.logNatSize
            (Fintype.card
              (RMHadTransportAlgebra.boundedMonomialIndex 4 (m * (p - 1)) → ZMod p))
          ≤ (9 * Real.rpow 3 ((5 + 1 / β) * (4 : ℝ) + 1)) *
            Real.rpow (PCP.inverseErrorScale ε) ((5 + 1 / β) * (4 : ℝ) + 1) := by
  classical
  obtain ⟨p, hpPrime, hp_two, hp_card, hpoint_nat⟩ :=
    theorem5LowRegime_exists_prime_with_alphabet_envelope hε0 hε1
  let hpNZ : NeZero p := ⟨Nat.ne_of_gt hpPrime.pos⟩
  let : NeZero p := hpNZ
  let : Fact (Nat.Prime p) := ⟨hpPrime⟩
  obtain ⟨m, data, hgrid_low, hgrid_high⟩ :=
    theorem5LowRegime_exists_rmInterpolationData p n (by omega)
  have hgridCard :
      ((p ^ m : ℕ) : ℝ) ≤
        (n : ℝ) * Real.rpow (PCP.inverseErrorScale ε + 2) (3 : ℝ) :=
    theorem5LowRegime_gridCard_le_input_mul_errorPoly hp_card hgrid_high
  have hpoint :
      PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε := by
    rw [ZMod.card]
    exact hpoint_nat
  have hr_nonneg : 0 ≤ 5 + 1 / β := by positivity
  have hdegree :
      (((4 + m * (p - 1) : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) (5 + 1 / β) :=
    theorem5LowRegime_four_add_gridDegree_le_errorBase
      hn2 hε0 hε1 hβ0 hp_two hp_card hgrid_high hfloor
  have hcoeff :
      PCP.logNatSize
          (Fintype.card
            (RMHadTransportAlgebra.boundedMonomialIndex 4 (m * (p - 1)) → ZMod p))
        ≤ (9 * Real.rpow 3 ((5 + 1 / β) * (4 : ℝ) + 1)) *
          Real.rpow (PCP.inverseErrorScale ε) ((5 + 1 / β) * (4 : ℝ) + 1) :=
    theorem5LowRegime_logCoeffAlphabet_le_polyEnvelope_of_degree
      hε0 hε1 (p := p) (w := 4) (degree := m * (p - 1))
      (r := 5 + 1 / β) hr_nonneg hp_two hpoint hdegree
  refine ⟨p, hpPrime, hpNZ, m, ?_⟩
  refine ⟨data, hp_two, hp_card, hgrid_low, hgrid_high, hgridCard, hpoint, hcoeff⟩

/-- Local coordinates on the paper's four-dimensional manifold side. -/
abbrev Theorem5LowRegimeLocalPoint (F : Type) : Type :=
  Fin 4 → F

/-- Ambient Reed-Muller points in `F^m`. -/
abbrev Theorem5LowRegimeAmbientPoint (F : Type) (m : ℕ) : Type :=
  Fin m → F

/--
An affine four-dimensional manifold in `F^m`, the left vertices of the Section 3.3
manifold-vs-point graph: `linear i j` is the coefficient of local coordinate `j` in ambient
coordinate `i`, and `offset i` is the translation term.
-/
abbrev Theorem5LowRegimeAffineManifold (F : Type) (m : ℕ) : Type :=
  (Fin m → Fin 4 → F) × (Fin m → F)

/-- Edges query one local point on one affine manifold. -/
abbrev Theorem5LowRegimeAffineEdge (F : Type) (m : ℕ) : Type :=
  Theorem5LowRegimeAffineManifold F m × Theorem5LowRegimeLocalPoint F

/-- Parameters that uniformly enumerate the right fiber of a point in the affine graph. -/
abbrev Theorem5LowRegimeAffineRightFiberParam (F : Type) (m : ℕ) : Type :=
  (Fin m → Fin 4 → F) × Theorem5LowRegimeLocalPoint F

/-- Evaluate an affine four-dimensional manifold at a local point. -/
def theorem5LowRegimeAffineEval {F : Type} [Semiring F] {m : ℕ}
    (a : Theorem5LowRegimeAffineManifold F m) (u : Theorem5LowRegimeLocalPoint F) :
    Theorem5LowRegimeAmbientPoint F m :=
  fun i => a.2 i + ∑ j : Fin 4, a.1 i j * u j

/-- Evaluate the four-variate polynomial with coefficient table `sigma` (one coefficient per
monomial of degree at most `degree`) at a local point. -/
def theorem5LowRegimeCoeffEval {F : Type} [Field F] (degree : ℕ)
    (sigma : RMHadTransportAlgebra.boundedMonomialIndex 4 degree → F)
    (u : Theorem5LowRegimeLocalPoint F) : F :=
  ∑ mon : RMHadTransportAlgebra.boundedMonomialIndex 4 degree,
    RMHadTransportAlgebra.fixedDegreeEval (F := F) degree u mon * sigma mon

/--
The affine manifold-vs-point projection graph.

Left vertices are affine four-dimensional manifolds, right vertices are points of `F^m`, and
edges are pairs `(a, u)` of a manifold and a local point. The `A`-side label is a coefficient
table of a four-variate polynomial of bounded degree, the `B`-side label is a field element. On
the edge `(a, u)`, the projection evaluates the `A`-label at `u`, and the right endpoint is the
ambient point `a(u)`.
-/
def theorem5LowRegimeAffineProjectionGraph
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ) :
    PCP.ProjectionLabelCoverMultigraph
      (Theorem5LowRegimeAffineManifold F m)
      (Theorem5LowRegimeAmbientPoint F m)
      (Theorem5LowRegimeAffineEdge F m)
      (RMHadTransportAlgebra.boundedMonomialIndex 4 degree → F)
      F where
  left e := e.1
  right e := theorem5LowRegimeAffineEval e.1 e.2
  project e sigma := some (theorem5LowRegimeCoeffEval degree sigma e.2)
  edge_nonempty :=
    ⟨(((fun _ => fun _ => 0), fun _ => 0), fun _ => 0)⟩

/-- The left fiber over a fixed affine manifold is exactly the local point space `F^4`. -/
def theorem5LowRegimeAffineLeftFiberEquiv
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ)
    (a : Theorem5LowRegimeAffineManifold F m) :
    {e : Theorem5LowRegimeAffineEdge F m //
        (theorem5LowRegimeAffineProjectionGraph F m degree).left e = a} ≃
      Theorem5LowRegimeLocalPoint F where
  toFun e := e.1.2
  invFun u := ⟨(a, u), rfl⟩
  left_inv e := by
    rcases e with ⟨⟨a', u⟩, h⟩
    dsimp [theorem5LowRegimeAffineProjectionGraph] at h ⊢
    cases h
    rfl
  right_inv u := rfl

/-- The affine graph is left-regular with degree `|F|^4`. -/
theorem theorem5LowRegimeAffineProjectionGraph_leftRegular
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ) :
    PCP.ProjectionLabelCoverMultigraph.LeftRegular
      (theorem5LowRegimeAffineProjectionGraph F m degree)
      (Fintype.card (Theorem5LowRegimeLocalPoint F)) := by
  intro a
  exact Fintype.card_congr (theorem5LowRegimeAffineLeftFiberEquiv F m degree a)

/--
The right fiber over an ambient point is uniformly parametrized by a free affine linear part and
a local point; the offset is then forced.
-/
def theorem5LowRegimeAffineRightFiberEquiv
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ)
    (b : Theorem5LowRegimeAmbientPoint F m) :
    {e : Theorem5LowRegimeAffineEdge F m //
        (theorem5LowRegimeAffineProjectionGraph F m degree).right e = b} ≃
      Theorem5LowRegimeAffineRightFiberParam F m where
  toFun e := (e.1.1.1, e.1.2)
  invFun lu :=
    ⟨(((lu.1, fun i => b i - ∑ j : Fin 4, lu.1 i j * lu.2 j), lu.2)), by
      funext i
      dsimp [theorem5LowRegimeAffineProjectionGraph, theorem5LowRegimeAffineEval]
      ring⟩
  left_inv e := by
    rcases e with ⟨⟨⟨linear, offset⟩, u⟩, h⟩
    apply Subtype.ext
    dsimp [theorem5LowRegimeAffineProjectionGraph] at h ⊢
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext i
        have hi := congr_fun h i
        dsimp [theorem5LowRegimeAffineEval] at hi
        calc
          b i - ∑ j : Fin 4, linear i j * u j
              = (offset i + ∑ j : Fin 4, linear i j * u j) -
                  ∑ j : Fin 4, linear i j * u j := by rw [hi]
          _ = offset i := by ring
    · rfl
  right_inv lu := rfl

/-- The affine graph is right-regular with the uniform right-fiber degree. -/
theorem theorem5LowRegimeAffineProjectionGraph_rightRegular
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ) :
    PCP.ProjectionLabelCoverMultigraph.RightRegular
      (theorem5LowRegimeAffineProjectionGraph F m degree)
      (Fintype.card (Theorem5LowRegimeAffineRightFiberParam F m)) := by
  intro b
  exact Fintype.card_congr (theorem5LowRegimeAffineRightFiberEquiv F m degree b)

/-- The affine graph's left degree is nonzero. -/
theorem theorem5LowRegimeAffineProjectionGraph_leftDegree_pos
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    0 < Fintype.card (Theorem5LowRegimeLocalPoint F) := by
  let : Nonempty (Theorem5LowRegimeLocalPoint F) := ⟨fun _ => 0⟩
  exact Fintype.card_pos

/-- The affine graph's right degree is nonzero. -/
theorem theorem5LowRegimeAffineProjectionGraph_rightDegree_pos
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    0 < Fintype.card (Theorem5LowRegimeAffineRightFiberParam F m) := by
  let : Nonempty (Theorem5LowRegimeAffineRightFiberParam F m) :=
    ⟨((fun _ => fun _ => 0), fun _ => 0)⟩
  exact Fintype.card_pos

/--
Completeness criterion for the affine projection graph: any pair of A/B labelings that agree on
every manifold point satisfies every edge.
-/
theorem theorem5LowRegimeAffineProjectionGraph_completelySatisfiable_of_consistent
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ)
    (labelA :
      Theorem5LowRegimeAffineManifold F m →
        (RMHadTransportAlgebra.boundedMonomialIndex 4 degree → F))
    (labelB : Theorem5LowRegimeAmbientPoint F m → F)
    (hconsistent : ∀ a u,
      theorem5LowRegimeCoeffEval degree (labelA a) u =
        labelB (theorem5LowRegimeAffineEval a u)) :
    (theorem5LowRegimeAffineProjectionGraph F m degree).CompletelySatisfiable := by
  refine ⟨(labelA, labelB), ?_⟩
  intro e
  rcases e with ⟨a, u⟩
  simpa [PCP.ProjectionLabelCoverMultigraph.SatisfiesEdge,
    theorem5LowRegimeAffineProjectionGraph] using
      congrArg some (hconsistent a u)

/-- The coordinate polynomial of an affine manifold map `F^4 → F^m`. -/
def theorem5LowRegimeAffineCoordinatePolynomial {F : Type} [Field F] {m : ℕ}
    (a : Theorem5LowRegimeAffineManifold F m) (i : Fin m) :
    MvPolynomial (Fin 4) F :=
  MvPolynomial.C (a.2 i) +
    ∑ j : Fin 4, MvPolynomial.C (a.1 i j) * MvPolynomial.X j

/-- Each affine coordinate polynomial has total degree at most one. -/
theorem theorem5LowRegimeAffineCoordinatePolynomial_totalDegree_le_one
    {F : Type} [Field F] {m : ℕ}
    (a : Theorem5LowRegimeAffineManifold F m) (i : Fin m) :
    (theorem5LowRegimeAffineCoordinatePolynomial a i).totalDegree ≤ 1 := by
  classical
  unfold theorem5LowRegimeAffineCoordinatePolynomial
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    apply Finset.sup_le
    intro j _hj
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- Evaluating a coordinate polynomial recovers the corresponding affine-map coordinate. -/
theorem theorem5LowRegimeAffineCoordinatePolynomial_eval
    {F : Type} [Field F] {m : ℕ}
    (a : Theorem5LowRegimeAffineManifold F m)
    (u : Theorem5LowRegimeLocalPoint F) (i : Fin m) :
    MvPolynomial.eval u (theorem5LowRegimeAffineCoordinatePolynomial a i) =
      theorem5LowRegimeAffineEval a u i := by
  unfold theorem5LowRegimeAffineCoordinatePolynomial theorem5LowRegimeAffineEval
  rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Pull back a global Reed-Muller polynomial to a four-dimensional affine manifold. -/
def theorem5LowRegimeAffinePullback {F : Type} [Field F] {m : ℕ}
    (a : Theorem5LowRegimeAffineManifold F m) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin 4) F :=
  MvPolynomial.aeval (fun i => theorem5LowRegimeAffineCoordinatePolynomial a i) P

/-- Evaluation commutes with polynomial substitution. -/
theorem theorem5LowRegime_eval_aeval_comp {F : Type} [CommSemiring F] {d₁ d₂ : ℕ}
    (g : Fin d₂ → MvPolynomial (Fin d₁) F) (P : MvPolynomial (Fin d₂) F)
    (x : Fin d₁ → F) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp

/-- Evaluating the pulled-back polynomial equals evaluating the global polynomial at `a(u)`. -/
theorem theorem5LowRegimeAffinePullback_eval
    {F : Type} [Field F] {m : ℕ}
    (a : Theorem5LowRegimeAffineManifold F m)
    (P : MvPolynomial (Fin m) F) (u : Theorem5LowRegimeLocalPoint F) :
    MvPolynomial.eval u (theorem5LowRegimeAffinePullback a P) =
      MvPolynomial.eval (theorem5LowRegimeAffineEval a u) P := by
  unfold theorem5LowRegimeAffinePullback
  rw [theorem5LowRegime_eval_aeval_comp]
  apply congrArg (fun x : Fin m → F => MvPolynomial.eval x P)
  funext i
  exact theorem5LowRegimeAffineCoordinatePolynomial_eval a u i

/-- Pullback along an affine manifold preserves the global total-degree bound. -/
theorem theorem5LowRegimeAffinePullback_totalDegree_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m degree : ℕ}
    (a : Theorem5LowRegimeAffineManifold F m) (P : MvPolynomial (Fin m) F)
    (hPdeg : P.totalDegree ≤ degree) :
    (theorem5LowRegimeAffinePullback a P).totalDegree ≤ degree := by
  unfold theorem5LowRegimeAffinePullback
  exact (PCP.aeval_totalDegree_le
    (fun i => theorem5LowRegimeAffineCoordinatePolynomial a i)
    (fun i => theorem5LowRegimeAffineCoordinatePolynomial_totalDegree_le_one a i) P).trans hPdeg

/-- A global polynomial's A-side label on a manifold is its pulled-back coefficient table. -/
def theorem5LowRegimeGlobalRMLabelA {F : Type} [Field F] {m : ℕ}
    (degree : ℕ) (P : MvPolynomial (Fin m) F)
    (a : Theorem5LowRegimeAffineManifold F m) :
    RMHadTransportAlgebra.boundedMonomialIndex 4 degree → F :=
  RMHadTransportAlgebra.fixedDegreeCoeff degree
    (theorem5LowRegimeAffinePullback a P)

/-- A global polynomial's B-side label at an ambient point is its evaluation there. -/
def theorem5LowRegimeGlobalRMLabelB {F : Type} [Field F] {m : ℕ}
    (P : MvPolynomial (Fin m) F)
    (b : Theorem5LowRegimeAmbientPoint F m) : F :=
  MvPolynomial.eval b P

/-- The global Reed-Muller labels agree with every affine projection edge. -/
theorem theorem5LowRegimeGlobalRMLabels_consistent
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m degree : ℕ}
    (P : MvPolynomial (Fin m) F) (hPdeg : P.totalDegree ≤ degree) :
    ∀ a u,
      theorem5LowRegimeCoeffEval degree
          (theorem5LowRegimeGlobalRMLabelA degree P a) u =
        theorem5LowRegimeGlobalRMLabelB P (theorem5LowRegimeAffineEval a u) := by
  intro a u
  unfold theorem5LowRegimeCoeffEval theorem5LowRegimeGlobalRMLabelA
    theorem5LowRegimeGlobalRMLabelB
  rw [RMHadTransportAlgebra.fixedDegree_sum_eq_eval degree
    (theorem5LowRegimeAffinePullback a P)
    (theorem5LowRegimeAffinePullback_totalDegree_le a P hPdeg) u]
  exact theorem5LowRegimeAffinePullback_eval a P u

/--
A degree-bounded global Reed-Muller polynomial completely satisfies the affine
manifold-vs-point projection graph.
-/
theorem theorem5LowRegimeAffineProjectionGraph_completelySatisfiable_of_globalPolynomial
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ)
    (P : MvPolynomial (Fin m) F) (hPdeg : P.totalDegree ≤ degree) :
    (theorem5LowRegimeAffineProjectionGraph F m degree).CompletelySatisfiable :=
  theorem5LowRegimeAffineProjectionGraph_completelySatisfiable_of_consistent F m degree
    (theorem5LowRegimeGlobalRMLabelA degree P)
    (theorem5LowRegimeGlobalRMLabelB P)
    (theorem5LowRegimeGlobalRMLabels_consistent P hPdeg)

/--
Interpolation data produces the global Reed-Muller polynomial needed for the
affine projection graph's completeness assignment.

For any prescribed values on the selected proof-position grid points, the
interpolant has degree at most `degree`, recovers those values at the selected
points, and therefore completely satisfies the manifold-vs-point projection
graph via the global-RM labeling above.
-/
theorem theorem5LowRegimeAffineProjectionGraph_complete_of_interpolationData
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree n : ℕ)
    (data : ConcreteInnerRMHad.RMInterpolationData F degree m n) (g : Fin n → F) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ degree ∧
      (∀ i, MvPolynomial.eval (data.points i) P = g i) ∧
      (theorem5LowRegimeAffineProjectionGraph F m degree).CompletelySatisfiable := by
  refine ⟨data.interp g, data.interp_deg g, data.interp_eval g, ?_⟩
  exact theorem5LowRegimeAffineProjectionGraph_completelySatisfiable_of_globalPolynomial
    F m degree (data.interp g) (data.interp_deg g)

/-- The local point space is `F^4`. -/
theorem theorem5LowRegimeLocalPoint_card
    (F : Type) [Fintype F] :
    Fintype.card (Theorem5LowRegimeLocalPoint F) = Fintype.card F ^ 4 := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- The ambient point space is `F^m`. -/
theorem theorem5LowRegimeAmbientPoint_card
    (F : Type) [Fintype F] (m : ℕ) :
    Fintype.card (Theorem5LowRegimeAmbientPoint F m) = Fintype.card F ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- The linear parts `Fin m → Fin 4 → F` number `(|F|^4)^m`. -/
theorem theorem5LowRegimeAffineLinearPart_card
    (F : Type) [Fintype F] (m : ℕ) :
    Fintype.card (Fin m → Fin 4 → F) = (Fintype.card F ^ 4) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]

/-- The manifold side consists of an affine linear part and an offset point. -/
theorem theorem5LowRegimeAffineManifold_card
    (F : Type) [Fintype F] (m : ℕ) :
    Fintype.card (Theorem5LowRegimeAffineManifold F m) =
      (Fintype.card F ^ 4) ^ m * Fintype.card F ^ m := by
  change Fintype.card ((Fin m → Fin 4 → F) × (Fin m → F)) =
    (Fintype.card F ^ 4) ^ m * Fintype.card F ^ m
  rw [Fintype.card_prod, theorem5LowRegimeAffineLinearPart_card,
    theorem5LowRegimeAmbientPoint_card]

/-- The edges are pairs of an affine manifold and a local point. -/
theorem theorem5LowRegimeAffineEdge_card
    (F : Type) [Fintype F] (m : ℕ) :
    Fintype.card (Theorem5LowRegimeAffineEdge F m) =
      ((Fintype.card F ^ 4) ^ m * Fintype.card F ^ m) *
        Fintype.card F ^ 4 := by
  change Fintype.card (Theorem5LowRegimeAffineManifold F m ×
    Theorem5LowRegimeLocalPoint F) =
      ((Fintype.card F ^ 4) ^ m * Fintype.card F ^ m) * Fintype.card F ^ 4
  rw [Fintype.card_prod, theorem5LowRegimeAffineManifold_card,
    theorem5LowRegimeLocalPoint_card]

/-- Exact vertex count of the affine projection graph. -/
theorem theorem5LowRegimeAffineProjectionGraph_vertexSize
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ) :
    PCP.ProjectionLabelCoverMultigraph.vertexSize
        (theorem5LowRegimeAffineProjectionGraph F m degree) =
      (Fintype.card F ^ 4) ^ m * Fintype.card F ^ m + Fintype.card F ^ m := by
  unfold PCP.ProjectionLabelCoverMultigraph.vertexSize
  rw [theorem5LowRegimeAffineManifold_card, theorem5LowRegimeAmbientPoint_card]

/--
**The affine projection graph is not sound for any target error `ε < 1`.**

A global polynomial of bounded degree (for example the zero polynomial) completely satisfies
`theorem5LowRegimeAffineProjectionGraph`
(`theorem5LowRegimeAffineProjectionGraph_completelySatisfiable_of_globalPolynomial`), so the
graph never has `ValueAtMost ε` for `ε < 1`. The graph does not depend on a formula: it is a
manifold-vs-point consistency test, which a reduction must combine with a formula-dependent
acceptance condition.
-/
theorem theorem5LowRegimeAffineProjectionGraph_not_sound
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ) {ε : ℝ} (hε : ε < 1) :
    ¬ (theorem5LowRegimeAffineProjectionGraph F m degree).ValueAtMost ε :=
  PCP.ProjectionLabelCoverMultigraph.not_valueAtMost_of_completelySatisfiable
    (theorem5LowRegimeAffineProjectionGraph_completelySatisfiable_of_globalPolynomial
      F m degree 0 (by simp))
    hε

/--
**The affine projection graph has at least `n ^ 5` vertices** whenever `n ≤ |F| ^ m` (as for the
parameters of `theorem5LowRegime_exists_fourDimRMParameterPackage`). So it does not satisfy a
size bound near-linear in `n`: it has a vertex for every affine `4`-manifold in `F^m`.
-/
theorem theorem5LowRegimeAffineProjectionGraph_vertexSize_ge_pow_five
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree n : ℕ)
    (hn : n ≤ Fintype.card F ^ m) :
    n ^ 5 ≤
      PCP.ProjectionLabelCoverMultigraph.vertexSize
        (theorem5LowRegimeAffineProjectionGraph F m degree) := by
  rw [theorem5LowRegimeAffineProjectionGraph_vertexSize]
  have hpow : (Fintype.card F ^ m) ^ 5 = (Fintype.card F ^ 4) ^ m * Fintype.card F ^ m := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  calc n ^ 5 ≤ (Fintype.card F ^ m) ^ 5 := Nat.pow_le_pow_left hn 5
    _ = (Fintype.card F ^ 4) ^ m * Fintype.card F ^ m := hpow
    _ ≤ (Fintype.card F ^ 4) ^ m * Fintype.card F ^ m + Fintype.card F ^ m := Nat.le_add_right _ _

/-- Exact left-alphabet size of the affine projection graph. -/
theorem theorem5LowRegimeAffineProjectionGraph_leftAlphabetSize
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ)
    [DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex 4 degree)] :
    PCP.ProjectionLabelCoverMultigraph.leftAlphabetSize
        (theorem5LowRegimeAffineProjectionGraph F m degree) =
      Fintype.card F ^ Nat.choose (4 + degree) 4 := by
  unfold PCP.ProjectionLabelCoverMultigraph.leftAlphabetSize
  rw [Fintype.card_fun, RMHadTransportAlgebra.boundedMonomialIndex_card]

/-- Exact right-alphabet size of the affine projection graph. -/
theorem theorem5LowRegimeAffineProjectionGraph_rightAlphabetSize
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m degree : ℕ) :
    PCP.ProjectionLabelCoverMultigraph.rightAlphabetSize
        (theorem5LowRegimeAffineProjectionGraph F m degree) =
      Fintype.card F := by
  rfl

/--
Alphabet bounds of the affine projection graph over `ZMod p`. If the point alphabet has
logarithmic size at most `3 * errorLogScale ε` and `4 + degree ≤ (1 / ε + 2)^r`, then the `A`-side
coefficient tables have logarithmic size polynomial in `1 / ε` and the `B`-side point values have
logarithmic size `O(log(1 / ε))`.
-/
theorem theorem5LowRegimeAffineProjectionGraph_alphabetBounds_of_degree
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p m degree : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    [DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex 4 degree)]
    {r : ℝ} (hr_nonneg : 0 ≤ r)
    (hpoint :
      PCP.logNatSize (Fintype.card (ZMod p)) ≤ 3 * errorLogScale ε)
    (hdegree :
      (((4 + degree : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) r) :
    PCP.logNatSize
        (PCP.ProjectionLabelCoverMultigraph.leftAlphabetSize
          (theorem5LowRegimeAffineProjectionGraph (ZMod p) m degree))
      ≤ (9 * Real.rpow 3 (r * (4 : ℝ) + 1)) *
        Real.rpow (PCP.inverseErrorScale ε) (r * (4 : ℝ) + 1) ∧
    PCP.logNatSize
        (PCP.ProjectionLabelCoverMultigraph.rightAlphabetSize
          (theorem5LowRegimeAffineProjectionGraph (ZMod p) m degree))
      ≤ 3 * errorLogScale ε := by
  constructor
  · have hp_two : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hleft :=
      theorem5LowRegime_logCoeffAlphabet_le_polyEnvelope_of_degree
        hε0 hε1 (p := p) (w := 4) (degree := degree)
        (r := r) hr_nonneg hp_two hpoint hdegree
    simpa [PCP.ProjectionLabelCoverMultigraph.leftAlphabetSize] using hleft
  · simpa [PCP.ProjectionLabelCoverMultigraph.rightAlphabetSize] using hpoint

/--
The parameters of `theorem5LowRegime_exists_fourDimRMParameterPackage` together with the affine
manifold-vs-point graph over them: regularity, positive degrees, completeness by interpolation of
any proof, and the alphabet bounds of Theorem 10. Soundness (a low-degree-test theorem for a
formula-dependent version of this graph) and a size bound are not part of this statement.
-/
theorem theorem5LowRegime_exists_affineCoreCompletenessAndAlphabet
    {ε β : ℝ} {n : ℕ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β)
    (hfloor : ε ≤ 1 / Real.rpow (Real.log n) β) :
    ∃ p : ℕ, ∃ hpPrime : Nat.Prime p, ∃ hpNZ : NeZero p, ∃ m : ℕ,
      let : Fact (Nat.Prime p) := ⟨hpPrime⟩
      let : NeZero p := hpNZ
      let : DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex 4 (m * (p - 1))) :=
        Classical.decEq _
      let graph :=
        theorem5LowRegimeAffineProjectionGraph (ZMod p) m (m * (p - 1))
      ∃ data : ConcreteInnerRMHad.RMInterpolationData (ZMod p) (m * (p - 1)) m n,
        2 ≤ p ∧
        n ≤ p ^ m ∧ p ^ m ≤ p * n ∧
        PCP.ProjectionLabelCoverMultigraph.LeftRegular graph
          (Fintype.card (Theorem5LowRegimeLocalPoint (ZMod p))) ∧
        PCP.ProjectionLabelCoverMultigraph.RightRegular graph
          (Fintype.card (Theorem5LowRegimeAffineRightFiberParam (ZMod p) m)) ∧
        0 < Fintype.card (Theorem5LowRegimeLocalPoint (ZMod p)) ∧
        0 < Fintype.card (Theorem5LowRegimeAffineRightFiberParam (ZMod p) m) ∧
        (∀ g : Fin n → ZMod p,
          ∃ P : MvPolynomial (Fin m) (ZMod p),
            P.totalDegree ≤ m * (p - 1) ∧
            (∀ i, MvPolynomial.eval (data.points i) P = g i) ∧
            graph.CompletelySatisfiable) ∧
        PCP.logNatSize
            (PCP.ProjectionLabelCoverMultigraph.leftAlphabetSize graph)
          ≤ (9 * Real.rpow 3 ((5 + 1 / β) * (4 : ℝ) + 1)) *
            Real.rpow (PCP.inverseErrorScale ε) ((5 + 1 / β) * (4 : ℝ) + 1) ∧
        PCP.logNatSize
            (PCP.ProjectionLabelCoverMultigraph.rightAlphabetSize graph)
          ≤ 3 * errorLogScale ε := by
  classical
  obtain ⟨p, hpPrime, hpNZ, m, hpack⟩ :=
    theorem5LowRegime_exists_fourDimRMParameterPackage
      hn2 hε0 hε1 hβ0 hfloor
  let : Fact (Nat.Prime p) := ⟨hpPrime⟩
  let : NeZero p := hpNZ
  let : DecidableEq (RMHadTransportAlgebra.boundedMonomialIndex 4 (m * (p - 1))) :=
    Classical.decEq _
  rcases hpack with
    ⟨data, hp_two, hprimeCard, hgrid_low, hgrid_high, _, hpoint, _⟩
  have hr_nonneg : 0 ≤ 5 + 1 / β := by positivity
  have hdegree :
      (((4 + m * (p - 1) : ℕ) : ℝ)) ≤
        Real.rpow (PCP.inverseErrorScale ε + 2) (5 + 1 / β) :=
    theorem5LowRegime_four_add_gridDegree_le_errorBase
      hn2 hε0 hε1 hβ0 hp_two hprimeCard hgrid_high hfloor
  have halphabet :=
    theorem5LowRegimeAffineProjectionGraph_alphabetBounds_of_degree
      hε0 hε1 (p := p) (m := m) (degree := m * (p - 1))
      (r := 5 + 1 / β) hr_nonneg hpoint hdegree
  refine ⟨p, hpPrime, hpNZ, m, ?_⟩
  refine ⟨data, hp_two, hgrid_low, hgrid_high, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact theorem5LowRegimeAffineProjectionGraph_leftRegular
      (ZMod p) m (m * (p - 1))
  · exact theorem5LowRegimeAffineProjectionGraph_rightRegular
      (ZMod p) m (m * (p - 1))
  · exact theorem5LowRegimeAffineProjectionGraph_leftDegree_pos (ZMod p)
  · exact theorem5LowRegimeAffineProjectionGraph_rightDegree_pos (ZMod p) m
  · intro g
    exact theorem5LowRegimeAffineProjectionGraph_complete_of_interpolationData
      (ZMod p) m (m * (p - 1)) n data g
  · exact halphabet.1
  · exact halphabet.2

end

end
end PCP.MRTwoQuery
