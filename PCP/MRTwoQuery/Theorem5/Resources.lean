import PCP.MRTwoQuery.Theorem5.Source
import PCP.MRTwoQuery.LowRegime.BandPFamily

/-!
# Theorem 5: resource bounds of the polynomial-size construction

Uniform bounds on the SAT projection instances of the polynomial-size form of Theorem 5 of
Moshkovitz–Raz (MR), *Two Query PCP with Sub-Constant Error*, built in
`PCP.MRTwoQuery.Theorem5.Source`: polynomial graph size (`theorem5Polynomial_graphBound`,
`theorem5Polynomial_polynomialGraph`), alphabet bounds polynomial in `1/ε`
(`theorem5Polynomial_alphabetBound`), and their combination in the middle error band
`1/n ≤ ε ≤ 1/(log n)^β`, with every constant fixed before the input size and the error
(`theorem5Polynomial_middleBand`).
-/

namespace PCP.MRTwoQuery
section

/-- Polynomial bound on the graph size `4·S·b^2432·(2^(r+16))^384` for error `ε ≥ 1/n`: there are
`K, p > 0`, independent of `n` and `ε`, such that this is at most `K · n^p` whenever
`r ≤ 7·log n`, `t ≤ w·log(32C/ε²) + w`, `b ≤ r + 16t + 4C/ε + 23` and `log₂ S ≤ r + a·t`. -/
theorem theorem5Polynomial_graphBound {a w C : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hC : 1 ≤ C) :
    ∃ K p : ℝ, 0 < K ∧ 0 < p ∧
      ∀ (n r t b S : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → 1 / (n : ℝ) ≤ ε →
        (r : ℝ) ≤ 7 * PCP.logInputSize n →
        (t : ℝ) ≤ w * Real.log (32 * C / ε ^ 2) + w →
        (b : ℝ) ≤ r + 16 * t + 4 * C / ε + 23 →
        0 < S → Real.log (S : ℝ) / Real.log 2 ≤ r + a * t →
        (4 * S * b ^ 2432 * (2 ^ (r + 16)) ^ 384 : ℕ) ≤
          K * (n : ℝ) ^ p := by
  let T := w * (Real.log (32 * C) + 3)
  let B := 30 + 16 * T + 4 * C
  let A := 7 + a * T
  have hC0 : 0 < C := by linarith
  have hcLog : 0 ≤ Real.log (32 * C) := Real.log_nonneg (by linarith)
  have hT : 0 < T := by dsimp [T]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨4 * B ^ 2432 * ((2 : ℝ) ^ 16) ^ 384,
    A + 2432 + 7 * 384, by positivity, by positivity, ?_⟩
  intro n r t b S ε hn hε hfloor hr ht hb hS hbits
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  let ell := PCP.logInputSize n
  have hell : ell = Real.log (n : ℝ) / Real.log 2 := by
    simp [ell, PCP.logInputSize, max_eq_left hn]
  have hell1 : 1 ≤ ell := by
    rw [hell, le_div_iff₀ hlog2]
    simp only [one_mul]
    exact Real.log_le_log (by norm_num) hn2
  have hln : Real.log (n : ℝ) ≤ ell := by
    have heq : Real.log (n : ℝ) = ell * Real.log 2 := by
      rw [hell]
      field_simp
    rw [heq]
    nlinarith
  have helln : ell ≤ n := theorem5lrbp_logInputSize_le_self hn
  have hinv : 1 / ε ≤ (n : ℝ) := (one_div_le hε hn0).mpr hfloor
  have hlogInv : Real.log (1 / ε) ≤ ell :=
    (Real.log_le_log (by positivity) hinv).trans hln
  have hlog : Real.log (32 * C / ε ^ 2) =
      Real.log (32 * C) + 2 * Real.log (1 / ε) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_div one_ne_zero hε.ne', Real.log_one]
    ring
  have htell : (t : ℝ) ≤ T * ell := by
    rw [hlog] at ht
    have hmul := mul_le_mul_of_nonneg_left hlogInv hw.le
    have hconst := mul_le_mul_of_nonneg_left hell1
      (mul_nonneg hw.le hcLog)
    have hwconst := mul_le_mul_of_nonneg_left hell1 hw.le
    dsimp [T]
    nlinarith
  have hbn : (b : ℝ) ≤ B * n := by
    have hcInv := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 4 * C)
    have htelln := mul_le_mul_of_nonneg_left helln hT.le
    have hrelln := mul_le_mul_of_nonneg_left helln (by norm_num : (0 : ℝ) ≤ 7)
    have hb' : (b : ℝ) ≤ (r : ℝ) + 16 * t + 4 * C * (1 / ε) + 23 := by
      simp only [mul_one_div]
      exact hb
    dsimp [B]
    nlinarith
  have hSell : Real.log (S : ℝ) / Real.log 2 ≤ A * ell := by
    have := mul_le_mul_of_nonneg_left htell ha.le
    dsimp [A]
    linarith
  have htwo : (2 : ℝ) ^ ell = (n : ℝ) :=
    theorem5lrbp_rpow_two_logInputSize hn
  have hSn : (S : ℝ) ≤ (n : ℝ) ^ A := by
    calc
      (S : ℝ) ≤ (2 : ℝ) ^ (A * ell) :=
        theorem5lrbp_le_rpow_two_of_logDiv_le (by exact_mod_cast hS) hSell
      _ = (n : ℝ) ^ A := by
        rw [mul_comm A ell, Real.rpow_mul (by norm_num),
          htwo]
  have hLn : (2 : ℝ) ^ (r + 16) ≤ (2 : ℝ) ^ 16 * (n : ℝ) ^ (7 : ℝ) := by
    have hexp : (2 : ℝ) ^ r ≤ (n : ℝ) ^ (7 : ℝ) := by
      calc
        (2 : ℝ) ^ r = (2 : ℝ) ^ (r : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 : ℝ) ^ (7 * ell) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
        _ = (n : ℝ) ^ (7 : ℝ) := by
          rw [mul_comm (7 : ℝ) ell, Real.rpow_mul (by norm_num),
            htwo]
    rw [pow_add]
    calc
      (2 : ℝ) ^ r * 2 ^ 16 ≤ (n : ℝ) ^ (7 : ℝ) * 2 ^ 16 := by gcongr
      _ = _ := mul_comm _ _
  have hcost :
      (4 * S * b ^ 2432 * (2 ^ (r + 16)) ^ 384 : ℕ) ≤
      (4 : ℝ) * (n : ℝ) ^ A * (B * n) ^ 2432 *
        ((2 : ℝ) ^ 16 * (n : ℝ) ^ (7 : ℝ)) ^ 384 := by
    push_cast
    gcongr
  calc
    (4 * S * b ^ 2432 * (2 ^ (r + 16)) ^ 384 : ℕ) ≤
        (4 : ℝ) * (n : ℝ) ^ A * (B * n) ^ 2432 *
          ((2 : ℝ) ^ 16 * (n : ℝ) ^ (7 : ℝ)) ^ 384 := hcost
    _ = (4 * B ^ 2432 * ((2 : ℝ) ^ 16) ^ 384) *
        (n : ℝ) ^ (A + 2432 + 7 * 384) := by
      rw [mul_pow, mul_pow,
        Real.rpow_add hn0 (A + 2432) (7 * 384),
        Real.rpow_add hn0 A 2432, Real.rpow_mul hn0.le 7 384]
      rw [show (n : ℝ) ^ (2432 : ℝ) = (n : ℝ) ^ (2432 : ℕ) from
        Real.rpow_natCast _ 2432,
        show ((n : ℝ) ^ (7 : ℝ)) ^ (384 : ℝ) =
          ((n : ℝ) ^ (7 : ℝ)) ^ (384 : ℕ) from Real.rpow_natCast _ 384]
      have hreorder (a b c d e f : ℝ) :
          a * b * (c * d) * (e * f) = (a * c * e) * (b * d * f) := by ac_rfl
      exact hreorder _ _ _ _ _ _

/-- The SAT projection instances of `theorem5Polynomial_targetError` have graph size at most
`K · n^p`, uniformly for error `ε ≥ 1/n` and `n ≥ max 2 n0`. The statement also records the
tape-length, walk-length and grid-scale bounds (`r n`, `t`, `b`) and the alphabet bounds
`2^(64·b^513)` and `b^128`, which `theorem5Polynomial_middleBand` uses to bound the alphabets of the
same instances. -/
theorem theorem5Polynomial_polynomialGraph :
    ∃ (r : ℕ → ℕ) (n0 : ℕ) (w C K p : ℝ),
      0 < w ∧ 1 ≤ C ∧ 0 < K ∧ 0 < p ∧
      (∀ n ≥ n0, (r n : ℝ) ≤ 7 * PCP.logInputSize n) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ t : ℕ, 0 < t ∧
          (t : ℝ) ≤ w * Real.log (32 * C / ε ^ 2) + w ∧
          ∀ n : ℕ, max 2 n0 ≤ n → 1 / (n : ℝ) ≤ ε →
            ∃ b : ℕ, (b : ℝ) ≤ (r n : ℝ) + 16 * t + 4 * C / ε + 23 ∧
              ∀ φ : PCP.SizedThreeSAT n,
                ∃ I : Theorem10LabelCoverInstanceData.{0} φ (ε / 2),
                  ((@Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
                      @Fintype.card I.Edge I.fintypeEdge : ℕ) : ℝ) ≤
                    K * (n : ℝ) ^ p ∧
                  @Fintype.card I.SigmaA I.fintypeSigmaA ≤ 2 ^ (64 * b ^ 513) ∧
                  @Fintype.card I.SigmaB I.fintypeSigmaB ≤ b ^ 128 := by
  obtain ⟨r, n0, a, w, C, ha, hw, hC, _, hr, hsource⟩ :=
    theorem5Polynomial_targetError
  obtain ⟨K, p, hK, hp, hresources⟩ := theorem5Polynomial_graphBound ha hw hC
  refine ⟨r, n0, w, C, K, p, hw, hC, hK, hp, hr, ?_⟩
  intro ε hε hε1
  obtain ⟨t, ht, htbound, hsource⟩ := hsource ε hε hε1
  refine ⟨t, ht, htbound, ?_⟩
  intro n hn hfloor
  obtain ⟨b, S, _, hb, hS, hbits, hsource⟩ := hsource n
  have hcost := hresources n (r n) t b S ε
    (le_trans (le_max_left _ _) hn) hε hfloor
    (hr n (le_trans (le_max_right _ _) hn)) htbound hb hS hbits
  refine ⟨b, hb, ?_⟩
  intro φ
  obtain ⟨I, hsize, hleft, hright⟩ := hsource φ
  refine ⟨I, ?_, hleft, hright⟩
  exact le_trans (by exact_mod_cast hsize) hcost


/-- For `ε ≤ 1/(log n)^β`, the tape, walk and grid bounds give `64·b^513 ≤ D·(1/ε)^q` and
`b^128 ≤ D·(1/ε)^q`, with `D, q > 0` independent of `n` and `ε`. These bound the number of left
alphabet bits and the right alphabet size. -/
theorem theorem5Polynomial_alphabetBound {β w C : ℝ}
    (hβ : 0 < β) (hw : 0 < w) (hC : 1 ≤ C) :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧
      ∀ (n r t b : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 →
        ε ≤ 1 / (PCP.logInputSize n) ^ β →
        (r : ℝ) ≤ 7 * PCP.logInputSize n →
        (t : ℝ) ≤ w * Real.log (32 * C / ε ^ 2) + w →
        (b : ℝ) ≤ r + 16 * t + 4 * C / ε + 23 →
        (64 * b ^ 513 : ℕ) ≤ D * (1 / ε) ^ q ∧
          (b ^ 128 : ℕ) ≤ D * (1 / ε) ^ q := by
  let T := w * (Real.log (32 * C) + 3)
  let B := 30 + 16 * T + 4 * C
  let s := max 1 (1 / β)
  have hC0 : 0 < C := by linarith
  have hcLog : 0 ≤ Real.log (32 * C) := Real.log_nonneg (by linarith)
  have hT : 0 < T := by dsimp [T]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hs1 : 1 ≤ s := le_max_left _ _
  have hsβ : 1 / β ≤ s := le_max_right _ _
  have hs : 0 < s := by linarith
  refine ⟨64 * B ^ 513 + B ^ 128, s * 513, by positivity, by positivity, ?_⟩
  intro n r t b ε hn hε hε1 hceiling hr ht hb
  let x := 1 / ε
  let ell := PCP.logInputSize n
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hε).mpr
    simp only [one_mul]
    exact hε1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hell1 : 1 ≤ ell := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    change 1 ≤ Real.log ((max n 2 : ℕ) : ℝ) / Real.log 2
    rw [max_eq_left hn, le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) hn2
  have hell : 0 < ell := by linarith
  have hellβ : ell ^ β ≤ x := by
    have hpos : 0 < ell ^ β := Real.rpow_pos_of_pos hell β
    apply (le_div_iff₀ hε).mpr
    calc
      ell ^ β * ε = ε * ell ^ β := mul_comm _ _
      _ ≤ 1 := (le_div_iff₀ hpos).mp hceiling
  have hellInv : ell ≤ x ^ (1 / β) := by
    have h := Real.rpow_le_rpow
      (Real.rpow_pos_of_pos hell β).le hellβ (by positivity : 0 ≤ 1 / β)
    rw [← Real.rpow_mul hell.le, mul_one_div_cancel hβ.ne', Real.rpow_one] at h
    exact h
  have hells : ell ≤ x ^ s :=
    hellInv.trans (Real.rpow_le_rpow_of_exponent_le hx1 hsβ)
  have hxs : x ≤ x ^ s := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ x ^ s := Real.rpow_le_rpow_of_exponent_le hx1 hs1
  have hxsp : 0 ≤ x ^ s := (Real.rpow_pos_of_pos hx s).le
  have hxS1 : 1 ≤ x ^ s := hx1.trans hxs
  have hlog : Real.log (32 * C / ε ^ 2) =
      Real.log (32 * C) + 2 * Real.log x := by
    dsimp [x]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_div one_ne_zero hε.ne', Real.log_one]
    ring
  have htx : (t : ℝ) ≤ T * x := by
    rw [hlog] at ht
    have hlogx := Real.log_le_self hx.le
    have hmul := mul_le_mul_of_nonneg_left hlogx hw.le
    have hconst := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hw.le hcLog)
    have hwconst := mul_le_mul_of_nonneg_left hx1 hw.le
    dsimp [T]
    nlinarith only [ht, hmul, hconst, hwconst]
  have hbxs : (b : ℝ) ≤ B * x ^ s := by
    have hr' := mul_le_mul_of_nonneg_left hells (by norm_num : (0 : ℝ) ≤ 7)
    have ht' := mul_le_mul_of_nonneg_left hxs hT.le
    have hc' := mul_le_mul_of_nonneg_left hxs (by positivity : 0 ≤ 4 * C)
    have hb' : (b : ℝ) ≤ (r : ℝ) + 16 * t + 4 * C * x + 23 := by
      simp only [x, mul_one_div]
      exact hb
    dsimp [B]
    nlinarith only [hb', hr, hr', htx, ht', hc', hxS1]
  have hpower (m : ℕ) : (b : ℝ) ^ m ≤ B ^ m * x ^ (s * (m : ℝ)) := by
    calc
      (b : ℝ) ^ m ≤ (B * x ^ s) ^ m := by gcongr
      _ = B ^ m * x ^ (s * (m : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hx.le s (m : ℝ), Real.rpow_natCast]
  have h513 := hpower 513
  have h128 := hpower 128
  have hxq : 0 ≤ x ^ (s * 513) := (Real.rpow_pos_of_pos hx _).le
  have hexp : x ^ (s * (128 : ℕ)) ≤ x ^ (s * (513 : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1
      (mul_le_mul_of_nonneg_left (by norm_num) hs.le)
  constructor
  · push_cast
    change 64 * (b : ℝ) ^ 513 ≤ (64 * B ^ 513 + B ^ 128) * x ^ (s * 513)
    calc
      64 * (b : ℝ) ^ 513 ≤ 64 * (B ^ 513 * x ^ (s * 513)) :=
        mul_le_mul_of_nonneg_left h513 (by norm_num)
      _ = (64 * B ^ 513) * x ^ (s * 513) := (mul_assoc _ _ _).symm
      _ ≤ (64 * B ^ 513 + B ^ 128) * x ^ (s * 513) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hxq
  · push_cast
    change (b : ℝ) ^ 128 ≤ (64 * B ^ 513 + B ^ 128) * x ^ (s * 513)
    calc
      (b : ℝ) ^ 128 ≤ B ^ 128 * x ^ (s * 128) := h128
      _ ≤ B ^ 128 * x ^ (s * 513) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (64 * B ^ 513 + B ^ 128) * x ^ (s * 513) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hxq

/-- Projection instances in the middle error band `1/n ≤ ε ≤ min 1 (1/(log n)^β)`, `n ≥ n0`, with
graph size at most `K · n^p`, left alphabet of size at most `2^(D·(1/ε)^q)` and right alphabet of
size at most `D·(1/ε)^q`, all constants fixed before `n` and `ε`. The instances have error
parameter `ε / 2`; the remaining factor two is used by the fair-bit sampling of
`theorem5Polynomial_middleBand_fairBits`. -/
theorem theorem5Polynomial_middleBand (β : ℝ) (hβ : 0 < β) :
    ∃ (n0 : ℕ) (K p D q : ℝ),
      0 < K ∧ 0 < p ∧ 0 < D ∧ 0 < q ∧
      ∀ (n : ℕ) (ε : ℝ), n0 ≤ n → 0 < ε → ε ≤ 1 →
        1 / (n : ℝ) ≤ ε → ε ≤ 1 / (PCP.logInputSize n) ^ β →
        ∀ φ : PCP.SizedThreeSAT n,
          ∃ I : Theorem10LabelCoverInstanceData.{0} φ (ε / 2),
            ((@Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
                @Fintype.card I.Edge I.fintypeEdge : ℕ) : ℝ) ≤ K * (n : ℝ) ^ p ∧
            (@Fintype.card I.SigmaA I.fintypeSigmaA : ℝ) ≤
              (2 : ℝ) ^ (D * (1 / ε) ^ q) ∧
            (@Fintype.card I.SigmaB I.fintypeSigmaB : ℝ) ≤
              D * (1 / ε) ^ q := by
  obtain ⟨r, n0, w, C, K, p, hw, hC, hK, hp, hr, hsource⟩ :=
    theorem5Polynomial_polynomialGraph
  obtain ⟨D, q, hD, hq, halphabets⟩ := theorem5Polynomial_alphabetBound hβ hw hC
  refine ⟨max 2 n0, K, p, D, q, hK, hp, hD, hq, ?_⟩
  intro n ε hn hε hε1 hfloor hceiling φ
  obtain ⟨t, _, ht, hsource⟩ := hsource ε hε hε1
  obtain ⟨b, hb, hsource⟩ := hsource n hn hfloor
  obtain ⟨hleftBits, hrightSize⟩ := halphabets n (r n) t b ε
    (le_trans (le_max_left _ _) hn) hε hε1 hceiling
    (hr n (le_trans (le_max_right _ _) hn)) ht hb
  obtain ⟨I, hgraph, hleft, hright⟩ := hsource φ
  refine ⟨I, hgraph, ?_, ?_⟩
  · calc
      (@Fintype.card I.SigmaA I.fintypeSigmaA : ℝ) ≤
          (2 : ℝ) ^ (64 * b ^ 513 : ℕ) := by exact_mod_cast hleft
      _ = (2 : ℝ) ^ ((64 * b ^ 513 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (D * (1 / ε) ^ q) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hleftBits
  · exact le_trans (by exact_mod_cast hright) hrightSize

end
end PCP.MRTwoQuery
