import PCP.MRTwoQuery.LowRegime.BandPGame
import PCP.MRTwoQuery.LowRegime.ErrorBands
import PCP.MRTwoQuery.Theorem67Prerequisites
import PCP.MRTwoQuery.Theorem10.QuantitativeBounds

/-!
# Band P of the Theorem-5 low regime as a verifier family

For a fixed `c > 0`, band P is `ε n ≤ n ^ (-c)`, stated as
`n ^ c ≤ inverseErrorScale (ε n)`. In Theorem 5 of Moshkovitz–Raz ("Two Query PCP with
Sub-Constant Error"), the low-regime bounds there have a factor `(1/ε) ^ size_p` that dominates
any fixed power of `n` (`theorem5lr_bandP_pow_le_envelope`). That is what the whole-proof
projection game `theorem5lrBandPGame` needs: its `A`-side alphabet is a full proof table for the
Theorem 7 verifier (`Theorem7LowErrorPCPFamily`), of `poly(n) · poly(1/ε)` bits.

The `B` side does not use the band condition: a local view has `queryCount · answerBits` bits,
and Theorem 7 gives `queryCount = O(log 1/ε)` and `answerBits = O(1)`, which is the bound
`rightAlphabet_C · errorLogScale (ε n)`. The size bound does not use it either, since
`|A| + |B| = 1 + |Rand|` and Theorem 7's `randomBits_bound` has the required form. The band
condition is used only in the left-alphabet bound.

Main result: `theorem5lr_bandP_verifierFamily`, a
`Theorem5LowRegimeBandVerifierFamily ε (fun n => n ^ c ≤ inverseErrorScale (ε n))`.
-/

namespace PCP.MRTwoQuery
section

open DHK

noncomputable section

/-! ### Scalar arithmetic -/

/-- `2 ^ (C * log y) = y ^ (C * log 2)`: both sides are `exp (C * log 2 * log y)`.
Used to convert the factors `2 ^ (C * errorLogScale ε)` and `2 ^ (C * theorem7LogLogScale n)` of
the Theorem 7 bounds into powers of `1/ε` and of `n`. -/
theorem theorem5lrbp_rpow_two_mul_log (C : ℝ) {y : ℝ} (hy : 0 < y) :
    Real.rpow 2 (C * Real.log y) = Real.rpow y (C * Real.log 2) := by
  show (2 : ℝ) ^ (C * Real.log y) = y ^ (C * Real.log 2)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_def_of_pos hy]
  ring_nf

/-- `2 ^ logInputSize n = n` for `n ≥ 2`. -/
theorem theorem5lrbp_rpow_two_logInputSize {n : ℕ} (hn : 2 ≤ n) :
    Real.rpow 2 (PCP.logInputSize n) = (n : ℝ) := by
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  have hdef : PCP.logInputSize n = Real.log (n : ℝ) / Real.log 2 := by
    show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.log (n : ℝ) / Real.log 2
    rw [hmax]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [hdef]
  show (2 : ℝ) ^ (Real.log (n : ℝ) / Real.log 2) = (n : ℝ)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    show Real.log 2 * (Real.log (n : ℝ) / Real.log 2) = Real.log (n : ℝ) by field_simp]
  exact Real.exp_log hn0

/-- `logInputSize n ≤ n` for `n ≥ 2`: from `n < 2 ^ n`. -/
theorem theorem5lrbp_logInputSize_le_self {n : ℕ} (hn : 2 ≤ n) :
    PCP.logInputSize n ≤ (n : ℝ) := by
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℕ) := by
    have : (n : ℕ) < 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (n : ℕ)) := Real.log_le_log hn0 hpow
      _ = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
  show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 ≤ (n : ℝ)
  rw [hmax, div_le_iff₀ hlog2]
  exact hlog

/-- The Theorem-7 error factor `2 ^ (C * errorLogScale ε)` is at most
`3 ^ (C log 2) * (1/ε) ^ (C log 2)`. -/
theorem theorem5lrbp_rpow_two_errorLogScale_le {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC : 0 ≤ C) :
    Real.rpow 2 (C * errorLogScale ε) ≤
      Real.rpow 3 (C * Real.log 2) *
        Real.rpow (PCP.inverseErrorScale ε) (C * Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hinv1 : (1 : ℝ) ≤ PCP.inverseErrorScale ε :=
    theorem10fa_inverseErrorScale_ge_one hε0 hε1
  have hy0 : (0 : ℝ) < PCP.inverseErrorScale ε + 2 := by linarith
  have heq : Real.rpow 2 (C * errorLogScale ε) =
      Real.rpow (PCP.inverseErrorScale ε + 2) (C * Real.log 2) :=
    theorem5lrbp_rpow_two_mul_log C hy0
  rw [heq]
  show (PCP.inverseErrorScale ε + 2) ^ (C * Real.log 2) ≤
    (3 : ℝ) ^ (C * Real.log 2) * PCP.inverseErrorScale ε ^ (C * Real.log 2)
  rw [← Real.mul_rpow (by norm_num) (le_trans zero_le_one hinv1)]
  exact Real.rpow_le_rpow hy0.le (by linarith) (mul_nonneg hC hlog2.le)

/-- The Theorem-7 loglog factor `2 ^ (C * theorem7LogLogScale n)` is at most
`3 ^ (C log 2) * n ^ (C log 2)`. -/
theorem theorem5lrbp_rpow_two_logLogScale_le {n : ℕ} {C : ℝ} (hn : 2 ≤ n) (hC : 0 ≤ C) :
    Real.rpow 2 (C * theorem7LogLogScale n) ≤
      Real.rpow 3 (C * Real.log 2) * Real.rpow (n : ℝ) (C * Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  have hle : PCP.logInputSize n ≤ (n : ℝ) := theorem5lrbp_logInputSize_le_self hn
  have hlogInput_nonneg : 0 ≤ PCP.logInputSize n := by
    have h2 : (2 : ℕ) ≤ Nat.max n 2 := le_max_right _ _
    show 0 ≤ Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2
    have : (1 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
    exact div_nonneg (Real.log_nonneg this) hlog2.le
  have hy0 : (0 : ℝ) < PCP.logInputSize n + 2 := by linarith
  have heq : Real.rpow 2 (C * theorem7LogLogScale n) =
      Real.rpow (PCP.logInputSize n + 2) (C * Real.log 2) :=
    theorem5lrbp_rpow_two_mul_log C hy0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_of_lt (Nat.lt_of_lt_of_le one_lt_two hn)
  rw [heq]
  show (PCP.logInputSize n + 2) ^ (C * Real.log 2) ≤
    (3 : ℝ) ^ (C * Real.log 2) * (n : ℝ) ^ (C * Real.log 2)
  rw [← Real.mul_rpow (by norm_num) (by linarith)]
  exact Real.rpow_le_rpow hy0.le (by linarith) (mul_nonneg hC hlog2.le)

/-! ### Alphabet cardinalities -/

/-- `logNatSize (2 ^ k) = k * log 2` once `k ≥ 1`. -/
theorem theorem5lrbp_logNatSize_two_pow {k : ℕ} (hk : 1 ≤ k) :
    PCP.logNatSize (2 ^ k) = (k : ℝ) * Real.log 2 := by
  have hmax : Nat.max (2 ^ k) 2 = 2 ^ k := by
    refine Nat.max_eq_left ?_
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  show Real.log ((Nat.max (2 ^ k) 2 : ℕ) : ℝ) = (k : ℝ) * Real.log 2
  rw [hmax]
  push_cast
  rw [Real.log_pow]

/-- A proof table has `2 ^ (answerBits * proofSize)` values. -/
theorem theorem5lrbp_card_queryProof (proofSize answerBits : ℕ) :
    Fintype.card (PCP.QueryProof proofSize answerBits) = 2 ^ (answerBits * proofSize) := by
  classical
  show Fintype.card (Fin proofSize → Fin (2 ^ answerBits)) = 2 ^ (answerBits * proofSize)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

/-- A local view has `2 ^ (answerBits * queryCount)` values. -/
theorem theorem5lrbp_card_localView (queryCount answerBits : ℕ) :
    Fintype.card (Fin queryCount → Fin (2 ^ answerBits)) = 2 ^ (answerBits * queryCount) := by
  classical
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

end

end
end PCP.MRTwoQuery

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK

/-! ### The band-P verifier -/

/--
**The band-P Theorem-5 verifier at input size `n`**: the whole-proof projection game
`theorem5lrBandPGame` on the `n`-th verifier of a Theorem 7 low-error PCP family. It has one
left vertex and one right vertex and one edge per random string.
-/
def theorem5lrBandPVerifier (ε : ℕ → ℝ) (T7 : Theorem7LowErrorPCPFamily.{0} ε) (n : ℕ) :
    Theorem5LowRegimeVerifier n (ε n) := by
  classical
  letI : Fintype (T7.Rand n) := T7.randFintype n
  have hne : Nonempty (T7.Rand n) := Fintype.card_pos_iff.mp (T7.randCard_pos n)
  letI : Nonempty (T7.Rand n) := hne
  exact
    { A := PUnit
      B := T7.Rand n
      SigmaA := PCP.QueryProof (T7.proofSize n) (T7.answerBits n)
      SigmaB := Fin (T7.queryCount n) → Fin (2 ^ T7.answerBits n)
      Rand := T7.Rand n
      fintypeA := inferInstance
      fintypeB := T7.randFintype n
      fintypeSigmaA := inferInstance
      fintypeSigmaB := inferInstance
      fintypeRand := T7.randFintype n
      decEqA := inferInstance
      decEqB := Classical.decEq _
      decEqSigmaB := inferInstance
      nonemptyRand := hne
      leftDegree := Fintype.card (T7.Rand n)
      rightDegree := 1
      leftDegree_pos := T7.randCard_pos n
      rightDegree_pos := one_pos
      graphOf := fun φ => theorem5lrBandPGame (T7.verifier n) φ
      left_regular := fun φ => theorem5lrBandPGame_leftRegular (T7.verifier n) φ
      right_regular := fun φ => theorem5lrBandPGame_rightRegular (T7.verifier n) φ
      completeness := fun φ hsat =>
        theorem5lrBandPGame_completelySatisfiable (T7.verifier n) φ
          (T7.completeness n φ ((T7.validProof_iff_satisfiable n φ).mpr hsat))
      soundness := fun φ hunsat =>
        theorem5lrBandPGame_valueAtMost (T7.verifier n) φ
          (fun h => hunsat ((T7.validProof_iff_satisfiable n φ).mp h)) (T7.soundness n) }

end

end
end PCP.MRTwoQuery

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK

variable (ε : ℕ → ℝ) (T7 : Theorem7LowErrorPCPFamily.{0} ε) (n : ℕ)

theorem theorem5lrBandPVerifier_cardA :
    (@Fintype.card (theorem5lrBandPVerifier ε T7 n).A
      (theorem5lrBandPVerifier ε T7 n).fintypeA) = 1 := rfl

theorem theorem5lrBandPVerifier_cardB :
    (@Fintype.card (theorem5lrBandPVerifier ε T7 n).B
      (theorem5lrBandPVerifier ε T7 n).fintypeB) =
      @Fintype.card (T7.Rand n) (T7.randFintype n) := rfl

theorem theorem5lrBandPVerifier_cardSigmaA :
    (@Fintype.card (theorem5lrBandPVerifier ε T7 n).SigmaA
      (theorem5lrBandPVerifier ε T7 n).fintypeSigmaA) =
      2 ^ (T7.answerBits n * T7.proofSize n) :=
  theorem5lrbp_card_queryProof _ _

theorem theorem5lrBandPVerifier_cardSigmaB :
    (@Fintype.card (theorem5lrBandPVerifier ε T7 n).SigmaB
      (theorem5lrBandPVerifier ε T7 n).fintypeSigmaB) =
      2 ^ (T7.answerBits n * T7.queryCount n) :=
  theorem5lrbp_card_localView _ _

end

end
end PCP.MRTwoQuery

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK

/-! ### Assembling the band-P family -/

/-- `logInputSize n` is nonnegative (its argument is stabilized at `max n 2 ≥ 2`). -/
theorem theorem5lrbp_logInputSize_nonneg (n : ℕ) : 0 ≤ PCP.logInputSize n := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  show 0 ≤ Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2
  have h1 : (1 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ Nat.max n 2 := le_trans (by norm_num) (le_max_right _ _)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) hlog2.le

/-- `theorem7LogLogScale n = log (logInputSize n + 2)` is nonnegative. -/
theorem theorem5lrbp_logLogScale_nonneg (n : ℕ) : 0 ≤ theorem7LogLogScale n := by
  have := theorem5lrbp_logInputSize_nonneg n
  exact Real.log_nonneg (by linarith)

/-- Invert the Theorem-7 randomness bound: `log x / log 2 ≤ X` gives `x ≤ 2 ^ X`. -/
theorem theorem5lrbp_le_rpow_two_of_logDiv_le {x X : ℝ} (hx : 0 < x)
    (h : Real.log x / Real.log 2 ≤ X) : x ≤ Real.rpow 2 X := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2] at h
  show x ≤ (2 : ℝ) ^ X
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ Real.exp (Real.log 2 * X) := Real.exp_le_exp.mpr (by linarith)

/-- `Cr * theorem7LogLogScale n` is `o(logInputSize n)`: `theorem7LogLogScale n ≤ 2 loglog n`
eventually, and `loglog n ≤ c' logInputSize n` eventually for every `c' > 0`. -/
theorem theorem5lrbp_overhead_sublog {Cr : ℝ} (hCr : 0 < Cr) (c' : ℝ) (hc' : 0 < c') :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Cr * theorem7LogLogScale n ≤ c' * PCP.logInputSize n := by
  obtain ⟨N1, hN1⟩ := theorem10hrq_theorem7LogLogScale_le_loglog_eventual
  obtain ⟨N2, hN2⟩ := theorem10hrq_logLog_le_c_logInputSize
    (c' := c' / (2 * Cr)) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  have hstep : Cr * theorem7LogLogScale n ≤ Cr * (2 * Real.log (Real.log n)) :=
    mul_le_mul_of_nonneg_left h1 hCr.le
  have hstep2 : Cr * (2 * Real.log (Real.log n)) ≤
      Cr * (2 * (c' / (2 * Cr) * PCP.logInputSize n)) := by
    have : (0 : ℝ) ≤ Cr * 2 := by positivity
    nlinarith [h2]
  have hfin : Cr * (2 * (c' / (2 * Cr) * PCP.logInputSize n)) =
      c' * PCP.logInputSize n := by
    field_simp
  linarith [hstep, hstep2, hfin.le, hfin.ge]

/--
**Band P.** For `c > 0`, any error schedule `ε` with `0 < ε n < 1` and any Theorem 7 low-error
PCP family at error `ε`, the whole-proof projection games form a Theorem-5 low-regime verifier
family on the band `n ^ c ≤ 1 / ε n`. The constants come from Theorem 7's bounds on randomness,
proof size, answer size and query count.

The band condition is used only in the left-alphabet bound, where the `A`-side alphabet (a whole
proof table, of `poly(n) · poly(1/ε)` bits) must fit under `leftAlphabet_C * (1/ε) ^ p`.
-/
theorem theorem5lr_bandP_verifierFamily {c : ℝ} (hc : 0 < c) (ε : ℕ → ℝ)
    (hε_pos : ∀ n : ℕ, 0 < ε n) (hε_lt_one : ∀ n : ℕ, ε n < 1)
    (T7 : Theorem7LowErrorPCPFamily.{0} ε) :
    Nonempty (Theorem5LowRegimeBandVerifierFamily ε
      (fun n => Real.rpow (n : ℝ) c ≤ PCP.inverseErrorScale (ε n))) := by
  classical
  obtain ⟨Cr, hCr_pos, hrand⟩ := T7.randomBits_bound
  obtain ⟨Cp, hCp_pos, hproof⟩ := T7.proofSize_bound
  obtain ⟨Ca, hCa_pos, hans⟩ := T7.answerBits_bound
  obtain ⟨Cq, hCq_pos, hquery⟩ := T7.queryCount_bound
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨{
    N := 0
    overhead := fun n => Cr * theorem7LogLogScale n
    overhead_nonneg := fun n => mul_nonneg hCr_pos.le (theorem5lrbp_logLogScale_nonneg n)
    overhead_sublog := fun c' hc' => theorem5lrbp_overhead_sublog hCr_pos c' hc'
    size_C := 1 + Real.rpow 3 (Cr * Real.log 2)
    size_p := Cr * Real.log 2
    size_C_pos := by
      have h3 : (0:ℝ) < Real.rpow 3 (Cr * Real.log 2) :=
        Real.rpow_pos_of_pos (by norm_num) _
      linarith
    size_p_nonneg := by positivity
    leftAlphabet_C := Ca * Real.log 2 * Real.rpow 9 (Cp * Real.log 2)
    leftAlphabet_p := (1 + Cp * Real.log 2) / c + Cp * Real.log 2
    leftAlphabet_C_pos :=
      mul_pos (mul_pos hCa_pos hlog2) (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 9) _)
    leftAlphabet_p_nonneg := by positivity
    rightAlphabet_C := Ca * Cq * Real.log 2
    rightAlphabet_C_pos := by positivity
    verifierOf := fun n _ _ _ => theorem5lrBandPVerifier ε T7 n
    size_bound := ?_
    leftAlphabet_bound := ?_
    rightAlphabet_bound := ?_ }⟩
  all_goals
    intro n _ h2 hb
  · -- size: `1 + |Rand n| ≤ (1 + 3 ^ p) * n * 2 ^ (Cr * LL n) * x ^ p`
    set x : ℝ := PCP.inverseErrorScale (ε n) with hx
    have hx1 : (1 : ℝ) ≤ x := theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hoh : (0 : ℝ) ≤ Cr * theorem7LogLogScale n :=
      mul_nonneg hCr_pos.le (theorem5lrbp_logLogScale_nonneg n)
    have hoh1 : (1 : ℝ) ≤ Real.rpow 2 (Cr * theorem7LogLogScale n) :=
      Real.one_le_rpow (by norm_num) hoh
    have hxp1 : (1 : ℝ) ≤ Real.rpow x (Cr * Real.log 2) :=
      Real.one_le_rpow hx1 (by positivity)
    -- the card of `Rand n`
    have hcardpos : (0 : ℝ) < ((@Fintype.card (T7.Rand n) (T7.randFintype n) : ℕ) : ℝ) := by
      exact_mod_cast T7.randCard_pos n
    have hR := theorem5lrbp_le_rpow_two_of_logDiv_le hcardpos (hrand n h2)
    -- split `2 ^ (a + b + c)`
    have hadd : ∀ a b : ℝ, Real.rpow 2 (a + b) = Real.rpow 2 a * Real.rpow 2 b :=
      fun a b => Real.rpow_add (by norm_num) a b
    have hsplit : Real.rpow 2
        (PCP.logInputSize n + Cr * theorem7LogLogScale n + Cr * errorLogScale (ε n)) =
        (n : ℝ) * Real.rpow 2 (Cr * theorem7LogLogScale n) *
          Real.rpow 2 (Cr * errorLogScale (ε n)) := by
      rw [hadd, hadd, theorem5lrbp_rpow_two_logInputSize h2]
    have herr := theorem5lrbp_rpow_two_errorLogScale_le (ε := ε n) (C := Cr)
      (hε_pos n) (hε_lt_one n) hCr_pos.le
    have hRle : ((@Fintype.card (T7.Rand n) (T7.randFintype n) : ℕ) : ℝ) ≤
        Real.rpow 3 (Cr * Real.log 2) *
          ((n : ℝ) * Real.rpow 2 (Cr * theorem7LogLogScale n) * Real.rpow x (Cr * Real.log 2)) := by
      rw [hsplit] at hR
      have hbase : (0 : ℝ) ≤ (n : ℝ) * Real.rpow 2 (Cr * theorem7LogLogScale n) := by positivity
      calc ((@Fintype.card (T7.Rand n) (T7.randFintype n) : ℕ) : ℝ)
          ≤ (n : ℝ) * Real.rpow 2 (Cr * theorem7LogLogScale n) *
              Real.rpow 2 (Cr * errorLogScale (ε n)) := hR
        _ ≤ (n : ℝ) * Real.rpow 2 (Cr * theorem7LogLogScale n) *
              (Real.rpow 3 (Cr * Real.log 2) * Real.rpow x (Cr * Real.log 2)) :=
            mul_le_mul_of_nonneg_left herr hbase
        _ = Real.rpow 3 (Cr * Real.log 2) *
              ((n : ℝ) * Real.rpow 2 (Cr * theorem7LogLogScale n) *
                Real.rpow x (Cr * Real.log 2)) := by ring
    have hA1 : (1 : ℝ) ≤ (n : ℝ) * Real.rpow 2 (Cr * theorem7LogLogScale n) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr hoh1)]
    have hone : (1 : ℝ) ≤ (n : ℝ) * Real.rpow 2 (Cr * theorem7LogLogScale n) *
        Real.rpow x (Cr * Real.log 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hxp1)]
    dsimp only
    rw [theorem5lrBandPVerifier_cardA, theorem5lrBandPVerifier_cardB]
    push_cast
    nlinarith [hRle, hone]
  · -- left alphabet
    set x : ℝ := PCP.inverseErrorScale (ε n) with hx
    have hx1 : (1 : ℝ) ≤ x := theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set q : ℝ := Cp * Real.log 2 with hq
    have hq0 : (0 : ℝ) ≤ q := by positivity
    have hk1 : 1 ≤ T7.answerBits n * T7.proofSize n :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
        (T7.answerBits_pos n).ne' (T7.proofSize_pos n).ne')
    dsimp only
    rw [theorem5lrBandPVerifier_cardSigmaA, theorem5lrbp_logNatSize_two_pow hk1]
    -- bound the exponent
    have hLL := theorem5lrbp_rpow_two_logLogScale_le (n := n) (C := Cp) h2 hCp_pos.le
    have hEL := theorem5lrbp_rpow_two_errorLogScale_le (ε := ε n) (C := Cp)
      (hε_pos n) (hε_lt_one n) hCp_pos.le
    have hx0' : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
    -- The band condition `n ^ c ≤ x` gives `n ≤ x ^ (1/c)`.
    have hnx : (n : ℝ) ≤ Real.rpow x (1 / c) := by
      have hstep : Real.rpow (Real.rpow (n : ℝ) c) (1 / c) ≤ Real.rpow x (1 / c) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hn0.le c) hb (by positivity)
      have hid : Real.rpow (Real.rpow (n : ℝ) c) (1 / c) = (n : ℝ) := by
        show ((n : ℝ) ^ c) ^ (1 / c) = (n : ℝ)
        rw [← Real.rpow_mul hn0.le, mul_one_div, div_self hc.ne', Real.rpow_one]
      rwa [hid] at hstep
    have hps : ((T7.proofSize n : ℕ) : ℝ) ≤
        Real.rpow 9 q * (Real.rpow x ((1 + q) / c + q)) := by
      have h := hproof n h2
      have hadd2 : Real.rpow 2 (Cp * theorem7LogLogScale n + Cp * errorLogScale (ε n)) =
          Real.rpow 2 (Cp * theorem7LogLogScale n) * Real.rpow 2 (Cp * errorLogScale (ε n)) :=
        Real.rpow_add (by norm_num) _ _
      rw [hadd2] at h
      have hstep : Real.rpow 2 (Cp * theorem7LogLogScale n) *
          Real.rpow 2 (Cp * errorLogScale (ε n)) ≤
          (Real.rpow 3 q * Real.rpow (n : ℝ) q) * (Real.rpow 3 q * Real.rpow x q) :=
        mul_le_mul hLL hEL (Real.rpow_nonneg (by norm_num) _)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hn0.le _))
      have hmr : ((3:ℝ) * 3) ^ q = (3:ℝ) ^ q * (3:ℝ) ^ q :=
        Real.mul_rpow (by norm_num) (by norm_num)
      have h9 : Real.rpow 3 q * Real.rpow 3 q = Real.rpow 9 q := by
        show (3:ℝ) ^ q * (3:ℝ) ^ q = (9:ℝ) ^ q
        rw [← hmr]; norm_num
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
      have hxq0 : (0 : ℝ) ≤ Real.rpow x q := Real.rpow_nonneg hx0.le _
      have hnq0 : (0 : ℝ) ≤ Real.rpow (n : ℝ) q := Real.rpow_nonneg hn0.le _
      have h3q0 : (0 : ℝ) ≤ Real.rpow 3 q * Real.rpow 3 q :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
      -- `n * n^q = n^(1+q) ≤ (x^(1/c))^(1+q) = x^((1+q)/c)`.
      have hn1q : (n : ℝ) * Real.rpow (n : ℝ) q = Real.rpow (n : ℝ) (1 + q) := by
        show (n : ℝ) * (n : ℝ) ^ q = (n : ℝ) ^ (1 + q)
        rw [Real.rpow_add hn0, Real.rpow_one]
      have hq1 : (0 : ℝ) ≤ 1 + q := by linarith
      have hpow : Real.rpow (n : ℝ) (1 + q) ≤ Real.rpow x ((1 + q) / c) := by
        have hstep2 : Real.rpow (n : ℝ) (1 + q) ≤ Real.rpow (Real.rpow x (1 / c)) (1 + q) :=
          Real.rpow_le_rpow hn0.le hnx hq1
        have hid2 : Real.rpow (Real.rpow x (1 / c)) (1 + q) = Real.rpow x ((1 + q) / c) := by
          show (x ^ (1 / c)) ^ (1 + q) = x ^ ((1 + q) / c)
          rw [← Real.rpow_mul hx0'.le]
          congr 1
          field_simp
        rwa [hid2] at hstep2
      have hxcomb : Real.rpow x ((1 + q) / c) * Real.rpow x q
          = Real.rpow x ((1 + q) / c + q) := by
        show x ^ ((1 + q) / c) * x ^ q = x ^ ((1 + q) / c + q)
        rw [← Real.rpow_add hx0']
      have hmono : (n : ℝ) * Real.rpow (n : ℝ) q * Real.rpow x q ≤
          Real.rpow x ((1 + q) / c) * Real.rpow x q := by
        rw [hn1q]
        exact mul_le_mul_of_nonneg_right hpow hxq0
      calc ((T7.proofSize n : ℕ) : ℝ)
          ≤ (n : ℝ) * (Real.rpow 2 (Cp * theorem7LogLogScale n) *
              Real.rpow 2 (Cp * errorLogScale (ε n))) := h
        _ ≤ (n : ℝ) * ((Real.rpow 3 q * Real.rpow (n : ℝ) q) *
              (Real.rpow 3 q * Real.rpow x q)) := mul_le_mul_of_nonneg_left hstep hn0.le
        _ = (Real.rpow 3 q * Real.rpow 3 q) *
              ((n : ℝ) * Real.rpow (n : ℝ) q * Real.rpow x q) := by ring
        _ ≤ (Real.rpow 3 q * Real.rpow 3 q) *
              (Real.rpow x ((1 + q) / c) * Real.rpow x q) :=
            mul_le_mul_of_nonneg_left hmono h3q0
        _ = Real.rpow 9 q * Real.rpow x ((1 + q) / c + q) := by rw [h9, hxcomb]
    have hab := hans n h2
    have habnn : (0 : ℝ) ≤ ((T7.answerBits n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpsnn : (0 : ℝ) ≤ ((T7.proofSize n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((T7.answerBits n * T7.proofSize n : ℕ) : ℝ) ≤
        Ca * (Real.rpow 9 q * Real.rpow x ((1 + q) / c + q)) := by
      push_cast
      exact mul_le_mul hab hps hpsnn hCa_pos.le
    calc ((T7.answerBits n * T7.proofSize n : ℕ) : ℝ) * Real.log 2
        ≤ (Ca * (Real.rpow 9 q * Real.rpow x ((1 + q) / c + q))) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hmul hlog2.le
      _ = Ca * Real.log 2 * Real.rpow 9 q * Real.rpow x ((1 + q) / c + q) := by ring
  · -- right alphabet
    have hk1 : 1 ≤ T7.answerBits n * T7.queryCount n :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
        (T7.answerBits_pos n).ne' (T7.queryCount_pos n).ne')
    dsimp only
    rw [theorem5lrBandPVerifier_cardSigmaB, theorem5lrbp_logNatSize_two_pow hk1]
    have hab := hans n h2
    have hqc := hquery n h2
    have hqcnn : (0 : ℝ) ≤ ((T7.queryCount n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((T7.answerBits n * T7.queryCount n : ℕ) : ℝ) ≤
        Ca * (Cq * errorLogScale (ε n)) := by
      push_cast
      exact mul_le_mul hab hqc hqcnn hCa_pos.le
    calc ((T7.answerBits n * T7.queryCount n : ℕ) : ℝ) * Real.log 2
        ≤ (Ca * (Cq * errorLogScale (ε n))) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hmul hlog2.le
      _ = Ca * Cq * Real.log 2 * errorLogScale (ε n) := by ring

end

end
end PCP.MRTwoQuery
