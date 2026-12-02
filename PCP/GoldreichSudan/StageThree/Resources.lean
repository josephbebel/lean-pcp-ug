import PCP.GoldreichSudan.StageThree.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative resource bounds for Stage III

This module converts the nested-ceiling sample counts of Lemma 4.12 into the logarithmic
randomness estimate used in Goldreich–Sudan Lemma 4.5. The main result is
`canonicalRandomness_family_bound`: when the first prover's question set has size
`m^{O(m)} · n^{2+O(1/m)}` and the answer length is `poly(m) · n^{1/(8m)}`, the Stage-III verifier
uses `(2 + O(1/m)) log n + O(m log m)` random bits.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

theorem clog_two_mul_le (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  calc
    a * b ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b :=
      Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)
    _ = 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := (Nat.pow_add _ _ _).symm

theorem cast_clog_two_le_logb_add_one (x : ℕ) (hx : 1 ≤ x) :
    (Nat.clog 2 x : ℝ) ≤ Real.logb 2 x + 1 := by
  rw [← Real.natCeil_logb_natCast]
  exact (Nat.ceil_lt_add_one
    (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hx))).le

theorem log_le_div_add_log {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log x ≤ x / t + Real.log t := by
  calc
    Real.log x = Real.log (x / t) + Real.log t := by
      rw [← Real.log_mul (div_ne_zero hx.ne' ht.ne') ht.ne']
      field_simp
    _ ≤ x / t + Real.log t := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx ht)
      linarith

theorem log_card_fin_two_pow_le (a : ℕ) :
    Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) ≤ a := by
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have ha0 : (0 : ℝ) ≤ a := by positivity
  nlinarith

theorem log_nat_le_clog_two_succ (q : ℕ) :
    Real.log q ≤ Nat.clog 2 (q + 1) := by
  by_cases hq : q = 0
  · simp [hq]
  have hqpos : (0 : ℝ) < q := by positivity
  have hqpow : q ≤ 2 ^ Nat.clog 2 (q + 1) :=
    (Nat.le_succ q).trans (Nat.le_pow_clog (by norm_num) (q + 1))
  calc
    Real.log q ≤ Real.log (2 ^ Nat.clog 2 (q + 1) : ℕ) := by
      apply Real.log_le_log hqpos
      exact_mod_cast hqpow
    _ = (Nat.clog 2 (q + 1) : ℝ) * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
    _ ≤ Nat.clog 2 (q + 1) := by
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hclog0 : (0 : ℝ) ≤ Nat.clog 2 (q + 1) := by positivity
      nlinarith

/-- An explicit `Nat.clog` bound on the Stage-III random-bit count `lemma412RandomBits` for
answer alphabets of size `2^a`, in terms of `|Q|`, `a` and the constant `lemma412Constant ε`. -/
theorem lemma412RandomBits_le_clogs (Q : Type*) [Fintype Q] (a : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    AbstractedVerifier.lemma412RandomBits Q (Fin (2 ^ a)) (Fin (2 ^ a)) (Fin (2 ^ a)) ε ≤
      Nat.clog 2 (Nat.ceil (AbstractedVerifier.lemma412Constant ε) *
          (2 + 2 * Nat.ceil (AbstractedVerifier.lemma412Constant ε))) +
        Nat.clog 2 (Fintype.card Q + 1) +
        2 * Nat.clog 2 (a + 1) + Nat.clog 2 (Nat.clog 2 (Fintype.card Q + 1) + 1) := by
  let c := AbstractedVerifier.lemma412Constant ε
  let cN := Nat.ceil c
  let q := Fintype.card Q
  let qlog := Nat.clog 2 (q + 1)
  let L := a + qlog + 1
  let K := cN * (2 + 2 * cN)
  have hcpos : 0 < c := AbstractedVerifier.lemma412Constant_pos hε
  have hcNpos : 0 < cN := Nat.ceil_pos.mpr hcpos
  have hcle : c ≤ cN := Nat.le_ceil c
  have hlogA : Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) ≤ a :=
    log_card_fin_two_pow_le a
  have hlogQ : Real.log (Fintype.card Q : ℝ) ≤ qlog := by
    simpa [q, qlog] using log_nat_le_clog_two_succ q
  have hLnonneg : (0 : ℝ) ≤ L := by positivity
  have houterFactor : 1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
      (Real.log (Fintype.card Q : ℝ)) ≤ L := by
    calc
      1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
          (Real.log (Fintype.card Q : ℝ)) ≤ 1 + ((a : ℝ) + qlog) := by
        gcongr
        exact max_le (hlogA.trans (le_add_of_nonneg_right (by positivity)))
          (hlogQ.trans (le_add_of_nonneg_left (by positivity)))
      _ = (L : ℕ) := by
        exact_mod_cast (show 1 + (a + qlog) = L by simp [L]; omega)
  have hlogA0 : 0 ≤ Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) := by
    apply Real.log_nonneg
    simp only [Fintype.card_fin]
    exact_mod_cast (pow_pos (by norm_num : 0 < (2 : ℕ)) a)
  have houterFactor0 : 0 ≤ 1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
      (Real.log (Fintype.card Q : ℝ)) := by
    have hmax0 : 0 ≤ max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
        (Real.log (Fintype.card Q : ℝ)) :=
      hlogA0.trans (le_max_left _ (Real.log (Fintype.card Q : ℝ)))
    linarith
  have hN : AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε ≤
      cN * (q + 1) * L := by
    unfold AbstractedVerifier.lemma412OuterSampleSize
    rw [Nat.ceil_le]
    change c * (q : ℝ) *
      (1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
        (Real.log (q : ℝ))) ≤ (cN * (q + 1) * L : ℕ)
    push_cast
    calc
      c * (q : ℝ) *
          (1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ)) (Real.log q)) ≤
        cN * q *
          (1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ)) (Real.log q)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcle (by positivity)) houterFactor0
      _ ≤ cN * (q + 1) *
          (1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ)) (Real.log q)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) houterFactor0
      _ ≤ cN * (q + 1) * L := by
            exact mul_le_mul_of_nonneg_left houterFactor (by positivity)
  have hBgeOne : (1 : ℝ) ≤ ((q + 1) * (a + 1) * L : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simp [L])
  have hqa : (q : ℝ) * Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) ≤
      ((q + 1) * (a + 1) * L : ℕ) := by
    calc
      (q : ℝ) * Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) ≤ q * a :=
        mul_le_mul_of_nonneg_left hlogA (by positivity)
      _ ≤ ((q + 1) * (a + 1) * L : ℕ) := by
        exact_mod_cast (calc
          q * a ≤ (q + 1) * (a + 1) := Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ a)
          _ ≤ (q + 1) * (a + 1) * L :=
            Nat.le_mul_of_pos_right _ (show 0 < L by simp [L]))
  have hNa :
      (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
          Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) ≤
        cN * ((q + 1) * (a + 1) * L : ℕ) := by
    calc
      (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
          Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) ≤
        (cN * (q + 1) * L : ℕ) * a :=
          mul_le_mul (by exact_mod_cast hN) hlogA (by positivity) (by positivity)
      _ ≤ cN * ((q + 1) * (a + 1) * L : ℕ) := by
        push_cast
        calc
          (cN : ℝ) * (q + 1) * L * a = cN * (q + 1) * a * L := by ring
          _ ≤ cN * (q + 1) * (a + 1) * L := by gcongr <;> norm_num
          _ = cN * ((q + 1) * (a + 1) * L) := by ring
  have hinner :
      AbstractedVerifier.lemma412InnerSampleCount Q (Fin (2 ^ a)) (Fin (2 ^ a))
          (Fin (2 ^ a)) ε ≤ K * (q + 1) * (a + 1) * L := by
    unfold AbstractedVerifier.lemma412InnerSampleCount
    rw [Nat.ceil_le]
    change c * (1 + (q : ℝ) * Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
      (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
        Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
      (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
        Real.log (Fintype.card (Fin (2 ^ a)) : ℝ)) ≤
      (K * (q + 1) * (a + 1) * L : ℕ)
    have hbracket :
        1 + (q : ℝ) * Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
          (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
            Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
          (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
            Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) ≤
          (2 + 2 * (cN : ℝ)) * ((q + 1) * (a + 1) * L : ℕ) := by
      nlinarith
    have hbracket0 : 0 ≤
        1 + (q : ℝ) * Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
          (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
            Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
          (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
            Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) := by positivity
    have hcbound :
        c * (1 + (q : ℝ) * Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
          (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
            Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
          (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
            Real.log (Fintype.card (Fin (2 ^ a)) : ℝ)) ≤
          cN * ((2 : ℝ) + 2 * cN) * ((q + 1) * (a + 1) * L : ℕ) := by
      calc
        c * (1 + (q : ℝ) * Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
            (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
              Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
            (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
              Real.log (Fintype.card (Fin (2 ^ a)) : ℝ)) ≤
            cN * (1 + (q : ℝ) * Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
              (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
                Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) +
              (AbstractedVerifier.lemma412OuterSampleSize Q (Fin (2 ^ a)) ε : ℝ) *
                Real.log (Fintype.card (Fin (2 ^ a)) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcle hbracket0
        _ ≤ cN * ((2 : ℝ) + 2 * cN) * ((q + 1) * (a + 1) * L : ℕ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hbracket (by positivity)
    exact hcbound.trans_eq (by simp only [K]; push_cast; ring)
  unfold AbstractedVerifier.lemma412RandomBits
  calc
    Nat.clog 2
        (AbstractedVerifier.lemma412InnerSampleCount Q (Fin (2 ^ a)) (Fin (2 ^ a))
          (Fin (2 ^ a)) ε) ≤ Nat.clog 2 (K * (q + 1) * (a + 1) * L) :=
      Nat.clog_mono_right 2 hinner
    _ ≤ Nat.clog 2 K + Nat.clog 2 (q + 1) + Nat.clog 2 (a + 1) + Nat.clog 2 L := by
      have h₁ := clog_two_mul_le (K * (q + 1) * (a + 1)) L
      have h₂ := clog_two_mul_le (K * (q + 1)) (a + 1)
      have h₃ := clog_two_mul_le K (q + 1)
      omega
    _ ≤ Nat.clog 2 K + Nat.clog 2 (q + 1) + 2 * Nat.clog 2 (a + 1) +
        Nat.clog 2 (qlog + 1) := by
      have hLprod : L ≤ (a + 1) * (qlog + 1) := by
        simp only [L]
        nlinarith
      have hclogL := (Nat.clog_mono_right 2 hLprod).trans
        (clog_two_mul_le (a + 1) (qlog + 1))
      omega
    _ = _ := by simp only [K, cN, c, q, qlog]

set_option maxHeartbeats 1200000 in
/-- The randomness bound of Lemma 4.5: if `|Q(n)| ≤ C (m+2)^{Cm} n^{2+C/m}` and
`ans(n) ≤ (m+2)^C n^{1/(8m)}`, then the canonical Stage-III verifier uses at most
`(2 + C'/m) log n + C' m log(m + 2)` random bits. -/
theorem canonicalRandomness_family_bound (Q : ℕ → Type*) [∀ n, Fintype (Q n)]
    (ans m : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) (hm : ∀ n, 1 ≤ m n)
    (hQ : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (Fintype.card (Q n) : ℝ) ≤
        C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ)) *
          (n : ℝ) ^ (2 + C / (m n : ℝ)))
    (hans : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ans n : ℝ) ≤
      ((m n : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (m n : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (AbstractedVerifier.lemma412RandomBits (Q n) (Fin (2 ^ ans n))
          (Fin (2 ^ ans n)) (Fin (2 ^ ans n)) ε : ℝ) ≤
        (2 + C / (m n : ℝ)) * PCP.logInputSize n +
          C * (m n : ℝ) * Real.log ((m n : ℝ) + 2) := by
  obtain ⟨CQ, hCQ, hQ⟩ := hQ
  obtain ⟨CA, hCA, hans⟩ := hans
  let logTwo := Real.log 2
  let logThree := Real.log 3
  let K := Nat.ceil (AbstractedVerifier.lemma412Constant ε) *
    (2 + 2 * Nat.ceil (AbstractedVerifier.lemma412Constant ε))
  let DQ := CQ / logTwo + (Real.log (CQ + 1) / logTwo + 1) / logThree
  let DA := CA / logTwo + 2 / logThree
  let DK := ((Nat.clog 2 K : ℝ) + 1) / logThree
  let R := 1 / (4 * logTwo) + Real.log 4 / logTwo + 1
  let DR := DQ / (4 * logTwo) + 1 / logTwo + R / logThree
  let C := 2 * CQ + DQ + 2 * DA + DK + DR + 4
  have hlogTwo : 0 < logTwo := Real.log_pos (by norm_num)
  have hlogTwoHalf : (1 : ℝ) / 2 < logTwo := by
    have h := Real.log_two_gt_d9
    simp only [logTwo]
    norm_num at h ⊢
    linarith
  have hlogThree : 0 < logThree := Real.log_pos (by norm_num)
  have hlogCQ : 0 < Real.log (CQ + 1) := Real.log_pos (by linarith)
  have hDQ : 0 < DQ := by
    simp only [DQ]
    positivity
  have hDA : 0 < DA := by simp only [DA]; positivity
  have hDK : 0 < DK := by simp only [DK]; positivity
  have hR : 0 < R := by simp only [R]; positivity
  have hDR : 0 < DR := by simp only [DR]; positivity
  refine ⟨C, by simp only [C]; positivity, ?_⟩
  intro n hn
  let mR : ℝ := m n
  let nR : ℝ := n
  let q := Fintype.card (Q n)
  let a := ans n
  let qlog := Nat.clog 2 (q + 1)
  have hmR : 1 ≤ mR := by
    simp only [mR]
    exact_mod_cast hm n
  have hmRpos : 0 < mR := lt_of_lt_of_le zero_lt_one hmR
  have hnR : 2 ≤ nR := by
    simp only [nR]
    exact_mod_cast hn
  have hnRpos : 0 < nR := by linarith
  have hlogM : logThree ≤ Real.log (mR + 2) := by
    apply Real.log_le_log (by norm_num)
    linarith
  have hlogMpos : 0 < Real.log (mR + 2) := hlogThree.trans_le hlogM
  have hmLog : logThree ≤ mR * Real.log (mR + 2) :=
    hlogM.trans (le_mul_of_one_le_left hlogMpos.le hmR)
  have hinput : PCP.logInputSize n = Real.log nR / logTwo := by
    simp [PCP.logInputSize, nR, logTwo, Nat.max_eq_left hn]
  have hinput0 : 0 ≤ PCP.logInputSize n := by
    rw [hinput]
    positivity
  have hqpow : 1 ≤ (mR + 2) ^ (CQ * mR) :=
    Real.one_le_rpow (by linarith) (mul_nonneg hCQ.le hmRpos.le)
  have hnqpow : 1 ≤ nR ^ (2 + CQ / mR) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hqProd : 1 ≤ (mR + 2) ^ (CQ * mR) * nR ^ (2 + CQ / mR) :=
    one_le_mul_of_one_le_of_one_le hqpow hnqpow
  have hqplus : (q + 1 : ℕ) ≤
      (CQ + 1) * (mR + 2) ^ (CQ * mR) * nR ^ (2 + CQ / mR) := by
    have hqn := hQ n hn
    change (q : ℝ) ≤ CQ * (mR + 2) ^ (CQ * mR) *
      nR ^ (2 + CQ / mR) at hqn
    exact_mod_cast (show (q : ℝ) + 1 ≤
      (CQ + 1) * (mR + 2) ^ (CQ * mR) * nR ^ (2 + CQ / mR) by nlinarith)
  have hlogQplus : Real.log (q + 1 : ℕ) ≤
      Real.log (CQ + 1) + CQ * mR * Real.log (mR + 2) +
        (2 + CQ / mR) * Real.log nR := by
    calc
      Real.log (q + 1 : ℕ) ≤
          Real.log ((CQ + 1) * (mR + 2) ^ (CQ * mR) *
            nR ^ (2 + CQ / mR)) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hqplus
      _ = Real.log (CQ + 1) + CQ * mR * Real.log (mR + 2) +
          (2 + CQ / mR) * Real.log nR := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by linarith : 0 < mR + 2), Real.log_rpow hnRpos]
  have hqclog : (qlog : ℝ) ≤ 2 * PCP.logInputSize n +
      CQ / mR * PCP.logInputSize n +
        DQ * mR * Real.log (mR + 2) := by
    have hc := cast_clog_two_le_logb_add_one (q + 1) (by omega)
    simp only [Real.logb, qlog] at hc
    have habs : Real.log (CQ + 1) / logTwo + 1 ≤
        ((Real.log (CQ + 1) / logTwo + 1) / logThree) *
          (mR * Real.log (mR + 2)) := by
      calc
        Real.log (CQ + 1) / logTwo + 1 =
            ((Real.log (CQ + 1) / logTwo + 1) / logThree) * logThree := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmLog (by positivity :
          0 ≤ (Real.log (CQ + 1) / logTwo + 1) / logThree)
    calc
      (qlog : ℝ) ≤ Real.log (q + 1 : ℕ) / logTwo + 1 := hc
      _ ≤ (Real.log (CQ + 1) + CQ * mR * Real.log (mR + 2) +
          (2 + CQ / mR) * Real.log nR) / logTwo + 1 := by gcongr
      _ = 2 * PCP.logInputSize n + CQ / mR * PCP.logInputSize n +
          CQ / logTwo * mR * Real.log (mR + 2) +
          (Real.log (CQ + 1) / logTwo + 1) := by rw [hinput]; field_simp; ring
      _ ≤ 2 * PCP.logInputSize n + CQ / mR * PCP.logInputSize n +
          DQ * mR * Real.log (mR + 2) := by
        simp only [DQ]
        nlinarith
  have haPow : 1 ≤ (mR + 2) ^ CA * nR ^ (1 / (8 * mR)) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact Real.one_le_rpow (by linarith) hCA.le
    · exact Real.one_le_rpow (by linarith) (by positivity)
  have haplus : (a + 1 : ℕ) ≤
      2 * ((mR + 2) ^ CA * nR ^ (1 / (8 * mR))) := by
    have han := hans n hn
    change (a : ℝ) ≤ (mR + 2) ^ CA * nR ^ (1 / (8 * mR)) at han
    exact_mod_cast (show (a : ℝ) + 1 ≤
      2 * ((mR + 2) ^ CA * nR ^ (1 / (8 * mR))) by nlinarith)
  have hlogAplus : Real.log (a + 1 : ℕ) ≤ Real.log 2 + CA * Real.log (mR + 2) +
      (1 / (8 * mR)) * Real.log nR := by
    calc
      Real.log (a + 1 : ℕ) ≤
          Real.log (2 * ((mR + 2) ^ CA * nR ^ (1 / (8 * mR)))) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast haplus
      _ = Real.log 2 + CA * Real.log (mR + 2) +
          (1 / (8 * mR)) * Real.log nR := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by linarith : 0 < mR + 2), Real.log_rpow hnRpos]
        ring
  have haclog : (Nat.clog 2 (a + 1) : ℝ) ≤
      (1 / (8 * mR)) * PCP.logInputSize n +
        DA * mR * Real.log (mR + 2) := by
    have hc := cast_clog_two_le_logb_add_one (a + 1) (by omega)
    simp only [Real.logb] at hc
    have habs : 2 ≤ (2 / logThree) * (mR * Real.log (mR + 2)) := by
      calc
        (2 : ℝ) = (2 / logThree) * logThree := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmLog
          (by positivity : 0 ≤ (2 : ℝ) / logThree)
    have hCAterm : CA / logTwo * Real.log (mR + 2) ≤
        CA / logTwo * (mR * Real.log (mR + 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact le_mul_of_one_le_left hlogMpos.le hmR
      · positivity
    calc
      (Nat.clog 2 (a + 1) : ℝ) ≤ Real.log (a + 1 : ℕ) / logTwo + 1 := hc
      _ ≤ (Real.log 2 + CA * Real.log (mR + 2) +
          (1 / (8 * mR)) * Real.log nR) / logTwo + 1 := by gcongr
      _ = (1 / (8 * mR)) * PCP.logInputSize n +
          CA / logTwo * Real.log (mR + 2) + 2 := by
        simp only [logTwo]
        rw [hinput]
        field_simp
        ring
      _ ≤ (1 / (8 * mR)) * PCP.logInputSize n +
          DA * mR * Real.log (mR + 2) := by
        simp only [DA]
        nlinarith [hCAterm]
  have hkclog : (Nat.clog 2 K : ℝ) ≤ DK * mR * Real.log (mR + 2) := by
    have hconst : (Nat.clog 2 K : ℝ) ≤ ((Nat.clog 2 K : ℝ) + 1) := by linarith
    calc
      (Nat.clog 2 K : ℝ) ≤ (Nat.clog 2 K : ℝ) + 1 := hconst
      _ = DK * logThree := by simp only [DK]; field_simp
      _ ≤ DK * (mR * Real.log (mR + 2)) := mul_le_mul_of_nonneg_left hmLog hDK.le
      _ = DK * mR * Real.log (mR + 2) := by ring
  have hzpos : (0 : ℝ) < qlog + 1 := by positivity
  have hlogZ := log_le_div_add_log hzpos (show (0 : ℝ) < 4 * mR by positivity)
  have hlogFourM : Real.log (4 * mR) = Real.log 4 + Real.log mR := by
    rw [Real.log_mul (by norm_num) hmRpos.ne']
  have hlogm_le : Real.log mR ≤ Real.log (mR + 2) :=
    Real.log_le_log hmRpos (by linarith)
  have hzbound : (qlog : ℝ) + 1 ≤
      2 * PCP.logInputSize n + CQ / mR * PCP.logInputSize n +
        DQ * mR * Real.log (mR + 2) + 1 := by linarith
  have hCQdiv : CQ / mR ≤ CQ := by
    apply (div_le_iff₀ hmRpos).2
    nlinarith [mul_le_mul_of_nonneg_left hmR hCQ.le]
  have hleadCoeff : 2 + CQ / mR ≤ 4 * logTwo * (2 + CQ) := by
    have hlogDen : (2 : ℝ) < 4 * logTwo := by nlinarith only [hlogTwoHalf]
    nlinarith [hCQdiv, hCQ]
  have hlead :
      (2 * PCP.logInputSize n + CQ / mR * PCP.logInputSize n) /
          (4 * mR) / logTwo ≤
        ((2 + CQ) / mR) * PCP.logInputSize n := by
    rw [div_div]
    apply (div_le_iff₀ (mul_pos (by positivity : 0 < 4 * mR) hlogTwo)).2
    calc
      2 * PCP.logInputSize n + CQ / mR * PCP.logInputSize n =
          (2 + CQ / mR) * PCP.logInputSize n := by ring
      _ ≤ (4 * logTwo * (2 + CQ)) * PCP.logInputSize n :=
        mul_le_mul_of_nonneg_right hleadCoeff hinput0
      _ = ((2 + CQ) / mR * PCP.logInputSize n) * (4 * mR * logTwo) := by
        field_simp [hmRpos.ne']
  have hzclog : (Nat.clog 2 (qlog + 1) : ℝ) ≤
      ((2 + CQ) / mR) * PCP.logInputSize n +
        DR * mR * Real.log (mR + 2) := by
    have hc := cast_clog_two_le_logb_add_one (qlog + 1) (by omega)
    simp only [Real.logb] at hc
    have hdiv := div_le_div_of_nonneg_right hzbound (by positivity : (0 : ℝ) ≤ 4 * mR)
    have hconst : R ≤ (R / logThree) * (mR * Real.log (mR + 2)) := by
      calc
        R = (R / logThree) * logThree := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmLog
          (by positivity : 0 ≤ R / logThree)
    calc
      (Nat.clog 2 (qlog + 1) : ℝ) ≤ Real.log (qlog + 1 : ℕ) / logTwo + 1 := hc
      _ ≤ (((qlog : ℝ) + 1) / (4 * mR) + Real.log (4 * mR)) / logTwo + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
          add_le_add_right (div_le_div_of_nonneg_right hlogZ hlogTwo.le) 1
      _ ≤ ((2 * PCP.logInputSize n +
          CQ / mR * PCP.logInputSize n +
          DQ * mR * Real.log (mR + 2) + 1) /
          (4 * mR) + (Real.log 4 + Real.log (mR + 2))) / logTwo + 1 := by
        rw [hlogFourM]
        gcongr
      _ ≤ ((2 + CQ) / mR) * PCP.logInputSize n +
          DR * mR * Real.log (mR + 2) := by
        simp only [DR]
        have hsourceExpand :
            ((2 * PCP.logInputSize n +
                  CQ / mR * PCP.logInputSize n +
                  DQ * mR * Real.log (mR + 2) + 1) /
                  (4 * mR) + (Real.log 4 + Real.log (mR + 2))) / logTwo + 1 =
              (2 * PCP.logInputSize n +
                  CQ / mR * PCP.logInputSize n) / (4 * mR) / logTwo +
                (DQ * mR * Real.log (mR + 2)) / (4 * mR) / logTwo +
                (1 / (4 * mR) / logTwo + Real.log 4 / logTwo + 1) +
                Real.log (mR + 2) / logTwo := by ring
        rw [hsourceExpand]
        have hDQterm : (DQ * mR * Real.log (mR + 2)) / (4 * mR) / logTwo =
            DQ / (4 * logTwo) * Real.log (mR + 2) := by
          field_simp [hmRpos.ne', hlogTwo.ne']
        have hDQterm' : (DQ * mR * Real.log (mR + 2)) / (4 * mR) / logTwo ≤
            DQ / (4 * logTwo) * (mR * Real.log (mR + 2)) := by
          rw [hDQterm]
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hlogMpos.le hmR) (by positivity)
        have honeTerm : (1 : ℝ) / (4 * mR) / logTwo ≤ 1 / (4 * logTwo) := by
          rw [div_div]
          apply one_div_le_one_div_of_le (by positivity : 0 < 4 * logTwo)
          have hmLogTwo := mul_le_mul_of_nonneg_right hmR hlogTwo.le
          nlinarith only [hmLogTwo]
        have hlogMterm : Real.log (mR + 2) / logTwo ≤
            (1 / logTwo) * (mR * Real.log (mR + 2)) := by
          calc
            Real.log (mR + 2) / logTwo =
                (1 / logTwo) * Real.log (mR + 2) := by ring
            _ ≤ (1 / logTwo) * (mR * Real.log (mR + 2)) := by
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left hlogMpos.le hmR) (by positivity)
        have hRsource : 1 / (4 * logTwo) + Real.log 4 / logTwo + 1 ≤ R := by
          simp only [R]
          exact le_rfl
        have htargetExpand :
            (DQ / (4 * logTwo) + 1 / logTwo + R / logThree) * mR *
                Real.log (mR + 2) =
              DQ / (4 * logTwo) * (mR * Real.log (mR + 2)) +
                (1 / logTwo) * (mR * Real.log (mR + 2)) +
                (R / logThree) * (mR * Real.log (mR + 2)) := by ring
        rw [htargetExpand]
        linarith only [hlead, hDQterm', honeTerm, hlogMterm, hRsource, hconst]
  have hraw := lemma412RandomBits_le_clogs (Q n) (ans n) ε hε
  change AbstractedVerifier.lemma412RandomBits (Q n) (Fin (2 ^ a)) (Fin (2 ^ a))
      (Fin (2 ^ a)) ε ≤ _ at hraw
  have hrawR :
      (AbstractedVerifier.lemma412RandomBits (Q n) (Fin (2 ^ a)) (Fin (2 ^ a))
        (Fin (2 ^ a)) ε : ℝ) ≤
      (Nat.clog 2 K : ℝ) + qlog + 2 * Nat.clog 2 (a + 1) +
        Nat.clog 2 (qlog + 1) := by exact_mod_cast hraw
  change (AbstractedVerifier.lemma412RandomBits (Q n) (Fin (2 ^ a))
    (Fin (2 ^ a)) (Fin (2 ^ a)) ε : ℝ) ≤ _
  have hleadCombine :
      2 * PCP.logInputSize n + CQ / mR * PCP.logInputSize n +
          2 * ((1 / (8 * mR)) * PCP.logInputSize n) +
          ((2 + CQ) / mR) * PCP.logInputSize n ≤
        (2 + C / mR) * PCP.logInputSize n := by
    have hcoeff : 2 * CQ + (9 : ℝ) / 4 ≤ C := by
      simp only [C]
      have hrest : 0 < DQ + 2 * DA + DK + DR := by positivity
      linarith
    calc
      2 * PCP.logInputSize n + CQ / mR * PCP.logInputSize n +
            2 * ((1 / (8 * mR)) * PCP.logInputSize n) +
            ((2 + CQ) / mR) * PCP.logInputSize n =
          (2 + (2 * CQ + 9 / 4) / mR) * PCP.logInputSize n := by
        field_simp [hmRpos.ne']
        ring
      _ ≤ (2 + C / mR) * PCP.logInputSize n := by
        gcongr
  have hmLog0 : 0 ≤ mR * Real.log (mR + 2) := mul_nonneg hmRpos.le hlogMpos.le
  have hconstCombine :
      DQ * mR * Real.log (mR + 2) +
          2 * (DA * mR * Real.log (mR + 2)) +
          DK * mR * Real.log (mR + 2) + DR * mR * Real.log (mR + 2) ≤
        C * mR * Real.log (mR + 2) := by
    calc
      DQ * mR * Real.log (mR + 2) +
            2 * (DA * mR * Real.log (mR + 2)) +
            DK * mR * Real.log (mR + 2) + DR * mR * Real.log (mR + 2) =
          (DQ + 2 * DA + DK + DR) * (mR * Real.log (mR + 2)) := by ring
      _ ≤ C * (mR * Real.log (mR + 2)) := by
        apply mul_le_mul_of_nonneg_right _ hmLog0
        simp only [C]
        nlinarith [hCQ, hDQ, hDA, hDK, hDR]
      _ = _ := by ring
  calc
    (AbstractedVerifier.lemma412RandomBits (Q n) (Fin (2 ^ a))
        (Fin (2 ^ a)) (Fin (2 ^ a)) ε : ℝ) ≤
      (Nat.clog 2 K : ℝ) + qlog + 2 * Nat.clog 2 (a + 1) +
        Nat.clog 2 (qlog + 1) := hrawR
    _ ≤ (2 + C / mR) * PCP.logInputSize n +
        C * mR * Real.log (mR + 2) := by
      simp only [C]
      linarith only [hqclog, haclog, hkclog, hzclog, hleadCombine, hconstCombine]

/-- A resource of size `O(log n + m log(m + 2))` is at most `C·(m + 2)^{C m}·n^{1/m}`: it is
absorbed by one `n^(1/m)` factor and the polynomial-in-`m` part of the Lemma-4.5 length
envelope. -/
theorem logarithmicResource_family_bound (x m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n)
    (hx : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (x n : ℝ) ≤
      C * (PCP.logInputSize n + (m n : ℝ) * Real.log ((m n : ℝ) + 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (x n : ℝ) ≤
      C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ)) *
        (n : ℝ) ^ (1 / (m n : ℝ)) := by
  obtain ⟨C₀, hC₀, hx⟩ := hx
  let D := C₀ * (2 / Real.log 3 + 1)
  let C := max D 2
  have hlogThree : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hD : 0 < D := by simp only [D]; positivity
  have hC : 0 < C := hD.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n hn
  let mR : ℝ := m n
  let nR : ℝ := n
  let M : ℝ := mR + 2
  have hmR : 1 ≤ mR := by
    simp only [mR]
    exact_mod_cast hm n
  have hmRpos : 0 < mR := zero_lt_one.trans_le hmR
  have hnR : 2 ≤ nR := by
    simp only [nR]
    exact_mod_cast hn
  have hnRone : 1 ≤ nR := by linarith
  have hM : 3 ≤ M := by simp only [M]; linarith
  have hMpos : 0 < M := by linarith
  have hlogM : Real.log 3 ≤ Real.log M :=
    Real.log_le_log (by norm_num) hM
  have hlogMpos : 0 < Real.log M := hlogThree.trans_le hlogM
  have hexp : 0 < (1 : ℝ) / mR := by positivity
  have hnpowOne : 1 ≤ nR ^ (1 / mR) := Real.one_le_rpow hnRone hexp.le
  have hlogNat := Real.log_natCast_le_rpow_div n hexp
  have hlogNat' : Real.log nR ≤ mR * nR ^ (1 / mR) := by
    simp only [nR] at hlogNat ⊢
    convert hlogNat using 1
    field_simp
  have hlogTwoHalf : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hinput : PCP.logInputSize n = Real.log nR / Real.log 2 := by
    simp [PCP.logInputSize, nR, Nat.max_eq_left hn]
  have hinputBound : PCP.logInputSize n ≤ 2 * mR * nR ^ (1 / mR) := by
    rw [hinput]
    have hlogNat0 : 0 ≤ Real.log nR := Real.log_nonneg (by linarith)
    have htwo : Real.log nR / Real.log 2 ≤ 2 * Real.log nR := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
      nlinarith
    exact htwo.trans (by nlinarith)
  have hfirst : 2 * mR * nR ^ (1 / mR) ≤
      (2 / Real.log 3) * (mR * Real.log M * nR ^ (1 / mR)) := by
    have hcoef : (2 : ℝ) ≤ (2 / Real.log 3) * Real.log M := by
      calc
        (2 : ℝ) = (2 / Real.log 3) * Real.log 3 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogM (by positivity)
    calc
      2 * mR * nR ^ (1 / mR) = 2 * (mR * nR ^ (1 / mR)) := by ring
      _ ≤ ((2 / Real.log 3) * Real.log M) *
          (mR * nR ^ (1 / mR)) :=
        mul_le_mul_of_nonneg_right hcoef
          (mul_nonneg hmRpos.le (Real.rpow_nonneg (by positivity) _))
      _ = (2 / Real.log 3) * (mR * Real.log M * nR ^ (1 / mR)) := by ring
  have hsecond : mR * Real.log M ≤ mR * Real.log M * nR ^ (1 / mR) := by
    exact le_mul_of_one_le_right (mul_nonneg hmRpos.le hlogMpos.le) hnpowOne
  have hxBound : (x n : ℝ) ≤ D * (mR * Real.log M) * nR ^ (1 / mR) := by
    have hxn := hx n hn
    change (x n : ℝ) ≤ C₀ *
      (PCP.logInputSize n + mR * Real.log M) at hxn
    calc
      (x n : ℝ) ≤ C₀ * (PCP.logInputSize n + mR * Real.log M) := hxn
      _ ≤ C₀ * ((2 / Real.log 3 + 1) *
          (mR * Real.log M * nR ^ (1 / mR))) := by
        gcongr
        nlinarith [hinputBound, hfirst, hsecond]
      _ = D * (mR * Real.log M) * nR ^ (1 / mR) := by
        simp only [D]
        ring
  have hmPow : mR ≤ M ^ mR := by
    calc
      mR ≤ M := by simp only [M]; linarith
      _ = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ mR := Real.rpow_le_rpow_of_exponent_le (by linarith) hmR
  have hlogPow : Real.log M ≤ M ^ mR := by
    have hlogLe : Real.log M ≤ M := by
      have := Real.log_le_sub_one_of_pos hMpos
      linarith
    have hMPow : M ≤ M ^ mR := by
      calc
        M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
        _ ≤ M ^ mR := Real.rpow_le_rpow_of_exponent_le (by linarith) hmR
    exact hlogLe.trans hMPow
  have hmLogPow : mR * Real.log M ≤ M ^ (2 * mR) := by
    calc
      mR * Real.log M ≤ M ^ mR * M ^ mR :=
        mul_le_mul hmPow hlogPow hlogMpos.le (Real.rpow_nonneg hMpos.le _)
      _ = M ^ (2 * mR) := by
        rw [← Real.rpow_add hMpos]
        congr 1
        ring
  have hpowMono : M ^ (2 * mR) ≤ M ^ (C * mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact mul_le_mul_of_nonneg_right (le_max_right D 2) hmRpos.le
  calc
    (x n : ℝ) ≤ D * (mR * Real.log M) * nR ^ (1 / mR) := hxBound
    _ ≤ C * M ^ (C * mR) * nR ^ (1 / mR) := by
      exact mul_le_mul
        (mul_le_mul (le_max_left D 2) (hmLogPow.trans hpowMono)
          (mul_nonneg hmRpos.le hlogMpos.le) hC.le)
        le_rfl (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = _ := by simp only [C, M, mR, nR]

end
end
end PCP.GoldreichSudan
