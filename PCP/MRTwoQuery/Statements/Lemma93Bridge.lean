import PCP.MRTwoQuery.Statements.Lemma92

/-!
# Lemma 9.3: the polynomial `q`, the composition, and the Definition 7.5 reader laws

The degree polynomial `q` of Lemma 9.3 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant
Error", and its degree-side consequences; the composition data (`Lemma93CompositionBridge`,
`Lemma93CompositionRealization`) from which the §9.3 output is obtained by Lemma 16.1; the
Definition 7.5 laws of the composed reader; and the §9.6-selected realization inputs. This file
is one of the modules re-exported by `PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### §9.3 polynomial `q` and the composition data

The §9.3 final RM-RR algorithm is the §16 composition (Lemma 8.8 / Lemma 16.1) of the
§9.1 outer RM-RR with the §9.2 inner RM-RPR. The paper's degree lower-bound polynomial
`q(k, log d, Δ)` is chosen so that the §9.1/§9.2 decoding-degree gaps hold; here we make the
explicit quartic choice and prove its `NatTernaryPolynomialBound`. -/

/-- The §9.3 degree lower-bound polynomial `q(k, log d, Δ) = (1 + k + log d + Δ)^4`.
It dominates the §9.1/§9.2 decoding-degree gaps `c₀·(k+1)d·log((k+1)d)` after the `o(1)`
normalization of the log-product. -/
def lemma93PolyQ (k logd Delta : ℕ) : ℕ := (1 + k + logd + Delta) ^ 4

/-- `lemma93PolyQ` is polynomially bounded with constant `1` and exponent `4`. -/
theorem lemma93PolyQ_polynomialBound : NatTernaryPolynomialBound lemma93PolyQ :=
  ⟨{ constant := 1
     exponent := 4
     constant_pos := by norm_num
     exponent_nonneg := by norm_num
     positive := fun k logd Delta => by
       unfold lemma93PolyQ; positivity
     bound := fun k logd Delta => by
       unfold lemma93PolyQ
       have hrpow : Real.rpow ((1 + k + logd + Delta : ℕ) : ℝ) (4 : ℝ)
             = ((1 + k + logd + Delta : ℕ) : ℝ) ^ (4 : ℕ) := by
         rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
         exact Real.rpow_natCast ((1 + k + logd + Delta : ℕ) : ℝ) 4
       rw [hrpow, one_mul]
       apply le_of_eq
       push_cast
       ring }⟩

/-! #### Lemma 9.3 degree-side consequences of the polynomial `q`

The paper chooses `q(k, log d, Delta)` so that both constructions apply: the first lower bound
lets Lemma 9.1 run, and the second lets Lemma 9.2 run on the outer target domain. The next
lemmas derive the concrete consequences of the explicit quartic `lemma93PolyQ`, including the
logarithmic domination estimates needed by the composition theorem.
-/

/-- The quartic `q` dominates the unreduced encoding-degree gap `(k+1)d ≤ d*q`. -/
theorem lemma93PolyQ_encodingDegree_gap_bound (k d Delta : ℕ) :
    (k + 1) * d ≤ d * lemma93PolyQ k (Nat.clog 2 (d + 2)) Delta := by
  let B := 1 + k + Nat.clog 2 (d + 2) + Delta
  have hkB : k + 1 ≤ B := by
    dsimp [B]
    omega
  have hBpos : 1 ≤ B := by
    dsimp [B]
    omega
  have hBpow : B ≤ B ^ (4 : ℕ) := by
    exact le_self_pow hBpos (by norm_num : (4 : ℕ) ≠ 0)
  calc
    (k + 1) * d = d * (k + 1) := by rw [Nat.mul_comm]
    _ ≤ d * B := Nat.mul_le_mul_left d hkB
    _ ≤ d * B ^ (4 : ℕ) := Nat.mul_le_mul_left d hBpow
    _ = d * lemma93PolyQ k (Nat.clog 2 (d + 2)) Delta := by
      simp [lemma93PolyQ, B, Nat.add_assoc]

/-- Elementary binary-growth bound used in Lemma 9.3's polynomial side estimates. -/
theorem lemma93_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k :=
  Nat.succ_le_iff.mpr k.lt_two_pow_self

/-- `(k+1)d` is bounded by the product of the binary budgets for `k` and `d`. -/
theorem lemma93_mul_succ_le_two_pow_add_clog (k d : ℕ) :
    (k + 1) * d ≤ 2 ^ (k + Nat.clog 2 (d + 2)) := by
  have hk : k + 1 ≤ 2 ^ k := lemma93_succ_le_two_pow k
  have hd : d ≤ 2 ^ Nat.clog 2 (d + 2) := by
    exact (by omega : d ≤ d + 2).trans
      (Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) (d + 2))
  calc
    (k + 1) * d ≤ 2 ^ k * 2 ^ Nat.clog 2 (d + 2) :=
      Nat.mul_le_mul hk hd
    _ = 2 ^ (k + Nat.clog 2 (d + 2)) := by rw [Nat.pow_add]

/-- Upper-log bound for the product appearing in the side conditions of Lemma 9.3. -/
theorem lemma93_clog_mul_succ_add_one_le (k d : ℕ) :
    Nat.clog 2 (((k + 1) * d) + 1) ≤ k + Nat.clog 2 (d + 2) + 1 := by
  let e := k + Nat.clog 2 (d + 2)
  have hmul : (k + 1) * d ≤ 2 ^ e := by
    simpa [e] using lemma93_mul_succ_le_two_pow_add_clog k d
  have hpow_pos : 1 ≤ 2 ^ e := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsucc : ((k + 1) * d) + 1 ≤ 2 ^ (e + 1) := by
    calc
      ((k + 1) * d) + 1 ≤ 2 ^ e + 2 ^ e := by omega
      _ = 2 ^ (e + 1) := by
        rw [Nat.pow_succ]
        ring
  exact Nat.clog_le_of_le_pow hsucc

/-- The cubic margin behind Lemma 9.3's quartic polynomial choice. -/
theorem lemma93_twelve_succ_le_cube (k : ℕ) :
    12 * (k + 1) ≤ (k + 3) ^ (3 : ℕ) := by
  induction k with
  | zero =>
      norm_num
  | succ k ih =>
      nlinarith [ih]

/-- The quartic budget dominates the linear-log product once the log variable is at least two. -/
theorem lemma93_quartic_dominates_linear_log_factor
    (k l Delta : ℕ) (hl : 2 ≤ l) :
    12 * (k + 1) * (k + l + 1) ≤ (1 + k + l + Delta) ^ (4 : ℕ) := by
  let A := 1 + k + l + Delta
  have hk3A : k + 3 ≤ A := by
    dsimp [A]
    omega
  have hlinA : k + l + 1 ≤ A := by
    dsimp [A]
    omega
  have hcube :
      12 * (k + 1) ≤ A ^ (3 : ℕ) := by
    exact (lemma93_twelve_succ_le_cube k).trans (Nat.pow_le_pow_left hk3A 3)
  calc
    12 * (k + 1) * (k + l + 1) ≤ A ^ (3 : ℕ) * A :=
      Nat.mul_le_mul hcube hlinA
    _ = A ^ (4 : ℕ) := by
      rw [show (4 : ℕ) = 3 + 1 by norm_num, Nat.pow_add, Nat.pow_one]

/-- **§9.3 composed target-dimension product bound.** The target-dimension argument
`(k_in+1)·d_in = (k+T+1)·4·⌈log₂((k+1)d+1)⌉` of the inner construction is `≤ 4(Ct+1)·P²·Q`
with `P = k+Δ+2`, `Q = ⌈log₂(d+2)⌉+2`, using `T(Δ) ≤ Ct·Δ` (`Δ ≥ 1`) and the split of `clog` of
a product (`lemma93_clog_mul_succ_add_one_le`). -/
theorem section96_target_dimension_arg_le
    (k d Delta T : ℕ) (Ct : ℝ) (hCt : 0 < Ct)
    (hT : (T : ℝ) ≤ Ct * (Delta : ℝ)) (hDelta : 1 ≤ Delta) :
    (((k + T + 1) * (4 * Nat.clog 2 ((k + 1) * d + 1)) : ℕ) : ℝ) ≤
      (4 * (Ct + 1)) * ((k + Delta + 2 : ℕ) : ℝ) ^ (2 : ℕ) *
        ((Nat.clog 2 (d + 2) + 2 : ℕ) : ℝ) := by
  set P : ℕ := k + Delta + 2 with hPdef
  set Q : ℕ := Nat.clog 2 (d + 2) + 2 with hQdef
  -- Nat: clog₂((k+1)d+1) ≤ k + clog₂(d+2) + 1 ≤ P + Q ≤ P·Q.
  have hclog : Nat.clog 2 ((k + 1) * d + 1) ≤ k + Nat.clog 2 (d + 2) + 1 :=
    lemma93_clog_mul_succ_add_one_le k d
  have hP2 : 2 ≤ P := by rw [hPdef]; omega
  have hQ2 : 2 ≤ Q := by rw [hQdef]; omega
  have hsumPQ : k + Nat.clog 2 (d + 2) + 1 ≤ P + Q := by rw [hPdef, hQdef]; omega
  have hPQ : P + Q ≤ P * Q := by nlinarith [hP2, hQ2]
  have hclogPQ : Nat.clog 2 ((k + 1) * d + 1) ≤ P * Q := le_trans hclog (le_trans hsumPQ hPQ)
  -- Real factor 1: (k+T+1) ≤ (Ct+1)·P.
  have hPr : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hPnn : (0 : ℝ) ≤ (P : ℝ) := by linarith
  have hQnn : (0 : ℝ) ≤ (Q : ℝ) := by linarith
  have hkPr : (k : ℝ) + 1 ≤ (P : ℝ) := by rw [hPdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) Delta, (by exact_mod_cast hDelta : (1:ℝ) ≤ (Delta:ℝ))]
  have hDr : (Delta : ℝ) ≤ (P : ℝ) := by rw [hPdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfac1 : (k : ℝ) + T + 1 ≤ (Ct + 1) * (P : ℝ) := by
    have hTle : (T : ℝ) ≤ Ct * (P : ℝ) :=
      le_trans hT (mul_le_mul_of_nonneg_left hDr (le_of_lt hCt))
    nlinarith [hkPr, hTle, hPnn, hCt]
  -- Real factor 2: 4·clog₂((k+1)d+1) ≤ 4·P·Q.
  have hfac2 : (4 : ℝ) * ((Nat.clog 2 ((k + 1) * d + 1) : ℕ) : ℝ) ≤ 4 * ((P : ℝ) * (Q : ℝ)) := by
    have : ((Nat.clog 2 ((k + 1) * d + 1) : ℕ) : ℝ) ≤ (P : ℝ) * (Q : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hclogPQ
      push_cast at this ⊢; linarith
    linarith
  have hkT1nn : (0 : ℝ) ≤ (k : ℝ) + T + 1 := by positivity
  have hfac1nn : (0 : ℝ) ≤ (Ct + 1) * (P : ℝ) := by positivity
  push_cast
  calc
    ((k : ℝ) + T + 1) * (4 * ((Nat.clog 2 ((k + 1) * d + 1) : ℕ) : ℝ))
        ≤ ((Ct + 1) * (P : ℝ)) * (4 * ((P : ℝ) * (Q : ℝ))) := by
          apply mul_le_mul hfac1 hfac2 (by positivity) hfac1nn
    _ = (4 * (Ct + 1)) * (P : ℝ) ^ (2 : ℕ) * (Q : ℝ) := by ring

/-- `logNatSize P = Real.log P` for `P ≥ 2` (the stabilization `max P 2` is inert). -/
theorem logNatSize_eq_log_of_two_le {P : ℕ} (hP : 2 ≤ P) :
    PCP.logNatSize P = Real.log (P : ℝ) := by
  unfold PCP.logNatSize
  rw [show P.max 2 = P from Nat.max_eq_left hP]

/-- **§9.3 composed target-dimension log absorption.** If `A ≤ Cf·P²·Q` with `P, Q ≥ 2` and
`Cf ≥ 1`, then `logNatSize A ≤ C·(logNatSize P + logNatSize Q)` for
`C = log Cf / log 2 + 2`. Used to turn the inner construction's target-dimension bound
`12·logNatSize((k_in+1)·d_in)` into the double-log form of §9.3. -/
theorem logNatSize_prod_absorb (A P Q : ℕ) (Cf : ℝ)
    (hCf : 1 ≤ Cf) (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (hA : (A : ℝ) ≤ Cf * (P : ℝ) ^ (2 : ℕ) * (Q : ℝ)) :
    PCP.logNatSize A ≤
      (Real.log Cf / Real.log 2 + 2) *
        (PCP.logNatSize P + PCP.logNatSize Q) := by
  have hPr : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hP0 : (0 : ℝ) < (P : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hCf0 : (0 : ℝ) < Cf := by linarith
  -- `Cf·P²·Q ≥ 2`, so it dominates the `max A 2` stabilizer.
  have hCfPQ_ge2 : (2 : ℝ) ≤ Cf * (P : ℝ) ^ (2 : ℕ) * (Q : ℝ) := by
    have hP2sq : (4 : ℝ) ≤ (P : ℝ) ^ (2 : ℕ) := by nlinarith [hPr]
    nlinarith [hCf, hP2sq, hQr, mul_nonneg (le_of_lt hCf0) (by positivity : (0:ℝ) ≤ (P:ℝ)^(2:ℕ))]
  have hmax_le : ((Nat.max A 2 : ℕ) : ℝ) ≤ Cf * (P : ℝ) ^ (2 : ℕ) * (Q : ℝ) := by
    rw [Nat.cast_max]
    exact max_le hA (by exact_mod_cast hCfPQ_ge2)
  have hmax_pos : (0 : ℝ) < ((Nat.max A 2 : ℕ) : ℝ) := by
    have : (2 : ℕ) ≤ Nat.max A 2 := le_max_right _ _
    have : (2 : ℝ) ≤ ((Nat.max A 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  -- log of the stabilized A ≤ log(Cf·P²·Q) = log Cf + 2 log P + log Q.
  have hlog_le : PCP.logNatSize A ≤
      Real.log Cf + 2 * Real.log (P : ℝ) + Real.log (Q : ℝ) := by
    unfold PCP.logNatSize
    calc
      Real.log (((Nat.max A 2 : ℕ) : ℝ))
          ≤ Real.log (Cf * (P : ℝ) ^ (2 : ℕ) * (Q : ℝ)) :=
            Real.log_le_log hmax_pos hmax_le
      _ = Real.log Cf + 2 * Real.log (P : ℝ) + Real.log (Q : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
  -- Convert logNatSize P/Q to log P/Q and absorb the constant `log Cf` into `(C)·log P`.
  rw [logNatSize_eq_log_of_two_le hP, logNatSize_eq_log_of_two_le hQ]
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogCf_nn : 0 ≤ Real.log Cf := Real.log_nonneg hCf
  -- `log Cf ≤ (log Cf / log 2)·log P` since `log 2 ≤ log P`.
  have hlog2_le_logP : Real.log 2 ≤ Real.log (P : ℝ) := Real.log_le_log (by norm_num) hPr
  have hconst : Real.log Cf ≤ (Real.log Cf / Real.log 2) * Real.log (P : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    nlinarith [hlogCf_nn, hlog2_le_logP, mul_nonneg hlogCf_nn (le_of_lt hlog2_pos)]
  refine le_trans hlog_le ?_
  have hCdiv_nn : 0 ≤ Real.log Cf / Real.log 2 := div_nonneg hlogCf_nn (le_of_lt hlog2_pos)
  nlinarith [hconst, hlogP_pos, hlogQ_pos, hCdiv_nn]

/-- The stabilized natural logarithm of `(k+1)d` is bounded by the binary product budget. -/
theorem lemma93_logNatSize_mul_le_clog_bound (k d : ℕ) (hd : 0 < d) :
    PCP.logNatSize ((k + 1) * d) ≤
      ((k + Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ) := by
  let e := k + Nat.clog 2 (d + 2) + 1
  have hprod : (k + 1) * d ≤ 2 ^ e := by
    have hmul := lemma93_mul_succ_le_two_pow_add_clog k d
    calc
      (k + 1) * d ≤ 2 ^ (k + Nat.clog 2 (d + 2)) := hmul
      _ ≤ 2 ^ e := by
        apply Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ))
        dsimp [e]
        omega
  have htwo : 2 ≤ 2 ^ e := by
    have hepos : 0 < e := by
      dsimp [e]
      omega
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ)) hepos
  have hmax : Nat.max ((k + 1) * d) 2 ≤ 2 ^ e := max_le hprod htwo
  have hlog_mono :
      Real.log (((Nat.max ((k + 1) * d) 2 : ℕ) : ℝ)) ≤
        Real.log (((2 ^ e : ℕ) : ℝ)) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hmax
  have hlog_pow :
      Real.log (((2 ^ e : ℕ) : ℝ)) = (e : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hlog2_le_one : Real.log 2 ≤ (1 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  calc
    PCP.logNatSize ((k + 1) * d) ≤ Real.log (((2 ^ e : ℕ) : ℝ)) := by
      unfold PCP.logNatSize
      exact hlog_mono
    _ = (e : ℝ) * Real.log 2 := hlog_pow
    _ ≤ (e : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left hlog2_le_one (by positivity)
    _ = (e : ℝ) := by ring
    _ = ((k + Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ) := by rfl

/--
The quartic `q` dominates the Lemma 9.1 decoding lower bound
`12 (k+1)d log((k+1)d)`.

This is the arithmetic content of the first displayed choice of `q` in the proof of
Lemma 9.3.  Its proof is a finite `clog`/real-log domination estimate, independent of
the reader geometry.
-/
theorem lemma93PolyQ_decoding_condition_bound (k d Delta : ℕ) :
    (12 : ℝ) * ((((k + 1) * d : ℕ) : ℝ)) *
        PCP.logNatSize ((k + 1) * d) ≤
      ((d * lemma93PolyQ k (Nat.clog 2 (d + 2)) Delta : ℕ) : ℝ) := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let l := Nat.clog 2 (d + 2)
    let B := 1 + k + l + Delta
    have hl : 2 ≤ l := by
      have hpow : 2 ^ 1 < d + 2 := by omega
      have hclog_pos :
          1 < Nat.clog 2 (d + 2) :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < (2 : ℕ))).2 hpow
      simpa [l] using Nat.succ_le_iff.mpr hclog_pos
    have hlog :
        PCP.logNatSize ((k + 1) * d) ≤ ((k + l + 1 : ℕ) : ℝ) := by
      simpa [l] using lemma93_logNatSize_mul_le_clog_bound k d hd
    have hpoly :
        12 * (k + 1) * (k + l + 1) ≤ B ^ (4 : ℕ) := by
      simpa [B] using lemma93_quartic_dominates_linear_log_factor k l Delta hl
    have hpoly_real :
        (12 : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + l + 1 : ℕ) : ℝ) ≤
          ((B ^ (4 : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast hpoly
    calc
      (12 : ℝ) * ((((k + 1) * d : ℕ) : ℝ)) *
          PCP.logNatSize ((k + 1) * d)
          ≤ (12 : ℝ) * ((((k + 1) * d : ℕ) : ℝ)) *
              ((k + l + 1 : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (d : ℝ) *
            ((12 : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + l + 1 : ℕ) : ℝ)) := by
            push_cast
            ring
      _ ≤ (d : ℝ) * ((B ^ (4 : ℕ) : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpoly_real (by positivity)
      _ = ((d * B ^ (4 : ℕ) : ℕ) : ℝ) := by
            norm_num [Nat.cast_mul, Nat.cast_pow]
      _ = ((d * lemma93PolyQ k (Nat.clog 2 (d + 2)) Delta : ℕ) : ℝ) := by
            simp [lemma93PolyQ, B, l, Nat.add_assoc]

/--
The quartic `q` dominates the §12 power-reduction degree gap for the Lemma 9.1
target `D₁` of dimension `4` and encoding degree `(k+1)d`.

This is the natural-number half of the first `q` choice in Lemma 9.3.
-/
theorem lemma93PolyQ_powerReduction_gap_bound (k d Delta : ℕ) :
    (4 * Nat.clog 2 (((k + 1) * d) + 1)) * ((k + 1) * d) ≤
      d * lemma93PolyQ k (Nat.clog 2 (d + 2)) Delta := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let l := Nat.clog 2 (d + 2)
    let B := 1 + k + l + Delta
    have hl : 2 ≤ l := by
      have hpow : 2 ^ 1 < d + 2 := by omega
      have hclog_pos :
          1 < Nat.clog 2 (d + 2) :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < (2 : ℕ))).2 hpow
      simpa [l] using Nat.succ_le_iff.mpr hclog_pos
    have hclog :
        Nat.clog 2 (((k + 1) * d) + 1) ≤ k + l + 1 := by
      simpa [l] using lemma93_clog_mul_succ_add_one_le k d
    have hquartic12 :
        12 * (k + 1) * (k + l + 1) ≤ B ^ (4 : ℕ) := by
      simpa [B] using lemma93_quartic_dominates_linear_log_factor k l Delta hl
    have hquartic4 :
        4 * (k + 1) * (k + l + 1) ≤ B ^ (4 : ℕ) := by
      exact (by
        gcongr
        norm_num : 4 * (k + 1) * (k + l + 1) ≤
          12 * (k + 1) * (k + l + 1)).trans hquartic12
    calc
      (4 * Nat.clog 2 (((k + 1) * d) + 1)) * ((k + 1) * d)
          ≤ (4 * (k + l + 1)) * ((k + 1) * d) := by
            exact Nat.mul_le_mul_right ((k + 1) * d) (Nat.mul_le_mul_left 4 hclog)
      _ = d * (4 * (k + 1) * (k + l + 1)) := by
            ring
      _ ≤ d * B ^ (4 : ℕ) := Nat.mul_le_mul_left d hquartic4
      _ = d * lemma93PolyQ k (Nat.clog 2 (d + 2)) Delta := by
            simp [lemma93PolyQ, B, l, Nat.add_assoc]

/-- Degree/log side conditions for the two constructions invoked in Lemma 9.3. -/
structure Lemma93ProducerDegreeSideConditions
    {profile : RightDegreeReductionProfile}
    (input : Lemma93FinalRMRRConstructionInput profile lemma93PolyQ) where
  decoding_condition :
    (input.source.decodingDegree : ℝ) ≥
      (12 : ℝ) *
        (((input.tupleArity + 1) * input.source.encodingDegree : ℕ) : ℝ) *
          PCP.logNatSize ((input.tupleArity + 1) * input.source.encodingDegree)
  encodingDegree_gap :
    (input.tupleArity + 1) * input.source.encodingDegree ≤ input.source.decodingDegree
  powerReduction_gap :
    powerReductionTargetDimension
        { fieldCard := input.source.fieldCard, dimension := 4
          encodingDegree := (input.tupleArity + 1) * input.source.encodingDegree
          decodingDegree := input.source.decodingDegree
          one_lt_fieldCard := input.source.one_lt_fieldCard
          encodingDegree_pos :=
            Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos
          encodingDegree_le_decodingDegree := encodingDegree_gap
          decodingDegree_lt_fieldCard := input.source.decodingDegree_lt_fieldCard } *
      ((input.tupleArity + 1) * input.source.encodingDegree) ≤
        input.source.decodingDegree
  c0_dimension_bound :
    ((4 * Nat.clog 2
        ((input.tupleArity + 1) * input.source.encodingDegree + 1) : ℕ) : ℝ) ≤
      (12 : ℝ) *
        PCP.logNatSize ((input.tupleArity + 1) * input.source.encodingDegree)

/--
The degree-side conditions of Lemma 9.3 from the input hypothesis `d' ≥ d*q(k, log d, Delta)`.

This is the formal version of the first displayed choice of `q` in the paper's proof; it
involves neither geometry nor list-decoding soundness.
-/
theorem lemma93ProducerDegreeSideConditions_of_input
    {profile : RightDegreeReductionProfile}
    (input : Lemma93FinalRMRRConstructionInput profile lemma93PolyQ) :
    Lemma93ProducerDegreeSideConditions input := by
  refine
    { decoding_condition := ?_
      encodingDegree_gap := ?_
      powerReduction_gap := ?_
      c0_dimension_bound := ?_ }
  · have hpoly := lemma93PolyQ_decoding_condition_bound
      input.tupleArity input.source.encodingDegree input.Delta
    have hdecode : ((input.source.encodingDegree *
        lemma93PolyQ input.tupleArity
          (Nat.clog 2 (input.source.encodingDegree + 2)) input.Delta : ℕ) : ℝ) ≤
        (input.source.decodingDegree : ℝ) := by
      exact_mod_cast input.decoding_condition
    exact hpoly.trans hdecode
  · exact le_trans
      (lemma93PolyQ_encodingDegree_gap_bound input.tupleArity
        input.source.encodingDegree input.Delta)
      input.decoding_condition
  · unfold powerReductionTargetDimension
    exact le_trans
      (lemma93PolyQ_powerReduction_gap_bound input.tupleArity
        input.source.encodingDegree input.Delta)
      input.decoding_condition
  · have hX :
        2 ≤ (input.tupleArity + 1) * input.source.encodingDegree := by
      have htuple : 2 ≤ input.tupleArity + 1 := by
        have hk := input.one_le_tupleArity
        omega
      have hdeg : 1 ≤ input.source.encodingDegree := by
        exact Nat.succ_le_of_lt input.source.encodingDegree_pos
      calc
        2 = 2 * 1 := by norm_num
        _ ≤ (input.tupleArity + 1) * input.source.encodingDegree :=
          Nat.mul_le_mul htuple hdeg
    exact section96_c0_dimension_bound_of_two_le
      ((input.tupleArity + 1) * input.source.encodingDegree) hX

/--
The source realization for Lemma 9.3 of Moshkovitz–Raz, as in the paper.
The lemma starts from a Reed-Muller domain `D = <F^m, F, RM_{≤d}, RM_{≤d'}>` and a subfield
`K ⊆ F`; it is not a statement about an arbitrary `FunctionDomain`.
-/
structure Lemma93FinalRMRRConstructionInputRealization
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma93FinalRMRRConstructionInput profile q) where
  K : Type
  F : Type
  [fieldK : Field K]
  [fieldF : Field F]
  [algebraKF : Algebra K F]
  [fintypeK : Fintype K]
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  subfieldCard_eq : Fintype.card K = input.subfieldCard
  fieldCard_eq : Fintype.card F = input.source.fieldCard
  sourceDomain_eq :
    input.sourceDomain =
      reedMullerFunctionDomain F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree

/-- Lemma 9.3 input with its finite-field Reed-Muller realization. -/
structure Lemma93FinalRMRRConstructionInputRealized
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ) where
  input : Lemma93FinalRMRRConstructionInput profile q
  realization : Lemma93FinalRMRRConstructionInputRealization input

/--
**§9.3 composition data.**

For a §9.3 input, this records the complete §16 (Lemma 8.8 / Lemma 16.1) composition input over
the §9.1 outer RM-RR and §9.2 inner RM-RPR graphs: the Def-7.5 tree data of the outer reader
(`RMRRTreeReaderData`), the inner RM-RPR, and the §16 geometric realization
(`Lemma161CompositionGeometry`) relating the two, together with the parameter-matching identities
that turn the resulting `Lemma161CompositionOutput` into the §9.3 output.

This is the §9.3 analogue of `Section18Realization`: the numeric §9.1/§9.2 outputs do not expose
the tree/codeword geometry, so it is recorded as explicit data. `lemma93_of_bridge` derives the
§9.3 output from it with no further assumptions. Constructing it over the reshaped graphs
requires the three §16 consistency laws `reading_consistency`, `satisfaction_consistency` and
`outerPartialCompletion`.
-/
structure Lemma93CompositionBridge
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ)
    (input : Lemma93FinalRMRRConstructionInput profile q) where
  /-- The §16 composition input over the §9.1/§9.2 graphs. -/
  composition : Lemma161CompositionInput
  /-- The §16 composition output for this input, i.e. Lemma 16.1
  (`lemma161_rmRightReader_composition`) applied to `composition`. Recording the output itself
  keeps the `sourceDomain` of the composed algorithm visible, which the bare
  `Lemma161CompositionOutput` record does not expose. -/
  composed : Lemma161CompositionOutput composition
  /-- The composed algorithm's source domain is the §9.3 source domain. In §16
  `composedDomain = outer.sourceDomain` definitionally, so this is the §9.1 source-domain
  identity; it is recorded here because the bare output record omits it. -/
  algorithm_sourceDomain_eq : composed.algorithm.sourceDomain = input.sourceDomain
  /-- The target domain of the composed (§9.3 final) algorithm is the target domain of the §9.2
  inner construction (`section16ComposedAlgorithm.targetDomain := inner.targetDomain`, via
  `Lemma161CompositionOutput.targetDomain_eq`). This is the target-side analogue of
  `algorithm_sourceDomain_eq`: with `lemma92_innerRMRPR_targetDomain_eq_rmCode` (the inner target
  is a Reed-Muller code domain) it identifies the target domain with the two-degree RM code domain
  required by the realization field `outerTargetDomain_eq_rmCode` in §9.5. -/
  algorithm_targetDomain_eq :
    composed.algorithm.targetDomain = composition.inner.targetDomain
  /-- The composed algorithm's RM source profile is the §9.3 source profile. -/
  sourceProfile_eq : composition.outer.source = input.source
  /-- The composition's target field is the §9.3 source field. -/
  target_fieldCard_eq : composition.inner.target.fieldCard = input.source.fieldCard
  /-- The composed target dimension equals its encoding degree (RM target). -/
  target_dimension_eq_encodingDegree :
    composition.inner.target.dimension = composition.inner.target.encodingDegree
  /-- The two power-reduction stages only decrease decoding degree. -/
  target_decodingDegree_le :
    composition.inner.target.decodingDegree ≤ input.source.decodingDegree
  /-- The §9.3-output target dimension satisfies `w ≥ 4` (the paper needs `w > 2`). -/
  target_dimension_ge_four : 4 ≤ composition.inner.target.dimension
  /-- The power-reduction lower bound `w ≥ 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉`
  (`4b = 4·⌈log₂((k+1)d+1)⌉`), needed by the §9.4 Hadamard-arity budget. -/
  target_dimension_ge_powerReduction :
    4 * Nat.clog 2
        ((input.tupleArity + profile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1) ≤
      composition.inner.target.dimension
  /-- The power-reduction value `w = 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉`, uniformly in the family. -/
  target_dimension_eq_powerReduction :
    composition.inner.target.dimension =
      4 * Nat.clog 2
        ((input.tupleArity + profile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1)
  /-- The §9.3 displayed `O(log(k+Δ)+log log d)` target-dimension bound. -/
  target_dimension_bound :
    ∃ C : ℝ, 0 < C ∧
      (composition.inner.target.dimension : ℝ) ≤
        C *
          (PCP.logNatSize (input.tupleArity + input.Delta + 2) +
            PCP.logNatSize
              (Nat.clog 2 (input.source.encodingDegree + 2) + 2))
  /-- The outer tuple arity is the §9.3 input's `k`. -/
  tupleArity_eq : composition.outer.tupleArity = input.tupleArity
  /-- The outer tuple count is the §9.3 input's tuple count. -/
  tupleCount_eq : composition.outer.tupleCount = input.tupleCount
  /-- Outer depth is `1` (the §9.1 RM-RR depth), so the composed depth is `2`. -/
  outer_depth_eq : composition.outer.params.depth = 1
  /-- Outer left degree is `T(Δ)^2` (the §9.1 RM-RR `degleft`). -/
  outer_degLeft_eq : composition.outer.params.degLeft = profile.T input.Delta ^ (2 : ℕ)
  /-- Outer right degree is `T(Δ)` (the §9.1 RM-RR `degright`). -/
  outer_degRight_eq : composition.outer.params.degRight = profile.T input.Delta
  /-- Inner left degree is `T(Δ)^2` (the §9.2 RM-RPR `degleft`). -/
  inner_degLeft_eq : composition.inner.params.degLeft = profile.T input.Delta ^ (2 : ℕ)
  /-- Inner right degree is `T(Δ)` (the §9.2 RM-RPR `degright`). -/
  inner_degRight_eq : composition.inner.params.degRight = profile.T input.Delta
  /-- The §9.3 displayed size bound. -/
  size_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) η *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (4 : ℕ)
  /-- The §9.3 displayed block bound. -/
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degLeft * composition.inner.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.tupleArity + Nat.clog 2 (input.source.encodingDegree + 2) +
              input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.source.fieldCard
  /-- The §9.3 five-term final `δ_min` witness, absorbing `lemma161DeltaMin`. -/
  deltaMin_bound :
    FinalRMRRDeltaBoundWitness
      (lemma161DeltaMin composition.b₁ composition.b₂
        composition.outer.quality.deltaMin composition.inner.quality.deltaMin
        composition.outer.target.decodingDegree composition.outer.target.fieldCard)
      input.source.decodingDegree input.tupleArity input.source.fieldCard
      input.subfieldCard input.source.dimension input.Delta
  /-- The §9.3 polynomial `l_max` witness, absorbing `lemma161ListMax`. -/
  listMax_polynomial :
    PolynomialListBoundWitness
      (fun δ => lemma161ListMax composition.b₁ composition.b₂
        composition.outer.quality.listMax.bound δ)

/--
**§9.3 composition realization datum.**

The §9.3 analogue of `Section18Realization`: the construction data for the §16 composition over
the reshaped §9.1/§9.2 graphs. It records the §16 composition input
`composition : Lemma161CompositionInput` (whose `outer` is the §9.1 RM-RR, `inner` the §9.2
RM-RPR, and `outerTree`/`innerTree`/`geometry` the Def-7.5 tree data and §16 geometric
realization built from `lemma91OuterTreeReader` / `lemma92InnerTreeReader` /
`lemma93CompositionGeometry`), together with the parameter-matching identities and numeric
bounds that tie it to the §9.3 input.

It does not contain the composition output: `lemma93_compositionBridge_of_realization` obtains it
from Lemma 16.1 (`lemma161_rmRightReader_composition`). The datum consists of construction data,
Def-7.5 data and geometry, and contains no soundness statement, as for the §9.1/§9.2
realizations. Constructing it requires the §16 geometry consistency laws, which are proved in
the geometry and tree-reader constructions.
-/
structure Lemma93CompositionRealization
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ)
    (input : Lemma93FinalRMRRConstructionInput profile q) where
  /-- The §16 composition input over the §9.1/§9.2 graphs. -/
  composition : Lemma161CompositionInput
  algorithm_sourceDomain_eq :
    (lemma161_rmRightReader_composition composition).some.algorithm.sourceDomain =
      input.sourceDomain
  sourceProfile_eq : composition.outer.source = input.source
  target_fieldCard_eq : composition.inner.target.fieldCard = input.source.fieldCard
  target_dimension_eq_encodingDegree :
    composition.inner.target.dimension = composition.inner.target.encodingDegree
  target_decodingDegree_le :
    composition.inner.target.decodingDegree ≤ input.source.decodingDegree
  target_dimension_ge_four : 4 ≤ composition.inner.target.dimension
  /-- The power-reduction lower bound `w ≥ 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉`
  (`4b = 4·⌈log₂((k+1)d+1)⌉`), needed by the §9.4 Hadamard-arity budget. -/
  target_dimension_ge_powerReduction :
    4 * Nat.clog 2
        ((input.tupleArity + profile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1) ≤
      composition.inner.target.dimension
  /-- The power-reduction value `w = 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉`, uniformly in the family. -/
  target_dimension_eq_powerReduction :
    composition.inner.target.dimension =
      4 * Nat.clog 2
        ((input.tupleArity + profile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1)
  target_dimension_bound :
    ∃ C : ℝ, 0 < C ∧
      (composition.inner.target.dimension : ℝ) ≤
        C *
          (PCP.logNatSize (input.tupleArity + input.Delta + 2) +
            PCP.logNatSize
              (Nat.clog 2 (input.source.encodingDegree + 2) + 2))
  tupleArity_eq : composition.outer.tupleArity = input.tupleArity
  tupleCount_eq : composition.outer.tupleCount = input.tupleCount
  outer_depth_eq : composition.outer.params.depth = 1
  outer_degLeft_eq : composition.outer.params.degLeft = profile.T input.Delta ^ (2 : ℕ)
  outer_degRight_eq : composition.outer.params.degRight = profile.T input.Delta
  inner_degLeft_eq : composition.inner.params.degLeft = profile.T input.Delta ^ (2 : ℕ)
  inner_degRight_eq : composition.inner.params.degRight = profile.T input.Delta
  size_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) η *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (4 : ℕ)
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degLeft * composition.inner.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.tupleArity + Nat.clog 2 (input.source.encodingDegree + 2) +
              input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.source.fieldCard
  deltaMin_bound :
    FinalRMRRDeltaBoundWitness
      (lemma161DeltaMin composition.b₁ composition.b₂
        composition.outer.quality.deltaMin composition.inner.quality.deltaMin
        composition.outer.target.decodingDegree composition.outer.target.fieldCard)
      input.source.decodingDegree input.tupleArity input.source.fieldCard
      input.subfieldCard input.source.dimension input.Delta
  listMax_polynomial :
    PolynomialListBoundWitness
      (fun δ => lemma161ListMax composition.b₁ composition.b₂
        composition.outer.quality.listMax.bound δ)

/--
**§9.3 composition data from a realization.**

Given the §9.3 composition realization datum, build the §9.3 composition data by obtaining the
§16 composition output from Lemma 16.1 (`lemma161_rmRightReader_composition`) and copying the
recorded matching identities. The output is derived from `composition`, not assumed. -/
noncomputable def lemma93_compositionBridge_of_realization
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    {input : Lemma93FinalRMRRConstructionInput profile q}
    (realization : Lemma93CompositionRealization profile q input) :
    Lemma93CompositionBridge profile q input where
  composition := realization.composition
  -- Use the composed output for the fixed geometry (with the concrete
  -- `section16ComposedTreeReader`), not one obtained by `Classical.choice`, so that §9.5 can read
  -- the composed tree-reader geometry off the §9.3 output.
  composed := lemma161CompositionOutput_det realization.composition
  algorithm_sourceDomain_eq := by
    -- `algorithm_sourceDomain_eq` carried by the realization is stated against the `.some`
    -- output's `sourceDomain`; both are `outer.sourceDomain` by the §16 `sourceDomain_eq`
    -- (`rfl`), so the source domain of the determined output matches the input's.
    have hdet : (lemma161CompositionOutput_det realization.composition).algorithm.sourceDomain =
        realization.composition.outer.sourceDomain :=
      (lemma161CompositionOutput_det realization.composition).sourceDomain_eq
    rw [hdet]
    have hsome : (lemma161_rmRightReader_composition realization.composition).some.algorithm.sourceDomain =
        realization.composition.outer.sourceDomain :=
      (lemma161_rmRightReader_composition realization.composition).some.sourceDomain_eq
    rw [← hsome]
    exact realization.algorithm_sourceDomain_eq
  algorithm_targetDomain_eq :=
    (lemma161CompositionOutput_det realization.composition).targetDomain_eq
  sourceProfile_eq := realization.sourceProfile_eq
  target_fieldCard_eq := realization.target_fieldCard_eq
  target_dimension_eq_encodingDegree := realization.target_dimension_eq_encodingDegree
  target_decodingDegree_le := realization.target_decodingDegree_le
  target_dimension_ge_four := realization.target_dimension_ge_four
  target_dimension_ge_powerReduction := realization.target_dimension_ge_powerReduction
  target_dimension_eq_powerReduction := realization.target_dimension_eq_powerReduction
  target_dimension_bound := realization.target_dimension_bound
  tupleArity_eq := realization.tupleArity_eq
  tupleCount_eq := realization.tupleCount_eq
  outer_depth_eq := realization.outer_depth_eq
  outer_degLeft_eq := realization.outer_degLeft_eq
  outer_degRight_eq := realization.outer_degRight_eq
  inner_degLeft_eq := realization.inner_degLeft_eq
  inner_degRight_eq := realization.inner_degRight_eq
  size_bound := realization.size_bound
  block_bound := realization.block_bound
  deltaMin_bound := realization.deltaMin_bound
  listMax_polynomial := realization.listMax_polynomial

/-- **The §9.3 output obtained from the composition data.** The
`Lemma93FinalRMRRConstructionOutput` itself (not wrapped in `Nonempty`), whose `algorithm` is
the composed algorithm of the data (`bridge.composed.algorithm = section16ComposedAlgorithm …`).
Keeping it transparent lets §9.5 pair it with the concrete composed tree reader. -/
noncomputable def lemma93_output_ofBridge
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    {input : Lemma93FinalRMRRConstructionInput profile q}
    (bridge : Lemma93CompositionBridge profile q input) :
    Lemma93FinalRMRRConstructionOutput profile q input := by
  let out := bridge.composed
  refine {
    algorithm := out.algorithm
    sourceDomain_eq := bridge.algorithm_sourceDomain_eq
    source_eq := ?_
    target_fieldCard_eq := ?_
    target_dimension_eq_encodingDegree := ?_
    target_decodingDegree_le := ?_
    target_dimension_ge_four := ?_
    target_dimension_ge_powerReduction := ?_
    target_dimension_eq_powerReduction := ?_
    target_dimension_bound := ?_
    tupleArity_eq := ?_
    tupleCount_eq := ?_
    depth_eq := ?_
    degLeft_eq := ?_
    degRight_eq := ?_
    size_bound := ?_
    block_bound := ?_
    deltaMin_bound := ?_
    listMax_polynomial := ?_ }
  · rw [out.source_eq]; exact bridge.sourceProfile_eq
  · rw [out.target_eq]; exact bridge.target_fieldCard_eq
  · rw [out.target_eq]; exact bridge.target_dimension_eq_encodingDegree
  · rw [out.target_eq]; exact bridge.target_decodingDegree_le
  · rw [out.target_eq]; exact bridge.target_dimension_ge_four
  · rw [out.target_eq]; exact bridge.target_dimension_ge_powerReduction
  · rw [out.target_eq]; exact bridge.target_dimension_eq_powerReduction
  · rw [out.target_eq]; exact bridge.target_dimension_bound
  · rw [out.tupleArity_eq]; exact bridge.tupleArity_eq
  · rw [out.tupleCount_eq]; exact bridge.tupleCount_eq
  · rw [out.depth_eq, bridge.outer_depth_eq]
  · rw [out.degLeft_eq, bridge.outer_degLeft_eq, bridge.inner_degLeft_eq]; ring
  · rw [out.degRight_eq, bridge.outer_degRight_eq, bridge.inner_degRight_eq]; ring
  · obtain ⟨C, η, hC, hη, hle⟩ := bridge.size_bound
    refine ⟨C, η, hC, hη, ?_⟩
    refine le_trans ?_ hle
    have hsize : out.algorithm.params.size ≤
        bridge.composition.outer.params.size * bridge.composition.inner.params.size :=
      out.size_le
    exact_mod_cast Nat.cast_le.2 hsize
  · obtain ⟨C, c, hC, hc, hle⟩ := bridge.block_bound
    refine ⟨C, c, hC, hc, ?_⟩
    rw [out.block_eq]; exact hle
  · refine
      { constant := bridge.deltaMin_bound.constant
        fieldExponent := bridge.deltaMin_bound.fieldExponent
        deltaExponent := bridge.deltaMin_bound.deltaExponent
        subfieldExponent := bridge.deltaMin_bound.subfieldExponent
        degreeExponent := bridge.deltaMin_bound.degreeExponent
        finalDeltaExponent := bridge.deltaMin_bound.finalDeltaExponent
        dimensionExponentK := bridge.deltaMin_bound.dimensionExponentK
        dimensionExponentF := bridge.deltaMin_bound.dimensionExponentF
        constant_pos := bridge.deltaMin_bound.constant_pos
        fieldExponent_pos := bridge.deltaMin_bound.fieldExponent_pos
        deltaExponent_pos := bridge.deltaMin_bound.deltaExponent_pos
        subfieldExponent_pos := bridge.deltaMin_bound.subfieldExponent_pos
        degreeExponent_pos := bridge.deltaMin_bound.degreeExponent_pos
        finalDeltaExponent_pos := bridge.deltaMin_bound.finalDeltaExponent_pos
        dimensionExponentK_nonneg := bridge.deltaMin_bound.dimensionExponentK_nonneg
        dimensionExponentF_nonneg := bridge.deltaMin_bound.dimensionExponentF_nonneg
        bound := ?_ }
    rw [out.deltaMin_eq]; exact bridge.deltaMin_bound.bound
  · have hlm : ∀ δ, out.algorithm.quality.listMax.bound δ =
        lemma161ListMax bridge.composition.b₁ bridge.composition.b₂
          bridge.composition.outer.quality.listMax.bound δ := out.listMax_eq
    have hpoly := bridge.listMax_polynomial
    -- rewrite the polynomial witness along the listMax identity
    refine ⟨hpoly.constant, hpoly.exponent, hpoly.constant_pos, hpoly.exponent_nonneg,
      fun δ hδ0 hδ1 => ?_⟩
    rw [hlm δ]; exact hpoly.bound δ hδ0 hδ1

/-- The §9.3 output in `Nonempty` form, from `lemma93_output_ofBridge`. -/
theorem lemma93_of_bridge
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    {input : Lemma93FinalRMRRConstructionInput profile q}
    (bridge : Lemma93CompositionBridge profile q input) :
    Nonempty (Lemma93FinalRMRRConstructionOutput profile q input) :=
  ⟨lemma93_output_ofBridge bridge⟩

/-- **The algorithm of the §9.3 output is the composed algorithm of the data.** `rfl`, since
`lemma93_output_ofBridge` sets `algorithm := bridge.composed.algorithm`. This lets §9.5 use the
concrete composed tree reader (`bridge.composed.outputTree`) as a reader over
`(lemma93_output_ofBridge bridge).algorithm`. -/
theorem lemma93_output_ofBridge_algorithm_eq
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    {input : Lemma93FinalRMRRConstructionInput profile q}
    (bridge : Lemma93CompositionBridge profile q input) :
    (lemma93_output_ofBridge bridge).algorithm = bridge.composed.algorithm :=
  rfl

/-! ### The four composed Def-7.5 laws on the §9.3 output

`lemma161CompositionOutput_det composition` is `Section16CompositionOutput.toLemma161
(section16CompositionOutput inputS16 geomS16)` (with `inputS16 = ofLemma161 composition`,
`geomS16 = Section16Geometry.ofInput inputS16`). Its `algorithm`/`outputTree` are those of
`section16CompositionOutput` by `rfl`, so the four §16 composed laws
(`section16CompositionOutput_*Law`) apply unchanged. The inner laws are the §9.2 laws
(`lemma92InnerTreeReader_for_*`) on the composition's `innerTree`; the reconstruction law also
uses the path-interpolation existence of Prop 18.4. -/

/-- The §16 geometry behind the determined §9.3 output. -/
noncomputable def lemma93_detGeometry (composition : Lemma161CompositionInput) :
    Section16Geometry (Section16CompositionInput.ofLemma161 composition) :=
  Section16Geometry.ofInput (Section16CompositionInput.ofLemma161 composition)

/-- The determined §9.3 output's composed reader exposes the Def-7.5(1) graph-label eval law. -/
theorem lemma161CompositionOutput_det_graphLabelEvalLaw (composition : Lemma161CompositionInput)
    (hInnerGL :
      RMRPRTreeReaderGraphLabelEvalLaw composition.inner composition.innerTree) :
    RMRRTreeReaderGraphLabelEvalLaw (lemma161CompositionOutput_det composition).algorithm
      (lemma161CompositionOutput_det composition).outputTree :=
  section16CompositionOutput_graphLabelEvalLaw
    (Section16CompositionInput.ofLemma161 composition)
    (lemma93_detGeometry composition) hInnerGL

/-- The determined §9.3 output's composed reader exposes the Def-7.5(3) leafProj surjectivity. -/
theorem lemma161CompositionOutput_det_leafProjSurjective (composition : Lemma161CompositionInput)
    (hInnerSurj :
      RMRPRTreeReaderLeafProjSurjective composition.inner composition.innerTree) :
    RMRRTreeReaderLeafProjSurjective (lemma161CompositionOutput_det composition).algorithm
      (lemma161CompositionOutput_det composition).outputTree :=
  section16CompositionOutput_leafProjSurjective
    (Section16CompositionInput.ofLemma161 composition)
    (lemma93_detGeometry composition) hInnerSurj

/-- The determined §9.3 output's composed reader exposes the Def-7.5(1) leaf-set surjectivity. -/
theorem lemma161CompositionOutput_det_omegaToLeafSurj (composition : Lemma161CompositionInput) :
    RMRRTreeReaderOmegaToLeafSurj (lemma161CompositionOutput_det composition).algorithm
      (lemma161CompositionOutput_det composition).outputTree :=
  section16CompositionOutput_omegaToLeafSurj
    (Section16CompositionInput.ofLemma161 composition)
    (lemma93_detGeometry composition)

/-- The determined §9.3 output's composed reader exposes the Def-7.5(5) reconstruction law,
given the inner laws and the path-interpolation existence (Prop 18.4). -/
theorem lemma161CompositionOutput_det_reconstructLaw (composition : Lemma161CompositionInput)
    (hInnerGL :
      RMRPRTreeReaderGraphLabelEvalLaw composition.inner composition.innerTree)
    (hInnerSurj :
      RMRPRTreeReaderLeafProjSurjective composition.inner composition.innerTree)
    (hInterp :
      RMRRTreeReaderPathInterpolation (lemma161CompositionOutput_det composition).algorithm
        (lemma161CompositionOutput_det composition).outputTree) :
    RMRRTreeReaderReconstructLaw (lemma161CompositionOutput_det composition).algorithm
      (lemma161CompositionOutput_det composition).outputTree :=
  section16CompositionOutput_reconstructLaw
    (Section16CompositionInput.ofLemma161 composition)
    (lemma93_detGeometry composition) hInnerGL hInnerSurj hInterp

/-- **The Def-7.5(5) reconstruction law of the §9.3 output, with the path-interpolation
hypothesis `hInterp` derived from the RM target domain.**

The §9.1 outer RM-RR has `params.depth = 1`, so the §9.3 composed RM-RR has `params.depth = 2`
(`Lemma161CompositionOutput.depth_eq`). Its target domain is the two-degree Reed-Muller code
`reedMullerFunctionDomain F w d d'` (the §9.2 inner target,
`lemma92_innerRMRPR_targetDomain_eq_rmCode`), with `1 ≤ d'`. Together with the §10 point
distinctness (along each leaf path the two ancestor points differ in some coordinate of `F^w`),
the per-leaf path-interpolation existence (`RMRRTreeReaderPathInterpolation`; Prop 18.4 notes it
"exists since `depth_out ≤ d₁'`") follows from `RMRRTreeReaderPathInterpolation_of_rmCode_depth2`:
the interpolant is the affine RM codeword (total degree `≤ 1 ≤ d'`) through the two distinct
points.

The hypotheses `heq` and `hdistinct` are facts about the concrete construction (the RM target
identity and the ancestor-point distinctness), the §10/§9.2 geometry recorded by the realization
(`Lemma95R2RMHadCodeDomainRealization.outerTargetDomain_eq_rmCode`). -/
theorem lemma161CompositionOutput_det_reconstructLaw_of_rmCode
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (composition : Lemma161CompositionInput)
    (hInnerGL :
      RMRPRTreeReaderGraphLabelEvalLaw composition.inner composition.innerTree)
    (hInnerSurj :
      RMRPRTreeReaderLeafProjSurjective composition.inner composition.innerTree)
    {w d d' : ℕ} {hdd' : d ≤ d'} (h1d' : 1 ≤ d')
    (hdepth : (lemma161CompositionOutput_det composition).algorithm.params.depth = 2)
    (heq : (lemma161CompositionOutput_det composition).algorithm.targetDomain =
      reedMullerFunctionDomain F w d d' hdd')
    (hdistinct :
      ∀ (tuple : Fin (lemma161CompositionOutput_det composition).algorithm.tupleCount →
          Fin (lemma161CompositionOutput_det composition).algorithm.tupleArity →
          (lemma161CompositionOutput_det composition).algorithm.sourceDomain.Point)
        (a : ((lemma161CompositionOutput_det composition).algorithm.instanceOf tuple).evalGraph.graph.A)
        (ξ : ((lemma161CompositionOutput_det composition).algorithm.instanceOf tuple).evalGraph.graph.Omega),
        ∃ i : Fin w,
          (FunctionDomain.pointEquivOfEq heq
            ((lemma161CompositionOutput_det composition).outputTree.pointSpec tuple a
              ((lemma161CompositionOutput_det composition).outputTree.omegaToLeaf tuple a
                ((lemma161CompositionOutput_det composition).outputTree.readerOmega tuple ξ))
              ⟨0, by rw [hdepth]; exact Nat.zero_lt_two⟩)) i ≠
          (FunctionDomain.pointEquivOfEq heq
            ((lemma161CompositionOutput_det composition).outputTree.pointSpec tuple a
              ((lemma161CompositionOutput_det composition).outputTree.omegaToLeaf tuple a
                ((lemma161CompositionOutput_det composition).outputTree.readerOmega tuple ξ))
              ⟨1, by rw [hdepth]; exact Nat.one_lt_two⟩)) i) :
    RMRRTreeReaderReconstructLaw (lemma161CompositionOutput_det composition).algorithm
      (lemma161CompositionOutput_det composition).outputTree :=
  lemma161CompositionOutput_det_reconstructLaw composition hInnerGL hInnerSurj
    (RMRRTreeReaderPathInterpolation_of_rmCode_depth2
      (lemma161CompositionOutput_det composition).algorithm
      (lemma161CompositionOutput_det composition).outputTree h1d' hdepth heq hdistinct)

/--
**§9.3 composition realization from its components.**

The §9.3 analogue of `lemma91_outerRMRR_construction_for` / `lemma92_innerRMRPR_construction_for`:
it takes the §16 composition input `composition : Lemma161CompositionInput` (over the §9.1
outer RM-RR and §9.2 inner RM-RPR graphs, with the tree data and §16 geometry built by
`lemma91OuterTreeReader` / `lemma92InnerTreeReader` / `lemma93CompositionGeometry`) together
with the 17 parameter-matching facts, and assembles them into a
`Lemma93CompositionRealization`. Every field is supplied directly from the hypotheses; no
soundness statement is assumed and no geometry is reconstructed here. The inputs (the
§9.1/§9.2 algorithms obtained from the realizations, and the geometry bundles) are constructed
separately; `section96Lemma93Realization` applies this assembly at the §9.6-selected
parameters.
-/
noncomputable def lemma93_compositionRealization_of
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    {input : Lemma93FinalRMRRConstructionInput profile q}
    (composition : Lemma161CompositionInput)
    (algorithm_sourceDomain_eq :
      (lemma161_rmRightReader_composition composition).some.algorithm.sourceDomain =
        input.sourceDomain)
    (sourceProfile_eq : composition.outer.source = input.source)
    (target_fieldCard_eq : composition.inner.target.fieldCard = input.source.fieldCard)
    (target_dimension_eq_encodingDegree :
      composition.inner.target.dimension = composition.inner.target.encodingDegree)
    (target_decodingDegree_le :
      composition.inner.target.decodingDegree ≤ input.source.decodingDegree)
    (target_dimension_ge_four : 4 ≤ composition.inner.target.dimension)
    (target_dimension_ge_powerReduction :
      4 * Nat.clog 2
          ((input.tupleArity + profile.T input.Delta + 1) *
              (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1) ≤
        composition.inner.target.dimension)
    (target_dimension_eq_powerReduction :
      composition.inner.target.dimension =
        4 * Nat.clog 2
          ((input.tupleArity + profile.T input.Delta + 1) *
              (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1))
    (target_dimension_bound :
      ∃ C : ℝ, 0 < C ∧
        (composition.inner.target.dimension : ℝ) ≤
          C *
            (PCP.logNatSize (input.tupleArity + input.Delta + 2) +
              PCP.logNatSize
                (Nat.clog 2 (input.source.encodingDegree + 2) + 2)))
    (tupleArity_eq : composition.outer.tupleArity = input.tupleArity)
    (tupleCount_eq : composition.outer.tupleCount = input.tupleCount)
    (outer_depth_eq : composition.outer.params.depth = 1)
    (outer_degLeft_eq : composition.outer.params.degLeft = profile.T input.Delta ^ (2 : ℕ))
    (outer_degRight_eq : composition.outer.params.degRight = profile.T input.Delta)
    (inner_degLeft_eq : composition.inner.params.degLeft = profile.T input.Delta ^ (2 : ℕ))
    (inner_degRight_eq : composition.inner.params.degRight = profile.T input.Delta)
    (size_bound :
      ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
        ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
          C *
            (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
            Real.rpow (input.source.fieldCard : ℝ) η *
            Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
            (input.Delta : ℝ) ^ (4 : ℕ))
    (block_bound :
      ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
        ((composition.outer.params.degLeft * composition.inner.params.block : ℕ) : ℝ) ≤
          C *
            Real.rpow
              ((1 + input.tupleArity + Nat.clog 2 (input.source.encodingDegree + 2) +
                input.Delta : ℕ) : ℝ) c *
            PCP.logNatSize input.source.fieldCard)
    (deltaMin_bound :
      FinalRMRRDeltaBoundWitness
        (lemma161DeltaMin composition.b₁ composition.b₂
          composition.outer.quality.deltaMin composition.inner.quality.deltaMin
          composition.outer.target.decodingDegree composition.outer.target.fieldCard)
        input.source.decodingDegree input.tupleArity input.source.fieldCard
        input.subfieldCard input.source.dimension input.Delta)
    (listMax_polynomial :
      PolynomialListBoundWitness
        (fun δ => lemma161ListMax composition.b₁ composition.b₂
          composition.outer.quality.listMax.bound δ)) :
    Lemma93CompositionRealization profile q input where
  composition := composition
  algorithm_sourceDomain_eq := algorithm_sourceDomain_eq
  sourceProfile_eq := sourceProfile_eq
  target_fieldCard_eq := target_fieldCard_eq
  target_dimension_eq_encodingDegree := target_dimension_eq_encodingDegree
  target_decodingDegree_le := target_decodingDegree_le
  target_dimension_ge_four := target_dimension_ge_four
  target_dimension_ge_powerReduction := target_dimension_ge_powerReduction
  target_dimension_eq_powerReduction := target_dimension_eq_powerReduction
  target_dimension_bound := target_dimension_bound
  tupleArity_eq := tupleArity_eq
  tupleCount_eq := tupleCount_eq
  outer_depth_eq := outer_depth_eq
  outer_degLeft_eq := outer_degLeft_eq
  outer_degRight_eq := outer_degRight_eq
  inner_degLeft_eq := inner_degLeft_eq
  inner_degRight_eq := inner_degRight_eq
  size_bound := size_bound
  block_bound := block_bound
  deltaMin_bound := deltaMin_bound
  listMax_polynomial := listMax_polynomial

/--
**§9.6-selected inputs for the §9.3 realization.**

This record collects what is needed to pass the §9.6-selected parameters through the §9.1/§9.2
constructions and the §16 assembly to obtain a `Lemma93CompositionRealization` at the selected
`input`. It connects:
* `Section96SelectedParameters` (the field/dimension selection, restricted to prime powers,
  which yields the §9.1/§9.2 realizations via `.toOuterRealization` / `.toInnerRealization`),
  and
* the §16 assembly `lemma93_compositionRealization_of`.

The `composition` is built over the §9.1/§9.2 graphs: its `outer` is the algorithm produced by
`lemma91_outerRMRR_construction_for` from the selected realization and the MR21 `ldData`, and its
`inner` is the algorithm from `lemma92_innerRMRPR_construction_for`. The fields `produced_outer`
and `produced_inner` equate `composition.outer` / `composition.inner` with these outputs. The 17
matching facts, including those from the Corollary 17 analysis and those depending on the
geometry and `outerCompletion`, are fields of the record. `q := lemma93PolyQ`. -/
structure Section96Lemma93RealizationInputs
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  /-- The §16 composition over the §9.1/§9.2 graphs at the selected parameters. -/
  composition : Lemma161CompositionInput
  /-- The §9.1 outer construction output: `composition.outer` is the algorithm produced by
  `lemma91_outerRMRR_construction_for` from the selected realization
  (`sel.toOuterRealization`) and the MR21 `ldData`. -/
  outerOutput :
    Lemma91OuterRMRRConstructionOutput 12 family.toRightDegreeReductionProfile
      sel.toOuterRealization.fst
  /-- The §9.2 inner construction output: `composition.inner` is the algorithm produced by
  `lemma92_innerRMRPR_construction_for` from `sel.toInnerRealization`. -/
  innerOutput :
    Lemma92InnerRMRPRConstructionOutput 12 family.toRightDegreeReductionProfile
      sel.toInnerRealization.fst
  /-- The composition's outer graph is the §9.1 construction output. -/
  produced_outer : composition.outer = outerOutput.algorithm
  /-- The composition's inner graph is the §9.2 construction output. -/
  produced_inner : composition.inner = innerOutput.algorithm
  algorithm_sourceDomain_eq :
    (lemma161_rmRightReader_composition composition).some.algorithm.sourceDomain =
      input.sourceDomain
  sourceProfile_eq : composition.outer.source = input.source
  target_fieldCard_eq : composition.inner.target.fieldCard = input.source.fieldCard
  target_dimension_eq_encodingDegree :
    composition.inner.target.dimension = composition.inner.target.encodingDegree
  target_decodingDegree_le :
    composition.inner.target.decodingDegree ≤ input.source.decodingDegree
  target_dimension_ge_four : 4 ≤ composition.inner.target.dimension
  /-- The power-reduction lower bound `w ≥ 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉`
  (`4b = 4·⌈log₂((k+1)d+1)⌉`), needed by the §9.4 Hadamard-arity budget. -/
  target_dimension_ge_powerReduction :
    4 * Nat.clog 2
        ((input.tupleArity + family.toRightDegreeReductionProfile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1) ≤
      composition.inner.target.dimension
  /-- The power-reduction value `w = 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉`, uniformly in the family. -/
  target_dimension_eq_powerReduction :
    composition.inner.target.dimension =
      4 * Nat.clog 2
        ((input.tupleArity + family.toRightDegreeReductionProfile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1)
  target_dimension_bound :
    ∃ C : ℝ, 0 < C ∧
      (composition.inner.target.dimension : ℝ) ≤
        C *
          (PCP.logNatSize (input.tupleArity + input.Delta + 2) +
            PCP.logNatSize
              (Nat.clog 2 (input.source.encodingDegree + 2) + 2))
  tupleArity_eq : composition.outer.tupleArity = input.tupleArity
  tupleCount_eq : composition.outer.tupleCount = input.tupleCount
  outer_depth_eq : composition.outer.params.depth = 1
  outer_degLeft_eq :
    composition.outer.params.degLeft =
      family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ)
  outer_degRight_eq :
    composition.outer.params.degRight = family.toRightDegreeReductionProfile.T input.Delta
  inner_degLeft_eq :
    composition.inner.params.degLeft =
      family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ)
  inner_degRight_eq :
    composition.inner.params.degRight = family.toRightDegreeReductionProfile.T input.Delta
  size_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) η *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (4 : ℕ)
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degLeft * composition.inner.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.tupleArity + Nat.clog 2 (input.source.encodingDegree + 2) +
              input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.source.fieldCard
  deltaMin_bound :
    FinalRMRRDeltaBoundWitness
      (lemma161DeltaMin composition.b₁ composition.b₂
        composition.outer.quality.deltaMin composition.inner.quality.deltaMin
        composition.outer.target.decodingDegree composition.outer.target.fieldCard)
      input.source.decodingDegree input.tupleArity input.source.fieldCard
      input.subfieldCard input.source.dimension input.Delta
  listMax_polynomial :
    PolynomialListBoundWitness
      (fun δ => lemma161ListMax composition.b₁ composition.b₂
        composition.outer.quality.listMax.bound δ)

/--
**The §9.3 realization at §9.6-selected parameters.**

Given `Section96Lemma93RealizationInputs` (the outputs of the §9.1/§9.2 constructions run from
the §9.6-selected realizations and the MR21 `ldData`, and the resulting `composition` over their
graphs), this gives the `Lemma93CompositionRealization` at the selected `input` by passing
`composition` and the 17 matching facts to the §16 assembly `lemma93_compositionRealization_of`.
The remaining inputs (the MR21 `ldData` inside `outerOutput`/`innerOutput`, the `outerCompletion`
of the composition's geometry, and the matching facts from the Corollary 17 analysis) are fields
of `Section96Lemma93RealizationInputs`. -/
noncomputable def section96Lemma93Realization
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Section96Lemma93RealizationInputs family sel input) :
    Lemma93CompositionRealization family.toRightDegreeReductionProfile lemma93PolyQ input :=
  lemma93_compositionRealization_of data.composition
    data.algorithm_sourceDomain_eq data.sourceProfile_eq data.target_fieldCard_eq
    data.target_dimension_eq_encodingDegree data.target_decodingDegree_le
    data.target_dimension_ge_four
    data.target_dimension_ge_powerReduction
    data.target_dimension_eq_powerReduction
    data.target_dimension_bound
    data.tupleArity_eq data.tupleCount_eq data.outer_depth_eq
    data.outer_degLeft_eq data.outer_degRight_eq
    data.inner_degLeft_eq data.inner_degRight_eq
    data.size_bound data.block_bound data.deltaMin_bound data.listMax_polynomial

/--
**The §9.1 outer construction at the §9.6-selected parameters.**

Given the selected parameters `sel` and the MR21 list-decoding data `ldData`
(`Lemma82RMLRListDecodingData`), this runs `lemma91_outerRMRR_construction_for` on the
realization `sel.toOuterRealization` (over the selected field `F := GaloisField p k`) to obtain
the §9.1 outer RM-RR algorithm output. The list-decoding input is the explicit argument
`ldData`. -/
noncomputable def section96RunOuterProducer
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    Lemma91OuterRMRRConstructionOutput 12 family.toRightDegreeReductionProfile
      sel.toOuterRealization.fst :=
  lemma91_outerRMRR_construction_for family sel.toOuterRealization.fst
    sel.toOuterRealization.snd ldData

/--
**The §9.1 outer construction at the §9.6-selected parameters, with its outer tree geometry.**

Extends `section96RunOuterProducer` by the §9.1 outer tree geometry bundle built from the
construction by `lemma91OuterBundle_for`. The `base` field is definitionally
`section96RunOuterProducer family sel ldData` (so `.base.algorithm` is the `.algorithm` of the
plain construction, and `produced_outer` can be proved by `rfl`), and
`outputTree : RMRROuterUniformData base.algorithm` is the outer bundle `lemma91OuterBundle_for`
(`section91GenuineOuterBundle` applied to the C2 §10 field-value data).

From it, `Section96CompositionData.outerData` is obtained by `section96OuterData_of`. -/
noncomputable def section96RunOuterProducer_withTree
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    Lemma91OuterRMRRConstructionWithTree 12 family.toRightDegreeReductionProfile
      sel.toOuterRealization.fst :=
  { base := section96RunOuterProducer family sel ldData
    -- The §9.1 outer bundle, built over the transparent `out85_4.algorithm`
    -- (= `base.algorithm`) by `lemma91OuterBundle_for` (`section91GenuineOuterBundle` ∘ the C2 §10
    -- field-value data).
    outputTree :=
      lemma91OuterBundle_for family sel.toOuterRealization.fst sel.toOuterRealization.snd ldData
    outer_depth_eq_one := (section96RunOuterProducer family sel ldData).depth_eq }

/-- The `base` of `section96RunOuterProducer_withTree` is `section96RunOuterProducer`
(definitionally), so the constructed algorithm is the same. -/
@[simp] theorem section96RunOuterProducer_withTree_base
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    (section96RunOuterProducer_withTree family sel ldData).base =
      section96RunOuterProducer family sel ldData := rfl

/-- The §9.1 outer tree geometry bundle obtained from the construction, over the algorithm
`(section96RunOuterProducer family sel ldData).algorithm`. It provides
`Section96CompositionData.outerData`. -/
noncomputable def section96OuterData_of
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    RMRROuterUniformData (section96RunOuterProducer family sel ldData).algorithm :=
  (section96RunOuterProducer_withTree family sel ldData).outputTree


end

end
end PCP.MRTwoQuery
