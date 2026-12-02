import PCP.GoldreichSudan.Theorem57.MainCode

/-!
# Goldreich--Sudan Theorem 5.7: Stage-2 resource compression

This file carries out a step of GS §5.4 and footnote 15.  The input is the Stage-2
substitution

```text
ell₁ <= poly(log ell),
n₂ = poly(ell) * (poly(ell₁) * 2^poly(log ell₁)),
N₂ = n₂ + 2^O(log ell) *
  (poly(ell₁) * 2^poly(log ell₁) + 2^O(log ell₁) * 2^O(poly(log ell₁))),
2^r₂ = 2^O(log ell) * 2^O(log ell₁) * 2^O(poly(log ell₁)).
```

The result is one fixed natural exponent `A` such that, eventually in `ell`, the encoding
length, proof length, and number of coins of the `stageTwo` verifier at `p = 2` are all at most
`ell ^ A`.

The operations, in the paper's order, are: substitute `ell₁ <= poly(log ell)`; use footnote 15
to bound `2^poly(log ell₁)` by `ell` eventually; rewrite each `2^(C*(log ell+1))` as a fixed
power of `2^(log ell+1) <= 2*ell`; combine the remaining fixed products; and absorb the two
summands in the proof length by one further power of `ell`.  The same `ell`, `ell₁` and
verifier are used throughout.
-/

namespace PCP.GoldreichSudan
section

open Filter

noncomputable section

/-! ## The two eventual estimates used by footnote 15 -/

/-- Every fixed power of the binary logarithm is eventually at most its argument. -/
theorem eventually_polylog_le_self (c : ℕ) :
    ∀ᶠ x : ℕ in atTop, polylog c x ≤ x := by
  let C : ℝ := (2 : ℝ) ^ c
  have hLittle :
      (fun x : ℝ => C * Real.logb 2 x ^ c) =o[atTop] (fun x : ℝ => x) :=
    (Real.isLittleO_pow_logb_id_atTop (b := 2) (n := c)).const_mul_left C
  have hDom := tendsto_natCast_atTop_atTop.eventually hLittle.eventuallyLE
  filter_upwards [hDom, Filter.eventually_ge_atTop 2] with x hx hxTwo
  have hlogbOne : (1 : ℝ) ≤ Real.logb 2 x := by
    have hmono : Real.logb 2 2 ≤ Real.logb 2 x :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hxTwo)
    simpa using hmono
  have hnatLog : ((Nat.log 2 x : ℕ) : ℝ) ≤ Real.logb 2 x :=
    Real.natLog_le_logb x 2
  have hbase : ((Nat.log 2 x : ℕ) : ℝ) + 1 ≤ 2 * Real.logb 2 x := by
    linarith
  have hpow : ((polylog c x : ℕ) : ℝ) ≤ C * Real.logb 2 x ^ c := by
    unfold polylog
    push_cast
    dsimp [C]
    calc
      (((Nat.log 2 x : ℕ) : ℝ) + 1) ^ c ≤ (2 * Real.logb 2 x) ^ c := by
        gcongr
      _ = (2 : ℝ) ^ c * Real.logb 2 x ^ c := by rw [mul_pow]
  have hCnonneg : 0 ≤ C * Real.logb 2 x ^ c := by positivity
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hCnonneg,
    abs_of_nonneg hxnonneg] at hx
  exact_mod_cast hpow.trans hx

/-- An affine fixed power of `log₂ L` is eventually at most `L`.  This is the rounded
natural-number form of `log^e L = o(L)` used in the nested logarithm estimate. -/
theorem eventually_affine_natLog_pow_le (A c e : ℕ) :
    ∀ᶠ L : ℕ in atTop,
      (A + c * (Nat.log 2 (L + 1) + 1) + 2) ^ e ≤ L := by
  let C : ℝ := ((A + 3 * c + 2 : ℕ) : ℝ) ^ e
  have hLittle :
      (fun L : ℝ => C * Real.logb 2 L ^ e) =o[atTop] (fun L : ℝ => L) :=
    (Real.isLittleO_pow_logb_id_atTop (b := 2) (n := e)).const_mul_left C
  have hDom := tendsto_natCast_atTop_atTop.eventually hLittle.eventuallyLE
  filter_upwards [hDom, Filter.eventually_ge_atTop 2] with L hLdom hLtwo
  have hlogbOne : (1 : ℝ) ≤ Real.logb 2 L := by
    have hmono : Real.logb 2 2 ≤ Real.logb 2 L :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hLtwo)
    simpa using hmono
  have hsuccPow : (L : ℝ) + 1 ≤ (L : ℝ) ^ 2 := by
    have hLreal : (2 : ℝ) ≤ L := by exact_mod_cast hLtwo
    nlinarith
  have hlogbSucc : Real.logb 2 (L + 1) ≤ 2 * Real.logb 2 L := by
    calc
      Real.logb 2 (L + 1) ≤ Real.logb 2 ((L : ℝ) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by simpa using hsuccPow)
      _ = 2 * Real.logb 2 L := by rw [Real.logb_pow]; norm_num
  have hnatLog : ((Nat.log 2 (L + 1) : ℕ) : ℝ) ≤ Real.logb 2 (L + 1) :=
    by simpa using Real.natLog_le_logb (L + 1) 2
  have hbase :
      (((A + c * (Nat.log 2 (L + 1) + 1) + 2 : ℕ) : ℝ)) ≤
        ((A + 3 * c + 2 : ℕ) : ℝ) * Real.logb 2 L := by
    push_cast
    nlinarith [hnatLog.trans hlogbSucc]
  have hpow :
      ((((A + c * (Nat.log 2 (L + 1) + 1) + 2) ^ e : ℕ) : ℝ)) ≤
        C * Real.logb 2 L ^ e := by
    rw [Nat.cast_pow]
    calc
      (((A + c * (Nat.log 2 (L + 1) + 1) + 2 : ℕ) : ℝ)) ^ e ≤
      (((A + 3 * c + 2 : ℕ) : ℝ) * Real.logb 2 L) ^ e := by
        gcongr
      _ = C * Real.logb 2 L ^ e := by rw [mul_pow]
  have hCnonneg : 0 ≤ C * Real.logb 2 L ^ e := by positivity
  have hLnonneg : 0 ≤ (L : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hCnonneg,
    abs_of_nonneg hLnonneg] at hLdom
  exact_mod_cast hpow.trans hLdom

/-- **Footnote 15 in the form used by Stage 2.**  After substituting
`ell₁ <= polylog c x`, the exponential `2^polylog c' (a*ell₁)` is eventually at most `x`. -/
theorem eventually_two_pow_polylog_polylog_le (c c' a : ℕ) :
    ∀ᶠ x : ℕ in atTop, 2 ^ polylog c' (a * polylog c x) ≤ x := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    (eventually_affine_natLog_pow_le (Nat.log 2 a) c c')
  filter_upwards [Filter.eventually_ge_atTop (max 1 (2 ^ L₀))] with x hx
  have hxpos : x ≠ 0 := by omega
  have hpowL : 2 ^ L₀ ≤ x := (le_max_right 1 (2 ^ L₀)).trans hx
  have hlogL : L₀ ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hpowL
  have hexponent : polylog c' (a * polylog c x) ≤ Nat.log 2 x :=
    (polylog_polylog_le c c' a x).trans (hL₀ (Nat.log 2 x) hlogL)
  exact (Nat.pow_le_pow_right (by norm_num) hexponent).trans
    (Nat.pow_log_le_self 2 hxpos)

/-! ## Compression of the complete Stage-2 formulas -/

/-- The three explicit resource expressions returned by `stageTwo` at `p = 2` are bounded by
one fixed power of `ell`, uniformly over every admissible intermediate answer length `ell₁`.
This is the arithmetic assertion used in §5.4 before Proposition 5.3 is applied. -/
theorem stageTwo_explicit_bounds_eventually_polynomial
    (c₁ c₂ c₃ c₁' c₂' c₃' : ℕ) :
    let A := 2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32
    ∀ᶠ ell : ℕ in atTop, ∀ ell₁ : ℕ, 2 ≤ ell₁ →
      ell₁ ≤ polylog c₁ (2 * ell) →
      (2 * ell) ^ c₂ * ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) ≤ ell ^ A ∧
      (2 * ell) ^ c₂ * ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
          2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
            (((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
              2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
                2 ^ (8 * polylog c₁' (5 * ell₁))) ≤ ell ^ A ∧
      2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
          (2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
            2 ^ (16 * polylog c₁' (5 * ell₁))) ≤ ell ^ A := by
  dsimp only
  obtain ⟨Lpoly, hLpoly⟩ := Filter.eventually_atTop.mp (eventually_polylog_le_self c₁)
  obtain ⟨Lnested, hLnested⟩ := Filter.eventually_atTop.mp
    (eventually_two_pow_polylog_polylog_le c₁ c₁' 5)
  filter_upwards
      [Filter.eventually_ge_atTop (max 2 (max Lpoly Lnested))] with ell hEll
  intro ell₁ hell₁two hell₁
  have hellTwo : 2 ≤ ell := le_max_left 2 (max Lpoly Lnested) |>.trans hEll
  have hellPos : 0 < ell := by omega
  have hLpolyAt : polylog c₁ (2 * ell) ≤ 2 * ell := by
    apply hLpoly
    omega
  have hLnestedAt : 2 ^ polylog c₁' (5 * polylog c₁ (2 * ell)) ≤ 2 * ell := by
    apply hLnested
    omega
  have htwoEll : 2 * ell ≤ ell ^ 2 := by nlinarith
  have hell₁Ell : ell₁ ≤ ell ^ 2 := hell₁.trans (hLpolyAt.trans htwoEll)
  have hfive : 5 * ell₁ ≤ ell ^ 5 := by
    have hfivePow : 5 ≤ ell ^ 3 := by
      calc
        5 ≤ 2 ^ 3 := by norm_num
        _ ≤ ell ^ 3 := Nat.pow_le_pow_left hellTwo 3
    calc
      5 * ell₁ ≤ ell ^ 3 * ell ^ 2 := Nat.mul_le_mul hfivePow hell₁Ell
      _ = ell ^ 5 := by rw [← pow_add]
  have hP : 2 ^ polylog c₁' (5 * ell₁) ≤ ell ^ 2 := by
    have harg : 5 * ell₁ ≤ 5 * polylog c₁ (2 * ell) := Nat.mul_le_mul_left 5 hell₁
    exact (Nat.pow_le_pow_right (by norm_num) (polylog_mono_right c₁' harg)).trans
      (hLnestedAt.trans htwoEll)
  have hlogPow (x : ℕ) (hx : x ≠ 0) : 2 ^ (Nat.log 2 x + 1) ≤ 2 * x := by
    calc
      2 ^ (Nat.log 2 x + 1) = 2 ^ Nat.log 2 x * 2 := by rw [pow_add]; norm_num
      _ ≤ x * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hx)
      _ = 2 * x := by omega
  have houter : 2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) ≤ ell ^ (4 * c₃) := by
    calc
      2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) =
          (2 ^ (Nat.log 2 ell + 1)) ^ (2 * c₃) := by
            rw [← pow_mul]
            congr 1
            ring
      _ ≤ (ell ^ 2) ^ (2 * c₃) :=
        Nat.pow_le_pow_left ((hlogPow ell (by omega)).trans htwoEll) _
      _ = ell ^ (4 * c₃) := by rw [← pow_mul]; congr 1; omega
  have htwoEll₁ : 2 * ell₁ ≤ ell ^ 3 := by
    calc
      2 * ell₁ ≤ ell * ell ^ 2 := Nat.mul_le_mul hellTwo hell₁Ell
      _ = ell ^ 3 := by ring
  have hstageRand :
      2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) ≤ ell ^ (15 * c₃') := by
    calc
      2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) =
          (2 ^ (Nat.log 2 ell₁ + 1)) ^ (5 * c₃') := by
            rw [← pow_mul]
            congr 1
            ring
      _ ≤ (ell ^ 3) ^ (5 * c₃') :=
        Nat.pow_le_pow_left ((hlogPow ell₁ (by omega)).trans htwoEll₁) _
      _ = ell ^ (15 * c₃') := by rw [← pow_mul]; congr 1; omega
  have hP8 : 2 ^ (8 * polylog c₁' (5 * ell₁)) ≤ ell ^ 16 := by
    calc
      2 ^ (8 * polylog c₁' (5 * ell₁)) =
          (2 ^ polylog c₁' (5 * ell₁)) ^ 8 := by rw [← pow_mul]; congr 1; ring
      _ ≤ (ell ^ 2) ^ 8 := Nat.pow_le_pow_left hP _
      _ = ell ^ 16 := by rw [← pow_mul]
  have hP16 : 2 ^ (16 * polylog c₁' (5 * ell₁)) ≤ ell ^ 32 := by
    calc
      2 ^ (16 * polylog c₁' (5 * ell₁)) =
          (2 ^ polylog c₁' (5 * ell₁)) ^ 16 := by rw [← pow_mul]; congr 1; ring
      _ ≤ (ell ^ 2) ^ 16 := Nat.pow_le_pow_left hP _
      _ = ell ^ 32 := by rw [← pow_mul]
  let eInner := 5 * c₂' + 2
  let eData := 2 * c₂ + eInner
  let eStageProof := 15 * c₃' + 16
  let eSecond := 4 * c₃ + eInner + eStageProof + 1
  let eProof := eData + eSecond + 1
  let eRand := 4 * c₃ + 15 * c₃' + 32
  let A := 2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32
  have hinner :
      (5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁) ≤ ell ^ eInner := by
    calc
      (5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁) ≤
          (ell ^ 5) ^ c₂' * ell ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hfive _) hP
      _ = ell ^ eInner := by dsimp [eInner]; rw [← pow_mul, ← pow_add]
  have hdata :
      (2 * ell) ^ c₂ * ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) ≤
        ell ^ eData := by
    calc
      (2 * ell) ^ c₂ * ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) ≤
          (ell ^ 2) ^ c₂ * ell ^ eInner :=
        Nat.mul_le_mul (Nat.pow_le_pow_left htwoEll _) hinner
      _ = ell ^ eData := by dsimp [eData]; rw [← pow_mul, ← pow_add]
  have hstageProof :
      2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
          2 ^ (8 * polylog c₁' (5 * ell₁)) ≤ ell ^ eStageProof := by
    calc
      2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
          2 ^ (8 * polylog c₁' (5 * ell₁)) ≤
          ell ^ (15 * c₃') * ell ^ 16 := Nat.mul_le_mul hstageRand hP8
      _ = ell ^ eStageProof := by dsimp [eStageProof]; rw [← pow_add]
  have hinnerSum :
      (5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁) +
          2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
            2 ^ (8 * polylog c₁' (5 * ell₁)) ≤
        ell ^ (eInner + eStageProof + 1) := by
    have hinnerBig :
        (5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁) ≤
          ell ^ eInner * ell ^ eStageProof := by
      exact hinner.trans (by
        simpa only [mul_one] using
          Nat.mul_le_mul_left (ell ^ eInner) (Nat.one_le_pow _ _ hellPos))
    have hstageBig :
        2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
            2 ^ (8 * polylog c₁' (5 * ell₁)) ≤
          ell ^ eInner * ell ^ eStageProof := by
      exact hstageProof.trans (by
        simpa only [one_mul] using
          Nat.mul_le_mul_right (ell ^ eStageProof) (Nat.one_le_pow _ _ hellPos))
    calc
      (5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁) +
          2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
            2 ^ (8 * polylog c₁' (5 * ell₁)) ≤
          2 * (ell ^ eInner * ell ^ eStageProof) := by omega
      _ ≤ ell * (ell ^ eInner * ell ^ eStageProof) :=
        Nat.mul_le_mul_right _ hellTwo
      _ = ell ^ (eInner + eStageProof + 1) := by
        rw [← pow_add, show eInner + eStageProof + 1 = (eInner + eStageProof) + 1 by omega,
          pow_succ]
        ring
  have hsecond :
      2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
          (((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
            2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
              2 ^ (8 * polylog c₁' (5 * ell₁))) ≤ ell ^ eSecond := by
    calc
      2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
          (((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
            2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
              2 ^ (8 * polylog c₁' (5 * ell₁))) ≤
          ell ^ (4 * c₃) * ell ^ (eInner + eStageProof + 1) :=
        Nat.mul_le_mul houter hinnerSum
      _ = ell ^ eSecond := by
        dsimp [eSecond]
        rw [← pow_add]
        congr 1
        omega
  have hproof :
      (2 * ell) ^ c₂ * ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
          2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
            (((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
              2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
                2 ^ (8 * polylog c₁' (5 * ell₁))) ≤ ell ^ eProof := by
    have hdataBig :
        (2 * ell) ^ c₂ * ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) ≤
          ell ^ eData * ell ^ eSecond := by
      exact hdata.trans (by
        simpa only [mul_one] using
          Nat.mul_le_mul_left (ell ^ eData) (Nat.one_le_pow _ _ hellPos))
    have hsecondBig :
        2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
            (((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
              2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
                2 ^ (8 * polylog c₁' (5 * ell₁))) ≤
          ell ^ eData * ell ^ eSecond := by
      exact hsecond.trans (by
        simpa only [one_mul] using
          Nat.mul_le_mul_right (ell ^ eSecond) (Nat.one_le_pow _ _ hellPos))
    calc
      (2 * ell) ^ c₂ * ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
          2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
            (((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
              2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
                2 ^ (8 * polylog c₁' (5 * ell₁))) ≤
          2 * (ell ^ eData * ell ^ eSecond) := by omega
      _ ≤ ell * (ell ^ eData * ell ^ eSecond) := Nat.mul_le_mul_right _ hellTwo
      _ = ell ^ eProof := by
        dsimp [eProof]
        rw [← pow_add, show eData + eSecond + 1 = (eData + eSecond) + 1 by omega,
          pow_succ]
        ring
  have hrand :
      2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
          (2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
            2 ^ (16 * polylog c₁' (5 * ell₁))) ≤ ell ^ eRand := by
    calc
      2 ^ (2 * c₃ * (Nat.log 2 ell + 1)) *
          (2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
            2 ^ (16 * polylog c₁' (5 * ell₁))) ≤
          ell ^ (4 * c₃) * (ell ^ (15 * c₃') * ell ^ 32) :=
        Nat.mul_le_mul houter (Nat.mul_le_mul hstageRand hP16)
      _ = ell ^ eRand := by
        dsimp [eRand]
        rw [← pow_add, ← pow_add]
        congr 1
  refine ⟨hdata.trans ?_, hproof.trans ?_, hrand.trans ?_⟩
  · exact Nat.pow_le_pow_right hellPos (by dsimp [eData, eInner, A]; omega)
  · exact Nat.pow_le_pow_right hellPos
      (by dsimp [eProof, eData, eSecond, eInner, eStageProof, A]; omega)
  · exact Nat.pow_le_pow_right hellPos (by dsimp [eRand, A]; omega)

/-- **Stage 2 has polynomial resources (GS §5.4, footnote 15).** There is one exponent, fixed
before `ell` is chosen, which bounds all three resources of the binary Stage-2 verifier, as needed
for Theorem 5.7's final `M = N*n₂ + 2^R*m₂` estimate. (The proof of Theorem 5.7 in
`PCP.GoldreichSudan.Theorem57.Family` uses the explicit form
`stageTwo_explicit_bounds_eventually_polynomial` instead, to keep a single verifier.) -/
theorem stageTwo_eventually_polynomial_resources :
    ∃ δ γ : ℝ, ∃ A : ℕ, 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ᶠ ell : ℕ in atTop, 2 ≤ ell ∧
        ∃ ell₁ : ℕ, ∃ V : LinearInnerVerifier (ZMod 2) 2 ell 25 1 δ γ,
          2 ≤ ell₁ ∧ V.n ≤ ell ^ A ∧ V.N ≤ ell ^ A ∧
            Fintype.card V.Rand ≤ ell ^ A := by
  obtain ⟨δ, γ, hδ, hγ, hγone, hstage⟩ := stageTwo
  obtain ⟨c₁, c₂, c₃, c₁', c₂', c₃', hstageTwo⟩ := hstage 2 (by omega)
  let A := 2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32
  have hpoly := stageTwo_explicit_bounds_eventually_polynomial c₁ c₂ c₃ c₁' c₂' c₃'
  refine ⟨δ, γ, A, hδ, hγ, hγone, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2, hpoly] with ell hell hbounds
  obtain ⟨ell₁, V, hell₁two, hell₁, hn, hN, hRand⟩ := hstageTwo ell hell
  obtain ⟨hnPoly, hNPoly, hRandPoly⟩ := hbounds ell₁ hell₁two hell₁
  refine ⟨hell, ell₁, V, hell₁two, ?_, ?_, ?_⟩
  · exact hn.trans (by
      simpa only [A, Nat.reduceAdd, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hnPoly)
  · exact hN.trans (by
      simpa only [A, Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        using hNPoly)
  · exact hRand.trans (by
      have hExp :
          2 * ((2 + 3 + 3) * polylog c₁' ((2 + 3) * ell₁)) =
            16 * polylog c₁' (5 * ell₁) := by ring
      rw [hExp]
      simpa only [A, Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        using hRandPoly)

set_option maxHeartbeats 3000000 in
/-- The eventual Stage-2 resource estimate can be made uniform over every width `ell >= 2` by
absorbing the finitely many initial widths into one larger exponent.  The selected verifier is
the `stageTwo` verifier at that width. -/
theorem stageTwo_uniform_polynomial_resources :
    ∃ δ γ : ℝ, ∃ A : ℕ, 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ ell : ℕ, 2 ≤ ell →
        ∃ ell₁ : ℕ, ∃ V : LinearInnerVerifier (ZMod 2) 2 ell 25 1 δ γ,
          2 ≤ ell₁ ∧ V.n ≤ ell ^ A ∧ V.N ≤ ell ^ A ∧
            Fintype.card V.Rand ≤ ell ^ A := by
  obtain ⟨δ, γ, hδ, hγ, hγone, hstage⟩ := stageTwo
  obtain ⟨c₁, c₂, c₃, c₁', c₂', c₃', hstageTwo⟩ := hstage 2 (by omega)
  let A₀ := 2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32
  obtain ⟨L, hpoly⟩ := Filter.eventually_atTop.mp
    (stageTwo_explicit_bounds_eventually_polynomial c₁ c₂ c₃ c₁' c₂' c₃')
  let GoodWidth := {ell : ℕ // 2 ≤ ell}
  let ell₁ (ell : GoodWidth) : ℕ := Classical.choose (hstageTwo ell ell.property)
  let verifier (ell : GoodWidth) :
      LinearInnerVerifier (ZMod 2) 2 ell 25 1 δ γ :=
    Classical.choose (Classical.choose_spec (hstageTwo ell ell.property))
  let resource (i : ℕ) : ℕ :=
    if hi : 2 ≤ i then
      let ell : GoodWidth := ⟨i, hi⟩
      (verifier ell).n + (verifier ell).N + Fintype.card (verifier ell).Rand
    else 0
  let S := ∑ i ∈ Finset.range L, resource i
  let A := A₀ + S
  have hnat_two_pow (x : ℕ) : x ≤ 2 ^ x := by
    induction x with
    | zero => simp
    | succ x ih =>
        rw [pow_succ]
        have hone : 1 ≤ 2 ^ x := Nat.one_le_two_pow
        omega
  refine ⟨δ, γ, A, hδ, hγ, hγone, ?_⟩
  intro ell hell
  let e : GoodWidth := ⟨ell, hell⟩
  have hselected := Classical.choose_spec
    (Classical.choose_spec (hstageTwo e e.property))
  have hell₁two : 2 ≤ ell₁ e := by
    simpa only [ell₁, e] using hselected.1
  have hell₁ : ell₁ e ≤ polylog c₁ (2 * ell) := by
    simpa only [ell₁, e] using hselected.2.1
  have hbounds : (verifier e).n ≤ ell ^ A ∧
      (verifier e).N ≤ ell ^ A ∧ Fintype.card (verifier e).Rand ≤ ell ^ A := by
    by_cases hL : L ≤ ell
    · obtain ⟨hnPoly, hNPoly, hRandPoly⟩ := hpoly ell hL (ell₁ e) hell₁two hell₁
      have hnRaw := hselected.2.2.1
      have hNRaw := hselected.2.2.2.1
      have hRandRaw := hselected.2.2.2.2
      change (verifier e).n ≤ (2 * ell) ^ c₂ *
        ((5 * ell₁ e) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁ e)) at hnRaw
      change (verifier e).N ≤ (2 * ell) ^ c₂ *
          ((5 * ell₁ e) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁ e)) +
        2 ^ (c₃ * 2 * (Nat.log 2 ell + 1)) *
          ((5 * ell₁ e) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁ e) +
            2 ^ (c₃' * 5 * (Nat.log 2 (ell₁ e) + 1)) *
              2 ^ (8 * polylog c₁' (5 * ell₁ e))) at hNRaw
      change Fintype.card (verifier e).Rand ≤
        2 ^ (c₃ * 2 * (Nat.log 2 ell + 1)) *
          (2 ^ (c₃' * 5 * (Nat.log 2 (ell₁ e) + 1)) *
            2 ^ (2 * (8 * polylog c₁' (5 * ell₁ e)))) at hRandRaw
      have h16 : 2 * (8 * polylog c₁' (5 * ell₁ e)) =
          16 * polylog c₁' (5 * ell₁ e) := by ring
      have hNPolyRaw :
          (2 * ell) ^ c₂ *
              ((5 * ell₁ e) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁ e)) +
            2 ^ (c₃ * 2 * (Nat.log 2 ell + 1)) *
              ((5 * ell₁ e) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁ e) +
                2 ^ (c₃' * 5 * (Nat.log 2 (ell₁ e) + 1)) *
                  2 ^ (8 * polylog c₁' (5 * ell₁ e))) ≤
            ell ^ (2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32) := by
        simpa only [Nat.mul_comm c₃ 2, Nat.mul_comm c₃' 5] using hNPoly
      have hRandPolyRaw :
          2 ^ (c₃ * 2 * (Nat.log 2 ell + 1)) *
              (2 ^ (c₃' * 5 * (Nat.log 2 (ell₁ e) + 1)) *
                2 ^ (2 * (8 * polylog c₁' (5 * ell₁ e)))) ≤
            ell ^ (2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32) := by
        rw [Nat.mul_comm c₃ 2, Nat.mul_comm c₃' 5, h16]
        exact hRandPoly
      have hn : (verifier e).n ≤
          ell ^ (2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32) := by
        exact hnRaw.trans hnPoly
      have hN : (verifier e).N ≤
          ell ^ (2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32) := by
        exact hNRaw.trans hNPolyRaw
      have hRand : Fintype.card (verifier e).Rand ≤
          ell ^ (2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32) := by
        exact hRandRaw.trans hRandPolyRaw
      have hpow : ell ^ (2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32) ≤
          ell ^ A := Nat.pow_le_pow_right (by omega) (by unfold A A₀; omega)
      exact ⟨hn.trans hpow, hN.trans hpow, hRand.trans hpow⟩
    · have hellL : ell < L := by omega
      have hmem : ell ∈ Finset.range L := Finset.mem_range.mpr hellL
      have hresource : resource ell ≤ S := by
        dsimp [S]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      have hselected :
          (verifier e).n + (verifier e).N + Fintype.card (verifier e).Rand ≤ S := by
        simpa only [resource, dite_eq_left hell] using hresource
      have hS : S ≤ ell ^ S := by
        calc
          S ≤ 2 ^ S := hnat_two_pow S
          _ ≤ ell ^ S := Nat.pow_le_pow_left hell _
      have hSA : ell ^ S ≤ ell ^ A :=
        Nat.pow_le_pow_right (by omega) (by unfold A; omega)
      exact ⟨(show (verifier e).n ≤ S by omega).trans (hS.trans hSA),
        (show (verifier e).N ≤ S by omega).trans (hS.trans hSA),
        (show Fintype.card (verifier e).Rand ≤ S by omega).trans (hS.trans hSA)⟩
  exact ⟨ell₁ e, verifier e, hell₁two, hbounds.1, hbounds.2.1, hbounds.2.2⟩

end

end
end PCP.GoldreichSudan
