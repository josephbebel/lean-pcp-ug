import PCP.SlidingScale.Conjectures
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Conjecture 2.3 implies Conjecture 2.2

Source: Moshkovitz, *Sliding Scale Conjectures in PCP* (2019).

The almost-linear-size Projection Games Conjecture (Conjecture 2.3) implies the polynomial-size
Projection Games Conjecture (Conjecture 2.2) with the error floor `ε₀(n) = 1/(n+2)`
(`projectionGamesConjecture_of_almostLinear`). For `ε ≥ ε₀` and `n ≥ 2`, `(1/ε(n))^p ≤ 2^p n^p`,
and a sublogarithmic overhead satisfies `2^{overhead n} ≤ n` for large `n`. So the size bound
`C · n · 2^{overhead n} · (1/ε(n))^p` is eventually at most `(C · 2^p) · n^{2+p}`, and
`polyInN_of_eventually` absorbs the finitely many smaller sizes into the constant. Both
conjectures require a polynomial alphabet (`HasPolyAlphabet`).

`AlmostLinearGivesETHLowerBound` records the size relation behind the §3 remark that, under the
Exponential Time Hypothesis (ETH), Conjecture 2.3 gives near-exponential time lower bounds for
Label-Cover.
-/

namespace PCP.SlidingScale

noncomputable section

open PCP

/-! ## Eventual polynomial bounds

`PolyInN` demands a bound for every `n ≥ 2`; the analytic argument below only produces one
for all sufficiently large `n`.  The gap is closed by absorbing the finitely many remaining
values into the constant. -/

/-- A nonnegative function that is eventually polynomially bounded is polynomially bounded:
the finitely many values `g n` with `2 ≤ n < N` are absorbed into the constant, which is taken
to be `max C (∑ k ∈ Finset.Ico 2 N, g k)`. -/
theorem polyInN_of_eventually {g : ℕ → ℝ} (hg : ∀ n : ℕ, 0 ≤ g n)
    (h : ∃ (N : ℕ) (C p : ℝ), 0 < C ∧ 0 ≤ p ∧
      ∀ n : ℕ, N ≤ n → 2 ≤ n → g n ≤ C * (n : ℝ) ^ p) : PolyInN g := by
  obtain ⟨N, C, p, hC, hp, hbound⟩ := h
  set M : ℝ := ∑ k ∈ Finset.Ico 2 N, g k with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => hg k
  refine ⟨max C M, p, lt_of_lt_of_le hC (le_max_left C M), hp, fun n hn => ?_⟩
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans one_le_two hn
  have hnp : (1 : ℝ) ≤ (n : ℝ) ^ p := Real.one_le_rpow h1n hp
  by_cases hcase : N ≤ n
  · exact (hbound n hcase hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left C M) (le_trans zero_le_one hnp))
  · have hltN : n < N := Nat.lt_of_not_le hcase
    have hgM : g n ≤ M :=
      Finset.single_le_sum (fun k _ => hg k) (Finset.mem_Ico.mpr ⟨hn, hltN⟩)
    calc g n ≤ M := hgM
      _ ≤ max C M := le_max_right C M
      _ ≤ max C M * (n : ℝ) ^ p :=
          le_mul_of_one_le_right (le_trans hC.le (le_max_left C M)) hnp

/-! ## Taming the `2^{o(log n)}` overhead -/

/-- `2 ^ (log x / log 2) = x` for positive `x`: the base-2 exponential inverts the base-2
logarithm.  This is `Real.rpow_logb` after recognising `log x / log 2` as `logb 2 x`. -/
theorem two_rpow_log_div_log_two {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (Real.log x / Real.log 2) = x := by
  rw [Real.log_div_log]
  exact Real.rpow_logb two_pos (by norm_num) hx

/-- For `n ≥ 2` the stabilised base-2 logarithm `logInputSize` inverts the base-2 exponential:
`2 ^ logInputSize n = n`. -/
theorem two_rpow_logInputSize (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℝ) ^ PCP.logInputSize n = (n : ℝ) := by
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  have hpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  unfold PCP.logInputSize
  rw [hmax]
  exact two_rpow_log_div_log_two hpos

/-- A sub-logarithmic overhead is eventually at most `log₂ n`, so its base-2 exponential is
eventually at most `n`.  This is the `c := 1` instance of `SubLogOverhead`. -/
theorem SubLogOverhead.exists_two_rpow_le {overhead : ℕ → ℝ} (h : SubLogOverhead overhead) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n → (2 : ℝ) ^ overhead n ≤ (n : ℝ) := by
  obtain ⟨N, hN⟩ := h.2 1 one_pos
  refine ⟨N, fun n hn h2n => ?_⟩
  have hlog : overhead n ≤ PCP.logInputSize n := by simpa using hN n hn
  calc (2 : ℝ) ^ overhead n
      ≤ (2 : ℝ) ^ PCP.logInputSize n :=
        (Real.rpow_le_rpow_left_iff one_lt_two).mpr hlog
    _ = (n : ℝ) := two_rpow_logInputSize n h2n

/-! ## The error floor `ε₀(n) = 1/(n + 2)` -/

/-- The inverse-polynomial error floor `ε₀(n) := 1/(n + 2)` used to derive Conjecture 2.2
from Conjecture 2.3.  The `+ 2` keeps it strictly inside `(0, 1)` for every `n`, including
`n = 0` and `n = 1`. -/
def floorError (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

/-- The floor is strictly positive at every size. -/
theorem floorError_pos (n : ℕ) : 0 < floorError n := by
  unfold floorError
  positivity

/-- The floor is strictly below `1` at every size. -/
theorem floorError_lt_one (n : ℕ) : floorError n < 1 := by
  unfold floorError
  rw [div_lt_one (by positivity)]
  have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The reciprocal of the floor is `n + 2`. -/
theorem one_div_floorError (n : ℕ) : 1 / floorError n = (n : ℝ) + 2 := by
  unfold floorError
  rw [one_div_one_div]

/-- The floor `1/(n + 2)` is inverse-polynomial: `1/(2 · n) ≤ 1/(n + 2)` for `n ≥ 2`. -/
theorem polyLowerBoundInN_floorError : PolyLowerBoundInN floorError := by
  refine ⟨2, 1, two_pos, zero_le_one, fun n hn => ?_⟩
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_one]
  unfold floorError
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Any error function above the floor has inverse error at most `n + 2 ≤ 2n` (for
`n ≥ 2`). -/
theorem inverseErrorScale_le_two_mul {eps : ℕ → ℝ}
    (hge : ∀ n, floorError n ≤ eps n) (n : ℕ) (hn : 2 ≤ n) :
    PCP.inverseErrorScale (eps n) ≤ 2 * (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : PCP.inverseErrorScale (eps n) ≤ 1 / floorError n := by
    unfold PCP.inverseErrorScale
    exact one_div_le_one_div_of_le (floorError_pos n) (hge n)
  rw [one_div_floorError] at h1
  linarith

/-! ## Arithmetic helpers for the size chain -/

/-- Monotone replacement of the last two factors of a four-factor product: if `X ≤ A` and
`Y ≤ Z` (with the necessary nonnegativity), then `C·A·X·Y ≤ C·A·A·Z`. -/
theorem four_factor_le {C A X Y Z : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hXA : X ≤ A) (hYZ : Y ≤ Z) : C * A * X * Y ≤ C * A * A * Z :=
  mul_le_mul (mul_le_mul_of_nonneg_left hXA (mul_nonneg hC hA)) hYZ hY
    (mul_nonneg (mul_nonneg hC hA) hA)

/-- Collecting `A · A · A^p` into a single real power `A^(2+p)`. -/
theorem mul_mul_rpow_two_add {A p : ℝ} (hA : 0 < A) :
    A * A * A ^ p = A ^ ((2 : ℝ) + p) := by
  rw [Real.rpow_add hA, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-! ## The size bound: almost-linear implies polynomial above the floor -/

/-- An almost-linear size bound `g n ≤ C · n · 2^{overhead n} · (1/ε(n))^p`, evaluated at an
error function `ε` with `1/(n+2) ≤ ε(n) < 1`, is polynomial in `n`: eventually
`2^{overhead n} ≤ n`, and `1/ε(n) ≤ 2n` for `n ≥ 2`, so `g n ≤ (C·2^p) · n^{2+p}` for large `n`;
`polyInN_of_eventually` handles the remaining `n`. -/
theorem polyInN_of_almostLinearIn {g : ℕ → ℝ} (hg : ∀ n : ℕ, 0 ≤ g n) {eps : ℕ → ℝ}
    (hpos : ∀ n, 0 < eps n) (hlt : ∀ n, eps n < 1) (hge : ∀ n, floorError n ≤ eps n)
    (h : AlmostLinearIn fun n _ => g n) : PolyInN g := by
  obtain ⟨overhead, hover, C, p, hC, hp, hbound⟩ := h
  obtain ⟨N, hN⟩ := hover.exists_two_rpow_le
  refine polyInN_of_eventually hg
    ⟨N, C * (2 : ℝ) ^ p, (2 : ℝ) + p, mul_pos hC (Real.rpow_pos_of_pos two_pos p),
      by linarith, fun n hNn h2n => ?_⟩
  have hA2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
  have hApos : (0 : ℝ) < (n : ℝ) := by linarith
  have hie0 : 0 ≤ PCP.inverseErrorScale (eps n) := by
    unfold PCP.inverseErrorScale
    exact (one_div_pos.mpr (hpos n)).le
  calc g n
      ≤ C * (n : ℝ) * (2 : ℝ) ^ overhead n * PCP.inverseErrorScale (eps n) ^ p :=
        hbound n (eps n) h2n (hpos n) (hlt n)
    _ ≤ C * (n : ℝ) * (n : ℝ) * (2 * (n : ℝ)) ^ p :=
        four_factor_le hC.le hApos.le (Real.rpow_nonneg hie0 p) (hN n hNn h2n)
          (Real.rpow_le_rpow hie0 (inverseErrorScale_le_two_mul hge n h2n) hp)
    _ = C * (2 : ℝ) ^ p * (n : ℝ) ^ ((2 : ℝ) + p) := by
        rw [Real.mul_rpow (by norm_num) hApos.le, ← mul_mul_rpow_two_add hApos]
        ring

/-- The floor `ε₀(n) = 1/(n+2)` is inverse-polynomial in the two-sided sense of
`PCP.SlidingScale.InversePolyInN`. -/
theorem inversePolyInN_floorError : InversePolyInN floorError :=
  inversePolyInN_one_div_add_const (by norm_num : (0:ℝ) ≤ 2)

/-! ## Conjecture 2.3 implies Conjecture 2.2 -/

/-- **Conjecture 2.3 implies Conjecture 2.2.** Take the floor `ε₀(n) := 1/(n + 2)`; for any
error function above it, the reduction given by Conjecture 2.3 has a polynomial alphabet, and its
size `n^{1+o(1)} · poly(1/ε)` is `poly(n)` because `1/ε ≤ n + 2`. -/
theorem projectionGamesConjecture_of_almostLinear {P : SizedPromiseProblem}
    (h : ProjectionGamesConjectureAlmostLinear P) : ProjectionGamesConjecture P := by
  refine ⟨floorError, inversePolyInN_floorError, floorError_lt_one, fun eps hpos hlt hge => ?_⟩
  obtain ⟨R, hAlph, hSize⟩ := h eps hpos hlt
  refine ⟨R, hAlph, ?_⟩
  exact polyInN_of_almostLinearIn (g := fun n => (R.sizeBound n : ℝ))
    (fun n => Nat.cast_nonneg _) hpos hlt hge hSize

/-! ## The §3 observation: near-exponential ETH lower bounds -/

/-- The size relation behind the column's §3 remark that, under the Exponential Time
Hypothesis, Conjecture 2.3 shows that approximating Label-Cover up to factor `ε` requires
nearly exponential time.

The proposition asserts: if Conjecture 2.3 holds for `P`, then for every fixed error
`ε ∈ (0,1)` there is a reduction whose output has polynomial alphabet and size at most
`C · n · 2^{overhead n} = n^{1+o(1)}`, almost linear in the Sat instance, with the `poly(1/ε)`
factor absorbed into the constant. The complexity-theoretic half of the remark ("Sat requires
time `2^{Ω(n)}`" and the resulting `2^{N^{1-o(1)}}` time lower bound for Label-Cover) is not
expressible here, since the library has no computational model and hence no notion of running
time (see `PCP.SlidingScale.Conjectures`). The size relation is what drives it: an algorithm
for the produced Label-Cover instances of size `N = n^{1+o(1)}` running in time
`2^{N^{1-Ω(1)}}` would decide Sat in time `2^{o(n)}`. -/
def AlmostLinearGivesETHLowerBound (P : SizedPromiseProblem) : Prop :=
  ProjectionGamesConjectureAlmostLinear P →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ R : LabelCoverReduction P fun _ => ε,
        R.HasPolyAlphabet ∧
          ∃ overhead : ℕ → ℝ, SubLogOverhead overhead ∧
            ∃ C : ℝ, 0 < C ∧
              ∀ n : ℕ, 2 ≤ n → (R.sizeBound n : ℝ) ≤ C * (n : ℝ) * (2 : ℝ) ^ overhead n

/-- `AlmostLinearGivesETHLowerBound P` holds for every `P`: at a constant error `ε` the
`poly(1/ε)` factor of the almost-linear size bound is a constant, so the output size is at most
`C' · n · 2^{overhead n}` with `C' := C · (1/ε)^p`. -/
theorem almostLinearGivesETHLowerBound (P : SizedPromiseProblem) :
    AlmostLinearGivesETHLowerBound P := by
  intro h ε hε hε1
  obtain ⟨R, hAlph, hSize⟩ := h (fun _ => ε) (fun _ => hε) (fun _ => hε1)
  obtain ⟨overhead, hover, C, p, hC, hp, hbound⟩ := hSize
  have hie : 0 < PCP.inverseErrorScale ε := by
    unfold PCP.inverseErrorScale
    exact one_div_pos.mpr hε
  refine ⟨R, hAlph, overhead, hover, C * PCP.inverseErrorScale ε ^ p,
    mul_pos hC (Real.rpow_pos_of_pos hie p), fun n hn => ?_⟩
  calc (R.sizeBound n : ℝ)
      ≤ C * (n : ℝ) * (2 : ℝ) ^ overhead n * PCP.inverseErrorScale ε ^ p :=
        hbound n ε hn hε hε1
    _ = C * PCP.inverseErrorScale ε ^ p * (n : ℝ) * (2 : ℝ) ^ overhead n := by ring

end

end PCP.SlidingScale
