import PCP.SlidingScale.Conjectures
import PCP.SlidingScale.ProjectionToPCP
import PCP.Composition.Soundness
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# §6.2 Alphabet reduction by composition

Source: Moshkovitz, *Sliding Scale Conjectures in PCP* (2019), §6.2.

`AlphabetReductionOp` describes the operation §6.2 asks for: it maps a projection game of size
`S`, arbitrary alphabet and gap `(1, ε)` to one of size `poly(S)`, alphabet `poly(1/ε)` and gap
`(1, C·ε)`, where the size polynomial does not depend on the input alphabet. Together with the
Moshkovitz–Raz low-error PCP (`LowErrorLargeAlphabetLabelCover`), such an operation implies the
Projection Games Conjecture and the Sliding Scale Conjecture
(`slidingScaleConjecture_of_alphabetReduction`).

`CompositionProfile` records the range of errors at which a composition method applies, its
query count and its alphabet size. The query-increasing, high-error and exponential-alphabet
profiles of the known methods each fail a clause of `CompositionProfile.IsSlidingScaleShaped`
(`not_isSlidingScaleShaped_of_known_obstruction`). The exponential obstruction is proved at the
rate `2^(1/ε)`; the class of bounds `ExpPolyBase2In1OverEps` is separated from `PolyIn1OverEps`
by `expPolyIn1OverEps_not_imp_polyIn1OverEps`.

`PCP.ProjectionDPCP.distributionalSoundness_of_compositionSoundnessWitness` (in
`PCP.Composition.Soundness`) gives composition soundness with error `δOuter + δInner + η`; its
restatement `distributionalSoundness_of_compositionBudget` at the end of this file shows the
additive error cost of composition. The Dinur–Harsha code-concatenation construction
`PCP.DinurHarsha.alphabetReduce` has error `δ ↦ δ + 3η`, but is stated for the Label Cover type
`PCP.DinurHarsha.LabelCover`. Its transfer to `BundledProjectionGame`, and a
`CompositionProfile` satisfying `ExponentialAlphabetComposition`, are not formalized here.
-/

namespace PCP.SlidingScale

noncomputable section

open PCP Filter Asymptotics

/-! ## Elementary analytic facts

These concern the two scales `PolyIn1OverEps` and `PolyInN` of `PCP.SlidingScale.Basic` and are
used to push a bound through a composition step. -/

/-- Rounding a bound `a * y` (with `y ≥ 1`) up to an integer costs only `a ↦ a + 1`.

This turns the real-valued bounds of an `AlphabetReductionOp` into the `ℕ`-valued
`sizeBound`/`alphabetBound` fields of a `LabelCoverReduction`. -/
theorem natCast_ceil_le_succ_mul {x a y : ℝ} (ha : 0 ≤ a) (hy : 1 ≤ y) (hxy : x ≤ a * y) :
    ((⌈x⌉₊ : ℕ) : ℝ) ≤ (a + 1) * y := by
  rcases le_or_gt x 0 with h | h
  · rw [Nat.ceil_eq_zero.mpr h]
    have : (0 : ℝ) ≤ (a + 1) * y := by nlinarith
    simpa using this
  · have h1 : ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one h.le
    nlinarith

/-- If `x ≤ y` in `ℝ` and `x` is a cast natural number, then `x ≤ ⌈y⌉₊` in `ℕ`. -/
theorem le_ceil_of_natCast_le {m : ℕ} {y : ℝ} (h : (m : ℝ) ≤ y) : m ≤ ⌈y⌉₊ := by
  exact_mod_cast h.trans (Nat.le_ceil y)

/-- A polynomially bounded quantity stays polynomially bounded after being raised to a
nonnegative power, scaled, and rounded up. -/
theorem polyInN_ceil_rpow {g : ℕ → ℝ} {c q : ℝ} (hg : PolyInN g) (hg0 : ∀ n, 0 ≤ g n)
    (hc : 0 < c) (hq : 0 ≤ q) : PolyInN (fun n => ((⌈c * g n ^ q⌉₊ : ℕ) : ℝ)) := by
  obtain ⟨K, r, hK, hr, hb⟩ := hg
  refine ⟨c * K ^ q + 1, r * q, by positivity, mul_nonneg hr hq, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hstep : c * g n ^ q ≤ (c * K ^ q) * ((n : ℝ) ^ (r * q)) := by
    have h1 : g n ^ q ≤ (K * (n : ℝ) ^ r) ^ q :=
      Real.rpow_le_rpow (hg0 n) (hb n hn) hq
    have h2 : (K * (n : ℝ) ^ r) ^ q = K ^ q * ((n : ℝ) ^ (r * q)) := by
      rw [Real.mul_rpow hK.le (Real.rpow_nonneg hn0 r), Real.rpow_mul hn0]
    calc c * g n ^ q ≤ c * (K * (n : ℝ) ^ r) ^ q := by
          exact mul_le_mul_of_nonneg_left h1 hc.le
      _ = (c * K ^ q) * ((n : ℝ) ^ (r * q)) := by rw [h2, mul_assoc]
  exact natCast_ceil_le_succ_mul (by positivity) (one_le_natCast_rpow hn (mul_nonneg hr hq)) hstep

/-- Scaling an inverse-polynomial floor by a positive constant keeps it inverse-polynomial. -/
theorem PolyLowerBoundInN.const_mul {f : ℕ → ℝ} (hf : PolyLowerBoundInN f) {c : ℝ} (hc : 0 < c) :
    PolyLowerBoundInN (fun n => c * f n) := by
  obtain ⟨C, p, hC, hp, hb⟩ := hf
  refine ⟨C / c, p, div_pos hC hc, hp, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hpow : (0 : ℝ) < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn0 p
  have key : 1 / (C / c * (n : ℝ) ^ p) = c * (1 / (C * (n : ℝ) ^ p)) := by
    field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_left (hb n hn) hc.le

/-! ## `exp(poly(1/ε))` is not `poly(1/ε)`

This is the quantitative content of the third obstruction of §6.2: an alphabet that is
"independent of `n` but exponentially large in `1/ε`" is *not* an alphabet of size
`poly(1/ε)`. -/

/-- If `y` is at most `1/(|C|+1)` of `z`, then `C * y` is strictly below `z`. -/
theorem mul_lt_of_le_inv_abs_mul {C y z : ℝ} (hz : 0 < z) (hy0 : 0 ≤ y)
    (hy : y ≤ (1 / (|C| + 1)) * z) : C * y < z := by
  have habs : (0 : ℝ) < |C| + 1 := by positivity
  have h1 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hy0
  have h2 : |C| * y ≤ |C| * ((1 / (|C| + 1)) * z) := mul_le_mul_of_nonneg_left hy (abs_nonneg C)
  have hfrac : |C| * (1 / (|C| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one habs]
    linarith
  have h3 : |C| * ((1 / (|C| + 1)) * z) < z := by
    calc |C| * ((1 / (|C| + 1)) * z) = (|C| * (1 / (|C| + 1))) * z := by ring
      _ < 1 * z := by exact mul_lt_mul_of_pos_right hfrac hz
      _ = z := one_mul z
  linarith

/--
**`2 ^ (1/ε)` outgrows every polynomial in `1/ε`.**

For every constant `C` and exponent `p` there is an error `ε ∈ (0, 1)` at which the
exponential alphabet `2 ^ (1/ε)` exceeds the polynomial bound `C · (1/ε) ^ p`.  This is the
analysis lemma behind `ExponentialAlphabetComposition` failing the `poly(1/ε)` alphabet clause
of the Sliding Scale Conjecture.
-/
theorem exists_two_rpow_gt_poly (C p : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      C * (inverseErrorScale ε) ^ p < (2 : ℝ) ^ (inverseErrorScale ε) := by
  have hcpos : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  have hlo := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) ⌈p⌉₊ one_lt_two).def hcpos
  obtain ⟨n, hn2, hn⟩ := ((eventually_ge_atTop 2).and hlo).exists
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_of_lt hn2
  have hx0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hx1
  refine ⟨1 / (n : ℝ), by positivity, ?_, ?_⟩
  · rw [div_lt_one hx0]
    exact_mod_cast lt_of_lt_of_le (by norm_num) hn2
  · have hinv : inverseErrorScale (1 / (n : ℝ)) = (n : ℝ) := by
      unfold inverseErrorScale
      rw [one_div_one_div]
    rw [hinv]
    -- the little-`o` bound, with the norms removed
    have hnorm : (n : ℝ) ^ (⌈p⌉₊ : ℕ) ≤ (1 / (|C| + 1)) * (2 : ℝ) ^ (n : ℕ) := by
      have h2 : ‖(2 : ℝ) ^ (n : ℕ)‖ = (2 : ℝ) ^ (n : ℕ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖(n : ℝ) ^ (⌈p⌉₊ : ℕ)‖ = (n : ℝ) ^ (⌈p⌉₊ : ℕ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [h1, h2] at hn
      exact hn
    -- compare the real exponent `p` with the natural exponent `⌈p⌉₊`
    have hrpow : (n : ℝ) ^ p ≤ (n : ℝ) ^ (⌈p⌉₊ : ℕ) := by
      rw [← Real.rpow_natCast (n : ℝ) ⌈p⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil p)
    have hcast : (2 : ℝ) ^ ((n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℕ) := Real.rpow_natCast (2 : ℝ) n
    rw [hcast]
    refine mul_lt_of_le_inv_abs_mul (by positivity) (Real.rpow_nonneg hx0.le p) ?_
    exact hrpow.trans hnorm

/-- `f ε ≤ 2 ^ (poly(1/ε))`: the alphabet scale of [34] and [18]. -/
def ExpPolyBase2In1OverEps (f : ℝ → ℝ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → f ε ≤ (2 : ℝ) ^ (C * (inverseErrorScale ε) ^ p)

/-- The canonical exponential alphabet `ε ↦ 2 ^ (1/ε)`. -/
def twoPowInverseError (ε : ℝ) : ℝ := (2 : ℝ) ^ (inverseErrorScale ε)

/-- `2 ^ (1/ε)` is of the form `2 ^ (poly(1/ε))`. -/
theorem expPolyIn1OverEps_twoPowInverseError : ExpPolyBase2In1OverEps twoPowInverseError := by
  refine ⟨1, 1, one_pos, zero_le_one, fun ε hε hε1 => ?_⟩
  unfold twoPowInverseError
  rw [Real.rpow_one, one_mul]

/-- **`2 ^ (1/ε)` is not `poly(1/ε)`.** -/
theorem not_polyIn1OverEps_twoPowInverseError : ¬ PolyIn1OverEps twoPowInverseError := by
  rintro ⟨C, p, _, _, hb⟩
  obtain ⟨ε, hε, hε1, hgt⟩ := exists_two_rpow_gt_poly C p
  exact absurd (hb ε hε hε1) (not_le.mpr hgt)

/-- **The `exp(poly(1/ε))` guarantee of [34, 18] does not give a `poly(1/ε)` alphabet**: not every
function bounded by `2 ^ (C · (1/ε)^p)` is bounded by a polynomial in `1/ε` (the witness is
`twoPowInverseError`). So the alphabet bound that the known low-error composition methods provide
cannot be upgraded, by itself, to the bound the Sliding Scale Conjecture asks for. -/
theorem expPolyIn1OverEps_not_imp_polyIn1OverEps :
    ¬ ∀ f : ℝ → ℝ, ExpPolyBase2In1OverEps f → PolyIn1OverEps f := fun h =>
  not_polyIn1OverEps_twoPowInverseError (h _ expPolyIn1OverEps_twoPowInverseError)

/-! ## The operation §6.2 asks for -/

/-- Dividing a positive error by `c ≥ 1` keeps it positive. -/
theorem scaledError_pos {c e : ℝ} (hc : 1 ≤ c) (he : 0 < e) : 0 < e / c :=
  div_pos he (lt_of_lt_of_le zero_lt_one hc)

theorem scaledError_lt_one {c e : ℝ} (hc : 1 ≤ c) (he0 : 0 < e) (he : e < 1) : e / c < 1 :=
  lt_of_le_of_lt (div_le_self he0.le hc) he

theorem mul_scaledError {c e : ℝ} (hc : 1 ≤ c) : c * (e / c) = e :=
  mul_div_cancel₀ e (by linarith : c ≠ 0)

/-- Rescaling the error rescales the inverse-error scale. -/
theorem inverseErrorScale_div {c e : ℝ} (hc : 1 ≤ c) (he : 0 < e) :
    inverseErrorScale (e / c) = c * inverseErrorScale e := by
  have hc0 : c ≠ 0 := by linarith
  unfold inverseErrorScale
  field_simp

/--
**The alphabet-reduction operation of §6.2.**

An operation on projection Label-Cover instances that, for every target error `ε ∈ (0,1)`:

* preserves perfect completeness (`completeness`);
* degrades soundness from `ε` to `C · ε` for the universal constant `C = errorBlowup`
  (`soundness`);
* produces alphabets of size `poly(1/ε)` (`leftAlphabet_le`, `rightAlphabet_le`);
* produces an instance of size `poly(S)` from an instance of size `S` (`size_le`).

The content of §6.2 is in what is *absent* from the signature: the size bound
`sizeConst * S ^ sizeExp` and the alphabet bounds do not mention the input alphabet size `A`. A
composition step that costs `poly(S, A)` is easy and useless here (with `A` already exponential
in `1/ε`, and `1/ε` as large as `poly(n)`, the size would not be `poly(n)`); the column's
"without increasing other parameters substantially" is this uniformity in `A`. `errorBlowup` is
at least `1` because composition adds error; compare `distributionalSoundness_of_compositionBudget`
at the end of this file, where the composed error is the sum `δOuter + δInner + η`.

No such operation is known; it is a hypothesis of `slidingScaleConjecture_of_alphabetReduction`
and is not asserted anywhere in this library.
-/
structure AlphabetReductionOp where
  /-- The operation itself: an instance and a target error go to a reduced-alphabet instance. -/
  reduce : BundledProjectionGame → ℝ → BundledProjectionGame
  /-- The constant `C` by which the soundness error degrades. -/
  errorBlowup : ℝ
  /-- The error blowup is at least `1`: composition can only add error. -/
  one_le_errorBlowup : 1 ≤ errorBlowup
  /-- Leading constant of the `poly(1/ε)` alphabet bound. -/
  alphabetConst : ℝ
  /-- Exponent of the `poly(1/ε)` alphabet bound. -/
  alphabetExp : ℝ
  alphabetConst_pos : 0 < alphabetConst
  alphabetExp_nonneg : 0 ≤ alphabetExp
  /-- Leading constant of the `poly(S)` size bound. -/
  sizeConst : ℝ
  /-- Exponent of the `poly(S)` size bound. -/
  sizeExp : ℝ
  sizeConst_pos : 0 < sizeConst
  sizeExp_nonneg : 0 ≤ sizeExp
  /-- **Completeness is preserved.** -/
  completeness : ∀ (G : BundledProjectionGame) (ε : ℝ), 0 < ε → ε < 1 →
    G.Perfect → (reduce G ε).Perfect
  /-- **Soundness degrades by the constant factor `errorBlowup`.** -/
  soundness : ∀ (G : BundledProjectionGame) (ε : ℝ), 0 < ε → ε < 1 →
    G.No ε → (reduce G ε).No (errorBlowup * ε)
  /-- The produced left alphabet is `poly(1/ε)`, uniformly in the input alphabet. -/
  leftAlphabet_le : ∀ (G : BundledProjectionGame) (ε : ℝ), 0 < ε → ε < 1 →
    ((reduce G ε).sX : ℝ) ≤ alphabetConst * (inverseErrorScale ε) ^ alphabetExp
  /-- The produced right alphabet is `poly(1/ε)`, uniformly in the input alphabet. -/
  rightAlphabet_le : ∀ (G : BundledProjectionGame) (ε : ℝ), 0 < ε → ε < 1 →
    ((reduce G ε).sY : ℝ) ≤ alphabetConst * (inverseErrorScale ε) ^ alphabetExp
  /-- The produced instance is `poly(S)`, uniformly in the input alphabet. -/
  size_le : ∀ (G : BundledProjectionGame) (ε : ℝ), 0 < ε → ε < 1 →
    ((reduce G ε).size : ℝ) ≤ sizeConst * (G.size : ℝ) ^ sizeExp

/-- **The approach of §6.2**: such an operation exists. -/
def AlphabetReduction : Prop := Nonempty AlphabetReductionOp

/-! ## The external low-error PCP of [34]

`LowErrorLargeAlphabetLabelCover` is the Moshkovitz–Raz two-query projection PCP (row 1 of
Table 1 of the column): perfect completeness, sub-constant soundness error `ε`, polynomial
size, and an alphabet that is independent of `n` but of size `exp(poly(1/ε))`. -/

namespace LabelCoverReduction

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ} (R : LabelCoverReduction P eps)

/-- **`|Σ_X|, |Σ_Y| = exp(poly(1/ε))`**: the alphabet bound of [34] and [18].

Contrast `LabelCoverReduction.HasPolyAlphabet`, which is what Conjecture 2.2 demands;
`expPolyIn1OverEps_not_imp_polyIn1OverEps` shows the two are different. -/
def HasExpPolyAlphabet : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ n : ℕ, 2 ≤ n → 0 < eps n → eps n < 1 →
      (R.alphabetBound n : ℝ) ≤ (2 : ℝ) ^ (C * (inverseErrorScale (eps n)) ^ p)

end LabelCoverReduction

/--
**Moshkovitz–Raz [34], Table 1 row 1** (also Dinur–Harsha [18]): a two-query projection PCP
with perfect completeness, error sliding down to `1/poly(n)`, polynomial size, and alphabet
`exp(poly(1/ε))`, independent of `n` but exponential in `1/ε`.

This is an external theorem from the literature ([34]), used as a hypothesis; it is not
formalized here. The conclusion `SlidingScaleConjecture` of this file is stronger than this
hypothesis exactly in the parameter §6.2 is about: a `poly(1/ε)` versus `exp(poly(1/ε))`
alphabet.

The proposition asks, for every `ceiling > 0`, for an inverse-polynomial floor `eps0` with
`eps0 n < ceiling` for all `n`, matching the source's arbitrary-constant error range. The
composition multiplies the floor by `errorBlowup`, so it is applied with
`ceiling = 1 / errorBlowup` to keep the new floor below `1`.
-/
def LowErrorLargeAlphabetLabelCover (P : SizedPromiseProblem) : Prop :=
  ∀ ceiling : ℝ, 0 < ceiling →
    ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧ (∀ n, eps0 n < ceiling) ∧
      ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
        ∃ R : LabelCoverReduction P eps, R.HasExpPolyAlphabet ∧ R.HasPolySize

/-! ## Alphabet reduction implies the Sliding Scale Conjecture -/

namespace AlphabetReductionOp

variable (T : AlphabetReductionOp)

/-- `0 < errorBlowup`. -/
theorem errorBlowup_pos : 0 < T.errorBlowup := lt_of_lt_of_le zero_lt_one T.one_le_errorBlowup

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ}

/-- The alphabet bound the operation meets at target error `eps n` (the operation is run at error
`eps n / errorBlowup`). -/
def composedAlphabetBound (eps : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌈T.alphabetConst * (inverseErrorScale (eps n / T.errorBlowup)) ^ T.alphabetExp⌉₊

/-- The size bound the operation meets on instances of size at most `sizeBound n`. -/
def composedSizeBound (sizeBound : ℕ → ℕ) (n : ℕ) : ℕ :=
  ⌈T.sizeConst * ((sizeBound n : ℕ) : ℝ) ^ T.sizeExp⌉₊

/--
**Applying the operation to a reduction.**

Given a reduction producing instances of value gap `(1, ε/C)`, the operation produces a
reduction with value gap `(1, ε)` — the factor `C` is absorbed by starting from error `ε/C` —
with a `poly(1/ε)` alphabet and a polynomially larger size.
-/
def compose (eps : ℕ → ℝ) (hpos : ∀ n, 0 < eps n) (hlt : ∀ n, eps n < 1)
    (R : LabelCoverReduction P fun n => eps n / T.errorBlowup) : LabelCoverReduction P eps where
  reduce := fun {n} x => T.reduce (R.reduce x) (eps n / T.errorBlowup)
  completeness := fun n x hx =>
    T.completeness _ _ (scaledError_pos T.one_le_errorBlowup (hpos n))
      (scaledError_lt_one T.one_le_errorBlowup (hpos n) (hlt n)) (R.completeness n x hx)
  soundness := fun n x hx => by
    have h := T.soundness (R.reduce x) (eps n / T.errorBlowup)
      (scaledError_pos T.one_le_errorBlowup (hpos n))
      (scaledError_lt_one T.one_le_errorBlowup (hpos n) (hlt n)) (R.soundness n x hx)
    rwa [mul_scaledError T.one_le_errorBlowup] at h
  sizeBound := T.composedSizeBound R.sizeBound
  size_le := fun n x => by
    refine le_ceil_of_natCast_le ?_
    refine (T.size_le (R.reduce x) (eps n / T.errorBlowup)
      (scaledError_pos T.one_le_errorBlowup (hpos n))
      (scaledError_lt_one T.one_le_errorBlowup (hpos n) (hlt n))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ T.sizeConst_pos.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast R.size_le n x) T.sizeExp_nonneg
  alphabetBound := T.composedAlphabetBound eps
  leftAlphabet_le := fun n x =>
    le_ceil_of_natCast_le (T.leftAlphabet_le (R.reduce x) (eps n / T.errorBlowup)
      (scaledError_pos T.one_le_errorBlowup (hpos n))
      (scaledError_lt_one T.one_le_errorBlowup (hpos n) (hlt n)))
  rightAlphabet_le := fun n x =>
    le_ceil_of_natCast_le (T.rightAlphabet_le (R.reduce x) (eps n / T.errorBlowup)
      (scaledError_pos T.one_le_errorBlowup (hpos n))
      (scaledError_lt_one T.one_le_errorBlowup (hpos n) (hlt n)))

/-- The composed reduction has a `poly(1/ε)` alphabet. -/
theorem hasPolyAlphabet_compose (hpos : ∀ n, 0 < eps n) (hlt : ∀ n, eps n < 1)
    (R : LabelCoverReduction P fun n => eps n / T.errorBlowup) :
    (T.compose eps hpos hlt R).HasPolyAlphabet := by
  have hlead : 0 ≤ T.alphabetConst * T.errorBlowup ^ T.alphabetExp :=
    mul_nonneg T.alphabetConst_pos.le (Real.rpow_nonneg T.errorBlowup_pos.le _)
  refine ⟨T.alphabetConst * T.errorBlowup ^ T.alphabetExp + 1, T.alphabetExp,
    by linarith, T.alphabetExp_nonneg, fun n _ hε hε1 => ?_⟩
  have hinv : inverseErrorScale (eps n / T.errorBlowup)
      = T.errorBlowup * inverseErrorScale (eps n) :=
    inverseErrorScale_div T.one_le_errorBlowup (hpos n)
  have hsplit : T.alphabetConst * (inverseErrorScale (eps n / T.errorBlowup)) ^ T.alphabetExp
      = (T.alphabetConst * T.errorBlowup ^ T.alphabetExp) *
        (inverseErrorScale (eps n)) ^ T.alphabetExp := by
    rw [hinv, Real.mul_rpow T.errorBlowup_pos.le
      (le_trans zero_le_one (one_le_inverseErrorScale hε hε1)), mul_assoc]
  exact natCast_ceil_le_succ_mul hlead
    (one_le_inverseErrorScale_rpow hε hε1 T.alphabetExp_nonneg) hsplit.le

/-- If the input reduction has polynomial size, so does the composed reduction. -/
theorem hasPolySize_compose (hpos : ∀ n, 0 < eps n) (hlt : ∀ n, eps n < 1)
    (R : LabelCoverReduction P fun n => eps n / T.errorBlowup) (hR : R.HasPolySize) :
    (T.compose eps hpos hlt R).HasPolySize :=
  polyInN_ceil_rpow hR (fun _ => Nat.cast_nonneg _) T.sizeConst_pos T.sizeExp_nonneg

end AlphabetReductionOp

/--
**Alphabet reduction plus [34] gives the Projection Games Conjecture.**

The Moshkovitz–Raz reduction is invoked at error `ε/C`, and the alphabet-reduction operation
brings the error back to `ε` while replacing the `exp(poly(1/ε))` alphabet by a `poly(1/ε)`
one. The `HasExpPolyAlphabet` clause of the hypothesis is not used: the operation is uniform in
the input alphabet, so any alphabet would do. It is part of `LowErrorLargeAlphabetLabelCover`
because it is what [34] provides, and because it is the parameter the three obstructions below
fail to improve.
-/
theorem projectionGamesConjecture_of_alphabetReduction {P : SizedPromiseProblem}
    (hT : AlphabetReduction) (hMR : LowErrorLargeAlphabetLabelCover P) :
    ProjectionGamesConjecture P := by
  obtain ⟨T⟩ := hT
  obtain ⟨eps0, heps0, hfloor, hR⟩ :=
    hMR (1 / T.errorBlowup) (one_div_pos.mpr T.errorBlowup_pos)
  refine ⟨fun n => T.errorBlowup * eps0 n, heps0.const_mul T.errorBlowup_pos, ?_, ?_⟩
  · intro n
    calc
      T.errorBlowup * eps0 n < T.errorBlowup * (1 / T.errorBlowup) :=
        mul_lt_mul_of_pos_left (hfloor n) T.errorBlowup_pos
      _ = 1 := by simp [T.errorBlowup_pos.ne']
  intro eps hpos hlt hge
  obtain ⟨R, -, hSize⟩ := hR (fun n => eps n / T.errorBlowup)
    (fun n => scaledError_pos T.one_le_errorBlowup (hpos n))
    (fun n => scaledError_lt_one T.one_le_errorBlowup (hpos n) (hlt n))
    (fun n => (le_div_iff₀ T.errorBlowup_pos).mpr (by
      have := hge n
      calc eps0 n * T.errorBlowup = T.errorBlowup * eps0 n := mul_comm _ _
        _ ≤ eps n := this))
  exact ⟨T.compose eps hpos hlt R, T.hasPolyAlphabet_compose hpos hlt R,
    T.hasPolySize_compose hpos hlt R hSize⟩

/--
**A projection Label-Cover instance is a two-query PCP verifier.**

The verifier picks a uniformly random edge, queries the two endpoints, and checks the
projection; completeness and soundness transfer verbatim, and the alphabet and size bounds are
those of the Label-Cover instance. The conversion is
`PCP.SlidingScale.slidingScaleConjecture_of_projectionGames` in `PCP.SlidingScale.ProjectionToPCP`.
-/
theorem slidingScaleConjecture_of_projectionGamesConjecture {P : SizedPromiseProblem}
    (h : ProjectionGamesConjecture P) : SlidingScaleConjecture P :=
  slidingScaleConjecture_of_projectionGames h

/--
**The conditional theorem of §6.2**: an alphabet reduction that does not blow up the other
parameters, applied to the low-error large-alphabet PCP of [34], proves the Sliding Scale
Conjecture.

Both hypotheses are external to the argument:

* `AlphabetReduction` is the approach the column discusses; the theorem is explicitly
  conditional on it ("If we could reduce the alphabet size … we could prove the Sliding
  Scale Conjecture"). It is not asserted anywhere in this library.
* `LowErrorLargeAlphabetLabelCover P` is the theorem of Moshkovitz–Raz [34], used as a black
  box; see its docstring.

The proof combines `projectionGamesConjecture_of_alphabetReduction` with the projection-to-PCP
conversion `PCP.SlidingScale.slidingScaleConjecture_of_projectionGames`
(`PCP.SlidingScale.ProjectionToPCP`).
-/
theorem slidingScaleConjecture_of_alphabetReduction {P : SizedPromiseProblem}
    (hT : AlphabetReduction) (hMR : LowErrorLargeAlphabetLabelCover P) :
    SlidingScaleConjecture P :=
  slidingScaleConjecture_of_projectionGamesConjecture
    (projectionGamesConjecture_of_alphabetReduction hT hMR)

/-! ## The three known obstructions

> Unfortunately, existing composition methods either increase the number of queries [5] or work
> in the regime of error close to 1 [12, 20] or use alphabet that — while independent of `n` —
> is exponentially large in `1/ε` [34, 18].

A composition method is summarised by the three parameters the column names: the range of
errors it is valid for, the number of queries it leaves behind, and the alphabet it produces.
Note that `alphabet` and `queries` are functions of `ε` alone — this already builds in the
"independent of `n`" clause, which is a *feature* of all three methods; the failures are
elsewhere. -/

/-- The parameter profile of a composition method, as a function of the target error `ε`. -/
structure CompositionProfile where
  /-- The errors at which the method is applicable. -/
  Valid : ℝ → Prop
  /-- The number of queries of the composed verifier at error `ε`. -/
  queries : ℝ → ℕ
  /-- The alphabet size of the composed verifier at error `ε`. -/
  alphabet : ℝ → ℝ

namespace CompositionProfile

variable (Prof : CompositionProfile)

/--
What §6.2 needs of a composition method in order to prove the Sliding Scale Conjecture: it must
apply at every error, keep a universally constant number of queries (the `queryCount` field of
`PCPVerifierFamily`, which is a single natural number independent of `ε`), and produce a
`poly(1/ε)` alphabet (`PCPVerifierFamily.HasPolyAlphabet`).
-/
structure IsSlidingScaleShaped : Prop where
  /-- The method applies at every error in `(0,1)`. -/
  valid_all : ∀ ε : ℝ, 0 < ε → ε < 1 → Prof.Valid ε
  /-- The number of queries is a universal constant. -/
  queries_const : ∃ q : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → Prof.queries ε ≤ q
  /-- The alphabet is `poly(1/ε)`. -/
  alphabet_poly : PolyIn1OverEps Prof.alphabet

end CompositionProfile

/--
**Obstruction 1, Arora–Safra [5].**  The original composition increases the number of queries:
each composition level adds queries, so driving the error down to `ε` costs a query count that
grows without bound as `ε → 0`, rather than the universal constant the Sliding Scale
Conjecture demands.
-/
def QueryIncreasingComposition (Prof : CompositionProfile) : Prop :=
  ∀ q : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ q < Prof.queries ε

/--
**Obstruction 2, Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan [12] and Dinur–Reingold [20].**
Composition via robust PCPs of proximity / assignment testers is only sound in the
high-error regime: the method is applicable only at errors `ε ≥ 1 - c` for some constant
`c ∈ (0,1)`, whereas the Sliding Scale Conjecture needs `ε` all the way down to `1/poly(n)`.
-/
def HighErrorComposition (Prof : CompositionProfile) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ ε : ℝ, Prof.Valid ε → 1 - c ≤ ε

/--
**Obstruction 3, Moshkovitz–Raz [34] and Dinur–Harsha [18].**  The low-error composition
methods work at every error and keep two queries, but the alphabet they produce, while
independent of `n`, is exponentially large in `1/ε`.  The lower bound is stated at the
canonical rate `2 ^ (1/ε)`; `ExpPolyBase2In1OverEps` records the matching upper bound.
-/
def ExponentialAlphabetComposition (Prof : CompositionProfile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → (2 : ℝ) ^ (inverseErrorScale ε) ≤ Prof.alphabet ε

/-- **[5] fails the constant-query clause.** -/
theorem not_isSlidingScaleShaped_of_queryIncreasing {Prof : CompositionProfile}
    (h : QueryIncreasingComposition Prof) : ¬ Prof.IsSlidingScaleShaped := by
  rintro ⟨-, ⟨q, hq⟩, -⟩
  obtain ⟨ε, hε, hε1, hlt⟩ := h q
  exact absurd (hq ε hε hε1) (not_le.mpr hlt)

/-- **[12, 20] fail the error-range clause**: the method is not even applicable at the errors
the conjecture is about. -/
theorem not_isSlidingScaleShaped_of_highError {Prof : CompositionProfile}
    (h : HighErrorComposition Prof) : ¬ Prof.IsSlidingScaleShaped := by
  rintro ⟨hvalid, -, -⟩
  obtain ⟨c, hc0, hc1, hge⟩ := h
  have hpos : 0 < (1 - c) / 2 := by linarith
  have hlt1 : (1 - c) / 2 < 1 := by linarith
  have := hge _ (hvalid _ hpos hlt1)
  linarith

/-- **[34, 18] fail the `poly(1/ε)` alphabet clause.** -/
theorem not_isSlidingScaleShaped_of_exponentialAlphabet {Prof : CompositionProfile}
    (h : ExponentialAlphabetComposition Prof) : ¬ Prof.IsSlidingScaleShaped := by
  rintro ⟨-, -, ⟨C, p, -, -, hb⟩⟩
  obtain ⟨ε, hε, hε1, hgt⟩ := exists_two_rpow_gt_poly C p
  exact absurd ((h ε hε hε1).trans (hb ε hε hε1)) (not_le.mpr hgt)

/--
**The punchline of §6.2**: none of the three known families of composition methods has the
parameter profile that the Sliding Scale Conjecture requires.
-/
theorem not_isSlidingScaleShaped_of_known_obstruction {Prof : CompositionProfile}
    (h : QueryIncreasingComposition Prof ∨ HighErrorComposition Prof ∨
      ExponentialAlphabetComposition Prof) : ¬ Prof.IsSlidingScaleShaped := by
  rcases h with h | h | h
  · exact not_isSlidingScaleShaped_of_queryIncreasing h
  · exact not_isSlidingScaleShaped_of_highError h
  · exact not_isSlidingScaleShaped_of_exponentialAlphabet h

/-- The profile of the wished-for operation: applicable at every error, two queries (a
projection Label-Cover instance is a two-query test), `poly(1/ε)` alphabet. -/
def AlphabetReductionOp.profile (T : AlphabetReductionOp) : CompositionProfile where
  Valid := fun _ => True
  queries := fun _ => 2
  alphabet := fun ε => T.alphabetConst * (inverseErrorScale ε) ^ T.alphabetExp

/-- The wished-for operation does have the required profile — by construction. -/
theorem AlphabetReductionOp.isSlidingScaleShaped_profile (T : AlphabetReductionOp) :
    T.profile.IsSlidingScaleShaped where
  valid_all := fun _ _ _ => trivial
  queries_const := ⟨2, fun _ _ _ => le_refl 2⟩
  alphabet_poly := ⟨T.alphabetConst, T.alphabetExp, T.alphabetConst_pos, T.alphabetExp_nonneg,
    fun _ _ _ => le_refl _⟩

/--
**No known composition method is the operation §6.2 asks for.**

Combining the two halves: whatever `AlphabetReductionOp` one hopes for, its profile is not the
profile of any of the three known composition families.
-/
theorem profile_ne_of_known_obstruction (T : AlphabetReductionOp) {Prof : CompositionProfile}
    (h : QueryIncreasingComposition Prof ∨ HighErrorComposition Prof ∨
      ExponentialAlphabetComposition Prof) : Prof ≠ T.profile := by
  rintro rfl
  exact not_isSlidingScaleShaped_of_known_obstruction h T.isSlidingScaleShaped_profile

/-! ## Composition adds error -/

/--
A composed decodable PCP whose outer, inner and agreement failures are bounded by `δOuter`,
`δInner`, `η` has distributional soundness error `ε` for every `ε ≥ δOuter + δInner + η`. This
restates `PCP.ProjectionDPCP.distributionalSoundness_of_compositionSoundnessWitness`
(`PCP.Composition.Soundness`) with a slack `ε`.

It is the form of "composition adds error" behind the `AlphabetReductionOp.one_le_errorBlowup`
field: the composed error is a *sum* of the outer, inner and agreement errors.
-/
theorem distributionalSoundness_of_compositionBudget {Stmt Prf Rand Index LocalView : Type*}
    [Fintype Rand] (D : PCP.ProjectionDPCP Stmt Prf Rand Index LocalView)
    {δOuter δInner η ε : ℝ} (W : D.CompositionSoundnessWitness δOuter δInner η)
    (h : δOuter + δInner + η ≤ ε) : D.DistributionalSoundness ε := by
  intro φ π
  obtain ⟨E, hE⟩ := D.distributionalSoundness_of_compositionSoundnessWitness W φ π
  exact ⟨E, fun j => (hE j).trans h⟩

end

end PCP.SlidingScale
