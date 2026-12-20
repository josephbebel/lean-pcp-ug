import PCP.GoldreichSudan.InnerVerifier.Linear
import PCP.GoldreichSudan.Lemma56.WidthThree
import PCP.GoldreichSudan.Lemma56.ConstraintTable
import PCP.GoldreichSudan.Lemma56.WidthThreeTable
import PCP.GoldreichSudan.Lemma56.CurveCorrection
import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.BGHSV04.Verifier.ZeroLadder
import PCP.MRAlmostLinear.Curve.RandomAnchor
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Basic

universe u v

/-!
# Goldreich–Sudan §5.3, Lemma 5.6 — the ALMSS-based linear inner verifier

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes the algebraic construction of **Lemma 5.6** and its proof: for every pair of
integers `p, ℓ` there is an
`(F₂, (p,ℓ) → (p+3, poly(log pℓ)), ½, γ)`-linear inner verifier whose encoding and proofs have
length `poly(pℓ)` and which uses `O(p log ℓ)` random bits. The construction is a modification of
the intermediate inner verifier of Arora–Lund–Motwani–Sudan–Szegedy [1, §7.5], with extra checks
that force the *modified soundness* condition stated before the proof of Lemma 5.6.

The corrected regular verifier, categorywise line/curve query coverage, parameter assembly, and
the final statement `lemma56` are in the module `PCP.GoldreichSudan.Lemma56.Regular.Parameters`
and the other modules under `PCP.GoldreichSudan.Lemma56.Regular` and
`PCP.GoldreichSudan.Lemma56.SameWitness`. This file provides the algebraic objects and verifier
data that proof uses:

* the parameters `h`, `m`, `m' = 4m+8`, `w = 2(m'+1)h`, `ℓ'' = wd`, `d = 2m'h`;
* the rule sequence `g₀ = f`, `(𝓡₀)`, `(𝓡ᵢ)`;
* the seven conditions (1)–(7) that `Verdict` must check;
* the `p+3` queries of the verdict function.

## The characteristic-two check

`(𝓡₀)` contains the term `α₄ · (g₀(z₄0⃗)² − g₀(z₄0⃗))`, whose purpose is to force
`g₀(z₄0⃗) ∈ {0,1}` — a *quadratic* constraint over the extension field `K`, which Goldreich and
Sudan (GS) nevertheless keep inside an `F₂`-linear system by observing that **`β ↦ β²` is
`F₂`-linear over a field of characteristic two**. That observation is proved here in full:
`sq_add_char_two`, `sq_smul_char_two`, and the bundled `frobLinₗ` and `zeroOneCheckₗ`, together with
`zeroOneCheckₗ_eq_zero_iff` showing that the check does exactly what the paper says it does.

## Defects in the proof of Lemma 5.6

* **The rule `(𝓡ᵢ)` indexes `ζ` from `0`.** It is written `∑_{j=0}^{h-1} u_i^j · g_i(…, ζ_j, …)`,
  but the proof sets `H = {ζ₁, …, ζ_h}` with `K = {ζ₁ = 0, ζ₂ = 1, …}` — `ζ₀` does not exist. The
  intended sum ranges over the `h` elements of `H`; formalized here with a 0-indexed enumeration
  `ζ : Fin h → K` of `H`, so `RuleStep` reads `∑_{j : Fin h} u_i^j · g_i(…, ζ j, …)`.
* **The low-degree extension of `L''` mixes `L''` and `L̂''`.** The display defines `L̂''` but
  the two sentences after it write `L''(α₁,α₂,α₃,z₁,z₂,z₃) = 1` and `L''(⋯) = 0` for the
  *extension*; both mean `L̂''`. Likewise the paper announces `L̂'' : K^{3(m+1)+3} → K` and then
  restricts "for other inputs from `H^{3m+6}`" — `3(m+1)+3 = 3m+6`, so the arities agree, but only
  after unfolding.
* **The displayed `(𝓡₀)` writes `g₁(z₁,…,z₄,α₁,…,α₄)`, i.e. treats the domain `K^{m'}` as
  `(K^{m+1})^4 × K^4`.** That is consistent — `4(m+1) + 4 = 4m + 8 = m'` — but is nowhere stated;
  it is recorded here as `zBlock`/`alphaCoord` together with `zBlock_alphaCoord_card`.
* **The rule `(𝓡ᵢ)` writes `g_{i+1}(u₁,…,u_{i-1}, u_i, u_{i+1}, …, u_{4m+8})`**, listing `u_i`
  twice (once inside the `u₁,…,u_{i-1}` run and once on its own); it is just
  `g_{i+1}(u₁,…,u_{4m+8})`.
* **The description of the verifier's queries says the curve passes "through these `m` points"**
  after having just said there are `w = O(mh)` of them; read `w`.
* **The paper writes `K^ℓ` twice where `K^{ℓ''}` is meant** ("as opposed to `K^ℓ`", "responses to
  these probes are elements of `K^ℓ`"): `ℓ` is the inner verifier's *input* length, and the
  oracles' answers live in `K^{ℓ''}` by the definition of lines and curves over `g`.
* **The merging step assumes `h ≥ m' ≥ p`** to conclude individual degree `≤ 2h`; with
  `h = ⌈log n⌉`, `m = ⌈log n / log log n⌉` and `n = p²ℓ²` this needs `p ≤ 4m+8`, which fails for
  `p` large relative to `ℓ`. GS use Lemma 5.6 only at `p = q = O(1)` (proof of Theorem 5.7), so
  the assumption is harmless there, but it is an unstated hypothesis of the lemma as displayed.
* **Condition (6)'s first-variable degree `p` conflicts with Rule Zero's full-grid Booleanity
  check.** Values on the `p+1` block slices do not force a degree-`p` concatenation to be Boolean
  on the remaining first-coordinate values in `H`. The concrete algebraic core therefore uses the
  complete-grid interpolant and corrects condition (6)'s first-variable bound to `h-1`; see
  `ERRATA.md` E40. This keeps the `2h` Rule-Zero degree budget of the merging step.

## Main definitions

* `sq_add_char_two`, `frobLinₗ`, `zeroOneCheckₗ` — `β ↦ β²` and `β ↦ β² − β` as `F₂`-linear maps
  in characteristic two.
* `mPrime`, `dParam`, `wParam`, `ellPP`, `hParam`, `mParam`, `almssHParam`, `almssMParam`,
  `auxWidth` — the parameters
  `m' = 4m+8`, `d = 2m'h`, `w = 2(m'+1)h`, `ℓ'' = wd`, `h = ⌈log n⌉`, `m = ⌈log n/log log n⌉`,
  `n = p²ℓ²`.
* `zBlock`, `alphaCoord`, `padZero` — the reading of a point of `K^{m'}` as `(z₁,…,z₄,α₁,…,α₄)`
  and the zero-padding `z 0⃗`.
* `RuleZero`, `RuleStep`, `RuleSequence` — `(𝓡₀)`, `(𝓡ᵢ)` and the whole sequence
  `g₀, …, g_{m'+1}` with `g₀ = f`.
* `AlmssCurve`, `curveEval` — the degree-`w` curves.
* `AlmssOracles`, `AlmssChecks` — the oracles the verdict function has access to and the seven
  conditions (1)–(7) it must verify.
* `almssQueryCount` — the `p+3` oracle calls.

## Main results

* `sq_add_char_two`, `sq_smul_char_two`, `zeroOneCheckₗ_eq_zero_iff`, `ruleZero_isF2Linear` —
  the characteristic-two content of `(𝓡₀)`.
* `RuleSequence.finalZero_iff_initialZeroOnGrid` — the complete `m'`-round sum-check ladder of
  the rules `(𝓡ᵢ)`, under the paper's field-size condition `h <= |K|`.
* `zBlock_alphaCoord_card`, `almssQueryCount_eq` — the arithmetic of the domain splitting and of
  the query count.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## `β ↦ β²` is `F₂`-linear in characteristic two -/

section CharTwo

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]

omit [Algebra (ZMod 2) K] in
/-- **The Frobenius identity at `p = 2`** ("the map `β ↦ β²` is an `F₂`-linear
map over fields of characteristic two"): squaring is additive. -/
theorem sq_add_char_two (a b : K) : (a + b) ^ 2 = a ^ 2 + b ^ 2 :=
  add_pow_char a b 2

omit [CharP K 2] in
/-- Squaring commutes with the `F₂`-action, because `c² = c` for `c ∈ F₂`. -/
theorem sq_smul_char_two (c : ZMod 2) (a : K) : (c • a) ^ 2 = c • a ^ 2 := by
  have hc : c ^ 2 = c := by revert c; decide
  rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, hc]

/-- **`β ↦ β²` as an `F₂`-linear map**. This is what makes the constraint
`g₀(z₄0⃗)² = g₀(z₄0⃗)` of `(𝓡₀)` an `F₂`-linear condition despite being quadratic over `K`. -/
def frobLinₗ (K : Type*) [Field K] [CharP K 2] [Algebra (ZMod 2) K] : K →ₗ[ZMod 2] K where
  toFun a := a ^ 2
  map_add' := sq_add_char_two
  map_smul' := sq_smul_char_two

@[simp]
theorem frobLinₗ_apply (a : K) : frobLinₗ K a = a ^ 2 := rfl

/-- **The `0/1` check of `(𝓡₀)`**: `β ↦ β² − β`, an `F₂`-linear map. -/
def zeroOneCheckₗ (K : Type*) [Field K] [CharP K 2] [Algebra (ZMod 2) K] : K →ₗ[ZMod 2] K :=
  frobLinₗ K - LinearMap.id

@[simp]
theorem zeroOneCheckₗ_apply (a : K) : zeroOneCheckₗ K a = a ^ 2 - a := rfl

/-- **The `0/1` check does what the proof of Lemma 5.6 says**: `β² − β = 0` exactly when
`β ∈ {0,1}`. Together with `zeroOneCheckₗ`'s `F₂`-linearity, this is the whole content of the extra
term in `(𝓡₀)` that GS add to enforce the modified soundness condition of §5.3. -/
theorem zeroOneCheckₗ_eq_zero_iff (a : K) : zeroOneCheckₗ K a = 0 ↔ a = 0 ∨ a = 1 := by
  rw [zeroOneCheckₗ_apply]
  constructor
  · intro h
    have hfac : a * (a - 1) = 0 := by ring_nf; linear_combination h
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linear_combination h1)
  · rintro (rfl | rfl) <;> ring

/-- **`(𝓡₀)` is `F₂`-linear in `g₀`**, the point of the paper's characteristic-two observation: the
whole right-hand side of `(𝓡₀)` — the `K`-linear part *and* the quadratic `0/1` term — is an
`F₂`-linear function of the values of `g₀`, so the rule can be checked by an `F₂`-linear system. -/
theorem ruleZero_isF2Linear (coef : K) (Lval : K) (β₁ β₂ β₃ β₄ γ₁ γ₂ γ₃ γ₄ : K) :
    (((β₁ + γ₁) + (β₂ + γ₂) + (β₃ + γ₃)) * Lval
        + coef * (zeroOneCheckₗ K (β₄ + γ₄)))
      = ((β₁ + β₂ + β₃) * Lval + coef * (zeroOneCheckₗ K β₄))
        + ((γ₁ + γ₂ + γ₃) * Lval + coef * (zeroOneCheckₗ K γ₄)) := by
  rw [zeroOneCheckₗ_apply, zeroOneCheckₗ_apply, zeroOneCheckₗ_apply, sq_add_char_two]
  ring

end CharTwo

/-! ## The parameters of the proof of Lemma 5.6 -/

/-- **The width of the auxiliary variable vector `x_{p+1}`**: converting `L`
into width-3 constraints introduces `n = p²ℓ²` auxiliary variables. -/
def auxWidth (p ℓ : ℕ) : ℕ := p ^ 2 * ℓ ^ 2

/-- **`h = ⌈log n⌉`**, the size of the interpolation set `H ⊆ K`. -/
def hParam (n : ℕ) : ℕ := Nat.clog 2 n

/-- **`m = ⌈log n / log h⌉ = Θ(log n / log log n)`**, chosen so that
`h^m ≥ n`, where `h = ⌈log₂ n⌉`.

Using the ceiling logarithm to base `h` records the operational parameter the construction needs:
the least grid dimension whose `h^m` positions fit the length-`n` padded block. -/
def mParam (n : ℕ) : ℕ := Nat.clog (hParam n) n

/-- In the Lemma-5.6 range `4 ≤ n`, the interpolation alphabet size `h = ⌈log₂ n⌉` is a valid
logarithm base. -/
theorem one_lt_hParam {n : ℕ} (hn : 4 ≤ n) : 1 < hParam n := by
  rw [hParam, Nat.lt_clog_iff_pow_lt (by omega)]
  norm_num
  omega

/-- The chosen interpolation grid has enough points for every length-`n` block. -/
theorem le_hParam_pow_mParam {n : ℕ} (hn : 4 ≤ n) :
    n ≤ hParam n ^ mParam n := by
  simpa [mParam] using Nat.le_pow_clog (one_lt_hParam hn) n

/-- The concrete `n = p²ℓ²` auxiliary block of Lemma 5.6 fits in the chosen grid. -/
theorem auxWidth_le_hParam_pow_mParam {p ℓ : ℕ} (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) :
    auxWidth p ℓ ≤ hParam (auxWidth p ℓ) ^ mParam (auxWidth p ℓ) := by
  apply le_hParam_pow_mParam
  unfold auxWidth
  have hp4 : 4 ≤ p ^ 2 := by nlinarith
  exact hp4.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2))

/-- **`m' = 4m + 8`**, the number of variables of the polynomials `g_i`. -/
def mPrime (m : ℕ) : ℕ := 4 * m + 8

/-- **The corrected interpolation-grid size for Lemma 5.6.** The printed
`h = ⌈log₂(p²ℓ²)⌉` does not always contain the `p+1` distinct block tags and does not by itself
justify the later assumption `h ≥ m'`; see `ERRATA.md` E39. Taking the maximum with both required
capacities preserves `h = O_p(log ℓ)` for each fixed query count `p`. -/
def almssHParam (p ℓ : ℕ) : ℕ :=
  max (p + 1) (4 * hParam (auxWidth p ℓ) + 8)

/-- **The corrected grid dimension.** This keeps the paper's operational choice
`m = ⌈log_h(p²ℓ²)⌉`, rather than replacing it by the larger binary logarithm. -/
def almssMParam (p ℓ : ℕ) : ℕ :=
  Nat.clog (almssHParam p ℓ) (auxWidth p ℓ)

/-- The corrected interpolation-grid size is a valid ceiling-logarithm base. -/
theorem one_lt_almssHParam (p ℓ : ℕ) : 1 < almssHParam p ℓ := by
  unfold almssHParam
  omega

/-- The corrected grid contains all `p+1` concatenated block tags. -/
theorem p_add_one_le_almssHParam (p ℓ : ℕ) : p + 1 ≤ almssHParam p ℓ := by
  unfold almssHParam
  exact le_max_left _ _

/-- The corrected grid has enough points for the complete auxiliary block. -/
theorem auxWidth_le_almssHParam_pow_almssMParam (p ℓ : ℕ) :
    auxWidth p ℓ ≤ almssHParam p ℓ ^ almssMParam p ℓ := by
  simpa [almssMParam] using
    Nat.le_pow_clog (one_lt_almssHParam p ℓ) (auxWidth p ℓ)

/-- The corrected grid also satisfies the merged-polynomial degree assumption `m' ≤ h` used in
the merging step of the proof of Lemma 5.6. -/
theorem mPrime_almssMParam_le_almssHParam (p ℓ : ℕ) :
    mPrime (almssMParam p ℓ) ≤ almssHParam p ℓ := by
  have hm : almssMParam p ℓ ≤ hParam (auxWidth p ℓ) := by
    unfold almssMParam hParam
    exact Nat.clog_mono (by omega) (by
      have := one_lt_almssHParam p ℓ
      omega) (by rfl)
  unfold mPrime almssHParam
  omega

/-- **`d = 2m'h`**, the total-degree bound on the merged polynomial `g`. -/
def dParam (h m : ℕ) : ℕ := 2 * mPrime m * h

/-- **`w = 2(m'+1)h`**, the degree of the curves in `𝒞`. -/
def wParam (h m : ℕ) : ℕ := 2 * (mPrime m + 1) * h

/-- **`ℓ'' = wd`**, the length of an answer (before it is written in bits,
which turns it into `ℓ' = ℓ'' log₂|K|`, as in the proof of Lemma 5.6). -/
def ellPP (h m : ℕ) : ℕ := wParam h m * dParam h m

/-- The merged-polynomial degree bound is positive for a nonempty interpolation grid. -/
theorem dParam_pos {h m : ℕ} (hh : 0 < h) : 0 < dParam h m := by
  unfold dParam mPrime
  positivity

/-- The curve-degree bound is positive for a nonempty interpolation grid. -/
theorem wParam_pos {h m : ℕ} (hh : 0 < h) : 0 < wParam h m := by
  unfold wParam mPrime
  positivity

/-- The common unpadded answer length `ℓ'' = wd` is positive. -/
theorem ellPP_pos {h m : ℕ} (hh : 0 < h) : 0 < ellPP h m := by
  unfold ellPP
  exact Nat.mul_pos (wParam_pos hh) (dParam_pos hh)

/-- A line's `d` coefficients fit in the common `wd`-coordinate answer. -/
theorem dParam_le_ellPP {h m : ℕ} (hh : 0 < h) : dParam h m ≤ ellPP h m := by
  unfold ellPP
  exact Nat.le_mul_of_pos_left _ (wParam_pos hh)

/-- The corrected batch has at most `w+1` nodes, while each answer has `wd` coordinates.  This
inequality is the slot-capacity fact used when the finite equation family is embedded into the
response matrix. -/
theorem wParam_add_one_le_ellPP {h m : ℕ} (hh : 0 < h) :
    wParam h m + 1 ≤ ellPP h m := by
  have hw : 0 < wParam h m := wParam_pos hh
  have hmpos : 0 < mPrime m := by
    simp [mPrime]
  have hprod : 1 ≤ mPrime m * h := by
    have : 0 < mPrime m * h := Nat.mul_pos hmpos hh
    omega
  have hd : 2 ≤ dParam h m := by
    unfold dParam
    calc
      2 = 2 * 1 := by omega
      _ ≤ 2 * (mPrime m * h) := Nat.mul_le_mul_left 2 hprod
      _ = 2 * mPrime m * h := by ring
  unfold ellPP
  calc
    wParam h m + 1 ≤ wParam h m * 2 := by omega
    _ ≤ wParam h m * dParam h m := Nat.mul_le_mul_left _ hd

/-- Pad a scalar field answer into the first coordinate of `K^{ℓ''}`. -/
def almssPadScalar {K : Type*} [Zero K] {h m : ℕ} (a : K) : Fin (ellPP h m) → K :=
  fun j => if (j : ℕ) = 0 then a else 0

@[simp]
theorem almssPadScalar_zero {K : Type*} [Zero K] {h m : ℕ} (hh : 0 < h) (a : K) :
    almssPadScalar (m := m) a ⟨0, ellPP_pos hh⟩ = a := by
  simp [almssPadScalar]

/-- Pad a line's `d` coefficients by zero into the common `K^{ℓ''}` answer. -/
def almssPadLine {K : Type*} [Zero K] {h m : ℕ} (hh : 0 < h)
    (v : Fin (dParam h m) → K) : Fin (ellPP h m) → K :=
  Function.extend (Fin.castLEEmb (dParam_le_ellPP hh)) v (fun _ => 0)

@[simp]
theorem almssPadLine_apply {K : Type*} [Zero K] {h m : ℕ} (hh : 0 < h)
    (v : Fin (dParam h m) → K) (j : Fin (dParam h m)) :
    almssPadLine hh v (Fin.castLE (dParam_le_ellPP hh) j) = v j := by
  unfold almssPadLine
  exact (Fin.castLEEmb (dParam_le_ellPP hh)).injective.extend_apply v (fun _ => 0) j

/-- The domain splitting of the proof of Lemma 5.6 really is a splitting: `4(m+1) + 4 = m'`. -/
theorem zBlock_alphaCoord_card (m : ℕ) : 4 * (m + 1) + 4 = mPrime m := by
  simp [mPrime]; ring

/-! ## Reading a point of `K^{m'}` as `(z₁,…,z₄,α₁,…,α₄)` -/

variable {K : Type*} [Field K]

/-- **`z_i`**, the `i`-th of the four `K^{m+1}`-blocks of a point of `K^{m'}`. -/
def zBlock (m : ℕ) (u : Fin (mPrime m) → K) (i : Fin 4) : Fin (m + 1) → K :=
  fun j => u ⟨(i : ℕ) * (m + 1) + (j : ℕ), by
    have hi : (i : ℕ) ≤ 3 := Nat.lt_succ_iff.mp i.isLt
    have hj : (j : ℕ) < m + 1 := j.isLt
    have : (i : ℕ) * (m + 1) + (j : ℕ) < 4 * (m + 1) := by nlinarith
    simp only [mPrime]
    omega⟩

/-- **`α_i`**, the `i`-th of the four trailing scalars of a point of `K^{m'}`. -/
def alphaCoord (m : ℕ) (u : Fin (mPrime m) → K) (i : Fin 4) : K :=
  u ⟨4 * (m + 1) + (i : ℕ), by
    have hi : (i : ℕ) < 4 := i.isLt
    simp only [mPrime]
    omega⟩

/-- **`z 0⃗`**: a `K^{m+1}`-block padded with zeroes to a point of `K^{m'}`. -/
def padZero (m : ℕ) (z : Fin (m + 1) → K) : Fin (mPrime m) → K :=
  fun j => if hj : (j : ℕ) < m + 1 then z ⟨(j : ℕ), hj⟩ else 0

/-- Assemble the four point blocks and four trailing coefficients of `(R₀)` into one point of
`K^(4m+8)`. -/
def ruleZeroPoint {m : ℕ} (z : Fin 4 → Fin (m + 1) → K) (alpha : Fin 4 → K) :
    Fin (mPrime m) → K :=
  fun c =>
    match finSumFinEquiv.symm (Fin.cast (zBlock_alphaCoord_card m).symm c) with
    | .inl ij =>
        let pair := finProdFinEquiv.symm ij
        z pair.1 pair.2
    | .inr i => alpha i

omit [Field K] in
@[simp]
theorem zBlock_ruleZeroPoint {m : ℕ} (z : Fin 4 → Fin (m + 1) → K)
    (alpha : Fin 4 → K) (i : Fin 4) :
    zBlock m (ruleZeroPoint z alpha) i = z i := by
  funext j
  change ruleZeroPoint z alpha ⟨(i : ℕ) * (m + 1) + (j : ℕ), _⟩ = z i j
  unfold ruleZeroPoint
  rw [show Fin.cast (zBlock_alphaCoord_card m).symm
      ⟨(i : ℕ) * (m + 1) + (j : ℕ), _⟩ =
        finSumFinEquiv (.inl (finProdFinEquiv (i, j))) by
      ext
      simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]]
  simp

omit [Field K] in
@[simp]
theorem alphaCoord_ruleZeroPoint {m : ℕ} (z : Fin 4 → Fin (m + 1) → K)
    (alpha : Fin 4 → K) (i : Fin 4) :
    alphaCoord m (ruleZeroPoint z alpha) i = alpha i := by
  change ruleZeroPoint z alpha ⟨4 * (m + 1) + (i : ℕ), _⟩ = alpha i
  unfold ruleZeroPoint
  rw [show Fin.cast (zBlock_alphaCoord_card m).symm
      ⟨4 * (m + 1) + (i : ℕ), _⟩ = finSumFinEquiv (.inr i) by
      ext
      rfl]
  simp

@[simp]
theorem zBlock_padZero_zero {m : ℕ} (z : Fin (m + 1) → K) :
    zBlock m (padZero m z) 0 = z := by
  funext j
  unfold zBlock padZero
  simp [j.isLt]

/-- The two representations of the Rule-Zero interpolation grid are the same finite carrier:
`nodeTailSet nodes 0` views it as `H^(4m+8)`, while `ruleZeroPoint` splits the coordinates into
four points of `H^(m+1)` and four coefficients in `H`. -/
theorem nodeTailSet_zero_iff_ruleZeroGrid {h m : ℕ} (H : Finset K)
    (enum : Fin h ≃ H) (g₁ : (Fin (mPrime m) → K) → K) :
    (∀ u ∈ PCP.BGHSV04.nodeTailSet (m := mPrime m) (fun i => (enum i : K)) 0,
        g₁ u = 0) ↔
      ∀ (z : Fin 4 → Fin (m + 1) → H) (alpha : Fin 4 → H),
        g₁ (ruleZeroPoint (fun i j => (z i j : K)) (fun i => (alpha i : K))) = 0 := by
  constructor
  · intro hvanish z alpha
    apply hvanish
    intro c _
    unfold ruleZeroPoint
    generalize finSumFinEquiv.symm (Fin.cast (zBlock_alphaCoord_card m).symm c) = s
    cases s with
    | inl ij =>
      let pair := finProdFinEquiv.symm ij
      refine ⟨enum.symm (z pair.1 pair.2), ?_⟩
      exact congrArg Subtype.val (enum.apply_symm_apply (z pair.1 pair.2)).symm
    | inr i =>
      refine ⟨enum.symm (alpha i), ?_⟩
      exact congrArg Subtype.val (enum.apply_symm_apply (alpha i)).symm
  · intro hvanish u hu
    let nodeIndex : Fin (mPrime m) → Fin h := fun c =>
      Classical.choose (hu c (Nat.zero_le _))
    have hnodeIndex (c : Fin (mPrime m)) : u c = (enum (nodeIndex c) : K) :=
      Classical.choose_spec (hu c (Nat.zero_le _))
    let nodeValue : Fin (mPrime m) → H := fun c => enum (nodeIndex c)
    have hnodeValue (c : Fin (mPrime m)) : (nodeValue c : K) = u c :=
      (hnodeIndex c).symm
    let z : Fin 4 → Fin (m + 1) → H := fun i j =>
      nodeValue (Fin.cast (zBlock_alphaCoord_card m)
        (finSumFinEquiv (.inl (finProdFinEquiv (i, j)))))
    let alpha : Fin 4 → H := fun i =>
      nodeValue (Fin.cast (zBlock_alphaCoord_card m) (finSumFinEquiv (.inr i)))
    have hv := hvanish z alpha
    have hreconstruct :
        ruleZeroPoint (fun i j => (z i j : K)) (fun i => (alpha i : K)) = u := by
      funext c
      unfold ruleZeroPoint
      generalize hsplit :
        finSumFinEquiv.symm (Fin.cast (zBlock_alphaCoord_card m).symm c) = s
      cases s with
      | inl ij =>
        let pair := finProdFinEquiv.symm ij
        have hc : Fin.cast (zBlock_alphaCoord_card m).symm c =
            finSumFinEquiv (.inl ij) := by
          simpa using congrArg finSumFinEquiv hsplit
        have hc' := congrArg (Fin.cast (zBlock_alphaCoord_card m)) hc
        simp only
        change (nodeValue (Fin.cast (zBlock_alphaCoord_card m)
            (finSumFinEquiv (.inl (finProdFinEquiv (pair.1, pair.2))))) : K) = u c
        rw [show finProdFinEquiv (pair.1, pair.2) = ij by
          exact finProdFinEquiv.apply_symm_apply ij]
        rw [hnodeValue]
        exact congrArg u hc'.symm
      | inr i =>
        have hc : Fin.cast (zBlock_alphaCoord_card m).symm c =
            finSumFinEquiv (.inr i) := by
          simpa using congrArg finSumFinEquiv hsplit
        have hc' := congrArg (Fin.cast (zBlock_alphaCoord_card m)) hc
        simp only
        change (nodeValue (Fin.cast (zBlock_alphaCoord_card m)
            (finSumFinEquiv (.inr i))) : K) = u c
        rw [hnodeValue]
        exact congrArg u hc'.symm
    rw [hreconstruct] at hv
    exact hv

/-! ## The rule sequence -/

/-- **`(𝓡₀)`**:

`g₁(z₁,…,z₄,α₁,…,α₄) = (∑_{i=1}^3 α_i · g₀(z_i 0⃗)) · L̂''(α₁,α₂,α₃,z₁,z₂,z₃)`
`  + α₄ · (g₀(z₄ 0⃗)² − g₀(z₄ 0⃗))`.

The final term is the `0/1` check of the proof of Lemma 5.6; it is quadratic over `K` but
`F₂`-linear (`zeroOneCheckₗ`, `ruleZero_isF2Linear`), which is what keeps the whole system
`F₂`-linear. -/
def RuleZero (m : ℕ) (Lhat : (Fin 3 → K) → (Fin 3 → Fin (m + 1) → K) → K)
    (g₀ g₁ : (Fin (mPrime m) → K) → K) : Prop :=
  ∀ u : Fin (mPrime m) → K,
    g₁ u =
      (∑ i : Fin 3, alphaCoord m u i.castSucc * g₀ (padZero m (zBlock m u i.castSucc)))
          * Lhat (fun i : Fin 3 => alphaCoord m u i.castSucc)
              (fun i : Fin 3 => zBlock m u i.castSucc)
        + alphaCoord m u 3 *
            ((g₀ (padZero m (zBlock m u 3))) ^ 2 - g₀ (padZero m (zBlock m u 3)))

/-- **The grid semantics of Rule Zero**.

For the concrete interpolated constraint table, `g₁` vanishes on the complete Rule-Zero grid
exactly when every selected three-term equation vanishes and every value of `f` on its grid is
Boolean. The two forward implications isolate the summands of `(R₀)` by setting respectively
`α₄ = 0` and `(α₁,α₂,α₃,α₄) = (0,0,0,1)`. -/
theorem ruleZero_gridZero_iff_tableSat [DecidableEq K] (H : Finset K) {m : ℕ}
    (table : Finset (AlmssConstraintTableKey H m)) (hzero : (0 : K) ∈ H)
    (hone : (1 : K) ∈ H) (f : (Fin (m + 1) → K) → K)
    (g₁ : (Fin (mPrime m) → K) → K)
    (hrule : RuleZero m (almssConstraintTableLhat H table)
      (fun u => f (zBlock m u 0)) g₁) :
    (∀ (z : Fin 4 → Fin (m + 1) → H) (alpha : Fin 4 → H),
        g₁ (ruleZeroPoint (fun i j => (z i j : K)) (fun i => (alpha i : K))) = 0) ↔
      (∀ key ∈ table,
          ∑ i : Fin 3, (key.1 i : K) * f (fun j => (key.2 i j : K)) = 0) ∧
        ∀ z : Fin (m + 1) → H, f (fun j => (z j : K)) ^ 2 - f (fun j => (z j : K)) = 0 := by
  constructor
  · intro hvanish
    constructor
    · intro key hkey
      let z : Fin 4 → Fin (m + 1) → H := fun i =>
        if hi : i = 3 then key.2 0 else key.2 ⟨i, by omega⟩
      let alpha : Fin 4 → H := fun i =>
        if hi : i = 3 then ⟨0, hzero⟩ else key.1 ⟨i, by omega⟩
      have hv := hvanish z alpha
      rw [hrule] at hv
      have halpha :
          (fun i : Fin 3 => (alpha i.castSucc : K)) = fun i => (key.1 i : K) := by
        funext i
        have hi : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
        simp [alpha, hi]
      have hz :
          (fun i : Fin 3 => fun j => (z i.castSucc j : K)) =
            fun i j => (key.2 i j : K) := by
        funext i j
        have hi : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
        simp [z, hi]
      simp only [zBlock_ruleZeroPoint, alphaCoord_ruleZeroPoint,
        zBlock_padZero_zero] at hv
      rw [halpha, hz, almssConstraintTableLhat_eval_grid H table key] at hv
      simp [alpha, z, hkey] at hv
      exact hv
    · intro z0
      let z : Fin 4 → Fin (m + 1) → H := fun _ => z0
      let alpha : Fin 4 → H := fun i => if i = 3 then ⟨1, hone⟩ else ⟨0, hzero⟩
      have hv := hvanish z alpha
      rw [hrule] at hv
      have halphaZero : ∀ i : Fin 3, (alpha i.castSucc : K) = 0 := by
        intro i
        have hi : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
        simp [alpha, hi]
      simp only [zBlock_ruleZeroPoint, alphaCoord_ruleZeroPoint,
        zBlock_padZero_zero] at hv
      simp_rw [halphaZero, zero_mul] at hv
      simp [alpha, z] at hv
      exact hv
  · rintro ⟨hconstraints, hbool⟩ z alpha
    rw [hrule]
    simp only [zBlock_ruleZeroPoint, alphaCoord_ruleZeroPoint,
      zBlock_padZero_zero]
    have hbool4 := hbool (z 3)
    have htable := almssConstraintTableLhat_eval_grid H table
      ((fun i => alpha i.castSucc), fun i => z i.castSucc)
    by_cases hmem : ((fun i => alpha i.castSucc), fun i => z i.castSucc) ∈ table
    · have hconstraint := hconstraints _ hmem
      rw [htable]
      simp [hmem, hconstraint, hbool4]
    · rw [htable]
      simp [hmem, hbool4]

/-- **Concrete Rule-Zero semantics for the padded width-three system**.

For the honest low-degree extension of the padded assignment and the concrete table `L''`, the
Rule-Zero polynomial vanishes on its complete grid exactly when the width-three prefix system is
satisfied. This is the paper's link from `(R₀)` back to the original linear equations. -/
theorem almssRuleZero_gridZero_iff_widthThreeSat [DecidableEq K] [Algebra (ZMod 2) K]
    (H : Finset K) {p ell m : ℕ} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (g₁ : (Fin (mPrime m) → K) → K)
    (hrule : RuleZero m
      (almssConstraintTableLhat H
        (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L))
      (fun u => almssWidthThreeLDE H tag Eorig Eaux x y (zBlock m u 0)) g₁) :
    (∀ (z : Fin 4 → Fin (m + 1) → H) (alpha : Fin 4 → H),
        g₁ (ruleZeroPoint (fun i j => (z i j : K)) (fun i => (alpha i : K))) = 0) ↔
      AlmssWidthThreeSat hq L x y := by
  rw [ruleZero_gridZero_iff_tableSat H
    (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L) hzero hone
    (almssWidthThreeLDE H tag Eorig Eaux x y) g₁ hrule]
  constructor
  · rintro ⟨hconstraints, _⟩
    apply (almssWidthThreeConstraintTable_sat_iff
      tag Eorig Eaux hzero hone hq L x y).mp
    intro key hkey
    simpa only [almssConstraintSum, almssWidthThreeLDE_eval_grid] using
      hconstraints key hkey
  · intro hsat
    constructor
    · intro key hkey
      have hconstraints := (almssWidthThreeConstraintTable_sat_iff
        tag Eorig Eaux hzero hone hq L x y).mpr hsat
      simpa only [almssConstraintSum, almssWidthThreeLDE_eval_grid] using
        hconstraints key hkey
    · exact almssWidthThreeLDE_boolean_grid H tag Eorig Eaux x y

/-- **`(𝓡ᵢ)`**:

`g_{i+1}(u₁,…,u_{4m+8}) = ∑_{j} u_i^j · g_i(u₁,…,u_{i-1}, ζ_j, u_{i+1},…,u_{4m+8})`,

the standard sum-check step, which is `K`-linear in `g_i`.

The paper writes the sum as `∑_{j=0}^{h-1}` while numbering `H = {ζ₁,…,ζ_h}` from `1`; here
`ζ : Fin h → K` is a 0-indexed enumeration of `H`, and the exponent is the same 0-indexed `j`. -/
def RuleStep {h m : ℕ} (ζ : Fin h → K) (i : Fin (mPrime m))
    (gi gsucc : (Fin (mPrime m) → K) → K) : Prop :=
  ∀ u : Fin (mPrime m) → K,
    gsucc u = ∑ j : Fin h, (u i) ^ (j : ℕ) * gi (Function.update u i (ζ j))

/-- **The sequence `g₀, g₁, …, g_{m'+1}`** of the proof of Lemma 5.6, with `g₀ = f`, `g₁` obtained
from `g₀` by `(𝓡₀)`, and `g_{i+2}` from `g_{i+1}` by `(𝓡_{i+1})`.

The paper states the intended semantics: `g₁(u⃗) = 0` for all `u⃗ ∈ H^{m'}` is
equivalent to `(x₁,…,x_p) ∈ L`, each `(𝓡ᵢ)` relaxes that condition by one variable, and finally
`g_{m'+1} ≡ 0` iff `(x₁,…,x_p) ∈ L`. The complete `(𝓡ᵢ)` ladder is proved below; the separate
Rule-Zero equivalence with satisfaction is part of `lemma56`. -/
structure RuleSequence (K : Type*) [Field K] (h m : ℕ) where
  /-- The enumeration `ζ` of `H = {ζ₁,…,ζ_h} ⊆ K` (0-indexed here). -/
  ζ : Fin h → K
  /-- The low-degree extension `L̂''` of the constraint system. -/
  Lhat : (Fin 3 → K) → (Fin 3 → Fin (m + 1) → K) → K
  /-- `f : K^{m+1} → K`, the concatenation of `f₁,…,f_{p+1}`. -/
  f : (Fin (m + 1) → K) → K
  /-- The polynomials `g₀, …, g_{m'+1} : K^{m'} → K`. -/
  g : ℕ → (Fin (mPrime m) → K) → K
  /-- **`g₀` is essentially `f`**:
  `g₀(z₁,…,z₄,α₁,…,α₄) = f(z₁)`. -/
  g_zero : ∀ u, g 0 u = f (zBlock m u 0)
  /-- **`(𝓡₀)`**. -/
  rule_zero : RuleZero m Lhat (g 0) (g 1)
  /-- **`(𝓡ᵢ)` for `i = 1, …, m'`**, the step at coordinate `i`. -/
  rule_step : ∀ i : Fin (mPrime m), RuleStep ζ i (g ((i : ℕ) + 1)) (g ((i : ℕ) + 2))

/-! ### Constructing the sum-check sequence -/

/-- The pair state used to construct `g₀, …, g_{m'+1}` from the initial pair `g₀, g₁`.

At state `n`, the first component is `gₙ` and the second component is `gₙ₊₁`.  Advancing the
state applies the paper's recurrence at coordinate `n` whenever that coordinate exists.  The
arbitrary tail after `m'` is only a totality convention; all `RuleSequence` fields use the first
`m'` steps. -/
def ruleSequencePair {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (g0 g1 : (Fin (mPrime m) → K) → K) :
    ℕ → ((Fin (mPrime m) → K) → K) × ((Fin (mPrime m) → K) → K) :=
  Nat.rec (g0, g1) (fun n pair =>
    (pair.2, fun u =>
      if hn : n < mPrime m then
        ∑ j : Fin h, (u ⟨n, hn⟩) ^ (j : ℕ) *
          pair.2 (Function.update u ⟨n, hn⟩ (ζ j))
      else 0))

/-- The `gₙ` component of `ruleSequencePair`. -/
def ruleSequenceG {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (g0 g1 : (Fin (mPrime m) → K) → K) (n : ℕ) :
    (Fin (mPrime m) → K) → K :=
  (ruleSequencePair ζ g0 g1 n).1

@[simp]
theorem ruleSequenceG_zero {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (g0 g1 : (Fin (mPrime m) → K) → K) :
    ruleSequenceG ζ g0 g1 0 = g0 := by
  rfl

@[simp]
theorem ruleSequenceG_one {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (g0 g1 : (Fin (mPrime m) → K) → K) :
    ruleSequenceG ζ g0 g1 1 = g1 := by
  rfl

/-- The recursively constructed functions satisfy every sum-check recurrence required by
`RuleSequence`. -/
theorem ruleSequenceG_step {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (g0 g1 : (Fin (mPrime m) → K) → K) (i : Fin (mPrime m)) :
    RuleStep ζ i (ruleSequenceG ζ g0 g1 ((i : ℕ) + 1))
      (ruleSequenceG ζ g0 g1 ((i : ℕ) + 2)) := by
  intro u
  change (ruleSequencePair ζ g0 g1 ((i : ℕ) + 2)).1 u = _
  rw [show (i : ℕ) + 2 = ((i : ℕ) + 1) + 1 by omega]
  change (ruleSequencePair ζ g0 g1 ((i : ℕ) + 1)).2 u = _
  change
    (if hn : (i : ℕ) < mPrime m then
        ∑ j : Fin h, (u ⟨(i : ℕ), hn⟩) ^ (j : ℕ) *
          (ruleSequencePair ζ g0 g1 (i : ℕ)).2
            (Function.update u ⟨(i : ℕ), hn⟩ (ζ j))
      else 0) = _
  simp [i.isLt]
  rfl

/-! The following constructor realizes the sequence fields directly from the paper's rules. -/

/-- Construct the complete sum-check sequence from the paper's initial function and Rule-Zero
function.  The constructor performs the `m'` subsequent `RuleStep`s rather than taking them as
an additional assumption. -/
def ruleSequenceOfRuleZero {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (Lhat : (Fin 3 → K) → (Fin 3 → Fin (m + 1) → K) → K)
    (f : (Fin (m + 1) → K) → K)
    (g0 g1 : (Fin (mPrime m) → K) → K)
    (hgzero : ∀ u, g0 u = f (zBlock m u 0))
    (hruleZero : RuleZero m Lhat g0 g1) : RuleSequence K h m :=
  { ζ := ζ
    Lhat := Lhat
    f := f
    g := ruleSequenceG ζ g0 g1
    g_zero := by
      intro u
      rw [ruleSequenceG_zero]
      exact hgzero u
    rule_zero := by
      simpa only [ruleSequenceG_zero, ruleSequenceG_one] using hruleZero
    rule_step := by
      intro i
      exact ruleSequenceG_step ζ g0 g1 i }

/-! ### Polynomial realization of a sum-check step -/

/-- The polynomial implementing one `(𝓡ᵢ)` step from a polynomial `p` for
the predecessor level.  Substitution by `ζ j` leaves the other coordinates unchanged, while
the factor `X i ^ j` records the coefficient polynomial in the active coordinate. -/
def ruleStepPolynomial {h m : ℕ} {K : Type*} [Field K]
    (ζ : Fin h → K) (i : Fin (mPrime m))
    (p : MvPolynomial (Fin (mPrime m)) K) :
    MvPolynomial (Fin (mPrime m)) K :=
  ∑ j : Fin h,
    MvPolynomial.X i ^ (j : ℕ) *
      MvPolynomial.bind₁
        (Function.update MvPolynomial.X i (MvPolynomial.C (ζ j))) p

/-- Evaluation of `ruleStepPolynomial` is exactly the paper's sum-check recurrence. -/
theorem ruleStepPolynomial_eval {h m : ℕ} {K : Type*} [Field K]
    (ζ : Fin h → K) (i : Fin (mPrime m))
    (p : MvPolynomial (Fin (mPrime m)) K)
    (u : Fin (mPrime m) → K) :
    MvPolynomial.eval u (ruleStepPolynomial ζ i p) =
      ∑ j : Fin h, (u i) ^ (j : ℕ) *
        MvPolynomial.eval (Function.update u i (ζ j)) p := by
  unfold ruleStepPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [map_mul, map_pow]
  have hbind :
      MvPolynomial.eval u
          (MvPolynomial.bind₁
            (Function.update MvPolynomial.X i (MvPolynomial.C (ζ j))) p) =
        MvPolynomial.eval (Function.update u i (ζ j)) p := by
    change MvPolynomial.eval₂Hom (RingHom.id K) u
        (MvPolynomial.bind₁
          (Function.update MvPolynomial.X i (MvPolynomial.C (ζ j))) p) =
      MvPolynomial.eval (Function.update u i (ζ j)) p
    rw [MvPolynomial.eval₂Hom_bind₁]
    have hfun :
        (fun k : Fin (mPrime m) =>
          MvPolynomial.eval₂Hom (RingHom.id K) u
            (Function.update (MvPolynomial.X : Fin (mPrime m) →
              MvPolynomial (Fin (mPrime m)) K) i (MvPolynomial.C (ζ j)) k)) =
          Function.update u i (ζ j) := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    rw [hfun]
    rfl
  rw [hbind]
  simp

/-- The degree cost of one sum-check step is the active-coordinate exponent range plus the
predecessor degree.  This is the bound used when the levels are later merged. -/
theorem ruleStepPolynomial_totalDegree_le {h m : ℕ} {K : Type*} [Field K]
    (ζ : Fin h → K) (i : Fin (mPrime m))
    (p : MvPolynomial (Fin (mPrime m)) K) :
    (ruleStepPolynomial ζ i p).totalDegree ≤ (h - 1) + p.totalDegree := by
  classical
  unfold ruleStepPolynomial
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro j hj
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  apply Nat.add_le_add
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    calc
      (j : ℕ) * (MvPolynomial.X i : MvPolynomial (Fin (mPrime m)) K).totalDegree ≤
          (j : ℕ) * 1 := Nat.mul_le_mul_left _ (by
            have hX : (MvPolynomial.X i : MvPolynomial (Fin (mPrime m)) K) =
                MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
            rw [hX]
            refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
            simp)
      _ = (j : ℕ) := by simp
      _ ≤ h - 1 := by omega
  · have hcoord : ∀ k : Fin (mPrime m),
        (Function.update (MvPolynomial.X : Fin (mPrime m) →
          MvPolynomial (Fin (mPrime m)) K) i (MvPolynomial.C (ζ j)) k).totalDegree ≤ 1 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp
      · simp only [Function.update_of_ne hk]
        have hX : (MvPolynomial.X k : MvPolynomial (Fin (mPrime m)) K) =
            MvPolynomial.monomial (Finsupp.single k 1) 1 := rfl
        rw [hX]
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        simp
    have hsub := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (R := K) (σ := Fin (mPrime m)) (τ := Fin (mPrime m))
      (Function.update (MvPolynomial.X : Fin (mPrime m) →
        MvPolynomial (Fin (mPrime m)) K) i (MvPolynomial.C (ζ j)))
      (D := 1) hcoord p
    rw [MvPolynomial.aeval_eq_bind₁] at hsub
    simpa using hsub

/-! ### Polynomial realization of Rule Zero -/

/-- The global coordinate occupied by coordinate `j` of block `i` in `K^(m')`. -/
def ruleZeroBlockIndex (m : ℕ) (i : Fin 4) (j : Fin (m + 1)) : Fin (mPrime m) :=
  ⟨(i : ℕ) * (m + 1) + (j : ℕ), by
    have hi : (i : ℕ) ≤ 3 := Nat.lt_succ_iff.mp i.isLt
    have hj : (j : ℕ) < m + 1 := j.isLt
    have hlt : (i : ℕ) * (m + 1) + (j : ℕ) < 4 * (m + 1) := by
      nlinarith
    simp only [mPrime]
    omega⟩

/-- The global coordinate occupied by the trailing coefficient `alpha_i`. -/
def ruleZeroAlphaIndex (m : ℕ) (i : Fin 4) : Fin (mPrime m) :=
  ⟨4 * (m + 1) + (i : ℕ), by
    simp only [mPrime]
    omega⟩

/-- Substitute the `i`-th `z` block into the first `m+1` coordinates and zero-fill the rest. -/
def ruleZeroBlockSubst {m : ℕ} {K : Type*} [Field K]
    (i : Fin 4) :
    Fin (mPrime m) → MvPolynomial (Fin (mPrime m)) K :=
  fun c =>
    if hc : (c : ℕ) < m + 1 then
      MvPolynomial.X (ruleZeroBlockIndex m i ⟨(c : ℕ), hc⟩)
    else MvPolynomial.C 0

/-- Evaluation of the block substitution is the padded block value used by Rule Zero. -/
theorem ruleZeroBlockPolynomial_eval {m : ℕ} {K : Type*} [Field K]
    (i : Fin 4) (p : MvPolynomial (Fin (mPrime m)) K)
    (u : Fin (mPrime m) → K) :
    MvPolynomial.eval u
        (MvPolynomial.bind₁ (ruleZeroBlockSubst i) p) =
      MvPolynomial.eval (padZero m (zBlock m u i)) p := by
  change MvPolynomial.eval₂Hom (RingHom.id K) u
      (MvPolynomial.bind₁ (ruleZeroBlockSubst i) p) =
    MvPolynomial.eval (padZero m (zBlock m u i)) p
  rw [MvPolynomial.eval₂Hom_bind₁]
  have hfun :
      (fun c : Fin (mPrime m) =>
        MvPolynomial.eval₂Hom (RingHom.id K) u (ruleZeroBlockSubst i c)) =
      padZero m (zBlock m u i) := by
    funext c
    by_cases hc : (c : ℕ) < m + 1
    · simp only [ruleZeroBlockSubst, dite_eq_left hc, MvPolynomial.eval₂Hom_X',
        padZero, zBlock]
      congr 1
    · simp [ruleZeroBlockSubst, padZero, hc]
  rw [hfun]
  rfl

/-- Substitute the first three point blocks and alpha coordinates into the flattened `Lhat`
variables used by `almssConstraintTablePolynomial`. -/
def ruleZeroTableSubst {m : ℕ} {K : Type*} [Field K] :
    Fin (AlmssConstraintTableDim m) →
      MvPolynomial (Fin (mPrime m)) K :=
  fun c =>
    match finSumFinEquiv.symm c with
    | .inl i => MvPolynomial.X (ruleZeroAlphaIndex m i.castSucc)
    | .inr ij =>
        let pair := finProdFinEquiv.symm ij
        MvPolynomial.X (ruleZeroBlockIndex m pair.1.castSucc pair.2)

/-- The table substitution evaluates to the split `alpha`/`z` assignment from Rule Zero. -/
theorem ruleZeroTableSubst_eval {m : ℕ} {K : Type*} [Field K]
    (u : Fin (mPrime m) → K) :
    (fun c => MvPolynomial.eval u (ruleZeroTableSubst c)) =
      almssConstraintTableAssignment
        (fun i : Fin 3 => alphaCoord m u i.castSucc)
        (fun i : Fin 3 => zBlock m u i.castSucc) := by
  funext c
  generalize hsplit : finSumFinEquiv.symm c = s
  cases s with
  | inl i =>
      have hc : c = finSumFinEquiv (.inl i) := by
        simpa using congrArg finSumFinEquiv hsplit
      rw [hc]
      simp [ruleZeroTableSubst, ruleZeroAlphaIndex, alphaCoord,
        almssConstraintTableAssignment]
  | inr ij =>
      have hc : c = finSumFinEquiv (.inr ij) := by
        simpa using congrArg finSumFinEquiv hsplit
      rw [hc]
      simp [ruleZeroTableSubst, ruleZeroBlockIndex, zBlock,
        almssConstraintTableAssignment]

/-- The polynomial form of `(R₀)` for a polynomial `Lhat` on the flattened
constraint-table variables and a predecessor polynomial `p` for `g₀`. -/
def ruleZeroPolynomial {m : ℕ} {K : Type*} [Field K]
    (Lhat : MvPolynomial (Fin (AlmssConstraintTableDim m)) K)
    (p : MvPolynomial (Fin (mPrime m)) K) :
    MvPolynomial (Fin (mPrime m)) K :=
  (∑ i : Fin 3,
      MvPolynomial.X (ruleZeroAlphaIndex m i.castSucc) *
        MvPolynomial.bind₁ (ruleZeroBlockSubst i.castSucc) p) *
      MvPolynomial.bind₁ (ruleZeroTableSubst (m := m)) Lhat +
    MvPolynomial.X (ruleZeroAlphaIndex m 3) *
      ((MvPolynomial.bind₁ (ruleZeroBlockSubst 3) p) ^ 2 -
        MvPolynomial.bind₁ (ruleZeroBlockSubst 3) p)

/-- Evaluation of `ruleZeroPolynomial` is exactly the paper's Rule-Zero expression. -/
theorem ruleZeroPolynomial_eval {m : ℕ} {K : Type*} [Field K]
    (Lhat : MvPolynomial (Fin (AlmssConstraintTableDim m)) K)
    (p : MvPolynomial (Fin (mPrime m)) K)
    (u : Fin (mPrime m) → K) :
    MvPolynomial.eval u (ruleZeroPolynomial Lhat p) =
      (∑ i : Fin 3, alphaCoord m u i.castSucc *
          MvPolynomial.eval (padZero m (zBlock m u i.castSucc)) p) *
        MvPolynomial.eval
          (almssConstraintTableAssignment
            (fun i : Fin 3 => alphaCoord m u i.castSucc)
            (fun i : Fin 3 => zBlock m u i.castSucc)) Lhat +
      alphaCoord m u 3 *
        ((MvPolynomial.eval (padZero m (zBlock m u 3)) p) ^ 2 -
          MvPolynomial.eval (padZero m (zBlock m u 3)) p) := by
  unfold ruleZeroPolynomial
  simp only [map_add, map_mul, map_sum, map_pow, map_sub, MvPolynomial.eval_X]
  have hblock (i : Fin 4) :
      MvPolynomial.eval u
          (MvPolynomial.bind₁ (ruleZeroBlockSubst i) p) =
        MvPolynomial.eval (padZero m (zBlock m u i)) p :=
    ruleZeroBlockPolynomial_eval i p u
  have htable :
      MvPolynomial.eval u
          (MvPolynomial.bind₁ (ruleZeroTableSubst (m := m)) Lhat) =
        MvPolynomial.eval
          (almssConstraintTableAssignment
            (fun i : Fin 3 => alphaCoord m u i.castSucc)
            (fun i : Fin 3 => zBlock m u i.castSucc)) Lhat := by
    change MvPolynomial.eval₂Hom (RingHom.id K) u
        (MvPolynomial.bind₁ (ruleZeroTableSubst (m := m)) Lhat) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    have hfun :
        (fun c : Fin (AlmssConstraintTableDim m) =>
          MvPolynomial.eval₂Hom (RingHom.id K) u
            (ruleZeroTableSubst c)) =
        almssConstraintTableAssignment
          (fun i : Fin 3 => alphaCoord m u i.castSucc)
          (fun i : Fin 3 => zBlock m u i.castSucc) := by
      change (fun c => MvPolynomial.eval u (ruleZeroTableSubst c)) = _
      exact ruleZeroTableSubst_eval u
    rw [hfun]
    rfl
  rw [htable]
  simp_rw [hblock]
  rfl

/-- The two parts of the Rule-Zero polynomial have their respective linear and Booleanity degree
costs.  Keeping the maximum explicit is needed for the later sharp `dParam` estimate. -/
theorem ruleZeroPolynomial_totalDegree_le {m : ℕ} {K : Type*} [Field K]
    (Lhat : MvPolynomial (Fin (AlmssConstraintTableDim m)) K)
    (p : MvPolynomial (Fin (mPrime m)) K) :
    (ruleZeroPolynomial Lhat p).totalDegree ≤
      max (1 + p.totalDegree + Lhat.totalDegree) (1 + 2 * p.totalDegree) := by
  classical
  have hX (k : Fin (mPrime m)) :
      (MvPolynomial.X k : MvPolynomial (Fin (mPrime m)) K).totalDegree ≤ 1 := by
    have hmon : (MvPolynomial.X k : MvPolynomial (Fin (mPrime m)) K) =
        MvPolynomial.monomial (Finsupp.single k 1) 1 := rfl
    rw [hmon]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    simp
  have hblock (i : Fin 4) :
      (MvPolynomial.bind₁ (ruleZeroBlockSubst (K := K) i) p).totalDegree ≤ p.totalDegree := by
    have hcoord : ∀ k : Fin (mPrime m),
        (ruleZeroBlockSubst (K := K) i k).totalDegree ≤ 1 := by
      intro k
      by_cases hk : (k : ℕ) < m + 1
      · simp only [ruleZeroBlockSubst, dite_eq_left hk]
        exact hX (ruleZeroBlockIndex m i ⟨(k : ℕ), hk⟩)
      · simp [ruleZeroBlockSubst, hk]
    have hsub := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (R := K) (σ := Fin (mPrime m)) (τ := Fin (mPrime m))
      (ruleZeroBlockSubst (K := K) i) (D := 1) hcoord p
    rw [MvPolynomial.aeval_eq_bind₁] at hsub
    simpa using hsub
  have htable :
      (MvPolynomial.bind₁ (ruleZeroTableSubst (K := K) (m := m)) Lhat).totalDegree ≤
        Lhat.totalDegree := by
    have hcoord : ∀ c : Fin (AlmssConstraintTableDim m),
        (ruleZeroTableSubst (K := K) c).totalDegree ≤ 1 := by
      intro c
      unfold ruleZeroTableSubst
      generalize hsplit : finSumFinEquiv.symm c = s
      cases s with
      | inl i =>
          exact hX (ruleZeroAlphaIndex m i.castSucc)
      | inr ij =>
          let pair := finProdFinEquiv.symm ij
          exact hX (ruleZeroBlockIndex m pair.1.castSucc pair.2)
    have hsub := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (R := K) (σ := Fin (AlmssConstraintTableDim m)) (τ := Fin (mPrime m))
      (ruleZeroTableSubst (K := K) (m := m)) (D := 1) hcoord Lhat
    rw [MvPolynomial.aeval_eq_bind₁] at hsub
    simpa using hsub
  unfold ruleZeroPolynomial
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  apply max_le
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsum :
        (∑ i : Fin 3,
            MvPolynomial.X (ruleZeroAlphaIndex m i.castSucc) *
              MvPolynomial.bind₁ (ruleZeroBlockSubst (K := K) i.castSucc) p).totalDegree ≤
          1 + p.totalDegree := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
      intro i hi
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      exact Nat.add_le_add (hX _) (hblock i.castSucc)
    calc
      (∑ i : Fin 3,
          MvPolynomial.X (ruleZeroAlphaIndex m i.castSucc) *
            MvPolynomial.bind₁ (ruleZeroBlockSubst (K := K) i.castSucc) p).totalDegree +
          (MvPolynomial.bind₁ (ruleZeroTableSubst (K := K) (m := m)) Lhat).totalDegree ≤
          (1 + p.totalDegree) + Lhat.totalDegree :=
        Nat.add_le_add hsum htable
      _ = 1 + p.totalDegree + Lhat.totalDegree := by ring
      _ ≤ max (1 + p.totalDegree + Lhat.totalDegree) (1 + 2 * p.totalDegree) :=
        le_max_left _ _
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hdiff :
        (MvPolynomial.bind₁ (ruleZeroBlockSubst (K := K) 3) p ^ 2 -
            MvPolynomial.bind₁ (ruleZeroBlockSubst (K := K) 3) p).totalDegree ≤
          2 * p.totalDegree := by
      refine (MvPolynomial.totalDegree_sub _ _).trans ?_
      apply max_le
      · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        exact Nat.mul_le_mul_left 2 (hblock 3)
      · exact (hblock 3).trans (by omega)
    calc
      (MvPolynomial.X (ruleZeroAlphaIndex m 3)).totalDegree +
          (MvPolynomial.bind₁ (ruleZeroBlockSubst (K := K) 3) p ^ 2 -
            MvPolynomial.bind₁ (ruleZeroBlockSubst (K := K) 3) p).totalDegree ≤
          1 + 2 * p.totalDegree :=
        Nat.add_le_add (hX _) hdiff
      _ ≤ max (1 + p.totalDegree + Lhat.totalDegree) (1 + 2 * p.totalDegree) :=
        le_max_right _ _

/-! ### The initial polynomial `g₀ = f` -/

/-- The polynomial on the full `m'`-coordinate space whose values are the honest width-three
interpolant on the zero-th block.  This is the polynomial realization of `g₀ = f` from
the proof of Lemma 5.6; the remaining coordinates do not occur in this level. -/
def almssInitialPolynomial [DecidableEq K] [Algebra (ZMod 2) K] {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    MvPolynomial (Fin (mPrime m)) K :=
  MvPolynomial.rename (ruleZeroBlockIndex m 0)
    (almssWidthThreeLDEPolynomial H tag Eorig Eaux x y)

/-- Evaluation of the initial polynomial is exactly the honest `g₀` value on the first block. -/
theorem almssInitialPolynomial_eval [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (u : Fin (mPrime m) → K) :
    MvPolynomial.eval u (almssInitialPolynomial H tag Eorig Eaux x y) =
      almssWidthThreeLDE H tag Eorig Eaux x y (zBlock m u 0) := by
  unfold almssInitialPolynomial almssWidthThreeLDE
  rw [MvPolynomial.eval_rename]
  rfl

/-- Renaming the complete-grid interpolant into the first block does not increase its total
degree.  This is the initial degree input to the Rule-Zero and subsequent Rule-`i` estimates. -/
theorem almssInitialPolynomial_totalDegree_le [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    (almssInitialPolynomial H tag Eorig Eaux x y).totalDegree ≤
      (m + 1) * (H.card - 1) := by
  unfold almssInitialPolynomial
  exact (MvPolynomial.totalDegree_rename_le _ _).trans
    (almssWidthThreeLDEPolynomial_totalDegree_le H tag Eorig Eaux x y)

/-! ### Concrete Rule Zero -/

/-- The concrete polynomial `P₁ = 𝓡₀(P₀)` for the padded width-three instance of `L`. -/
def almssRuleZeroPolynomial [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    MvPolynomial (Fin (mPrime m)) K :=
  ruleZeroPolynomial
    (almssConstraintTablePolynomial H
      (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L))
    (almssInitialPolynomial H tag Eorig Eaux x y)

/-- The initial polynomial evaluated on a zero-padded block is the width-three interpolant on that
block. -/
theorem almssInitialPolynomial_block_eval [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (z : Fin (m + 1) → K) :
    MvPolynomial.eval (padZero m z)
        (almssInitialPolynomial H tag Eorig Eaux x y) =
      almssWidthThreeLDE H tag Eorig Eaux x y z := by
  rw [almssInitialPolynomial_eval, zBlock_padZero_zero]

/-- Evaluation of the concrete Rule-Zero polynomial is the paper's `(R₀)` expression with the
honest width-three interpolant and the concrete constraint-table LDE. -/
theorem almssRuleZeroPolynomial_eval [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (u : Fin (mPrime m) → K) :
    MvPolynomial.eval u (almssRuleZeroPolynomial H tag Eorig Eaux hzero hone hq L x y) =
      (∑ i : Fin 3, alphaCoord m u i.castSucc *
          almssWidthThreeLDE H tag Eorig Eaux x y (zBlock m u i.castSucc)) *
        MvPolynomial.eval
          (almssConstraintTableAssignment
            (fun i : Fin 3 => alphaCoord m u i.castSucc)
            (fun i : Fin 3 => zBlock m u i.castSucc))
          (almssConstraintTablePolynomial H
            (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L)) +
      alphaCoord m u 3 *
        ((almssWidthThreeLDE H tag Eorig Eaux x y (zBlock m u 3)) ^ 2 -
          almssWidthThreeLDE H tag Eorig Eaux x y (zBlock m u 3)) := by
  unfold almssRuleZeroPolynomial
  rw [ruleZeroPolynomial_eval]
  simp_rw [almssInitialPolynomial_block_eval]

/-- The concrete Rule-Zero polynomial has the degree budget needed before the `m'` subsequent
sum-check steps. The first argument of the generic maximum dominates after the two complete-grid
degree bounds are substituted. -/
theorem almssRuleZeroPolynomial_totalDegree_le [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    (almssRuleZeroPolynomial H tag Eorig Eaux hzero hone hq L x y).totalDegree ≤
      1 + (4 * m + 7) * (H.card - 1) := by
  have hgeneric :
      (almssRuleZeroPolynomial H tag Eorig Eaux hzero hone hq L x y).totalDegree ≤
        max
          (1 + (m + 1) * (H.card - 1) +
            AlmssConstraintTableDim m * (H.card - 1))
          (1 + 2 * ((m + 1) * (H.card - 1))) := by
    unfold almssRuleZeroPolynomial
    have hp := almssInitialPolynomial_totalDegree_le H tag Eorig Eaux x y
    have hL := almssConstraintTablePolynomial_totalDegree_le H
        (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L)
    calc
      (ruleZeroPolynomial
          (almssConstraintTablePolynomial H
            (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L))
          (almssInitialPolynomial H tag Eorig Eaux x y)).totalDegree ≤
          max
            (1 + (almssInitialPolynomial H tag Eorig Eaux x y).totalDegree +
              (almssConstraintTablePolynomial H
                (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L)).totalDegree)
            (1 + 2 * (almssInitialPolynomial H tag Eorig Eaux x y).totalDegree) :=
        ruleZeroPolynomial_totalDegree_le _ _
      _ ≤ max
          (1 + (m + 1) * (H.card - 1) +
            AlmssConstraintTableDim m * (H.card - 1))
          (1 + 2 * ((m + 1) * (H.card - 1))) := by
        apply max_le
        · calc
            1 + (almssInitialPolynomial H tag Eorig Eaux x y).totalDegree +
                (almssConstraintTablePolynomial H
                  (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L)).totalDegree ≤
                1 + (m + 1) * (H.card - 1) +
                  (almssConstraintTablePolynomial H
                    (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L)).totalDegree :=
              Nat.add_le_add_right (Nat.add_le_add_left hp 1) _
            _ ≤ 1 + (m + 1) * (H.card - 1) +
                AlmssConstraintTableDim m * (H.card - 1) :=
              Nat.add_le_add_left hL _
            _ ≤ max
                (1 + (m + 1) * (H.card - 1) +
                  AlmssConstraintTableDim m * (H.card - 1))
                (1 + 2 * ((m + 1) * (H.card - 1))) :=
              le_max_left _ _
        · calc
            1 + 2 * (almssInitialPolynomial H tag Eorig Eaux x y).totalDegree ≤
                1 + 2 * ((m + 1) * (H.card - 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 2 hp) 1
            _ ≤ max
                (1 + (m + 1) * (H.card - 1) +
                  AlmssConstraintTableDim m * (H.card - 1))
                (1 + 2 * ((m + 1) * (H.card - 1))) :=
              le_max_right _ _
  refine hgeneric.trans ?_
  apply max_le
  · simp only [AlmssConstraintTableDim]
    ring_nf
    rfl
  · nlinarith

/-! ### Polynomial sum-check ladder -/

/-- The pair state for the polynomial levels `Pₙ`, with the same finite recursion as the function
level sequence.  At state `n`, the first component is `Pₙ` and the second is `Pₙ₊₁`. -/
def ruleSequencePolynomialPair {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (p0 p1 : MvPolynomial (Fin (mPrime m)) K) :
    ℕ → MvPolynomial (Fin (mPrime m)) K × MvPolynomial (Fin (mPrime m)) K :=
  Nat.rec (p0, p1) (fun n pair =>
    (pair.2,
      if hn : n < mPrime m then
        ruleStepPolynomial ζ ⟨n, hn⟩ pair.2
      else 0))

/-- The `Pₙ` component of `ruleSequencePolynomialPair`. -/
def ruleSequencePolynomialG {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (p0 p1 : MvPolynomial (Fin (mPrime m)) K) (n : ℕ) :
    MvPolynomial (Fin (mPrime m)) K :=
  (ruleSequencePolynomialPair ζ p0 p1 n).1

@[simp]
theorem ruleSequencePolynomialG_zero {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (p0 p1 : MvPolynomial (Fin (mPrime m)) K) :
    ruleSequencePolynomialG ζ p0 p1 0 = p0 := by
  rfl

@[simp]
theorem ruleSequencePolynomialG_one {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (p0 p1 : MvPolynomial (Fin (mPrime m)) K) :
    ruleSequencePolynomialG ζ p0 p1 1 = p1 := by
  rfl

/-- Every in-range polynomial level satisfies the paper's next sum-check recurrence. -/
theorem ruleSequencePolynomialG_step {h m : ℕ} {K : Type*} [Field K] (ζ : Fin h → K)
    (p0 p1 : MvPolynomial (Fin (mPrime m)) K) (i : Fin (mPrime m)) :
    ruleSequencePolynomialG ζ p0 p1 ((i : ℕ) + 2) =
      ruleStepPolynomial ζ i (ruleSequencePolynomialG ζ p0 p1 ((i : ℕ) + 1)) := by
  change (ruleSequencePolynomialPair ζ p0 p1 ((i : ℕ) + 2)).1 = _
  rw [show (i : ℕ) + 2 = ((i : ℕ) + 1) + 1 by omega]
  change (ruleSequencePolynomialPair ζ p0 p1 ((i : ℕ) + 1)).2 = _
  change
    (if hn : (i : ℕ) < mPrime m then
        ruleStepPolynomial ζ ⟨(i : ℕ), hn⟩
          (ruleSequencePolynomialPair ζ p0 p1 (i : ℕ)).2
      else 0) = _
  simp [i.isLt]
  rfl

/-- Evaluation of a polynomial level satisfies the function-level sum-check recurrence. -/
theorem ruleSequencePolynomialG_eval_step {h m : ℕ} {K : Type*} [Field K]
    (ζ : Fin h → K) (p0 p1 : MvPolynomial (Fin (mPrime m)) K) (i : Fin (mPrime m))
    (u : Fin (mPrime m) → K) :
    MvPolynomial.eval u (ruleSequencePolynomialG ζ p0 p1 ((i : ℕ) + 2)) =
      ∑ j : Fin h, (u i) ^ (j : ℕ) *
        MvPolynomial.eval (Function.update u i (ζ j))
          (ruleSequencePolynomialG ζ p0 p1 ((i : ℕ) + 1)) := by
  rw [ruleSequencePolynomialG_step]
  exact ruleStepPolynomial_eval ζ i
    (ruleSequencePolynomialG ζ p0 p1 ((i : ℕ) + 1)) u

/-- Degree propagation through the polynomial sum-check ladder.  The range hypothesis is exactly
the `m'+2` levels that are later merged; it avoids assigning a paper meaning to the arbitrary tail
used only to make the recursive definition total. -/
theorem ruleSequencePolynomialG_totalDegree_le {h m : ℕ} {K : Type*} [Field K]
    (ζ : Fin h → K) (p0 p1 : MvPolynomial (Fin (mPrime m)) K)
    (d0 d1 : ℕ) (hp0 : p0.totalDegree ≤ d0) (hp1 : p1.totalDegree ≤ d1)
    (n : ℕ) (hnlevel : n ≤ mPrime m + 1) :
    (ruleSequencePolynomialG ζ p0 p1 n).totalDegree ≤
      if n = 0 then d0 else d1 + (n - 1) * (h - 1) := by
  induction n with
  | zero =>
      simpa [ruleSequencePolynomialG, ruleSequencePolynomialPair] using hp0
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        simpa [ruleSequencePolynomialG, ruleSequencePolynomialPair] using hp1
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hnle : n ≤ mPrime m := by omega
        have hnlevel' : n ≤ mPrime m + 1 := by omega
        have ihn := ih hnlevel'
        have ih' :
            (ruleSequencePolynomialG ζ p0 p1 n).totalDegree ≤
              d1 + (n - 1) * (h - 1) := by
          rw [ite_eq_right hn] at ihn
          exact ihn
        have hi : n - 1 < mPrime m := by
          exact (Nat.sub_lt hnpos (by omega)).trans_le hnle
        let i : Fin (mPrime m) := ⟨n - 1, hi⟩
        have hprev : (i : ℕ) + 1 = n := by
          dsimp [i]
          exact Nat.sub_add_cancel (by omega)
        have hnext : (i : ℕ) + 2 = n + 1 := by
          dsimp [i]
          have hprev' : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
          calc
            n - 1 + 2 = (n - 1 + 1) + 1 := by omega
            _ = n + 1 := by rw [hprev']
        simp only [Nat.succ_ne_zero]
        calc
          (ruleSequencePolynomialG ζ p0 p1 (n + 1)).totalDegree =
              (ruleStepPolynomial ζ i
                (ruleSequencePolynomialG ζ p0 p1 n)).totalDegree := by
            rw [← hnext, ruleSequencePolynomialG_step]
            rw [hprev]
          _ ≤ (h - 1) + (ruleSequencePolynomialG ζ p0 p1 n).totalDegree :=
            ruleStepPolynomial_totalDegree_le ζ i _
          _ ≤ (h - 1) + (d1 + (n - 1) * (h - 1)) :=
            Nat.add_le_add_left ih' (h - 1)
          _ = d1 + ((n + 1) - 1) * (h - 1) := by
            calc
              (h - 1) + (d1 + (n - 1) * (h - 1)) =
                  d1 + ((n - 1) * (h - 1) + (h - 1)) := by ac_rfl
              _ = d1 + ((n - 1 + 1) * (h - 1)) := by
                rw [Nat.add_mul]
                simp
              _ = d1 + (n * (h - 1)) := by rw [Nat.sub_add_cancel hnpos]
              _ = d1 + ((n + 1) - 1) * (h - 1) := by simp

/-- All levels used by the merge are bounded by the larger of the initial level and the final
sum-check cost. -/
theorem ruleSequencePolynomialG_totalDegree_le_of_level {h m : ℕ} {K : Type*} [Field K]
    (ζ : Fin h → K) (p0 p1 : MvPolynomial (Fin (mPrime m)) K)
    (d0 d1 : ℕ) (hp0 : p0.totalDegree ≤ d0) (hp1 : p1.totalDegree ≤ d1)
    (n : Fin (mPrime m + 2)) :
    (ruleSequencePolynomialG ζ p0 p1 (n : ℕ)).totalDegree ≤
      max d0 (d1 + mPrime m * (h - 1)) := by
  by_cases hn : (n : ℕ) = 0
  · have hnfin : n = 0 := Fin.ext hn
    subst n
    simpa using hp0.trans (le_max_left _ _)
  · have hlevel := ruleSequencePolynomialG_totalDegree_le ζ p0 p1 d0 d1 hp0 hp1
      (n : ℕ) (by omega)
    rw [ite_eq_right hn] at hlevel
    have hnm : (n : ℕ) - 1 ≤ mPrime m := by omega
    calc
      (ruleSequencePolynomialG ζ p0 p1 (n : ℕ)).totalDegree ≤
          d1 + ((n : ℕ) - 1) * (h - 1) := hlevel
      _ ≤ d1 + mPrime m * (h - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (h - 1) hnm) d1
      _ ≤ max d0 (d1 + mPrime m * (h - 1)) := le_max_right _ _

/-! ### Concrete polynomial levels -/

/-- The honest polynomial level `Pₙ` in the sum-check sequence of Lemma 5.6. -/
def almssPolynomialLevel [DecidableEq K] [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (n : ℕ) :
    MvPolynomial (Fin (mPrime m)) K :=
  ruleSequencePolynomialG (fun j => (enum j : K))
    (almssInitialPolynomial H tag Eorig Eaux x y)
    (almssRuleZeroPolynomial H tag Eorig Eaux hzero hone hq L x y) n

/-- The concrete level-zero polynomial evaluates to the honest width-three interpolant. -/
theorem almssPolynomialLevel_eval_zero [DecidableEq K] [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (u : Fin (mPrime m) → K) :
    MvPolynomial.eval u
        (almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y 0) =
      almssWidthThreeLDE H tag Eorig Eaux x y (zBlock m u 0) := by
  unfold almssPolynomialLevel
  rw [ruleSequencePolynomialG_zero, almssInitialPolynomial_eval]

/-- The concrete polynomial levels satisfy every subsequent paper Rule-`i` recurrence. -/
theorem almssPolynomialLevel_eval_step [DecidableEq K] [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (i : Fin (mPrime m)) (u : Fin (mPrime m) → K) :
    MvPolynomial.eval u
        (almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y ((i : ℕ) + 2)) =
      ∑ j : Fin h, (u i) ^ (j : ℕ) *
        MvPolynomial.eval (Function.update u i (enum j : K))
          (almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y ((i : ℕ) + 1)) := by
  unfold almssPolynomialLevel
  exact ruleSequencePolynomialG_eval_step (fun j => (enum j : K))
    (almssInitialPolynomial H tag Eorig Eaux x y)
    (almssRuleZeroPolynomial H tag Eorig Eaux hzero hone hq L x y) i u

/-- Every honest polynomial level used by the merge has the concrete degree budget obtained from
the initial polynomial, Rule Zero, and all `m'` Rule-`i` steps. -/
theorem almssPolynomialLevel_totalDegree_le [DecidableEq K] [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (n : Fin (mPrime m + 2)) :
    (almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y (n : ℕ)).totalDegree ≤
      max ((m + 1) * (H.card - 1))
        (1 + (4 * m + 7) * (H.card - 1) + mPrime m * (h - 1)) := by
  unfold almssPolynomialLevel
  apply ruleSequencePolynomialG_totalDegree_le_of_level
    (fun j => (enum j : K))
    (almssInitialPolynomial H tag Eorig Eaux x y)
    (almssRuleZeroPolynomial H tag Eorig Eaux hzero hone hq L x y)
    ((m + 1) * (H.card - 1))
    (1 + (4 * m + 7) * (H.card - 1))
    (almssInitialPolynomial_totalDegree_le H tag Eorig Eaux x y)
    (almssRuleZeroPolynomial_totalDegree_le H tag Eorig Eaux hzero hone hq L x y)
    n

/-! ### Merging the levels into `g` -/

/-- Merge a finite family of level polynomials by Lagrange interpolation in a fresh first
coordinate.  The tail variables are shifted by `Fin.succ`, so the resulting polynomial is on
`K^(m'+1)` as in the proof of Lemma 5.6. -/
def almssMergedPolynomial {r m : ℕ} {K : Type*} [Field K]
    (levelTag : Fin r ↪ K)
    (levels : Fin r → MvPolynomial (Fin (mPrime m)) K) :
    MvPolynomial (Fin (mPrime m + 1)) K :=
  ∑ i : Fin r,
    Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
      (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i) *
      MvPolynomial.rename Fin.succ (levels i)

/-- At each level tag, the merged polynomial evaluates to the corresponding level polynomial.
This is the exact first-coordinate interpolation law used to define `g(levelTag i,u)=g_i(u)`
in the ALMSS construction. -/
theorem almssMergedPolynomial_eval_level {r m : ℕ} {K : Type*} [Field K]
    (levelTag : Fin r ↪ K)
    (levels : Fin r → MvPolynomial (Fin (mPrime m)) K)
    (i : Fin r) (u : Fin (mPrime m) → K) :
    MvPolynomial.eval (Fin.cons (levelTag i) u)
        (almssMergedPolynomial levelTag levels) =
      MvPolynomial.eval u (levels i) := by
  unfold almssMergedPolynomial
  rw [map_sum]
  change (Finset.univ.sum (fun x =>
      (MvPolynomial.eval (Fin.cons (levelTag i) u))
        (Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
          (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) x) *
          MvPolynomial.rename Fin.succ (levels x)))) =
      MvPolynomial.eval u (levels i)
  rw [Finset.sum_eq_single i]
  · simp only [map_mul, MvPolynomial.eval_toMvPolynomial,
      MvPolynomial.eval_rename]
    change Polynomial.eval (levelTag i)
        (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i) *
        MvPolynomial.eval (Fin.cons (levelTag i) u ∘ Fin.succ) (levels i) =
      MvPolynomial.eval u (levels i)
    rw [Lagrange.eval_basis_self (F := K) (s := Finset.univ)
      (v := fun j : Fin r => levelTag j) levelTag.injective.injOn
      (Finset.mem_univ i)]
    have htail : Fin.cons (levelTag i) u ∘ Fin.succ = u := by
      funext j
      rfl
    rw [htail]
    simp
  · intro b _ hbi
    simp only [map_mul, MvPolynomial.eval_toMvPolynomial,
      MvPolynomial.eval_rename]
    change Polynomial.eval (levelTag i)
        (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) b) *
        MvPolynomial.eval (Fin.cons (levelTag i) u ∘ Fin.succ) (levels b) =
      0
    have hzero := Lagrange.eval_basis_of_ne (F := K) (s := Finset.univ)
      (v := fun j : Fin r => levelTag j) (i := b) (j := i) hbi
      (Finset.mem_univ i)
    rw [hzero]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The total degree cost of the first-coordinate merge is the interpolation degree plus the
largest level degree. -/
theorem almssMergedPolynomial_totalDegree_le {r m : ℕ} {K : Type*} [Field K]
    (levelTag : Fin r ↪ K)
    (levels : Fin r → MvPolynomial (Fin (mPrime m)) K) (d : ℕ)
    (hlevels : ∀ i, (levels i).totalDegree ≤ d) :
    (almssMergedPolynomial levelTag levels).totalDegree ≤ (r - 1) + d := by
  unfold almssMergedPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  calc
    (Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
        (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i) *
      MvPolynomial.rename Fin.succ (levels i)).totalDegree ≤
        (Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
          (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i)).totalDegree +
          (MvPolynomial.rename Fin.succ (levels i)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ (r - 1) + d := by
      apply Nat.add_le_add
      · calc
          (Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
              (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i)).totalDegree ≤
              (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i).natDegree :=
            Grassmann.Affine.FiniteDifference.totalDegree_toMvPolynomial_le_natDegree _ _
          _ = (Finset.univ : Finset (Fin r)).card - 1 :=
            Lagrange.natDegree_basis levelTag.injective.injOn (Finset.mem_univ i)
          _ = r - 1 := by simp
      · exact (MvPolynomial.totalDegree_rename_le _ _).trans (hlevels i)

/-- A polynomial renamed through `Fin.succ` does not contain the fresh zero-th variable. -/
lemma degreeOf_rename_succ_zero_le_zero {K : Type*} [Field K]
    {n : ℕ} (p : MvPolynomial (Fin n) K) :
    MvPolynomial.degreeOf (0 : Fin (n + 1)) (MvPolynomial.rename Fin.succ p) ≤ 0 := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  obtain ⟨u, hmap, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero Fin.succ p d
      (MvPolynomial.mem_support_iff.mp hd)
  have hzero : (u.mapDomain Fin.succ) 0 = 0 := by
    classical
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp [Fin.succ_ne_zero]
  have hdzero : d 0 = 0 := by
    rw [← hmap]
    exact hzero
  rw [hdzero]

/-- A variable outside the image of a renaming has degree zero. -/
lemma degreeOf_rename_le_zero_of_not_mem {K : Type*} [Field K]
    {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → τ) (p : MvPolynomial σ K) (q : τ)
    (hf : ∀ i, f i ≠ q) :
    MvPolynomial.degreeOf q (MvPolynomial.rename f p) ≤ 0 := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  obtain ⟨u, hmap, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero f p d
      (MvPolynomial.mem_support_iff.mp hd)
  have hzero : (u.mapDomain f) q = 0 := by
    classical
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp [hf i]
  have hdzero : d q = 0 := by
    rw [← hmap]
    exact hzero
  rw [hdzero]

/-- The merged polynomial has degree at most `m' + 1` in its fresh first variable. -/
theorem almssMergedPolynomial_degreeOf_zero_le {r m : ℕ} {K : Type*} [Field K]
    (levelTag : Fin r ↪ K)
    (levels : Fin r → MvPolynomial (Fin (mPrime m)) K) :
    MvPolynomial.degreeOf (0 : Fin (mPrime m + 1))
        (almssMergedPolynomial levelTag levels) ≤ r - 1 := by
  unfold almssMergedPolynomial
  refine (MvPolynomial.degreeOf_sum_le (0 : Fin (mPrime m + 1))
    (Finset.univ : Finset (Fin r)) (fun i =>
      Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
        (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i) *
      MvPolynomial.rename Fin.succ (levels i))).trans ?_
  apply Finset.sup_le
  intro i hi
  have hfirst :
      MvPolynomial.degreeOf (0 : Fin (mPrime m + 1))
          (Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
            (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i)) ≤
        r - 1 := by
    calc
      _ ≤ (Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
          (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i)).totalDegree :=
        MvPolynomial.degreeOf_le_totalDegree _ _
      _ ≤ (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i).natDegree :=
        Grassmann.Affine.FiniteDifference.totalDegree_toMvPolynomial_le_natDegree _ _
      _ = (Finset.univ : Finset (Fin r)).card - 1 :=
        Lagrange.natDegree_basis levelTag.injective.injOn (Finset.mem_univ i)
      _ = r - 1 := by simp
  have hsecond :
      MvPolynomial.degreeOf (0 : Fin (mPrime m + 1))
          (MvPolynomial.rename Fin.succ (levels i)) ≤ 0 :=
    degreeOf_rename_succ_zero_le_zero (levels i)
  calc
    MvPolynomial.degreeOf (0 : Fin (mPrime m + 1))
        ((Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
          (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i)) *
        MvPolynomial.rename Fin.succ (levels i)) ≤
      MvPolynomial.degreeOf (0 : Fin (mPrime m + 1))
        (Polynomial.toMvPolynomial (0 : Fin (mPrime m + 1))
          (Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j => levelTag j) i)) +
      MvPolynomial.degreeOf (0 : Fin (mPrime m + 1))
        (MvPolynomial.rename Fin.succ (levels i)) :=
      MvPolynomial.degreeOf_mul_le _ _ _
    _ ≤ (r - 1) + 0 := Nat.add_le_add hfirst hsecond
    _ = r - 1 := Nat.add_zero _

/-! ### Honest merged polynomial -/

/-- The honest merged polynomial `g` obtained from all `m'+2` polynomial levels. -/
def almssHonestMergedPolynomial [DecidableEq K] [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) :
    MvPolynomial (Fin (mPrime m + 1)) K :=
  almssMergedPolynomial levelTag
    (fun n => almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y (n : ℕ))

/-- The merged honest polynomial reads back the corresponding sum-check level at each level tag. -/
theorem almssHonestMergedPolynomial_eval_level [DecidableEq K] [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (i : Fin (mPrime m + 2))
    (u : Fin (mPrime m) → K) :
    MvPolynomial.eval (Fin.cons (levelTag i) u)
        (almssHonestMergedPolynomial H enum tag Eorig Eaux hzero hone hq L x y levelTag) =
      MvPolynomial.eval u
        (almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y (i : ℕ)) := by
  unfold almssHonestMergedPolynomial
  exact almssMergedPolynomial_eval_level levelTag
    (fun n => almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y (n : ℕ)) i u

/-- The honest merged polynomial has the paper's total degree `d = 2m'h`, assuming the selected
grid has cardinality `h`. -/
theorem almssHonestMergedPolynomial_totalDegree_le [DecidableEq K] [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (hh : 1 ≤ h) :
    (almssHonestMergedPolynomial H enum tag Eorig Eaux hzero hone hq L x y levelTag).totalDegree ≤
      dParam h m := by
  have hcard : H.card = h := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr enum).symm
  have hlevels : ∀ i : Fin (mPrime m + 2),
      (almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y (i : ℕ)).totalDegree ≤
        max ((m + 1) * (H.card - 1))
          (1 + (4 * m + 7) * (H.card - 1) + mPrime m * (h - 1)) := by
    intro i
    exact almssPolynomialLevel_totalDegree_le H enum tag Eorig Eaux hzero hone hq L x y i
  have hmerge := almssMergedPolynomial_totalDegree_le levelTag
    (fun n => almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y (n : ℕ))
    (max ((m + 1) * (H.card - 1))
      (1 + (4 * m + 7) * (H.card - 1) + mPrime m * (h - 1))) hlevels
  rw [hcard] at hmerge
  have hbound :
      (mPrime m + 2 - 1) +
        max ((m + 1) * (h - 1))
          (1 + (4 * m + 7) * (h - 1) + mPrime m * (h - 1)) ≤
      dParam h m := by
    simp only [dParam, mPrime]
    by_cases hab :
        (m + 1) * (h - 1) ≤
          1 + (4 * m + 7) * (h - 1) + (4 * m + 8) * (h - 1)
    · rw [max_eq_right hab]
      let q := h - 1
      have hq' : h = q + 1 := by
        dsimp [q]
        omega
      have hm : 4 * m + 8 + 2 - 1 = 4 * m + 9 := by omega
      rw [hq', hm]
      simp only [Nat.add_sub_cancel]
      nlinarith
    · have hba :
          1 + (4 * m + 7) * (h - 1) + (4 * m + 8) * (h - 1) ≤
            (m + 1) * (h - 1) := Nat.le_of_not_ge hab
      rw [max_eq_left hba]
      let q := h - 1
      have hq' : h = q + 1 := by
        dsimp [q]
        omega
      have hm : 4 * m + 8 + 2 - 1 = 4 * m + 9 := by omega
      rw [hq', hm]
      simp only [Nat.add_sub_cancel]
      nlinarith
  unfold almssHonestMergedPolynomial
  exact hmerge.trans hbound

/-- The strict form is the coefficient-capacity statement needed before extracting the
line and curve answer tables. -/
theorem almssHonestMergedPolynomial_totalDegree_lt_dParam [DecidableEq K]
    [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (hh : 0 < h) :
    (almssHonestMergedPolynomial H enum tag Eorig Eaux hzero hone hq L x y levelTag).totalDegree <
      dParam h m := by
  have hcard : H.card = h := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr enum).symm
  have hlevels : ∀ i : Fin (mPrime m + 2),
      (almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y (i : ℕ)).totalDegree ≤
        max ((m + 1) * (H.card - 1))
          (1 + (4 * m + 7) * (H.card - 1) + mPrime m * (h - 1)) := by
    intro i
    exact almssPolynomialLevel_totalDegree_le H enum tag Eorig Eaux hzero hone hq L x y i
  have hmerge := almssMergedPolynomial_totalDegree_le levelTag
    (fun n => almssPolynomialLevel H enum tag Eorig Eaux hzero hone hq L x y (n : ℕ))
    (max ((m + 1) * (H.card - 1))
      (1 + (4 * m + 7) * (H.card - 1) + mPrime m * (h - 1))) hlevels
  rw [hcard] at hmerge
  have hbound :
      (mPrime m + 2 - 1) +
        max ((m + 1) * (h - 1))
          (1 + (4 * m + 7) * (h - 1) + mPrime m * (h - 1)) <
      dParam h m := by
    simp only [dParam, mPrime]
    by_cases hab :
        (m + 1) * (h - 1) ≤
          1 + (4 * m + 7) * (h - 1) + (4 * m + 8) * (h - 1)
    · rw [max_eq_right hab]
      let q := h - 1
      have hq' : h = q + 1 := by
        dsimp [q]
        omega
      have hm : 4 * m + 8 + 2 - 1 = 4 * m + 9 := by omega
      rw [hq', hm]
      simp only [Nat.add_sub_cancel]
      nlinarith
    · have hba :
          1 + (4 * m + 7) * (h - 1) + (4 * m + 8) * (h - 1) ≤
            (m + 1) * (h - 1) := Nat.le_of_not_ge hab
      rw [max_eq_left hba]
      let q := h - 1
      have hq' : h = q + 1 := by
        dsimp [q]
        omega
      have hm : 4 * m + 8 + 2 - 1 = 4 * m + 9 := by omega
      rw [hq', hm]
      simp only [Nat.add_sub_cancel]
      nlinarith
  unfold almssHonestMergedPolynomial
  exact lt_of_le_of_lt hmerge hbound

/-- **The complete sum-check ladder in the proof of Lemma 5.6**.

Under the displayed rules `(R_i)`, the final polynomial `g_{m'+1}` vanishes on all of `K^{m'}`
if and only if `g_1` vanishes on the interpolation grid `H^{m'}`. At each rung, the values of the
previous polynomial on the active `H`-fiber are the coefficients of a univariate polynomial of
degree `< h`. The field-size hypothesis `h <= |K|` therefore recovers every coefficient when the
next polynomial vanishes on the whole active axis.

This proves the algebraic propagation the paper asserts for the rules `(R_i)`. The separate
equivalence between `g_1|_{H^{m'}} = 0` and satisfaction of the width-three constraint system is
part of Rule Zero and the low-degree-extension construction. -/
theorem RuleSequence.finalZero_iff_initialZeroOnGrid [Fintype K] {h m : ℕ}
    (S : RuleSequence K h m) (hh : h ≤ Fintype.card K) :
    (∀ u, S.g (mPrime m + 1) u = 0) ↔
      (∀ u ∈ PCP.BGHSV04.nodeTailSet (m := mPrime m) S.ζ 0, S.g 1 u = 0) := by
  apply PCP.BGHSV04.zeroPropagation_ladder hh (fun t => S.g (t + 1))
  intro c u
  rw [S.rule_step c u]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

/-- **The complete concrete algebraic core of Lemma 5.6**.

For the honest padded word, concrete interpolated table, Rule Zero, and every subsequent
sum-check recurrence, the final polynomial vanishes identically exactly when the original
width-three system is satisfied. The explicit enumeration `enum` identifies the `H^(4m+8)`
carrier used by Rule Zero with the node grid used by the sum-check ladder. -/
theorem almssFinalZero_iff_widthThreeSat [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]
    {h p ell m : ℕ} (H : Finset K) (enum : Fin h ≃ H)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (g : ℕ → (Fin (mPrime m) → K) → K)
    (hgzero : ∀ u, g 0 u =
      almssWidthThreeLDE H tag Eorig Eaux x y (zBlock m u 0))
    (hruleZero : RuleZero m
      (almssConstraintTableLhat H
        (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L))
      (g 0) (g 1))
    (hruleStep : ∀ i : Fin (mPrime m),
      RuleStep (fun j => (enum j : K)) i (g ((i : ℕ) + 1)) (g ((i : ℕ) + 2)))
    (hh : h ≤ Fintype.card K) :
    (∀ u, g (mPrime m + 1) u = 0) ↔ AlmssWidthThreeSat hq L x y := by
  let S : RuleSequence K h m :=
    { ζ := fun i => (enum i : K)
      Lhat := almssConstraintTableLhat H
        (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L)
      f := almssWidthThreeLDE H tag Eorig Eaux x y
      g := g
      g_zero := hgzero
      rule_zero := hruleZero
      rule_step := hruleStep }
  have hruleConcrete : RuleZero m
      (almssConstraintTableLhat H
        (almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L))
      (fun u => almssWidthThreeLDE H tag Eorig Eaux x y (zBlock m u 0)) (g 1) := by
    intro u
    rw [hruleZero u]
    simp_rw [hgzero]
  calc
    (∀ u, g (mPrime m + 1) u = 0) ↔
        (∀ u ∈ PCP.BGHSV04.nodeTailSet (m := mPrime m) (fun i => (enum i : K)) 0,
          g 1 u = 0) := RuleSequence.finalZero_iff_initialZeroOnGrid S hh
    _ ↔ (∀ (z : Fin 4 → Fin (m + 1) → H) (alpha : Fin 4 → H),
        g 1 (ruleZeroPoint (fun i j => (z i j : K)) (fun i => (alpha i : K))) = 0) :=
      nodeTailSet_zero_iff_ruleZeroGrid H enum (g 1)
    _ ↔ AlmssWidthThreeSat hq L x y :=
      almssRuleZero_gridZero_iff_widthThreeSat H tag Eorig Eaux hzero hone hq L x y
        (g 1) hruleConcrete

/-! ## Degrees, lines and curves -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- "`F` is a polynomial of total degree at most `dtot` with individual degree at most `dind j` in
variable `j`", the shape in which the proof of Lemma 5.6 states conditions (1), (2), (5) and (6). -/
def IsPolyWithBounds (F : (ι → K) → K) (dtot : ℕ) (dind : ι → ℕ) : Prop :=
  ∃ P : MvPolynomial ι K,
    P.totalDegree ≤ dtot ∧ (∀ j, P.degreeOf j ≤ dind j) ∧ ∀ x, MvPolynomial.eval x P = F x

/-! The next lemma is the aggregate Schwartz--Zippel step for the fixed final-level slice in
condition (4).  The head coordinate is substituted before the event estimate, so this does not
claim a pointwise statement about the original polynomial. -/

/-- If a bounded-degree polynomial is nonzero after fixing its head coordinate, then the sampled
tail detects that nonzero slice with the usual Schwartz--Zippel probability (condition (4) and
the soundness analysis in the proof of Lemma 5.6).  This is the soundness direction for the
sampled condition-(4) final-level row. -/
theorem isPolyWithBounds_fixed_head_eventProb_ge
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (F : (Fin (m + 1) → K) → K)
    (hF : IsPolyWithBounds F d (fun _ => d)) (tag : K)
    (hFne : ¬ ∀ u : Fin m → K, F (Fin.cons tag u) = 0) :
    1 - (d : ℝ) / (Fintype.card K : ℝ) ≤
      Probability.eventProb (fun u : Fin m → K => F (Fin.cons tag u) ≠ 0) := by
  obtain ⟨P, hPtot, _, hPeval⟩ := hF
  let φ : Fin (m + 1) → MvPolynomial (Fin m) K :=
    Fin.cases (MvPolynomial.C tag) (fun j => MvPolynomial.X j)
  let Q : MvPolynomial (Fin m) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C φ P
  have hQeval : ∀ u : Fin m → K,
      MvPolynomial.eval u Q = F (Fin.cons tag u) := by
    intro u
    change MvPolynomial.eval u (MvPolynomial.eval₂Hom MvPolynomial.C φ P) =
      F (Fin.cons tag u)
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
    have hcomp : (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id K := by
      ext a
      simp
    have hφ : (fun s => MvPolynomial.eval u (φ s)) = Fin.cons tag u := by
      funext s
      refine Fin.cases ?_ (fun j => ?_) s
      · simp [φ]
      · simp [φ]
    rw [hcomp, hφ, MvPolynomial.eval₂_id]
    exact hPeval _
  have hQne : Q ≠ 0 := by
    intro hQ
    apply hFne
    intro u
    rw [← hQeval u, hQ]
    simp
  have hcoord : ∀ i : Fin (m + 1), (φ i).totalDegree ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [φ]
    · simp [φ]
  have hQdeg : Q.totalDegree ≤ d := by
    have hsub := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      φ hcoord P
    have hmul : P.totalDegree * 1 ≤ d := by simpa using hPtot
    have hQaeval : Q = MvPolynomial.aeval φ P := by
      rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.algebraMap_eq]
    rw [hQaeval]
    exact hsub.trans hmul
  have hsz := PCP.mvPolynomial_zero_eventProb_le_degree_div_card Q hQne hQdeg
  have hcomp := Probability.eventProb_not_eq_one_sub
    (fun u : Fin m → K => MvPolynomial.eval u Q = 0)
  change Probability.eventProb (fun u : Fin m → K => MvPolynomial.eval u Q ≠ 0) =
    1 - Probability.eventProb (fun u : Fin m → K => MvPolynomial.eval u Q = 0) at hcomp
  have hbound :
      1 - (d : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun u : Fin m → K => MvPolynomial.eval u Q ≠ 0) := by
    linarith
  have hevent :
      (fun u : Fin m → K => MvPolynomial.eval u Q ≠ 0) =
        (fun u : Fin m → K => F (Fin.cons tag u) ≠ 0) := by
    funext u
    rw [hQeval]
  rw [hevent] at hbound
  exact hbound

/-! The next three results are the paper's condition-(2) soundness operations in dependency
order: exact-degree fibers disagree with every lower-degree polynomial on many field points; the
randomized barycentric test detects every such good fiber; and the top first-variable coefficient
is nonzero on most random tails.  Their aggregate is the full random-injection test below. -/

/-- A degree-`D` polynomial word disagrees with its nearest degree-`c` polynomial on at least
`|K|-D` field points when `c<D`.  This is the root-counting step used on every good
first-variable fiber in condition (2). -/
theorem polynomial_nearestDisagreement_card_ge_of_natDegree_gt
    {K : Type*} [Field K] [Fintype K] {c D : ℕ}
    (Q : Polynomial K) (hQdegree : Q.natDegree = D) (hcD : c < D) :
    Fintype.card K - D ≤
      (PCP.ABSSW.weightedDisagreementSet
        (fun x => Q.eval x)
        (PCP.ABSSW.weightedNearestDegreePolynomial c (fun x => Q.eval x)).1).card := by
  classical
  let R : Polynomial.degreeLT K (c + 1) :=
    PCP.ABSSW.weightedNearestDegreePolynomial c (fun x => Q.eval x)
  have hRdegree : R.1.natDegree ≤ c := by
    by_cases hzero : R.1 = 0
    · simp [hzero]
    · apply Polynomial.natDegree_le_of_degree_le
      rw [Polynomial.degree_eq_natDegree hzero]
      have hdegree := R.2
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hzero] at hdegree
      have hnat : R.1.natDegree < c + 1 := by
        exact_mod_cast hdegree
      exact_mod_cast Nat.le_of_lt_succ hnat
  have hsubdegree : (Q - R.1).natDegree = D := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hQdegree
    · omega
  have hsubne : Q - R.1 ≠ 0 := by
    intro hzero
    have hzeroDegree := congrArg Polynomial.natDegree hzero
    simp [hsubdegree] at hzeroDegree
    omega
  have hagree :
      (PCP.ABSSW.weightedAgreementSet (fun x => Q.eval x) R.1).card ≤ D := by
    have hroot := PCP.polynomial_rootSet_card_le_natDegree (Q - R.1) hsubne
    rw [hsubdegree] at hroot
    simpa [PCP.ABSSW.weightedAgreementSet, Polynomial.eval_sub, sub_eq_zero] using hroot
  have hpartition := PCP.ABSSW.weightedAgreementCard_add_disagreementCard
    (fun x => Q.eval x) R.1
  change Fintype.card K - D ≤
    (PCP.ABSSW.weightedDisagreementSet (fun x => Q.eval x) R.1).card
  omega

/-- On a tail where the top first-variable coefficient survives, a uniformly sampled ordered
tuple of `c+2` distinct points detects first-variable degree above `c`.  The complete
barycentric functional is retained through `weightedUnivariateTestValue`. -/
theorem almssConditionTwo_goodTail_reject_eventProb_ge
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n c : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (tail : Fin n → K)
    (hcoeff :
      MvPolynomial.eval tail
        (((MvPolynomial.finSuccEquiv K n) P).coeff (P.degreeOf 0)) ≠ 0)
    (hdegree : c < P.degreeOf 0)
    (hroom : c + 1 < Fintype.card K) :
    (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
        ((Fintype.card K - (c + 1) : ℕ) : ℝ)) ≤
      Probability.eventProb (fun alpha : Fin (c + 2) ↪ K =>
        PCP.ABSSW.weightedUnivariateTestValue alpha
          (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0) := by
  let Q : Polynomial K :=
    Polynomial.map (MvPolynomial.eval tail) ((MvPolynomial.finSuccEquiv K n) P)
  have hQdegree : Q.natDegree = P.degreeOf 0 := by
    unfold Q
    have hmap := Polynomial.natDegree_map_of_leadingCoeff_ne_zero
      (MvPolynomial.eval tail) (p := (MvPolynomial.finSuccEquiv K n) P) (by
        rw [← Polynomial.coeff_natDegree, MvPolynomial.natDegree_finSuccEquiv]
        exact hcoeff)
    exact hmap.trans (MvPolynomial.natDegree_finSuccEquiv P)
  have hdisagree :=
    polynomial_nearestDisagreement_card_ge_of_natDegree_gt Q hQdegree hdegree
  have htest :=
    PCP.ABSSW.weightedUnivariateTestReject_eventProb_ge_nearestDisagreement
      (c := c) (fun x => Q.eval x) hroom
  have hnum :
      (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ)) ≤
        ((PCP.ABSSW.weightedDisagreementSet
          (fun x => Q.eval x)
          (PCP.ABSSW.weightedNearestDegreePolynomial c (fun x => Q.eval x)).1).card : ℝ) := by
    exact_mod_cast hdisagree
  calc
    (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
        ((Fintype.card K - (c + 1) : ℕ) : ℝ)) ≤
      ((PCP.ABSSW.weightedDisagreementSet
        (fun x => Q.eval x)
        (PCP.ABSSW.weightedNearestDegreePolynomial c (fun x => Q.eval x)).1).card : ℝ) /
          ((Fintype.card K - (c + 1) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ Probability.eventProb (fun alpha : Fin (c + 2) ↪ K =>
        PCP.ABSSW.weightedUnivariateTestValue alpha (fun x => Q.eval x) ≠ 0) := htest
    _ = Probability.eventProb (fun alpha : Fin (c + 2) ↪ K =>
        PCP.ABSSW.weightedUnivariateTestValue alpha
          (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0) := by
      congr 1
      funext alpha
      congr 2
      funext x
      rw [MvPolynomial.eval_eq_eval_mv_eval']

/-- The top coefficient of the first-variable polynomial has total degree at most
`d-degreeOf 0 P` in the remaining variables.  Consequently it survives a uniform random tail
with the stated Schwartz--Zippel probability. -/
theorem almssConditionTwo_topCoefficient_nonzero_eventProb_ge
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (P : MvPolynomial (Fin (n + 1)) K)
    (hPtotal : P.totalDegree ≤ d) (hPne : P ≠ 0) :
    let A := ((MvPolynomial.finSuccEquiv K n) P).coeff (P.degreeOf 0)
    1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
      Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) := by
  dsimp
  let U := (MvPolynomial.finSuccEquiv K n) P
  let A : MvPolynomial (Fin n) K := U.coeff (P.degreeOf 0)
  have hUne : U ≠ 0 := by
    simpa [U] using hPne
  have hAne : A ≠ 0 := by
    rw [show A = U.coeff U.natDegree by
      rw [MvPolynomial.natDegree_finSuccEquiv]]
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    exact hUne
  have hAdegreeAdd : A.totalDegree + P.degreeOf 0 ≤ P.totalDegree := by
    simpa [A, U] using
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P (P.degreeOf 0) (by
        simpa [A, U] using hAne)
  have hAdegree : A.totalDegree ≤ d - P.degreeOf 0 := by
    omega
  have hzero := PCP.mvPolynomial_zero_eventProb_le_degree_div_card A hAne hAdegree
  have hcomplement := Probability.eventProb_not_eq_one_sub
    (fun tail : Fin n → K => MvPolynomial.eval tail A = 0)
  change Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) =
    1 - Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A = 0) at hcomplement
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 5.6, condition (2), random-point detection.** If the exact first-variable
degree bound fails, then a random common tail and a fresh uniformly random ordered tuple of
`c+2` distinct points make the full barycentric violation nonzero with the displayed positive
probability.  This is the converse, for the verifier's sampler, needed in the low-rejection case of
`lemma56`; affine offset/scale and the other verifier coins are reintroduced after the sampler
uses this full-injection law. -/
theorem almssConditionTwo_randomInjection_eventProb_ge
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n c d : ℕ} (P : MvPolynomial (Fin (n + 1)) K)
    (hPtotal : P.totalDegree ≤ d) (hdegree : c < P.degreeOf 0)
    (hfield : d < Fintype.card K) :
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (c + 1) : ℕ) : ℝ)) ≤
      Probability.eventProb (fun r : (Fin n → K) × (Fin (c + 2) ↪ K) =>
        PCP.ABSSW.weightedUnivariateTestValue r.2
          (fun x => MvPolynomial.eval (Fin.cons x r.1) P) ≠ 0) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  let A := ((MvPolynomial.finSuccEquiv K n) P).coeff (P.degreeOf 0)
  have hPne : P ≠ 0 := by
    intro hP
    subst P
    simp at hdegree
  have hDle : P.degreeOf 0 ≤ d :=
    (MvPolynomial.degreeOf_le_totalDegree P 0).trans hPtotal
  have hroom : c + 1 < Fintype.card K := by
    omega
  have hgood :
      1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) := by
    exact almssConditionTwo_topCoefficient_nonzero_eventProb_ge P hPtotal hPne
  let beta : ℝ :=
    ((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
      ((Fintype.card K - (c + 1) : ℕ) : ℝ)
  have hbeta : 0 ≤ beta := by
    positivity
  have hfiber :
      ∀ tail : Fin n → K, MvPolynomial.eval tail A ≠ 0 →
        beta ≤ Probability.eventProb (fun alpha : Fin (c + 2) ↪ K =>
          PCP.ABSSW.weightedUnivariateTestValue alpha
            (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0) := by
    intro tail htail
    exact almssConditionTwo_goodTail_reject_eventProb_ge P tail
      (by simpa [A] using htail) hdegree hroom
  have havg :
      Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) * beta ≤
        Probability.avg (fun tail : Fin n → K =>
          Probability.eventProb (fun alpha : Fin (c + 2) ↪ K =>
            PCP.ABSSW.weightedUnivariateTestValue alpha
              (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0)) :=
    PCP.eventProb_mul_le_avg_of_event_imp_le (r := beta)
      (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0)
      (fun tail => Probability.eventProb (fun alpha : Fin (c + 2) ↪ K =>
        PCP.ABSSW.weightedUnivariateTestValue alpha
          (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0))
      (fun _ => Probability.eventProb_nonneg _) hfiber
  calc
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (c + 1) : ℕ) : ℝ)) =
        (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) * beta := rfl
    _ ≤ Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) * beta :=
      mul_le_mul_of_nonneg_right hgood hbeta
    _ ≤ Probability.avg (fun tail : Fin n → K =>
        Probability.eventProb (fun alpha : Fin (c + 2) ↪ K =>
          PCP.ABSSW.weightedUnivariateTestValue alpha
            (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0)) := havg

/-- Totalizing a nonempty uniform sample by one fallback atom preserves exactly the original
event mass scaled by `|A| / (|A| + 1)`; the fallback can only add event mass.  This is the precise
measure correction used by the condition-(2) sampler, not an identification of `Option A` with
the uniform law on `A`. -/
theorem eventProb_option_decode_ge_cardFactor {A : Type*} [Fintype A]
    (a₀ : A) (E : A → Prop) :
    ((Fintype.card A : ℝ) / ((Fintype.card A : ℝ) + 1)) * Probability.eventProb E ≤
      Probability.eventProb (fun o : Option A =>
        match o with
        | none => E a₀
        | some a => E a) := by
  classical
  letI : Nonempty A := ⟨a₀⟩
  unfold Probability.eventProb Probability.avg
  rw [Fintype.card_option, Fintype.sum_option]
  simp only [Nat.cast_add, Nat.cast_one]
  have hcard : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos
  have hsum : 0 ≤ ∑ a : A, if E a then (1 : ℝ) else 0 := by
    positivity
  have hfallback : 0 ≤ if E a₀ then (1 : ℝ) else 0 := by
    positivity
  calc
    ((Fintype.card A : ℝ) / ((Fintype.card A : ℝ) + 1)) *
        ((∑ a : A, if E a then (1 : ℝ) else 0) / Fintype.card A) =
      (∑ a : A, if E a then (1 : ℝ) else 0) /
        ((Fintype.card A : ℝ) + 1) := by
      field_simp
    _ ≤ ((if E a₀ then (1 : ℝ) else 0) +
          ∑ a : A, if E a then (1 : ℝ) else 0) /
        ((Fintype.card A : ℝ) + 1) := by
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! The following two lemmas are the barycentric coefficient step used by the sampled
condition-(2) and condition-(6) rows. -/

/-- The top interpolation coefficient annihilates every monomial of degree at most `c`.
This is the univariate barycentric identity behind the corrected `m' + 3`-point condition-(2)
and condition-(6) rows (`ERRATA.md` E40--E41). -/
theorem almssBarycentric_sum_pow_eq_zero {c : ℕ} (alpha : Fin (c + 2) ↪ K)
    (n : ℕ) (hn : n ≤ c) :
    ∑ i : Fin (c + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha i *
      alpha i ^ n = 0 := by
  let P : Polynomial K := Polynomial.X ^ n
  have hdegree : P.degree < (Finset.univ : Finset (Fin (c + 2))).card := by
    rw [show P = Polynomial.X ^ n by rfl, Polynomial.degree_X_pow]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show n < c + 2 by omega)
  have hcoeff := Lagrange.coeff_eq_sum alpha.injective.injOn
    (P := P) hdegree
  have hcoeff_zero : P.coeff ((Finset.univ : Finset (Fin (c + 2))).card - 1) = 0 := by
    rw [show P = Polynomial.X ^ n by rfl]
    simp only [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow]
    have hne : c + 1 ≠ n := by omega
    simp [hne]
  rw [hcoeff_zero] at hcoeff
  simpa [P, PCP.ABSSW.weightedBarycentricCoefficient, div_eq_mul_inv,
    Polynomial.eval_X_pow, mul_comm] using hcoeff.symm

/-- The coefficient of the product of the node geometric series is the complete homogeneous
symmetric polynomial evaluated at those nodes.  The proof explicitly identifies exponent vectors
in the power-series product with multisets of total cardinality `r`. -/
theorem almssGeometricSeries_prod_coeff_eq_eval_hsymm {c r : ℕ}
    (alpha : Fin (c + 2) → K) :
    PowerSeries.coeff r
        (∏ i : Fin (c + 2), PowerSeries.mk (fun n => alpha i ^ n)) =
      MvPolynomial.eval alpha (MvPolynomial.hsymm (Fin (c + 2)) K r) := by
  classical
  let univEquiv :
      ↥(Finset.univ : Finset (Fin (c + 2))) ≃ Fin (c + 2) :=
    Equiv.ofBijective
      ((↑) : ↥(Finset.univ : Finset (Fin (c + 2))) → Fin (c + 2))
      ⟨Subtype.val_injective, fun i => ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
  let e :
      ↥((Finset.univ : Finset (Fin (c + 2))).finsuppAntidiag r) ≃
        _root_.Sym (Fin (c + 2)) r :=
    (Finset.finsuppAntidiagEquiv (Finset.univ : Finset (Fin (c + 2))) r).trans
      (_root_.Sym.equivCongr (n := r) univEquiv)
  have heval :
      MvPolynomial.eval alpha (MvPolynomial.hsymm (Fin (c + 2)) K r) =
        ∑ s : _root_.Sym (Fin (c + 2)) r, (s.1.map alpha).prod := by
    simp only [MvPolynomial.hsymm, map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [map_multiset_prod]
    simp
  have hprod_count (s : _root_.Sym (Fin (c + 2)) r) :
      (s.1.map alpha).prod = ∏ i : Fin (c + 2), alpha i ^ s.1.count i := by
    rw [Finset.prod_multiset_map_count]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i hi hnot
    rw [Multiset.count_eq_zero_of_notMem]
    · simp
    · simpa using hnot
  rw [show (∏ i : Fin (c + 2), PowerSeries.mk (fun n => alpha i ^ n)) =
      ∏ i ∈ (Finset.univ : Finset (Fin (c + 2))),
        PowerSeries.mk (fun n => alpha i ^ n) by simp]
  rw [PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]
  rw [heval]
  rw [Finset.sum_subtype
    ((Finset.univ : Finset (Fin (c + 2))).finsuppAntidiag r) (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv e
  intro l
  rw [hprod_count]
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  change l.1 i =
    Multiset.count i
      (Multiset.map univEquiv
        ↑((Finset.finsuppAntidiagEquiv
          (Finset.univ : Finset (Fin (c + 2))) r) l))
  let a : ↥(Finset.univ : Finset (Fin (c + 2))) := ⟨i, Finset.mem_univ i⟩
  have hanti :=
    Finset.count_coe_finsuppAntidiagEquiv_apply
      (s := (Finset.univ : Finset (Fin (c + 2)))) r l a
  have hmap :=
    Multiset.count_map_eq_count' univEquiv
      (↑((Finset.finsuppAntidiagEquiv
        (Finset.univ : Finset (Fin (c + 2))) r) l))
      univEquiv.injective a
  calc
    l.1 i = l.1 a.1 := rfl
    _ = Multiset.count a
        (↑((Finset.finsuppAntidiagEquiv
          (Finset.univ : Finset (Fin (c + 2))) r) l)) := hanti.symm
    _ = Multiset.count (univEquiv a)
        (Multiset.map univEquiv
          ↑((Finset.finsuppAntidiagEquiv
            (Finset.univ : Finset (Fin (c + 2))) r) l)) := hmap.symm
    _ = Multiset.count i
        (Multiset.map univEquiv
          ↑((Finset.finsuppAntidiagEquiv
            (Finset.univ : Finset (Fin (c + 2))) r) l)) := by
      rfl

/-- The barycentric moment above the interpolation cutoff is the corresponding complete
homogeneous symmetric polynomial.  For condition (6), taking `c = h - 1` identifies the moment
at exponent `h + r` for its `h + 1` restriction nodes. -/
theorem almssBarycentric_sum_pow_eq_eval_hsymm {c r : ℕ}
    (alpha : Fin (c + 2) ↪ K) :
    ∑ i : Fin (c + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha i *
        alpha i ^ (c + 1 + r) =
      MvPolynomial.eval alpha (MvPolynomial.hsymm (Fin (c + 2)) K r) := by
  classical
  have hinterp :
      (Polynomial.X : Polynomial K) ^ (c + 1) =
        ∑ i : Fin (c + 2),
          Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            alpha i ^ (c + 1)) *
            ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
              (Polynomial.X - Polynomial.C (alpha j)) := by
    let P : Polynomial K := Polynomial.X ^ (c + 1)
    have hdegree : P.degree < (Finset.univ : Finset (Fin (c + 2))).card := by
      rw [show P = Polynomial.X ^ (c + 1) by rfl, Polynomial.degree_X_pow]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (show c + 1 < c + 2 by omega)
    have h := Lagrange.eq_interpolate alpha.injective.injOn hdegree
    rw [Lagrange.interpolate_eq_sum] at h
    rw [show (Polynomial.X : Polynomial K) ^ (c + 1) = P by rfl, h]
    simp only [P, Polynomial.eval_X_pow]
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg (fun z : Polynomial K => z *
      ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
        (Polynomial.X - Polynomial.C (alpha j)))
    apply congrArg Polynomial.C
    simp [PCP.ABSSW.weightedBarycentricCoefficient, div_eq_mul_inv, mul_comm]
  have hreflectProduct (s : Finset (Fin (c + 2))) :
      Polynomial.reflect s.card
          (∏ j ∈ s, (Polynomial.X - Polynomial.C (alpha j))) =
        ∏ j ∈ s, (1 - Polynomial.C (alpha j) * Polynomial.X) := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert i s hi ih =>
        rw [Finset.card_insert_of_notMem hi]
        simp only [Finset.prod_insert hi]
        rw [show s.card + 1 = 1 + s.card by omega]
        rw [Polynomial.reflect_mul
          (Polynomial.X - Polynomial.C (alpha i))
          (∏ j ∈ s, (Polynomial.X - Polynomial.C (alpha j)))
          (F := 1) (G := s.card)]
        · rw [Polynomial.reflect_sub, Polynomial.reflect_one_X,
            Polynomial.reflect_C, ih]
          simp
        · exact (Polynomial.natDegree_X_sub_C_le _).trans_eq (by rfl)
        · rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  let f : Fin (c + 2) → Polynomial K := fun i =>
    Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
      alpha i ^ (c + 1)) *
      ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
        (Polynomial.X - Polynomial.C (alpha j))
  have hreflectSum (s : Finset (Fin (c + 2))) :
      Polynomial.reflect (c + 1) (∑ i ∈ s, f i) =
        ∑ i ∈ s, Polynomial.reflect (c + 1) (f i) := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert i s hi ih =>
        simp [hi, ih, Polynomial.reflect_add]
  have hnumerator :
      ∑ i : Fin (c + 2),
          Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            alpha i ^ (c + 1)) *
            ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
              (1 - Polynomial.C (alpha j) * Polynomial.X) = 1 := by
    have h := congrArg (Polynomial.reflect (c + 1)) hinterp
    have hsum :
        Polynomial.reflect (c + 1) (∑ i : Fin (c + 2), f i) =
          ∑ i : Fin (c + 2), Polynomial.reflect (c + 1) (f i) := by
      simpa using hreflectSum (Finset.univ : Finset (Fin (c + 2)))
    change Polynomial.reflect (c + 1) ((Polynomial.X : Polynomial K) ^ (c + 1)) =
      Polynomial.reflect (c + 1) (∑ i : Fin (c + 2), f i) at h
    rw [hsum] at h
    have hterms :
        (∑ i : Fin (c + 2), Polynomial.reflect (c + 1) (f i)) =
          ∑ i : Fin (c + 2),
            Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
              alpha i ^ (c + 1)) *
              ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
                (1 - Polynomial.C (alpha j) * Polynomial.X) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold f
      rw [Polynomial.reflect_C_mul]
      have hcard :
          ((Finset.univ : Finset (Fin (c + 2))).erase i).card = c + 1 := by
        simp
      rw [← hcard, hreflectProduct]
    rw [hterms] at h
    simpa [Polynomial.reflect_monomial] using h.symm
  let q : Fin (c + 2) → Polynomial K := fun i =>
    1 - Polynomial.C (alpha i) * Polynomial.X
  let geom : Fin (c + 2) → PowerSeries K := fun i =>
    PowerSeries.mk (fun n => alpha i ^ n)
  have hqgeom (i : Fin (c + 2)) :
      Polynomial.coeToPowerSeries.ringHom (q i) * geom i = 1 := by
    unfold q geom
    rw [map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
    rw [sub_mul]
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
        simp
    | succ n =>
        rw [map_sub, PowerSeries.coeff_one]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk]
        simp [pow_succ, mul_comm]
  have hfactor (i : Fin (c + 2)) :
      (∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
          Polynomial.coeToPowerSeries.ringHom (q j)) *
          (∏ j : Fin (c + 2), geom j) = geom i := by
    rw [show (∏ j : Fin (c + 2), geom j) =
      geom i * ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i, geom j by
        exact (Finset.mul_prod_erase Finset.univ geom (Finset.mem_univ i)).symm]
    calc
      (∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
          Polynomial.coeToPowerSeries.ringHom (q j)) *
          (geom i * ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i, geom j) =
        geom i * ((∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
          Polynomial.coeToPowerSeries.ringHom (q j)) *
          ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i, geom j) := by
            ac_rfl
      _ = geom i * ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
          (Polynomial.coeToPowerSeries.ringHom (q j) * geom j) := by
            rw [Finset.prod_mul_distrib]
      _ = geom i := by
        have hp :
            (∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
              (Polynomial.coeToPowerSeries.ringHom (q j) * geom j)) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          exact hqgeom j
        rw [hp, mul_one]
  have hnumeratorPS :
      ∑ i : Fin (c + 2),
          PowerSeries.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            alpha i ^ (c + 1)) *
            ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
              Polynomial.coeToPowerSeries.ringHom (q j) = 1 := by
    have h := congrArg Polynomial.coeToPowerSeries.ringHom hnumerator
    simp only [map_sum, map_mul, map_prod, map_one] at h
    simpa [q, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C] using h
  have hseries :
      ∑ i : Fin (c + 2),
          PowerSeries.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            alpha i ^ (c + 1)) * geom i =
        ∏ i : Fin (c + 2), geom i := by
    have h := congrArg (fun z : PowerSeries K =>
      z * ∏ i : Fin (c + 2), geom i) hnumeratorPS
    rw [one_mul] at h
    rw [Finset.sum_mul] at h
    calc
      ∑ i : Fin (c + 2),
          PowerSeries.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            alpha i ^ (c + 1)) * geom i =
        ∑ i : Fin (c + 2),
          (PowerSeries.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            alpha i ^ (c + 1)) *
            ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
              Polynomial.coeToPowerSeries.ringHom (q j)) *
              ∏ j : Fin (c + 2), geom j := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_assoc, hfactor]
      _ = ∏ i : Fin (c + 2), geom i := h
  have hcoeff := congrArg (PowerSeries.coeff r) hseries
  simp only [geom, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at hcoeff
  calc
    ∑ i : Fin (c + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha i *
        alpha i ^ (c + 1 + r) =
      ∑ i : Fin (c + 2),
        (PCP.ABSSW.weightedBarycentricCoefficient alpha i *
          alpha i ^ (c + 1)) * alpha i ^ r := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [pow_add]
        ring
    _ = PowerSeries.coeff r
        (∏ i : Fin (c + 2), PowerSeries.mk (fun n => alpha i ^ n)) := hcoeff
    _ = MvPolynomial.eval alpha
        (MvPolynomial.hsymm (Fin (c + 2)) K r) :=
      almssGeometricSeries_prod_coeff_eq_eval_hsymm alpha

/-- **Lemma 5.6, condition (6), static good restriction nodes.**  Under the field scale
already required by the ALMSS low-degree theorem, there is one injective restriction-node tuple
whose barycentric moment is nonzero at every exponent from `h` through `dParam h m`.

The construction simultaneously avoids the Vandermonde polynomial and the complete homogeneous
symmetric polynomials of degrees `1,...,dParam h m-h`.  Its total degree is at most
`d(d+1)/2`, so finite-field Schwartz--Zippel supplies the tuple.  The returned index type is the
literal `Fin (h-1+2)` used by the condition-(6) row; the verifier construction transports it
along `h-1+2=h+1` to its `nodesRestrict` parameter. -/
theorem exists_almssRestrictNodes_barycentricMoments_ne_zero
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {h m : ℕ} (hh : 0 < h)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K) :
    ∃ alpha : Fin (h - 1 + 2) ↪ K, ∀ r : ℕ, r ≤ dParam h m - h →
      ∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha i *
          alpha i ^ (h + r) ≠ 0 := by
  classical
  let d := dParam h m
  let R := d - h
  let lower : (j : Fin (h - 1 + 2)) → Fin j → Fin (h - 1 + 2) :=
    fun j i => Fin.castLE (Nat.le_of_lt j.isLt) i
  let vand : MvPolynomial (Fin (h - 1 + 2)) K :=
    ∏ j : Fin (h - 1 + 2), ∏ i : Fin j,
      (MvPolynomial.X (lower j i) - MvPolynomial.X j)
  let moments : MvPolynomial (Fin (h - 1 + 2)) K :=
    ∏ r ∈ Finset.Icc 1 R, MvPolynomial.hsymm (Fin (h - 1 + 2)) K r
  let Q := vand * moments
  have hd : h ≤ d := by
    dsimp [d, dParam, mPrime]
    rw [show 2 * (4 * m + 8) * h = (2 * (4 * m + 8)) * h by ring]
    exact Nat.le_mul_of_pos_left h (by positivity)
  have hlower_ne (j : Fin (h - 1 + 2)) (i : Fin j) : lower j i ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [lower] at hval
    omega
  have hvand_ne : vand ≠ 0 := by
    unfold vand
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne (hlower_ne j i))
  have hprodX (s : Multiset (Fin (h - 1 + 2))) :
      (s.map (MvPolynomial.X :
        Fin (h - 1 + 2) → MvPolynomial (Fin (h - 1 + 2)) K)).prod =
        MvPolynomial.monomial s.toFinsupp 1 := by
    induction s using Multiset.induction_on with
    | empty =>
        simp [Multiset.toFinsupp_zero]
    | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih]
        rw [show (MvPolynomial.X a : MvPolynomial (Fin (h - 1 + 2)) K) =
          MvPolynomial.monomial (Finsupp.single a 1) 1 by
            simpa using (MvPolynomial.X_pow_eq_monomial
              (R := K) (n := a) (e := 1))]
        rw [MvPolynomial.monomial_mul, one_mul]
        congr 1
        rw [show Multiset.toFinsupp (a ::ₘ s) =
          Multiset.toFinsupp ({a} + s) by rfl]
        rw [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
  have hhsymm_ne (r : ℕ) :
      MvPolynomial.hsymm (Fin (h - 1 + 2)) K r ≠ 0 := by
    let i0 : Fin (h - 1 + 2) := ⟨0, by omega⟩
    let s0 : _root_.Sym (Fin (h - 1 + 2)) r :=
      ⟨Multiset.replicate r i0, by simp⟩
    have hcoeff :
        ((MvPolynomial.hsymm (Fin (h - 1 + 2)) K r)).coeff (s0.1.toFinsupp) = 1 := by
      rw [MvPolynomial.hsymm, MvPolynomial.coeff_sum]
      simp_rw [hprodX, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single s0]
      · simp
      · intro s hs hne
        simp
        exact fun h => hne h.symm
      · intro hnot
        exact (hnot (Finset.mem_univ s0)).elim
    intro hz
    rw [hz, MvPolynomial.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hmoments_ne : moments ≠ 0 := by
    unfold moments
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    exact hhsymm_ne r
  have hQne : Q ≠ 0 := by
    exact mul_ne_zero hvand_ne hmoments_ne
  have hhsymmDegree (r : ℕ) :
      (MvPolynomial.hsymm (Fin (h - 1 + 2)) K r).totalDegree ≤ r := by
    rw [MvPolynomial.hsymm]
    refine (MvPolynomial.totalDegree_finsetSum
      (Finset.univ : Finset (_root_.Sym (Fin (h - 1 + 2)) r))
      (fun s => (s.1.map
        (MvPolynomial.X :
          Fin (h - 1 + 2) → MvPolynomial (Fin (h - 1 + 2)) K)).prod)).trans ?_
    apply Finset.sup_le
    intro s hs
    calc
      (s.1.map
          (MvPolynomial.X :
            Fin (h - 1 + 2) → MvPolynomial (Fin (h - 1 + 2)) K)).prod.totalDegree ≤
          ((s.1.map
            (MvPolynomial.X :
              Fin (h - 1 + 2) → MvPolynomial (Fin (h - 1 + 2)) K)).map
                MvPolynomial.totalDegree).sum :=
        MvPolynomial.totalDegree_multiset_prod _
      _ = s.1.card := by simp
      _ = r := s.2
  have hfactorDegree (j : Fin (h - 1 + 2)) (i : Fin j) :
      (MvPolynomial.X (lower j i) - MvPolynomial.X j :
        MvPolynomial (Fin (h - 1 + 2)) K).totalDegree ≤ 1 := by
    simpa using MvPolynomial.totalDegree_sub
      (MvPolynomial.X (lower j i) : MvPolynomial (Fin (h - 1 + 2)) K)
      (MvPolynomial.X j)
  have hvandDegree : vand.totalDegree ≤ (h + 1) * h / 2 := by
    have hraw : vand.totalDegree ≤ ∑ j : Fin (h - 1 + 2), (j : ℕ) := by
      unfold vand
      calc
        (∏ j : Fin (h - 1 + 2), ∏ i : Fin j,
            (MvPolynomial.X (lower j i) - MvPolynomial.X j :
              MvPolynomial (Fin (h - 1 + 2)) K)).totalDegree ≤
            ∑ j : Fin (h - 1 + 2),
              (∏ i : Fin j,
                (MvPolynomial.X (lower j i) - MvPolynomial.X j :
                  MvPolynomial (Fin (h - 1 + 2)) K)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd Finset.univ _
        _ ≤ ∑ j : Fin (h - 1 + 2), ∑ _i : Fin j, 1 := by
          apply Finset.sum_le_sum
          intro j hj
          exact (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
            (Finset.sum_le_sum fun i hi => hfactorDegree j i)
        _ = ∑ j : Fin (h - 1 + 2), (j : ℕ) := by simp
    have hsum :
        (∑ j : Fin (h - 1 + 2), (j : ℕ)) = (h + 1) * h / 2 := by
      calc
        (∑ j : Fin (h - 1 + 2), (j : ℕ)) =
            ∑ j ∈ Finset.range (h - 1 + 2), j := by
          simpa using Fin.sum_univ_eq_sum_range (fun j : ℕ => j) (h - 1 + 2)
        _ = (h - 1 + 2) * (h - 1 + 2 - 1) / 2 := by
          rw [Finset.sum_range_id]
        _ = (h + 1) * h / 2 := by
          rw [show h - 1 + 2 = h + 1 by omega,
            show h + 1 - 1 = h by omega]
    exact hraw.trans_eq hsum
  have hmomentsDegree : moments.totalDegree ≤ (R + 1) * R / 2 := by
    unfold moments
    calc
      (∏ r ∈ Finset.Icc 1 R,
          MvPolynomial.hsymm (Fin (h - 1 + 2)) K r).totalDegree ≤
          ∑ r ∈ Finset.Icc 1 R,
            (MvPolynomial.hsymm (Fin (h - 1 + 2)) K r).totalDegree :=
        MvPolynomial.totalDegree_finsetProd (Finset.Icc 1 R) _
      _ ≤ ∑ r ∈ Finset.Icc 1 R, r := by
        exact Finset.sum_le_sum fun r hr => hhsymmDegree r
      _ = (R + 1) * R / 2 := by
        have hset : Finset.Icc 1 R = (Finset.range (R + 1)).erase 0 := by
          ext x
          simp
          omega
        rw [hset, Finset.sum_erase]
        · rw [Finset.sum_range_id]
          simp
        · simp
  have htriangles :
      (h + 1) * h / 2 + (R + 1) * R / 2 ≤ (d + 1) * d / 2 := by
    have hdEq : h + R = d := by omega
    have hadd :
        (h + 1 + R).choose 2 =
          (h + 1).choose 2 + (h + 1) * R + R.choose 2 := by
      rw [Nat.add_choose_eq]
      norm_num [Finset.antidiagonal]
      omega
    have hv :
        (h + 1).choose 2 + (R + 1).choose 2 ≤ (d + 1).choose 2 := by
      rw [show d + 1 = h + 1 + R by omega, hadd]
      rw [Nat.choose_succ_succ R 1]
      simp only [Nat.choose_one_right]
      rw [show R.choose (Nat.succ 1) = R.choose 2 by rfl]
      have hmul : R ≤ (h + 1) * R :=
        Nat.le_mul_of_pos_left R (by omega)
      omega
    simpa [Nat.choose_two_right] using hv
  have hQDegree : Q.totalDegree ≤ d * (d + 1) / 2 := by
    dsimp [Q]
    calc
      (vand * moments).totalDegree ≤ vand.totalDegree + moments.totalDegree :=
        MvPolynomial.totalDegree_mul vand moments
      _ ≤ (h + 1) * h / 2 + (R + 1) * R / 2 :=
        Nat.add_le_add hvandDegree hmomentsDegree
      _ ≤ (d + 1) * d / 2 := htriangles
      _ = d * (d + 1) / 2 := by rw [Nat.mul_comm]
  have hdegreeCard : Q.totalDegree < Fintype.card K := by
    apply hQDegree.trans_lt
    have hsmall : d * (d + 1) / 2 < 100000 * (d + 1) ^ 3 := by
      calc
        d * (d + 1) / 2 ≤ d * (d + 1) := Nat.div_le_self _ _
        _ < (d + 1) * (d + 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d) (by omega)
        _ ≤ 100000 * (d + 1) ^ 3 := by
          calc
            (d + 1) * (d + 1) = (d + 1) ^ 2 := by ring
            _ ≤ (100000 * (d + 1)) * (d + 1) ^ 2 :=
              Nat.le_mul_of_pos_left _ (by positivity)
            _ = 100000 * (d + 1) ^ 3 := by ring
    exact hsmall.trans_le (by simpa [d] using hfield)
  obtain ⟨x, hQeval⟩ : ∃ x : Fin (h - 1 + 2) → K,
      MvPolynomial.eval x Q ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hsz := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card Q hQne
    have hevent :
        (fun x : Fin (h - 1 + 2) → K => MvPolynomial.eval x Q = 0) =
          fun _ : Fin (h - 1 + 2) → K => True := by
      funext x
      simp [hnot x]
    have hone :
        Probability.eventProb
          (fun x : Fin (h - 1 + 2) → K => MvPolynomial.eval x Q = 0) = 1 := by
      rw [hevent, Probability.eventProb_const]
      simp [Probability.propIndicator]
    have hcard : (0 : ℝ) < (Fintype.card K : ℝ) := by positivity
    have hlt : (Q.totalDegree : ℝ) / (Fintype.card K : ℝ) < 1 := by
      rw [div_lt_one hcard]
      exact_mod_cast hdegreeCard
    rw [hone] at hsz
    exact (not_lt_of_ge hsz) hlt
  have hmulEval :
      MvPolynomial.eval x vand * MvPolynomial.eval x moments ≠ 0 := by
    simpa [Q] using hQeval
  have hvandEval : MvPolynomial.eval x vand ≠ 0 :=
    left_ne_zero_of_mul hmulEval
  have hmomentsEval : MvPolynomial.eval x moments ≠ 0 :=
    right_ne_zero_of_mul hmulEval
  have hvandProd :
      (∏ j : Fin (h - 1 + 2), ∏ i : Fin j,
        (x (lower j i) - x j)) ≠ 0 := by
    simpa [vand] using hvandEval
  have hxInjective : Function.Injective x := by
    intro a b hab
    apply Fin.eq_of_val_eq
    by_contra hne
    have hor : (a : ℕ) < b ∨ (b : ℕ) < a := by omega
    rcases hor with hablt | hbalt
    · let i : Fin b := ⟨a, hablt⟩
      have hjprod :
          (∏ i : Fin b, (x (lower b i) - x b)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hvandProd b (Finset.mem_univ b)
      have hfactor :=
        Finset.prod_ne_zero_iff.mp hjprod i (Finset.mem_univ i)
      have hlower : lower b i = a := by
        apply Fin.ext
        rfl
      apply hfactor
      rw [hlower, hab, sub_self]
    · let i : Fin a := ⟨b, hbalt⟩
      have hjprod :
          (∏ i : Fin a, (x (lower a i) - x a)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hvandProd a (Finset.mem_univ a)
      have hfactor :=
        Finset.prod_ne_zero_iff.mp hjprod i (Finset.mem_univ i)
      have hlower : lower a i = b := by
        apply Fin.ext
        rfl
      apply hfactor
      rw [hlower, ← hab, sub_self]
  have hmomentsProd :
      (∏ r ∈ Finset.Icc 1 R,
        MvPolynomial.eval x
          (MvPolynomial.hsymm (Fin (h - 1 + 2)) K r)) ≠ 0 := by
    simpa [moments] using hmomentsEval
  let alpha : Fin (h - 1 + 2) ↪ K := ⟨x, hxInjective⟩
  refine ⟨alpha, ?_⟩
  intro r hr
  have hsymmEval :
      MvPolynomial.eval alpha
        (MvPolynomial.hsymm (Fin (h - 1 + 2)) K r) ≠ 0 := by
    by_cases hr0 : r = 0
    · subst r
      simp [MvPolynomial.hsymm_zero]
    · have hrmem : r ∈ Finset.Icc 1 R := by
        simp only [Finset.mem_Icc]
        constructor
        · omega
        · simpa [R, d] using hr
      exact Finset.prod_ne_zero_iff.mp hmomentsProd r hrmem
  rw [show h + r = (h - 1) + 1 + r by omega]
  rw [almssBarycentric_sum_pow_eq_eval_hsymm alpha]
  exact hsymmEval

/-- Substitute the level-zero tag, retain the first `m+1` tail variables, and set every padded
tail coordinate to zero.  This is the polynomial substitution underlying
`AlmssOracles.levelZeroRestrict`. -/
def almssLevelZeroPolynomialSubst {K : Type*} [Field K] {m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) :
    Fin (mPrime m + 1) → MvPolynomial (Fin (m + 1)) K :=
  Fin.cases (MvPolynomial.C (levelTag 0)) fun j =>
    if hj : (j : ℕ) < m + 1 then MvPolynomial.X ⟨j, hj⟩ else MvPolynomial.C 0

/-- The level-zero restriction of an ambient ALMSS polynomial: the level coordinate is set to the
level-zero tag and the padded tail coordinates to zero (`almssLevelZeroPolynomialSubst`). -/
def almssLevelZeroPolynomial {K : Type*} [Field K] {m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K) :
    MvPolynomial (Fin (m + 1)) K :=
  MvPolynomial.bind₁ (almssLevelZeroPolynomialSubst levelTag) P

/-- Evaluating the restricted polynomial is exactly evaluation of the ambient polynomial on the
level-zero padded tail used by the condition-(6) sampler. -/
theorem almssLevelZeroPolynomial_eval {K : Type*} [Field K] {m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K) (z : Fin (m + 1) → K) :
    MvPolynomial.eval z (almssLevelZeroPolynomial levelTag P) =
      MvPolynomial.eval (Fin.cons (levelTag 0) (padZero m z)) P := by
  change MvPolynomial.eval₂Hom (RingHom.id K) z
      (MvPolynomial.bind₁ (almssLevelZeroPolynomialSubst levelTag) P) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  have hfun :
      (fun i => MvPolynomial.eval₂Hom (RingHom.id K) z
        (almssLevelZeroPolynomialSubst levelTag i)) =
        Fin.cons (levelTag 0) (padZero m z) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [almssLevelZeroPolynomialSubst]
    · by_cases hj : (j : ℕ) < m + 1
      · have hj' : (j : ℕ) ≤ m := by omega
        simp [almssLevelZeroPolynomialSubst, hj, padZero, hj']
      · have hj' : ¬ (j : ℕ) ≤ m := by omega
        simp [almssLevelZeroPolynomialSubst, hj, padZero, hj']
  rw [hfun]
  rfl

/-- Level-zero specialization and zero padding do not increase total degree. -/
theorem almssLevelZeroPolynomial_totalDegree_le {K : Type*} [Field K] {m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K) :
    (almssLevelZeroPolynomial levelTag P).totalDegree ≤ P.totalDegree := by
  have hcoord : ∀ i, (almssLevelZeroPolynomialSubst levelTag i).totalDegree ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [almssLevelZeroPolynomialSubst]
    · by_cases hj : (j : ℕ) ≤ m
      · simp [almssLevelZeroPolynomialSubst, hj]
      · simp [almssLevelZeroPolynomialSubst, hj]
  have hsub := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := K) (σ := Fin (mPrime m + 1)) (τ := Fin (m + 1))
    (almssLevelZeroPolynomialSubst levelTag) (D := 1) hcoord P
  rw [MvPolynomial.aeval_eq_bind₁] at hsub
  simpa [almssLevelZeroPolynomial] using hsub

/-- The affine-scale polynomial in condition (6) has degree at most the axis degree `D`, and its
degree-`D` coefficient is the leading axis coefficient times the static barycentric moment. -/
theorem almssRestrictScalePolynomial_coeff_degree
    {K : Type*} [Field K] {h D : ℕ} (hh : 0 < h) (hD : h ≤ D)
    (alpha : Fin (h - 1 + 2) ↪ K)
    (p : Polynomial K) (hpdeg : p.natDegree = D) (a : K) :
    let S := ∑ i : Fin (h - 1 + 2),
      Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i) *
        p.comp (Polynomial.C a + Polynomial.C (alpha i) * Polynomial.X)
    S.coeff D =
        p.coeff D * ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient alpha i * alpha i ^ D ∧
      S.natDegree ≤ D := by
  dsimp
  let S := ∑ i : Fin (h - 1 + 2),
    Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i) *
      p.comp (Polynomial.C a + Polynomial.C (alpha i) * Polynomial.X)
  have hDpos : 0 < D := hh.trans_le hD
  have hcompCoeff (z : K) :
      (p.comp (Polynomial.C a + Polynomial.C z * Polynomial.X)).coeff D =
        p.coeff D * z ^ D := by
    by_cases hz : z = 0
    · subst z
      rw [zero_pow hDpos.ne', mul_zero]
      simp only [map_zero, zero_mul, add_zero, Polynomial.comp_C, Polynomial.coeff_C]
      simp [hDpos.ne']
    · let q : Polynomial K :=
        Polynomial.C a + Polynomial.C z * Polynomial.X
      have hqnat : q.natDegree = 1 := by
        dsimp [q]
        rw [add_comm]
        calc
          (Polynomial.C z * Polynomial.X + Polynomial.C a).natDegree =
              (Polynomial.C z * Polynomial.X).natDegree := by
            apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
            rw [Polynomial.natDegree_C_mul_X z hz]
            simp
          _ = 1 := Polynomial.natDegree_C_mul_X z hz
      have hqlead : q.leadingCoeff = z := by
        dsimp [q]
        rw [Polynomial.leadingCoeff_add_of_degree_lt
          (Polynomial.degree_C_lt_degree_C_mul_X hz)]
        exact Polynomial.leadingCoeff_C_mul_X z
      have hc := Polynomial.coeff_comp_degree_mul_degree
        (p := p) (q := q) (by omega : q.natDegree ≠ 0)
      rw [hpdeg, hqnat, Nat.mul_one, hqlead,
        ← Polynomial.coeff_natDegree, hpdeg] at hc
      simpa [q] using hc
  have hScoeff :
      S.coeff D =
        p.coeff D * ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient alpha i * alpha i ^ D := by
    change Polynomial.lcoeff K D
      (∑ i : Fin (h - 1 + 2),
        Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i) *
          p.comp
            (Polynomial.C a + Polynomial.C (alpha i) * Polynomial.X)) = _
    rw [map_sum]
    change
      (∑ i : Fin (h - 1 + 2),
        (Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i) *
          p.comp
            (Polynomial.C a + Polynomial.C (alpha i) * Polynomial.X)).coeff D) = _
    simp_rw [Polynomial.coeff_C_mul, hcompCoeff]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hSdegree : S.natDegree ≤ D := by
    apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ
    intro i hi
    calc
      (Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i) *
          p.comp
            (Polynomial.C a +
              Polynomial.C (alpha i) * Polynomial.X)).natDegree ≤
          (p.comp
            (Polynomial.C a +
              Polynomial.C (alpha i) * Polynomial.X)).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ ≤ p.natDegree *
          (Polynomial.C a +
            Polynomial.C (alpha i) * Polynomial.X).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ D := by
        rw [hpdeg]
        have hq :
            (Polynomial.C a +
              Polynomial.C (alpha i) * Polynomial.X).natDegree ≤ 1 := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro n hn
          rw [Polynomial.coeff_add]
          have hn0 : n ≠ 0 := by omega
          have hn1 : 1 ≠ n := by omega
          have hn1' : n ≠ 1 := by omega
          simp [Polynomial.coeff_C, hn0, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, hn1, hn1']
        nlinarith
  exact ⟨hScoeff, hSdegree⟩

/-- Translating and scaling the interpolation nodes multiplies each barycentric denominator by
the common factor `b ^ h`.  This is the normalization used when the static condition-(6) nodes
are transported along the verifier's affine orbit. -/
theorem weightedBarycentricCoefficient_affine
    {K : Type*} [Field K] {h : ℕ} (hh : 0 < h)
    (alpha : Fin (h - 1 + 2) ↪ K) (a : K) (b : Kˣ)
    (i : Fin (h - 1 + 2)) :
    (b : K) ^ h *
        PCP.ABSSW.weightedBarycentricCoefficient
          ⟨fun j => a + (b : K) * alpha j, by
            intro x y hxy
            apply alpha.injective
            apply mul_left_cancel₀ (Units.ne_zero b)
            exact add_left_cancel hxy⟩ i =
      PCP.ABSSW.weightedBarycentricCoefficient alpha i := by
  change (b : K) ^ h *
      (∏ j ∈ (Finset.univ : Finset (Fin (h - 1 + 2))).erase i,
        ((a + (b : K) * alpha i) - (a + (b : K) * alpha j)))⁻¹ =
    (∏ j ∈ (Finset.univ : Finset (Fin (h - 1 + 2))).erase i,
      (alpha i - alpha j))⁻¹
  let T := (Finset.univ : Finset (Fin (h - 1 + 2))).erase i
  let q := ∏ j ∈ T, (alpha i - alpha j)
  have hcard : T.card = h := by
    simp [T]
    omega
  have hprod :
      (∏ j ∈ T, ((a + (b : K) * alpha i) - (a + (b : K) * alpha j))) =
        (b : K) ^ h * q := by
    calc
      (∏ j ∈ T, ((a + (b : K) * alpha i) - (a + (b : K) * alpha j))) =
          ∏ j ∈ T, (b : K) * (alpha i - alpha j) := by
        apply Finset.prod_congr rfl
        intro j hj
        ring
      _ = (∏ _j ∈ T, (b : K)) * ∏ j ∈ T, (alpha i - alpha j) := by
        rw [Finset.prod_mul_distrib]
      _ = (b : K) ^ h * q := by
        simp [q, hcard]
  have hq : q ≠ 0 := by
    dsimp [q, T]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (alpha.injective.ne (Finset.ne_of_mem_erase hj).symm)
  rw [show (∏ j ∈ (Finset.univ : Finset (Fin (h - 1 + 2))).erase i,
      ((a + (b : K) * alpha i) - (a + (b : K) * alpha j))) =
        (b : K) ^ h * q by simpa [T] using hprod]
  rw [mul_inv]
  simp [q, T]

/-- An individual-degree bound turns the barycentric axis sum into zero.  This is the
multivariate paper step before the row is binaryized: all coordinates other than the tested
axis remain fixed while the monomial expansion is regrouped by its axis exponent. -/
theorem isPolyWithBounds_axis_barycentric_sum_eq_zero
    (F : (ι → K) → K) (dtot : ℕ) (dind : ι → ℕ)
    (hF : IsPolyWithBounds F dtot dind) (i : ι) (d : ℕ)
    (hd : dind i ≤ d) (alpha : Fin (d + 2) ↪ K) (x : ι → K) :
    ∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
      F (Function.update x i (alpha a)) = 0 := by
  obtain ⟨P, _, hPind, hPeval⟩ := hF
  have hP :
      ∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
        MvPolynomial.eval (Function.update x i (alpha a)) P = 0 := by
    simp_rw [MvPolynomial.eval_eq']
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s hs
    have hsdeg : s i ≤ d :=
      (MvPolynomial.monomial_le_degreeOf i hs).trans ((hPind i).trans hd)
    let tail : K := ∏ j ∈ (Finset.univ : Finset ι).erase i, x j ^ s j
    have hprod (a : Fin (d + 2)) :
        (∏ j : ι, Function.update x i (alpha a) j ^ s j) =
          alpha a ^ s i * tail := by
      rw [← Finset.prod_erase_mul (Finset.univ : Finset ι)
        (fun j => (Function.update x i (alpha a) j) ^ s j) (Finset.mem_univ i)]
      have htail :
          (∏ j ∈ (Finset.univ : Finset ι).erase i,
            (Function.update x i (alpha a) j) ^ s j) =
            ∏ j ∈ (Finset.univ : Finset ι).erase i, x j ^ s j := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [Function.update, (Finset.ne_of_mem_erase hj)]
      rw [htail]
      simp [Function.update, tail]
      ring
    have hfactor :
        (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
          ((P).coeff (s) * ∏ j : ι,
            Function.update x i (alpha a) j ^ s j)) =
          (P).coeff (s) *
            ∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
              ∏ j : ι, Function.update x i (alpha a) j ^ s j := by
      calc
        (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
            ((P).coeff (s) * ∏ j : ι,
              Function.update x i (alpha a) j ^ s j)) =
            ∑ a : Fin (d + 2), (P).coeff (s) *
              (PCP.ABSSW.weightedBarycentricCoefficient alpha a *
                ∏ j : ι, Function.update x i (alpha a) j ^ s j) := by
          apply Finset.sum_congr rfl
          intro a ha
          ring
        _ = (P).coeff (s) *
            ∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
              ∏ j : ι, Function.update x i (alpha a) j ^ s j := by
          rw [Finset.mul_sum]
    rw [hfactor]
    rw [show (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
        ∏ j : ι, Function.update x i (alpha a) j ^ s j) =
          (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
            alpha a ^ s i) * tail by
      calc
        (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
            ∏ j : ι, Function.update x i (alpha a) j ^ s j) =
            ∑ a : Fin (d + 2),
              (PCP.ABSSW.weightedBarycentricCoefficient alpha a * alpha a ^ s i) * tail := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hprod]
          ring
        _ = (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
            alpha a ^ s i) * tail := by
          rw [Finset.sum_mul]]
    rw [almssBarycentric_sum_pow_eq_zero alpha (s i) hsdeg]
    simp
  simpa only [hPeval] using hP

/-! The two-node specialization is the degree-zero form used by condition (5). -/

/-- If an axis has individual degree zero, its values at two distinct affine nodes agree.  This is
the two-node difference in condition (5), derived from the same barycentric
top-coefficient identity as the larger interpolation rows. -/
theorem isPolyWithBounds_axis_two_difference_eq_zero
    (F : (ι → K) → K) (dtot : ℕ) (dind : ι → ℕ)
    (hF : IsPolyWithBounds F dtot dind) (i : ι) (x : ι → K)
    (alpha : Fin 2 ↪ K) (hd : dind i ≤ 0) :
    F (Function.update x i (alpha 0)) - F (Function.update x i (alpha 1)) = 0 := by
  have haxis := isPolyWithBounds_axis_barycentric_sum_eq_zero F dtot dind hF
    i 0 hd alpha x
  have hw0 : PCP.ABSSW.weightedBarycentricCoefficient alpha (0 : Fin 2) =
      (alpha 0 - alpha 1)⁻¹ := by
    rw [PCP.ABSSW.weightedBarycentricCoefficient]
    rw [show (Finset.univ : Finset (Fin 2)).erase 0 = ({1} : Finset (Fin 2)) by
      ext z
      fin_cases z <;> simp]
    simp
  have hw1 : PCP.ABSSW.weightedBarycentricCoefficient alpha (1 : Fin 2) =
      (alpha 1 - alpha 0)⁻¹ := by
    rw [PCP.ABSSW.weightedBarycentricCoefficient]
    rw [show (Finset.univ : Finset (Fin 2)).erase 1 = ({0} : Finset (Fin 2)) by
      ext z
      fin_cases z <;> simp]
    simp
  have hne : alpha 0 - alpha 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 (alpha.injective h)
  rw [Fin.sum_univ_two] at haxis
  rw [hw0, hw1] at haxis
  have hden : alpha 1 - alpha 0 = -(alpha 0 - alpha 1) := by ring
  rw [hden] at haxis
  field_simp [hne] at haxis
  simpa [sub_eq_add_neg] using haxis

/-- A line in `K^{m'+1}`, as a base point and a direction. -/
abbrev AlmssLine (K : Type*) [Field K] (m : ℕ) :=
  ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K))

/-- Evaluation of a line at a parameter `t ∈ K`. -/
def lineEval {m : ℕ} (l : AlmssLine K m) (t : K) : Fin (mPrime m + 1) → K :=
  fun j => l.1 j + t * l.2 j

/-- The `d` coefficients of the merged polynomial's restriction to a line reconstruct its value
at every parameter. The strict degree bound is what makes the paper's
`K^d` answer length sufficient. -/
theorem almssLineRestriction_coeff_eval {h m : ℕ}
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m)
    (l : AlmssLine K m) (t : K) :
    ∑ r : Fin (dParam h m),
        (restrictToLine (⟨l.1, l.2⟩ : Line K (mPrime m + 1)) P).coeff (r : ℕ) * t ^ (r : ℕ) =
      MvPolynomial.eval (lineEval l t) P := by
  have hdeg :
      (restrictToLine (⟨l.1, l.2⟩ : Line K (mPrime m + 1)) P).natDegree <
        dParam h m :=
    lt_of_le_of_lt (restrictToLine_natDegree_le _ _) hP
  have hlineEval :
      lineEval l t = (⟨l.1, l.2⟩ : Line K (mPrime m + 1)).eval t := rfl
  rw [hlineEval]
  rw [← restrictToLine_eval (⟨l.1, l.2⟩ : Line K (mPrime m + 1)) P t]
  rw [Polynomial.eval_eq_sum_range' hdeg]
  exact Fin.sum_univ_eq_sum_range
    (fun i => (restrictToLine (⟨l.1, l.2⟩ : Line K (mPrime m + 1)) P).coeff i * t ^ i)
    (dParam h m)

/-- **A degree-`w` curve in `K^{m'+1}`**: the `w+1` coefficients of one
univariate coordinate polynomial for each ambient coordinate. This bounded representation makes
the curve domain finite, as required for the proof-oracle address space in Lemma 5.6. -/
structure AlmssCurve (K : Type*) [Field K] (h m : ℕ) where
  /-- Coefficient `r` of ambient coordinate `j`, for `0 ≤ r ≤ w`. -/
  coeff : Fin (mPrime m + 1) → Fin (wParam h m + 1) → K
  deriving Fintype, DecidableEq

/-- Evaluation of a curve at a parameter `t ∈ K`. -/
def curveEval {h m : ℕ} (C : AlmssCurve K h m) (t : K) : Fin (mPrime m + 1) → K :=
  fun j => ∑ r : Fin (wParam h m + 1), C.coeff j r * t ^ (r : ℕ)

/-- The univariate polynomial obtained by substituting a bounded curve into a multivariate
polynomial. The sum is over the stored `w+1` coordinate coefficients of the curve. -/
def almssCurveSubst {K : Type*} [Field K] {h m : ℕ} (C : AlmssCurve K h m)
    (i : Fin (mPrime m + 1)) : Polynomial K :=
  ∑ r : Fin (wParam h m + 1), Polynomial.monomial (r : ℕ) (C.coeff i r)

/-- The restriction of a multivariate polynomial to a bounded degree-`w` curve, as a univariate
polynomial. -/
def almssCurveRestriction {K : Type*} [Field K] {h m : ℕ}
    (C : AlmssCurve K h m) (P : MvPolynomial (Fin (mPrime m + 1)) K) : Polynomial K :=
  MvPolynomial.aeval (almssCurveSubst C) P

/-- Evaluation of the curve restriction agrees with evaluating the original polynomial on the
curve. -/
theorem almssCurveRestriction_eval {K : Type*} [Field K] {h m : ℕ}
    (C : AlmssCurve K h m) (P : MvPolynomial (Fin (mPrime m + 1)) K) (t : K) :
    (almssCurveRestriction C P).eval t = MvPolynomial.eval (curveEval C t) P := by
  have h := MvPolynomial.comp_aeval_apply (f := almssCurveSubst C)
    (Polynomial.aeval (R := K) t) P
  simp only [Polynomial.coe_aeval_eq_eval] at h
  have hfun :
      (fun i => Polynomial.eval t (almssCurveSubst C i)) = curveEval C t := by
    funext i
    simp [almssCurveSubst, curveEval, Polynomial.eval_finsetSum]
  rw [almssCurveRestriction, h, hfun, MvPolynomial.aeval_eq_eval]

/-- A degree-`< d` polynomial restricted to a stored degree-`w` curve has degree `< wd`, the
common curve-answer length. -/
theorem almssCurveRestriction_natDegree_lt_ellPP {K : Type*} [Field K] {h m : ℕ}
    (C : AlmssCurve K h m) (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m) (hh : 0 < h) :
    (almssCurveRestriction C P).natDegree < ellPP h m := by
  have hcoord : ∀ i : Fin (mPrime m + 1), (almssCurveSubst C i).natDegree ≤ wParam h m := by
    intro i
    refine Polynomial.natDegree_sum_le_of_forall_le
      (Finset.univ : Finset (Fin (wParam h m + 1))) _ ?_
    intro r hr
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ r.isLt)
  have hdeg :
      (almssCurveRestriction C P).natDegree ≤ P.totalDegree * wParam h m :=
    MvPolynomial.aeval_natDegree_le P le_rfl (almssCurveSubst C) hcoord
  have hw : 0 < wParam h m := wParam_pos hh
  have hlt : P.totalDegree * wParam h m < dParam h m * wParam h m :=
    Nat.mul_lt_mul_of_pos_right hP hw
  have hell : dParam h m * wParam h m = ellPP h m := by
    simp [ellPP, Nat.mul_comm]
  exact lt_of_le_of_lt hdeg (by simpa [hell] using hlt)

/-- The `ellPP = w*d` coefficients of a curve restriction reconstruct its value at every
parameter. -/
theorem almssCurveRestriction_coeff_eval {K : Type*} [Field K] {h m : ℕ}
    (C : AlmssCurve K h m) (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m) (hh : 0 < h) (t : K) :
    ∑ r : Fin (ellPP h m),
        (almssCurveRestriction C P).coeff (r : ℕ) * t ^ (r : ℕ) =
      MvPolynomial.eval (curveEval C t) P := by
  have hdeg := almssCurveRestriction_natDegree_lt_ellPP C P hP hh
  rw [← almssCurveRestriction_eval C P t]
  rw [Polynomial.eval_eq_sum_range' hdeg]
  exact Fin.sum_univ_eq_sum_range
    (fun i => (almssCurveRestriction C P).coeff i * t ^ i)
    (ellPP h m)

/-- The disjoint carrier of all `g`-evaluation nodes batched onto the one curve of
the proof of Lemma 5.6. The first summand uses the corrected `m'+3` values needed to test degree
at most `m'+1`; see `ERRATA.md` E41. -/
abbrev AlmssBatchNode (p h m : ℕ) :=
  Fin (mPrime m + 3) ⊕
    (Fin 5 ⊕
      ((Fin (mPrime m) × Fin (h + 1)) ⊕
        (ULift (Fin (h + 1)) ⊕
          ((Fin (3 * m + 7) × Fin 2) ⊕
            ((Fin (m + 1) × Fin (h + 1)) ⊕ Fin p)))))

/-- The number of `g`-evaluation nodes in the corrected condition-(2)--(7) batch. -/
def almssBatchNodeCount (p h m : ℕ) : ℕ :=
  (mPrime m + 3) + 5 + mPrime m * (h + 1) + (h + 1) +
    (3 * m + 7) * 2 + (m + 1) * (h + 1) + p

/-- The batch carrier has exactly the sum of the seven displayed category sizes. -/
theorem card_almssBatchNode (p h m : ℕ) :
    Fintype.card (AlmssBatchNode p h m) = almssBatchNodeCount p h m := by
  simp [almssBatchNodeCount]
  omega

/-- The corrected condition-(2)--(7) batch fits on one degree-`w` curve. -/
theorem almssBatchNodeCount_le_wParam_add_one {p h m : ℕ}
    (hm : mPrime m ≤ h) (hp : p + 1 ≤ h) :
    almssBatchNodeCount p h m ≤ wParam h m + 1 := by
  have hm' : 4 * m + 8 ≤ h := by simpa [mPrime] using hm
  have hmono : (3 * m + 7) * (4 * m + 8) ≤ (3 * m + 7) * h :=
    Nat.mul_le_mul_left (3 * m + 7) hm'
  have hpoly : 15 * m + 39 ≤ (3 * m + 7) * (4 * m + 8) := by
    nlinarith [Nat.zero_le m]
  have hbase : 15 * m + 39 ≤ (3 * m + 7) * h :=
    hpoly.trans hmono
  have hbound : 15 * m + 39 + h ≤ (3 * m + 8) * h := by
    calc
      15 * m + 39 + h ≤ (3 * m + 7) * h + h :=
        Nat.add_le_add_right hbase h
      _ = (3 * m + 8) * h := by ring
  have hconstant : 15 * m + 40 + p ≤ (3 * m + 8) * h + 1 := by
    calc
      15 * m + 40 + p ≤ 15 * m + 39 + h := by omega
      _ ≤ (3 * m + 8) * h + 1 := by omega
  calc
    almssBatchNodeCount p h m =
        (5 * m + 10) * h + (15 * m + 40 + p) := by
          unfold almssBatchNodeCount mPrime
          ring
    _ ≤ (5 * m + 10) * h + ((3 * m + 8) * h + 1) :=
      Nat.add_le_add_left hconstant _
    _ = wParam h m + 1 := by
      unfold wParam mPrime
      ring

/-- The forced condition-(2)--(7) nodes leave one interpolation slot for the independent random
anchor required by the curve sampler in the proof of Lemma 5.6. -/
theorem almssBatchNodeCount_le_wParam {p h m : ℕ}
    (hm : mPrime m ≤ h) (hp : p + 1 ≤ h) :
    almssBatchNodeCount p h m ≤ wParam h m := by
  have hm' : 4 * m + 8 ≤ h := by
    simpa [mPrime] using hm
  have hp' : p ≤ h - 1 := by omega
  have hmono : (3 * m + 7) * (4 * m + 8) ≤ (3 * m + 7) * h :=
    Nat.mul_le_mul_left (3 * m + 7) hm'
  have hpoly : 15 * m + 39 ≤ (3 * m + 7) * (4 * m + 8) := by
    nlinarith [Nat.zero_le m]
  have hbase : 15 * m + 39 ≤ (3 * m + 7) * h :=
    hpoly.trans hmono
  have hbound' : 15 * m + 39 + h ≤ (3 * m + 8) * h := by
    calc
      15 * m + 39 + h ≤ (3 * m + 7) * h + h :=
        Nat.add_le_add_right hbase h
      _ = (3 * m + 8) * h := by ring
  have hbound : 15 * m + 40 + (h - 1) ≤ (3 * m + 8) * h := by
    have hhpos : 1 ≤ h := by omega
    have heq : 15 * m + 40 + (h - 1) = 15 * m + 39 + h := by omega
    rw [heq]
    exact hbound'
  calc
    almssBatchNodeCount p h m =
        (5 * m + 10) * h + (15 * m + 40 + p) := by
      unfold almssBatchNodeCount mPrime
      ring
    _ ≤ (5 * m + 10) * h + (15 * m + 40 + (h - 1)) := by
      gcongr
    _ ≤ (5 * m + 10) * h + ((3 * m + 8) * h) := by
      gcongr
    _ = wParam h m := by
      unfold wParam mPrime
      ring

/-- Under the corrected grid-capacity hypotheses, the condition-(2)--(7) batch is also smaller
than the merged-polynomial degree budget.  This is the cardinality estimate used to make the
finite noncollision loss negligible under the large-field hypothesis. -/
theorem almssBatchNodeCount_le_dParam {p h m : ℕ}
    (hm : mPrime m ≤ h) (hp : p + 1 ≤ h) :
    almssBatchNodeCount p h m ≤ dParam h m := by
  have hm' : 4 * m + 8 ≤ h := by
    simpa [mPrime] using hm
  have hp' : p ≤ h - 1 := by omega
  have hmono : (3 * m + 5) * (4 * m + 8) ≤ (3 * m + 5) * h :=
    Nat.mul_le_mul_left (3 * m + 5) hm'
  have hpoly : 15 * m + 39 ≤ (3 * m + 5) * (4 * m + 8) := by
    nlinarith [Nat.zero_le m]
  have hbase : 15 * m + 39 ≤ (3 * m + 5) * h :=
    hpoly.trans hmono
  have hbound' : 15 * m + 39 + h ≤ (3 * m + 6) * h := by
    calc
      15 * m + 39 + h ≤ (3 * m + 5) * h + h :=
        Nat.add_le_add_right hbase h
      _ = (3 * m + 6) * h := by ring
  have hbound : 15 * m + 40 + (h - 1) ≤ (3 * m + 6) * h := by
    have hhpos : 1 ≤ h := by omega
    have heq : 15 * m + 40 + (h - 1) = 15 * m + 39 + h := by omega
    rw [heq]
    exact hbound'
  calc
    almssBatchNodeCount p h m =
        (5 * m + 10) * h + (15 * m + 40 + p) := by
      unfold almssBatchNodeCount mPrime
      ring
    _ ≤ (5 * m + 10) * h + (15 * m + 40 + (h - 1)) := by
      gcongr
    _ ≤ (5 * m + 10) * h + ((3 * m + 6) * h) := by
      gcongr
    _ = dParam h m := by
      unfold dParam mPrime
      ring

/-- The concrete corrected parameters selected for Lemma 5.6 satisfy the batching capacity. -/
theorem almssBatchNodeCount_le_corrected (p ell : ℕ) :
    almssBatchNodeCount p (almssHParam p ell) (almssMParam p ell) ≤
      wParam (almssHParam p ell) (almssMParam p ell) + 1 :=
  almssBatchNodeCount_le_wParam_add_one
    (mPrime_almssMParam_le_almssHParam p ell)
    (p_add_one_le_almssHParam p ell)

/-- Inject the finite batch carrier into the answer-coordinate slots. The first cast uses the
cardinality bound for the interpolation curve, and the second uses the extra coordinate capacity
of the padded answer. -/
noncomputable def almssBatchNodeSlot {p h m : ℕ} [Fintype (AlmssBatchNode p h m)]
    (hh : 0 < h) (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1)
    (n : AlmssBatchNode p h m) : Fin (ellPP h m) :=
  Fin.castLE (wParam_add_one_le_ellPP hh)
    (Fin.castLE hcard (Fintype.equivFin (AlmssBatchNode p h m) n))

/-- The node-to-coordinate map used by the full finite equation family is injective. -/
theorem almssBatchNodeSlot_injective {p h m : ℕ} [Fintype (AlmssBatchNode p h m)]
    (hh : 0 < h) (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1) :
    Function.Injective (almssBatchNodeSlot (p := p) (h := h) (m := m) hh hcard) := by
  intro n₁ n₂ heq
  apply (Fintype.equivFin (AlmssBatchNode p h m)).injective
  apply Fin.castLE_injective hcard
  apply Fin.castLE_injective (wParam_add_one_le_ellPP hh)
  exact heq

/-- Place every sampled batch equation in the first proof query block of the square binary
response. Its global query-block index is `p`; keeping these rows in the proof block leaves the
input-tail padding rows at global indices `0, ..., p - 1` available. The remaining equation slots
are filled with zero rows by the row-family constructor below. -/
noncomputable def almssBatchNodeEquationEmbedding {p h m : ℕ}
    [Fintype (AlmssBatchNode p h m)]
    (hh : 0 < h) (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1) :
  AlmssBatchNode p h m ↪ Fin ((p + 3) * ellPP h m) :=
  ⟨fun n =>
    finProdFinEquiv
      (⟨p, by omega⟩, almssBatchNodeSlot (p := p) (h := h) (m := m) hh hcard n), by
    intro n₁ n₂ heq
    have heq' := finProdFinEquiv.injective heq
    apply (almssBatchNodeSlot_injective (p := p) (h := h) (m := m) hh hcard)
    exact congrArg Prod.snd heq'⟩

/-- The recycled random seed for the condition-(2)--(7) point schedule.  The common ambient
vector gives every random point test its uniform marginal; the affine pair randomizes the
coordinates on every sampled axis.  Condition (2) additionally samples a fresh full ordered
injection; the `none` value is the single fallback atom decoded using the verifier's constructed
`nodesFirst`. Sharing this seed is the standard randomness-recycling step needed for the
`O(p log ell)` bound and does not assert independence between different tests. -/
structure AlmssBatchRandomness (K : Type*) [Field K] (m : ℕ) where
  common : Fin (mPrime m) → K
  affineOffset : K
  affineScale : Kˣ
  firstNodeTuple : Option (Fin (mPrime m + 3) ↪ K)

noncomputable instance instFiniteAlmssBatchRandomness {K : Type*} [Field K] [Fintype K] (m : ℕ) :
    Finite (AlmssBatchRandomness K m) :=
  Finite.of_injective
    (fun r => (r.common, r.affineOffset, r.affineScale, r.firstNodeTuple)) (by
    intro r s hrs
    cases r
    cases s
    simp_all)

noncomputable instance instFintypeAlmssBatchRandomness {K : Type*} [Field K] [Fintype K]
    (m : ℕ) : Fintype (AlmssBatchRandomness K m) :=
  Fintype.ofFinite _

omit [Field K] in
/-- Embed a natural level number in the merged-polynomial level coordinate. -/
def almssLevelIndex {m : ℕ} (i : ℕ) (hi : i ≤ mPrime m + 1) : Fin (mPrime m + 2) :=
  ⟨i, by omega⟩

/-- The affine-randomized scalar used for all axis tests in one verifier execution. -/
def almssAffineScalar {K : Type*} [Field K] {m q : ℕ}
    (r : AlmssBatchRandomness K m) (nodes : Fin q → K) (j : Fin q) : K :=
  r.affineOffset + (r.affineScale : K) * nodes j

theorem almssAffineScalar_injective {K : Type*} [Field K] {m q : ℕ}
    (r : AlmssBatchRandomness K m) (nodes : Fin q → K)
    (hnodes : Function.Injective nodes) :
    Function.Injective (almssAffineScalar r nodes) := by
  intro x y hxy
  apply hnodes
  apply mul_left_cancel₀ (Units.ne_zero r.affineScale)
  exact add_left_cancel hxy

/-- The condition-(2) node tuple selected by the batch coin.  The unique `none` atom uses the
constructed injective tuple supplied to the verifier; every `some` atom uses the freshly sampled
full injection. -/
def almssConditionTwoNodes {K : Type*} [Field K] {m : ℕ}
    (r : AlmssBatchRandomness K m) (fallback : Fin (mPrime m + 3) → K) :
    Fin (mPrime m + 3) → K :=
  match r.firstNodeTuple with
  | none => fallback
  | some alpha => alpha

theorem almssConditionTwoNodes_injective {K : Type*} [Field K] {m : ℕ}
    (r : AlmssBatchRandomness K m) (fallback : Fin (mPrime m + 3) → K)
    (hfallback : Function.Injective fallback) :
    Function.Injective (almssConditionTwoNodes r fallback) := by
  cases h : r.firstNodeTuple with
  | none =>
      simpa [almssConditionTwoNodes, h] using hfallback
  | some alpha =>
      simpa [almssConditionTwoNodes, h] using alpha.injective

/-- The affine image of the freshly sampled condition-(2) tuple.  It is the embedding
whose barycentric coefficients and curve points are used by the same verifier execution. -/
def almssConditionTwoAffineEmbedding {K : Type*} [Field K] {m : ℕ}
    (r : AlmssBatchRandomness K m) (fallback : Fin (mPrime m + 3) → K)
    (hfallback : Function.Injective fallback) : Fin (mPrime m + 3) ↪ K :=
  ⟨almssAffineScalar r (almssConditionTwoNodes r fallback),
    almssAffineScalar_injective r (almssConditionTwoNodes r fallback)
      (almssConditionTwoNodes_injective r fallback hfallback)⟩

/-- The tail coordinate used by condition (5), after the first `m+1` coordinates. -/
def almssBatchTailCoord {m : ℕ} (c : Fin (3 * m + 7)) : Fin (mPrime m) :=
  ⟨m + 1 + (c : ℕ), by
    simp only [mPrime]
    omega⟩

/-- The first `n` coordinates of the recycled ambient seed. -/
def almssBatchPrefix {K : Type*} [Field K] {m n : ℕ}
    (r : AlmssBatchRandomness K m) (hn : n ≤ mPrime m) : Fin n → K :=
  fun j => r.common (Fin.castLE hn j)

/-! ## The sampled condition-(2)--(7) points -/

/-- The five Rule-Zero points of one verifier execution, for the common seed `u = r.common`:
index `0` is the level-one point `(levelTag 1, u)`, and index `i+1` is the level-zero point
`(levelTag 0, z_i 0⃗)` built from the `i`-th block `z_i` of `u`. -/
def almssRuleZeroBatchPoint {K : Type*} [Field K] {m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (r : AlmssBatchRandomness K m) (q : Fin 5) :
    Fin (mPrime m + 1) → K :=
  Fin.cases
    (Fin.cons (levelTag (almssLevelIndex 1 (by omega))) r.common)
    (fun i =>
      Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
        (padZero m (zBlock m r.common i))) q

/-- The five-node batch-carrier category for Rule Zero: the successor value followed by the four
values appearing on the right-hand side of `(R₀)`. -/
def almssRuleZeroBatchNode {p h m : ℕ} (q : Fin 5) : AlmssBatchNode p h m :=
  .inr (.inl q)

/-- The condition-(3) points for the recurrence at coordinate `i`, for the common seed `u`: index
`0` is the point `(levelTag (i+2), u)`, and index `j+1` is `(levelTag (i+1), u[i ↦ enum j])`. -/
def almssRuleStepBatchPoint {K : Type*} [Field K] {h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (enum : Fin h → K)
    (r : AlmssBatchRandomness K m) (q : Fin (mPrime m) × Fin (h + 1)) :
    Fin (mPrime m + 1) → K :=
  Fin.cases
    (Fin.cons
      (levelTag (almssLevelIndex ((q.1 : ℕ) + 2) (by omega))) r.common)
    (fun j =>
      Fin.cons
        (levelTag (almssLevelIndex ((q.1 : ℕ) + 1) (by omega)))
        (Function.update r.common q.1 (enum j))) q.2

/-- The batch-carrier node for one condition-(3) recurrence at coordinate `i` and sampled
axis value `q`. -/
def almssRuleStepBatchNode {p h m : ℕ} (i : Fin (mPrime m)) (q : Fin (h + 1)) :
    AlmssBatchNode p h m :=
  .inr (.inr (.inl (i, q)))

/-- The coefficient vector for the condition-(3) recurrence row at coordinate `i`.  Its
successor slot has coefficient `1`, while the slot indexed by `j + 1` has coefficient
`-u_i^j`, exactly matching the proof of Lemma 5.6. -/
def almssRuleStepWeights {K : Type*} [Field K] {h m : ℕ}
    (u : Fin (mPrime m) → K) (i : Fin (mPrime m)) : Fin (h + 1) → K :=
  fun q => if hq : q = 0 then 1 else -(u i) ^ ((q.pred hq : Fin h) : ℕ)

/-- The sampled condition-(3) row cancels by the RuleStep recurrence before binaryization. -/
theorem almssRuleStepWeights_sum_eq_zero {K : Type*} [Field K] {h m : ℕ}
    (u : Fin (mPrime m) → K) (i : Fin (mPrime m)) (ζ : Fin h → K)
    (gi gsucc : (Fin (mPrime m) → K) → K)
    (hstep : gsucc u = ∑ j : Fin h, (u i) ^ (j : ℕ) *
      gi (Function.update u i (ζ j))) :
    ∑ q : Fin (h + 1), almssRuleStepWeights u i q *
      (if hq : q = 0 then gsucc u
       else gi (Function.update u i (ζ (q.pred hq)))) = 0 := by
  rw [Fin.sum_univ_succ]
  simp [almssRuleStepWeights]
  rw [hstep]
  rw [add_neg_cancel]

/-- The condition-(5) points: for `q = (c, i)`, the level-zero point whose seed has coordinate
`m+1+c` (`almssBatchTailCoord c`) replaced by the affine-randomized node value
`almssAffineScalar r nodes i`. -/
def almssConditionFiveBatchPoint {K : Type*} [Field K] {m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (nodes : Fin 2 → K)
    (r : AlmssBatchRandomness K m) (q : Fin (3 * m + 7) × Fin 2) :
    Fin (mPrime m + 1) → K :=
  Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
    (Function.update r.common (almssBatchTailCoord q.1)
      (almssAffineScalar r nodes q.2))

/-- The condition-(6) points: for `q = (c, i)` with `c < m+1`, the level-zero point whose first
`m+1` seed coordinates are kept except that coordinate `c` is replaced by the affine-randomized
node value `almssAffineScalar r nodes i`, and whose remaining coordinates are zero. -/
def almssConditionSixBatchPoint {K : Type*} [Field K] {h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (nodes : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m) (q : Fin (m + 1) × Fin (h + 1)) :
    Fin (mPrime m + 1) → K :=
  Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
    (padZero m (Function.update
      (almssBatchPrefix r (by
        simp only [mPrime]
        omega))
      q.1 (almssAffineScalar r nodes q.2)))

/-- The condition-(7) point reading input block `i`: the level-zero point with block tag
`blockTag i` followed by the first `m` coordinates of the seed, padded by zero. -/
def almssInputBatchPoint {K : Type*} [Field K] {p m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (r : AlmssBatchRandomness K m) (i : Fin p) :
    Fin (mPrime m + 1) → K :=
  Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
    (padZero m (Fin.cons (blockTag i.castSucc)
      (almssBatchPrefix r (by
        simp only [mPrime]
        omega))))

/-- A batch point on a head slice of the level-zero grid.  Successor indices in the expanded
condition-(4) carrier enumerate every head value, including the heads not used by an original or
auxiliary block. -/
def almssHeadPaddingBatchPoint {K : Type*} [Field K] {h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (enum : Fin h → K)
    (r : AlmssBatchRandomness K m) (c : Fin h) :
    Fin (mPrime m + 1) → K :=
  Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
    (padZero m (Fin.cons (enum c)
      (almssBatchPrefix r (by
        simp only [mPrime]
        omega))))

/-- The final summand of `AlmssBatchNode` is the condition-(7) input category. -/
def almssInputBatchNode {p h m : ℕ} (i : Fin p) : AlmssBatchNode p h m :=
  .inr (.inr (.inr (.inr (.inr (.inr i)))))

/-- The singleton batch-carrier node for condition (4), the final merged level. -/
def almssConditionFourBatchNode {p h m : ℕ} : AlmssBatchNode p h m :=
  .inr (.inr (.inr (.inl (ULift.up 0))))

/-- The successor-indexed batch-carrier node for the zero test on head value `enum c`. -/
def almssHeadPaddingBatchNode {p h m : ℕ} (c : Fin h) : AlmssBatchNode p h m :=
  .inr (.inr (.inr (.inl (ULift.up c.succ))))

/-- The condition-(5) batch-carrier node for a tail coordinate and one of its two sampled
values. -/
def almssConditionFiveBatchNode {p h m : ℕ} (c : Fin (3 * m + 7)) (q : Fin 2) :
    AlmssBatchNode p h m :=
  .inr (.inr (.inr (.inr (.inl (c, q)))))

/-- The condition-(6) batch-carrier node for a first-coordinate axis and one of its
`h+1` sampled values.  The proof row uses `Fin (h - 1 + 2)` as the paper's
`h+1` interpolation family, with the cast supplied in the theorem statement. -/
def almssConditionSixBatchNode {p h m : ℕ} (c : Fin (m + 1)) (q : Fin (h + 1)) :
    AlmssBatchNode p h m :=
  .inr (.inr (.inr (.inr (.inr (.inl (c, q))))))

/-- The exact ambient point assigned to every node of the corrected condition-(2)--(7) batch.
No oracle is evaluated here: this is the paper's point-selection stage before the common curve is
interpolated. -/
def almssBatchPoint {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m) (n : AlmssBatchNode p h m) :
    Fin (mPrime m + 1) → K :=
  match n with
  | .inl j =>
      Fin.cons (almssAffineScalar r (almssConditionTwoNodes r nodesFirst) j) r.common
  | .inr (.inl q) => almssRuleZeroBatchPoint levelTag r q
  | .inr (.inr (.inl q)) => almssRuleStepBatchPoint levelTag enum r q
  | .inr (.inr (.inr (.inl q))) =>
      Fin.cases
        (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) r.common)
        (fun c => almssHeadPaddingBatchPoint levelTag enum r c) q.down
  | .inr (.inr (.inr (.inr (.inl q)))) =>
      almssConditionFiveBatchPoint levelTag nodesTwo r q
  | .inr (.inr (.inr (.inr (.inr (.inl q))))) =>
      almssConditionSixBatchPoint levelTag nodesRestrict r q
  | .inr (.inr (.inr (.inr (.inr (.inr i))))) =>
      almssInputBatchPoint levelTag blockTag r i

/-- Coordinatewise Lagrange interpolation of a finite batch of ambient points. -/
def almssBatchCurve {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {h m : ℕ} (scalar : ι ↪ K) (point : ι → Fin (mPrime m + 1) → K) :
    AlmssCurve K h m where
  coeff j r :=
    (Lagrange.interpolate (Finset.univ : Finset ι) scalar (fun i => point i j)).coeff r

/-- The bounded coefficient representation agrees with the unbounded interpolating-curve
    representation used by the random-anchor correction theorem. -/
theorem almssBatchCurve_eval_eq_ppcptoInterpolatingCurve
    {K ι : Type*} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]
    {h m : ℕ} (scalar : ι ↪ K) (point : ι → Fin (mPrime m + 1) → K)
    (hcard : Fintype.card ι ≤ wParam h m + 1) (t : K) :
    curveEval (h := h) (m := m) (almssBatchCurve (h := h) (m := m) scalar point) t =
      PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset ι) scalar point t := by
  funext j
  let P : Polynomial K :=
    Lagrange.interpolate (Finset.univ : Finset ι) scalar (fun i => point i j)
  have hsum : (∑ r : Fin (wParam h m + 1), P.coeff r * t ^ (r : ℕ)) = P.eval t := by
    by_cases hP : P = 0
    · simp [hP]
    · have hdegree : P.natDegree < Fintype.card ι := by
        simpa [P] using
          (PCP.MRLowDegree.lagrangeInterpolate_natDegree_lt_card
            (Finset.univ : Finset ι) scalar (fun i => point i j)
            (by
              intro x _ y _ hxy
              exact scalar.injective hxy) hP)
      calc
        (∑ r : Fin (wParam h m + 1), P.coeff r * t ^ (r : ℕ)) =
            ∑ n ∈ Finset.range (wParam h m + 1), P.coeff n * t ^ n := by
              exact Fin.sum_univ_eq_sum_range
                (fun n => P.coeff n * t ^ n) (wParam h m + 1)
        _ = ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * t ^ n := by
              symm
              apply Finset.sum_subset (Finset.range_mono (by omega))
              intro n hn hnsmall
              have hnDegree : P.natDegree < n := by
                simp only [Finset.mem_range] at hnsmall
                omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hnDegree, zero_mul]
        _ = P.eval t := (Polynomial.eval_eq_sum_range (p := P) t).symm
  simp only [curveEval, almssBatchCurve,
    PCP.MRAlmostLinear.ppcptoInterpolatingCurve,
    PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial,
    MvPolynomial.eval_toMvPolynomial]
  simpa [P] using hsum

/-- ALMSS Lemma 52 for the bounded curve representation: the interpolated curve passes through
each prescribed point when the batch fits in its `w+1` coefficient slots. -/
theorem almssBatchCurve_eval_node {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {h m : ℕ} (scalar : ι ↪ K) (point : ι → Fin (mPrime m + 1) → K)
    (hcard : Fintype.card ι ≤ wParam h m + 1) (i : ι) :
    curveEval (h := h) (m := m) (almssBatchCurve (h := h) (m := m) scalar point)
        (scalar i) = point i := by
  funext j
  let P : Polynomial K :=
    Lagrange.interpolate (Finset.univ : Finset ι) scalar (fun i => point i j)
  change (∑ r : Fin (wParam h m + 1), P.coeff r * (scalar i) ^ (r : ℕ)) = point i j
  have hsum : (∑ r : Fin (wParam h m + 1), P.coeff r * (scalar i) ^ (r : ℕ)) =
      P.eval (scalar i) := by
    by_cases hP : P = 0
    · simp [hP]
    · have hdegree : P.natDegree < Fintype.card ι := by
        simpa [P] using
          (PCP.MRLowDegree.lagrangeInterpolate_natDegree_lt_card
            (Finset.univ : Finset ι) scalar (fun i => point i j)
            (by
              intro x _ y _ hxy
              exact scalar.injective hxy) hP)
      calc
        (∑ r : Fin (wParam h m + 1), P.coeff r * (scalar i) ^ (r : ℕ)) =
            ∑ n ∈ Finset.range (wParam h m + 1),
              P.coeff n * (scalar i) ^ n := by
                exact Fin.sum_univ_eq_sum_range
                  (fun n => P.coeff n * (scalar i) ^ n) (wParam h m + 1)
        _ = ∑ n ∈ Finset.range (P.natDegree + 1),
              P.coeff n * (scalar i) ^ n := by
                symm
                apply Finset.sum_subset (Finset.range_mono (by omega))
                intro n hn hnsmall
                have hnDegree : P.natDegree < n := by
                  simp only [Finset.mem_range] at hnsmall
                  omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hnDegree, zero_mul]
        _ = P.eval (scalar i) :=
          (Polynomial.eval_eq_sum_range (p := P) (scalar i)).symm
  rw [hsum]
  exact PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    (Finset.univ : Finset ι) scalar (fun i => point i j)
    (by
      intro x _ y _ hxy
      exact scalar.injective hxy) (by simp)

/-- The common interpolating curve returns the prescribed ambient point at every condition-(7)
input node. This is the Lemma 52 evaluation law specialized to the final `Fin p` summand of the
corrected condition-test batch. -/
theorem almssBatchCurve_eval_inputNode {K : Type*} [Field K] {p h m : ℕ}
    [Fintype (AlmssBatchNode p h m)] [DecidableEq (AlmssBatchNode p h m)]
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1)
    (i : Fin p) :
    curveEval (h := h) (m := m)
        (almssBatchCurve (h := h) (m := m) scalar
          (almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r))
        (scalar (almssInputBatchNode i)) =
      almssInputBatchPoint levelTag blockTag r i := by
  rw [almssBatchCurve_eval_node (h := h) (m := m) scalar
    (almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r)
    hcard (almssInputBatchNode i)]
  rfl

/-! ### The random-anchor curve sampler of the paper -/

/-- The forced condition-(2)--(7) nodes together with the independent random anchor node. -/
abbrev AlmssAnchoredBatchNode (p h m : ℕ) := AlmssBatchNode p h m ⊕ PUnit

/-- Restrict an anchored scalar injection to the forced condition-test nodes.  The anchor is an
independent interpolation point, so the row family and its equation embedding use precisely this
forced-node restriction. -/
def almssForcedScalar {K : Type*} {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) : AlmssBatchNode p h m ↪ K :=
  ⟨fun n => scalar (.inl n), by
    intro n₁ n₂ h12
    exact Sum.inl.inj (scalar.injective h12)⟩

@[simp]
theorem almssForcedScalar_apply {K : Type*} {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) (n : AlmssBatchNode p h m) :
    almssForcedScalar scalar n = scalar (.inl n) := rfl

/-- The point family for the anchored curve: the batch points `almssBatchPoint` at the forced
nodes and a free ambient point at the additional anchor node. -/
def almssAnchoredBatchPoint {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (anchorPoint : Fin (mPrime m + 1) → K)
    (n : AlmssAnchoredBatchNode p h m) : Fin (mPrime m + 1) → K :=
  match n with
  | .inl n =>
      almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r n
  | .inr _ => anchorPoint

/-- The degree-`w` curve through the forced batch and one random anchor. -/
noncomputable def almssAnchoredBatchCurve {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} (levelTag : Fin (mPrime m + 2) → K)
    (blockTag : Fin (p + 1) → K) (enum : Fin h → K)
    (nodesTwo : Fin 2 → K) (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K) (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (anchorPoint : Fin (mPrime m + 1) → K) : AlmssCurve K h m := by
  classical
  exact almssBatchCurve scalar
    (almssAnchoredBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      anchorPoint)

@[simp]
theorem card_almssAnchoredBatchNode {p h m : ℕ} :
    Fintype.card (AlmssAnchoredBatchNode p h m) =
      Fintype.card (AlmssBatchNode p h m) + 1 := by
  simp [AlmssAnchoredBatchNode]

/-- The anchored batch fits in the `w+1` coefficient slots once the forced batch fits in `w`. -/
theorem almssAnchoredBatchNode_card_le {p h m : ℕ}
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m) :
    Fintype.card (AlmssAnchoredBatchNode p h m) ≤ wParam h m + 1 := by
  rw [card_almssAnchoredBatchNode]
  omega

theorem almssAnchoredBatchCurve_eval_forcedNode {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (anchorPoint : Fin (mPrime m + 1) → K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (n : AlmssBatchNode p h m) :
    curveEval
        (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r scalar
          anchorPoint) (scalar (.inl n)) =
      almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r n := by
  classical
  rw [show almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      scalar anchorPoint =
      almssBatchCurve scalar
        (almssAnchoredBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
          anchorPoint) by rfl]
  rw [almssBatchCurve_eval_node scalar
    (almssAnchoredBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      anchorPoint)
    (almssAnchoredBatchNode_card_le hcard) (.inl n)]
  rfl

theorem almssAnchoredBatchCurve_eval_anchor {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (anchorPoint : Fin (mPrime m + 1) → K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m) :
    curveEval
        (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r scalar
          anchorPoint) (scalar (.inr PUnit.unit)) = anchorPoint := by
  classical
  rw [show almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      scalar anchorPoint =
      almssBatchCurve scalar
        (almssAnchoredBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
          anchorPoint) by rfl]
  rw [almssBatchCurve_eval_node scalar
    (almssAnchoredBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      anchorPoint)
    (almssAnchoredBatchNode_card_le hcard) (.inr PUnit.unit)]
  rfl

/-- Averaging a uniform anchor makes the anchored curve point uniform at every parameter that
    avoids the forced interpolation scalars. This is the affine-bijection step used by the
    paper's curve-versus-point correction argument. -/
theorem almssAnchoredBatchCurve_anchor_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (t : K)
    (ht : ∀ n : AlmssAnchoredBatchNode p h m,
      n ∈ (Finset.univ : Finset (AlmssAnchoredBatchNode p h m)) →
        n ≠ Sum.inr PUnit.unit → t ≠ scalar n)
    (E : (Fin (mPrime m + 1) → K) → Prop) [DecidablePred E] :
    Probability.eventProb (fun anchorPoint : Fin (mPrime m + 1) → K =>
      E (curveEval
        (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r scalar
          anchorPoint) t)) = Probability.eventProb E := by
  classical
  let anchor : AlmssAnchoredBatchNode p h m := Sum.inr PUnit.unit
  let fixedPoint : AlmssAnchoredBatchNode p h m → Fin (mPrime m + 1) → K :=
    fun n =>
      match n with
      | .inl n =>
          almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r n
      | .inr _ => 0
  have hcoord : Set.InjOn scalar
      (Finset.univ : Finset (AlmssAnchoredBatchNode p h m)) := by
    intro i _hi j _hj hij
    exact scalar.injective hij
  have ht' :
      ∀ i : AlmssAnchoredBatchNode p h m,
        i ∈ (Finset.univ : Finset (AlmssAnchoredBatchNode p h m)) →
          i ≠ anchor → t ≠ scalar i := by
    intro i hi hne
    exact ht i hi (by simpa [anchor] using hne)
  have hcard' : Fintype.card (AlmssAnchoredBatchNode p h m) ≤ wParam h m + 1 :=
    almssAnchoredBatchNode_card_le hcard
  have hindexed :=
    PCP.MRAlmostLinear.PpcptoRandomCurve.randomAnchorCurve_eventProb_eq_indexed
      (K := K) (σ := Fin (mPrime m + 1))
      (nodes := (Finset.univ : Finset (AlmssAnchoredBatchNode p h m)))
      (coord := scalar) (anchor := anchor) (Finset.mem_univ _) hcoord ht' fixedPoint E
  have hpoint :
      ∀ anchorPoint : Fin (mPrime m + 1) → K,
        (fun n : AlmssAnchoredBatchNode p h m =>
          if n = anchor then anchorPoint else fixedPoint n) =
        almssAnchoredBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
          anchorPoint := by
    intro anchorPoint
    funext n
    rcases n with n | n
    · simp [anchor, fixedPoint, almssAnchoredBatchPoint]
    · simp [anchor, fixedPoint, almssAnchoredBatchPoint]
  have hrewrite :
      (fun anchorPoint : Fin (mPrime m + 1) → K =>
        E (curveEval
          (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r scalar
            anchorPoint) t)) =
      (fun anchorPoint : Fin (mPrime m + 1) → K =>
        E (PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          (Finset.univ : Finset (AlmssAnchoredBatchNode p h m)) scalar
          (fun n => if n = anchor then anchorPoint else fixedPoint n) t)) := by
    funext anchorPoint
    rw [show almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
        scalar anchorPoint =
        almssBatchCurve scalar
          (almssAnchoredBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
            anchorPoint) by rfl]
    rw [almssBatchCurve_eval_eq_ppcptoInterpolatingCurve
      (scalar := scalar)
      (point := almssAnchoredBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
        anchorPoint)
      hcard' t]
    rw [← hpoint anchorPoint]
  rw [hrewrite]
  exact hindexed

/-! ### Exact anchored point/line distribution -/

/-- The independent anchor makes the sampled curve point uniform even when the event also retains
the independent line direction and nonzero line parameter.  This is the product-space form of
the random-anchor affine bijection used before the curve-versus-point correction split. -/
theorem almssAnchoredBatchCurve_pointLine_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (t : K)
    (ht : ∀ n : AlmssAnchoredBatchNode p h m,
      n ∈ (Finset.univ : Finset (AlmssAnchoredBatchNode p h m)) →
        n ≠ Sum.inr PUnit.unit → t ≠ scalar n)
    (E : (Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ) → Prop) [DecidablePred E] :
    Probability.eventProb (fun sample :
        (Fin (mPrime m + 1) → K) ×
          ((Fin (mPrime m + 1) → K) × Kˣ) =>
      E
        (curveEval
          (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
            scalar sample.1) t, sample.2)) =
      Probability.eventProb E := by
  let Inner := (Fin (mPrime m + 1) → K) × Kˣ
  have hfub :
      Probability.eventProb (fun sample :
          (Fin (mPrime m + 1) → K) × Inner =>
        E (curveEval
          (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
            scalar sample.1) t, sample.2)) =
        Probability.avg (fun inner : Inner =>
          Probability.eventProb (fun anchorPoint : Fin (mPrime m + 1) → K =>
            E (curveEval
              (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
                scalar anchorPoint) t, inner))) := by
    simpa only [Inner] using
      (Probability.eventProb_prod_eq_avg_left
        (fun sample :
            (Fin (mPrime m + 1) → K) × Inner =>
          E (curveEval
            (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
              scalar sample.1) t, sample.2)))
  have hright :
      Probability.eventProb E =
        Probability.avg (fun inner : Inner =>
          Probability.eventProb (fun point : Fin (mPrime m + 1) → K =>
            E (point, inner))) := by
    simpa only [Inner] using
      (Probability.eventProb_prod_eq_avg_left E)
  rw [hfub, hright]
  apply congrArg Probability.avg
  funext inner
  exact almssAnchoredBatchCurve_anchor_eventProb_eq
    levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r scalar hcard t ht
    (fun point => E (point, inner))

/-! ### Collision-free curve parameters

The additive collision term in the unrestricted sampler is adequate for the fixed-threshold
ALMSS soundness split, but not for verifier composition: a positive additive error cannot be
absorbed when the composed word is arbitrarily close to a codeword.  The sampler used for
composition therefore conditions the curve parameter to avoid the forced interpolation scalars. -/

/-- Curve parameters outside the forced condition-(2)--(7) interpolation nodes.  The random
anchor scalar is deliberately allowed: evaluation there is the independent uniform anchor. -/
abbrev AlmssFreshCurveParameter {K : Type*} [Field K] {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :=
  {t : K // ∀ n : AlmssBatchNode p h m, t ≠ scalar (.inl n)}

/-- A fresh curve parameter exists as soon as the field has strictly more elements than the
forced batch.  This is the exact finite capacity condition needed by the collision-free sampler. -/
theorem almssFreshCurveParameter_nonempty
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K) :
    Nonempty (AlmssFreshCurveParameter scalar) := by
  classical
  by_contra hempty
  have hsurj : Function.Surjective (fun n : AlmssBatchNode p h m => scalar (.inl n)) := by
    intro t
    by_contra ht
    have hfresh : ∀ n : AlmssBatchNode p h m, t ≠ scalar (.inl n) := by
      intro n htn
      exact ht ⟨n, htn.symm⟩
    exact hempty ⟨⟨t, hfresh⟩⟩
  have hcard := Fintype.card_le_of_surjective _ hsurj
  have hcard' : Fintype.card K ≤ almssBatchNodeCount p h m := by
    simpa only [card_almssBatchNode] using hcard
  have hfield' : almssBatchNodeCount p h m < Fintype.card K := by
    simpa only [card_almssBatchNode] using hfield
  omega

/-- Conditioning on a fresh curve parameter removes the collision loss exactly.  For every
event on a point, line direction, and nonzero line parameter, the anchored ALMSS sample has the
same probability as a completely uniform point/line sample. -/
theorem almssAnchoredBatchCurve_fresh_pointLine_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (E : (Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ) → Prop) [DecidablePred E] :
    Probability.eventProb (fun sample :
        (((Fin (mPrime m + 1) → K) ×
          ((Fin (mPrime m + 1) → K) × Kˣ)) × AlmssFreshCurveParameter scalar) =>
      E
        (curveEval
          (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
            scalar sample.1.1) sample.2, sample.1.2)) =
      Probability.eventProb E := by
  classical
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfield
  let Point := Fin (mPrime m + 1) → K
  let Inner := Point × Kˣ
  let F : AlmssFreshCurveParameter scalar → ℝ := fun t =>
    Probability.eventProb (fun sample : Point × Inner =>
      E
        (curveEval
          (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
            scalar sample.1) t, sample.2))
  have hfiber : ∀ t : AlmssFreshCurveParameter scalar, F t = Probability.eventProb E := by
    intro t
    have ht :
        ∀ n : AlmssAnchoredBatchNode p h m,
          n ∈ (Finset.univ : Finset (AlmssAnchoredBatchNode p h m)) →
            n ≠ Sum.inr PUnit.unit → (t : K) ≠ scalar n := by
      intro n _hn hne
      rcases n with n | n
      · exact t.property n
      · exact False.elim (hne rfl)
    simpa [F, Point, Inner] using
      (almssAnchoredBatchCurve_pointLine_eventProb_eq
        levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r scalar hcard (t : K) ht E)
  have hprod :
      Probability.eventProb (fun sample : (Point × Inner) × AlmssFreshCurveParameter scalar =>
        E
          (curveEval
            (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
              scalar sample.1.1) sample.2, sample.1.2)) = Probability.avg F := by
    simpa [F, Point, Inner] using
      (Probability.eventProb_prod_eq_avg_left
        (fun sample : (Point × Inner) × AlmssFreshCurveParameter scalar =>
          E
            (curveEval
              (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
                scalar sample.1.1) sample.2, sample.1.2)))
  rw [hprod]
  calc
    Probability.avg F = Probability.avg (fun _t : AlmssFreshCurveParameter scalar => Probability.eventProb E) := by
      apply congrArg Probability.avg
      funext t
      exact hfiber t
    _ = Probability.eventProb E := Probability.avg_const _

/-! ### Finite non-collision lift of the anchored sampler -/

/-- The finite curve-parameter loss in the paper's anchored point/line sampler.  The forced
condition nodes account for at most one bad curve parameter each; every remaining parameter has
the exact uniform point/line distribution proved above.  This is the direct lower bound used when
the curve-versus-point correction event is averaged over the independent curve parameter. -/
theorem almssAnchoredBatchCurve_noncollision_eventProb_le
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfield : almssBatchNodeCount p h m ≤ Fintype.card K)
    (E : (Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ) → Prop) [DecidablePred E] :
    ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
        (Fintype.card K : ℝ) * Probability.eventProb E ≤
      Probability.eventProb (fun sample :
          (((Fin (mPrime m + 1) → K) ×
            ((Fin (mPrime m + 1) → K) × Kˣ)) × K) =>
        E
          (curveEval
            (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
              scalar sample.1.1) sample.2, sample.1.2)) := by
  classical
  let Point := Fin (mPrime m + 1) → K
  let Inner := Point × Kˣ
  let Bad : K → Prop := fun t =>
    ∃ n : AlmssBatchNode.{u} p h m, t = scalar (.inl n)
  let F : K → ℝ := fun t =>
    Probability.eventProb (fun sample : Point × Inner =>
      E
        (curveEval
          (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
            scalar sample.1) t, sample.2))
  have hbad :
      Probability.eventProb Bad ≤
        (almssBatchNodeCount p h m : ℝ) / (Fintype.card K : ℝ) := by
    have hunion :=
      Probability.eventProb_exists_le_sum
        (Ω := K) (ι := AlmssBatchNode.{u} p h m)
        (fun n t => t = scalar (.inl n))
    calc
      Probability.eventProb Bad ≤
          ∑ n : AlmssBatchNode.{u} p h m,
            Probability.eventProb (fun t : K => t = scalar (.inl n)) := by
        simpa [Bad] using hunion
      _ = ∑ _n : AlmssBatchNode.{u} p h m, (1 / (Fintype.card K : ℝ)) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact Probability.eventProb_singleton_eq_inv_card (scalar (.inl n))
      _ = (Fintype.card (AlmssBatchNode.{u} p h m) : ℝ) /
          (Fintype.card K : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ = (almssBatchNodeCount p h m : ℝ) / (Fintype.card K : ℝ) := by
        rw [card_almssBatchNode]
  have hcomp :
      Probability.eventProb (fun t : K => ¬ Bad t) = 1 - Probability.eventProb Bad :=
    Probability.eventProb_not_eq_one_sub Bad
  have hgood :
      ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
          (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun t : K => ¬ Bad t) := by
    have hcardK : (Fintype.card K : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hcast :
        ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
            (Fintype.card K : ℝ) =
          1 - (almssBatchNodeCount p h m : ℝ) /
            (Fintype.card K : ℝ) := by
      rw [Nat.cast_sub hfield]
      field_simp [hcardK]
    rw [hcomp, hcast]
    linarith
  have hfiber : ∀ t : K, ¬ Bad t → F t = Probability.eventProb E := by
    intro t ht
    have ht' :
        ∀ n : AlmssAnchoredBatchNode.{u} p h m,
          n ∈ (Finset.univ : Finset (AlmssAnchoredBatchNode.{u} p h m)) →
            n ≠ Sum.inr PUnit.unit → t ≠ scalar n := by
      intro n hn hne
      rcases n with n | n
      · intro heq
        exact ht ⟨n, heq⟩
      · exact False.elim (hne rfl)
    have heq :=
      almssAnchoredBatchCurve_pointLine_eventProb_eq
        levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r scalar hcard t ht' E
    simpa [F, Point, Inner] using heq
  have hpoint :
      ∀ t : K, (if ¬ Bad t then Probability.eventProb E else 0) ≤ F t := by
    intro t
    by_cases ht : Bad t
    · simp [ht]
      exact Probability.eventProb_nonneg _
    · simp [ht, hfiber t ht]
  have havg := Probability.avg_le_avg hpoint
  have hleft :
      Probability.avg (fun t : K => if ¬ Bad t then Probability.eventProb E else 0) =
        Probability.eventProb E * Probability.eventProb (fun t : K => ¬ Bad t) := by
    unfold Probability.eventProb
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext t
    by_cases ht : Bad t <;> simp [ht]
  have havgLower :
      ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
          (Fintype.card K : ℝ) * Probability.eventProb E ≤ Probability.avg F := by
    calc
      ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
            (Fintype.card K : ℝ) * Probability.eventProb E ≤
          Probability.eventProb (fun t : K => ¬ Bad t) * Probability.eventProb E := by
            exact mul_le_mul_of_nonneg_right hgood (Probability.eventProb_nonneg E)
      _ = Probability.eventProb E * Probability.eventProb (fun t : K => ¬ Bad t) := by ring
      _ = Probability.avg (fun t : K => if ¬ Bad t then Probability.eventProb E else 0) := hleft.symm
      _ ≤ Probability.avg F := havg
  have hprod :
      Probability.eventProb (fun sample :
          (Point × Inner) × K =>
        E
          (curveEval
            (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
              scalar sample.1.1) sample.2, sample.1.2)) =
        Probability.avg F := by
    simpa [F, Point, Inner] using
      (Probability.eventProb_prod_eq_avg_left
        (fun sample :
            (Point × Inner) × K =>
          E
            (curveEval
              (almssAnchoredBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
                scalar sample.1.1) sample.2, sample.1.2)))
  rw [hprod]
  exact havgLower

/-! ### Full line-failure rate and the nonzero scalar sampler -/

/-- The full ALMSS line-failure rate is bounded by the same test restricted to nonzero
parameters, plus the omitted zero-parameter atom.  This is the finite conditioning step needed
when the ALMSS low-degree test, stated for `PCP.ALMSS.lineFailRate`, is combined with the paper's
`s : Kˣ` line sampler. -/
theorem almssLineFailRate_le_units
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (f : (Fin m → K) → K)
    (B : ((Fin m → K) × (Fin m → K)) → Polynomial K) :
    PCP.ALMSS.lineFailRate f B ≤
      Probability.eventProb (fun sample :
          ((Fin m → K) × (Fin m → K)) × Kˣ =>
        (B sample.1).eval (sample.2 : K) ≠
          f (PCP.ALMSS.lineMap sample.1.1 sample.1.2 (sample.2 : K))) +
        1 / (Fintype.card K : ℝ) := by
  let L := (Fin m → K) × (Fin m → K)
  let full : K × L → Prop := fun sample =>
    (B sample.2).eval sample.1 ≠
      f (PCP.ALMSS.lineMap sample.2.1 sample.2.2 sample.1)
  let units : L × Kˣ → Prop := fun sample =>
    (B sample.1).eval (sample.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1.1 sample.1.2 (sample.2 : K))
  let e : {sample : K × L // sample.1 ≠ 0} ≃ L × Kˣ :=
    { toFun := fun sample =>
        (sample.1.2,
          (unitsEquivNeZero (G₀ := K)).symm ⟨sample.1.1, sample.2⟩)
      invFun := fun sample =>
        ⟨((sample.2 : K), sample.1), Units.ne_zero sample.2⟩
      left_inv := by
        intro sample
        apply Subtype.ext
        simp
      right_inv := by
        intro sample
        apply Prod.ext
        · rfl
        · apply (unitsEquivNeZero (G₀ := K)).injective
          simp }
  have hfull :=
    Probability.eventProb_prod_event_le_nonzero_subtype_event_add_inv_card
      (A := K) (B := L) full
  have hcomm : PCP.ALMSS.lineFailRate f B = Probability.eventProb full := by
    rw [PCP.ALMSS.lineFailRate]
    exact Probability.eventProb_equiv (Equiv.prodComm L K)
      (fun sample : L × K => full (sample.2, sample.1)) full
      (fun sample => Iff.rfl)
  have hsub :
      Probability.eventProb (fun sample : {sample : K × L // sample.1 ≠ 0} =>
        full sample.1) = Probability.eventProb units := by
    exact Probability.eventProb_equiv e
      (fun sample : {sample : K × L // sample.1 ≠ 0} => full sample.1) units
      (fun sample => Iff.rfl)
  rw [← hcomm, hsub] at hfull
  simpa [full, units, L] using hfull

/-! ### Anchored curve correction for the forced batch -/

/-- The paper's curve/line correction event for the concrete anchored batch.  The anchor is an
independent outer random variable, while `u`, the line direction, and the nonzero line scalar
remain the independent variables of the inner Lemma-57 event.  Only forced batch nodes occur in
the final discrepancy event; the random anchor is part of the interpolation carrier but is not a
condition-(2)--(7) obligation. -/
theorem almssAnchoredBatchCurve_forcedNode_correction_eventProb_le
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m d q : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) → K)
    (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (A : (Fin (mPrime m + 1) → K) → K)
    (B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hB : ∀ ab, (B ab).natDegree ≤ d)
    (hP : P.totalDegree ≤ d)
    (Q : (Fin (mPrime m + 1) → K) → MvPolynomial (Fin 1) K)
    (hQ : ∀ anchorPoint, (Q anchorPoint).totalDegree ≤ q)
    (hdegree : d * (Fintype.card (AlmssAnchoredBatchNode p h m) - 1) ≤ q) :
    Probability.eventProb
        (fun rand :
            (Fin (mPrime m + 1) → K) ×
              ((Fin 1 → K) × ((Fin (mPrime m + 1) → K) × Kˣ)) =>
          let curvePoint :=
            curveEval
              (almssAnchoredBatchCurve levelTag
                (fun i => (blockTag i : K)) (fun i => (enum i : K))
                nodesTwo nodesFirst nodesRestrict r scalar rand.1)
              (rand.2.1 0)
          (B (curvePoint, rand.2.2.1)).eval (rand.2.2.2 : K) =
              A (fun i => curvePoint i + (rand.2.2.2 : K) * rand.2.2.1 i) ∧
            MvPolynomial.eval rand.2.1 (Q rand.1) =
              (B (curvePoint, rand.2.2.1)).eval 0 ∧
            ∃ n : AlmssBatchNode p h m,
              MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n)) (Q rand.1) ≠
                MvPolynomial.eval
                  (almssBatchPoint levelTag (fun i => (blockTag i : K))
                    (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict r n) P) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (q : ℕ) /
          (Fintype.card K : ℝ) := by
  classical
  apply Probability.eventProb_prod_le_of_right_fiber_bound
  intro anchorPoint
  let nodes : Finset (AlmssAnchoredBatchNode p h m) := Finset.univ
  let point : AlmssAnchoredBatchNode p h m → Fin (mPrime m + 1) → K :=
    almssAnchoredBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict r anchorPoint
  let bad : AlmssAnchoredBatchNode p h m → Prop := fun i =>
    ∃ n : AlmssBatchNode p h m, i = .inl n ∧
      MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n)) (Q anchorPoint) ≠
        MvPolynomial.eval
          (almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
            nodesTwo nodesFirst nodesRestrict r n) P
  have hcoord : Set.InjOn scalar nodes := by
    intro i _hi j _hj hij
    exact scalar.injective hij
  have hcard' : Fintype.card (AlmssAnchoredBatchNode p h m) ≤ wParam h m + 1 :=
    almssAnchoredBatchNode_card_le hcard
  have hQ' : (Q anchorPoint).totalDegree ≤ q := hQ anchorPoint
  have hdegree' : d * (nodes.card - 1) ≤ q := by
    simpa [nodes] using hdegree
  have hbad : ∀ i ∈ nodes, bad i →
      MvPolynomial.eval (fun _ : Fin 1 => scalar i) (Q anchorPoint) ≠
        MvPolynomial.eval (point i) P := by
    intro i _hi hi
    rcases hi with ⟨n, hin, hne⟩
    subst i
    exact hne
  have hindexed :=
    almssCurveCorr_wrongOutput_prob_le_indexed
      (m := mPrime m + 1) (q := q)
      (A := A) (B := B) (P := P) hB hP nodes scalar hcoord point
      (Q anchorPoint) hQ' hdegree' bad hbad
  have hcurve :
      ∀ t : K,
        curveEval
            (almssAnchoredBatchCurve levelTag
              (fun i => (blockTag i : K)) (fun i => (enum i : K))
              nodesTwo nodesFirst nodesRestrict r scalar anchorPoint) t =
          PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes scalar point t := by
    intro t
    change curveEval
        (almssBatchCurve scalar point) t =
      PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes scalar point t
    exact almssBatchCurve_eval_eq_ppcptoInterpolatingCurve scalar point hcard' t
  have hevent :
      (fun rand :
          (Fin 1 → K) × ((Fin (mPrime m + 1) → K) × Kˣ) =>
        let curvePoint :=
          curveEval
            (almssAnchoredBatchCurve levelTag
              (fun i => (blockTag i : K)) (fun i => (enum i : K))
              nodesTwo nodesFirst nodesRestrict r scalar anchorPoint)
            (rand.1 0)
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : K) =
            A (fun i => curvePoint i + (rand.2.2 : K) * rand.2.1 i) ∧
          MvPolynomial.eval rand.1 (Q anchorPoint) =
            (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ n : AlmssBatchNode p h m,
            MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n)) (Q anchorPoint) ≠
              MvPolynomial.eval
                (almssBatchPoint levelTag (fun i => (blockTag i : K))
                  (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict r n) P) =
      (fun rand :
          (Fin 1 → K) × ((Fin (mPrime m + 1) → K) × Kˣ) =>
        let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          nodes scalar point (rand.1 0)
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : K) =
          A (fun i => curvePoint i + (rand.2.2 : K) * rand.2.1 i) ∧
          MvPolynomial.eval rand.1 (Q anchorPoint) =
            (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ i : AlmssAnchoredBatchNode p h m, i ∈ nodes ∧ bad i) := by
    funext rand
    rw [hcurve]
    simp [nodes, bad, point]
  rw [hevent]
  simpa [nodes] using hindexed

/-! ## K-linear verdict rows over the binary answer alphabet -/

section BinaryRows

/-- The bit expansion of a finite vector of `K`-answers, using the chosen `F₂`-basis of `K`.

The product index is the answer slot followed by its basis coordinate. This is the response shape
used when the `K^{ell''}` answers of the proof of Lemma 5.6 are written as `F₂`-vectors, and is kept
separate from the later allocation of rows to the `p+3` query blocks. -/
def almssBitsVector {K : Type*} [Field K] [Algebra (ZMod 2) K] {q k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (v : Fin q → K) : Fin (q * k) → ZMod 2 :=
  fun z =>
    bits b (v (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2

/-- The F₂ coefficients for the `j`-th output bit of a K-linear equation. The coefficient at
answer slot `i` and input bit `s` is the `s`-th bit of multiplication by `row i`, evaluated by the
coordinate functional selected by the output basis vector `b j` (Fact 2 of §3.4). -/
def almssKRowBits {K : Type*} [Field K] [Algebra (ZMod 2) K] {q k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (row : Fin q → K) (j : Fin k) :
    Fin (q * k) → ZMod 2 :=
  fun z =>
    hadQuery b (b j) (row (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2

/-- **Binary expansion of a K-linear verdict row**. For every output bit
`j`, the F₂ row `almssKRowBits` applied to the bit expansion of the answer vector is exactly the
`j`-th coordinate of the original K-linear equation. Thus all K-linear checks in the verdict can
be represented without introducing a random pairing or discarding any answer slot. -/
theorem almssKRowBits_sum {K : Type*} [Field K] [Algebra (ZMod 2) K] {q k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (row : Fin q → K) (v : Fin q → K) (j : Fin k) :
    ∑ z : Fin (q * k), almssKRowBits b row j z * almssBitsVector b v z =
      bits b (∑ i : Fin q, row i * v i) j := by
  rw [← bitPairing_basis_left b j]
  rw [fact1]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := q) (n := k))
    (fun z => almssKRowBits b row j z * almssBitsVector b v z)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [almssKRowBits, almssBitsVector, Equiv.symm_apply_apply]
  rw [← fact2 b (b j) (row i) (v i)]

/-- The F₂ row for the `j`-th output coordinate of an arbitrary F₂-linear map on `K`. This is the
coordinate expansion needed for the `zeroOneCheckₗ` term in Rule Zero. -/
def almssF2MapRowBits {K : Type*} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (T : K →ₗ[ZMod 2] K) (j : Fin k) :
    Fin k → ZMod 2 :=
  fun s => bits b (T (b s)) j

/-- Coordinate expansion of an arbitrary F₂-linear map in the chosen basis. -/
theorem almssF2MapRowBits_sum {K : Type*} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (T : K →ₗ[ZMod 2] K) (a : K) (j : Fin k) :
    ∑ s : Fin k, almssF2MapRowBits b T j s * bits b a s = bits b (T a) j := by
  have hT : T a = ∑ s : Fin k, bits b a s • T (b s) := by
    have ha := sum_bits_smul b a
    calc
      T a = T (∑ s : Fin k, bits b a s • b s) := congrArg T ha.symm
      _ = ∑ s : Fin k, T (bits b a s • b s) := by rw [map_sum]
      _ = ∑ s : Fin k, bits b a s • T (b s) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [map_smul]
  have hbits :
      bits b (∑ s : Fin k, bits b a s • T (b s)) j =
        ∑ s : Fin k, bits b (bits b a s • T (b s)) j := by
    rw [← bitsₗ_apply, map_sum]
    simp only [Finset.sum_apply, bitsₗ_apply]
  have hcoord (s : Fin k) :
      bits b (bits b a s • T (b s)) j = bits b a s * bits b (T (b s)) j := by
    rw [← bitsₗ_apply, map_smul]
    simp [bits]
  rw [hT, hbits]
  apply Finset.sum_congr rfl
  intro s _
  rw [hcoord, almssF2MapRowBits]
  ring

/-- The four-block F₂ row implementing Rule Zero's mixed linear/quadratic defect. The first three
blocks use K-linear multiplication, while the last block uses the F₂-linear map
`β ↦ α₃ * (β² - β)`. -/
def almssRuleZeroRowBits {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K) (alpha : Fin 4 → K)
    (lambda : K) (j : Fin k) : Fin (4 * k) → ZMod 2 :=
  fun z =>
    let pair := finProdFinEquiv.symm z
    Fin.lastCases
      (fun s => bits b (alpha 3 * zeroOneCheckₗ K (b s)) j)
      (fun i s => hadQuery b (b j) (alpha i.castSucc * lambda) s)
      pair.1 pair.2

/-- **The F₂-linear Rule-Zero row**. Applying the row to the bit-expanded
four `g₀` values gives the selected basis coordinate of the complete Rule-Zero defect. This is the
characteristic-two linearization used by the final `cond` matrix; no K-valued square is treated as a
K-linear operation. -/
theorem almssRuleZeroRowBits_sum {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K) (alpha : Fin 4 → K)
    (lambda : K) (beta : Fin 4 → K) (j : Fin k) :
    ∑ z : Fin (4 * k), almssRuleZeroRowBits b alpha lambda j z * almssBitsVector b beta z =
      bits b (((∑ i : Fin 3, alpha i.castSucc * beta i.castSucc) * lambda) +
        alpha 3 * (zeroOneCheckₗ K (beta 3))) j := by
  have hfirst :
      (∑ i : Fin 3, ∑ s : Fin k,
        hadQuery b (b j) (alpha i.castSucc * lambda) s * bits b (beta i.castSucc) s) =
        bits b ((∑ i : Fin 3, (alpha i.castSucc * lambda) * beta i.castSucc)) j := by
    rw [← bitPairing_basis_left b j, fact1]
    apply Finset.sum_congr rfl
    intro i _
    rw [← fact2 b (b j) (alpha i.castSucc * lambda) (beta i.castSucc)]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := k))
    (fun z => almssRuleZeroRowBits b alpha lambda j z * almssBitsVector b beta z)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [almssRuleZeroRowBits, almssBitsVector, Equiv.symm_apply_apply,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [hfirst]
  have hfour :=
    almssF2MapRowBits_sum b
      ((LinearMap.mulLeft (ZMod 2) (alpha 3)).comp (zeroOneCheckₗ K)) (beta 3) j
  have hfour' :
      (∑ s : Fin k, bits b (alpha 3 * zeroOneCheckₗ K (b s)) j * bits b (beta 3) s) =
        bits b (alpha 3 * zeroOneCheckₗ K (beta 3)) j := by
    simpa [almssF2MapRowBits, LinearMap.comp_apply, LinearMap.mulLeft] using hfour
  have hfour'' :
      (∑ s : Fin k, bits b (alpha 3 * zeroOneCheckₗ K (b s)) j *
        bits b (beta (Fin.last 3)) s) =
        bits b (alpha 3 * zeroOneCheckₗ K (beta (Fin.last 3))) j := by
    simpa using hfour'
  rw [hfour'']
  have hlast : (Fin.last 3 : Fin 4) = 3 := by
    apply Fin.ext
    rfl
  simp only [hlast]
  have hadd (a c : K) : bits b a j + bits b c j = bits b (a + c) j := by
    change (bitsₗ b a) j + (bitsₗ b c) j = (bitsₗ b (a + c)) j
    rw [← Pi.add_apply, map_add]
  rw [hadd]
  have hinner :
      (∑ i : Fin 3, alpha i.castSucc * lambda * beta i.castSucc) +
          alpha 3 * zeroOneCheckₗ K (beta 3) =
        (∑ i : Fin 3, alpha i.castSucc * beta i.castSucc) * lambda +
          alpha 3 * zeroOneCheckₗ K (beta 3) := by
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hinner]

/-! ## Embedding a K-linear row in the complete binary response -/

/-- The binary response corresponding to `q` answer blocks of `ell` field coordinates. The last
index is the chosen `F₂` basis coordinate of the selected field entry, so the response length is
`q * (ell * k)`, exactly the `p' * ell'` shape after taking `ell' = ell * k`. -/
def almssResponseBits {K : Type*} [Field K] [Algebra (ZMod 2) K] {q ell k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (v : Fin q → Fin ell → K) :
    Fin (q * (ell * k)) → ZMod 2 :=
  fun z =>
    let pair := finProdFinEquiv.symm z
    let loc := finProdFinEquiv.symm pair.2
    bits b (v pair.1 loc.1) loc.2

/-! ### Decoding a binary response back to field blocks -/

/-- Decode every `k`-bit field block of a binary response with the inverse of the chosen basis
representation. This is the inverse direction needed when an arbitrary verifier oracle is viewed
as field-valued answers before applying the paper's `K`-linear checks. -/
noncomputable def almssResponseDecode {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {q ell k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (w : Fin (q * (ell * k)) → ZMod 2) :
    Fin q → Fin ell → K :=
  fun i t =>
    b.repr.symm (Finsupp.equivFunOnFinite.symm
      (fun j : Fin k => w (finProdFinEquiv (i, finProdFinEquiv (t, j)))))

/-- Decode one field-valued answer block from the binary response alphabet.  This is the
field-valued view of one entry of the arbitrary finite proof table used by the ALMSS line test. -/
noncomputable def almssAnswerDecode {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (w : PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    Fin (ellPP h m) → K :=
  fun t =>
    b.repr.symm (Finsupp.equivFunOnFinite.symm
      (fun j : Fin k => w (finProdFinEquiv (t, j))))

/-- Expanding the decoded blocks recovers the original binary response coordinate-by-coordinate.
This is the finite basis reindex and is independent of the verifier's oracle contents. -/
theorem almssResponseBits_decode {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {q ell k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (w : Fin (q * (ell * k)) → ZMod 2) :
    almssResponseBits b (almssResponseDecode b w) = w := by
  funext z
  let pair := finProdFinEquiv.symm z
  let loc := finProdFinEquiv.symm pair.2
  have hp : pair.2 = finProdFinEquiv loc := by
    exact (finProdFinEquiv.apply_symm_apply pair.2).symm
  have hp' : pair = (pair.1, finProdFinEquiv loc) := by
    exact Prod.ext rfl hp
  have hz : z = finProdFinEquiv (pair.1, finProdFinEquiv loc) := by
    calc
      z = finProdFinEquiv pair := (finProdFinEquiv.apply_symm_apply z).symm
      _ = finProdFinEquiv (pair.1, finProdFinEquiv loc) := by rw [← hp']
  rw [hz]
  simp [almssResponseBits, almssResponseDecode, bits]

/-- Embed one K-linear equation at field coordinate `t` into the complete binary response. Every
other field coordinate receives a literal zero coefficient; this is the paper's row allocation
before unused rows are filled with zero in the square `LinearConditions` matrix. -/
def almssResponseKRowBits {K : Type*} [Field K] [Algebra (ZMod 2) K] {q ell k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (row : Fin q → K)
    (t : Fin ell) (j : Fin k) : Fin (q * (ell * k)) → ZMod 2 :=
  fun z =>
    let pair := finProdFinEquiv.symm z
    let loc := finProdFinEquiv.symm pair.2
    if loc.1 = t then
      almssKRowBits b row j (finProdFinEquiv (pair.1, loc.2))
    else 0

/-- **Full-response row identity**. Applying the embedded row to the
binary responses of field-valued answer blocks gives the selected basis coordinate of the
original K-linear equation. The field-coordinate guard is evaluated only after all answer blocks,
coordinates, and basis bits have been retained. -/
theorem almssResponseKRowBits_sum {K : Type*} [Field K] [Algebra (ZMod 2) K] {q ell k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (row : Fin q → K)
    (t : Fin ell) (v : Fin q → Fin ell → K) (j : Fin k) :
    ∑ z : Fin (q * (ell * k)),
        almssResponseKRowBits b row t j z * almssResponseBits b v z =
      bits b (∑ i : Fin q, row i * v i t) j := by
  have hrow := almssKRowBits_sum b row (fun i => v i t) j
  rw [← Equiv.sum_comp (finProdFinEquiv (m := q) (n := k))
    (fun z => almssKRowBits b row j z * almssBitsVector b (fun i => v i t) z)] at hrow
  rw [Fintype.sum_prod_type] at hrow
  rw [← hrow]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := q) (n := ell * k))
    (fun z => almssResponseKRowBits b row t j z * almssResponseBits b v z)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (finProdFinEquiv (m := ell) (n := k))
    (fun z => almssResponseKRowBits b row t j
      (finProdFinEquiv (i, z)) *
      almssResponseBits b v (finProdFinEquiv (i, z)))]
  rw [Fintype.sum_prod_type]
  simp only [almssResponseKRowBits, almssResponseBits, Equiv.symm_apply_apply,
    almssBitsVector]
  rw [Finset.sum_eq_single t]
  · simp
  · intro a _ hne
    simp [hne]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- The binary row for an arbitrary K-linear equation on complete answer blocks. Unlike
`almssResponseKRowBits`, this permits a different coefficient at every K-coordinate, as needed
for evaluating a line or curve polynomial. -/
def almssResponseRowBits {K : Type*} [Field K] [Algebra (ZMod 2) K] {q ell k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (row : Fin q → Fin ell → K) (j : Fin k) :
    Fin (q * (ell * k)) → ZMod 2 :=
  fun z =>
    let pair := finProdFinEquiv.symm z
    let loc := finProdFinEquiv.symm pair.2
    hadQuery b (b j) (row pair.1 loc.1) loc.2

/-- **All-coordinate K-linear response identity**. Applying the
binary row of an arbitrary K-linear equation to the complete bit-expanded response gives the
selected basis coordinate of the field equation. -/
theorem almssResponseRowBits_sum {K : Type*} [Field K] [Algebra (ZMod 2) K] {q ell k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (row : Fin q → Fin ell → K)
    (v : Fin q → Fin ell → K) (j : Fin k) :
    ∑ z : Fin (q * (ell * k)),
        almssResponseRowBits b row j z * almssResponseBits b v z =
      bits b (∑ i : Fin q, ∑ t : Fin ell, row i t * v i t) j := by
  have hrow :
      (∑ i : Fin q, ∑ t : Fin ell, ∑ s : Fin k,
        hadQuery b (b j) (row i t) s * bits b (v i t) s) =
        bits b (∑ i : Fin q, ∑ t : Fin ell, row i t * v i t) j := by
    rw [← bitPairing_basis_left b j]
    rw [← bitPairingₗ_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [bitPairingₗ_apply]
    rw [← fact2 b (b j) (row i t) (v i t)]
  rw [← hrow]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := q) (n := ell * k))
    (fun z => almssResponseRowBits b row j z * almssResponseBits b v z)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (finProdFinEquiv (m := ell) (n := k))
    (fun z => almssResponseRowBits b row j
      (finProdFinEquiv (i, z)) *
      almssResponseBits b v (finProdFinEquiv (i, z)))]
  rw [Fintype.sum_prod_type]
  simp only [almssResponseRowBits, almssResponseBits, Equiv.symm_apply_apply]

/-! ## Curve-block rows for the mixed Rule-Zero family -/

/-- Embed a K-linear row supported on the curve answer block. The curve block is the third of the
three proof blocks, so this keeps every curve coefficient and basis coordinate in the response
until the row identity is evaluated. -/
def almssCurveBlockKRowBits {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (row : Fin (ellPP h m) → K) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  almssResponseRowBits b
    (fun a r =>
      if a = finSumFinEquiv (Sum.inr (2 : Fin 3)) then row r else 0) j

/-- The curve-block K-row evaluates to the selected coordinate of the corresponding curve
coefficient sum. -/
theorem almssCurveBlockKRowBits_sum {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (row : Fin (ellPP h m) → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K) (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssCurveBlockKRowBits b row j z * almssResponseBits b value z =
      bits b (∑ r : Fin (ellPP h m),
        row r * value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) j := by
  unfold almssCurveBlockKRowBits
  rw [almssResponseRowBits_sum]
  rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inr (2 : Fin 3)))]
  · simp
  · intro a _ ha
    have hne : a ≠ Fin.natAdd p 2 := by
      intro h
      apply ha
      exact h
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Embed an arbitrary F₂-linear map on each curve coefficient into the curve response block. This
is the binary row needed for the exceptional `zeroOneCheckₗ` term in Rule Zero. -/
def almssCurveBlockF2MapRowBits {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (maps : Fin (ellPP h m) → K →ₗ[ZMod 2] K) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  fun z =>
    let pair := finProdFinEquiv.symm z
    let loc := finProdFinEquiv.symm pair.2
    if pair.1 = finSumFinEquiv (Sum.inr (2 : Fin 3)) then
      bits b (maps loc.1 (b loc.2)) j
    else 0

/-- The curve-block F₂-map row evaluates to the selected coordinate of the sum of the mapped curve
coefficients. The curve coordinate and the basis coordinate are both retained until the final
linear-map identity. -/
theorem almssCurveBlockF2MapRowBits_sum {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (maps : Fin (ellPP h m) → K →ₗ[ZMod 2] K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K) (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z =
      bits b (∑ r : Fin (ellPP h m), maps r
        (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r)) j := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := p + 3) (n := ellPP h m * k))
    (fun z => almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inr (2 : Fin 3)))]
  · rw [← Equiv.sum_comp (finProdFinEquiv (m := ellPP h m) (n := k))
      (fun z => almssCurveBlockF2MapRowBits b maps j
          (finProdFinEquiv (finSumFinEquiv (Sum.inr (2 : Fin 3)), z)) *
        almssResponseBits b value
          (finProdFinEquiv (finSumFinEquiv (Sum.inr (2 : Fin 3)), z)))]
    rw [Fintype.sum_prod_type]
    simp only [almssCurveBlockF2MapRowBits, almssResponseBits,
      Equiv.symm_apply_apply]
    calc
      (∑ x, ∑ x_1, (if True then bits b ((maps x) (b x_1)) j else 0) *
          bits b (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) x) x_1) =
          ∑ x : Fin (ellPP h m), bits b
            (maps x (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) x)) j := by
        apply Finset.sum_congr rfl
        intro r hr
        simp only [ite_true]
        exact almssF2MapRowBits_sum b (maps r)
          (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) j
      _ = bits b (∑ r : Fin (ellPP h m), maps r
          (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r)) j := by
        rw [← bitsₗ_apply, map_sum]
        simp only [Finset.sum_apply, bitsₗ_apply]
  · intro a _ ha
    have hne : a ≠ Fin.natAdd p 2 := by
      intro h
      apply ha
      exact h
    simp [almssCurveBlockF2MapRowBits, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The `F₂`-linear map used for the Booleanity term in the Rule-Zero equation. -/
def almssRuleZeroCurveMap {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {h m : ℕ} (alpha3 parameter : K) (r : Fin (ellPP h m)) : K →ₗ[ZMod 2] K :=
  (LinearMap.mulLeft (ZMod 2) alpha3).comp
    ((zeroOneCheckₗ K).comp
      (LinearMap.mulRight (ZMod 2) (parameter ^ (r : ℕ))))

/-- The sum of the coefficientwise Rule-Zero maps is the Booleanity term on the curve aggregate. -/
theorem almssRuleZeroCurveMap_sum {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] {h m : ℕ} (alpha3 parameter : K)
    (v : Fin (ellPP h m) → K) :
    ∑ r : Fin (ellPP h m), almssRuleZeroCurveMap alpha3 parameter r (v r) =
      alpha3 * zeroOneCheckₗ K
        (∑ r : Fin (ellPP h m), v r * parameter ^ (r : ℕ)) := by
  unfold almssRuleZeroCurveMap
  calc
    (∑ r : Fin (ellPP h m),
        ((LinearMap.mulLeft (ZMod 2) alpha3).comp
          ((zeroOneCheckₗ K).comp
            (LinearMap.mulRight (ZMod 2) (parameter ^ (r : ℕ))))) (v r)) =
        ∑ r : Fin (ellPP h m), alpha3 *
          zeroOneCheckₗ K (v r * parameter ^ (r : ℕ)) := by
      apply Finset.sum_congr rfl
      intro r _
      simp [LinearMap.comp_apply, LinearMap.mulLeft, LinearMap.mulRight]
    _ = alpha3 * ∑ r : Fin (ellPP h m),
          zeroOneCheckₗ K (v r * parameter ^ (r : ℕ)) := by
      rw [Finset.mul_sum]
    _ = alpha3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m), v r * parameter ^ (r : ℕ)) := by
      rw [map_sum]

/-- The mixed curve-supported binary row for Rule Zero. Its K-linear part evaluates the three
`g_0` values and subtracts the successor value; its F₂-linear part evaluates the Booleanity
term on the fourth `g_0` value. -/
def almssRuleZeroCurveRowBits {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (alpha : Fin 4 → K)
    (lambda : K) (parameter : Fin 5 → K) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  almssCurveBlockKRowBits b
      (fun r =>
        (∑ i : Fin 3, (alpha i.castSucc * lambda) *
          parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) -
          parameter 0 ^ (r : ℕ)) j +
    almssCurveBlockF2MapRowBits b
      (fun r => almssRuleZeroCurveMap (alpha 3) (parameter 4) r) j

/-- The mixed Rule-Zero curve row evaluates to the selected binary coordinate of the full
Rule-Zero defect. All five curve-node parameters and every curve coefficient remain present until
the final aggregate identity. -/
theorem almssRuleZeroCurveRowBits_sum {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (alpha : Fin 4 → K)
    (lambda : K) (parameter : Fin 5 → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K) (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssRuleZeroCurveRowBits b alpha lambda parameter j z *
          almssResponseBits b value z =
      bits b ((∑ i : Fin 3, alpha i.castSucc *
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda +
        alpha 3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 4 ^ (r : ℕ)) -
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            parameter 0 ^ (r : ℕ)) j := by
  let krow : Fin (ellPP h m) → K := fun r =>
    (∑ i : Fin 3, (alpha i.castSucc * lambda) *
      parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) -
      parameter 0 ^ (r : ℕ)
  let maps : Fin (ellPP h m) → K →ₗ[ZMod 2] K := fun r =>
    almssRuleZeroCurveMap (alpha 3) (parameter 4) r
  have hk := almssCurveBlockKRowBits_sum b krow value j
  have hf := almssCurveBlockF2MapRowBits_sum b maps value j
  have hrow :
      (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          (almssCurveBlockKRowBits b krow j z +
            almssCurveBlockF2MapRowBits b maps j z) *
            almssResponseBits b value z) =
        (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssCurveBlockKRowBits b krow j z * almssResponseBits b value z) +
          ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z := by
    calc
      (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          (almssCurveBlockKRowBits b krow j z +
            almssCurveBlockF2MapRowBits b maps j z) *
            almssResponseBits b value z) =
          ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            (almssCurveBlockKRowBits b krow j z * almssResponseBits b value z +
              almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssCurveBlockKRowBits b krow j z * almssResponseBits b value z) +
          ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z := by
        rw [Finset.sum_add_distrib]
  have hadd (a c : K) : bits b a j + bits b c j = bits b (a + c) j := by
    change (bitsₗ b a) j + (bitsₗ b c) j = (bitsₗ b (a + c)) j
    rw [← Pi.add_apply, map_add]
  calc
    (∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssRuleZeroCurveRowBits b alpha lambda parameter j z *
          almssResponseBits b value z) =
        (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          (almssCurveBlockKRowBits b krow j z +
            almssCurveBlockF2MapRowBits b maps j z) *
            almssResponseBits b value z) := by
      rfl
    _ = (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssCurveBlockKRowBits b krow j z * almssResponseBits b value z) +
          ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z := hrow
    _ = bits b (∑ r : Fin (ellPP h m), krow r *
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) j +
        bits b (∑ r : Fin (ellPP h m), maps r
          (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r)) j := by
      rw [hk, hf]
    _ = bits b ((∑ r : Fin (ellPP h m), krow r *
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) +
        ∑ r : Fin (ellPP h m), maps r
          (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r)) j := hadd _ _
    _ = bits b ((∑ i : Fin 3, alpha i.castSucc *
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda +
        alpha 3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 4 ^ (r : ℕ)) -
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            parameter 0 ^ (r : ℕ)) j := by
      congr 2
      dsimp [krow, maps]
      rw [almssRuleZeroCurveMap_sum]
      have hmain :
          (∑ r : Fin (ellPP h m),
              ((∑ i : Fin 3, (alpha i.castSucc * lambda) *
                parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) -
                parameter 0 ^ (r : ℕ)) *
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) =
            (∑ i : Fin 3, alpha i.castSucc *
              (∑ r : Fin (ellPP h m),
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                  parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda -
              ∑ r : Fin (ellPP h m),
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                  parameter 0 ^ (r : ℕ) := by
        calc
          (∑ r : Fin (ellPP h m),
              ((∑ i : Fin 3, (alpha i.castSucc * lambda) *
                parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) -
                parameter 0 ^ (r : ℕ)) *
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) =
              (∑ r : Fin (ellPP h m),
                (∑ i : Fin 3, (alpha i.castSucc * lambda) *
                  parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) *
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro r _
            ring
          _ = (∑ r : Fin (ellPP h m), ∑ i : Fin 3,
                ((alpha i.castSucc * lambda) *
                  parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) *
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_mul]
          _ = (∑ i : Fin 3, ∑ r : Fin (ellPP h m),
                ((alpha i.castSucc * lambda) *
                  parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) *
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            rw [Finset.sum_comm]
          _ = (∑ i : Fin 3,
                (alpha i.castSucc *
                  (∑ r : Fin (ellPP h m),
                    value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                      parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda) -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            calc
              (∑ r : Fin (ellPP h m),
                  ((alpha i.castSucc * lambda) *
                    parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) *
                    value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) =
                  ∑ r : Fin (ellPP h m), (alpha i.castSucc * lambda) *
                    (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                      parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) := by
                apply Finset.sum_congr rfl
                intro r _
                ring
              _ = (alpha i.castSucc * lambda) *
                    (∑ r : Fin (ellPP h m),
                      value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                        parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) := by
                rw [Finset.mul_sum]
              _ = (alpha i.castSucc *
                    (∑ r : Fin (ellPP h m),
                      value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                        parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda := by
                ring
          _ = (∑ i : Fin 3, alpha i.castSucc *
                (∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            rw [Finset.sum_mul]
      have hmain' :
          (∑ r : Fin (ellPP h m),
              ((∑ i : Fin 3, (alpha i.castSucc * lambda) *
                parameter (i.castSucc.succ) ^ (r : ℕ)) -
                parameter 0 ^ (r : ℕ)) *
                value (Fin.natAdd p 2) r) =
            (∑ i : Fin 3, alpha i.castSucc *
              (∑ r : Fin (ellPP h m),
                value (Fin.natAdd p 2) r *
                  parameter (i.castSucc.succ) ^ (r : ℕ))) * lambda -
              ∑ r : Fin (ellPP h m),
                value (Fin.natAdd p 2) r * parameter 0 ^ (r : ℕ) := by
        simpa [← Fin.succ_castSucc] using hmain
      rw [hmain']
      rw [zeroOneCheckₗ_apply]
      have hcomm0 :
          (∑ r : Fin (ellPP h m),
            value (Fin.natAdd p 2) r * parameter 0 ^ (r : ℕ)) =
            ∑ r : Fin (ellPP h m),
              parameter 0 ^ (r : ℕ) * value (Fin.natAdd p 2) r := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      have hcomm4 :
          (∑ r : Fin (ellPP h m),
            value (Fin.natAdd p 2) r * parameter 4 ^ (r : ℕ)) =
            ∑ r : Fin (ellPP h m),
              parameter 4 ^ (r : ℕ) * value (Fin.natAdd p 2) r := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      rw [hcomm0, hcomm4]
      ring

/-- The two-block K-row comparing a padded scalar with a coefficient vector evaluated at `t`.
The first block is the scalar in coordinate zero; the second block is subtracted after evaluation.
This is the point/curve consistency row used by the verifier. -/
def almssPointCurveRow {K : Type*} [Field K] {ell : ℕ} (t : K) :
    Fin 2 → Fin ell → K :=
  fun i r => if i = 0 then (if (r : ℕ) = 0 then 1 else 0) else -(t ^ (r : ℕ))

/-- The field-level point/curve row evaluates to the scalar minus the coefficient polynomial at
`t`, with the scalar and coefficient blocks retained as separate answer blocks. -/
theorem almssPointCurveRow_sum {K : Type*} [Field K] {ell : ℕ} (hell : 0 < ell)
    (t a : K) (c : Fin ell → K) :
    ∑ i : Fin 2, ∑ r : Fin ell, almssPointCurveRow t i r *
        (if i = 0 then (if (r : ℕ) = 0 then a else 0) else c r) =
      a - ∑ r : Fin ell, c r * t ^ (r : ℕ) := by
  rw [Fin.sum_univ_two]
  simp [almssPointCurveRow]
  have hscalar :
      (∑ r : Fin ell, if (r : ℕ) = 0 then (if (r : ℕ) = 0 then a else 0) else 0) = a := by
    let rzero : Fin ell := ⟨0, hell⟩
    rw [Finset.sum_eq_single rzero]
    · simp [rzero]
    · intro r _ hr
      have hr0 : (r : ℕ) ≠ 0 := by
        intro hz
        apply hr
        apply Fin.ext
        exact hz
      simp [hr0]
    · intro hzero
      exact absurd (Finset.mem_univ rzero) hzero
  rw [hscalar]
  have hsum :
      (∑ r : Fin ell, t ^ (r : ℕ) * c r) =
        ∑ r : Fin ell, c r * t ^ (r : ℕ) := by
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hsum]
  simp only [sub_eq_add_neg]

/-- **Binary point/curve consistency row**. On the bit-expanded padded
scalar and curve-coefficient answers, the row is the selected basis coordinate of their field
evaluation defect. -/
theorem almssPointCurveRow_response_sum {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {ell k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K) (hell : 0 < ell)
    (t a : K) (c : Fin ell → K) (j : Fin k) :
    ∑ z : Fin (2 * (ell * k)),
        almssResponseRowBits b (almssPointCurveRow t) j z *
          almssResponseBits b
            (fun i => if i = 0 then
              (fun r => if (r : ℕ) = 0 then a else 0) else c) z =
      bits b (a - ∑ r : Fin ell, c r * t ^ (r : ℕ)) j := by
  rw [almssResponseRowBits_sum]
  change bits b (∑ i : Fin 2, ∑ r : Fin ell,
      almssPointCurveRow t i r *
        (if i = 0 then (if (r : ℕ) = 0 then a else 0) else c r)) j =
    bits b (a - ∑ r : Fin ell, c r * t ^ (r : ℕ)) j
  rw [almssPointCurveRow_sum hell]

/-- The two-block K-row comparing a padded scalar with a padded degree-`d` line table. -/
def almssPointLineRow {K : Type*} [Field K] {h m : ℕ} (t : K) :
    Fin 2 → Fin (ellPP h m) → K :=
  fun i r =>
    if i = 0 then
      (if (r : ℕ) = 0 then 1 else 0)
    else if (r : ℕ) < dParam h m then -(t ^ (r : ℕ)) else 0

/-- The nonzero part of a padded line table is exactly its original degree-`d` evaluation sum.
This is the finite padding reindex used by the point/line consistency row. -/
theorem almssPadLine_weighted_sum {K : Type*} [Field K] {h m : ℕ}
    (hh : 0 < h) (t : K) (v : Fin (dParam h m) → K) :
    ∑ r : Fin (ellPP h m),
        (if (r : ℕ) < dParam h m then t ^ (r : ℕ) else 0) *
          almssPadLine hh v r =
      ∑ j : Fin (dParam h m), t ^ (j : ℕ) * v j := by
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij
    (fun r hr => ⟨r.1, by simpa using hr⟩)
  · intro r hr
    exact Finset.mem_univ _
  · intro r₁ hr₁ r₂ hr₂ heq
    apply Fin.ext
    exact congrArg (fun x : Fin (dParam h m) => x.val) heq
  · intro j hj
    refine ⟨Fin.castLE (dParam_le_ellPP hh) j, ?_, ?_⟩
    · rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_univ _
      · exact j.isLt
    · apply Fin.ext
      rfl
  · intro r hr
    have hr_lt : (r : ℕ) < dParam h m := by simpa using hr
    let j : Fin (dParam h m) := ⟨r.1, hr_lt⟩
    have hj : Fin.castLE (dParam_le_ellPP hh) j = r := by
      apply Fin.ext
      rfl
    have hpad : almssPadLine hh v r = v j := by
      calc
        almssPadLine hh v r =
            almssPadLine hh v (Fin.castLE (dParam_le_ellPP hh) j) :=
          congrArg (almssPadLine hh v) hj.symm
        _ = v j := almssPadLine_apply hh v j
    calc
      t ^ (r : ℕ) * almssPadLine hh v r =
          t ^ (j : ℕ) * v j := by
            rw [hpad]
      _ = t ^ (↑(⟨r.1, hr_lt⟩ : Fin (dParam h m)) : ℕ) * v ⟨r.1, hr_lt⟩ := by
            rfl

/-- The field-level point/line row evaluates to the scalar minus the degree-`d` line polynomial.
-/
theorem almssPointLineRow_sum {K : Type*} [Field K] {h m : ℕ} (hh : 0 < h)
    (t a : K) (v : Fin (dParam h m) → K) :
    ∑ i : Fin 2, ∑ r : Fin (ellPP h m), almssPointLineRow t i r *
        (if i = 0 then (if (r : ℕ) = 0 then a else 0) else almssPadLine hh v r) =
      a - ∑ j : Fin (dParam h m), v j * t ^ (j : ℕ) := by
  rw [Fin.sum_univ_two]
  simp [almssPointLineRow]
  have hscalar :
      (∑ r : Fin (ellPP h m),
        if (r : ℕ) = 0 then (if (r : ℕ) = 0 then a else 0) else 0) = a := by
    let rzero : Fin (ellPP h m) := ⟨0, ellPP_pos hh⟩
    rw [Finset.sum_eq_single rzero]
    · simp [rzero]
    · intro r _ hr
      have hr0 : (r : ℕ) ≠ 0 := by
        intro hz
        apply hr
        apply Fin.ext
        exact hz
      simp [hr0]
    · intro hzero
      exact absurd (Finset.mem_univ rzero) hzero
  have hsum := almssPadLine_weighted_sum hh t v
  have hneg :
      (∑ r : Fin (ellPP h m),
        if (r : ℕ) < dParam h m then
          -(t ^ (r : ℕ) * almssPadLine hh v r) else 0) =
        - ∑ j : Fin (dParam h m), t ^ (j : ℕ) * v j := by
    calc
      (∑ r : Fin (ellPP h m),
          if (r : ℕ) < dParam h m then
            -(t ^ (r : ℕ) * almssPadLine hh v r) else 0) =
          ∑ r : Fin (ellPP h m),
            -((if (r : ℕ) < dParam h m then t ^ (r : ℕ) else 0) *
              almssPadLine hh v r) := by
                apply Finset.sum_congr rfl
                intro r _
                by_cases hr : (r : ℕ) < dParam h m <;> simp [hr]
      _ = - ∑ r : Fin (ellPP h m),
            ((if (r : ℕ) < dParam h m then t ^ (r : ℕ) else 0) *
              almssPadLine hh v r) := by
                rw [Finset.sum_neg_distrib]
      _ = - ∑ j : Fin (dParam h m), t ^ (j : ℕ) * v j := by
                rw [hsum]
  rw [hscalar, hneg]
  have hcomm :
      (∑ j : Fin (dParam h m), t ^ (j : ℕ) * v j) =
        ∑ j : Fin (dParam h m), v j * t ^ (j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hcomm]
  simp only [sub_eq_add_neg]

/-- **Binary point/line consistency row**. On the bit-expanded
padded scalar and line answers, the row is the selected basis coordinate of their restriction
defect. -/
theorem almssPointLineRow_response_sum {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (t a : K) (v : Fin (dParam h m) → K) (j : Fin k) :
    ∑ z : Fin (2 * (ellPP h m * k)),
        almssResponseRowBits b (almssPointLineRow t) j z *
          almssResponseBits b
            (fun i => if i = 0 then
              (fun r => if (r : ℕ) = 0 then a else 0) else almssPadLine hh v) z =
      bits b (a - ∑ r : Fin (dParam h m), v r * t ^ (r : ℕ)) j := by
  rw [almssResponseRowBits_sum]
  change bits b (∑ i : Fin 2, ∑ r : Fin (ellPP h m),
      almssPointLineRow t i r *
        (if i = 0 then (if (r : ℕ) = 0 then a else 0) else almssPadLine hh v r)) j =
    bits b (a - ∑ r : Fin (dParam h m), v r * t ^ (r : ℕ)) j
  rw [almssPointLineRow_sum hh]

/-- The two-block K-row comparing a padded line table with a curve table at the same parameter.
-/
def almssLineCurveRow {K : Type*} [Field K] {h m : ℕ} (t : K) :
    Fin 2 → Fin (ellPP h m) → K :=
  fun i r =>
    if i = 0 then
      (if (r : ℕ) < dParam h m then t ^ (r : ℕ) else 0)
    else -(t ^ (r : ℕ))

/-- The padded line/curve row is the difference of the two restriction evaluations. -/
theorem almssLineCurveRow_sum {K : Type*} [Field K] {h m : ℕ} (hh : 0 < h)
    (t : K) (v : Fin (dParam h m) → K) (c : Fin (ellPP h m) → K) :
    ∑ i : Fin 2, ∑ r : Fin (ellPP h m), almssLineCurveRow t i r *
        (if i = 0 then almssPadLine hh v r else c r) =
      ∑ j : Fin (dParam h m), v j * t ^ (j : ℕ) -
        ∑ r : Fin (ellPP h m), c r * t ^ (r : ℕ) := by
  rw [Fin.sum_univ_two]
  simp [almssLineCurveRow]
  have hsum := almssPadLine_weighted_sum hh t v
  have hline :
      (∑ r : Fin (ellPP h m),
        if (r : ℕ) < dParam h m then t ^ (r : ℕ) * almssPadLine hh v r else 0) =
        ∑ j : Fin (dParam h m), v j * t ^ (j : ℕ) := by
    calc
      (∑ r : Fin (ellPP h m),
          if (r : ℕ) < dParam h m then t ^ (r : ℕ) * almssPadLine hh v r else 0) =
          ∑ r : Fin (ellPP h m),
            (if (r : ℕ) < dParam h m then t ^ (r : ℕ) else 0) *
              almssPadLine hh v r := by
                apply Finset.sum_congr rfl
                intro r _
                by_cases hr : (r : ℕ) < dParam h m <;> simp [hr]
      _ = ∑ j : Fin (dParam h m), t ^ (j : ℕ) * v j := hsum
      _ = ∑ j : Fin (dParam h m), v j * t ^ (j : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [hline]
  have hcurve :
      (∑ x : Fin (ellPP h m), t ^ (x : ℕ) * c x) =
        ∑ x : Fin (ellPP h m), c x * t ^ (x : ℕ) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hcurve]
  simp only [sub_eq_add_neg]

/-- **Binary line/curve consistency row**. -/
theorem almssLineCurveRow_response_sum {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (t : K) (v : Fin (dParam h m) → K) (c : Fin (ellPP h m) → K) (j : Fin k) :
    ∑ z : Fin (2 * (ellPP h m * k)),
        almssResponseRowBits b (almssLineCurveRow t) j z *
          almssResponseBits b
            (fun i => if i = 0 then almssPadLine hh v else c) z =
      bits b (∑ r : Fin (dParam h m), v r * t ^ (r : ℕ) -
        ∑ r : Fin (ellPP h m), c r * t ^ (r : ℕ)) j := by
  rw [almssResponseRowBits_sum]
  change bits b (∑ i : Fin 2, ∑ r : Fin (ellPP h m),
      almssLineCurveRow t i r *
        (if i = 0 then almssPadLine hh v r else c r)) j =
    bits b (∑ r : Fin (dParam h m), v r * t ^ (r : ℕ) -
      ∑ r : Fin (ellPP h m), c r * t ^ (r : ℕ)) j
  rw [almssLineCurveRow_sum hh]

/-! The paper's corrected line/curve check uses the line at its base point (`0`) and the curve at
    an independently sampled parameter `u`.  This is separate from the same-parameter row above:
    the two parameters have different roles in the sampler. -/

/-- The two-block line/curve row for a line evaluated at its base point and a curve evaluated at
`u`. -/
def almssLineCurveAtZeroRow {K : Type*} [Field K] {h m : ℕ} (u : K) :
    Fin 2 → Fin (ellPP h m) → K :=
  fun i r =>
    if i = 0 then
      (if (r : ℕ) = 0 then 1 else 0)
    else -(u ^ (r : ℕ))

/-- The at-zero line/curve row is the line's zeroth coefficient minus the curve value at `u`. -/
theorem almssLineCurveAtZeroRow_sum {K : Type*} [Field K] {h m : ℕ} (hh : 0 < h)
    (u : K) (v : Fin (dParam h m) → K) (c : Fin (ellPP h m) → K) :
    ∑ i : Fin 2, ∑ r : Fin (ellPP h m), almssLineCurveAtZeroRow u i r *
        (if i = 0 then almssPadLine hh v r else c r) =
      v ⟨0, dParam_pos hh⟩ - ∑ r : Fin (ellPP h m), c r * u ^ (r : ℕ) := by
  rw [Fin.sum_univ_two]
  simp [almssLineCurveAtZeroRow]
  have hscalar :
      (∑ r : Fin (ellPP h m),
        if (r : ℕ) = 0 then almssPadLine hh v r else 0) =
        v ⟨0, dParam_pos hh⟩ := by
    let rzero : Fin (ellPP h m) := ⟨0, ellPP_pos hh⟩
    rw [Finset.sum_eq_single rzero]
    · have hpad := almssPadLine_apply hh v (⟨0, dParam_pos hh⟩ : Fin (dParam h m))
      have hzero : Fin.castLE (dParam_le_ellPP hh) (⟨0, dParam_pos hh⟩ : Fin (dParam h m)) =
          rzero := by
        apply Fin.ext
        rfl
      rw [ite_eq_left (by simp [rzero])]
      have hpad' : almssPadLine hh v rzero = v ⟨0, dParam_pos hh⟩ := by
        rw [← hzero]
        exact hpad
      simpa [rzero] using hpad'
    · intro r _ hr
      have hr0 : (r : ℕ) ≠ 0 := by
        intro hz
        apply hr
        apply Fin.ext
        exact hz
      simp [hr0]
    · intro hzero
      exact absurd (Finset.mem_univ rzero) hzero
  rw [hscalar]
  have hcurve :
      (∑ x : Fin (ellPP h m), u ^ (x : ℕ) * c x) =
        ∑ x : Fin (ellPP h m), c x * u ^ (x : ℕ) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hcurve]
  simp only [sub_eq_add_neg]

/-- The selected binary coordinate of the at-zero line/curve field row. -/
theorem almssLineCurveAtZeroRow_response_sum {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (u : K) (v : Fin (dParam h m) → K) (c : Fin (ellPP h m) → K) (j : Fin k) :
    ∑ z : Fin (2 * (ellPP h m * k)),
        almssResponseRowBits b (almssLineCurveAtZeroRow u) j z *
          almssResponseBits b
            (fun i => if i = 0 then almssPadLine hh v else c) z =
      bits b (v ⟨0, dParam_pos hh⟩ - ∑ r : Fin (ellPP h m), c r * u ^ (r : ℕ)) j := by
  rw [almssResponseRowBits_sum]
  change bits b (∑ i : Fin 2, ∑ r : Fin (ellPP h m),
      almssLineCurveAtZeroRow u i r *
        (if i = 0 then almssPadLine hh v r else c r)) j =
    bits b (v ⟨0, dParam_pos hh⟩ - ∑ r : Fin (ellPP h m), c r * u ^ (r : ℕ)) j
  rw [almssLineCurveAtZeroRow_sum hh]

end BinaryRows

/-! ## Allocating the finite verdict rows -/

/--
The square F₂ matrix used by the finite verdict.  `rho e` is the K-linear equation assigned to
the equation slot `e : Fin (q * ell)`; a zero `rho e` is an unused slot.  The matrix row indexed by
`(query, answer-coordinate, basis-coordinate)` is the binary expansion of the corresponding
equation slot `(query, answer-coordinate)`.  Thus all row entries are constructed from the
equation family, rather than being supplied as an arbitrary acceptance predicate.
-/
def almssConditionMatrix {K : Type*} [Field K] [Algebra (ZMod 2) K] {q ell k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (rho : Fin (q * ell) → Fin q → Fin ell → K) :
    Matrix (Fin (q * (ell * k))) (Fin (q * (ell * k))) (ZMod 2) :=
  fun i z =>
    let blockBit := finProdFinEquiv.symm i
    let answerBit := finProdFinEquiv.symm blockBit.2
    almssResponseRowBits b
      (rho (finProdFinEquiv (blockBit.1, answerBit.1)))
      answerBit.2 z

/-- The row of `almssConditionMatrix` at one explicit response coordinate. -/
theorem almssConditionMatrix_mulVec_at {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {q ell k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (rho : Fin (q * ell) → Fin q → Fin ell → K)
    (value : Fin q → Fin ell → K) (i : Fin q) (t : Fin ell) (j : Fin k) :
    (almssConditionMatrix b rho).mulVec (almssResponseBits b value)
        (finProdFinEquiv (i, finProdFinEquiv (t, j))) =
      bits b (∑ a : Fin q, ∑ s : Fin ell,
        rho (finProdFinEquiv (i, t)) a s * value a s) j := by
  simp only [Matrix.mulVec, dotProduct, almssConditionMatrix,
    Equiv.symm_apply_apply]
  rw [almssResponseRowBits_sum]

/--
The finite matrix is exactly the simultaneous binary form of the K-equation family.  This is the
row-allocation step needed by Definition 5.1: unused `(query, answer-coordinate)` slots are
represented by zero rows, while every selected basis coordinate is retained.
-/
theorem almssConditionMatrix_sat_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {q ell k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (rho : Fin (q * ell) → Fin q → Fin ell → K)
    (value : Fin q → Fin ell → K) :
    (LinearConditions.mk (almssConditionMatrix b rho)).Sat (almssResponseBits b value) ↔
      ∀ e : Fin (q * ell), ∀ j : Fin k,
        bits b (∑ a : Fin q, ∑ s : Fin ell,
          rho e a s * value a s) j = 0 := by
  constructor
  · intro h e j
    let et := finProdFinEquiv.symm e
    have hrow := congrFun h (finProdFinEquiv (et.1, finProdFinEquiv (et.2, j)))
    have hmul := almssConditionMatrix_mulVec_at b rho value et.1 et.2 j
    rw [hmul] at hrow
    have he : finProdFinEquiv (et.1, et.2) = e :=
      finProdFinEquiv.apply_symm_apply e
    rw [he] at hrow
    exact hrow
  · intro h
    rw [LinearConditions.Sat]
    funext z
    let zj := finProdFinEquiv.symm z
    let zt := finProdFinEquiv.symm zj.2
    have hmul := almssConditionMatrix_mulVec_at b rho value zj.1 zt.1 zt.2
    have hzt : finProdFinEquiv (zt.1, zt.2) = zj.2 :=
      finProdFinEquiv.apply_symm_apply zj.2
    have hz : finProdFinEquiv (zj.1, finProdFinEquiv (zt.1, zt.2)) = z := by
      rw [hzt]
      exact finProdFinEquiv.apply_symm_apply z
    rw [← hz, hmul]
    exact h (finProdFinEquiv (zj.1, zt.1)) zt.2

/-- A general binary row matrix, for the one F₂-linear (not K-linear) Rule-Zero check.
`almssConditionMatrix` is its K-linear specialization; this form keeps the binary row itself
explicit so an F₂-linear map on a field answer can be placed beside the K-linear rows. -/
def almssBinaryConditionMatrix {q ell k : ℕ}
    (rho : Fin (q * ell) → Fin k → Fin (q * (ell * k)) → ZMod 2) :
    Matrix (Fin (q * (ell * k))) (Fin (q * (ell * k))) (ZMod 2) :=
  fun i z =>
    let blockBit := finProdFinEquiv.symm i
    let answerBit := finProdFinEquiv.symm blockBit.2
    rho (finProdFinEquiv (blockBit.1, answerBit.1)) answerBit.2 z

/-- The binary row-matrix analogue of `almssConditionMatrix_sat_iff`.  This is the matrix
statement needed when one equation family contains both K-linear rows and the F₂-linear
Rule-Zero row. -/
theorem almssBinaryConditionMatrix_sat_iff {q ell k : ℕ}
    (rho : Fin (q * ell) → Fin k → Fin (q * (ell * k)) → ZMod 2)
    (value : Fin (q * (ell * k)) → ZMod 2) :
    (LinearConditions.mk (almssBinaryConditionMatrix rho)).Sat value ↔
      ∀ e : Fin (q * ell), ∀ j : Fin k,
        ∑ z : Fin (q * (ell * k)), rho e j z * value z = 0 := by
  constructor
  · intro h e j
    let et := finProdFinEquiv.symm e
    have hrow := congrFun h
      (finProdFinEquiv (et.1, finProdFinEquiv (et.2, j)))
    have hmul :
        (almssBinaryConditionMatrix rho).mulVec value
            (finProdFinEquiv (et.1, finProdFinEquiv (et.2, j))) =
          ∑ z : Fin (q * (ell * k)), rho e j z * value z := by
      simp only [Matrix.mulVec, dotProduct, almssBinaryConditionMatrix,
        Equiv.symm_apply_apply]
      rw [show finProdFinEquiv (et.1, et.2) = e by
        exact finProdFinEquiv.apply_symm_apply e]
    rw [hmul] at hrow
    exact hrow
  · intro h
    rw [LinearConditions.Sat]
    funext z
    let zj := finProdFinEquiv.symm z
    let zt := finProdFinEquiv.symm zj.2
    have hmul :
        (almssBinaryConditionMatrix rho).mulVec value
            (finProdFinEquiv (zj.1, finProdFinEquiv (zt.1, zt.2))) =
          ∑ y : Fin (q * (ell * k)),
            rho (finProdFinEquiv (zj.1, zt.1)) zt.2 y * value y := by
      simp only [Matrix.mulVec, dotProduct, almssBinaryConditionMatrix,
        Equiv.symm_apply_apply]
    have hzt : finProdFinEquiv (zt.1, zt.2) = zj.2 :=
      finProdFinEquiv.apply_symm_apply zj.2
    have hz : finProdFinEquiv (zj.1, finProdFinEquiv (zt.1, zt.2)) = z := by
      rw [hzt]
      exact finProdFinEquiv.apply_symm_apply z
    rw [← hz, hmul]
    exact h (finProdFinEquiv (zj.1, zt.1)) zt.2

/-- The three finite proof-oracle address domains queried: a point of `g`,
a line, or a degree-`w` curve. -/
abbrev AlmssProofAddress (K : Type*) [Field K] (h m : ℕ) :=
  (Fin (mPrime m + 1) → K) ⊕ (AlmssLine K m ⊕ AlmssCurve K h m)

/-- The addresses of the `p+3` calls before the input/proof domains are reindexed as `Fin n` and
`Fin N`: one tail point per input oracle, then the point, line, and curve proof addresses. -/
abbrev AlmssQueryAddresses (K : Type*) [Field K] (p h m : ℕ) :=
  (Fin p → Fin m → K) ×
    ((Fin (mPrime m + 1) → K) × (AlmssLine K m × AlmssCurve K h m))

/-- The query tuple obtained from one recycled condition-test seed, one interpolating curve, an
independent curve parameter, and a nonzero line parameter. Its input tails are the common ambient
prefix; its point answer is the line value at the nonzero line parameter. -/
def almssBatchQueryAddresses {K : Type*} [Field K] {p h m : ℕ}
    (r : AlmssBatchRandomness K m) (curve : AlmssCurve K h m)
    (line : AlmssLine K m) (u : K) (s : Kˣ) : AlmssQueryAddresses K p h m :=
  (fun _ => almssBatchPrefix (K := K) (m := m) (n := m) r (by
      simp only [mPrime]
      omega), (fun j => curveEval curve u j + (s : K) * line.2 j, (line, curve)))

/-- The three proof calls of the proof of Lemma 5.6, in their paper order. -/
def almssThreeProofQueries {p h m : ℕ} (A : AlmssQueryAddresses K p h m) :
    Fin 3 → AlmssProofAddress K h m :=
  ![Sum.inl A.2.1, Sum.inr (Sum.inl A.2.2.1), Sum.inr (Sum.inr A.2.2.2)]

/-- **The exact `p+3` query pattern of the proof of Lemma 5.6.** The first `p` slots query the input
encodings; the final three query `g'(α)`, `(g|lines)'(l)`, and `g|curves(C)`. -/
def almssQueryAddress {p h m : ℕ} (A : AlmssQueryAddresses K p h m) :
    Fin (p + 3) → (Fin p × (Fin m → K)) ⊕ AlmssProofAddress K h m :=
  fun s =>
    match finSumFinEquiv.symm s with
    | .inl i => .inl (i, A.1 i)
    | .inr j => .inr (almssThreeProofQueries A j)

@[simp]
theorem almssQueryAddress_input {p h m : ℕ} (A : AlmssQueryAddresses K p h m) (i : Fin p) :
    almssQueryAddress A (finSumFinEquiv (Sum.inl i)) = Sum.inl (i, A.1 i) := by
  simp [almssQueryAddress]

@[simp]
theorem almssQueryAddress_proof {p h m : ℕ} (A : AlmssQueryAddresses K p h m) (j : Fin 3) :
    almssQueryAddress A (finSumFinEquiv (Sum.inr j)) =
      Sum.inr (almssThreeProofQueries A j) := by
  simp [almssQueryAddress]

/-! ### Finite address reindexing for Definition 5.1 -/

/-- The canonical finite reindex of an input tail used by the concrete `query` field. -/
noncomputable def almssInputAddressEquiv {K : Type*} [Fintype K] (m : ℕ) :
    (Fin m → K) ≃ Fin (Fintype.card (Fin m → K)) :=
  Fintype.equivFin _

/-- The canonical finite reindex of a bounded proof-oracle address.  Bounded coefficient tables
make this domain finite, so no unbounded-polynomial address is hidden in `N`. -/
noncomputable def almssProofAddressEquiv {K : Type*} [Field K] [Fintype K] (h m : ℕ) :
    AlmssProofAddress K h m ≃ Fin (Fintype.card (AlmssProofAddress K h m)) :=
  Fintype.equivFin _

/-- The finite `query` map obtained from the paper's `p+3` query tuple.  The two address
    equivalences only change representations: the input/proof summand and the query slot remain
    exactly those of `almssQueryAddress`. -/
noncomputable def almssFiniteQuery {K : Type*} [Field K] [Fintype K] {p h m : ℕ}
    (A : AlmssQueryAddresses K p h m) :
    Fin (p + 3) →
      OracleIdx p (Fintype.card (Fin m → K))
        (Fintype.card (AlmssProofAddress K h m)) :=
  fun s =>
    match finSumFinEquiv.symm s with
    | .inl i =>
        Sum.inl (i, almssInputAddressEquiv (K := K) m (A.1 i))
    | .inr j =>
        Sum.inr (almssProofAddressEquiv (K := K) h m (almssThreeProofQueries A j))

@[simp]
theorem almssFiniteQuery_input {K : Type*} [Field K] [Fintype K] {p h m : ℕ}
    (A : AlmssQueryAddresses K p h m) (i : Fin p) :
    almssFiniteQuery A (finSumFinEquiv (Sum.inl i)) =
      Sum.inl (i, almssInputAddressEquiv (K := K) m (A.1 i)) := by
  simp [almssFiniteQuery]

@[simp]
theorem almssFiniteQuery_proof {K : Type*} [Field K] [Fintype K] {p h m : ℕ}
    (A : AlmssQueryAddresses K p h m) (j : Fin 3) :
    almssFiniteQuery A (finSumFinEquiv (Sum.inr j)) =
      Sum.inr (almssProofAddressEquiv (K := K) h m (almssThreeProofQueries A j)) := by
  simp [almssFiniteQuery]

/-! ### The concrete input table `E` -/

/-- Complete the input word on the interpolation grid, using zero off the designated input
    addresses.  This is the finite-grid version of the paper's `f_i` table before interpolation. -/
def almssInputGridWord {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell m : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H)) (x : Fin ell → ZMod 2) :
    (Fin m → H) → K :=
  Function.extend (⇑E) (fun i => algebraMap (ZMod 2) K (x i)) (fun _ => 0)

/-- The honest input polynomial evaluated at an ambient point of `K^m`. -/
def almssInputLDE {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell m : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H)) (x : Fin ell → ZMod 2) :
    (Fin m → K) → K :=
  fun z => MvPolynomial.eval z (DHK.ReedMuller.LDE.gridInterpolation H
    (almssInputGridWord H E x))

/-- The completed input grid word is additive, including at the zero-filled grid points. -/
theorem almssInputGridWord_add {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell m : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H))
    (x y : Fin ell → ZMod 2) :
    almssInputGridWord H E (x + y) =
      almssInputGridWord H E x + almssInputGridWord H E y := by
  funext z
  by_cases hz : ∃ i, E i = z
  · obtain ⟨i, rfl⟩ := hz
    simp [almssInputGridWord, Pi.add_apply, E.injective.extend_apply, map_add,
      Algebra.smul_def]
  · simp [almssInputGridWord, Pi.add_apply, Function.extend_apply' _ _ _ hz]

/-- The completed input grid word is `F₂`-linear after scalar extension to `K`. -/
theorem almssInputGridWord_smul {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell m : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H))
    (a : ZMod 2) (x : Fin ell → ZMod 2) :
    almssInputGridWord H E (a • x) =
      algebraMap (ZMod 2) K a • almssInputGridWord H E x := by
  funext z
  by_cases hz : ∃ i, E i = z
  · obtain ⟨i, rfl⟩ := hz
    simp [almssInputGridWord, Pi.smul_apply, E.injective.extend_apply,
      Algebra.smul_def]
  · simp [almssInputGridWord, Pi.smul_apply, Function.extend_apply' _ _ _ hz,
      Algebra.smul_def]

/-- Grid interpolation commutes with addition of the completed input tables. -/
theorem almssGridInterpolation_add {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} (H : Finset K) (f g : (Fin m → H) → K) :
    DHK.ReedMuller.LDE.gridInterpolation H (f + g) =
      DHK.ReedMuller.LDE.gridInterpolation H f +
        DHK.ReedMuller.LDE.gridInterpolation H g := by
  unfold DHK.ReedMuller.LDE.gridInterpolation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  simp [Pi.add_apply, add_mul]

/-- Grid interpolation commutes with scalar multiplication over `K`. -/
theorem almssGridInterpolation_smul {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} (H : Finset K) (a : K) (f : (Fin m → H) → K) :
    DHK.ReedMuller.LDE.gridInterpolation H (a • f) =
      a • DHK.ReedMuller.LDE.gridInterpolation H f := by
  unfold DHK.ReedMuller.LDE.gridInterpolation
  calc
    (∑ x : Fin m → H, MvPolynomial.C ((a • f) x) *
        DHK.ReedMuller.LDE.gridPointIndicator H x) =
        ∑ x : Fin m → H, a •
          (MvPolynomial.C (f x) * DHK.ReedMuller.LDE.gridPointIndicator H x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Algebra.smul_def]
    _ = a • ∑ x : Fin m → H,
        MvPolynomial.C (f x) * DHK.ReedMuller.LDE.gridPointIndicator H x := by
      rw [Finset.smul_sum]

/-- The honest input polynomial is additive. -/
theorem almssInputLDE_add {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell m : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H))
    (x y : Fin ell → ZMod 2) (z : Fin m → K) :
    almssInputLDE H E (x + y) z =
      almssInputLDE H E x z + almssInputLDE H E y z := by
  unfold almssInputLDE
  rw [almssInputGridWord_add, almssGridInterpolation_add]
  simp [map_add]

/-- The honest input polynomial is `F₂`-linear after scalar extension to `K`. -/
theorem almssInputLDE_smul {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell m : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H))
    (a : ZMod 2) (x : Fin ell → ZMod 2) (z : Fin m → K) :
    almssInputLDE H E (a • x) z =
      algebraMap (ZMod 2) K a • almssInputLDE H E x z := by
  unfold almssInputLDE
  rw [almssInputGridWord_smul, almssGridInterpolation_smul]
  simp [Algebra.smul_def]

/-- Interpolation recovers the encoded input symbol at every designated grid point. -/
theorem almssInputLDE_eval_grid {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell m : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H))
    (x : Fin ell → ZMod 2) (i : Fin ell) :
    almssInputLDE H E x (DHK.ReedMuller.LDE.GridPoint.val (E i)) =
      algebraMap (ZMod 2) K (x i) := by
  unfold almssInputLDE
  rw [DHK.ReedMuller.LDE.eval_gridInterpolation]
  exact E.injective.extend_apply
    (fun i => algebraMap (ZMod 2) K (x i)) (fun _ => 0) i

/-- Read the padded, basis-expanded answer associated with one honest input value. -/
def almssInputAnswerBits {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell h m k : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H))
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (x : Fin ell → ZMod 2) (z : Fin m → K) :
    Fin (ellPP h m * k) → ZMod 2 :=
  fun q =>
    let qt := finProdFinEquiv.symm q
    bits b (almssPadScalar (m := m) (h := h) (almssInputLDE H E x z) qt.1) qt.2

/-- The concrete binary input encoding `E : F₂^ell → (F₂^ell'' )^(K^m)` from the proof of Lemma 5.6.
-/
def almssInputEncoding {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell h m k : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H))
    (b : Module.Basis (Fin k) (ZMod 2) K) :
    (Fin ell → ZMod 2) →ₗ[ZMod 2]
      (Fin (Fintype.card (Fin m → K)) → Sym (ZMod 2) (ellPP h m * k)) where
  toFun x q := almssInputAnswerBits H E b x
    ((almssInputAddressEquiv (K := K) m).symm q)
  map_add' x y := by
    funext q qcoord
    let qt := finProdFinEquiv.symm qcoord
    change bits b
      (almssPadScalar (m := m) (h := h)
        (almssInputLDE H E (x + y)
          ((almssInputAddressEquiv (K := K) m).symm q)) qt.1) qt.2 =
      (bits b
        (almssPadScalar (m := m) (h := h)
          (almssInputLDE H E x
            ((almssInputAddressEquiv (K := K) m).symm q)) qt.1) qt.2) +
      (bits b
        (almssPadScalar (m := m) (h := h)
          (almssInputLDE H E y
            ((almssInputAddressEquiv (K := K) m).symm q)) qt.1) qt.2)
    rw [almssInputLDE_add]
    have hpad :
        almssPadScalar (m := m) (h := h)
            (almssInputLDE H E x ((almssInputAddressEquiv (K := K) m).symm q) +
              almssInputLDE H E y ((almssInputAddressEquiv (K := K) m).symm q)) =
          almssPadScalar (m := m) (h := h)
              (almssInputLDE H E x ((almssInputAddressEquiv (K := K) m).symm q)) +
            almssPadScalar (m := m) (h := h)
              (almssInputLDE H E y ((almssInputAddressEquiv (K := K) m).symm q)) := by
      funext j
      by_cases hj : (j : ℕ) = 0 <;> simp [almssPadScalar, hj]
    rw [congrFun hpad qt.1]
    let zq : Fin m → K :=
      (almssInputAddressEquiv (K := K) m).symm q
    have hbits := congrFun ((bitsₗ b).map_add
      (almssPadScalar (m := m) (h := h) (almssInputLDE H E x zq) qt.1)
      (almssPadScalar (m := m) (h := h) (almssInputLDE H E y zq) qt.1)) qt.2
    simpa [bitsₗ_apply, Pi.add_apply] using hbits
  map_smul' a x := by
    funext q qcoord
    let qt := finProdFinEquiv.symm qcoord
    change bits b
      (almssPadScalar (m := m) (h := h)
        (almssInputLDE H E (a • x)
          ((almssInputAddressEquiv (K := K) m).symm q)) qt.1) qt.2 =
      a • (bits b
        (almssPadScalar (m := m) (h := h)
          (almssInputLDE H E x
            ((almssInputAddressEquiv (K := K) m).symm q)) qt.1) qt.2)
    rw [almssInputLDE_smul]
    have hpad :
        almssPadScalar (m := m) (h := h)
            (algebraMap (ZMod 2) K a •
              almssInputLDE H E x ((almssInputAddressEquiv (K := K) m).symm q)) =
          algebraMap (ZMod 2) K a •
            almssPadScalar (m := m) (h := h)
              (almssInputLDE H E x ((almssInputAddressEquiv (K := K) m).symm q)) := by
      funext j
      simp [almssPadScalar, Pi.smul_apply, Algebra.smul_def]
    rw [congrFun hpad qt.1]
    let zq : Fin m → K :=
      (almssInputAddressEquiv (K := K) m).symm q
    have hbits := congrFun ((bitsₗ b).map_smul a
      (almssPadScalar (m := m) (h := h) (almssInputLDE H E x zq) qt.1)) qt.2
    simpa [bitsₗ_apply, Pi.smul_apply, Algebra.smul_def] using hbits

/-- At a designated input address, the first padded field coordinate recovers the corresponding
    input symbol after the chosen basis expansion. -/
theorem almssInputEncoding_grid_value {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {ell h m k : ℕ}
    (H : Finset K) (E : Fin ell ↪ (Fin m → H))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (x : Fin ell → ZMod 2) (i : Fin ell) (j : Fin k) :
    (almssInputEncoding H E b x
      (almssInputAddressEquiv (K := K) m
        (DHK.ReedMuller.LDE.GridPoint.val (E i))))
      (finProdFinEquiv (⟨0, ellPP_pos hh⟩, j)) =
      bits b (algebraMap (ZMod 2) K (x i)) j := by
  simp [almssInputEncoding, almssInputAnswerBits, almssInputLDE_eval_grid,
    almssPadScalar]

/-! ### The encoder's minimum distance -/

/-- The completed-grid input encoding has relative distance at least `1 / 2` when the field is
large enough for the total degree of its interpolation polynomials.  This is the paper's first
minimum-distance step: two distinct messages give distinct interpolants, Schwartz--Zippel bounds
their agreement set, and the first coordinate of the padded field answer witnesses every field
disagreement in the binary expansion. -/
theorem almssInputEncoding_hammingDistance_ge_half
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K]
    {ell h m k : ℕ}
    (H : Finset K) (hH : H.card = h)
    (E : Fin ell ↪ (Fin m → H))
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h)
    (hfield : 2 * (m * (h - 1)) ≤ Fintype.card K)
    (x y : Fin ell → ZMod 2) (hxy : x ≠ y) :
    (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        (almssInputEncoding (h := h) (m := m) H E b x)
        (almssInputEncoding (h := h) (m := m) H E b y) : ℝ) := by
  have bits_injective : ∀ {a c : K}, bits b a = bits b c → a = c := by
    intro a c hab
    apply b.repr.injective
    ext i
    exact congrFun hab i
  have block_disagreement : ∀ z : Fin m → K,
      almssInputLDE H E x z ≠ almssInputLDE H E y z →
        almssInputEncoding (h := h) (m := m) H E b x
            (almssInputAddressEquiv (K := K) m z) ≠
          almssInputEncoding (h := h) (m := m) H E b y
            (almssInputAddressEquiv (K := K) m z) := by
    intro z hz heq
    let j₀ : Fin (ellPP h m) := ⟨0, ellPP_pos hh⟩
    have hbits : bits b (almssInputLDE H E x z) =
        bits b (almssInputLDE H E y z) := by
      funext j
      have hbitsj := congrFun heq (finProdFinEquiv (j₀, j))
      simpa [almssInputEncoding, almssInputAnswerBits, j₀,
        almssInputAddressEquiv, almssInputLDE, almssPadScalar] using hbitsj
    exact hz (bits_injective hbits)
  have block_iff : ∀ z : Fin m → K,
      (almssInputEncoding (h := h) (m := m) H E b x
          (almssInputAddressEquiv (K := K) m z) ≠
        almssInputEncoding (h := h) (m := m) H E b y
          (almssInputAddressEquiv (K := K) m z)) ↔
        almssInputLDE H E x z ≠ almssInputLDE H E y z := by
    intro z
    constructor
    · intro hblock hfieldeq
      apply hblock
      funext q
      simp [almssInputEncoding, almssInputAnswerBits,
        almssInputAddressEquiv, hfieldeq]
    · exact block_disagreement z
  have hdiff : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  let Px : MvPolynomial (Fin m) K :=
    DHK.ReedMuller.LDE.gridInterpolation H (almssInputGridWord H E x)
  let Py : MvPolynomial (Fin m) K :=
    DHK.ReedMuller.LDE.gridInterpolation H (almssInputGridWord H E y)
  have hne : Px ≠ Py := by
    intro hpq
    obtain ⟨i, hi⟩ := hdiff
    have he := congrArg
      (fun P : MvPolynomial (Fin m) K =>
        MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) P) hpq
    have hxi := almssInputLDE_eval_grid H E x i
    have hyi := almssInputLDE_eval_grid H E y i
    have hxi' : MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Px =
        algebraMap (ZMod 2) K (x i) := by
      simpa [Px, almssInputLDE] using hxi
    have hyi' : MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Py =
        algebraMap (ZMod 2) K (y i) := by
      simpa [Py, almssInputLDE] using hyi
    have hxyi : algebraMap (ZMod 2) K (x i) =
        algebraMap (ZMod 2) K (y i) := by
      rw [← hxi', ← hyi']
      exact he
    exact hi ((FaithfulSMul.algebraMap_injective (R := ZMod 2) (A := K)) hxyi)
  have hPdeg : Px.totalDegree ≤ m * (h - 1) := by
    have hp := DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H
      (almssInputGridWord H E x)
    simpa [Px, hH] using hp
  have hQdeg : Py.totalDegree ≤ m * (h - 1) := by
    have hp := DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H
      (almssInputGridWord H E y)
    simpa [Py, hH] using hp
  have hagree := Codes.ReedMuller.distance_eventProb_le
    (K := K) (P := Px) (Q := Py) hne hPdeg hQdeg
  have hcardKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by positivity
  have hfieldR :
      (2 : ℝ) * ((m * (h - 1) : ℕ) : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast hfield
  have hhalf :
      ((m * (h - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hcardKpos]
    nlinarith [hfieldR]
  have hagree' :
      Probability.eventProb (fun z : Fin m → K => MvPolynomial.eval z Px =
        MvPolynomial.eval z Py) ≤ (1 / 2 : ℝ) :=
    hagree.trans hhalf
  have hcomp := Probability.eventProb_not_eq_one_sub
    (fun z : Fin m → K => MvPolynomial.eval z Px = MvPolynomial.eval z Py)
  have hdis :
      (1 / 2 : ℝ) ≤ Probability.eventProb
        (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py) := by
    calc
      (1 / 2 : ℝ) ≤ 1 - Probability.eventProb
          (fun z : Fin m → K => MvPolynomial.eval z Px = MvPolynomial.eval z Py) := by
        linarith
      _ = Probability.eventProb
          (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py) := by
        exact hcomp.symm
  have hdiscount :
      (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
        ((@Finset.filter (Fin m → K)
          (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py)
          (Classical.decPred _) Finset.univ).card : ℝ) := by
    have hprob :
        (1 / 2 : ℝ) ≤
          ((@Finset.filter (Fin m → K)
            (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py)
            (Classical.decPred _) Finset.univ).card : ℝ) /
            (Fintype.card (Fin m → K) : ℝ) := by
      calc
        (1 / 2 : ℝ) ≤ Probability.eventProb
            (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py) := hdis
        _ = ((@Finset.filter (Fin m → K)
            (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py)
            (Classical.decPred _) Finset.univ).card : ℝ) /
            (Fintype.card (Fin m → K) : ℝ) := by
          exact Probability.eventProb_eq_filter_card_div
            (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py)
    exact (le_div_iff₀ (by positivity : (0 : ℝ) <
      (Fintype.card (Fin m → K) : ℝ))).mp hprob
  have hcardeq :
      ((Finset.univ.filter (fun q : Fin (Fintype.card (Fin m → K)) =>
          (almssInputEncoding (h := h) (m := m) H E b x) q ≠
            (almssInputEncoding (h := h) (m := m) H E b y) q)).card : ℝ) =
        ((@Finset.filter (Fin m → K)
          (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py)
          (Classical.decPred _) Finset.univ).card : ℝ) := by
    let e := almssInputAddressEquiv (K := K) m
    have hfilter :
        (Finset.univ.filter (fun q : Fin (Fintype.card (Fin m → K)) =>
          (almssInputEncoding (h := h) (m := m) H E b x) q ≠
            (almssInputEncoding (h := h) (m := m) H E b y) q)) =
        (@Finset.filter (Fin (Fintype.card (Fin m → K)))
          (fun q : Fin (Fintype.card (Fin m → K)) =>
            ¬ MvPolynomial.eval (e.symm q) Px = MvPolynomial.eval (e.symm q) Py)
          (Classical.decPred _) Finset.univ) := by
      ext q
      have hz := block_iff (e.symm q)
      simpa [e, Px, Py, almssInputLDE] using hz
    rw [hfilter]
    have hcard :
        (@Finset.filter (Fin (Fintype.card (Fin m → K)))
          (fun q : Fin (Fintype.card (Fin m → K)) =>
            ¬ MvPolynomial.eval (e.symm q) Px = MvPolynomial.eval (e.symm q) Py)
          (Classical.decPred _) Finset.univ).card =
        (@Finset.filter (Fin m → K)
          (fun z : Fin m → K => ¬ MvPolynomial.eval z Px = MvPolynomial.eval z Py)
          (Classical.decPred _) Finset.univ).card := by
      refine Finset.card_equiv e.symm ?_
      intro q
      simp
    exact_mod_cast hcard
  rw [PCP.RobustLTC.hammingDistance]
  rw [hcardeq]
  exact hdiscount

/-! ## The oracles and the seven conditions -/

/-- **The oracles the verdict function has access to**: `g`, `g|lines`,
`g|curves`, and the `p` encodings `f₁,…,f_p`.

The paper describes `g'` and `(g|lines)'` as `g` and `g|lines` with their ranges padded
into `K^{ℓ''}`; the padding is bookkeeping and is elided here, so `g` returns a single `K` value,
`glines` returns `K^d`, and `gcurves` returns `K^{ℓ''}`. The paper's "verifies that
`g'(α)` is actually in `K`" is exactly the padding check that this elision drops; it reappears as
`AlmssChecks.padding_ok`. -/
structure AlmssOracles (K : Type*) [Field K] (p h m : ℕ) where
  /-- `g : K^{m'+1} → K`, the merged polynomial. -/
  g : (Fin (mPrime m + 1) → K) → K
  /-- `g|lines : K^{2(m'+1)} → K^d`, the restriction of `g` to lines. -/
  glines : AlmssLine K m → (Fin (dParam h m) → K)
  /-- `g|curves : 𝒞 → K^{ℓ''}`, the restriction of `g` to the degree-`w` curves. -/
  gcurves : AlmssCurve K h m → (Fin (ellPP h m) → K)
  /-- The `p` input encodings `f_i : K^m → K`. -/
  fs : Fin p → (Fin m → K) → K
  /-- The padding indicator of the proof of Lemma 5.6: whether the answers really are `K`-values
  padded with zeroes. -/
  padding_ok : Prop

/-! ### The honest oracle witness -/

/-- The concrete honest oracle tuple obtained from the merged polynomial and the `p` input LDEs.

The line and curve tables are coefficient tables of the restrictions of the merged
polynomial; their finite answer lengths are justified by the strict degree bound proved above.
The input oracle at index `i` uses the `i`-th `ell`-symbol block of the flattened input word. -/
def almssHonestOracles {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) :
    AlmssOracles K p h m :=
  { g := fun z =>
      MvPolynomial.eval z
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag)
    glines := fun l r =>
      (restrictToLine (⟨l.1, l.2⟩ : Line K (mPrime m + 1))
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag)).coeff r
    gcurves := fun C r =>
      (almssCurveRestriction C
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag)).coeff r
    fs := fun i z =>
      almssInputLDE H Eorig (fun j => x (finProdFinEquiv (i, j))) z
    padding_ok := True }

/-- The honest witness satisfies condition (1) of Lemma 5.6: its merged polynomial has the
paper degree bound, and both stored restriction tables evaluate back to the merged polynomial. -/
theorem almssHonestOracles_conditionOne {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (hh : 0 < h) :
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
    IsPolyWithBounds O.g (dParam h m) (fun _ => dParam h m) ∧
      (∀ l t, ∑ r : Fin (dParam h m), O.glines l r * t ^ (r : ℕ) =
        O.g (lineEval l t)) ∧
      (∀ C t, ∑ r : Fin (ellPP h m), O.gcurves C r * t ^ (r : ℕ) =
        O.g (curveEval C t)) := by
  dsimp
  let P := almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
  have hP : P.totalDegree < dParam h m := by
    exact almssHonestMergedPolynomial_totalDegree_lt_dParam H enum blockTag Eorig Eaux
      hzero hone hq L x y levelTag hh
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨P, Nat.le_of_lt hP, ?_, ?_⟩
    · intro j
      exact (MvPolynomial.degreeOf_le_totalDegree P j).trans (Nat.le_of_lt hP)
    · intro z
      rfl
  · intro l t
    exact almssLineRestriction_coeff_eval P hP l t
  · intro C t
    exact almssCurveRestriction_coeff_eval C P hP hh t

/-- Read the three proof-oracle tables as the common `K^{ℓ''}` answer alphabet of
the proof of Lemma 5.6, applying exactly the scalar and line zero-padding described there. -/
def almssProofAnswer {p h m : ℕ} (hh : 0 < h) (O : AlmssOracles K p h m) :
    AlmssProofAddress K h m → (Fin (ellPP h m) → K)
  | .inl x => almssPadScalar (O.g x)
  | .inr (.inl l) => almssPadLine hh (O.glines l)
  | .inr (.inr C) => O.gcurves C

/-! ### The honest first-variable degree -/

/-- The honest witness satisfies the first-variable part of condition (2): the fresh merge
coordinate has degree at most the number of interpolated levels minus one. -/
theorem almssHonestOracles_firstVarDegree {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (hh : 0 < h) :
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
    IsPolyWithBounds O.g (dParam h m)
      (fun j => if j = 0 then mPrime m + 1 else dParam h m) := by
  dsimp
  let P := almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
  have hPtot : P.totalDegree ≤ dParam h m := by
    exact Nat.le_of_lt (almssHonestMergedPolynomial_totalDegree_lt_dParam H enum
      blockTag Eorig Eaux hzero hone hq L x y levelTag hh)
  have hPfirst : P.degreeOf 0 ≤ mPrime m + 1 := by
    change (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).degreeOf 0 ≤
      mPrime m + 1
    unfold almssHonestMergedPolynomial
    simpa using almssMergedPolynomial_degreeOf_zero_le levelTag
      (fun n => almssPolynomialLevel H enum blockTag Eorig Eaux hzero hone hq L x y (n : ℕ))
  refine ⟨P, hPtot, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      simpa using hPfirst
    · simpa [hj] using (MvPolynomial.degreeOf_le_totalDegree P j).trans hPtot
  · intro z
    rfl

/-! ### Evaluation of the honest sum-check ladder -/

/-- Evaluation intertwines the function-level and polynomial-level recursive sum-check pairs.
This is the direct finite reindex needed to identify the concrete honest oracle levels with the
`RuleSequence` constructed from Rule Zero. -/
theorem ruleSequencePair_eval {h m : ℕ} {K : Type*} [Field K]
    (ζ : Fin h → K) (p0 p1 : MvPolynomial (Fin (mPrime m)) K) (n : ℕ) :
    ∀ u : Fin (mPrime m) → K,
      (ruleSequencePair ζ (fun u => MvPolynomial.eval u p0)
          (fun u => MvPolynomial.eval u p1) n).1 u =
          MvPolynomial.eval u (ruleSequencePolynomialPair ζ p0 p1 n).1 ∧
      (ruleSequencePair ζ (fun u => MvPolynomial.eval u p0)
          (fun u => MvPolynomial.eval u p1) n).2 u =
          MvPolynomial.eval u (ruleSequencePolynomialPair ζ p0 p1 n).2 := by
  induction n with
  | zero =>
      intro u
      constructor <;> rfl
  | succ n ih =>
      intro u
      rw [show n + 1 = Nat.succ n by omega]
      constructor
      · change (ruleSequencePair ζ (fun u => MvPolynomial.eval u p0)
          (fun u => MvPolynomial.eval u p1) n).2 u =
          MvPolynomial.eval u (ruleSequencePolynomialPair ζ p0 p1 n).2
        exact (ih u).2
      · change
          (if hn : n < mPrime m then
              ∑ j : Fin h, (u ⟨n, hn⟩) ^ (j : ℕ) *
                (ruleSequencePair ζ (fun u => MvPolynomial.eval u p0)
                  (fun u => MvPolynomial.eval u p1) n).2
                  (Function.update u ⟨n, hn⟩ (ζ j))
            else 0) =
            MvPolynomial.eval u
              (if hn : n < mPrime m then
                ruleStepPolynomial ζ ⟨n, hn⟩
                  (ruleSequencePolynomialPair ζ p0 p1 n).2
              else 0)
        by_cases hn : n < mPrime m
        · simp only [dite_eq_left hn]
          rw [ruleStepPolynomial_eval]
          apply Finset.sum_congr rfl
          intro j hj
          rw [(ih (Function.update u ⟨n, hn⟩ (ζ j))).2]
        · simp only [dite_eq_right hn]
          simp

/-- The honest merged polynomial realizes the concrete RuleSequence required by condition (3):
its initial level is the padded width-three interpolant, its first successor is Rule Zero, and
every later level is the corresponding polynomial sum-check iterate. -/
theorem almssHonestOracles_rules {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) :
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
    ∃ S : RuleSequence K h m,
      S.ζ = (fun i => (enum i : K)) ∧
      S.Lhat = almssConstraintTableLhat H
        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L) ∧
      S.f = (fun z => O.g (Fin.cons (levelTag 0) (padZero m z))) ∧
      ∀ (i : ℕ) (hi : i ≤ mPrime m + 1),
        S.g i = (fun u => O.g (Fin.cons (levelTag ⟨i, by omega⟩) u)) := by
  dsimp
  let f : (Fin (m + 1) → K) → K :=
    almssWidthThreeLDE H blockTag Eorig Eaux x y
  let g0 : (Fin (mPrime m) → K) → K :=
    fun u => MvPolynomial.eval u
      (almssInitialPolynomial H blockTag Eorig Eaux x y)
  let g1 : (Fin (mPrime m) → K) → K :=
    fun u => MvPolynomial.eval u
      (almssRuleZeroPolynomial H blockTag Eorig Eaux hzero hone hq L x y)
  let ζ : Fin h → K := fun i => (enum i : K)
  let Lhat : (Fin 3 → K) → (Fin 3 → Fin (m + 1) → K) → K :=
    almssConstraintTableLhat H
      (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
  have hgzero : ∀ u, g0 u = f (zBlock m u 0) := by
    intro u
    exact almssInitialPolynomial_eval H blockTag Eorig Eaux x y u
  have hruleZero : RuleZero m Lhat g0 g1 := by
    intro u
    change MvPolynomial.eval u
        (almssRuleZeroPolynomial H blockTag Eorig Eaux hzero hone hq L x y) = _
    rw [almssRuleZeroPolynomial_eval]
    dsimp [g0]
    simp_rw [almssInitialPolynomial_block_eval]
    rfl
  let S := ruleSequenceOfRuleZero ζ Lhat f g0 g1 hgzero hruleZero
  have hseq (n : ℕ) :
      ruleSequenceG ζ g0 g1 n =
        fun u => MvPolynomial.eval u
          (almssPolynomialLevel H enum blockTag Eorig Eaux hzero hone hq L x y n) := by
    funext u
    simpa [ruleSequenceG, ruleSequencePolynomialG, g0, g1, ζ,
      almssPolynomialLevel] using
      (ruleSequencePair_eval ζ
        (almssInitialPolynomial H blockTag Eorig Eaux x y)
        (almssRuleZeroPolynomial H blockTag Eorig Eaux hzero hone hq L x y) n u).1
  refine ⟨S, rfl, rfl, ?_, ?_⟩
  · change f = fun z =>
      (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).g
        (Fin.cons (levelTag 0) (padZero m z))
    funext z
    change f z =
      MvPolynomial.eval (Fin.cons (levelTag 0) (padZero m z))
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag)
    rw [almssHonestMergedPolynomial_eval_level]
    simpa [f, zBlock_padZero_zero] using
      (almssPolynomialLevel_eval_zero H enum blockTag Eorig Eaux hzero hone hq L x y
        (padZero m z)).symm
  · intro i hi
    change ruleSequenceG ζ g0 g1 i =
      fun u => (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).g
        (Fin.cons (levelTag ⟨i, by omega⟩) u)
    change ruleSequenceG ζ g0 g1 i =
      fun u => MvPolynomial.eval (Fin.cons (levelTag ⟨i, by omega⟩) u)
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag)
    calc
      ruleSequenceG ζ g0 g1 i =
          fun u => MvPolynomial.eval u
            (almssPolynomialLevel H enum blockTag Eorig Eaux hzero hone hq L x y i) := hseq i
      _ = fun u => MvPolynomial.eval (Fin.cons (levelTag ⟨i, by omega⟩) u)
          (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) := by
        funext u
        exact (almssHonestMergedPolynomial_eval_level H enum blockTag Eorig Eaux
          hzero hone hq L x y levelTag ⟨i, by omega⟩ u).symm

/-! ### The finite proof table `P` -/

/-- Expand one padded proof-oracle answer into the common binary answer alphabet. -/
def almssProofAnswerBits {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (O : AlmssOracles K p h m) (q : AlmssProofAddress K h m) :
    Sym (ZMod 2) (ellPP h m * k) :=
  fun z =>
    let zt := finProdFinEquiv.symm z
    bits b (almssProofAnswer hh O q zt.1) zt.2

/-- Reindex the point, line, and bounded-curve proof oracles as the single finite proof table
    required by Definition 5.1.  This is the binary form of
    `P(L,x₁,…,x_p) = (g', (g|lines)', g|curves)`; the later verifier construction chooses
    `O` from its algebraic witness. -/
noncomputable def almssProofTable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (O : AlmssOracles K p h m) :
    Fin (Fintype.card (AlmssProofAddress K h m)) →
      Sym (ZMod 2) (ellPP h m * k) :=
  fun q => almssProofAnswerBits b hh O
    ((almssProofAddressEquiv (K := K) h m).symm q)

/-- The point component of the finite proof table reads the padded scalar `g(alpha)` at answer
    coordinate `0`. -/
theorem almssProofTable_point {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (O : AlmssOracles K p h m) (alpha : Fin (mPrime m + 1)) (j : Fin k) :
    (almssProofTable b hh O
      (almssProofAddressEquiv (K := K) h m (Sum.inl alpha)))
      (finProdFinEquiv (⟨0, ellPP_pos hh⟩, j)) =
      bits b (O.g alpha) j := by
  simp [almssProofTable, almssProofAnswerBits, almssProofAnswer, almssPadScalar]

/-- The line component reads every unpadded coefficient at the corresponding common answer
    coordinate. -/
theorem almssProofTable_line {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (O : AlmssOracles K p h m) (line : AlmssLine K m)
    (r : Fin (dParam h m)) (j : Fin k) :
    (almssProofTable b hh O
      (almssProofAddressEquiv (K := K) h m (Sum.inr (Sum.inl line))))
      (finProdFinEquiv (Fin.castLE (dParam_le_ellPP hh) r, j)) =
      bits b (O.glines line r) j := by
  simp [almssProofTable, almssProofAnswerBits, almssProofAnswer, almssPadLine_apply]

/-- The curve component reads the complete `K^{ellPP}` restriction table. -/
theorem almssProofTable_curve {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (O : AlmssOracles K p h m) (curve : AlmssCurve K h m)
    (r : Fin (ellPP h m)) (j : Fin k) :
    (almssProofTable b hh O
      (almssProofAddressEquiv (K := K) h m (Sum.inr (Sum.inr curve))))
      (finProdFinEquiv (r, j)) =
      bits b (O.gcurves curve r) j := by
  simp [almssProofTable, almssProofAnswerBits, almssProofAnswer]

/-- Read one input-encoding value as the same common padded answer alphabet. -/
def almssInputAnswer {h m : ℕ} (f : (Fin m → K) → K) :
    (Fin m → K) → (Fin (ellPP h m) → K) :=
  fun x => almssPadScalar (f x)

/-! ### The concrete `p+3` answer blocks and their first verdict rows -/

/--
The field-valued answers read by the verdict in the order of the proof of Lemma 5.6: the first `p`
blocks are the input probes, followed by the point, line, and curve proof answers. This is the
field-level view whose bit expansion is read by `almssConditionMatrix`.
-/
def almssQueryAnswers {K : Type*} [Field K] {p h m : ℕ} (hh : 0 < h)
    (A : AlmssQueryAddresses K p h m) (O : AlmssOracles K p h m) :
    Fin (p + 3) → Fin (ellPP h m) → K :=
  fun s =>
    match finSumFinEquiv.symm s with
    | Sum.inl i => almssInputAnswer (O.fs i) (A.1 i)
    | Sum.inr j => almssProofAnswer hh O (almssThreeProofQueries A j)

/--
Lift a row on two proof blocks to the three proof blocks of the verdict. The input blocks are
zero, and the third proof block is omitted by this helper; the two occupied placements are the
point and line blocks. The three-block rows below handle the other placements.
-/
def almssProofLift {K : Type*} [Field K] {p h m : ℕ}
    (row : Fin 2 → Fin (ellPP h m) → K) :
    Fin (p + 3) → Fin (ellPP h m) → K :=
  fun s => Sum.elim (fun _ _ => 0)
    (fun j t => if j = 0 then row 0 t else if j = 1 then row 1 t else 0)
    (finSumFinEquiv.symm s)

/-- The finite reindex which removes the `p` zero input blocks from a proof-only row. -/
theorem almssProofLift_sum {K : Type*} [Field K] {p h m : ℕ}
    (row : Fin 2 → Fin (ellPP h m) → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K) :
    ∑ s : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssProofLift row s t * value s t =
    ∑ i : Fin 2, ∑ t : Fin (ellPP h m),
      row i t * value (finSumFinEquiv (Sum.inr (Fin.castAdd 1 i))) t := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := p) (n := 3))
    (fun s => ∑ t : Fin (ellPP h m),
      almssProofLift row s t * value s t)]
  rw [Fintype.sum_sum_type]
  simp [almssProofLift, Fin.sum_univ_succ]

/-- Lift an arbitrary row on the three proof blocks past the `p` input blocks. -/
def almssProofRow {K : Type*} [Field K] {p h m : ℕ}
    (row : Fin 3 → Fin (ellPP h m) → K) :
    Fin (p + 3) → Fin (ellPP h m) → K :=
  fun s => Sum.elim (fun _ _ => 0) row (finSumFinEquiv.symm s)

/-- The proof-only row reindex for the three proof blocks. -/
theorem almssProofRow_sum {K : Type*} [Field K] {p h m : ℕ}
    (row : Fin 3 → Fin (ellPP h m) → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K) :
    ∑ s : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssProofRow row s t * value s t =
    ∑ j : Fin 3, ∑ t : Fin (ellPP h m),
      row j t * value (finSumFinEquiv (Sum.inr j)) t := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := p) (n := 3))
    (fun s => ∑ t : Fin (ellPP h m),
      almssProofRow row s t * value s t)]
  rw [Fintype.sum_sum_type]
  simp [almssProofRow]

/-- The proof-block row for a weighted combination of curve evaluations.  Its curve-block
coefficient at `r` is the corresponding weighted sum of sampled parameter powers. -/
def almssCurveCombinationProofRow {K : Type*} [Field K] {n h m : ℕ}
    (weights parameters : Fin n → K) : Fin 3 → Fin (ellPP h m) → K :=
  fun block r => if block = 2 then
    ∑ i : Fin n, weights i * parameters i ^ (r : ℕ) else 0

/-- The sampled curve row for condition (2), with its `m' + 3` barycentric weights in the
curve-proof block. -/
def almssConditionTwoProofRow {K : Type*} [Field K] {h m : ℕ}
    (alpha : Fin (mPrime m + 3) ↪ K)
    (parameters : Fin (mPrime m + 3) → K) : Fin 3 → Fin (ellPP h m) → K :=
  almssCurveCombinationProofRow
    (fun i => PCP.ABSSW.weightedBarycentricCoefficient alpha i) parameters

/-- The sampled curve row for condition (3), with the successor and predecessor values placed at
the scalars assigned to the corresponding batch nodes. -/
def almssRuleStepProofRow {K : Type*} [Field K] {p h m : ℕ}
    (scalar : AlmssBatchNode p h m ↪ K)
    (u : Fin (mPrime m) → K) (i : Fin (mPrime m)) :
    Fin 3 → Fin (ellPP h m) → K :=
  almssCurveCombinationProofRow (almssRuleStepWeights u i)
    (fun q => scalar (almssRuleStepBatchNode i q))

/-- The singleton curve row for condition (4), which reads the final-level value at one sampled
curve parameter. -/
def almssConditionFourProofRow {K : Type*} [Field K] {h m : ℕ} (parameter : K) :
    Fin 3 → Fin (ellPP h m) → K :=
  almssCurveCombinationProofRow (fun _ : Fin 1 => 1) (fun _ => parameter)

/-- The two-node difference row for condition (5), after the tail coordinate has been sampled.
The two coefficients are the exact signed difference from the proof of Lemma 5.6. -/
def almssConditionFiveProofRow {K : Type*} [Field K] {p h m : ℕ}
    (scalar : AlmssBatchNode p h m ↪ K) (c : Fin (3 * m + 7)) :
    Fin 3 → Fin (ellPP h m) → K :=
  almssCurveCombinationProofRow
    (fun q : Fin 2 => if q = 0 then 1 else -1)
    (fun q => scalar (almssConditionFiveBatchNode c q))

/-- The corrected `h+1`-node interpolation row for condition (6).  Its domain is written as
`Fin (h - 1 + 2)` because the axis theorem takes the degree bound `h-1`; for positive `h` this is
exactly the paper's `h+1` nodes. -/
def almssConditionSixProofRow {K : Type*} [Field K] {h m : ℕ}
    (alpha : Fin (h - 1 + 2) ↪ K) (parameters : Fin (h - 1 + 2) → K) :
    Fin 3 → Fin (ellPP h m) → K :=
  almssCurveCombinationProofRow
    (fun q => PCP.ABSSW.weightedBarycentricCoefficient alpha q) parameters

/-- The row for an expanded condition-(4) head node.  Heads occupied by an original or auxiliary
block are already covered by the input agreement condition, so their successor rows are zero;
every unused head receives a one-term curve row forcing its level-zero value to vanish. -/
def almssHeadPaddingProofRow {K : Type*} [Field K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (blockTag : Fin (p + 1) ↪ H) (enum : Fin h ≃ H)
    (scalar : AlmssBatchNode p h m ↪ K) (c : Fin h) :
    Fin 3 → Fin (ellPP h m) → K :=
  if htag : ∃ i : Fin (p + 1), blockTag i = enum c then
    fun _ _ => 0
  else
    almssCurveCombinationProofRow (fun _ : Fin 1 => 1)
      (fun _ => scalar (almssHeadPaddingBatchNode c))

/-- Curve readback preserves a weighted linear combination of sampled values.  This is the
finite reindex and curve-evaluation step used by the interpolation rows of conditions (2) and
(6), before the result is converted to binary coordinates. -/
theorem almssCurveCombinationProofRow_sum {K : Type*} [Field K]
    {p n h m : ℕ} (hh : 0 < h) (weights parameters : Fin n → K)
    (A : AlmssQueryAddresses K p h m) (O : AlmssOracles K p h m)
    (hcurve : ∀ t : K, ∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * t ^ (r : ℕ) =
      O.g (curveEval A.2.2.2 t)) :
    ∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
        almssProofRow (almssCurveCombinationProofRow weights parameters) a r *
          almssQueryAnswers hh A O a r =
      ∑ i : Fin n, weights i * O.g (curveEval A.2.2.2 (parameters i)) := by
  rw [almssProofRow_sum]
  simp [almssCurveCombinationProofRow, almssQueryAnswers, almssThreeProofQueries,
    almssProofAnswer]
  have hswap :
      (∑ r : Fin (ellPP h m),
        (∑ i : Fin n, weights i * parameters i ^ (r : ℕ)) * O.gcurves A.2.2.2 r) =
        ∑ i : Fin n, weights i *
          (∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * parameters i ^ (r : ℕ)) := by
    calc
      (∑ r : Fin (ellPP h m),
          (∑ i : Fin n, weights i * parameters i ^ (r : ℕ)) * O.gcurves A.2.2.2 r) =
          ∑ r : Fin (ellPP h m), ∑ i : Fin n,
            (weights i * parameters i ^ (r : ℕ)) * O.gcurves A.2.2.2 r := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ r : Fin (ellPP h m),
          (weights i * parameters i ^ (r : ℕ)) * O.gcurves A.2.2.2 r := by
        rw [Finset.sum_comm]
      _ = ∑ i : Fin n, weights i *
          (∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * parameters i ^ (r : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcurve]

/-- The point/line consistency row in the three-proof-block coordinates. -/
def almssPointLineProofRow {K : Type*} [Field K] {h m : ℕ} (t : K) :
    Fin 3 → Fin (ellPP h m) → K :=
  fun j r => if j = 0 then almssPointLineRow t 0 r
    else if j = 1 then almssPointLineRow t 1 r else 0

/-- The point/curve consistency row in the three-proof-block coordinates. -/
def almssPointCurveProofRow {K : Type*} [Field K] {h m : ℕ} (t : K) :
    Fin 3 → Fin (ellPP h m) → K :=
  fun j r => if j = 0 then almssPointCurveRow t 0 r
    else if j = 2 then almssPointCurveRow t 1 r else 0

/-- The line/curve consistency row in the three-proof-block coordinates. -/
def almssLineCurveProofRow {K : Type*} [Field K] {h m : ℕ} (t : K) :
    Fin 3 → Fin (ellPP h m) → K :=
  fun j r => if j = 1 then almssLineCurveRow t 0 r
    else if j = 2 then almssLineCurveRow t 1 r else 0

/-- The corrected line/curve consistency row in the three-proof-block coordinates.  Its line
block is evaluated at the base parameter `0`, while its curve block is evaluated at the
independent parameter `u`. -/
def almssLineCurveAtZeroProofRow {K : Type*} [Field K] {h m : ℕ} (u : K) :
    Fin 3 → Fin (ellPP h m) → K :=
  fun j r => if j = 1 then almssLineCurveAtZeroRow u 0 r
    else if j = 2 then almssLineCurveAtZeroRow u 1 r else 0

/-- The input-agreement equation, lifted to the common padded answer alphabet. -/
def almssInputAgreementRow {K : Type*} [Field K] {p h m : ℕ}
    (i : Fin p) (s : K) : Fin (p + 3) → Fin (ellPP h m) → K :=
  fun a r =>
    match finSumFinEquiv.symm a with
    | Sum.inl i' =>
        if i' = i then (if (r : ℕ) = 0 then -1 else 0) else 0
    | Sum.inr j =>
        if j = (2 : Fin 3) then s ^ (r : ℕ) else 0

/-- The input-agreement row evaluates to the curve polynomial at `s`, minus the input probe at
coordinate zero. This is the paper's condition-(7) equation before the curve and input
identities are supplied. -/
theorem almssInputAgreementRow_sum {K : Type*} [Field K] {p h m : ℕ}
    (hell : 0 < ellPP h m) (i : Fin p) (s : K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K) :
    ∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
      almssInputAgreementRow i s a r * value a r =
    ∑ r : Fin (ellPP h m), s ^ (r : ℕ) *
        value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r -
      value (finSumFinEquiv (Sum.inl i)) (⟨0, hell⟩ : Fin (ellPP h m)) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := p) (n := 3))
    (fun a => ∑ r : Fin (ellPP h m),
      almssInputAgreementRow i s a r * value a r)]
  rw [Fintype.sum_sum_type]
  simp only [almssInputAgreementRow, Equiv.symm_apply_apply]
  have hinput :
      (∑ x : Fin p, ∑ r : Fin (ellPP h m),
        (if x = i then (if (r : ℕ) = 0 then -1 else 0) else 0) *
          value (finSumFinEquiv (Sum.inl x)) r) =
      ∑ r : Fin (ellPP h m),
        (if i = i then (if (r : ℕ) = 0 then -1 else 0) else 0) *
          value (finSumFinEquiv (Sum.inl i)) r := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro x _ hxi
      simp [hxi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hproof :
      (∑ x : Fin 3, ∑ r : Fin (ellPP h m),
        (if x = (2 : Fin 3) then s ^ (r : ℕ) else 0) *
          value (finSumFinEquiv (Sum.inr x)) r) =
      ∑ r : Fin (ellPP h m), s ^ (r : ℕ) *
        value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r := by
    refine Finset.sum_eq_single (2 : Fin 3) ?_ ?_
    · intro x _ hxi
      simp [hxi]
    · intro hi
      exact absurd (Finset.mem_univ (2 : Fin 3)) hi
  have hzero :
      (∑ r : Fin (ellPP h m),
        (if (r : ℕ) = 0 then -1 else 0) *
          value (finSumFinEquiv (Sum.inl i)) r) =
        -value (finSumFinEquiv (Sum.inl i)) (⟨0, hell⟩ : Fin (ellPP h m)) := by
    let rzero : Fin (ellPP h m) := ⟨0, hell⟩
    calc
      (∑ r : Fin (ellPP h m),
          (if (r : ℕ) = 0 then -1 else 0) *
            value (finSumFinEquiv (Sum.inl i)) r) =
          (if (rzero : ℕ) = 0 then -1 else 0) *
            value (finSumFinEquiv (Sum.inl i)) rzero := by
        refine Finset.sum_eq_single rzero ?_ ?_
        · intro r _ hr
          have hr0 : (r : ℕ) ≠ 0 := by
            intro hz
            apply hr
            apply Fin.ext
            exact hz
          simp [hr0]
        · intro hnot
          exact absurd (Finset.mem_univ rzero) hnot
      _ = -value (finSumFinEquiv (Sum.inl i))
          (⟨0, hell⟩ : Fin (ellPP h m)) := by simp [rzero]
  rw [hinput, hproof]
  simp only [ite_true]
  rw [hzero]
  ring

/-! ### The sampled condition-(2)--(7) binary row family -/

/-- The binary row assigned to one node of the corrected condition-(2)--(7) batch.

The node cases are deliberately kept in the same disjoint order as `AlmssBatchNode`: the first
case is the barycentric first-variable test, the second is the exceptional Rule-Zero row, and the
remaining cases are the RuleStep, final-zero, tail, restriction, and input-agreement rows.  This
definition only allocates rows; its honest satisfaction is proved below in `AlmssChecks`. -/
def almssBatchNodeRowBits {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (blockTag : Fin (p + 1) ↪ H) (enum : Fin h ≃ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (n : AlmssBatchNode p h m) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  match n with
  | .inl i =>
      let alpha : Fin (mPrime m + 3) ↪ K :=
        almssConditionTwoAffineEmbedding r nodesFirst hnodesFirst
      almssResponseRowBits b
        (almssProofRow (almssConditionTwoProofRow alpha
          (fun q => scalar (.inl q)))) j
  | .inr (.inl q) =>
      almssRuleZeroCurveRowBits b (alphaCoord m r.common)
        (almssConstraintTableLhat H
          (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
          (fun i => alphaCoord m r.common i.castSucc)
          (fun i => zBlock m r.common i.castSucc))
        (fun q => scalar (almssRuleZeroBatchNode q)) j
  | .inr (.inr (.inl q)) =>
      almssResponseRowBits b
        (almssProofRow (almssRuleStepProofRow scalar r.common q.1)) j
  | .inr (.inr (.inr (.inl q))) =>
      Fin.cases
        (almssResponseRowBits b
          (almssProofRow (almssConditionFourProofRow
            (scalar almssConditionFourBatchNode))) j)
        (fun c => almssResponseRowBits b
          (almssProofRow (almssHeadPaddingProofRow blockTag enum scalar c)) j) q.down
  | .inr (.inr (.inr (.inr (.inl q)))) =>
      almssResponseRowBits b
        (almssProofRow (almssConditionFiveProofRow scalar q.1)) j
  | .inr (.inr (.inr (.inr (.inr (.inl q))))) =>
      let hEq : h - 1 + 2 = h + 1 := by omega
      let alpha : Fin (h - 1 + 2) ↪ K :=
        ⟨fun x => almssAffineScalar r nodesRestrict (Fin.cast hEq x), by
          exact (almssAffineScalar_injective r nodesRestrict hnodesRestrict).comp
            (Fin.cast_injective hEq)⟩
      almssResponseRowBits b
        (almssProofRow (almssConditionSixProofRow alpha
          (fun x => scalar (almssConditionSixBatchNode q.1 (Fin.cast hEq x))))) j
  | .inr (.inr (.inr (.inr (.inr (.inr i))))) =>
      almssResponseRowBits b
        (almssInputAgreementRow i (scalar (almssInputBatchNode i))) j

/-- Allocate the sampled condition-(2)--(7) rows in the square binary response matrix.

`Function.extend` leaves every equation slot outside `almssBatchNodeEquationEmbedding` as a
literal zero row.  The condition-(1) rows are allocated separately; combining the two families
requires a disjoint sum of their row carriers. -/
def almssBatchRho {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (blockTag : Fin (p + 1) ↪ H) (enum : Fin h ≃ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1) :
    Fin ((p + 3) * ellPP h m) → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  Function.extend
    (almssBatchNodeEquationEmbedding (p := p) (h := h) (m := m) hh hcard)
    (fun n => almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict n)
    (fun _ => fun _ _ => 0)

/-- The concrete condition-(1) and condition-(7) K-equation family for one sampled query.
The coordinate-zero equation slots are used once each: input slot `i` carries condition (7),
and proof slots `0` and `2` carry point/line and line/curve consistency.  The middle proof slot
has no valid direct point/curve equation for the shifted point and is the zero row.  All remaining
answer-coordinate slots are unused and receive the zero row. -/
def almssConcreteRho {K : Type*} [Field K] {p h m : ℕ}
    (u : K) (s : Kˣ) (inputScalar : Fin p → K) :
    Fin ((p + 3) * ellPP h m) →
      Fin (p + 3) → Fin (ellPP h m) → K :=
  fun e =>
    let slot := finProdFinEquiv.symm e
    if (slot.2 : ℕ) = 0 then
      match finSumFinEquiv.symm slot.1 with
      | Sum.inl i => almssInputAgreementRow i (inputScalar i)
      | Sum.inr j =>
          if j = 0 then almssProofRow (almssPointLineProofRow (s : K))
          else if j = 1 then fun _ _ => 0
          else almssProofRow (almssLineCurveAtZeroProofRow u)
    else fun _ _ => 0

/-! ### The disjoint complete row carrier -/

/-- The batch carrier has one unused answer-coordinate slot available after the zero slot used by
the concrete condition-(1) rows. -/
theorem almssBatchSlotStrictBound {h m : ℕ} (hh : 0 < h) :
    wParam h m + 1 ≤ ellPP h m - 1 := by
  have hw : 2 ≤ wParam h m := by
    unfold wParam mPrime
    nlinarith
  have hd : 2 ≤ dParam h m := by
    unfold dParam mPrime
    nlinarith
  have hmul : wParam h m + 1 + 1 ≤ ellPP h m := by
    have hwd : wParam h m + wParam h m ≤
        wParam h m * dParam h m := by
      calc
        wParam h m + wParam h m = wParam h m * 2 := by omega
        _ ≤ wParam h m * dParam h m := Nat.mul_le_mul_left _ hd
    unfold ellPP
    omega
  omega

/-- Shift the batch nodes to nonzero answer-coordinate slots, leaving coordinate zero for the
concrete condition-(1) equations. -/
noncomputable def almssBatchNodeShiftedSlot {p h m : ℕ}
    [Fintype (AlmssBatchNode.{u} p h m)] (hh : 0 < h)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1)
    (n : AlmssBatchNode.{u} p h m) : Fin (ellPP h m) :=
  ⟨(Fintype.equivFin (AlmssBatchNode.{u} p h m) n).val + 1, by
    have hn := (Fintype.equivFin (AlmssBatchNode.{u} p h m) n).isLt
    have hb := almssBatchSlotStrictBound (h := h) (m := m) hh
    omega⟩

theorem almssBatchNodeShiftedSlot_injective {p h m : ℕ}
    [Fintype (AlmssBatchNode.{u} p h m)] (hh : 0 < h)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1) :
    Function.Injective (almssBatchNodeShiftedSlot hh hcard) := by
  intro n₁ n₂ heq
  apply (Fintype.equivFin (AlmssBatchNode.{u} p h m)).injective
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simp only [almssBatchNodeShiftedSlot, Fin.val_mk] at hval
  omega

/-- Embed the concrete condition-(1) carrier and the sampled condition-(2)--(7) carrier into
disjoint equation slots of the full binary response matrix. -/
noncomputable def almssCombinedEquationEmbedding {p h m : ℕ}
    [Fintype (AlmssBatchNode.{u} p h m)] (hh : 0 < h)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1) :
    (Fin (p + 3) ⊕ AlmssBatchNode.{u} p h m) ↪
      Fin ((p + 3) * ellPP h m) :=
  ⟨fun n => match n with
    | Sum.inl i => finProdFinEquiv (i, ⟨0, ellPP_pos hh⟩)
    | Sum.inr n => finProdFinEquiv (⟨p, by omega⟩,
        almssBatchNodeShiftedSlot hh hcard n), by
    intro x y hxy
    cases x with
    | inl i =>
        cases y with
        | inl j =>
            have hxy' := finProdFinEquiv.injective hxy
            cases hxy'
            rfl
        | inr n =>
            have hxy' := finProdFinEquiv.injective hxy
            have hz := congrArg Prod.snd hxy'
            have hz' := congrArg Fin.val hz
            simp [almssBatchNodeShiftedSlot] at hz'
    | inr n =>
        cases y with
        | inl i =>
            have hxy' := finProdFinEquiv.injective hxy
            have hz := congrArg Prod.snd hxy'
            have hz' := congrArg Fin.val hz
            simp [almssBatchNodeShiftedSlot] at hz'
        | inr m' =>
            have hxy' := finProdFinEquiv.injective hxy
            have hs := congrArg Prod.snd hxy'
            have hn : n = m' := almssBatchNodeShiftedSlot_injective hh hcard hs
            cases hn
            rfl⟩

/-- The binary row assigned by the combined carrier: concrete condition-(1) rows use the zero
answer coordinate, while the sampled condition-(2)--(7) rows use the shifted batch carrier. -/
def almssCombinedRowBits {K : Type v} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (blockTag : Fin (p + 1) ↪ H) (enum : Fin h ≃ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode.{u} p h m ↪ K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (u : K) (s : Kˣ) (inputScalar : Fin p → K)
    (n : Fin (p + 3) ⊕ AlmssBatchNode.{u} p h m) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  match n with
  | Sum.inl i =>
      almssResponseRowBits b
        (almssConcreteRho u s inputScalar
          (finProdFinEquiv (i, ⟨0, ellPP_pos hh⟩))) j
  | Sum.inr n =>
      almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict n j

/-- A finite field row for the zero-padding equations of the answers.

At a nonzero answer coordinate, an input block gets a one-hot equation, the line block gets a
one-hot equation only at coordinates at or beyond the degree bound, and the point block gets a
one-hot equation through the curve-block slot. These are exactly the three zero-padding checks in
the proof of Lemma 5.6; every other slot is unused. -/
def almssPaddingRow {K : Type*} [Field K]
    {p h m : ℕ} (e : Fin ((p + 3) * ellPP h m)) :
    Fin (p + 3) → Fin (ellPP h m) → K :=
  if (e.modNat : ℕ) = 0 then fun _ _ => 0
  else
    match finSumFinEquiv.symm e.divNat with
    | Sum.inl i =>
      fun a r => if a = finSumFinEquiv (Sum.inl i) ∧ r = e.modNat then 1 else 0
    | Sum.inr j =>
      if j = 1 ∧ dParam h m ≤ (e.modNat : ℕ) then
        fun a r => if a = finSumFinEquiv (Sum.inr j) ∧ r = e.modNat then 1 else 0
      else if j = 2 then
        fun a r => if a = finSumFinEquiv (Sum.inr (0 : Fin 3)) ∧ r = e.modNat then 1 else 0
      else fun _ _ => 0

/-- The one-hot identity used to evaluate the padding rows at their selected answer coordinate. -/
theorem almssOneHotResponseRow_sum {K : Type*} [Field K] {q ell : ℕ}
    (a0 : Fin q) (r0 : Fin ell) (v : Fin q → Fin ell → K) :
    ∑ a : Fin q, ∑ r : Fin ell,
      (if a = a0 ∧ r = r0 then (1 : K) else 0) * v a r = v a0 r0 := by
  rw [Finset.sum_eq_single a0]
  · rw [Finset.sum_eq_single r0]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hnot
      exact absurd (Finset.mem_univ r0) hnot
  · intro a _ ha
    simp [ha]
  · intro hnot
    exact absurd (Finset.mem_univ a0) hnot

theorem almssPaddingRow_honest_sum {K : Type*} [Field K]
    {p h m : ℕ} (hh : 0 < h) (e : Fin ((p + 3) * ellPP h m))
    (A : AlmssQueryAddresses K p h m) (O : AlmssOracles K p h m) :
    ∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
      almssPaddingRow e a r * almssQueryAnswers hh A O a r = 0 := by
  classical
  by_cases hzero : (e.modNat : ℕ) = 0
  · unfold almssPaddingRow
    split
    · simp
    · rename_i hnot
      exact False.elim (hnot hzero)
  · have hmod_ne : (e : ℕ) % ellPP h m ≠ 0 := by
      intro hz
      apply hzero
      simpa using hz
    generalize hq : finSumFinEquiv.symm e.divNat = q
    cases q with
    | inl i =>
        have hrow : almssPaddingRow e =
            (fun a r => if a = finSumFinEquiv (Sum.inl i) ∧ r = e.modNat then
              (1 : K) else 0) := by
          simp [almssPaddingRow, hq, hmod_ne]
        rw [hrow, almssOneHotResponseRow_sum]
        simp [almssQueryAnswers, almssInputAnswer, almssPadScalar, hmod_ne]
    | inr j =>
        fin_cases j
        · have hrow : almssPaddingRow e = (fun _ _ => (0 : K)) := by
            simp [almssPaddingRow, hq, hmod_ne]
          rw [hrow]
          simp
        · by_cases hd : dParam h m ≤ (e.modNat : ℕ)
          · have hd' : dParam h m ≤ (e : ℕ) % ellPP h m := by
              simpa using hd
            have hrow : almssPaddingRow e =
                (fun a r => if a = finSumFinEquiv (Sum.inr (1 : Fin 3)) ∧
                  r = e.modNat then (1 : K) else 0) := by
              simp [almssPaddingRow, hq, hmod_ne, hd']
            rw [hrow, almssOneHotResponseRow_sum]
            simp [almssQueryAnswers, almssProofAnswer, almssThreeProofQueries]
            unfold almssPadLine
            apply Function.extend_apply'
            intro hex
            rcases hex with ⟨q', hq'⟩
            have hv := congrArg Fin.val hq'
            have hv' : (q' : ℕ) = (e.modNat : ℕ) := by simpa using hv
            omega
          · have hd' : ¬dParam h m ≤ (e : ℕ) % ellPP h m := by
              simpa using hd
            have hrow : almssPaddingRow e = (fun _ _ => (0 : K)) := by
              simp [almssPaddingRow, hq, hmod_ne, hd']
            rw [hrow]
            simp
        · have hrow : almssPaddingRow e =
              (fun a r => if a = finSumFinEquiv (Sum.inr (0 : Fin 3)) ∧
                r = e.modNat then (1 : K) else 0) := by
            simp [almssPaddingRow, hq, hmod_ne]
          rw [hrow, almssOneHotResponseRow_sum]
          simp [almssQueryAnswers, almssProofAnswer, almssThreeProofQueries,
            almssPadScalar, hmod_ne]

/-- Allocate both the concrete condition-(1) rows and the sampled condition-(2)--(7) rows in one
binary matrix. Slots outside the combined carrier receive the corresponding honest padding row
or a zero row. -/
noncomputable def almssCombinedRho {K : Type v} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (blockTag : Fin (p + 1) ↪ H) (enum : Fin h ≃ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode.{u} p h m ↪ K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1)
    (u : K) (s : Kˣ) (inputScalar : Fin p → K) :
    Fin ((p + 3) * ellPP h m) → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  Function.extend
    (almssCombinedEquationEmbedding hh hcard)
    (fun n => almssCombinedRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict u s inputScalar n)
    (fun e => fun j => almssResponseRowBits b (almssPaddingRow e) j)

namespace AlmssOracles

variable {p h m : ℕ}

/-- `g_i(u) = g(levelTag i, u)`, the `i`-th level of the merged polynomial. The level tags are
separate from the block tags of the concatenated width-three word. -/
def level (O : AlmssOracles K p h m) (levelTag : Fin (mPrime m + 2) ↪ K)
    (i : Fin (mPrime m + 2)) : (Fin (mPrime m) → K) → K :=
  fun u => O.g (Fin.cons (levelTag i) u)

/-- `f(x) = g₀(x, 0⋯0)`, the function of condition (6). -/
def levelZeroRestrict (O : AlmssOracles K p h m)
    (levelTag : Fin (mPrime m + 2) ↪ K) :
    (Fin (m + 1) → K) → K :=
  fun x => O.level levelTag 0 (padZero m x)

end AlmssOracles

/-! ### Honest final-level vanishing -/

/-- A satisfying width-three instance makes the final level of the honest merged oracle vanish.
The proof uses the concrete RuleSequence and the complete sum-check equivalence, rather than
assuming final zero as a property of the oracles. -/
theorem almssHonestOracles_finalZero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (hsat : AlmssWidthThreeSat hq L x y) :
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
    ∀ u, O.level levelTag ⟨mPrime m + 1, by omega⟩ u = 0 := by
  dsimp
  obtain ⟨S, hSζ, hSLhat, hSf, hSg⟩ :=
    almssHonestOracles_rules H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
  have hgzero : ∀ u, S.g 0 u =
      almssWidthThreeLDE H blockTag Eorig Eaux x y (zBlock m u 0) := by
    intro u
    rw [S.g_zero, hSf]
    change (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).g
        (Fin.cons (levelTag 0) (padZero m (zBlock m u 0))) = _
    change MvPolynomial.eval (Fin.cons (levelTag 0) (padZero m (zBlock m u 0)))
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) = _
    rw [almssHonestMergedPolynomial_eval_level]
    simpa [zBlock_padZero_zero] using
      (almssPolynomialLevel_eval_zero H enum blockTag Eorig Eaux hzero hone hq L x y
        (padZero m (zBlock m u 0)))
  have hcard : h ≤ Fintype.card K := by
    calc
      h = H.card := by simpa using Fintype.card_congr enum
      _ ≤ Fintype.card K := H.card_le_univ
  have hruleZero : RuleZero m
      (almssConstraintTableLhat H
        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L))
      (S.g 0) (S.g 1) := by
    rw [← hSLhat]
    exact S.rule_zero
  have hruleStep : ∀ i : Fin (mPrime m),
      RuleStep (fun j => (enum j : K)) i (S.g ((i : ℕ) + 1)) (S.g ((i : ℕ) + 2)) := by
    intro i
    rw [← hSζ]
    exact S.rule_step i
  have hfinal : ∀ u, S.g (mPrime m + 1) u = 0 := by
    apply (almssFinalZero_iff_widthThreeSat H enum blockTag Eorig Eaux
      hzero hone hq L x y S.g hgzero hruleZero hruleStep hcard).2
    exact hsat
  intro u
  change (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).g
      (Fin.cons (levelTag ⟨mPrime m + 1, by omega⟩) u) = 0
  rw [← congrFun (hSg (mPrime m + 1) (by omega)) u]
  exact hfinal u

/-! ### Honest level-zero individual degree -/

/-- The honest level-zero oracle is represented by the complete-grid interpolant on its first
`m + 1` coordinates; every remaining coordinate is absent from the renamed polynomial. -/
theorem almssHonestOracles_levelZeroDegree {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (hh : 0 < h) :
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
    IsPolyWithBounds (O.level levelTag 0) (dParam h m)
      (fun j => if (j : ℕ) < m + 1 then dParam h m else 0) := by
  dsimp
  let P0 := almssInitialPolynomial H blockTag Eorig Eaux x y
  have hcard : H.card = h := by
    simpa using (Fintype.card_congr enum).symm
  have hP0 : P0.totalDegree ≤ dParam h m := by
    have hbase := almssInitialPolynomial_totalDegree_le H blockTag Eorig Eaux x y
    rw [hcard] at hbase
    have hsub : h - 1 ≤ h := by omega
    have hstep : (m + 1) * (h - 1) ≤ (m + 1) * h :=
      Nat.mul_le_mul_left _ hsub
    have hcoef : m + 1 ≤ 2 * (4 * m + 8) := by omega
    have hstep2 : (m + 1) * h ≤ (2 * (4 * m + 8)) * h :=
      Nat.mul_le_mul_right h hcoef
    simpa [P0, dParam, mPrime] using hbase.trans (hstep.trans hstep2)
  have hP0tail : ∀ j : Fin (mPrime m), m + 1 ≤ j.val → P0.degreeOf j ≤ 0 := by
    intro j hj
    dsimp [P0, almssInitialPolynomial]
    apply degreeOf_rename_le_zero_of_not_mem
    intro i hij
    have hij' : (i : ℕ) = (j : ℕ) := by
      simpa [ruleZeroBlockIndex] using congrArg Fin.val hij
    omega
  refine ⟨P0, hP0, ?_, ?_⟩
  · intro j
    change P0.degreeOf j ≤ (if (j : ℕ) < m + 1 then dParam h m else 0)
    by_cases hj : (j : ℕ) < m + 1
    · simpa [hj] using (MvPolynomial.degreeOf_le_totalDegree P0 j).trans hP0
    · simpa [hj] using hP0tail j (by omega)
  · intro u
    change MvPolynomial.eval u P0 =
      (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).g
        (Fin.cons (levelTag 0) u)
    calc
      MvPolynomial.eval u P0 =
          almssWidthThreeLDE H blockTag Eorig Eaux x y (zBlock m u 0) :=
        almssInitialPolynomial_eval H blockTag Eorig Eaux x y u
      _ = MvPolynomial.eval u
          (almssPolynomialLevel H enum blockTag Eorig Eaux hzero hone hq L x y 0) :=
        (almssPolynomialLevel_eval_zero H enum blockTag Eorig Eaux hzero hone hq L x y u).symm
      _ = MvPolynomial.eval (Fin.cons (levelTag 0) u)
          (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) :=
        (almssHonestMergedPolynomial_eval_level H enum blockTag Eorig Eaux hzero hone hq L x y
          levelTag 0 u).symm
      _ = _ := rfl

/-! ### Honest restriction degree -/

/-- The honest level-zero restriction is the complete-grid width-three interpolant on
`Fin (m + 1)`, with individual degree bounded by the grid size minus one. -/
theorem almssHonestOracles_restrictDegree {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (hh : 0 < h) :
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
    IsPolyWithBounds (O.levelZeroRestrict levelTag) (dParam h m)
      (fun _ => h - 1) := by
  dsimp
  let P := almssWidthThreeLDEPolynomial H blockTag Eorig Eaux x y
  have hcard : H.card = h := by
    simpa using (Fintype.card_congr enum).symm
  have hPtot : P.totalDegree ≤ dParam h m := by
    have hbase := almssWidthThreeLDEPolynomial_totalDegree_le H blockTag Eorig Eaux x y
    rw [hcard] at hbase
    have hsub : h - 1 ≤ h := by omega
    have hstep : (m + 1) * (h - 1) ≤ (m + 1) * h :=
      Nat.mul_le_mul_left _ hsub
    have hcoef : m + 1 ≤ 2 * (4 * m + 8) := by omega
    have hstep2 : (m + 1) * h ≤ (2 * (4 * m + 8)) * h :=
      Nat.mul_le_mul_right h hcoef
    simpa [P, dParam, mPrime] using hbase.trans (hstep.trans hstep2)
  have hPind : ∀ j : Fin (m + 1), P.degreeOf j ≤ h - 1 := by
    intro j
    have hdeg := almssWidthThreeLDEPolynomial_degreeOf_le
      H blockTag Eorig Eaux x y j
    rw [hcard] at hdeg
    exact hdeg
  refine ⟨P, hPtot, hPind, ?_⟩
  intro z
  change MvPolynomial.eval z P =
    (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).g
      (Fin.cons (levelTag 0) (padZero m z))
  calc
    MvPolynomial.eval z P =
        almssWidthThreeLDE H blockTag Eorig Eaux x y z := rfl
    _ = MvPolynomial.eval (padZero m z)
        (almssInitialPolynomial H blockTag Eorig Eaux x y) := by
      simpa [zBlock_padZero_zero] using
        (almssInitialPolynomial_block_eval H blockTag Eorig Eaux x y z).symm
    _ = almssWidthThreeLDE H blockTag Eorig Eaux x y
        (zBlock m (padZero m z) 0) :=
      almssInitialPolynomial_eval H blockTag Eorig Eaux x y (padZero m z)
    _ = MvPolynomial.eval (padZero m z)
        (almssPolynomialLevel H enum blockTag Eorig Eaux hzero hone hq L x y 0) := by
      simpa [zBlock_padZero_zero] using
        (almssPolynomialLevel_eval_zero H enum blockTag Eorig Eaux hzero hone hq L x y
          (padZero m z)).symm
    _ = MvPolynomial.eval (Fin.cons (levelTag 0) (padZero m z))
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) :=
      (almssHonestMergedPolynomial_eval_level H enum blockTag Eorig Eaux hzero hone hq L x y
        levelTag 0 (padZero m z)).symm
    _ = _ := rfl

/-! ### Honest input agreement -/

/-- Slicing a complete-grid interpolant at one head coordinate leaves the interpolant of the
corresponding tail slice.  This is the finite-grid reindex and Lagrange-delta step used for
condition (7), before specializing the two grid words in the ALMSS construction. -/
theorem gridInterpolation_cons_slice {K : Type*} [Field K] [DecidableEq K]
    {m : ℕ} (H : Finset K) (a : H)
    (v : (Fin (m + 1) → H) → K) (w : (Fin m → H) → K)
    (hv : ∀ z, v (Fin.cons a z) = w z) (x : Fin m → K) :
    MvPolynomial.eval (Fin.cons (a : K) x)
        (DHK.ReedMuller.LDE.gridInterpolation H v) =
      MvPolynomial.eval x (DHK.ReedMuller.LDE.gridInterpolation H w) := by
  classical
  unfold DHK.ReedMuller.LDE.gridInterpolation
  simp only [map_sum, map_mul, MvPolynomial.eval_C,
    DHK.ReedMuller.LDE.eval_gridPointIndicator]
  let e : (Fin (m + 1) → H) ≃ (H × (Fin m → H)) :=
    { toFun := fun z => (z 0, fun i => z i.succ)
      invFun := fun z => Fin.cons z.1 z.2
      left_inv := by
        intro z
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl
      right_inv := by
        rintro ⟨a, z⟩
        rfl }
  have heta : ∀ z : Fin (m + 1) → H,
      Fin.cons (z 0) (fun i => z i.succ) = z := by
    intro z
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have hinj : Set.InjOn (id : K → K) (H : Set K) := by
    intro b _ c _ hbc
    exact hbc
  have ha : Polynomial.eval (a : K)
      (Lagrange.basis H id (a : K)) = 1 :=
    Lagrange.eval_basis_self hinj a.property
  calc
    (∑ z : Fin (m + 1) → H,
        v z * ∏ i : Fin (m + 1),
          Polynomial.eval (Fin.cons (a : K) x i)
            (Lagrange.basis H id (z i : K))) =
        ∑ q : H × (Fin m → H),
          v (Fin.cons q.1 q.2) *
            (Polynomial.eval (a : K)
              (Lagrange.basis H id (q.1 : K)) *
              ∏ i : Fin m,
                Polynomial.eval (x i)
                  (Lagrange.basis H id (q.2 i : K))) := by
      apply Fintype.sum_equiv e
      intro z
      dsimp [e]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [heta z]
    _ = ∑ q₁ : H, ∑ q₂ : Fin m → H,
          v (Fin.cons q₁ q₂) *
            (Polynomial.eval (a : K)
              (Lagrange.basis H id (q₁ : K)) *
              ∏ i : Fin m,
                Polynomial.eval (x i)
                  (Lagrange.basis H id (q₂ i : K))) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ q₂ : Fin m → H,
          w q₂ * ∏ i : Fin m,
            Polynomial.eval (x i)
              (Lagrange.basis H id (q₂ i : K)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q₂ hq₂
      rw [Finset.sum_eq_single a]
      · simp only [hv q₂, ha, one_mul]
      · intro q₁ _ hq₁a
        have hne : (q₁ : K) ≠ (a : K) := by
          intro hqa
          apply hq₁a
          exact Subtype.ext hqa
        have hz : Polynomial.eval (a : K)
            (Lagrange.basis H (id : K → K) (q₁ : K)) = 0 :=
          Lagrange.eval_basis_of_ne (F := K) (s := H) (v := (id : K → K))
            hne a.property
        simpa only [hz, zero_mul, mul_zero]
      · intro ha'
        exact absurd (Finset.mem_univ a) ha'

/-- The honest width-three interpolant agrees with the input interpolant on each original block
slice.  The proof uses the complete-grid slice identity and the explicit zero padding off the
embedded input table. -/
theorem almssWidthThreeLDE_original_slice {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] {p ell m : ℕ}
    (H : Finset K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x₀ : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (i : Fin p) (z : Fin m → K) :
    almssWidthThreeLDE H blockTag Eorig Eaux x₀ y
        (Fin.cons (blockTag i.castSucc : K) z) =
      almssInputLDE H Eorig (fun j => x₀ (finProdFinEquiv (i, j))) z := by
  unfold almssWidthThreeLDE almssWidthThreeLDEPolynomial almssInputLDE
  apply gridInterpolation_cons_slice H (blockTag i.castSucc)
    (almssWidthThreePaddedWord blockTag Eorig Eaux x₀ y)
    (almssInputGridWord H Eorig (fun j => x₀ (finProdFinEquiv (i, j)))) ?_ z
  intro w
  by_cases hw : w ∈ Finset.univ.image Eorig
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    have hpos :
        almssWidthThreePosition blockTag Eorig Eaux
            (.inl (finProdFinEquiv (i, j))) =
          Fin.cons (blockTag i.castSucc) (Eorig j) := by
      have hpair :
          ((finProdFinEquiv (i, j)).divNat, (finProdFinEquiv (i, j)).modNat) = (i, j) := by
        rw [← finProdFinEquiv_symm_apply]
        exact Equiv.symm_apply_apply finProdFinEquiv (i, j)
      have hdiv : (finProdFinEquiv (i, j)).divNat = i :=
        congrArg (fun q => q.1) hpair
      have hmod : (finProdFinEquiv (i, j)).modNat = j :=
        congrArg (fun q => q.2) hpair
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp [almssWidthThreePosition, hdiv, hmod]
      · simp [almssWidthThreePosition, hdiv, hmod]
    rw [← hpos, almssWidthThreePaddedWord_original]
    unfold almssInputGridWord
    rw [Eorig.injective.extend_apply]
  · have hnot : ¬ ∃ j, Eorig j = w := by
      rintro ⟨j, hj⟩
      exact hw (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    have hleft := almssWidthThreePaddedWord_originalPadding
      blockTag Eorig Eaux x₀ y i w hw
    change almssWidthThreePaddedWord blockTag Eorig Eaux x₀ y
        (Fin.cases (blockTag i.castSucc) w) =
      almssInputGridWord H Eorig (fun j => x₀ (finProdFinEquiv (i, j))) w
    rw [hleft]
    unfold almssInputGridWord
    rw [Function.extend_apply' _ _ _ hnot]

/-- The concrete honest oracle satisfies condition (7): its zero-th merged level agrees with each
original input LDE on the block-tag slice belonging to that input. -/
theorem almssHonestOracles_agreesWithInputs {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) :
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
    ∀ (i : Fin p) (z : Fin m → K),
      O.levelZeroRestrict levelTag (Fin.cons (blockTag i.castSucc : K) z) = O.fs i z := by
  dsimp
  intro i z
  change MvPolynomial.eval (Fin.cons (levelTag 0)
      (padZero m (Fin.cons (blockTag i.castSucc : K) z)))
      (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) =
    almssInputLDE H Eorig (fun j => x (finProdFinEquiv (i, j))) z
  rw [almssHonestMergedPolynomial_eval_level]
  have hzeroIndex : (↑(0 : Fin (mPrime m + 2)) : ℕ) = 0 := rfl
  rw [hzeroIndex]
  rw [almssPolynomialLevel_eval_zero]
  simpa [zBlock_padZero_zero] using
    (almssWidthThreeLDE_original_slice H blockTag Eorig Eaux x y i z)

/-- The complete-grid width-three interpolant vanishes on every head slice not used by an
original or auxiliary block.  This is the zero-filled part of the canonical table `P(L, x₁,…,x_p)`
that the expanded condition-(4) rows check. -/
theorem almssWidthThreeLDE_unused_head_slice {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (c : Fin h) (hc : ¬ ∃ i : Fin (p + 1), blockTag i = enum c)
    (z : Fin m → K) :
    almssWidthThreeLDE H blockTag Eorig Eaux x y
        (Fin.cons (enum c : K) z) = 0 := by
  have hslice :
      ∀ q : Fin m → H,
        almssWidthThreePaddedWord blockTag Eorig Eaux x y
          (Fin.cons (enum c) q) = 0 := by
    intro q
    unfold almssWidthThreePaddedWord
    apply Function.extend_apply'
    intro hex
    rcases hex with ⟨v, hv⟩
    cases v with
    | inl j =>
        let bc := finProdFinEquiv.symm j
        have htag : blockTag bc.1.castSucc = enum c := congrFun hv 0
        exact hc ⟨bc.1.castSucc, htag⟩
    | inr rj =>
        have htag : blockTag (Fin.last p) = enum c := congrFun hv 0
        exact hc ⟨Fin.last p, htag⟩
  unfold almssWidthThreeLDE almssWidthThreeLDEPolynomial
  rw [gridInterpolation_cons_slice H (enum c)
    (almssWidthThreePaddedWord blockTag Eorig Eaux x y) (fun _ => 0) hslice z]
  simp [DHK.ReedMuller.LDE.gridInterpolation]

/-- **Conditions (1)–(7) of the proof of Lemma 5.6**, the list of facts the verdict function must
verify about its oracles. The parameters keep the concrete interpolation grid, width-three
embeddings, and verifier input `L`; condition (3) must use that particular Rule-Zero system, not
an arbitrary recurrence sequence. `levelTag` selects the merged-polynomial levels, while
`blockTag` selects the `p` original blocks and the auxiliary block in `f`.

The paper records that `P(L, x₁,…,x_p)` is the *only* function satisfying all of them; that
uniqueness claim is the modified-soundness content of the lemma and is not part of this
structure.

Each field transcribes one of the paper's conditions. -/
structure AlmssChecks (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    (p ell h m : ℕ) (H : Finset K) (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m) : Prop where
  /-- **(1)** `g` is a polynomial of degree at most `d`, `g|lines` is the restriction of `g` to
  lines, and `g|curves` is the restriction of `g` to curves.

  "Restriction to lines/curves" is spelled out as: the returned coefficient vector, read as the
  univariate polynomial it lists, agrees with `t ↦ g(line(t))` resp. `t ↦ g(curve(t))`. -/
  lowDegree : IsPolyWithBounds O.g (dParam h m) (fun _ => dParam h m)
  /-- **(1)**, lines part. -/
  lines_restrict : ∀ (l : AlmssLine K m) (t : K),
    ∑ j : Fin (dParam h m), O.glines l j * t ^ (j : ℕ) = O.g (lineEval l t)
  /-- **(1)**, curves part. -/
  curves_restrict : ∀ (C : AlmssCurve K h m) (t : K),
    ∑ j : Fin (ellPP h m), O.gcurves C j * t ^ (j : ℕ) = O.g (curveEval C t)
  /-- **(2)** the degree of `g` in its first variable is at most `m'+1`. -/
  firstVarDegree : IsPolyWithBounds O.g (dParam h m)
    (fun j => if j = 0 then mPrime m + 1 else dParam h m)
  /-- **(3)** for `i ∈ {1,…,m'+1}`, `g_i` is computed from `g_{i-1}` by the rule `(𝓡_{i-1})`.
  The recurrence is tied to the concrete grid enumeration, constraint-table
  low-degree extension, initial polynomial, and merged levels used by this verifier input. -/
  rules : ∃ S : RuleSequence K h m,
    S.ζ = (fun i => (enum i : K)) ∧
    S.Lhat = almssConstraintTableLhat H
      (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L) ∧
    S.f = O.levelZeroRestrict levelTag ∧
    ∀ (i : ℕ) (hi : i ≤ mPrime m + 1),
      S.g i = O.level levelTag ⟨i, by omega⟩
  /-- **(4)** `g_{m'+1}` is identically zero. -/
  finalZero : ∀ u, O.level levelTag ⟨mPrime m + 1, by omega⟩ u = 0
  /-- **(5)** `g₀` is a polynomial of degree `0` in all but its first `m+1` variables. -/
  levelZeroDegree : IsPolyWithBounds (O.level levelTag 0) (dParam h m)
    (fun j => if (j : ℕ) < m + 1 then dParam h m else 0)
  /-- **Corrected (6)** `f(x) = g₀(x, 0⋯0)` has degree at most `h−1` in every variable. The
  printed first-variable bound `p` is incompatible with Rule Zero's full-grid Booleanity check;
  see `ERRATA.md` E40. -/
  restrictDegree : IsPolyWithBounds (O.levelZeroRestrict levelTag) (dParam h m)
    (fun _ => h - 1)
  /-- **(7)** `f(ζ_i, ·) = f_i(·)` for every `i ∈ {1,…,p}`. -/
  agreesWithInputs : ∀ (i : Fin p) (x : Fin m → K),
    O.levelZeroRestrict levelTag (Fin.cons (blockTag i.castSucc : K) x) = O.fs i x
  /-- **Expanded (6)** every head slice not occupied by an original or auxiliary block is zero;
  this is the complete-grid padding needed for the uniqueness sentence. -/
  headPadding : ∀ (c : Fin h),
    (¬ ∃ i : Fin (p + 1), blockTag i = enum c) →
      ∀ (z : Fin m → K),
        O.levelZeroRestrict levelTag (Fin.cons (enum c : K) z) = 0
  /-- The `0`-padding checks of the proof of Lemma 5.6, which the paper stresses exist only to
  guarantee the *modified* notion of soundness. -/
  padding : O.padding_ok

/-- The honest oracle tuple satisfies all seven checks whenever the underlying width-three
assignment satisfies the original linear instance.  This is the concrete completeness witness
used for the verifier's condition rows. -/
theorem almssHonestChecks_of_sat {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K) (hh : 0 < h)
    (hsat : AlmssWidthThreeSat hq L x y) :
    AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L
      (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) := by
  obtain ⟨hLow, hLines, hCurves⟩ :=
    almssHonestOracles_conditionOne H enum blockTag Eorig Eaux hzero hone hq L x y levelTag hh
  refine
    { lowDegree := hLow
      lines_restrict := hLines
      curves_restrict := hCurves
      firstVarDegree := ?_
      rules := ?_
      finalZero := ?_
      levelZeroDegree := ?_
      restrictDegree := ?_
      agreesWithInputs := ?_
      headPadding := ?_
      padding := True.intro }
  · simpa using
      (almssHonestOracles_firstVarDegree H enum blockTag Eorig Eaux hzero hone hq L x y levelTag hh)
  · obtain ⟨S, hSζ, hSLhat, hSf, hSg⟩ :=
      almssHonestOracles_rules H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
    refine ⟨S, hSζ, hSLhat, ?_, ?_⟩
    · rw [hSf]
      rfl
    · intro i hi
      rw [hSg i hi]
      rfl
  · simpa using
      (almssHonestOracles_finalZero H enum blockTag Eorig Eaux hzero hone hq L x y levelTag hsat)
  · simpa using
      (almssHonestOracles_levelZeroDegree H enum blockTag Eorig Eaux hzero hone hq L x y levelTag hh)
  · simpa using
      (almssHonestOracles_restrictDegree H enum blockTag Eorig Eaux hzero hone hq L x y levelTag hh)
  · simpa using
      (almssHonestOracles_agreesWithInputs H enum blockTag Eorig Eaux hzero hone hq L x y levelTag)
  · intro c hc z
    change MvPolynomial.eval (Fin.cons (levelTag 0)
        (padZero m (Fin.cons (enum c : K) z)))
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) = 0
    rw [almssHonestMergedPolynomial_eval_level]
    have hzeroIndex : (↑(0 : Fin (mPrime m + 2)) : ℕ) = 0 := rfl
    rw [hzeroIndex]
    rw [almssPolynomialLevel_eval_zero]
    simpa [zBlock_padZero_zero] using
      (almssWidthThreeLDE_unused_head_slice H enum blockTag Eorig Eaux x y c hc z)

namespace AlmssChecks

/-- The corrected condition-(2) barycentric equation holds on the sampled curve nodes.  The
first-coordinate degree bound is applied before the curve values are binaryized; `hpoint` is the
only transport needed to identify the curve answer with the sampled ambient point. -/
theorem conditionTwoCurve_sum_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (alpha : Fin (mPrime m + 3) ↪ K) (tail : Fin (mPrime m) → K)
    (A : AlmssQueryAddresses K p h m)
    (parameters : Fin (mPrime m + 3) → K)
    (hpoint : ∀ j : Fin (mPrime m + 3),
      curveEval A.2.2.2 (parameters j) = Fin.cons (alpha j) tail) :
    ∑ j : Fin (mPrime m + 3), PCP.ABSSW.weightedBarycentricCoefficient alpha j *
        O.g (curveEval A.2.2.2 (parameters j)) = 0 := by
  have haxis := isPolyWithBounds_axis_barycentric_sum_eq_zero O.g (dParam h m)
    (fun i => if i = 0 then mPrime m + 1 else dParam h m) C.firstVarDegree
    (0 : Fin (mPrime m + 1)) (mPrime m + 1) (by simp) alpha
    (Fin.cons (0 : K) tail)
  have hupdate : ∀ j : Fin (mPrime m + 3),
      Function.update (Fin.cons (0 : K) tail) (0 : Fin (mPrime m + 1))
          (alpha j) = (Fin.cons (alpha j) tail : Fin (mPrime m + 1) → K) := by
    intro j
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Function.update]
  calc
    (∑ j : Fin (mPrime m + 3), PCP.ABSSW.weightedBarycentricCoefficient alpha j *
        O.g (curveEval A.2.2.2 (parameters j))) =
        ∑ j : Fin (mPrime m + 3), PCP.ABSSW.weightedBarycentricCoefficient alpha j *
          O.g (Fin.cons (alpha j) tail) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hpoint]
    _ = ∑ j : Fin (mPrime m + 3), PCP.ABSSW.weightedBarycentricCoefficient alpha j *
        O.g (Function.update (Fin.cons (0 : K) tail) (0 : Fin (mPrime m + 1))
          (alpha j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hupdate]
    _ = 0 := haxis

/-- The binary response row for condition (2) is satisfied by every `AlmssChecks` oracle tuple
whose curve passes through the sampled first-coordinate nodes. -/
theorem conditionTwoProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (alpha : Fin (mPrime m + 3) ↪ K) (tail : Fin (mPrime m) → K)
    (A : AlmssQueryAddresses K p h m)
    (parameters : Fin (mPrime m + 3) → K)
    (hpoint : ∀ j : Fin (mPrime m + 3),
      curveEval A.2.2.2 (parameters j) = Fin.cons (alpha j) tail)
    (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
      almssProofRow (almssConditionTwoProofRow alpha parameters) a r *
        almssQueryAnswers hh A O a r) j = 0 := by
  have hresponse := almssCurveCombinationProofRow_sum hh
    (fun i => PCP.ABSSW.weightedBarycentricCoefficient alpha i) parameters A O
    (C.curves_restrict A.2.2.2)
  have hzero' := conditionTwoCurve_sum_honest enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C alpha tail A parameters hpoint
  calc
    bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
        almssProofRow (almssConditionTwoProofRow alpha parameters) a r *
          almssQueryAnswers hh A O a r) j =
        bits b (∑ i : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            O.g (curveEval A.2.2.2 (parameters i))) j := by
      rw [show almssConditionTwoProofRow alpha parameters =
          almssCurveCombinationProofRow
            (fun i => PCP.ABSSW.weightedBarycentricCoefficient alpha i) parameters by
        rfl]
      rw [hresponse]
    _ = 0 := by rw [hzero']; simp [bits]

/-- The sampled condition-(3) curve values satisfy the RuleStep recurrence.  The curve is only
evaluated at the designated batch nodes; no equation is assumed at an unqueried address. -/
theorem ruleStepBatchPoint_value {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (enum : Fin h → K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m)
    (i : Fin (mPrime m)) (q : Fin (h + 1)) :
    O.g (almssRuleStepBatchPoint levelTag enum r (i, q)) =
      (if hq : q = 0 then
        O.level levelTag ⟨(i : ℕ) + 2, by omega⟩ r.common
      else
        O.level levelTag ⟨(i : ℕ) + 1, by omega⟩
          (Function.update r.common i (enum (q.pred hq)))) := by
  have hi2 : almssLevelIndex ((i : ℕ) + 2) (by omega) =
      (⟨(i : ℕ) + 2, by omega⟩ : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  have hi1 : almssLevelIndex ((i : ℕ) + 1) (by omega) =
      (⟨(i : ℕ) + 1, by omega⟩ : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  refine Fin.cases ?_ (fun j => ?_) q
  · simp [almssRuleStepBatchPoint, AlmssOracles.level, hi2, hi1]
  · simp [almssRuleStepBatchPoint, AlmssOracles.level, hi2, hi1]

/-- The field-valued condition-(3) equation obtained from the concrete RuleStep row. -/
theorem ruleStepCurve_sum_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (r : AlmssBatchRandomness K m)
    (A : AlmssQueryAddresses K p h m) (i : Fin (mPrime m))
    (parameters : Fin (h + 1) → K)
    (hpoint : ∀ q : Fin (h + 1),
      curveEval A.2.2.2 (parameters q) =
        almssRuleStepBatchPoint levelTag (fun j => (enum j : K)) r (i, q)) :
    ∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
      O.g (curveEval A.2.2.2 (parameters q)) = 0 := by
  obtain ⟨S, hSζ, _hSLhat, _hSf, hSg⟩ := C.rules
  have hstep := S.rule_step i r.common
  rw [hSζ, hSg ((i : ℕ) + 2) (by omega), hSg ((i : ℕ) + 1) (by omega)] at hstep
  have hcancel := almssRuleStepWeights_sum_eq_zero
    (u := r.common) (i := i) (ζ := fun j => (enum j : K))
    (gi := O.level levelTag ⟨(i : ℕ) + 1, by omega⟩)
    (gsucc := O.level levelTag ⟨(i : ℕ) + 2, by omega⟩) hstep
  calc
    (∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
        O.g (curveEval A.2.2.2 (parameters q))) =
        ∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
          O.g (almssRuleStepBatchPoint levelTag (fun j => (enum j : K)) r (i, q)) := by
      apply Finset.sum_congr rfl
      intro q hq'
      rw [hpoint q]
    _ = ∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
        (if hq' : q = 0 then
          O.level levelTag ⟨(i : ℕ) + 2, by omega⟩ r.common
        else
          O.level levelTag ⟨(i : ℕ) + 1, by omega⟩
            (Function.update r.common i (enum (q.pred hq')))) := by
      apply Finset.sum_congr rfl
      intro q hq'
      rw [ruleStepBatchPoint_value]
    _ = 0 := hcancel

/-- The binary condition-(3) response row is honest after the curve has been interpolated through
the designated RuleStep nodes. -/
theorem ruleStepProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (i : Fin (mPrime m)) (A : AlmssQueryAddresses K p h m)
    (hpoint : ∀ q : Fin (h + 1),
      curveEval A.2.2.2 (scalar (almssRuleStepBatchNode i q)) =
        almssRuleStepBatchPoint levelTag (fun j => (enum j : K)) r (i, q))
    (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
      almssProofRow (almssRuleStepProofRow scalar r.common i) a s *
        almssQueryAnswers hh A O a s) j = 0 := by
  have hresponse := almssCurveCombinationProofRow_sum hh
    (almssRuleStepWeights r.common i)
    (fun q => scalar (almssRuleStepBatchNode i q)) A O
    (C.curves_restrict A.2.2.2)
  have hzero' := ruleStepCurve_sum_honest enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C r A i
    (fun q => scalar (almssRuleStepBatchNode i q)) hpoint
  calc
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssRuleStepProofRow scalar r.common i) a s *
          almssQueryAnswers hh A O a s) j =
        bits b (∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
          O.g (curveEval A.2.2.2 (scalar (almssRuleStepBatchNode i q)))) j := by
      rw [show almssRuleStepProofRow scalar r.common i =
          almssCurveCombinationProofRow (almssRuleStepWeights r.common i)
            (fun q => scalar (almssRuleStepBatchNode i q)) by rfl]
      rw [hresponse]
    _ = 0 := by rw [hzero']; simp [bits]

/-- The condition-(4) singleton batch node is the final merged level at the recycled ambient
vector. -/
theorem conditionFourBatchPoint_value {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m) :
    O.g (almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      almssConditionFourBatchNode) =
      O.level levelTag ⟨mPrime m + 1, by omega⟩ r.common := by
  have hi : almssLevelIndex (mPrime m + 1) (by omega) =
      (⟨mPrime m + 1, by omega⟩ : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  simp [almssBatchPoint, almssConditionFourBatchNode, AlmssOracles.level, hi]

/-- The binary condition-(4) response row is honest after the curve passes through its singleton
final-level node. -/
theorem conditionFourProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (A : AlmssQueryAddresses K p h m) (parameter : K)
    (hpoint : curveEval A.2.2.2 parameter =
      almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
        nodesTwo nodesFirst nodesRestrict r almssConditionFourBatchNode)
    (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
      almssProofRow (almssConditionFourProofRow parameter) a s *
        almssQueryAnswers hh A O a s) j = 0 := by
  have hcurve : O.g (curveEval A.2.2.2 parameter) = 0 := by
    rw [hpoint]
    rw [conditionFourBatchPoint_value]
    exact C.finalZero r.common
  have hresponse := almssCurveCombinationProofRow_sum hh
    (fun _ : Fin 1 => 1) (fun _ => parameter) A O
    (C.curves_restrict A.2.2.2)
  calc
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssConditionFourProofRow parameter) a s *
          almssQueryAnswers hh A O a s) j =
        bits b (∑ q : Fin 1, (1 : K) * O.g (curveEval A.2.2.2 parameter)) j := by
      rw [show almssConditionFourProofRow parameter =
          almssCurveCombinationProofRow (fun _ : Fin 1 => 1) (fun _ => parameter) by rfl]
      rw [hresponse]
    _ = 0 := by simp [hcurve, bits]

/-- The condition-(5) two-node batch point reads the level-zero oracle on the indicated tail
coordinate. -/
theorem conditionFiveBatchPoint_value {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m)
    (c : Fin (3 * m + 7)) (q : Fin 2) :
    O.g (almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      (almssConditionFiveBatchNode c q)) =
      O.level levelTag 0
        (Function.update r.common (almssBatchTailCoord c)
          (almssAffineScalar r nodesTwo q)) := by
  change O.g (almssConditionFiveBatchPoint levelTag nodesTwo r (c, q)) = _
  have hi : almssLevelIndex 0 (by omega) =
      (0 : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  have hlevel : levelTag (almssLevelIndex 0 (by omega)) = levelTag 0 := by
    rw [hi]
  simp only [almssConditionFiveBatchPoint, AlmssOracles.level]
  rw [hlevel]

/-- The field-valued condition-(5) equation follows from the degree-zero tail bound before the
curve response is converted to binary coordinates. -/
theorem conditionFiveCurve_sum_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (r : AlmssBatchRandomness K m)
    (nodesTwo : Fin 2 → K) (hnodes : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (A : AlmssQueryAddresses K p h m) (c : Fin (3 * m + 7))
    (parameters : Fin 2 → K)
    (hpoint : ∀ q : Fin 2,
      curveEval A.2.2.2 (parameters q) =
        almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
          nodesTwo nodesFirst nodesRestrict r (almssConditionFiveBatchNode c q)) :
    ∑ q : Fin 2, (if q = 0 then 1 else -1) *
      O.g (curveEval A.2.2.2 (parameters q)) = 0 := by
  let alpha : Fin 2 ↪ K :=
    ⟨almssAffineScalar r nodesTwo, almssAffineScalar_injective r nodesTwo hnodes⟩
  have hcoord : m + 1 ≤ (almssBatchTailCoord c : ℕ) := by
    simp [almssBatchTailCoord]
  have hnot : ¬ ((almssBatchTailCoord c : Fin (mPrime m)) : ℕ) < m + 1 := by
    omega
  have hd : (if ((almssBatchTailCoord c : Fin (mPrime m)) : ℕ) < m + 1 then
      dParam h m else 0) ≤ 0 := by
    simp [hnot]
  have haxis := isPolyWithBounds_axis_two_difference_eq_zero
    (F := O.level levelTag 0) (dtot := dParam h m)
    (dind := fun i => if (i : ℕ) < m + 1 then dParam h m else 0)
    C.levelZeroDegree (almssBatchTailCoord c) r.common alpha hd
  have hcurve : ∀ q : Fin 2,
      O.g (curveEval A.2.2.2 (parameters q)) =
        O.level levelTag 0
          (Function.update r.common (almssBatchTailCoord c)
            (almssAffineScalar r nodesTwo q)) := by
    intro q
    rw [hpoint q]
    exact conditionFiveBatchPoint_value levelTag
      (fun i => (blockTag i : K)) (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict
      r O c q
  rw [show (∑ q : Fin 2, (if q = 0 then 1 else -1) *
      O.g (curveEval A.2.2.2 (parameters q))) =
      O.g (curveEval A.2.2.2 (parameters 0)) -
        O.g (curveEval A.2.2.2 (parameters 1)) by
    rw [Fin.sum_univ_two]
    simp
    ring]
  rw [hcurve 0, hcurve 1]
  exact haxis

/-- The binary condition-(5) response row is honest after the curve passes through both sampled
tail-coordinate nodes. -/
theorem conditionFiveProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (nodesTwo : Fin 2 → K) (hnodes : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (c : Fin (3 * m + 7)) (A : AlmssQueryAddresses K p h m)
    (hpoint : ∀ q : Fin 2,
      curveEval A.2.2.2 (scalar (almssConditionFiveBatchNode c q)) =
        almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
          nodesTwo nodesFirst nodesRestrict r (almssConditionFiveBatchNode c q))
    (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
      almssProofRow (almssConditionFiveProofRow scalar c) a s *
        almssQueryAnswers hh A O a s) j = 0 := by
  have hresponse := almssCurveCombinationProofRow_sum hh
    (fun q : Fin 2 => if q = 0 then 1 else -1)
    (fun q => scalar (almssConditionFiveBatchNode c q)) A O
    (C.curves_restrict A.2.2.2)
  have hzero' := conditionFiveCurve_sum_honest enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C r nodesTwo hnodes nodesFirst nodesRestrict A
    c (fun q => scalar (almssConditionFiveBatchNode c q))
    (fun q => hpoint q)
  calc
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssConditionFiveProofRow scalar c) a s *
          almssQueryAnswers hh A O a s) j =
        bits b (∑ i : Fin 2, (if i = 0 then 1 else -1) *
          O.g (curveEval A.2.2.2 (scalar (almssConditionFiveBatchNode c i)))) j := by
      rw [show almssConditionFiveProofRow scalar c =
          almssCurveCombinationProofRow
            (fun q : Fin 2 => if q = 0 then 1 else -1)
            (fun q => scalar (almssConditionFiveBatchNode c q)) by rfl]
      simpa only using congrArg (fun z => bits b z j) hresponse
    _ = 0 := by rw [hzero']; simp [bits]

/-- The condition-(6) batch point reads the level-zero oracle on the selected first-coordinate
axis.  The `h+1` node index is kept in the batch carrier; only the interpolation row below
uses the degree-theoretic presentation `Fin (h - 1 + 2)`. -/
theorem conditionSixBatchPoint_value {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m)
    (c : Fin (m + 1)) (q : Fin (h + 1)) :
    O.g (almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      (almssConditionSixBatchNode c q)) =
      O.levelZeroRestrict levelTag
        (Function.update (almssBatchPrefix r (by
          simp only [mPrime]
          omega)) c (almssAffineScalar r nodesRestrict q)) := by
  change O.g (almssConditionSixBatchPoint levelTag nodesRestrict r (c, q)) = _
  have hi : almssLevelIndex 0 (by omega) =
      (0 : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  have hlevel : levelTag (almssLevelIndex 0 (by omega)) = levelTag 0 := by
    rw [hi]
  simp [almssConditionSixBatchPoint, AlmssOracles.levelZeroRestrict,
    AlmssOracles.level, hlevel]

/-- The field-valued condition-(6) equation is the top-coefficient identity for the corrected
complete `h+1` grid.  The axis degree bound is applied directly to `levelZeroRestrict`, before
any curve value is converted to a binary coordinate. -/
theorem conditionSixCurve_sum_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (alpha : Fin (h - 1 + 2) ↪ K) (tail : Fin (m + 1) → K)
    (c : Fin (m + 1)) (A : AlmssQueryAddresses K p h m)
    (parameters : Fin (h - 1 + 2) → K)
    (hpoint : ∀ q : Fin (h - 1 + 2),
      curveEval A.2.2.2 (parameters q) =
        Fin.cons (levelTag 0)
          (padZero m (Function.update tail c (alpha q)))) :
    ∑ q : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient alpha q *
        O.g (curveEval A.2.2.2 (parameters q)) = 0 := by
  have haxis := isPolyWithBounds_axis_barycentric_sum_eq_zero
    (F := O.levelZeroRestrict levelTag) (dtot := dParam h m)
    (dind := fun _ : Fin (m + 1) => h - 1) C.restrictDegree c (h - 1)
    (by simp) alpha tail
  have hcurve : ∀ q : Fin (h - 1 + 2),
      O.g (curveEval A.2.2.2 (parameters q)) =
        O.levelZeroRestrict levelTag
          (Function.update tail c (alpha q)) := by
    intro q
    rw [hpoint q]
    rfl
  rw [show (∑ q : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient alpha q *
        O.g (curveEval A.2.2.2 (parameters q))) =
      ∑ q : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha q *
          O.levelZeroRestrict levelTag
            (Function.update tail c (alpha q)) by
    apply Finset.sum_congr rfl
    intro q hq'
    rw [hcurve q]]
  exact haxis

/-- The binary condition-(6) row is the same complete interpolation equation after curve
readback.  Its `h+1` nodes and the active coordinate remain explicit in the theorem statement. -/
theorem conditionSixProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (alpha : Fin (h - 1 + 2) ↪ K) (tail : Fin (m + 1) → K)
    (c : Fin (m + 1)) (A : AlmssQueryAddresses K p h m)
    (parameters : Fin (h - 1 + 2) → K)
    (hpoint : ∀ q : Fin (h - 1 + 2),
      curveEval A.2.2.2 (parameters q) =
        Fin.cons (levelTag 0)
          (padZero m (Function.update tail c (alpha q))))
    (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
      almssProofRow (almssConditionSixProofRow alpha parameters) a s *
        almssQueryAnswers hh A O a s) j = 0 := by
  have hresponse := almssCurveCombinationProofRow_sum hh
    (fun q => PCP.ABSSW.weightedBarycentricCoefficient alpha q) parameters A O
    (C.curves_restrict A.2.2.2)
  have hzero' := conditionSixCurve_sum_honest enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C alpha tail c A parameters hpoint
  calc
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssConditionSixProofRow alpha parameters) a s *
          almssQueryAnswers hh A O a s) j =
        bits b (∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            O.g (curveEval A.2.2.2 (parameters i))) j := by
      rw [show almssConditionSixProofRow alpha parameters =
          almssCurveCombinationProofRow
            (fun i => PCP.ABSSW.weightedBarycentricCoefficient alpha i) parameters by
        rfl]
      rw [hresponse]
    _ = 0 := by rw [hzero']; simp [bits]

/-- **Conditions (3) and (4), propagated back to the Rule-Zero grid.** Once the recurrence is
tied to the concrete merged levels, final-level vanishing implies that `g₁` vanishes throughout
the interpolation grid. This is the first “working one's way upwards” implication in
the proof of Lemma 5.6, and is the exact sum-check fact used before Rule Zero is decoded. -/
theorem levelOne_zeroOnGrid [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell h m : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) :
    ∀ u ∈ PCP.BGHSV04.nodeTailSet (m := mPrime m) (fun i => (enum i : K)) 0,
      O.level levelTag ⟨1, by omega⟩ u = 0 := by
  obtain ⟨S, hSζ, _hSLhat, _hSf, hSg⟩ := C.rules
  have hh : h ≤ Fintype.card K := by
    calc
      h = H.card := by simpa using Fintype.card_congr enum
      _ ≤ Fintype.card K := H.card_le_univ
  have hfinal : ∀ u, S.g (mPrime m + 1) u = 0 := by
    intro u
    rw [hSg (mPrime m + 1) (by omega)]
    exact C.finalZero u
  have hgrid := (RuleSequence.finalZero_iff_initialZeroOnGrid S hh).mp hfinal
  intro u hu
  have huS : u ∈ PCP.BGHSV04.nodeTailSet (m := mPrime m) S.ζ 0 := by
    simpa only [hSζ] using hu
  rw [← hSg 1 (by omega)]
  exact hgrid u huS

/-- **Conditions (3)--(7), decoded to a satisfying input tuple.** The concrete recurrence and
final-zero check yield Rule-Zero vanishing; Rule Zero makes the grid table Boolean and enforces
the concrete width-three table; arbitrary-table extraction then gives an `F₂` prefix assignment.
Condition (7) identifies its original coordinates with the values read from the `p` input
oracles at their designated tail positions. -/
theorem exists_widthThreeSat_and_input_agreement [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) :
    ∃ (x : Fin (p * ell) → ZMod 2)
        (y : Fin (p * ell) → Fin (p * ell) → ZMod 2),
      AlmssWidthThreeSat hq L x y ∧
        ∀ j : Fin (p * ell),
          algebraMap (ZMod 2) K (x j) =
            O.fs (finProdFinEquiv.symm j).1
              (fun k => (Eorig (finProdFinEquiv.symm j).2 k : K)) := by
  obtain ⟨S, hSζ, hSLhat, hSf, hSg⟩ := C.rules
  let f : (Fin (m + 1) → K) → K := O.levelZeroRestrict levelTag
  let fGrid : (Fin (m + 1) → H) → K := fun z => f (fun j => (z j : K))
  let g₁ : (Fin (mPrime m) → K) → K := O.level levelTag ⟨1, by omega⟩
  have hg0 : S.g 0 = fun u => f (zBlock m u 0) := by
    funext u
    rw [S.g_zero, hSf]
  have hg1 : S.g 1 = g₁ := hSg 1 (by omega)
  have hrule : RuleZero m
      (almssConstraintTableLhat H
        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L))
      (fun u => f (zBlock m u 0)) g₁ := by
    simpa only [hSLhat, hg0, hg1] using S.rule_zero
  have hlevelOne := levelOne_zeroOnGrid enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C
  have hsplit : ∀ (z : Fin 4 → Fin (m + 1) → H) (alpha : Fin 4 → H),
      g₁ (ruleZeroPoint (fun i j => (z i j : K)) (fun i => (alpha i : K))) = 0 :=
    (nodeTailSet_zero_iff_ruleZeroGrid H enum g₁).mp hlevelOne
  have htableBool := (ruleZero_gridZero_iff_tableSat H
    (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
    hzero hone f g₁ hrule).mp hsplit
  have htable : ∀ key ∈
      almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L,
      almssConstraintSum fGrid key = 0 := by
    intro key hkey
    simpa only [almssConstraintSum, fGrid] using htableBool.1 key hkey
  have hbool : ∀ z, fGrid z ^ 2 - fGrid z = 0 := by
    intro z
    exact htableBool.2 z
  obtain ⟨x, y, hsat, hx, _hy⟩ :=
    exists_almssWidthThreeSat_of_constraintTable blockTag Eorig Eaux
      hzero hone hq L fGrid htable hbool
  refine ⟨x, y, hsat, ?_⟩
  intro j
  let bc := finProdFinEquiv.symm j
  calc
    algebraMap (ZMod 2) K (x j) =
        fGrid (almssWidthThreePosition blockTag Eorig Eaux (.inl j)) := hx j
    _ = O.levelZeroRestrict levelTag
        (Fin.cons (blockTag bc.1.castSucc : K) (fun k => (Eorig bc.2 k : K))) := by
      apply congrArg (O.levelZeroRestrict levelTag)
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;>
        simp [almssWidthThreePosition, bc]
    _ = O.fs bc.1 (fun k => (Eorig bc.2 k : K)) :=
      C.agreesWithInputs bc.1 (fun k => (Eorig bc.2 k : K))

/-! The sampled Rule-Zero row is zero on an honest oracle tuple. -/

/-- The five sampled Rule-Zero curve points read the successor value at node `0` and the four
`g₀` values used by `(R₀)`. -/
theorem ruleZeroBatchPoint_value {K : Type*} [Field K]
    {p h m : ℕ} (levelTag : Fin (mPrime m + 2) ↪ K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m) (q : Fin 5) :
    O.g (almssRuleZeroBatchPoint levelTag r q) =
      if hq : q = 0 then
        O.level levelTag ⟨1, by omega⟩ r.common
      else
        O.level levelTag ⟨0, by omega⟩
          (padZero m (zBlock m r.common (q.pred hq))) := by
  have hi1 : almssLevelIndex 1 (by omega) = (1 : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  have hi0 : almssLevelIndex 0 (by omega) = (0 : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  refine Fin.cases ?_ (fun i => ?_) q
  · simp [almssRuleZeroBatchPoint, AlmssOracles.level, hi1]
  · simp [almssRuleZeroBatchPoint, AlmssOracles.level, hi0]

/-- The mixed binary Rule-Zero row is satisfied by the honest response after the batching curve
has been interpolated through its five designated nodes.  The `zeroOneCheckₗ` term is kept as an
explicit `F₂`-linear map rather than being folded into the K-linear response matrix. -/
theorem ruleZeroCurveRow_honest {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (A : AlmssQueryAddresses K p h m)
    (hpoint : ∀ q : Fin 5,
      curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode q)) =
        almssRuleZeroBatchPoint levelTag r q) (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssRuleZeroCurveRowBits b (alphaCoord m r.common)
          (almssConstraintTableLhat H
            (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
            (fun i => alphaCoord m r.common i.castSucc)
            (fun i => zBlock m r.common i.castSucc))
          (fun q => scalar (almssRuleZeroBatchNode q)) j z *
          almssResponseBits b (almssQueryAnswers hh A O) z = 0 := by
  rw [almssRuleZeroCurveRowBits_sum]
  have hcurve (q : Fin 5) :
      ∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
          (scalar (almssRuleZeroBatchNode q)) ^ (r' : ℕ) =
        O.g (curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode q))) :=
    C.curves_restrict A.2.2.2 (scalar (almssRuleZeroBatchNode q))
  have hvalue (q : Fin 5) :
      O.g (curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode q))) =
        if hq' : q = 0 then
          O.level levelTag ⟨1, by omega⟩ r.common
        else
          O.level levelTag ⟨0, by omega⟩
            (padZero m (zBlock m r.common (q.pred hq'))) := by
    rw [hpoint q]
    exact ruleZeroBatchPoint_value levelTag r O q
  obtain ⟨S, hSζ, hSLhat, hSf, hSg⟩ := C.rules
  have hg0 (z : Fin (m + 1) → K) :
      S.g 0 (padZero m z) = O.levelZeroRestrict levelTag z := by
    rw [S.g_zero, hSf, zBlock_padZero_zero]
  have hrule := S.rule_zero r.common
  have hrule' :
      O.level levelTag ⟨1, by omega⟩ r.common =
        (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            O.levelZeroRestrict levelTag (zBlock m r.common i.castSucc)) *
            (almssConstraintTableLhat H
              (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
              (fun i => alphaCoord m r.common i.castSucc)
              (fun i => zBlock m r.common i.castSucc)) +
          alphaCoord m r.common 3 *
            (O.levelZeroRestrict levelTag (zBlock m r.common 3) ^ 2 -
              O.levelZeroRestrict levelTag (zBlock m r.common 3)) := by
    calc
      O.level levelTag ⟨1, by omega⟩ r.common = S.g 1 r.common := by
        rw [hSg 1 (by omega)]
      _ = (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            S.g 0 (padZero m (zBlock m r.common i.castSucc))) *
            S.Lhat (fun i => alphaCoord m r.common i.castSucc)
              (fun i => zBlock m r.common i.castSucc) +
          alphaCoord m r.common 3 *
            (S.g 0 (padZero m (zBlock m r.common 3)) ^ 2 -
              S.g 0 (padZero m (zBlock m r.common 3))) := hrule
      _ = _ := by
        rw [hSLhat]
        simp_rw [hg0]

  have hdef :
      (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
          (∑ r' : Fin (ellPP h m),
            O.gcurves A.2.2.2 r' *
              (scalar (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))) ^
                (r' : ℕ))) *
          (almssConstraintTableLhat H
            (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
            (fun i => alphaCoord m r.common i.castSucc)
            (fun i => zBlock m r.common i.castSucc)) +
        alphaCoord m r.common 3 * zeroOneCheckₗ K
          (∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
            (scalar (almssRuleZeroBatchNode 4)) ^ (r' : ℕ)) -
        ∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
          (scalar (almssRuleZeroBatchNode 0)) ^ (r' : ℕ) = 0 := by
    have hfirst :
        (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            (∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
              (scalar (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))) ^
                (r' : ℕ))) =
          ∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            O.g (curveEval A.2.2.2
              (scalar (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i))))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcurve (Fin.castSucc (Fin.succ i))]
    have hfirstValue :
        (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            O.g (curveEval A.2.2.2
              (scalar (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))))) =
          ∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            O.levelZeroRestrict levelTag
              (zBlock m r.common i.castSucc) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hvalue (Fin.castSucc (Fin.succ i))]
      have hne : (Fin.castSucc (Fin.succ i) : Fin 5) ≠ 0 := by
        intro hz
        have hz' := congrArg Fin.val hz
        simp at hz'
      simp only [dite_eq_right hne]
      rfl
    have hfour :
        zeroOneCheckₗ K
            (∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
              (scalar (almssRuleZeroBatchNode 4)) ^ (r' : ℕ)) =
          zeroOneCheckₗ K
            (O.g (curveEval A.2.2.2
              (scalar (almssRuleZeroBatchNode 4)))) := by
      rw [hcurve 4]
    have h4ne : (4 : Fin 5) ≠ 0 := by omega
    have hvalue4 :
        O.g (curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode 4))) =
          O.levelZeroRestrict levelTag (zBlock m r.common 3) := by
      rw [hvalue 4]
      simp only [dite_eq_right h4ne]
      rfl
    have hvalue0 :
        O.g (curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode 0))) =
          O.level levelTag ⟨1, by omega⟩ r.common := by
      rw [hvalue 0]
      simp
    rw [hfirst, hfirstValue, hfour, hcurve 0]
    rw [hvalue4, hvalue0]
    simp only [AlmssOracles.levelZeroRestrict]
    rw [zeroOneCheckₗ_apply]
    simp only [AlmssOracles.levelZeroRestrict] at hrule'
    rw [← hrule']
    ring
  have hanswer :
      (almssQueryAnswers hh A O) (finSumFinEquiv (Sum.inr (2 : Fin 3))) =
        O.gcurves A.2.2.2 := by
    funext r'
    simp [almssQueryAnswers, almssThreeProofQueries, almssProofAnswer]
  rw [hanswer]
  rw [hdef]
  simp [bits]

/-! The concrete condition-(1) response rows are zero on an honest oracle tuple. -/

/-- The honest padded point/line consistency equation has zero in every binary basis coordinate.
-/
theorem pointLineRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (l : AlmssLine K m) (t : K) (j : Fin k) :
    bits b (∑ i : Fin 2, ∑ r : Fin (ellPP h m),
      almssPointLineRow t i r *
        (if i = 0 then (if (r : ℕ) = 0 then O.g (lineEval l t) else 0)
          else almssPadLine hh (O.glines l) r)) j = 0 := by
  rw [almssPointLineRow_sum hh]
  rw [C.lines_restrict l t]
  simp [bits]

/-- The honest padded point/curve consistency equation has zero in every binary basis coordinate.
-/
theorem pointCurveRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (curve : AlmssCurve K h m) (t : K) (j : Fin k) :
    bits b (∑ i : Fin 2, ∑ r : Fin (ellPP h m),
      almssPointCurveRow t i r *
        (if i = 0 then (if (r : ℕ) = 0 then O.g (curveEval curve t) else 0)
          else O.gcurves curve r)) j = 0 := by
  rw [almssPointCurveRow_sum (ellPP_pos hh)]
  rw [C.curves_restrict curve t]
  simp [bits]

/-- The honest line/curve consistency equation has zero in every binary basis coordinate when both
the line and curve pass through the same ambient point at the sampled parameter. -/
theorem lineCurveRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (l : AlmssLine K m) (curve : AlmssCurve K h m) (t : K)
    (hpoint : lineEval l t = curveEval curve t) (j : Fin k) :
    ∑ z : Fin (2 * (ellPP h m * k)),
        almssResponseRowBits b (almssLineCurveRow t) j z *
          almssResponseBits b
            (fun i => if i = 0 then almssPadLine hh (O.glines l) else O.gcurves curve) z = 0 := by
  rw [almssLineCurveRow_response_sum]
  rw [C.lines_restrict l t, C.curves_restrict curve t, hpoint]
  simp [bits]

/-- The point/line row after it is placed in the full `p+3` response. -/
theorem pointLineProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (A : AlmssQueryAddresses K p h m) (t : K)
    (hA : A.2.1 = lineEval A.2.2.1 t) (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
      almssProofRow (almssPointLineProofRow t) a r *
        almssQueryAnswers hh A O a r) j = 0 := by
  rw [almssProofRow_sum]
  simp [almssPointLineProofRow, almssQueryAnswers, almssThreeProofQueries,
    almssProofAnswer, Fin.sum_univ_succ]
  rw [hA]
  simpa [almssPadScalar, Fin.sum_univ_two] using
    (pointLineRow_honest enum levelTag blockTag Eorig Eaux
      hzero hone hq L O C b hh A.2.2.1 t j)

/-- The point/curve row after it is placed in the full `p+3` response. -/
theorem pointCurveProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (A : AlmssQueryAddresses K p h m) (t : K)
    (hA : A.2.1 = curveEval A.2.2.2 t) (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
      almssProofRow (almssPointCurveProofRow t) a r *
        almssQueryAnswers hh A O a r) j = 0 := by
  rw [almssProofRow_sum]
  simp [almssPointCurveProofRow, almssQueryAnswers, almssThreeProofQueries,
    almssProofAnswer, Fin.sum_univ_succ]
  rw [hA]
  simpa [almssPadScalar, Fin.sum_univ_two] using
    (pointCurveRow_honest enum levelTag blockTag Eorig Eaux
      hzero hone hq L O C b hh A.2.2.2 t j)

/-- The line/curve row after it is placed in the full `p+3` response. -/
theorem lineCurveProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (A : AlmssQueryAddresses K p h m) (t : K)
    (hA : lineEval A.2.2.1 t = curveEval A.2.2.2 t) (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
      almssProofRow (almssLineCurveProofRow t) a r *
        almssQueryAnswers hh A O a r) j = 0 := by
  rw [almssProofRow_sum]
  simp [almssLineCurveProofRow, almssQueryAnswers, almssThreeProofQueries,
    almssProofAnswer, Fin.sum_univ_succ]
  simp [almssLineCurveRow, Finset.sum_neg_distrib]
  have hline := almssPadLine_weighted_sum hh t (O.glines A.2.2.1)
  have hline' :
      (∑ x : Fin (ellPP h m),
        if (x : ℕ) < dParam h m then t ^ (x : ℕ) *
          almssPadLine hh (O.glines A.2.2.1) x else 0) =
        ∑ j : Fin (dParam h m), t ^ (j : ℕ) * O.glines A.2.2.1 j := by
    simpa only [ite_mul, zero_mul] using hline
  rw [hline']
  have hcomm :
      (∑ j : Fin (dParam h m), t ^ (j : ℕ) * O.glines A.2.2.1 j) =
        ∑ j : Fin (dParam h m), O.glines A.2.2.1 j * t ^ (j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hcomm]
  have hcurve :
      (∑ x : Fin (ellPP h m), t ^ (x : ℕ) * O.gcurves A.2.2.2 x) =
        ∑ x : Fin (ellPP h m), O.gcurves A.2.2.2 x * t ^ (x : ℕ) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hcurve]
  have hrow := lineCurveRow_honest enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C b hh A.2.2.1 A.2.2.2 t hA j
  rw [almssLineCurveRow_response_sum] at hrow
  simpa [sub_eq_add_neg] using hrow

/-- The corrected honest line/curve row uses the line's base-point value and the curve value at
an independently sampled parameter `u`. -/
theorem lineCurveAtZeroProofRow_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × (Fin (p * ell))) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (A : AlmssQueryAddresses K p h m) (u : K)
    (hA : lineEval A.2.2.1 0 = curveEval A.2.2.2 u) (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
      almssProofRow (almssLineCurveAtZeroProofRow u) a r *
        almssQueryAnswers hh A O a r) j = 0 := by
  rw [almssProofRow_sum]
  simp [almssLineCurveAtZeroProofRow, almssLineCurveAtZeroRow,
    almssQueryAnswers, almssThreeProofQueries, almssProofAnswer, Fin.sum_univ_succ]
  have hline :
      ∑ r : Fin (ellPP h m),
          (if (r : ℕ) = 0 then almssPadLine hh (O.glines A.2.2.1) r else 0) =
        almssPadLine hh (O.glines A.2.2.1) ⟨0, ellPP_pos hh⟩ := by
    rw [Finset.sum_eq_single (⟨0, ellPP_pos hh⟩ : Fin (ellPP h m))]
    · simp
    · intro r _ hr
      have hr0 : (r : ℕ) ≠ 0 := by
        intro hz
        apply hr
        apply Fin.ext
        exact hz
      simp [hr0]
    · intro hzero
      exact absurd (Finset.mem_univ (⟨0, ellPP_pos hh⟩ : Fin (ellPP h m))) hzero
  rw [hline]
  have hpad := almssPadLine_apply hh (O.glines A.2.2.1)
    (⟨0, dParam_pos hh⟩ : Fin (dParam h m))
  have hzero' : Fin.castLE (dParam_le_ellPP hh)
      (⟨0, dParam_pos hh⟩ : Fin (dParam h m)) =
      (⟨0, ellPP_pos hh⟩ : Fin (ellPP h m)) := by
    apply Fin.ext
    rfl
  have hpad' :
      almssPadLine hh (O.glines A.2.2.1) (⟨0, ellPP_pos hh⟩ : Fin (ellPP h m)) =
        O.glines A.2.2.1 ⟨0, dParam_pos hh⟩ := by
    rw [← hzero']
    exact hpad
  rw [hpad']
  have hcurve :
      ∑ r : Fin (ellPP h m), u ^ (r : ℕ) * O.gcurves A.2.2.2 r =
        ∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * u ^ (r : ℕ) := by
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hcurve]
  have hcurveread :
      ∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * u ^ (r : ℕ) =
        O.g (curveEval A.2.2.2 u) :=
    C.curves_restrict A.2.2.2 u
  rw [hcurveread]
  have hline0sum :
      (∑ r : Fin (dParam h m), O.glines A.2.2.1 r * (0 : K) ^ (r : ℕ)) =
        O.glines A.2.2.1 ⟨0, dParam_pos hh⟩ := by
    rw [Finset.sum_eq_single (⟨0, dParam_pos hh⟩ : Fin (dParam h m))]
    · simp
    · intro r _ hr
      have hr0 : (r : ℕ) ≠ 0 := by
        intro hz
        apply hr
        apply Fin.ext
        exact hz
      simp [hr0]
    · intro hzero
      exact absurd (Finset.mem_univ (⟨0, dParam_pos hh⟩ : Fin (dParam h m))) hzero
  have hline0 :
      O.glines A.2.2.1 ⟨0, dParam_pos hh⟩ =
        O.g (lineEval A.2.2.1 0) := by
    have h := C.lines_restrict A.2.2.1 0
    rw [hline0sum] at h
    exact h
  rw [hline0, hA]
  simp [bits]

/-! The concrete condition-(1) and condition-(7) rows are simultaneously satisfied by an honest
    answer tuple once the sampled curve passes through the designated input points. -/

/-- The finite condition matrix accepts the honest answer tuple for the concrete first verdict
rows. The hypothesis `hcurveInput` is the curve-interpolation fact for the `p` condition-(7)
points; the point/line and line/curve equalities are the two valid consistency checks in the
independent-parameter sampler of the proof of Lemma 5.6. -/
theorem concreteRho_sat_honest {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (A : AlmssQueryAddresses K p h m) (u : K) (s : Kˣ)
    (hpointLine : A.2.1 = lineEval A.2.2.1 (s : K))
    (hlineCurve : lineEval A.2.2.1 0 = curveEval A.2.2.2 u)
    (inputScalar : Fin p → K)
    (hcurveInput : ∀ i : Fin p, curveEval A.2.2.2 (inputScalar i) =
      Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
        (padZero m (Fin.cons (blockTag i.castSucc : K) (A.1 i)))) :
    (LinearConditions.mk (almssConditionMatrix b (almssConcreteRho u s inputScalar))).Sat
      (almssResponseBits b (almssQueryAnswers hh A O)) := by
  have hinput : ∀ i : Fin p, ∀ j : Fin k,
      bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
        almssInputAgreementRow i (inputScalar i) a r *
          almssQueryAnswers hh A O a r) j = 0 := by
    intro i j
    have hcurveValue :
        (∑ r : Fin (ellPP h m), inputScalar i ^ (r : ℕ) *
            O.gcurves A.2.2.2 r) = O.fs i (A.1 i) := by
      have hc := C.curves_restrict A.2.2.2 (inputScalar i)
      have hcomm :
          (∑ r : Fin (ellPP h m), inputScalar i ^ (r : ℕ) *
              O.gcurves A.2.2.2 r) =
            ∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r *
              inputScalar i ^ (r : ℕ) := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      calc
        (∑ r : Fin (ellPP h m), inputScalar i ^ (r : ℕ) *
            O.gcurves A.2.2.2 r) =
            ∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r *
              inputScalar i ^ (r : ℕ) := hcomm
        _ = O.g (curveEval A.2.2.2 (inputScalar i)) := hc
        _ = O.g (Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
            (padZero m (Fin.cons (blockTag i.castSucc : K) (A.1 i)))) := by
          rw [hcurveInput i]
        _ = O.levelZeroRestrict levelTag
            (Fin.cons (blockTag i.castSucc : K) (A.1 i)) := by
          rfl
        _ = O.fs i (A.1 i) := C.agreesWithInputs i (A.1 i)
    rw [almssInputAgreementRow_sum (ellPP_pos hh)]
    simp [almssQueryAnswers, almssInputAnswer, almssProofAnswer,
      almssThreeProofQueries]
    rw [hcurveValue]
    simp [almssPadScalar, bits]
  have hpl : ∀ j : Fin k,
      bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow (s : K)) a r *
          almssQueryAnswers hh A O a r) j = 0 := by
    intro j
    exact pointLineProofRow_honest enum levelTag blockTag Eorig Eaux
      hzero hone hq L O C b hh A (s : K) hpointLine j
  have hlc : ∀ j : Fin k,
      bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
        almssProofRow (almssLineCurveAtZeroProofRow u) a r *
          almssQueryAnswers hh A O a r) j = 0 := by
    intro j
    exact lineCurveAtZeroProofRow_honest enum levelTag blockTag Eorig Eaux
      hzero hone hq L O C b hh A u hlineCurve j
  apply (almssConditionMatrix_sat_iff b (almssConcreteRho u s inputScalar)
    (almssQueryAnswers hh A O)).2
  intro e j
  let slot := finProdFinEquiv.symm e
  by_cases hr : (slot.2 : ℕ) = 0
  · have hrmod : (e : ℕ) % ellPP h m = 0 := by
      simpa [slot] using hr
    cases hs : finSumFinEquiv.symm slot.1 with
    | inl i =>
        have hs' : finSumFinEquiv.symm e.divNat = Sum.inl i := by
          simpa [slot] using hs
        simpa [almssConcreteRho, hrmod, hs'] using hinput i j
    | inr q =>
        have hs' : finSumFinEquiv.symm e.divNat = Sum.inr q := by
          simpa [slot] using hs
        fin_cases q
        · simpa [almssConcreteRho, hrmod, hs'] using hpl j
        · simp [almssConcreteRho, hrmod, hs', bits]
        · simpa [almssConcreteRho, hrmod, hs'] using hlc j
  · have hrmod : (e : ℕ) % ellPP h m ≠ 0 := by
      simpa [slot] using hr
    simp [almssConcreteRho, hrmod, bits]

/-- The concrete first-row matrix accepts the answers produced from the complete sampled batch
curve and its independently sampled line. This specializes the generic row-completeness theorem
to the query tuple of the proof of Lemma 5.6. -/
theorem batchConcreteRho_sat_honest {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (nodesTwo : Fin 2 → K) (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K) (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (anchorPoint : Fin (mPrime m + 1) → K) (u : K) (s : Kˣ)
    (direction : Fin (mPrime m + 1) → K) :
    (LinearConditions.mk (almssConditionMatrix b
      (almssConcreteRho u s (fun i => scalar (.inl (almssInputBatchNode i)))))).Sat
      (almssResponseBits b
        (almssQueryAnswers hh
          (almssBatchQueryAddresses r
            (almssAnchoredBatchCurve (levelTag : Fin (mPrime m + 2) → K)
              (fun i => (blockTag i : K)) (fun i => (enum i : K))
              nodesTwo nodesFirst nodesRestrict r scalar anchorPoint)
            (curveEval
              (almssAnchoredBatchCurve (levelTag : Fin (mPrime m + 2) → K)
                (fun i => (blockTag i : K)) (fun i => (enum i : K))
                nodesTwo nodesFirst nodesRestrict r scalar anchorPoint) u,
              direction)
            u s) O)) := by
  let B : AlmssCurve K h m :=
    almssAnchoredBatchCurve (levelTag : Fin (mPrime m + 2) → K)
      (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict r scalar anchorPoint
  let A : AlmssQueryAddresses K p h m :=
    almssBatchQueryAddresses r B (curveEval B u, direction) u s
  have hpointLine : A.2.1 = lineEval A.2.2.1 (s : K) := by
    change (fun j => curveEval B u j + (s : K) * direction j) =
      lineEval (curveEval B u, direction) (s : K)
    rfl
  have hlineCurve : lineEval A.2.2.1 0 = curveEval A.2.2.2 u := by
    change lineEval (curveEval B u, direction) 0 = curveEval B u
    funext j
    simp [lineEval]
  have hcurveInput : ∀ i : Fin p, curveEval B (scalar (.inl (almssInputBatchNode i))) =
      Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
        (padZero m (Fin.cons (blockTag i.castSucc : K) (A.1 i))) := by
    intro i
    have hi := almssAnchoredBatchCurve_eval_forcedNode
      (h := h) (m := m) (levelTag : Fin (mPrime m + 2) → K)
      (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict r scalar anchorPoint hcard
      (almssInputBatchNode i)
    have hbatchPoint :
        almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun i => (blockTag i : K)) (fun i => (enum i : K))
            nodesTwo nodesFirst nodesRestrict r (almssInputBatchNode i) =
          almssInputBatchPoint levelTag (fun i => (blockTag i : K)) r i := by
      rfl
    rw [hbatchPoint] at hi
    change curveEval B (scalar (.inl (almssInputBatchNode i))) =
      almssInputBatchPoint levelTag (fun i => (blockTag i : K)) r i
    simpa [B] using hi
  have hsat := concreteRho_sat_honest enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C b hh A u s hpointLine hlineCurve
    (fun i => scalar (.inl (almssInputBatchNode i))) hcurveInput
  simpa [A, B, almssBatchQueryAddresses] using hsat

/-! The complete sampled condition-(2)--(7) binary row family. -/

/-- The condition-(2)--(7) batch rows are simultaneously satisfied by the honest response.

This is the completeness part of the sampled verdict, as in the paper: the curve is required to
pass through the prescribed batch points, and the input query tails are the recycled prefix.
Condition-(1) rows are allocated separately by `batchConcreteRho_sat_honest`; combining the two
families requires a disjoint sum of their row carriers. -/
theorem batchRho_sat_honest {K : Type v} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1)
    (A : AlmssQueryAddresses K p h m)
    (hpoint : ∀ n : AlmssBatchNode.{u} p h m,
      curveEval A.2.2.2 (scalar n) =
        almssBatchPoint levelTag (fun i => (blockTag i : K))
          (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict r n)
    (hinputTail : ∀ i : Fin p,
      A.1 i = almssBatchPrefix r (by
        simp only [mPrime]
        omega)) :
    (LinearConditions.mk (almssBinaryConditionMatrix
      (almssBatchRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard))).Sat
      (almssResponseBits b (almssQueryAnswers hh A O)) := by
  let E : AlmssBatchNode.{u} p h m ↪ Fin ((p + 3) * ellPP h m) :=
    almssBatchNodeEquationEmbedding (p := p) (h := h) (m := m) hh hcard
  let row : AlmssBatchNode.{u} p h m → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
    fun n j => almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict n j
  let rho : Fin ((p + 3) * ellPP h m) → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
    Function.extend E row (fun _ => fun _ _ => 0)
  have hinput (i : Fin p) (j : Fin k) :
      bits b (∑ a : Fin (p + 3), ∑ r' : Fin (ellPP h m),
        almssInputAgreementRow i (scalar (almssInputBatchNode i)) a r' *
          almssQueryAnswers hh A O a r') j = 0 := by
    have hcurveInput :
        curveEval A.2.2.2 (scalar (almssInputBatchNode i)) =
          Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
            (padZero m (Fin.cons (blockTag i.castSucc : K) (A.1 i))) := by
      have hi := hpoint (almssInputBatchNode i)
      change curveEval A.2.2.2 (scalar (almssInputBatchNode i)) =
        Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
          (padZero m (Fin.cons (blockTag i.castSucc : K)
            (almssBatchPrefix r (by simp only [mPrime]; omega)))) at hi
      rw [hi, hinputTail i]
    have hcurveValue :
        (∑ r' : Fin (ellPP h m),
            (scalar (almssInputBatchNode i)) ^ (r' : ℕ) *
              O.gcurves A.2.2.2 r') = O.fs i (A.1 i) := by
      have hc := C.curves_restrict A.2.2.2 (scalar (almssInputBatchNode i))
      have hcomm :
          (∑ r' : Fin (ellPP h m),
              (scalar (almssInputBatchNode i)) ^ (r' : ℕ) *
                O.gcurves A.2.2.2 r') =
            ∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
              (scalar (almssInputBatchNode i)) ^ (r' : ℕ) := by
        apply Finset.sum_congr rfl
        intro r' _
        ring
      calc
        (∑ r' : Fin (ellPP h m),
            (scalar (almssInputBatchNode i)) ^ (r' : ℕ) *
              O.gcurves A.2.2.2 r') =
            ∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
              (scalar (almssInputBatchNode i)) ^ (r' : ℕ) := hcomm
        _ = O.g (curveEval A.2.2.2 (scalar (almssInputBatchNode i))) := hc
        _ = O.g (Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
            (padZero m (Fin.cons (blockTag i.castSucc : K) (A.1 i)))) := by
          rw [hcurveInput]
        _ = O.levelZeroRestrict levelTag
            (Fin.cons (blockTag i.castSucc : K) (A.1 i)) := by
          rfl
        _ = O.fs i (A.1 i) := C.agreesWithInputs i (A.1 i)
    rw [almssInputAgreementRow_sum (ellPP_pos hh)]
    simp [almssQueryAnswers, almssInputAnswer, almssProofAnswer,
      almssThreeProofQueries]
    rw [hcurveValue]
    simp [almssPadScalar, bits]
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix rho)).Sat
        (almssResponseBits b (almssQueryAnswers hh A O)) := by
    apply (almssBinaryConditionMatrix_sat_iff rho
      (almssResponseBits b (almssQueryAnswers hh A O))).2
    intro e j
    by_cases he : ∃ n, E n = e
    · obtain ⟨n, rfl⟩ := he
      have hrow : rho (E n) j = row n j := by
        dsimp [rho]
        exact congrFun (E.injective.extend_apply row (fun _ => fun _ _ => 0) n) j
      rw [hrow]
      change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict n j z *
          almssResponseBits b (almssQueryAnswers hh A O) z = 0
      rcases n with i | n
      · let alpha : Fin (mPrime m + 3) ↪ K :=
          almssConditionTwoAffineEmbedding r nodesFirst hnodesFirst
        have hpoint' : ∀ q : Fin (mPrime m + 3),
            curveEval A.2.2.2 (scalar (.inl q)) = Fin.cons (alpha q) r.common := by
          intro q
          have hqpoint := hpoint (.inl q)
          change curveEval A.2.2.2 (scalar (.inl q)) =
            Fin.cons
              (almssAffineScalar r (almssConditionTwoNodes r nodesFirst) q) r.common at hqpoint
          simpa [alpha, almssConditionTwoAffineEmbedding] using hqpoint
        change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssResponseRowBits b
            (almssProofRow (almssConditionTwoProofRow alpha
              (fun q => scalar (.inl q)))) j z *
            almssResponseBits b (almssQueryAnswers hh A O) z = 0
        rw [almssResponseRowBits_sum]
        exact conditionTwoProofRow_honest enum levelTag blockTag Eorig Eaux
          hzero hone hq L O C b hh alpha r.common A (fun q => scalar (.inl q)) hpoint' j
      rcases n with q | n
      · change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssRuleZeroCurveRowBits b (alphaCoord m r.common)
            (almssConstraintTableLhat H
              (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
              (fun i => alphaCoord m r.common i.castSucc)
              (fun i => zBlock m r.common i.castSucc))
            (fun q => scalar (almssRuleZeroBatchNode q)) j z *
            almssResponseBits b (almssQueryAnswers hh A O) z = 0
        exact ruleZeroCurveRow_honest enum levelTag blockTag Eorig Eaux
          hzero hone hq L O C b hh r scalar A (fun q => by
            have hqpoint := hpoint (almssRuleZeroBatchNode.{u} q)
            change curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode q)) =
              almssRuleZeroBatchPoint levelTag r q at hqpoint
            exact hqpoint) j
      rcases n with q | n
      · change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssResponseRowBits b
            (almssProofRow (almssRuleStepProofRow scalar r.common q.1)) j z *
            almssResponseBits b (almssQueryAnswers hh A O) z = 0
        rw [almssResponseRowBits_sum]
        exact ruleStepProofRow_honest enum levelTag blockTag Eorig Eaux
          hzero hone hq L O C b hh r scalar q.1 A (fun q' => by
            have hqpoint := hpoint (almssRuleStepBatchNode.{u} q.1 q')
            change curveEval A.2.2.2 (scalar (almssRuleStepBatchNode q.1 q')) =
              almssRuleStepBatchPoint levelTag (fun i => (enum i : K)) r (q.1, q') at hqpoint
            exact hqpoint) j
      rcases n with q | n
      · rcases q with ⟨q⟩
        refine Fin.cases ?_ (fun c => ?_) q
        · change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            almssResponseRowBits b
              (almssProofRow (almssConditionFourProofRow
                (scalar almssConditionFourBatchNode))) j z *
              almssResponseBits b (almssQueryAnswers hh A O) z = 0
          rw [almssResponseRowBits_sum]
          exact conditionFourProofRow_honest enum levelTag blockTag Eorig Eaux
            hzero hone hq L O C b hh r nodesTwo nodesFirst nodesRestrict A
            (scalar almssConditionFourBatchNode) (by
              have hqpoint := hpoint (almssConditionFourBatchNode.{u}
                (p := p) (h := h) (m := m))
              exact hqpoint) j
        · change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            almssResponseRowBits b
              (almssProofRow (almssHeadPaddingProofRow blockTag enum scalar c)) j z *
              almssResponseBits b (almssQueryAnswers hh A O) z = 0
          rw [almssResponseRowBits_sum]
          by_cases htag : ∃ i : Fin (p + 1), blockTag i = enum c
          · simp [almssHeadPaddingProofRow, htag, almssProofRow, bits]
          · have hcurve : O.g
                (curveEval A.2.2.2 (scalar (almssHeadPaddingBatchNode c))) = 0 := by
              have hqpoint := hpoint (almssHeadPaddingBatchNode.{u} c)
              change curveEval A.2.2.2 (scalar (almssHeadPaddingBatchNode c)) =
                almssHeadPaddingBatchPoint levelTag (fun i => (enum i : K)) r c at hqpoint
              rw [hqpoint]
              change O.levelZeroRestrict levelTag
                (Fin.cons (enum c : K) (almssBatchPrefix r (by
                  simp only [mPrime]
                  omega))) = 0
              exact C.headPadding c htag _
            rw [show almssHeadPaddingProofRow blockTag enum scalar c =
                almssCurveCombinationProofRow (fun _ : Fin 1 => 1)
                  (fun _ => scalar (almssHeadPaddingBatchNode c)) by
                  simp [almssHeadPaddingProofRow, htag]]
            have hresponse := almssCurveCombinationProofRow_sum hh
              (fun _ : Fin 1 => 1)
              (fun _ => scalar (almssHeadPaddingBatchNode c)) A O
              (C.curves_restrict A.2.2.2)
            calc
              bits b (∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
                  almssProofRow (almssCurveCombinationProofRow (fun _ : Fin 1 => 1)
                    (fun _ => scalar (almssHeadPaddingBatchNode c))) a t *
                    almssQueryAnswers hh A O a t) j =
                  bits b (∑ i : Fin 1, (1 : K) *
                    O.g (curveEval A.2.2.2
                      (scalar (almssHeadPaddingBatchNode c)))) j := by
                rw [hresponse]
              _ = 0 := by
                simp [hcurve, bits]
      rcases n with q | n
      · change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssResponseRowBits b
            (almssProofRow (almssConditionFiveProofRow scalar q.1)) j z *
            almssResponseBits b (almssQueryAnswers hh A O) z = 0
        rw [almssResponseRowBits_sum]
        exact conditionFiveProofRow_honest enum levelTag blockTag Eorig Eaux
          hzero hone hq L O C b hh r scalar nodesTwo hnodesTwo nodesFirst nodesRestrict q.1 A
          (fun q' => by
            have hqpoint := hpoint
              (almssConditionFiveBatchNode.{u} q.1 q')
            exact hqpoint) j
      rcases n with q | i
      · let hEq : h - 1 + 2 = h + 1 := by omega
        let alpha : Fin (h - 1 + 2) ↪ K :=
          ⟨fun x => almssAffineScalar r nodesRestrict (Fin.cast hEq x), by
            exact (almssAffineScalar_injective r nodesRestrict hnodesRestrict).comp
              (Fin.cast_injective hEq)⟩
        change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssResponseRowBits b
            (almssProofRow (almssConditionSixProofRow alpha
              (fun x => scalar (almssConditionSixBatchNode q.1 (Fin.cast hEq x))))) j z *
            almssResponseBits b (almssQueryAnswers hh A O) z = 0
        rw [almssResponseRowBits_sum]
        refine conditionSixProofRow_honest enum levelTag blockTag Eorig Eaux
          hzero hone hq L O C b hh alpha
          (almssBatchPrefix r (by simp only [mPrime]; omega)) q.1 A
          (fun x => scalar (almssConditionSixBatchNode.{u} q.1 (Fin.cast hEq x))) ?_ j
        intro x
        have hqpoint := hpoint
          (almssConditionSixBatchNode.{u} q.1 (Fin.cast hEq x))
        change curveEval A.2.2.2
            (scalar (almssConditionSixBatchNode.{u} q.1 (Fin.cast hEq x))) =
          almssConditionSixBatchPoint levelTag nodesRestrict r
            (q.1, Fin.cast hEq x) at hqpoint
        have hlevel : levelTag (almssLevelIndex 0 (by omega)) = levelTag 0 := by
          apply congrArg levelTag
          apply Fin.ext
          rfl
        simpa [almssConditionSixBatchPoint, alpha, hlevel] using hqpoint
      · change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssResponseRowBits b
            (almssInputAgreementRow i (scalar (almssInputBatchNode i))) j z *
            almssResponseBits b (almssQueryAnswers hh A O) z = 0
        rw [almssResponseRowBits_sum]
        exact hinput i j
    · have hrow : rho e j = fun _ => 0 := by
        dsimp [rho]
        exact congrFun (Function.extend_apply' row (fun _ => fun _ _ => 0) e he) j
      rw [hrow]
      simp
  simpa [rho, row, E, almssBatchRho] using hmatrix

/-- The complete disjoint condition-(1) and condition-(2)--(7) row family is satisfied by an
honest response. The concrete rows occupy answer-coordinate zero, while the sampled batch rows
occupy the shifted nonzero coordinates of `almssCombinedEquationEmbedding`. -/
theorem combinedRho_sat_honest {K : Type v} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1)
    (A : AlmssQueryAddresses K p h m)
    (hpoint : ∀ n : AlmssBatchNode.{u} p h m,
      curveEval A.2.2.2 (scalar n) =
        almssBatchPoint levelTag (fun i => (blockTag i : K))
          (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict r n)
    (hinputTail : ∀ i : Fin p,
      A.1 i = almssBatchPrefix r (by
        simp only [mPrime]
        omega))
    (u : K) (s : Kˣ) (inputScalar : Fin p → K)
    (hpointLine : A.2.1 = lineEval A.2.2.1 (s : K))
    (hlineCurve : lineEval A.2.2.1 0 = curveEval A.2.2.2 u)
    (hcurveInput : ∀ i : Fin p, curveEval A.2.2.2 (inputScalar i) =
      Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
        (padZero m (Fin.cons (blockTag i.castSucc : K) (A.1 i)))) :
    (LinearConditions.mk (almssBinaryConditionMatrix
      (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar))).Sat
      (almssResponseBits b (almssQueryAnswers hh A O)) := by
  let E : (Fin (p + 3) ⊕ AlmssBatchNode.{u} p h m) ↪
      Fin ((p + 3) * ellPP h m) :=
    almssCombinedEquationEmbedding hh hcard
  let row : (Fin (p + 3) ⊕ AlmssBatchNode.{u} p h m) → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
    fun n => almssCombinedRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict u s inputScalar n
  let rho : Fin ((p + 3) * ellPP h m) → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
    Function.extend E row (fun e j => almssResponseRowBits b (almssPaddingRow e) j)
  have hconcreteSat := concreteRho_sat_honest enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C b hh A u s hpointLine hlineCurve inputScalar hcurveInput
  have hconcrete : ∀ e : Fin ((p + 3) * ellPP h m), ∀ j : Fin k,
      bits b (∑ a : Fin (p + 3), ∑ r' : Fin (ellPP h m),
        (almssConcreteRho u s inputScalar e) a r' *
          (almssQueryAnswers hh A O) a r') j = 0 :=
    (almssConditionMatrix_sat_iff b (almssConcreteRho u s inputScalar)
      (almssQueryAnswers hh A O)).1 hconcreteSat
  have hbatchSat := batchRho_sat_honest enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C b hh nodesTwo hnodesTwo nodesFirst hnodesFirst
    nodesRestrict hnodesRestrict r scalar hcard A hpoint hinputTail
  have hbatch : ∀ e : Fin ((p + 3) * ellPP h m), ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        (almssBatchRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard) e j z *
          almssResponseBits b (almssQueryAnswers hh A O) z = 0 :=
    (almssBinaryConditionMatrix_sat_iff
      (almssBatchRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard)
      (almssResponseBits b (almssQueryAnswers hh A O))).1 hbatchSat
  change (LinearConditions.mk (almssBinaryConditionMatrix rho)).Sat
    (almssResponseBits b (almssQueryAnswers hh A O))
  apply (almssBinaryConditionMatrix_sat_iff rho
    (almssResponseBits b (almssQueryAnswers hh A O))).2
  intro e j
  by_cases he : ∃ n, E n = e
  · obtain ⟨n, rfl⟩ := he
    have hrow : rho (E n) j = row n j := by
      dsimp [rho]
      exact congrFun (E.injective.extend_apply row
        (fun e j => almssResponseRowBits b (almssPaddingRow e) j) n) j
    rw [hrow]
    rcases n with i | n
    · change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssResponseRowBits b
          (almssConcreteRho u s inputScalar
            (finProdFinEquiv (i, ⟨0, ellPP_pos hh⟩))) j z *
          almssResponseBits b (almssQueryAnswers hh A O) z = 0
      rw [almssResponseRowBits_sum]
      exact hconcrete (finProdFinEquiv (i, ⟨0, ellPP_pos hh⟩)) j
    · change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict n j z *
          almssResponseBits b (almssQueryAnswers hh A O) z = 0
      have hb := hbatch
        (almssBatchNodeEquationEmbedding (p := p) (h := h) (m := m) hh hcard n) j
      have hrowOld :
          (almssBatchRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
            nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard)
              (almssBatchNodeEquationEmbedding (p := p) (h := h) (m := m) hh hcard n) j =
            almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
              nodesFirst hnodesFirst nodesRestrict hnodesRestrict n j := by
        dsimp [almssBatchRho]
        exact congrFun ((almssBatchNodeEquationEmbedding (p := p) (h := h) (m := m)
          hh hcard).injective.extend_apply
          (fun n => almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
            nodesFirst hnodesFirst nodesRestrict hnodesRestrict n)
          (fun _ => fun _ _ => 0) n) j
      rw [hrowOld] at hb
      exact hb
  · have hrow : rho e j = almssResponseRowBits b (almssPaddingRow e) j := by
      dsimp [rho]
      exact congrFun (Function.extend_apply' row
        (fun e j => almssResponseRowBits b (almssPaddingRow e) j) e he) j
    rw [hrow]
    rw [almssResponseRowBits_sum]
    rw [almssPaddingRow_honest_sum hh e A O]
    simp [bits]

end AlmssChecks

/-! ### Complete-grid uniqueness for the modified-soundness conditions -/

/-- **The uniqueness sentence of Lemma 5.6.**  A tuple satisfying the concrete Rule-Zero,
degree, input-agreement, and complete padding conditions has a unique level-zero restriction: it
is the complete-grid width-three interpolant of an extracted satisfying assignment.  The proof
keeps every `H^(m+1)` grid coordinate, uses the original and auxiliary zero-padding rows for the
unused tails, uses the explicit unused-head rows for the remaining slices, and then applies the
product-grid polynomial identity principle. -/
theorem almssChecks_levelZero_eq_widthThreeLDE [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) :
    ∃ (x : Fin (p * ell) → ZMod 2)
        (y : Fin (p * ell) → Fin (p * ell) → ZMod 2),
      AlmssWidthThreeSat hq L x y ∧
        ∀ z : Fin (m + 1) → K,
          O.levelZeroRestrict levelTag z =
            almssWidthThreeLDE H blockTag Eorig Eaux x y z := by
  obtain ⟨S, hSζ, hSLhat, hSf, hSg⟩ := C.rules
  let f : (Fin (m + 1) → K) → K := O.levelZeroRestrict levelTag
  let fGrid : (Fin (m + 1) → H) → K := fun z => f (fun j => (z j : K))
  let g₁ : (Fin (mPrime m) → K) → K := O.level levelTag ⟨1, by omega⟩
  have hg0 : S.g 0 = fun u => f (zBlock m u 0) := by
    funext u
    rw [S.g_zero, hSf]
  have hg1 : S.g 1 = g₁ := hSg 1 (by omega)
  have hrule : RuleZero m
      (almssConstraintTableLhat H
        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L))
      (fun u => f (zBlock m u 0)) g₁ := by
    simpa only [hSLhat, hg0, hg1] using S.rule_zero
  have hlevelOne := AlmssChecks.levelOne_zeroOnGrid enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C
  have hsplit : ∀ (z : Fin 4 → Fin (m + 1) → H) (alpha : Fin 4 → H),
      g₁ (ruleZeroPoint (fun i j => (z i j : K)) (fun i => (alpha i : K))) = 0 :=
    (nodeTailSet_zero_iff_ruleZeroGrid H enum g₁).mp hlevelOne
  have htableBool := (ruleZero_gridZero_iff_tableSat H
    (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
    hzero hone f g₁ hrule).mp hsplit
  have htable : ∀ key ∈
      almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L,
      almssConstraintSum fGrid key = 0 := by
    intro key hkey
    simpa only [almssConstraintSum, fGrid] using htableBool.1 key hkey
  have hbool : ∀ z, fGrid z ^ 2 - fGrid z = 0 := by
    intro z
    exact htableBool.2 z
  obtain ⟨x, y, hsat, hx, hy⟩ :=
    exists_almssWidthThreeSat_of_constraintTable blockTag Eorig Eaux
      hzero hone hq L fGrid htable hbool
  have hgrid : ∀ z : Fin (m + 1) → H,
      fGrid z = almssWidthThreePaddedWord blockTag Eorig Eaux x y z := by
    intro z
    have hzcons : Fin.cons (z 0) (fun i => z i.succ) = z := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [← hzcons]
    by_cases htag : ∃ i : Fin (p + 1), blockTag i = z 0
    · rcases htag with ⟨i, hi⟩
      by_cases hilast : i = Fin.last p
      · let tail : Fin m → H := fun j => z j.succ
        subst i
        by_cases htail : tail ∈ Finset.univ.image Eaux
        · obtain ⟨rj, -, hrj⟩ := Finset.mem_image.mp htail
          have hpos :
              almssWidthThreePosition blockTag Eorig Eaux (.inr rj) =
                Fin.cons (blockTag (Fin.last p)) tail := by
            funext k
            refine Fin.cases ?_ (fun j => ?_) k
            · rfl
            · exact congrFun hrj j
          rw [show z 0 = blockTag (Fin.last p) by exact hi.symm]
          change fGrid (Fin.cons (blockTag (Fin.last p)) tail) = _
          rw [← hpos, almssWidthThreePaddedWord_aux]
          exact (hy rj.1 rj.2).symm
        · have hmem : almssWidthThreeZeroKey hzero hone
              (Fin.cons (blockTag (Fin.last p)) tail) ∈
              almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L := by
            simp only [almssWidthThreeConstraintTable, Finset.mem_union]
            right
            unfold almssWidthThreeAuxPaddingTable
            refine Finset.mem_image.mpr ⟨tail, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail⟩
          have hzeroValue := htable
            (almssWidthThreeZeroKey hzero hone
              (Fin.cons (blockTag (Fin.last p)) tail)) hmem
          rw [almssConstraintSum_zeroKey] at hzeroValue
          rw [show z 0 = blockTag (Fin.last p) by exact hi.symm]
          change fGrid (Fin.cons (blockTag (Fin.last p)) tail) = _
          rw [hzeroValue]
          exact (almssWidthThreePaddedWord_auxPadding blockTag Eorig Eaux x y tail htail).symm
      · let tail : Fin m → H := fun j => z j.succ
        let b : Fin p := i.castPred hilast
        have hb : b.castSucc = i := by
          apply Fin.ext
          rfl
        have hi' : blockTag b.castSucc = z 0 := by
          rw [hb]
          exact hi
        by_cases htail : tail ∈ Finset.univ.image Eorig
        · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp htail
          let q : Fin (p * ell) := finProdFinEquiv (b, j)
          have hpos :
              almssWidthThreePosition blockTag Eorig Eaux (.inl q) =
                Fin.cons (blockTag b.castSucc) tail := by
            have hpair : (q.divNat, q.modNat) = (b, j) := by
              rw [← finProdFinEquiv_symm_apply]
              exact Equiv.symm_apply_apply finProdFinEquiv (b, j)
            have hdiv : q.divNat = b := congrArg Prod.fst hpair
            have hmod : q.modNat = j := congrArg Prod.snd hpair
            funext k
            refine Fin.cases ?_ (fun j' => ?_) k
            · simp [almssWidthThreePosition, hdiv]
            · simpa [almssWidthThreePosition, hdiv, hmod] using congrFun hj j'
          rw [show z 0 = blockTag b.castSucc by exact hi'.symm]
          change fGrid (Fin.cons (blockTag b.castSucc) tail) = _
          rw [← hpos, almssWidthThreePaddedWord_original]
          exact (hx q).symm
        · have hmem : almssWidthThreeZeroKey hzero hone
              (Fin.cons (blockTag b.castSucc) tail) ∈
              almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L := by
            simp only [almssWidthThreeConstraintTable, Finset.mem_union]
            left
            right
            unfold almssWidthThreeOriginalPaddingTable
            refine Finset.mem_image.mpr ⟨(b, tail), ?_, rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail⟩⟩
          have hzeroValue := htable
            (almssWidthThreeZeroKey hzero hone
              (Fin.cons (blockTag b.castSucc) tail)) hmem
          rw [almssConstraintSum_zeroKey] at hzeroValue
          rw [show z 0 = blockTag b.castSucc by exact hi'.symm]
          change fGrid (Fin.cons (blockTag b.castSucc) tail) = _
          rw [hzeroValue]
          exact (almssWidthThreePaddedWord_originalPadding blockTag Eorig Eaux x y b tail htail).symm
    · let c : Fin h := enum.symm (z 0)
      have hc : enum c = z 0 := Equiv.apply_symm_apply enum (z 0)
      have hctag : ¬ ∃ i : Fin (p + 1), blockTag i = enum c := by
        intro h
        apply htag
        rcases h with ⟨i, hi⟩
        exact ⟨i, hi.trans hc⟩
      have hfzero := C.headPadding c hctag
        (fun j => (z j.succ : K))
      have hLDEzero := almssWidthThreeLDE_unused_head_slice H enum blockTag Eorig Eaux x y c
        hctag (fun j => (z j.succ : K))
      let zH : Fin (m + 1) → H := Fin.cons (enum c) (fun j => z j.succ)
      let zK : Fin (m + 1) → K := Fin.cons (enum c : K) (fun j => (z j.succ : K))
      have hcoe : (fun i => (zH i : K)) = zK := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hpadzero : almssWidthThreePaddedWord blockTag Eorig Eaux x y zH = 0 := by
        rw [← almssWidthThreeLDE_eval_grid H blockTag Eorig Eaux x y zH]
        simpa [zH, zK, hcoe] using hLDEzero
      have htarget :
          fGrid zH = almssWidthThreePaddedWord blockTag Eorig Eaux x y zH := by
        have hcoe :
            (fun i => (zH i : K)) = zK := by simpa [zH, zK]
        change f (fun i => (zH i : K)) = _
        rw [hcoe]
        change f (Fin.cons (enum c : K) (fun j => (z j.succ : K))) = _
        have hfzero' : f (Fin.cons (enum c : K) (fun j => (z j.succ : K))) = 0 := by
          simpa [f] using hfzero
        rw [hfzero', hpadzero]
      simpa [zH, hc] using htarget
  have hh : 0 < h := by
    have hH : 0 < H.card := Finset.card_pos.mpr ⟨0, hzero⟩
    have hcard : H.card = h := by
      simpa using (Fintype.card_congr enum).symm
    omega
  obtain ⟨P, _hPtot, hPind, hPeval⟩ := C.restrictDegree
  let Q := almssWidthThreeLDEPolynomial H blockTag Eorig Eaux x y
  have hPdeg : ∀ j : Fin (m + 1), P.degreeOf j < H.card := by
    intro j
    have hj : P.degreeOf j ≤ h - 1 := (hPind j)
    have hlt : h - 1 < h := by omega
    have hcard : H.card = h := by
      simpa using (Fintype.card_congr enum).symm
    exact lt_of_le_of_lt hj (by omega)
  have hQdeg : ∀ j : Fin (m + 1), Q.degreeOf j < H.card := by
    intro j
    have hj := almssWidthThreeLDEPolynomial_degreeOf_le H blockTag Eorig Eaux x y j
    have hcard : H.card = h := by
      simpa using (Fintype.card_congr enum).symm
    have hj' : Q.degreeOf j ≤ h - 1 := by simpa [Q, hcard] using hj
    exact lt_of_le_of_lt hj' (by omega)
  let R : MvPolynomial (Fin (m + 1)) K := P - Q
  have hRdeg : ∀ j : Fin (m + 1), R.degreeOf j < H.card := by
    intro j
    exact (MvPolynomial.degreeOf_sub_le j P Q).trans_lt
      (max_lt (hPdeg j) (hQdeg j))
  have hReval : ∀ z : Fin (m + 1) → K, (∀ i, z i ∈ H) →
      MvPolynomial.eval z R = 0 := by
    intro z hz
    let zH : Fin (m + 1) → H := fun i => ⟨z i, hz i⟩
    have hzco : (fun i => (zH i : K)) = z := by
      funext i
      rfl
    have hgrid' := hgrid zH
    have hcanonical : f z = MvPolynomial.eval z Q := by
      calc
        f z = fGrid zH := by simp [fGrid, zH]
        _ = almssWidthThreePaddedWord blockTag Eorig Eaux x y zH := hgrid'
        _ = almssWidthThreeLDE H blockTag Eorig Eaux x y
            (fun i => (zH i : K)) :=
          (almssWidthThreeLDE_eval_grid H blockTag Eorig Eaux x y zH).symm
        _ = MvPolynomial.eval z Q := by simp [Q, almssWidthThreeLDE, hzco]
    have hpq : MvPolynomial.eval z P = MvPolynomial.eval z Q := by
      calc
        MvPolynomial.eval z P = f z := by simpa [f] using hPeval z
        _ = MvPolynomial.eval z Q := hcanonical
    simpa [R] using sub_eq_zero.mpr hpq
  have hRzero : R = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R (fun _ : Fin (m + 1) => H)
      hRdeg hReval
  refine ⟨x, y, hsat, ?_⟩
  intro z
  have hzzero : MvPolynomial.eval z R = 0 := by
    rw [hRzero]
    simp
  have heq : MvPolynomial.eval z P = MvPolynomial.eval z Q := by
    exact sub_eq_zero.mp (by simpa [R] using hzzero)
  calc
    O.levelZeroRestrict levelTag z = f z := rfl
    _ = MvPolynomial.eval z P := hPeval z |>.symm
    _ = MvPolynomial.eval z Q := heq
    _ = almssWidthThreeLDE H blockTag Eorig Eaux x y z := by
      simp [Q, almssWidthThreeLDE]

/-! ### Accepted-response consequences for condition (1) -/

/-- Acceptance of the concrete combined matrix forces the point/line consistency equation on any
field-valued response tuple whose binary expansion is supplied to the matrix.  This is the
arbitrary-response direction of the condition-(1) check used by the modified-soundness argument;
it does not assume that the response came from the honest oracle. -/
theorem almssCombined_sat_pointLine {K : Type*} [Field K] [CharP K 2]
    [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1)
    (u : K) (s : Kˣ) (inputScalar : Fin p → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K)
    (hsat :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar))).Sat
        (almssResponseBits b value)) :
    ∑ a : Fin (p + 3), ∑ r' : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow (s : K)) a r' * value a r' = 0 := by
  let E : (Fin (p + 3) ⊕ AlmssBatchNode p h m) ↪
      Fin ((p + 3) * ellPP h m) :=
    almssCombinedEquationEmbedding hh hcard
  let row : (Fin (p + 3) ⊕ AlmssBatchNode p h m) → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
    fun n => almssCombinedRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict u s inputScalar n
  let q0 : Fin (p + 3) := finSumFinEquiv (Sum.inr (0 : Fin 3))
  let e0 : Fin ((p + 3) * ellPP h m) :=
    finProdFinEquiv (q0, ⟨0, ellPP_pos hh⟩)
  have hsat' := (almssBinaryConditionMatrix_sat_iff
    (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar)
    (almssResponseBits b value)).1 hsat
  have hE : E (Sum.inl q0) = e0 := rfl
  have hrow :
      (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar) e0 =
      almssCombinedRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict u s inputScalar (Sum.inl q0) := by
    rw [← hE]
    dsimp [almssCombinedRho, E, row]
    exact E.injective.extend_apply row
      (fun e j => almssResponseRowBits b (almssPaddingRow e) j) (Sum.inl q0)
  have hbits : ∀ j : Fin k, bits b
      (∑ a : Fin (p + 3), ∑ r' : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow (s : K)) a r' * value a r') j = 0 := by
    intro j
    have hrowSat := hsat' e0 j
    rw [hrow] at hrowSat
    change (∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b (almssConcreteRho u s inputScalar e0) j z *
        almssResponseBits b value z) = 0 at hrowSat
    rw [almssResponseRowBits_sum] at hrowSat
    simpa [almssConcreteRho, e0, q0] using hrowSat
  apply b.repr.injective
  ext j
  change bits b
      (∑ a : Fin (p + 3), ∑ r' : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow (s : K)) a r' * value a r') j =
    bits b 0 j
  rw [hbits j]
  simp [bits]

/-! The second independent-parameter consistency row uses the line's zeroth coefficient and the
curve answer at the separately sampled curve parameter. -/

/-- Acceptance of the concrete combined matrix forces the line/curve-at-zero consistency equation
on any field-valued response tuple whose binary expansion is supplied to the matrix. -/
theorem almssCombined_sat_lineCurveAtZero {K : Type*} [Field K] [CharP K 2]
    [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1)
    (u : K) (s : Kˣ) (inputScalar : Fin p → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K)
    (hsat :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar))).Sat
        (almssResponseBits b value)) :
    ∑ a : Fin (p + 3), ∑ r' : Fin (ellPP h m),
        almssProofRow (almssLineCurveAtZeroProofRow u) a r' * value a r' = 0 := by
  let E : (Fin (p + 3) ⊕ AlmssBatchNode p h m) ↪
      Fin ((p + 3) * ellPP h m) :=
    almssCombinedEquationEmbedding hh hcard
  let row : (Fin (p + 3) ⊕ AlmssBatchNode p h m) → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
    fun n => almssCombinedRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict u s inputScalar n
  let q0 : Fin (p + 3) := finSumFinEquiv (Sum.inr (2 : Fin 3))
  let e0 : Fin ((p + 3) * ellPP h m) :=
    finProdFinEquiv (q0, ⟨0, ellPP_pos hh⟩)
  have hsat' := (almssBinaryConditionMatrix_sat_iff
    (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar)
    (almssResponseBits b value)).1 hsat
  have hE : E (Sum.inl q0) = e0 := rfl
  have hrow :
      (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar) e0 =
      almssCombinedRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict u s inputScalar (Sum.inl q0) := by
    rw [← hE]
    dsimp [almssCombinedRho, E, row]
    exact E.injective.extend_apply row
      (fun e j => almssResponseRowBits b (almssPaddingRow e) j) (Sum.inl q0)
  have hbits : ∀ j : Fin k, bits b
      (∑ a : Fin (p + 3), ∑ r' : Fin (ellPP h m),
        almssProofRow (almssLineCurveAtZeroProofRow u) a r' * value a r') j = 0 := by
    intro j
    have hrowSat := hsat' e0 j
    rw [hrow] at hrowSat
    change (∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b (almssConcreteRho u s inputScalar e0) j z *
        almssResponseBits b value z) = 0 at hrowSat
    rw [almssResponseRowBits_sum] at hrowSat
    simpa [almssConcreteRho, e0, q0] using hrowSat
  apply b.repr.injective
  ext j
  change bits b
      (∑ a : Fin (p + 3), ∑ r' : Fin (ellPP h m),
        almssProofRow (almssLineCurveAtZeroProofRow u) a r' * value a r') j =
    bits b 0 j
  rw [hbits j]
  simp [bits]

/-! ### Accepted-response consequences for the padding rows -/

/-- Every accepted response satisfies the zero-padding equations outside the combined carrier.
The first proof block (`p`) is reserved for the sampled condition-(2)--(7) rows, so the input,
line, and curve-block padding rows remain available at all other relevant slots. This is the
arbitrary-response padding extraction used before the modified-soundness curve-versus-point
argument. -/
theorem almssCombined_sat_padding {K : Type*} [Field K] [CharP K 2]
    [DecidableEq K] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1)
    (u : K) (s : Kˣ) (inputScalar : Fin p → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K)
    (hsat :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar))).Sat
        (almssResponseBits b value)) :
    (∀ i : Fin p, ∀ t : Fin (ellPP h m), (t : ℕ) ≠ 0 →
      value (finSumFinEquiv (m := p) (n := 3) (Sum.inl i)) t = 0) ∧
    (∀ t : Fin (ellPP h m), dParam h m ≤ (t : ℕ) →
      value (finSumFinEquiv (m := p) (n := 3) (Sum.inr (1 : Fin 3))) t = 0) ∧
    (∀ t : Fin (ellPP h m), (t : ℕ) ≠ 0 →
      value (finSumFinEquiv (m := p) (n := 3) (Sum.inr (0 : Fin 3))) t = 0) := by
  classical
  let E : (Fin (p + 3) ⊕ AlmssBatchNode p h m) ↪
      Fin ((p + 3) * ellPP h m) :=
    almssCombinedEquationEmbedding hh hcard
  have hprod (a : Fin (p + 3)) (t : Fin (ellPP h m)) :
      (finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)).divNat = a ∧
        (finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)).modNat = t := by
    constructor
    · have hsymm := finProdFinEquiv.symm_apply_apply (a, t)
      rw [finProdFinEquiv_symm_apply] at hsymm
      exact (Prod.mk.injEq _ _ _ _).mp hsymm |>.1
    · have hsymm := finProdFinEquiv.symm_apply_apply (a, t)
      rw [finProdFinEquiv_symm_apply] at hsymm
      exact (Prod.mk.injEq _ _ _ _).mp hsymm |>.2
  have houtside (a : Fin (p + 3)) (t : Fin (ellPP h m))
      (ht : (t : ℕ) ≠ 0) (ha : a ≠ (⟨p, by omega⟩ : Fin (p + 3))) :
      ¬ ∃ n, E n = finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t) := by
    intro hex
    obtain ⟨n, hn⟩ := hex
    cases n with
    | inl q =>
        have hq' := finProdFinEquiv.injective hn
        have hsecond := congrArg Prod.snd hq'
        have hqzero : (t : ℕ) = 0 := by
          simpa [E, almssCombinedEquationEmbedding] using
            (congrArg Fin.val hsecond).symm
        exact ht hqzero
    | inr n =>
        have hq' := finProdFinEquiv.injective hn
        have hfirst := congrArg Prod.fst hq'
        exact ha (by
          apply Fin.ext
          have hv := congrArg Fin.val hfirst
          simp at hv ⊢
          omega)
  have hfield : ∀ e : Fin ((p + 3) * ellPP h m),
      (¬ ∃ n, E n = e) →
      (∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
        almssPaddingRow e a t * value a t) = 0 := by
    intro e he
    have hbits : ∀ j : Fin k, bits b
        (∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
          almssPaddingRow e a t * value a t) j = 0 := by
      intro j
      have hsat' := (almssBinaryConditionMatrix_sat_iff
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar)
        (almssResponseBits b value)).1 hsat e j
      have hrow :
          (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
            nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard u s inputScalar) e j =
            almssResponseRowBits b (almssPaddingRow e) j := by
        dsimp [almssCombinedRho, E]
        exact congrFun (Function.extend_apply'
          (fun n => almssCombinedRowBits blockTag enum Eorig Eaux hzero hone hq L b hh r scalar
            nodesFirst hnodesFirst nodesRestrict hnodesRestrict u s inputScalar n)
          (fun e j => almssResponseRowBits b (almssPaddingRow e) j) e he) j
      rw [hrow] at hsat'
      rw [almssResponseRowBits_sum] at hsat'
      exact hsat'
    apply b.repr.injective
    ext j
    change bits b (∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssPaddingRow e a t * value a t) j = bits b 0 j
    rw [hbits j]
    simp [bits]
  have hinput : ∀ i : Fin p, ∀ t : Fin (ellPP h m), (t : ℕ) ≠ 0 →
      value (finSumFinEquiv (m := p) (n := 3) (Sum.inl i)) t = 0 := by
    intro i t ht
    let a : Fin (p + 3) := finSumFinEquiv (m := p) (n := 3) (Sum.inl i)
    have ha : a ≠ (⟨p, by omega⟩ : Fin (p + 3)) := by
      intro h
      have hv := congrArg Fin.val h
      simp [a] at hv
      omega
    let e : Fin ((p + 3) * ellPP h m) :=
      finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)
    have hz := hfield e (houtside a t ht ha)
    have hpt := hprod a t
    have hmod0 :
        ((finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)).modNat : ℕ) ≠ 0 := by
      rw [hpt.2]
      exact ht
    have hrow :
        almssPaddingRow (finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)) =
          (fun a' r' => if a' = a ∧ r' = t then (1 : K) else 0) := by
      simp only [almssPaddingRow, ite_eq_right hmod0]
      rw [hpt.1, hpt.2]
      simp [a]
    rw [hrow, almssOneHotResponseRow_sum] at hz
    change value a t = 0
    exact hz
  have hline : ∀ t : Fin (ellPP h m), dParam h m ≤ (t : ℕ) →
      value (finSumFinEquiv (m := p) (n := 3) (Sum.inr (1 : Fin 3))) t = 0 := by
    intro t ht
    let a : Fin (p + 3) := finSumFinEquiv (m := p) (n := 3) (Sum.inr (1 : Fin 3))
    have ha : a ≠ (⟨p, by omega⟩ : Fin (p + 3)) := by
      intro h
      have hv := congrArg Fin.val h
      simp [a] at hv
    have hdpos : 0 < dParam h m := dParam_pos hh
    have ht0 : (t : ℕ) ≠ 0 := by omega
    let e : Fin ((p + 3) * ellPP h m) :=
      finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)
    have hz := hfield e (houtside a t ht0 ha)
    have hpt := hprod a t
    have hmod0 :
        ((finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)).modNat : ℕ) ≠ 0 := by
      rw [hpt.2]
      exact ht0
    have hrow :
        almssPaddingRow (finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)) =
          (fun a' r' => if a' = a ∧ r' = t then (1 : K) else 0) := by
      simp only [almssPaddingRow, ite_eq_right hmod0]
      rw [hpt.1, hpt.2]
      simp [a, ht]
    rw [hrow, almssOneHotResponseRow_sum] at hz
    change value a t = 0
    exact hz
  have hpoint : ∀ t : Fin (ellPP h m), (t : ℕ) ≠ 0 →
      value (finSumFinEquiv (m := p) (n := 3) (Sum.inr (0 : Fin 3))) t = 0 := by
    intro t ht
    let a : Fin (p + 3) := finSumFinEquiv (m := p) (n := 3) (Sum.inr (2 : Fin 3))
    let target : Fin (p + 3) := finSumFinEquiv (m := p) (n := 3) (Sum.inr (0 : Fin 3))
    have ha : a ≠ (⟨p, by omega⟩ : Fin (p + 3)) := by
      intro h
      have hv := congrArg Fin.val h
      simp [a] at hv
    let e : Fin ((p + 3) * ellPP h m) :=
      finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)
    have hz := hfield e (houtside a t ht ha)
    have hpt := hprod a t
    have hmod0 :
        ((finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)).modNat : ℕ) ≠ 0 := by
      rw [hpt.2]
      exact ht
    have hrow :
        almssPaddingRow (finProdFinEquiv (m := p + 3) (n := ellPP h m) (a, t)) =
          (fun a' r' => if a' = target ∧ r' = t then (1 : K) else 0) := by
      simp only [almssPaddingRow, ite_eq_right hmod0]
      rw [hpt.1, hpt.2]
      simp [a, target]
    rw [hrow, almssOneHotResponseRow_sum] at hz
    change value target t = 0
    exact hz
  exact ⟨hinput, hline, hpoint⟩

/-! ## The verdict function's query count -/

/-- **The `p+3` oracle calls of the proof of Lemma 5.6**: `g'(α)`, `(g|lines)'(l)` and
`g|curves`(C)`, plus one probe into each of `X₁,…,X_p` for condition (7). -/
def almssQueryCount (p : ℕ) : ℕ := 3 + p

/-- The count of the proof of Lemma 5.6 ("in total, we made only `3 + p` queries") is `p + 3`, i.e.
the `p'` of Lemma 5.6's `(p, ℓ) → (p+3, poly(log pℓ))`. -/
theorem almssQueryCount_eq (p : ℕ) : almssQueryCount p = p + 3 := by
  simp [almssQueryCount, Nat.add_comm]

/-! ## The concrete Definition-5.1 data -/

/-- The sampled parameters used by the ALMSS verdict.  The batch seed supplies the
common-prefix and affine-coordinate randomness; the remaining components are an independent
anchor, curve parameter, nonzero line parameter, and line direction. -/
structure AlmssVerifierRandomness (K : Type) [Field K] (m : ℕ) where
  batch : AlmssBatchRandomness K m
  anchorPoint : Fin (mPrime m + 1) → K
  curveParameter : K
  lineParameter : Kˣ
  lineDirection : Fin (mPrime m + 1) → K

noncomputable instance finiteAlmssVerifierRandomness {K : Type} [Field K] [Fintype K] (m : ℕ) :
    Finite (AlmssVerifierRandomness K m) :=
  Finite.of_injective
    (fun r => (r.batch, r.anchorPoint, r.curveParameter, r.lineParameter, r.lineDirection)) (by
    intro r s hrs
    cases r
    cases s
    simp_all)

noncomputable instance fintypeAlmssVerifierRandomness {K : Type} [Field K] [Fintype K]
    (m : ℕ) : Fintype (AlmssVerifierRandomness K m) :=
  Fintype.ofFinite _

noncomputable instance nonemptyAlmssVerifierRandomness {K : Type} [Field K] (m : ℕ) :
    Nonempty (AlmssVerifierRandomness K m) :=
  ⟨{ batch := { common := 0, affineOffset := 0, affineScale := 1, firstNodeTuple := none }
     anchorPoint := 0
     curveParameter := 0
     lineParameter := 1
     lineDirection := 0 }⟩

/-- Reindex the verifier's structured randomness as the batch seed together with the anchored
curve sample.  The inner sample is ordered as anchor point, line direction, nonzero line scalar,
and curve parameter, matching the product space of the anchored noncollision lemma. -/
noncomputable def almssVerifierRandomnessEquiv {K : Type} [Field K] [Fintype K] {m : ℕ} :
    AlmssVerifierRandomness K m ≃
      AlmssBatchRandomness K m ×
        (((Fin (mPrime m + 1) → K) ×
          ((Fin (mPrime m + 1) → K) × Kˣ)) × K) where
  toFun r :=
    (r.batch, ((r.anchorPoint, (r.lineDirection, r.lineParameter)), r.curveParameter))
  invFun q :=
    { batch := q.1
      anchorPoint := q.2.1.1
      curveParameter := q.2.2
      lineParameter := q.2.1.2.2
      lineDirection := q.2.1.2.1 }
  left_inv r := by
    cases r
    rfl
  right_inv q := by
    rcases q with ⟨r, ⟨⟨a, ⟨d, s⟩⟩, u⟩⟩
    rfl

/-- The batch coin space is exactly the product of its common vector, affine offset, nonzero
affine scale, and totalized fresh condition-(2) injection.  This decomposition is used for the
explicit randomness count in Lemma 5.6; it does not identify or discard any sampled coordinate. -/
noncomputable def almssBatchRandomnessEquiv {K : Type*} [Field K] [Fintype K] {m : ℕ} :
    AlmssBatchRandomness K m ≃
      (Fin (mPrime m) → K) ×
        ((K × Kˣ) × Option (Fin (mPrime m + 3) ↪ K)) where
  toFun r := (r.common, ((r.affineOffset, r.affineScale), r.firstNodeTuple))
  invFun q :=
    { common := q.1
      affineOffset := q.2.1.1
      affineScale := q.2.1.2
      firstNodeTuple := q.2.2 }
  left_inv r := by
    cases r
    rfl
  right_inv q := by
    rcases q with ⟨c, ⟨⟨a, s⟩, alpha⟩⟩
    rfl

/-- The exact cardinality of the structured batch randomness. -/
theorem almssBatchRandomness_card {K : Type*} [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    Fintype.card (AlmssBatchRandomness K m) =
      Fintype.card K ^ (mPrime m + 1) * (Fintype.card K - 1) *
        (Fintype.card (Fin (mPrime m + 3) ↪ K) + 1) := by
  rw [Fintype.card_congr almssBatchRandomnessEquiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_units,
    Fintype.card_option]
  ring

/-- The exact cardinality of the complete ALMSS sampler.  The two factors
`Fintype.card K - 1` are the two independently sampled nonzero scalars, and the final factor is
the fresh-injection coin together with its single fallback atom. -/
theorem almssVerifierRandomness_card {K : Type} [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    Fintype.card (AlmssVerifierRandomness K m) =
      Fintype.card K ^ (3 * mPrime m + 4) * (Fintype.card K - 1) ^ 2 *
        (Fintype.card (Fin (mPrime m + 3) ↪ K) + 1) := by
  rw [Fintype.card_congr almssVerifierRandomnessEquiv]
  simp only [Fintype.card_prod]
  rw [almssBatchRandomness_card]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_units]
  ring_nf

/-- A field of at most `2^k` elements gives a coarse binary randomness bound for the corrected
sampler.  Compared with the sampler of the paper, the exponent also pays for the
`mPrime m + 3`-point injection and its fallback atom.  Absorbing this larger exponent into the
paper's final `c3 * p * (log ell + 1)` budget is a separate Lemma-5.6 parameter inequality. -/
theorem almssVerifierRandomness_card_le_pow
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (m k : ℕ) (hcard : Fintype.card K ≤ 2 ^ k) :
    Fintype.card (AlmssVerifierRandomness K m) ≤
      2 ^ (k * (4 * mPrime m + 10)) := by
  rw [almssVerifierRandomness_card]
  have hsub : Fintype.card K - 1 ≤ Fintype.card K := Nat.sub_le _ _
  have hsubpow := Nat.pow_le_pow_left hsub 2
  have hbase :
      Fintype.card K ^ (3 * mPrime m + 4) * (Fintype.card K - 1) ^ 2 ≤
        Fintype.card K ^ (3 * mPrime m + 6) := by
    calc
      Fintype.card K ^ (3 * mPrime m + 4) * (Fintype.card K - 1) ^ 2 ≤
          Fintype.card K ^ (3 * mPrime m + 4) * Fintype.card K ^ 2 :=
        Nat.mul_le_mul_left _ hsubpow
      _ = Fintype.card K ^ (3 * mPrime m + 6) := by
        rw [← Nat.pow_add]
  let forget : (Fin (mPrime m + 3) ↪ K) → (Fin (mPrime m + 3) → K) :=
    fun alpha => alpha
  have hforget : Function.Injective forget := by
    intro alpha beta hab
    ext i
    exact congrFun hab i
  have hEmb :
      Fintype.card (Fin (mPrime m + 3) ↪ K) ≤
        Fintype.card K ^ (mPrime m + 3) := by
    simpa [forget] using Fintype.card_le_of_injective forget hforget
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hpow : 0 < Fintype.card K ^ (mPrime m + 3) :=
    pow_pos Fintype.card_pos (mPrime m + 3)
  have hoption :
      Fintype.card (Fin (mPrime m + 3) ↪ K) + 1 ≤
        Fintype.card K ^ (mPrime m + 4) := by
    have hsum :
        Fintype.card (Fin (mPrime m + 3) ↪ K) + 1 ≤
          2 * Fintype.card K ^ (mPrime m + 3) := by
      omega
    calc
      Fintype.card (Fin (mPrime m + 3) ↪ K) + 1 ≤
          2 * Fintype.card K ^ (mPrime m + 3) := hsum
      _ ≤ Fintype.card K * Fintype.card K ^ (mPrime m + 3) :=
        Nat.mul_le_mul_right _ hq
      _ = Fintype.card K ^ (mPrime m + 4) := by
        rw [show mPrime m + 4 = (mPrime m + 3) + 1 by omega, pow_succ]
        ring
  calc
    Fintype.card K ^ (3 * mPrime m + 4) * (Fintype.card K - 1) ^ 2 *
        (Fintype.card (Fin (mPrime m + 3) ↪ K) + 1) ≤
      Fintype.card K ^ (3 * mPrime m + 6) * Fintype.card K ^ (mPrime m + 4) :=
        Nat.mul_le_mul hbase hoption
    _ = Fintype.card K ^ (4 * mPrime m + 10) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    _ ≤ (2 ^ k) ^ (4 * mPrime m + 10) :=
      Nat.pow_le_pow_left hcard _
    _ = 2 ^ (k * (4 * mPrime m + 10)) := by
      rw [Nat.pow_mul]

set_option maxHeartbeats 800000 in
/-- **Lemma 5.6, condition (2), detection by the sampled verifier.** The corrected verifier's
sampled-or-fallback node tuple detects every violation of the first-variable degree bound.
The leading factor is the exact dilution from the one fallback atom; affine offset/scale and every
untouched verifier coordinate are restored by finite equivalences and product marginals.
The event is the same intact barycentric sum used by the condition-(2) upper projection. -/
theorem almssConditionTwo_violation_eventProb_ge
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (fallback : Fin (mPrime m + 3) → K)
    (hfallback : Function.Injective fallback)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hPtotal : P.totalDegree ≤ d)
    (hdegree : mPrime m + 1 < P.degreeOf 0)
    (hfield : d < Fintype.card K) :
    ((Fintype.card (Fin (mPrime m + 3) ↪ K) : ℝ) /
        ((Fintype.card (Fin (mPrime m + 3) ↪ K) : ℝ) + 1)) *
      ((1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ))) ≤
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient
            (almssConditionTwoAffineEmbedding R.batch fallback hfallback) j *
          MvPolynomial.eval
            (Fin.cons
              ((almssConditionTwoAffineEmbedding R.batch fallback hfallback) j)
              R.batch.common) P) ≠ 0) := by
  classical
  let Alpha := Fin (mPrime m + 3) ↪ K
  let Tail := Fin (mPrime m) → K
  let Pair := K × Kˣ
  let alpha₀ : Alpha := ⟨fallback, hfallback⟩
  letI : Nonempty Alpha := ⟨alpha₀⟩
  let factor : ℝ :=
    (Fintype.card Alpha : ℝ) / ((Fintype.card Alpha : ℝ) + 1)
  let base : Tail → Alpha → Prop := fun tail alpha =>
    PCP.ABSSW.weightedUnivariateTestValue alpha
      (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0
  let liveBatch : AlmssBatchRandomness K m → Prop := fun r =>
    PCP.ABSSW.weightedUnivariateTestValue
      (almssConditionTwoAffineEmbedding r fallback hfallback)
      (fun x => MvPolynomial.eval (Fin.cons x r.common) P) ≠ 0
  let lifted : Tail → Pair → Option Alpha → Prop := fun tail pair o =>
    liveBatch (almssBatchRandomnessEquiv.symm (tail, (pair, o)))
  have hoption : ∀ tail pair,
      factor * Probability.eventProb (base tail) ≤ Probability.eventProb (lifted tail pair) := by
    intro tail pair
    let eField : K ≃ K :=
      (Equiv.mulLeft₀ (pair.2 : K) (Units.ne_zero pair.2)).trans
        (Equiv.addLeft pair.1)
    let eEmb : Alpha ≃ Alpha :=
      Equiv.embeddingCongr (Equiv.refl (Fin (mPrime m + 3))) eField
    let transformed : Alpha → Prop := fun alpha => base tail (eEmb alpha)
    let decoded : Option Alpha → Alpha := fun o =>
      match o with
      | none => alpha₀
      | some alpha => alpha
    let optionEvent : Option Alpha → Prop := fun o => transformed (decoded o)
    have hinvariant : Probability.eventProb transformed = Probability.eventProb (base tail) := by
      apply Probability.eventProb_equiv eEmb
      intro alpha
      rfl
    have hoptionRaw :
        factor * Probability.eventProb transformed ≤ Probability.eventProb optionEvent := by
      have hraw := eventProb_option_decode_ge_cardFactor alpha₀ transformed
      have hmono :
          Probability.eventProb (fun o : Option Alpha =>
            match o with
            | none => transformed alpha₀
            | some alpha => transformed alpha) ≤
          Probability.eventProb optionEvent := by
        apply Probability.eventProb_mono
        intro o ho
        cases o <;> simpa [optionEvent, decoded] using ho
      simpa only [factor, Nat.cast_one] using hraw.trans hmono
    rw [hinvariant] at hoptionRaw
    have hevent : Probability.eventProb optionEvent = Probability.eventProb (lifted tail pair) := by
      apply Probability.eventProb_equiv (Equiv.refl (Option Alpha))
      intro o
      have hemb : eEmb (decoded o) =
          almssConditionTwoAffineEmbedding
            (almssBatchRandomnessEquiv.symm (tail, (pair, o))) fallback hfallback := by
        apply Function.Embedding.ext
        intro i
        change pair.1 + (pair.2 : K) * (decoded o) i =
          almssAffineScalar (almssBatchRandomnessEquiv.symm (tail, (pair, o)))
            (almssConditionTwoNodes
              (almssBatchRandomnessEquiv.symm (tail, (pair, o))) fallback) i
        cases o <;> rfl
      change base tail (eEmb (decoded o)) ↔ lifted tail pair o
      rw [hemb]
      rfl
    rw [← hevent]
    exact hoptionRaw
  have hstructured :
      factor * Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) ≤
        Probability.eventProb (fun q : Tail × (Pair × Option Alpha) =>
          lifted q.1 q.2.1 q.2.2) := by
    rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right]
    change factor * Probability.avg (fun tail : Tail =>
        Probability.eventProb (base tail)) ≤
      Probability.avg (fun tail : Tail =>
        Probability.eventProb (fun q : Pair × Option Alpha => lifted tail q.1 q.2))
    simp_rw [Probability.eventProb_prod_eq_avg_right]
    rw [← Probability.avg_mul_left]
    apply Probability.avg_le_avg
    intro tail
    calc
      factor * Probability.eventProb (base tail) =
          Probability.avg (fun _pair : Pair => factor * Probability.eventProb (base tail)) := by
        symm
        apply Probability.avg_const
      _ ≤ Probability.avg (fun pair : Pair => Probability.eventProb (lifted tail pair)) := by
        apply Probability.avg_le_avg
        intro pair
        exact hoption tail pair
  have hbatch :
      factor * Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) ≤
        Probability.eventProb liveBatch := by
    calc
      factor * Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) ≤
          Probability.eventProb (fun q : Tail × (Pair × Option Alpha) =>
            lifted q.1 q.2.1 q.2.2) := hstructured
      _ = Probability.eventProb liveBatch := by
        symm
        apply Probability.eventProb_equiv almssBatchRandomnessEquiv
        intro r
        simp [lifted]
  have hverifier : Probability.eventProb liveBatch =
      Probability.eventProb (fun R : AlmssVerifierRandomness K m => liveBatch R.batch) := by
    symm
    calc
      Probability.eventProb (fun R : AlmssVerifierRandomness K m => liveBatch R.batch) =
          Probability.eventProb (fun q :
              AlmssBatchRandomness K m ×
                (((Fin (mPrime m + 1) → K) ×
                  ((Fin (mPrime m + 1) → K) × Kˣ)) × K) =>
            liveBatch q.1) := by
        apply Probability.eventProb_equiv almssVerifierRandomnessEquiv
        intro R
        rfl
      _ = Probability.eventProb liveBatch := by
        rw [Probability.eventProb_prod_eq_avg_right]
        simp_rw [Probability.eventProb_const]
        rfl
  have hcore :
      (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
            ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ)) ≤
        Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) := by
    simpa [Tail, Alpha, base, Nat.add_assoc] using
      (almssConditionTwo_randomInjection_eventProb_ge P hPtotal hdegree hfield)
  have hvalue : ∀ R : AlmssVerifierRandomness K m,
      PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch fallback hfallback)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.common) P) =
        ∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
              (almssConditionTwoAffineEmbedding R.batch fallback hfallback) j *
            MvPolynomial.eval
              (Fin.cons
                ((almssConditionTwoAffineEmbedding R.batch fallback hfallback) j)
                R.batch.common) P := by
    intro R
    let alpha := almssConditionTwoAffineEmbedding R.batch fallback hfallback
    let f : (Fin 1 → K) → K := fun z =>
      MvPolynomial.eval (Fin.cons (z 0) R.batch.common) P
    have hsum := PCP.ABSSW.weightedLowDegreeTestValue_eq_barycentricSum
      alpha f (0 : Fin 1 → K) (1 : Fin 1 → K)
    simpa [PCP.ABSSW.weightedUnivariateTestValue,
      PCP.ABSSW.weightedLowDegreeTestValue, alpha, f] using hsum
  calc
    ((Fintype.card (Fin (mPrime m + 3) ↪ K) : ℝ) /
        ((Fintype.card (Fin (mPrime m + 3) ↪ K) : ℝ) + 1)) *
      ((1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ))) =
      factor *
        ((1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
            ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ))) := rfl
    _ ≤ factor * Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) := by
      exact mul_le_mul_of_nonneg_left hcore (by positivity)
    _ ≤ Probability.eventProb liveBatch := hbatch
    _ = Probability.eventProb (fun R : AlmssVerifierRandomness K m => liveBatch R.batch) :=
      hverifier
    _ = Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch fallback hfallback)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.common) P) ≠ 0) := rfl
    _ = Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
              (almssConditionTwoAffineEmbedding R.batch fallback hfallback) j *
            MvPolynomial.eval
              (Fin.cons
                ((almssConditionTwoAffineEmbedding R.batch fallback hfallback) j)
                R.batch.common) P) ≠ 0) := by
      apply Probability.eventProb_equiv (Equiv.refl (AlmssVerifierRandomness K m))
      intro R
      rw [hvalue R]
      rfl

/-- The line based at the curve point at parameter `u`, with a prescribed direction.  Its base
parameter is `0`, as required by the independent curve/line parameters in the proof of Lemma 5.6.
-/
def almssLineThrough {K : Type*} [Field K] {h m : ℕ}
    (curve : AlmssCurve K h m) (t : K) (direction : Fin (mPrime m + 1) → K) :
    AlmssLine K m :=
  (curveEval curve t, direction)

@[simp]
theorem almssLineThrough_eval {K : Type*} [Field K] {h m : ℕ}
    (curve : AlmssCurve K h m) (t : K) (direction : Fin (mPrime m + 1) → K) :
    lineEval (almssLineThrough curve t direction) 0 = curveEval curve t := by
  funext j
  simp [almssLineThrough, lineEval]

theorem almssLineThrough_eval_at {K : Type*} [Field K] {h m : ℕ}
    (curve : AlmssCurve K h m) (u s : K) (direction : Fin (mPrime m + 1) → K) :
    lineEval (almssLineThrough curve u direction) s =
      fun j => curveEval curve u j + s * direction j := by
  funext j
  simp [almssLineThrough, lineEval]

/-- The common degree-`w` curve interpolating all sampled condition-(2)--(7) points. -/
noncomputable def almssVerifierBatchCurve {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (anchorPoint : Fin (mPrime m + 1) → K) :
    AlmssCurve K h m := by
  classical
  exact almssAnchoredBatchCurve levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
    nodesTwo nodesFirst nodesRestrict r scalar anchorPoint

/-! ### The finite curve carrier `𝒞` -/

/-- Batch randomness in which condition (2) uses a sampled injection, rather than the
single fallback atom.  This is the paper's condition-(2) randomness in the regularized
sampler. -/
abbrev AlmssGenuineBatchRandomness {K : Type*} [Field K] (m : ℕ) :=
  {r : AlmssBatchRandomness K m // ∃ alpha, r.firstNodeTuple = some alpha}

noncomputable instance fintypeAlmssGenuineBatchRandomness
    {K : Type*} [Field K] [Fintype K] (m : ℕ) :
    Fintype (AlmssGenuineBatchRandomness (K := K) m) :=
  Fintype.ofFinite _

/-- Equality of all forced ALMSS batch points recovers genuine batch randomness.  The
condition-(4) point recovers the common vector, two condition-(5) points recover the affine
offset and scale, and the condition-(2) points then recover the sampled injection. -/
theorem almssBatchRandomness_eq_of_batchPoint_eq_of_some
    {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r₁ r₂ : AlmssBatchRandomness K m)
    (hr₁ : ∃ alpha, r₁.firstNodeTuple = some alpha)
    (hr₂ : ∃ alpha, r₂.firstNodeTuple = some alpha)
    (hpoints : ∀ n : AlmssBatchNode p h m,
      almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r₁ n =
        almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r₂ n) :
    r₁ = r₂ := by
  have hcommon : r₁.common = r₂.common := by
    funext i
    have hi := congrFun
      (hpoints (almssConditionFourBatchNode (p := p) (h := h) (m := m))) (Fin.succ i)
    simpa [almssBatchPoint, almssConditionFourBatchNode] using hi
  let c : Fin (3 * m + 7) := ⟨0, by omega⟩
  let q₀ : Fin 2 := 0
  let q₁ : Fin 2 := 1
  have hcoord (q : Fin 2) :
      r₁.affineOffset + (r₁.affineScale : K) * nodesTwo q =
        r₂.affineOffset + (r₂.affineScale : K) * nodesTwo q := by
    have h := congrFun
      (hpoints (almssConditionFiveBatchNode (p := p) (h := h) c q))
      (Fin.succ (almssBatchTailCoord c))
    simpa [almssBatchPoint, almssConditionFiveBatchNode,
      almssConditionFiveBatchPoint, almssAffineScalar] using h
  have h₀ := hcoord q₀
  have h₁ := hcoord q₁
  have hq : q₁ ≠ q₀ := by decide
  have hnodes : nodesTwo q₁ ≠ nodesTwo q₀ := fun heq => hq (hnodesTwo heq)
  have hnode : nodesTwo q₁ - nodesTwo q₀ ≠ 0 := sub_ne_zero.mpr hnodes
  have hscaleVal : (r₁.affineScale : K) = (r₂.affineScale : K) := by
    have hmul : ((r₁.affineScale : K) - (r₂.affineScale : K)) *
        (nodesTwo q₁ - nodesTwo q₀) = 0 := by
      linear_combination h₁ - h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hnode)
  have hscale : r₁.affineScale = r₂.affineScale := Units.ext hscaleVal
  have hoffset : r₁.affineOffset = r₂.affineOffset := by
    simpa [hscaleVal] using h₀
  have hnodesFirst :
      almssConditionTwoNodes r₁ nodesFirst =
        almssConditionTwoNodes r₂ nodesFirst := by
    funext j
    have h := congrFun (hpoints (Sum.inl j)) 0
    simp only [almssBatchPoint, Fin.cons_zero, almssAffineScalar] at h
    rw [hoffset, hscaleVal] at h
    exact mul_left_cancel₀ (Units.ne_zero r₂.affineScale) (add_left_cancel h)
  obtain ⟨alpha₁, halpha₁⟩ := hr₁
  obtain ⟨alpha₂, halpha₂⟩ := hr₂
  have halpha : alpha₁ = alpha₂ := by
    ext j
    have h := congrFun hnodesFirst j
    simpa [almssConditionTwoNodes, halpha₁, halpha₂] using h
  cases r₁
  cases r₂
  simp_all

/-- On genuine condition-(2) randomness, the supported-curve sampler is injective in the batch
seed and random anchor.  Evaluating equal curves at the forced interpolation scalars invokes the
preceding recovery theorem; evaluating at the independent anchor scalar recovers the anchor. -/
theorem almssGenuineBatchCurve_injective
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m) :
    Function.Injective
      (fun q : AlmssGenuineBatchRandomness m × (Fin (mPrime m + 1) → K) =>
        almssAnchoredBatchCurve levelTag (fun i => (blockTag i : K))
          (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict q.1.1 scalar q.2) := by
  classical
  intro q₁ q₂ hcurve
  have hpoints : ∀ n : AlmssBatchNode p h m,
      almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
          nodesTwo nodesFirst nodesRestrict q₁.1.1 n =
        almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
          nodesTwo nodesFirst nodesRestrict q₂.1.1 n := by
    intro n
    rw [← almssAnchoredBatchCurve_eval_forcedNode
      levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict q₁.1.1 scalar q₁.2 hcard n]
    rw [← almssAnchoredBatchCurve_eval_forcedNode
      levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict q₂.1.1 scalar q₂.2 hcard n]
    exact congrArg (fun C => curveEval C (scalar (.inl n))) hcurve
  have hanchor : q₁.2 = q₂.2 := by
    rw [← almssAnchoredBatchCurve_eval_anchor
      levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict q₁.1.1 scalar q₁.2 hcard]
    rw [← almssAnchoredBatchCurve_eval_anchor
      levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict q₂.1.1 scalar q₂.2 hcard]
    exact congrArg (fun C => curveEval C (scalar (.inr PUnit.unit))) hcurve
  have hbatch : q₁.1.1 = q₂.1.1 :=
    almssBatchRandomness_eq_of_batchPoint_eq_of_some
      levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo hnodesTwo nodesFirst nodesRestrict q₁.1.1 q₂.1.1
      q₁.1.2 q₂.1.2 hpoints
  apply Prod.ext
  · exact Subtype.ext hbatch
  · exact hanchor

/-- The curve map of the regularized sampler before its range is bundled as the paper's finite
curve carrier. -/
noncomputable def almssGenuineBatchCurveOf
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K) →
      AlmssCurve K h m :=
  fun q => almssAnchoredBatchCurve levelTag (fun i => (blockTag i : K))
    (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict q.1.1 scalar q.2

/-- Curves that arise from the regularized sampler's genuine condition-(2) coin and random
anchor. -/
abbrev AlmssGenuineCurveSupport
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :=
  Set.range
    (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)

noncomputable instance fintypeAlmssGenuineCurveSupport
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype (AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar) :=
  (Set.finite_range
    (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar)).fintype

/-- The regularized sampler's batch-seed/anchor space is exactly equivalent to its supported
curve carrier. -/
noncomputable def almssGenuineBatchCurveEquiv
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m) :
    AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K) ≃
      AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar :=
  Equiv.ofBijective
    (Set.rangeFactorization
      (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar))
    ⟨fun _q₁ _q₂ hq =>
        almssGenuineBatchCurve_injective levelTag blockTag enum nodesTwo hnodesTwo nodesFirst
          nodesRestrict scalar hcard (congrArg Subtype.val hq),
      Set.rangeFactorization_surjective⟩

/-- Exact curve-query coverage for the regularized ALMSS sampler: a uniformly sampled genuine
batch seed and anchor induce the uniform distribution on the supported curve carrier. -/
theorem almssGenuineBatchCurve_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (E : AlmssCurve K h m → Prop) :
    Probability.eventProb
        (fun q : AlmssGenuineBatchRandomness (K := K) m ×
            (Fin (mPrime m + 1) → K) =>
          E (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar q)) =
      Probability.eventProb
        (fun C : AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar => E C.1) := by
  classical
  apply Probability.eventProb_equiv
    (almssGenuineBatchCurveEquiv levelTag blockTag enum nodesTwo hnodesTwo nodesFirst
      nodesRestrict scalar hcard)
  intro q
  rfl

/-- The genuine condition-(2) batch carrier is inhabited whenever the verifier's chosen node
tuple is injective. -/
theorem almssGenuineBatchRandomness_nonempty
    {K : Type*} [Field K] {m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst) :
    Nonempty (AlmssGenuineBatchRandomness (K := K) m) := by
  let alpha : Fin (mPrime m + 3) ↪ K := ⟨nodesFirst, hnodesFirst⟩
  exact ⟨⟨
    { common := 0
      affineOffset := 0
      affineScale := 1
      firstNodeTuple := some alpha },
    ⟨alpha, rfl⟩⟩⟩

/-- The ALMSS random tape used for composition.  It keeps the paper's sampled condition-(2)
injection, independent random anchor, nonzero line scalar, and line direction, while restricting
the curve parameter to avoid every forced interpolation scalar. -/
structure AlmssRegularVerifierRandomness
    (K : Type*) [Field K] (p h m : ℕ)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) where
  batch : AlmssGenuineBatchRandomness (K := K) m
  anchorPoint : Fin (mPrime m + 1) → K
  curveParameter : AlmssFreshCurveParameter scalar
  lineParameter : Kˣ
  lineDirection : Fin (mPrime m + 1) → K

noncomputable instance finiteAlmssRegularVerifierRandomness
    {K : Type*} [Field K] [Fintype K] {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Finite (AlmssRegularVerifierRandomness K p h m scalar) :=
  Finite.of_injective
    (fun r => (r.batch, r.anchorPoint, r.curveParameter, r.lineParameter, r.lineDirection)) (by
      intro r s hrs
      cases r
      cases s
      simp_all)

noncomputable instance fintypeAlmssRegularVerifierRandomness
    {K : Type*} [Field K] [Fintype K] {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype (AlmssRegularVerifierRandomness K p h m scalar) :=
  Fintype.ofFinite _

/-- Forget only the regular tape's proof-relevant restrictions.  This map preserves every
deterministic ALMSS query and condition, but is not measure-preserving and is never used to
transport rejection probabilities. -/
def almssVerifierRandomnessOfRegular
    {K : Type} [Field K] {p h m : ℕ}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K}
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    AlmssVerifierRandomness K m :=
  { batch := R.batch.1
    anchorPoint := R.anchorPoint
    curveParameter := (R.curveParameter : K)
    lineParameter := R.lineParameter
    lineDirection := R.lineDirection }

/-- The regularized tape is inhabited under the same genuine-injection and strict field-capacity
hypotheses used by its exact marginal theorems. -/
theorem almssRegularVerifierRandomness_nonempty
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K) :
    Nonempty (AlmssRegularVerifierRandomness K p h m scalar) := by
  obtain ⟨batch⟩ := almssGenuineBatchRandomness_nonempty nodesFirst hnodesFirst
  obtain ⟨curveParameter⟩ := almssFreshCurveParameter_nonempty scalar hfield
  exact ⟨
    { batch := batch
      anchorPoint := 0
      curveParameter := curveParameter
      lineParameter := 1
      lineDirection := 0 }⟩

/-- Reindex the regularized tape in the product order used by the collision-free point/line
theorem. -/
noncomputable def almssRegularVerifierRandomnessEquiv
    {K : Type*} [Field K] [Fintype K] {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    AlmssRegularVerifierRandomness K p h m scalar ≃
      AlmssGenuineBatchRandomness (K := K) m ×
        (((Fin (mPrime m + 1) → K) ×
          ((Fin (mPrime m + 1) → K) × Kˣ)) × AlmssFreshCurveParameter scalar) where
  toFun r :=
    (r.batch, ((r.anchorPoint, (r.lineDirection, r.lineParameter)), r.curveParameter))
  invFun q :=
    { batch := q.1
      anchorPoint := q.2.1.1
      curveParameter := q.2.2
      lineParameter := q.2.1.2.2
      lineDirection := q.2.1.2.1 }
  left_inv r := by
    cases r
    rfl
  right_inv q := by
    rcases q with ⟨r, ⟨⟨a, ⟨d, s⟩⟩, u⟩⟩
    rfl

/-- Reindex the same tape with the seed/anchor pair first.  This is the product order in which
exact supported-curve coverage is a first-coordinate marginal. -/
noncomputable def almssRegularVerifierCurveEquiv
    {K : Type*} [Field K] [Fintype K] {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    AlmssRegularVerifierRandomness K p h m scalar ≃
      (AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K)) ×
        (((Fin (mPrime m + 1) → K) × Kˣ) × AlmssFreshCurveParameter scalar) where
  toFun r :=
    ((r.batch, r.anchorPoint), ((r.lineDirection, r.lineParameter), r.curveParameter))
  invFun q :=
    { batch := q.1.1
      anchorPoint := q.1.2
      curveParameter := q.2.2
      lineParameter := q.2.1.2
      lineDirection := q.2.1.1 }
  left_inv r := by
    cases r
    rfl
  right_inv q := by
    rcases q with ⟨⟨r, a⟩, ⟨⟨d, s⟩, u⟩⟩
    rfl

set_option maxHeartbeats 800000 in
/-- Condition (2) on the regular tape has the full genuine-injection detection probability.  The
affine offset and nonzero scale reindex the injection carrier exactly, and all remaining regular
coins are independent unused factors; hence there is no fallback dilution. -/
theorem almssRegularConditionTwo_violation_eventProb_ge
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m d : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hPtotal : P.totalDegree ≤ d)
    (hdegree : mPrime m + 1 < P.degreeOf 0)
    (hfield : d < Fintype.card K) :
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ)) ≤
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.1.common) P) ≠ 0) := by
  classical
  let Tail := Fin (mPrime m) → K
  let Pair := K × Kˣ
  let Alpha := Fin (mPrime m + 3) ↪ K
  let base : Tail → Alpha → Prop := fun tail alpha =>
    PCP.ABSSW.weightedUnivariateTestValue alpha
      (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0
  let affine : Pair → Alpha ≃ Alpha := fun pair =>
    Equiv.embeddingCongr (Equiv.refl (Fin (mPrime m + 3)))
      ((Equiv.mulLeft₀ (pair.2 : K) (Units.ne_zero pair.2)).trans
        (Equiv.addLeft pair.1))
  let lifted : Tail × (Pair × Alpha) → Prop := fun q =>
    base q.1 (affine q.2.1 q.2.2)
  let unsheared : Tail × (Pair × Alpha) → Prop := fun q => base q.1 q.2.2
  let shear : Tail × (Pair × Alpha) ≃ Tail × (Pair × Alpha) :=
    { toFun := fun q => (q.1, (q.2.1, affine q.2.1 q.2.2))
      invFun := fun q => (q.1, (q.2.1, (affine q.2.1).symm q.2.2))
      left_inv := by
        intro q
        rcases q with ⟨tail, pair, alpha⟩
        simp
      right_inv := by
        intro q
        rcases q with ⟨tail, pair, alpha⟩
        simp }
  let reorder : Tail × (Pair × Alpha) ≃ (Tail × Alpha) × Pair :=
    ((Equiv.refl Tail).prodCongr (Equiv.prodComm Pair Alpha)).trans
      (Equiv.prodAssoc Tail Alpha Pair).symm
  let genuine : AlmssGenuineBatchRandomness (K := K) m → Prop := fun r =>
    PCP.ABSSW.weightedUnivariateTestValue
      (almssConditionTwoAffineEmbedding r.1 nodesFirst hnodesFirst)
      (fun x => MvPolynomial.eval (Fin.cons x r.1.common) P) ≠ 0
  let genuineEquiv : AlmssGenuineBatchRandomness (K := K) m ≃
      Tail × (Pair × Alpha) :=
    { toFun := fun r =>
        (r.1.common,
          ((r.1.affineOffset, r.1.affineScale), Classical.choose r.2))
      invFun := fun q =>
        ⟨{ common := q.1
           affineOffset := q.2.1.1
           affineScale := q.2.1.2
           firstNodeTuple := some q.2.2 },
          ⟨q.2.2, rfl⟩⟩
      left_inv := by
        intro r
        apply Subtype.ext
        apply (show Function.Injective
          (fun z : AlmssBatchRandomness K m =>
            (z.common, z.affineOffset, z.affineScale, z.firstNodeTuple)) by
          intro x y h
          cases x
          cases y
          simp_all)
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · exact (Classical.choose_spec r.2).symm
      right_inv := by
        intro q
        rcases q with ⟨common, ⟨⟨offset, scale⟩, alpha⟩⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact Prod.ext rfl rfl
          · have hs := Classical.choose_spec
              (show ∃ a, (some alpha : Option Alpha) = some a from ⟨alpha, rfl⟩)
            exact Option.some.inj hs |>.symm }
  have hbatch :
      Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) =
        Probability.eventProb genuine := by
    calc
      Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) =
          Probability.eventProb (fun q : (Tail × Alpha) × Pair => base q.1.1 q.1.2) := by
        symm
        exact PCP.ALMSS.eventProb_prod_fst (fun q : Tail × Alpha => base q.1 q.2)
      _ = Probability.eventProb unsheared := by
        apply Probability.eventProb_equiv reorder.symm
        intro q
        rfl
      _ = Probability.eventProb lifted := by
        apply Probability.eventProb_equiv shear.symm
        intro q
        change base q.1 q.2.2 ↔
          base q.1 (affine q.2.1 ((affine q.2.1).symm q.2.2))
        simp
      _ = Probability.eventProb genuine := by
        apply Probability.eventProb_equiv genuineEquiv.symm
        intro q
        rcases q with ⟨tail, pair, alpha⟩
        rfl
  let Extra :=
    (((Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ)) × AlmssFreshCurveParameter scalar)
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfresh
  letI : Nonempty Extra := inferInstance
  have hregular :
      Probability.eventProb genuine =
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          genuine R.batch) := by
    symm
    calc
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          genuine R.batch) =
          Probability.eventProb (fun q : AlmssGenuineBatchRandomness (K := K) m × Extra =>
            genuine q.1) := by
        apply Probability.eventProb_equiv (almssRegularVerifierRandomnessEquiv scalar)
        intro R
        rfl
      _ = Probability.eventProb genuine :=
        PCP.ALMSS.eventProb_prod_fst genuine
  have hcore := almssConditionTwo_randomInjection_eventProb_ge P hPtotal hdegree hfield
  calc
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
            ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ)) ≤
        Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) := by
      simpa [Tail, Alpha, base, Nat.add_assoc] using hcore
    _ = Probability.eventProb genuine := hbatch
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.1.common) P) ≠ 0) := by
      simpa [genuine] using hregular

/-- The curve queried by the regularized verifier tape. -/
noncomputable def almssRegularVerifierCurve
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) : AlmssCurve K h m :=
  almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
    (R.batch, R.anchorPoint)

/-- The regularized verifier's curve query is exactly uniform on its supported curve carrier;
the line direction, line scalar, and fresh curve parameter are independent unused coins. -/
theorem almssRegularVerifierCurve_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (E : AlmssCurve K h m → Prop) :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar R)) =
      Probability.eventProb
        (fun C : AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar => E C.1) := by
  classical
  let Extra :=
    ((Fin (mPrime m + 1) → K) × Kˣ) × AlmssFreshCurveParameter scalar
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfield
  letI : Nonempty Extra := inferInstance
  have hforget :
      Probability.eventProb (fun q :
          (AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K)) × Extra =>
        E (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar q.1)) =
        Probability.eventProb (fun q :
          AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K) =>
        E (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar q)) := by
    simpa only using
      (PCP.ALMSS.eventProb_prod_fst
        (A := AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K))
        (B := Extra)
        (fun q => E
          (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar q)))
  calc
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar R)) =
        Probability.eventProb (fun q :
            (AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K)) × Extra =>
          E (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar q.1)) := by
      apply Probability.eventProb_equiv (almssRegularVerifierCurveEquiv scalar)
      intro R
      rfl
    _ = Probability.eventProb (fun q :
        AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K) =>
      E (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        scalar q)) := hforget
    _ = Probability.eventProb
        (fun C : AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar => E C.1) :=
      almssGenuineBatchCurve_eventProb_eq levelTag blockTag enum nodesTwo hnodesTwo nodesFirst
        nodesRestrict scalar hcard E

/-- The regularized verifier's sampled curve base point, line direction, and nonzero line scalar
have their exact product-uniform law.  This is the collision-free categorywise line regularity
used before converting to point and line proof-address distances. -/
theorem almssRegularVerifier_pointLineSample_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (E : (Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ) → Prop) [DecidablePred E] :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E
          (curveEval
            (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar R) R.curveParameter,
          (R.lineDirection, R.lineParameter))) =
      Probability.eventProb E := by
  classical
  letI : Nonempty (AlmssGenuineBatchRandomness (K := K) m) :=
    almssGenuineBatchRandomness_nonempty nodesFirst hnodesFirst
  let Sample :=
    (((Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ)) × AlmssFreshCurveParameter scalar)
  let F : AlmssGenuineBatchRandomness (K := K) m × Sample → Prop := fun q =>
    E
      (curveEval
        (almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
          (q.1, q.2.1.1)) q.2.2,
      q.2.1.2)
  have hfiber : ∀ r : AlmssGenuineBatchRandomness (K := K) m,
      Probability.eventProb (fun sample : Sample => F (r, sample)) = Probability.eventProb E := by
    intro r
    simpa [F, Sample, almssGenuineBatchCurveOf] using
      (almssAnchoredBatchCurve_fresh_pointLine_eventProb_eq
        (levelTag : Fin (mPrime m + 2) → K) (fun i => (blockTag i : K))
        (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict r.1 scalar hcard hfield E)
  have hproduct : Probability.eventProb F = Probability.eventProb E := by
    rw [Probability.eventProb_prod_eq_avg_right]
    calc
      Probability.avg (fun r : AlmssGenuineBatchRandomness (K := K) m =>
          Probability.eventProb (fun sample : Sample => F (r, sample))) =
          Probability.avg (fun _r : AlmssGenuineBatchRandomness (K := K) m =>
            Probability.eventProb E) := by
        apply congrArg Probability.avg
        funext r
        exact hfiber r
      _ = Probability.eventProb E := Probability.avg_const _
  calc
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E
          (curveEval
            (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar R) R.curveParameter,
          (R.lineDirection, R.lineParameter))) = Probability.eventProb F := by
      apply Probability.eventProb_equiv (almssRegularVerifierRandomnessEquiv scalar)
      intro R
      rfl
    _ = Probability.eventProb E := hproduct

/-- The line proof address of the regularized verifier is exactly uniform on all affine lines.
The independent nonzero line scalar is forgotten only after applying the product-uniform sampler
law. -/
theorem almssRegularVerifier_line_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (E : AlmssLine K m → Prop) [DecidablePred E] :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E (almssLineThrough
          (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar R) R.curveParameter R.lineDirection)) =
      Probability.eventProb E := by
  classical
  let Point := Fin (mPrime m + 1) → K
  have hsample :=
    almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar hcard hfield
      (fun sample : Point × (Point × Kˣ) => E (sample.1, sample.2.1))
  have hright :
      Probability.eventProb (fun sample : Point × (Point × Kˣ) => E (sample.1, sample.2.1)) =
        Probability.eventProb E := by
    calc
      Probability.eventProb (fun sample : Point × (Point × Kˣ) => E (sample.1, sample.2.1)) =
          Probability.eventProb (fun sample : (Point × Point) × Kˣ => E sample.1) := by
        apply Probability.eventProb_equiv (Equiv.prodAssoc Point Point Kˣ).symm
        intro sample
        rfl
      _ = Probability.eventProb E := PCP.ALMSS.eventProb_prod_fst E
  simpa [almssLineThrough] using hsample.trans hright

/-- The point proof address of the regularized verifier is exactly uniform.  Its address
is the curve base shifted by the sampled nonzero scalar times the line direction; this affine
shear is a bijection on the complete product sample. -/
theorem almssRegularVerifier_point_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (E : (Fin (mPrime m + 1) → K) → Prop) [DecidablePred E] :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E (fun j =>
          curveEval
              (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar R) R.curveParameter j +
            (R.lineParameter : K) * R.lineDirection j)) =
      Probability.eventProb E := by
  classical
  let Point := Fin (mPrime m + 1) → K
  let shift : Point × (Point × Kˣ) ≃ Point × (Point × Kˣ) :=
    { toFun := fun sample =>
        (fun j => sample.1 j + (sample.2.2 : K) * sample.2.1 j, sample.2)
      invFun := fun sample =>
        (fun j => sample.1 j - (sample.2.2 : K) * sample.2.1 j, sample.2)
      left_inv := by
        intro sample
        apply Prod.ext
        · funext j
          dsimp
          ring
        · rfl
      right_inv := by
        intro sample
        apply Prod.ext
        · funext j
          dsimp
          ring
        · rfl }
  have hsample :=
    almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar hcard hfield
      (fun sample : Point × (Point × Kˣ) =>
        E (fun j => sample.1 j + (sample.2.2 : K) * sample.2.1 j))
  have hright :
      Probability.eventProb (fun sample : Point × (Point × Kˣ) =>
          E (fun j => sample.1 j + (sample.2.2 : K) * sample.2.1 j)) =
        Probability.eventProb E := by
    calc
      Probability.eventProb (fun sample : Point × (Point × Kˣ) =>
          E (fun j => sample.1 j + (sample.2.2 : K) * sample.2.1 j)) =
          Probability.eventProb (fun sample : Point × (Point × Kˣ) => E sample.1) := by
        apply Probability.eventProb_equiv shift
        intro sample
        rfl
      _ = Probability.eventProb E := PCP.ALMSS.eventProb_prod_fst E
  exact hsample.trans hright

/-- Genuine batch randomness is the direct product of the common vector, affine pair, and sampled
condition-(2) injection. -/
noncomputable def almssGenuineBatchRandomnessEquiv
    {K : Type*} [Field K] [Fintype K] {m : ℕ} :
    AlmssGenuineBatchRandomness (K := K) m ≃
      (Fin (mPrime m) → K) × ((K × Kˣ) × (Fin (mPrime m + 3) ↪ K)) where
  toFun r :=
    (r.1.common, ((r.1.affineOffset, r.1.affineScale), Classical.choose r.2))
  invFun q :=
    ⟨{ common := q.1
       affineOffset := q.2.1.1
       affineScale := q.2.1.2
       firstNodeTuple := some q.2.2 },
      ⟨q.2.2, rfl⟩⟩
  left_inv r := by
    apply Subtype.ext
    apply (show Function.Injective
      (fun z : AlmssBatchRandomness K m =>
        (z.common, z.affineOffset, z.affineScale, z.firstNodeTuple)) by
      intro x y h
      cases x
      cases y
      simp_all)
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact (Classical.choose_spec r.2).symm
  right_inv q := by
    rcases q with ⟨common, ⟨⟨offset, scale⟩, alpha⟩⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact Prod.ext rfl rfl
      · have hs := Classical.choose_spec
          (show ∃ a, (some alpha : Option (Fin (mPrime m + 3) ↪ K)) = some a from
            ⟨alpha, rfl⟩)
        exact Option.some.inj hs |>.symm

/-- Split the common vector into the `m`-coordinate input tail queried by every input oracle and
the unused suffix of the recycled ALMSS seed. -/
noncomputable def almssCommonPrefixEquiv {K : Type*} (m : ℕ) :
    (Fin (mPrime m) → K) ≃
      (Fin m → K) × (Fin (mPrime m - m) → K) := by
  have hsplit : m + (mPrime m - m) = mPrime m := by
    simp only [mPrime]
    omega
  exact (Equiv.arrowCongr (finCongr hsplit.symm) (Equiv.refl K)).trans
    (Fin.appendEquiv m (mPrime m - m)).symm

/-- The first component of `almssCommonPrefixEquiv` is literally the input tail used by
`almssBatchQueryAddresses`. -/
theorem almssCommonPrefixEquiv_fst {K : Type*} [Field K] {m : ℕ}
    (r : AlmssBatchRandomness K m) :
    (almssCommonPrefixEquiv m r.common).1 =
      almssBatchPrefix (K := K) (m := m) (n := m) r (by
        simp only [mPrime]
        omega) := by
  funext i
  simp only [almssCommonPrefixEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Fin.appendEquiv_symm_apply]
  apply congrArg r.common
  apply Fin.ext
  rfl

/-- A genuine batch seed has an exactly uniform input-tail prefix. -/
theorem almssGenuineBatchRandomness_inputPrefix_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (E : (Fin m → K) → Prop) [DecidablePred E] :
    Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E (almssBatchPrefix (K := K) (m := m) (n := m) r.1 (by
          simp only [mPrime]
          omega))) =
      Probability.eventProb E := by
  classical
  let Suffix := Fin (mPrime m - m) → K
  let Rest := (K × Kˣ) × (Fin (mPrime m + 3) ↪ K)
  let Extra := Suffix × Rest
  let split : AlmssGenuineBatchRandomness (K := K) m ≃ (Fin m → K) × Extra :=
    almssGenuineBatchRandomnessEquiv.trans
      ((almssCommonPrefixEquiv m).prodCongr (Equiv.refl Rest) |>.trans
        (Equiv.prodAssoc (Fin m → K) Suffix Rest))
  letI : Nonempty (Fin (mPrime m + 3) ↪ K) := ⟨⟨nodesFirst, hnodesFirst⟩⟩
  letI : Nonempty Extra := inferInstance
  calc
    Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E (almssBatchPrefix (K := K) (m := m) (n := m) r.1 (by
          simp only [mPrime]
          omega))) =
        Probability.eventProb (fun q : (Fin m → K) × Extra => E q.1) := by
      apply Probability.eventProb_equiv split
      intro r
      rw [← almssCommonPrefixEquiv_fst r.1]
      rfl
    _ = Probability.eventProb E := PCP.ALMSS.eventProb_prod_fst E

/-- Every input-oracle call of the regularized verifier uses the same exactly uniform tail.  This
is the input category marginal needed by the query-weighted composition estimate. -/
theorem almssRegularVerifier_inputPrefix_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (E : (Fin m → K) → Prop) [DecidablePred E] :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E (almssBatchPrefix (K := K) (m := m) (n := m) R.batch.1 (by
          simp only [mPrime]
          omega))) =
      Probability.eventProb E := by
  classical
  let Sample :=
    (((Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ)) × AlmssFreshCurveParameter scalar)
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfield
  letI : Nonempty Sample := inferInstance
  calc
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E (almssBatchPrefix (K := K) (m := m) (n := m) R.batch.1 (by
          simp only [mPrime]
          omega))) =
        Probability.eventProb (fun q : AlmssGenuineBatchRandomness (K := K) m × Sample =>
          E (almssBatchPrefix (K := K) (m := m) (n := m) q.1.1 (by
            simp only [mPrime]
            omega))) := by
      apply Probability.eventProb_equiv (almssRegularVerifierRandomnessEquiv scalar)
      intro R
      rfl
    _ = Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E (almssBatchPrefix (K := K) (m := m) (n := m) r.1 (by
          simp only [mPrime]
          omega))) := by
      simpa only using
        (PCP.ALMSS.eventProb_prod_fst
          (A := AlmssGenuineBatchRandomness (K := K) m) (B := Sample)
          (fun r => E (almssBatchPrefix (K := K) (m := m) (n := m) r.1 (by
            simp only [mPrime]
            omega))))
    _ = Probability.eventProb E :=
      almssGenuineBatchRandomness_inputPrefix_eventProb_eq nodesFirst hnodesFirst E

/-- Every totalized ALMSS batch seed has a genuine condition-(2) representative with exactly
the same forced batch points.  For the unique fallback atom, the representative uses the
verifier's canonical injective node tuple; every other batch category is unchanged. -/
theorem almss_exists_genuine_batchPoint_eq
    {K : Type*} [Field K]
    {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m) :
    ∃ r' : AlmssGenuineBatchRandomness (K := K) m,
      ∀ n : AlmssBatchNode p h m,
        almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r'.1 n =
          almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r n := by
  cases halpha : r.firstNodeTuple with
  | some alpha =>
      refine ⟨⟨r, ⟨alpha, halpha⟩⟩, ?_⟩
      intro n
      rfl
  | none =>
      let alpha : Fin (mPrime m + 3) ↪ K := ⟨nodesFirst, hnodesFirst⟩
      let r' : AlmssBatchRandomness K m :=
        { common := r.common
          affineOffset := r.affineOffset
          affineScale := r.affineScale
          firstNodeTuple := some alpha }
      refine ⟨⟨r', ⟨alpha, rfl⟩⟩, ?_⟩
      intro n
      rcases n with j | n
      · funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [almssBatchPoint, almssAffineScalar, almssConditionTwoNodes, r', alpha, halpha]
        · simp [almssBatchPoint, r']
      · rcases n with q | n
        · rfl
        · rcases n with q | n
          · rfl
          · rcases n with q | n
            · rfl
            · rcases n with q | n
              · rfl
              · rcases n with q | i <;> rfl

/-- The curve produced by the concrete verdict for a complete verifier randomness. -/
def almssVerifierCurveOf {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    AlmssVerifierRandomness K m → AlmssCurve K h m :=
  fun R => almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R.batch scalar R.anchorPoint

/-- The paper's curve set `𝒞`: only curves that can arise from the verdict's finite sampler. -/
abbrev AlmssVerifierCurveSupport {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :=
  Set.range (almssVerifierCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)

/-- The totalized sampler and the regularized sampler generate exactly the same
curve carrier.  The fallback atom creates no additional curve: replacing it by the canonical
condition-(2) injection preserves every forced point and hence the interpolated curve. -/
theorem almssGenuineCurveSupport_eq_verifierCurveSupport
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar =
      AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar := by
  classical
  ext C
  constructor
  · rintro ⟨q, rfl⟩
    let R : AlmssVerifierRandomness K m :=
      { batch := q.1.1
        anchorPoint := q.2
        curveParameter := 0
        lineParameter := 1
        lineDirection := 0 }
    exact ⟨R, rfl⟩
  · rintro ⟨R, rfl⟩
    obtain ⟨r', hpoints⟩ :=
      almss_exists_genuine_batchPoint_eq
        (levelTag : Fin (mPrime m + 2) → K) (fun i => (blockTag i : K))
        (fun i => (enum i : K)) nodesTwo nodesFirst hnodesFirst nodesRestrict R.batch
    refine ⟨(r', R.anchorPoint), ?_⟩
    change almssAnchoredBatchCurve
        (levelTag : Fin (mPrime m + 2) → K) (fun i => (blockTag i : K))
          (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict r'.1 scalar R.anchorPoint =
      almssAnchoredBatchCurve
        (levelTag : Fin (mPrime m + 2) → K) (fun i => (blockTag i : K))
          (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict R.batch scalar R.anchorPoint
    change almssBatchCurve scalar
        (almssAnchoredBatchPoint
          (levelTag : Fin (mPrime m + 2) → K) (fun i => (blockTag i : K))
          (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict r'.1 R.anchorPoint) =
      almssBatchCurve scalar
        (almssAnchoredBatchPoint
          (levelTag : Fin (mPrime m + 2) → K) (fun i => (blockTag i : K))
          (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict R.batch R.anchorPoint)
    apply congrArg (almssBatchCurve scalar)
    funext n j
    rcases n with n | u
    · exact congrFun (hpoints n) j
    · rfl

noncomputable instance fintypeAlmssVerifierCurveSupport
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype (AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar) :=
  (Set.finite_range
    (almssVerifierCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)).fintype

/-- Equality of every singleton probability under a finite map implies equality of every
real-valued uniform average. This finite change of variables turns the exact
ALMSS event marginals into correction-cost marginals. -/
theorem avg_comp_eq_of_singleton_eventProb_eq
    {Omega A : Type*} [Fintype Omega] [Fintype A] [Nonempty Omega] [Nonempty A]
    [DecidableEq A] (q : Omega → A)
    (hprob : ∀ a : A,
      Probability.eventProb (fun omega : Omega => q omega = a) =
        Probability.eventProb (fun b : A => b = a))
    (f : A → ℝ) :
    Probability.avg (fun omega : Omega => f (q omega)) = Probability.avg f := by
  classical
  have hfiber : ∀ a : A,
      ((Finset.univ.filter (fun omega : Omega => q omega = a)).card : ℝ) /
          (Fintype.card Omega : ℝ) =
        1 / (Fintype.card A : ℝ) := by
    intro a
    calc
      ((Finset.univ.filter (fun omega : Omega => q omega = a)).card : ℝ) /
          (Fintype.card Omega : ℝ) =
          Probability.eventProb (fun omega : Omega => q omega = a) := by
        rw [Probability.eventProb_eq_filter_card_div]
        exact congrArg
          (fun s : Finset Omega => (s.card : ℝ) / (Fintype.card Omega : ℝ))
          (Finset.filter_congr_decidable Finset.univ
            (fun omega : Omega => q omega = a) (Classical.decPred _)).symm
      _ = Probability.eventProb (fun b : A => b = a) := hprob a
      _ = 1 / (Fintype.card A : ℝ) :=
        Probability.eventProb_singleton_eq_inv_card a
  unfold Probability.avg
  have hsum :
      (∑ omega : Omega, f (q omega)) =
        ∑ a : A, ∑ omega ∈ (Finset.univ.filter (fun omega : Omega => q omega = a)), f a := by
    calc
      (∑ omega : Omega, f (q omega)) =
          ∑ a : A, ∑ omega ∈ (Finset.univ.filter (fun omega : Omega => q omega = a)),
            f (q omega) := by
        symm
        exact Finset.sum_fiberwise (Finset.univ : Finset Omega) q (fun omega => f (q omega))
      _ = ∑ a : A, ∑ omega ∈ (Finset.univ.filter (fun omega : Omega => q omega = a)),
          f a := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro omega homega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at homega
        rw [homega]
  rw [hsum]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ((Finset.univ.filter (fun omega : Omega => q omega = a)).card : ℝ) *
        (f a / (Fintype.card Omega : ℝ)) =
      f a * (((Finset.univ.filter (fun omega : Omega => q omega = a)).card : ℝ) /
        (Fintype.card Omega : ℝ)) := by ring
    _ = f a * (1 / (Fintype.card A : ℝ)) := by rw [hfiber a]
    _ = f a / (Fintype.card A : ℝ) := by ring

/-- The regularized ALMSS input query has the uniform real-valued average law, not merely the
corresponding predicate law. -/
theorem almssRegularVerifier_inputPrefix_avg_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : (Fin m → K) → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (almssBatchPrefix (K := K) (m := m) (n := m) R.batch.1 (by
          simp only [mPrime]
          omega))) =
      Probability.avg f := by
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
    almssRegularVerifierRandomness_nonempty nodesFirst hnodesFirst scalar hfield
  apply avg_comp_eq_of_singleton_eventProb_eq
  intro a
  exact almssRegularVerifier_inputPrefix_eventProb_eq nodesFirst hnodesFirst scalar hfield
    (fun x => x = a)

/-- The regularized ALMSS point query has the uniform real-valued average law. -/
theorem almssRegularVerifier_point_avg_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : (Fin (mPrime m + 1) → K) → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (fun j =>
          curveEval
              (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar R) R.curveParameter j +
            (R.lineParameter : K) * R.lineDirection j)) =
      Probability.avg f := by
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
    almssRegularVerifierRandomness_nonempty nodesFirst hnodesFirst scalar hfield
  apply avg_comp_eq_of_singleton_eventProb_eq
  intro a
  exact almssRegularVerifier_point_eventProb_eq levelTag blockTag enum nodesTwo nodesFirst
    hnodesFirst nodesRestrict scalar hcard hfield (fun x => x = a)

/-- The regularized ALMSS line query has the uniform real-valued average law. -/
theorem almssRegularVerifier_line_avg_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : AlmssLine K m → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (almssLineThrough
          (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar R) R.curveParameter R.lineDirection)) =
      Probability.avg f := by
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
    almssRegularVerifierRandomness_nonempty nodesFirst hnodesFirst scalar hfield
  apply avg_comp_eq_of_singleton_eventProb_eq
  intro line
  exact almssRegularVerifier_line_eventProb_eq levelTag blockTag enum nodesTwo nodesFirst
    hnodesFirst nodesRestrict scalar hcard hfield (fun x => x = line)

/-- Bundle the regular tape's curve in the genuine supported carrier. -/
noncomputable def almssRegularVerifierGenuineCurveAddress
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar :=
  ⟨almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R,
    ⟨(R.batch, R.anchorPoint), rfl⟩⟩

/-- A regularized curve query as an element of the supported curve carrier
`AlmssVerifierCurveSupport`. -/
noncomputable def almssRegularVerifierSupportedCurveAddress
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar :=
  Set.equivOfEq
    (almssGenuineCurveSupport_eq_verifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar)
    (almssRegularVerifierGenuineCurveAddress levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar R)

/-- The regularized curve query is uniform on the genuine curve support at the level of arbitrary
real-valued correction costs. -/
theorem almssRegularVerifier_genuineCurve_avg_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (almssRegularVerifierGenuineCurveAddress levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar R)) =
      Probability.avg f := by
  obtain ⟨R₀⟩ := almssRegularVerifierRandomness_nonempty nodesFirst hnodesFirst scalar hfield
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) := ⟨R₀⟩
  letI : Nonempty
      (AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :=
    ⟨almssRegularVerifierGenuineCurveAddress levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar R₀⟩
  apply avg_comp_eq_of_singleton_eventProb_eq
  intro C
  simpa [almssRegularVerifierGenuineCurveAddress, Subtype.ext_iff] using
    (almssRegularVerifierCurve_eventProb_eq levelTag blockTag enum nodesTwo hnodesTwo nodesFirst
      nodesRestrict scalar hcard hfield (fun curve => curve = C.1))

/-- The same real-valued curve marginal on the supported curve carrier
`AlmssVerifierCurveSupport`. -/
theorem almssRegularVerifier_supportedCurve_avg_eq
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (almssRegularVerifierSupportedCurveAddress levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R)) =
      Probability.avg f := by
  let e := Set.equivOfEq
    (almssGenuineCurveSupport_eq_verifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar)
  calc
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (almssRegularVerifierSupportedCurveAddress levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R)) =
        Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          (fun C => f (e C))
            (almssRegularVerifierGenuineCurveAddress levelTag blockTag enum nodesTwo nodesFirst
              nodesRestrict scalar R)) := by rfl
    _ = Probability.avg (fun C => f (e C)) :=
      almssRegularVerifier_genuineCurve_avg_eq levelTag blockTag enum nodesTwo hnodesTwo nodesFirst
        hnodesFirst nodesRestrict scalar hcard hfield (fun C => f (e C))
    _ = Probability.avg f := Probability.avg_equiv e f

/-- The verifier-generated curve carrier is no larger than the complete finite sampler. -/
theorem almssVerifierCurveSupport_card_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype.card (AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar) ≤ Fintype.card (AlmssVerifierRandomness K m) := by
  exact Fintype.card_le_of_surjective
    (Set.rangeFactorization
      (almssVerifierCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar))
    Set.rangeFactorization_surjective

/-- A finite proof-address type using exactly the curve carrier `𝒞` from the paper. -/
abbrev AlmssSupportedProofAddress {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :=
  (Fin (mPrime m + 1) → K) ⊕
    (AlmssLine K m ⊕
      AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)

/-- The supported proof table has only polynomially many point/line addresses plus one address per
    possible verifier-generated curve. -/
theorem almssSupportedProofAddress_card_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar) ≤
      Fintype.card (Fin (mPrime m + 1) → K) +
        Fintype.card (AlmssLine K m) +
          Fintype.card (AlmssVerifierRandomness K m) := by
  simp only [AlmssSupportedProofAddress, Fintype.card_sum]
  have hs := almssVerifierCurveSupport_card_le levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict scalar
  omega

/-- The preceding proof-address bound with the point and line cardinalities evaluated. -/
theorem almssSupportedProofAddress_card_le_explicit
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar) ≤
      Fintype.card K ^ (mPrime m + 1) +
        Fintype.card K ^ (2 * (mPrime m + 1)) +
          Fintype.card (AlmssVerifierRandomness K m) := by
  calc
    Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar) ≤
      Fintype.card (Fin (mPrime m + 1) → K) +
        Fintype.card (AlmssLine K m) +
          Fintype.card (AlmssVerifierRandomness K m) :=
      almssSupportedProofAddress_card_le levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        scalar
    _ = Fintype.card K ^ (mPrime m + 1) +
        Fintype.card K ^ (2 * (mPrime m + 1)) +
          Fintype.card (AlmssVerifierRandomness K m) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
      ring

/-! ### The supported proof table and query map -/

/-- The query tuple with its curve component tagged by the verifier-generated carrier. -/
abbrev AlmssSupportedQueryAddresses {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :=
  (Fin p → Fin m → K) ×
    ((Fin (mPrime m + 1) → K) ×
      (AlmssLine K m ×
        AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar))

/-- The finite reindex of the paper's supported proof-address carrier. -/
noncomputable def almssSupportedProofAddressEquiv
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar ≃
      Fin (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) :=
  Fintype.equivFin _

/-- The field-valued supported proof answer: the curve summand evaluates the total restriction at
its supported curve's underlying bounded coefficient table. -/
def almssSupportedProofAnswer {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K}
    (hh : 0 < h) (O : AlmssOracles K p h m)
    (q : AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :
    Fin (ellPP h m) → K :=
  match q with
  | .inl alpha => almssPadScalar (O.g alpha)
  | .inr (.inl line) => almssPadLine hh (O.glines line)
  | .inr (.inr curve) => O.gcurves curve.1

/-- Expand one supported proof answer into the common binary answer alphabet. -/
def almssSupportedProofAnswerBits {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (O : AlmssOracles K p h m)
    (q : AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :
    Sym (ZMod 2) (ellPP h m * k) :=
  fun z =>
    let zt := finProdFinEquiv.symm z
    bits b (almssSupportedProofAnswer hh O q zt.1) zt.2

/-- The supported proof table is the paper's restriction of `g|curves` to `𝒞`; its point and line
components are the same finite tables as in `almssProofTable`. -/
noncomputable def almssSupportedProofTable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (O : AlmssOracles K p h m) :
    Fin (Fintype.card
      (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k) :=
  fun q => almssSupportedProofAnswerBits scalar b hh O
    ((almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar).symm q)

/-- Forget the support witness in a supported query tuple. -/
def almssSupportedRawQuery {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K}
    (A : AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :
    AlmssQueryAddresses K p h m :=
  (A.1, (A.2.1, (A.2.2.1, A.2.2.2.1)))

/-- The three proof calls with the curve address retained in the supported carrier. -/
def almssSupportedThreeProofQueries {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K}
    (A : AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :
    Fin 3 →
      AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar :=
  ![Sum.inl A.2.1, Sum.inr (Sum.inl A.2.2.1), Sum.inr (Sum.inr A.2.2.2)]

/-- The field-valued supported answer tuple in the paper's query order. -/
def almssSupportedQueryAnswers {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K}
    (hh : 0 < h)
    (A : AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
    (O : AlmssOracles K p h m) :
    Fin (p + 3) → Fin (ellPP h m) → K :=
  fun s =>
    match finSumFinEquiv.symm s with
    | .inl i => almssInputAnswer (O.fs i) (A.1 i)
    | .inr j => almssSupportedProofAnswer hh O (almssSupportedThreeProofQueries A j)

/-- The verifier query tuple with the concrete curve tagged by its sampler witness. -/
noncomputable def almssSupportedVerifierQueryAddresses
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
  (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssVerifierRandomness K m) :
    AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar := by
  let curve := almssVerifierBatchCurve (H := H) levelTag blockTag enum nodesTwo
    nodesFirst nodesRestrict R.batch scalar R.anchorPoint
  let line := almssLineThrough curve R.curveParameter R.lineDirection
  let A := almssBatchQueryAddresses (p := p) R.batch curve line R.curveParameter R.lineParameter
  let C : AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar :=
    ⟨A.2.2.2, ⟨R, by
      dsimp [A, curve, almssVerifierCurveOf]
      rfl⟩⟩
  exact (A.1, (A.2.1, (A.2.2.1, C)))

/-- The supported query tuple of the regularized tape used for composition.  Its input prefix,
point, line, and curve components are exactly the four semantic addresses appearing in the
real-valued marginal theorems above. -/
noncomputable def almssRegularSupportedVerifierQueryAddresses
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar := by
  let curve := almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar R
  let line := almssLineThrough curve R.curveParameter R.lineDirection
  let A := almssBatchQueryAddresses (p := p) R.batch.1 curve line R.curveParameter R.lineParameter
  exact (A.1, (A.2.1, (A.2.2.1,
    almssRegularVerifierSupportedCurveAddress levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar R)))

/-- Forgetting the regular tape restrictions preserves the complete deterministic query tuple.
The curve components have the same value; only their range witnesses differ. -/
theorem almssRegularSupportedVerifierQueryAddresses_eq
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        hnodesFirst nodesRestrict scalar R =
      almssSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar (almssVerifierRandomnessOfRegular R) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    rfl

/-- Reindex a supported query tuple into the finite `OracleIdx` domain of Definition 5.1. -/
noncomputable def almssSupportedFiniteQuery
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (A : AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :
    Fin (p + 3) →
      OracleIdx p (Fintype.card (Fin m → K))
        (Fintype.card
          (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) :=
  fun s =>
    match finSumFinEquiv.symm s with
    | .inl i => Sum.inl (i, almssInputAddressEquiv (K := K) m (A.1 i))
    | .inr j =>
        Sum.inr
          (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar (almssSupportedThreeProofQueries A j))

/-- The paper's query tuple after the batch curve and its sampled line have been formed. -/
noncomputable def almssVerifierQueryAddresses {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssVerifierRandomness K m)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    AlmssQueryAddresses K p h m := by
  classical
  let curve := almssVerifierBatchCurve (H := H) levelTag blockTag enum nodesTwo
    nodesFirst nodesRestrict r.batch scalar r.anchorPoint
  let line := almssLineThrough curve r.curveParameter r.lineDirection
  exact almssBatchQueryAddresses r.batch curve line r.curveParameter r.lineParameter

/-! ### Field-valued oracles extracted from an arbitrary proof table -/

/-- The point oracle obtained by decoding coordinate `0` of each arbitrary scalar answer. -/
noncomputable def almssDecodedPointOracle {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ} (hh : 0 < h)
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    (Fin (mPrime m + 1) → K) → K :=
  fun alpha =>
    almssAnswerDecode b
      (X (Sum.inr (almssProofAddressEquiv (K := K) h m (Sum.inl alpha))))
      ⟨0, ellPP_pos hh⟩

/-- The degree-`d` line polynomial obtained by decoding the first `d` coordinates of each
arbitrary line answer. -/
noncomputable def almssDecodedLineOracle {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ} {hh : 0 < h}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    PCP.ALMSS.LineOracle K (mPrime m + 1) :=
  fun line =>
    ∑ j : Fin (dParam h m),
      Polynomial.C
        (almssAnswerDecode
          (b := b)
          (X (Sum.inr (almssProofAddressEquiv (K := K) h m
            (Sum.inr (Sum.inl line)))))
          (Fin.castLE (dParam_le_ellPP hh) j)) *
        Polynomial.X ^ (j : ℕ)

theorem almssDecodedLineOracle_degree {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ} {hh : 0 < h}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    PCP.ALMSS.OracleDegreeLE (almssDecodedLineOracle (hh := hh) b X) (dParam h m) := by
  intro line
  unfold almssDecodedLineOracle
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  exact (Polynomial.natDegree_C_mul_X_pow_le (R := K)
    (almssAnswerDecode
      (b := b)
      (X (Sum.inr (almssProofAddressEquiv (K := K) h m
        (Sum.inr (Sum.inl line)))))
      (Fin.castLE (dParam_le_ellPP hh) j)) (j : ℕ)).trans
    (Nat.le_of_lt j.isLt)

/-- The decoded line answer stores exactly the coefficients with indices below `dParam`, so its
degree bound is `dParam - 1`.  This strict bound is the one required by the paper's `K^d`
line-answer carrier. -/
theorem almssDecodedLineOracle_degree_pred {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ} {hh : 0 < h}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    PCP.ALMSS.OracleDegreeLE (almssDecodedLineOracle (hh := hh) b X)
      (dParam h m - 1) := by
  intro line
  unfold almssDecodedLineOracle
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  refine (Polynomial.natDegree_C_mul_X_pow_le (R := K)
    (almssAnswerDecode
      (b := b)
      (X (Sum.inr (almssProofAddressEquiv (K := K) h m
        (Sum.inr (Sum.inl line)))))
      (Fin.castLE (dParam_le_ellPP hh) j)) (j : ℕ)).trans ?_
  have hd : 0 < dParam h m := dParam_pos hh
  omega

theorem almssDecodedLineOracle_eval {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ} {hh : 0 < h}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    ∀ (line : AlmssLine K m) (t : K),
      (almssDecodedLineOracle (hh := hh) b X line).eval t =
        ∑ j : Fin (dParam h m),
          almssAnswerDecode
            (b := b)
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inl line)))))
            (Fin.castLE (dParam_le_ellPP hh) j) * t ^ (j : ℕ) := by
  intro line t
  unfold almssDecodedLineOracle
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.eval_mul_X_pow]
  simp

/-- The polynomial obtained by decoding all coordinates of an arbitrary curve answer. -/
noncomputable def almssDecodedCurveOracle {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    AlmssCurve K h m → Polynomial K :=
  fun curve =>
    ∑ r : Fin (ellPP h m),
      Polynomial.C
        (almssAnswerDecode
          (b := b)
          (X (Sum.inr (almssProofAddressEquiv (K := K) h m
            (Sum.inr (Sum.inr curve)))))
          r) *
        Polynomial.X ^ (r : ℕ)

theorem almssDecodedCurveOracle_eval {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    ∀ (curve : AlmssCurve K h m) (t : K),
      (almssDecodedCurveOracle b X curve).eval t =
        ∑ r : Fin (ellPP h m),
          almssAnswerDecode
            (b := b)
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr curve)))))
            r * t ^ (r : ℕ) := by
  intro curve t
  unfold almssDecodedCurveOracle
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Polynomial.eval_mul_X_pow]
  simp

/-- The curve answer has one decoded coefficient for every coordinate of the common padded
answer, so its degree bound comes from the representation itself and does not use any
consistency or soundness hypothesis. -/
theorem almssDecodedCurveOracle_natDegree_lt_ellPP {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ}
    (hh : 0 < h)
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (curve : AlmssCurve K h m) :
    (almssDecodedCurveOracle b X curve).natDegree < ellPP h m := by
  classical
  unfold almssDecodedCurveOracle
  have hpos : 0 < ellPP h m := ellPP_pos hh
  refine (Polynomial.natDegree_sum_le_of_forall_le
    (Finset.univ : Finset (Fin (ellPP h m)))
    (n := ellPP h m - 1) _ ?_).trans_lt (Nat.sub_lt hpos (by omega))
  intro r hr
  exact (Polynomial.natDegree_C_mul_X_pow_le (R := K)
    (almssAnswerDecode
      (b := b)
      (X (Sum.inr (almssProofAddressEquiv (K := K) h m
        (Sum.inr (Sum.inr curve)))))
      r) (r : ℕ)).trans (by omega)

/-- The bounded curve answer can be viewed as a one-variable multivariate polynomial without
increasing its degree.  This is the representation used by the collision estimate of ALMSS
Lemma 57. -/
theorem almssDecodedCurveOracle_toMvPolynomial_totalDegree_le {K : Type} [Field K]
    [Fintype K] [Algebra (ZMod 2) K]
    {p h m k : ℕ}
    (hh : 0 < h)
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (curve : AlmssCurve K h m) :
    (Polynomial.toMvPolynomial (0 : Fin 1) (almssDecodedCurveOracle b X curve)).totalDegree ≤
      ellPP h m := by
  have hpoly :
      (Polynomial.toMvPolynomial (0 : Fin 1) (almssDecodedCurveOracle b X curve)).totalDegree ≤
        (almssDecodedCurveOracle b X curve).natDegree := by
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow
        (almssDecodedCurveOracle b X curve)]
    simp only [map_sum, map_mul, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, map_pow]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    calc
      (MvPolynomial.C ((almssDecodedCurveOracle b X curve).coeff i) *
          MvPolynomial.X (0 : Fin 1) ^ i).totalDegree ≤
          (MvPolynomial.C ((almssDecodedCurveOracle b X curve).coeff i)).totalDegree +
            (MvPolynomial.X (0 : Fin 1) ^ i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = i := by simp
      _ ≤ (almssDecodedCurveOracle b X curve).natDegree := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact hpoly.trans (Nat.le_of_lt (almssDecodedCurveOracle_natDegree_lt_ellPP hh b X curve))

/-- The independent-anchor correction estimate for the decoded arbitrary curve answer.  As in the
paper, the answer is decoded only after the complete curve sample has been fixed, and its full
padded degree budget is `ellPP`. -/
theorem almssAnchoredBatchCurve_decodedCurve_correction_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) → K)
    (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (A : (Fin (mPrime m + 1) → K) → K)
    (B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hB : ∀ ab, (B ab).natDegree ≤ dParam h m)
    (hP : P.totalDegree ≤ dParam h m) :
    Probability.eventProb
        (fun rand :
            (Fin (mPrime m + 1) → K) ×
              ((Fin 1 → K) × ((Fin (mPrime m + 1) → K) × Kˣ)) =>
          let curve :=
            almssAnchoredBatchCurve levelTag
              (fun i => (blockTag i : K)) (fun i => (enum i : K))
              nodesTwo nodesFirst nodesRestrict r scalar rand.1
          let curvePoint := curveEval curve (rand.2.1 0)
          (B (curvePoint, rand.2.2.1)).eval (rand.2.2.2 : K) =
              A (fun i => curvePoint i + (rand.2.2.2 : K) * rand.2.2.1 i) ∧
            MvPolynomial.eval rand.2.1
                (Polynomial.toMvPolynomial (0 : Fin 1)
                  (almssDecodedCurveOracle b X curve)) =
              (B (curvePoint, rand.2.2.1)).eval 0 ∧
            ∃ n : AlmssBatchNode.{u} p h m,
              MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
                  (Polynomial.toMvPolynomial (0 : Fin 1)
                    (almssDecodedCurveOracle b X curve)) ≠
                MvPolynomial.eval
                  (almssBatchPoint levelTag (fun i => (blockTag i : K))
                    (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict r n) P) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let Q : (Fin (mPrime m + 1) → K) → MvPolynomial (Fin 1) K := fun anchorPoint =>
    Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b X
        (almssAnchoredBatchCurve levelTag
          (fun i => (blockTag i : K)) (fun i => (enum i : K))
          nodesTwo nodesFirst nodesRestrict r scalar anchorPoint))
  have hQ : ∀ anchorPoint : Fin (mPrime m + 1) → K, (Q anchorPoint).totalDegree ≤ ellPP h m := by
    intro anchorPoint
    exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b X
      (almssAnchoredBatchCurve levelTag
        (fun i => (blockTag i : K)) (fun i => (enum i : K))
        nodesTwo nodesFirst nodesRestrict r scalar anchorPoint)
  have hdegree : dParam h m *
      (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m := by
    have hcardAnchored :
        Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
          Fintype.card (AlmssBatchNode.{u} p h m) + 1 :=
      card_almssAnchoredBatchNode (p := p) (h := h) (m := m)
    rw [hcardAnchored]
    have hmul := Nat.mul_le_mul_left (dParam h m) hcard
    simpa [ellPP, Nat.mul_comm] using hmul
  have hcorr :=
    almssAnchoredBatchCurve_forcedNode_correction_eventProb_le
      (d := dParam h m) (q := ellPP h m)
      levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r scalar hcard
      A B P hB hP Q hQ hdegree
  simpa [Q] using hcorr

/-- The anchored correction event lifted to the full verifier sampler.  This is the finite product
reindex needed by the modified-soundness proof: the batch seed, anchor, curve parameter,
direction, and nonzero line scalar all remain independent coordinates of the event. -/
theorem almssFullSampler_forcedNode_correction_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) → K)
    (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (A : (Fin (mPrime m + 1) → K) → K)
    (B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hB : ∀ ab, (B ab).natDegree ≤ dParam h m)
    (hP : P.totalDegree ≤ dParam h m)
    (Q : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) → MvPolynomial (Fin 1) K)
    (hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m)
    (hdegree :
      dParam h m * (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m) :
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let curve := almssAnchoredBatchCurve levelTag (fun i => (blockTag i : K))
        (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict R.batch scalar R.anchorPoint
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) =
          A (fun i => point i + (R.lineParameter : K) * R.lineDirection i) ∧
        MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter) (Q R.batch R.anchorPoint) =
          (B (point, R.lineDirection)).eval 0 ∧
        ∃ n : AlmssBatchNode.{u} p h m,
          MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n)) (Q R.batch R.anchorPoint) ≠
            MvPolynomial.eval
              (almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
                nodesTwo nodesFirst nodesRestrict R.batch n) P) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  letI : Nonempty (AlmssBatchRandomness K m) :=
    ⟨{ common := 0, affineOffset := 0, affineScale := 1, firstNodeTuple := none }⟩
  let Point := Fin (mPrime m + 1) → K
  let U := Fin 1 → K
  let Inner := U × (Point × Kˣ)
  let Corr := Point × Inner
  let Target := AlmssBatchRandomness K m × Corr
  let e : AlmssVerifierRandomness K m ≃ Target :=
    { toFun := fun R =>
        (R.batch, (R.anchorPoint, (fun _ : Fin 1 => R.curveParameter,
          (R.lineDirection, R.lineParameter))))
      invFun := fun q =>
        { batch := q.1
          anchorPoint := q.2.1
          curveParameter := q.2.2.1 0
          lineParameter := q.2.2.2.2
          lineDirection := q.2.2.2.1 }
      left_inv := by
        intro R
        cases R
        rfl
      right_inv := by
        intro q
        rcases q with ⟨r, a, u, d, s⟩
        have hu : (fun _ : Fin 1 => u 0) = u := by
          funext i
          simpa [Fin.eq_zero i]
        simp [hu] }
  let Hcorr : Target → Prop := fun q =>
    let r := q.1
    let a := q.2.1
    let u := q.2.2.1
    let d := q.2.2.2.1
    let s := q.2.2.2.2
    let curve :=
      almssAnchoredBatchCurve levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
        nodesTwo nodesFirst nodesRestrict r scalar a
    let point := curveEval curve (u 0)
    (B (point, d)).eval (s : K) =
        A (fun i => point i + (s : K) * d i) ∧
      MvPolynomial.eval u (Q r a) = (B (point, d)).eval 0 ∧
      ∃ n : AlmssBatchNode.{u} p h m,
        MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n)) (Q r a) ≠
          MvPolynomial.eval
            (almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
              nodesTwo nodesFirst nodesRestrict r n) P
  have hfiber : ∀ r : AlmssBatchRandomness K m,
      Probability.eventProb (fun z : Corr => Hcorr (r, z)) ≤
        PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    intro r
    have h := almssAnchoredBatchCurve_forcedNode_correction_eventProb_le
      (levelTag := levelTag) (blockTag := blockTag) (enum := enum)
      (nodesTwo := nodesTwo) (nodesFirst := nodesFirst)
      (nodesRestrict := nodesRestrict) (r := r) (scalar := scalar) (hcard := hcard)
      (A := A) (B := B) (P := P) (hB := hB) (hP := hP) (Q := Q r) (hQ := hQ r)
      (hdegree := hdegree)
    simpa [Hcorr, Corr, Inner, U, Point] using h
  have havg : Probability.eventProb Hcorr ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    rw [Probability.eventProb_prod_eq_avg_right Hcorr]
    calc
      Probability.avg (fun r : AlmssBatchRandomness K m =>
          Probability.eventProb (fun z : Corr => Hcorr (r, z))) ≤
          Probability.avg (fun _r : AlmssBatchRandomness K m =>
            PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
              (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
                (ellPP h m : ℕ) / (Fintype.card K : ℝ)) := by
        apply Probability.avg_le_avg
        intro r
        exact hfiber r
      _ = PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
        apply Probability.avg_const
  have hequiv :
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        let curve := almssAnchoredBatchCurve levelTag (fun i => (blockTag i : K))
          (fun i => (enum i : K)) nodesTwo nodesFirst nodesRestrict R.batch scalar R.anchorPoint
        let point := curveEval curve R.curveParameter
        (B (point, R.lineDirection)).eval (R.lineParameter : K) =
            A (fun i => point i + (R.lineParameter : K) * R.lineDirection i) ∧
          MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter) (Q R.batch R.anchorPoint) =
            (B (point, R.lineDirection)).eval 0 ∧
          ∃ n : AlmssBatchNode.{u} p h m,
              MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n)) (Q R.batch R.anchorPoint) ≠
              MvPolynomial.eval
                (almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
                  nodesTwo nodesFirst nodesRestrict R.batch n) P) =
        Probability.eventProb Hcorr := by
    apply Probability.eventProb_equiv e
    intro R
    rcases R with ⟨r, a, u, s, d⟩
    simp [e, Hcorr, Point, U, Inner, Corr]
  rw [hequiv]
  exact havg

/-- The supported finite Definition-5.1 data for the corrected ALMSS construction.  It uses the
paper's curve carrier `𝒞`, so its proof length counts only verifier-generated curves. -/
noncomputable def almssSupportedVerifierData {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m) :
    LinearInnerVerifierData (ZMod 2) p ell (p + 3) (ellPP h m * k) := by
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  exact
    { n := Fintype.card (Fin m → K)
      N := Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
      Rand := AlmssVerifierRandomness K m
      E := almssInputEncoding H Eorig b
      P := fun L x =>
        almssSupportedProofTable scalar b hh
          (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
            (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag)
      query := fun _ R s =>
        almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
          (almssSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
            nodesRestrict scalar R) s
      cond := fun L R =>
        LinearConditions.mk (almssBinaryConditionMatrix
          (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
            (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
            R.curveParameter R.lineParameter
            (fun i => almssForcedScalar scalar (almssInputBatchNode i)))) }

/-- The regularized supported verifier data used by composition.  It keeps the supported proof
carrier and honest tables, but uses condition-(2) randomness from a sampled injection and a fresh
curve parameter in place of the totalized random tape, whose samples can collide. -/
noncomputable def almssRegularSupportedVerifierData
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K) :
    LinearInnerVerifierData (ZMod 2) p ell (p + 3) (ellPP h m * k) := by
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
    almssRegularVerifierRandomness_nonempty nodesFirst hnodesFirst scalar hfield
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  exact
    { n := Fintype.card (Fin m → K)
      N := Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
      Rand := AlmssRegularVerifierRandomness K p h m scalar
      E := almssInputEncoding H Eorig b
      P := fun L x =>
        almssSupportedProofTable scalar b hh
          (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
            (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag)
      query := fun _ R s =>
        almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
          (almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
            hnodesFirst nodesRestrict scalar R) s
      cond := fun L R =>
        LinearConditions.mk (almssBinaryConditionMatrix
          (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch.1
            (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
            R.curveParameter R.lineParameter
            (fun i => almssForcedScalar scalar (almssInputBatchNode i)))) }

/-- Lemma 5.4's categorywise correction step.  A pointwise majorant for every queried block
on the regular tape bounds, separately, the physical averages over each input table, the point
table, the collision-free line table, and the genuine supported curve table. -/
theorem almssRegular_categorywiseCorrection_avg_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (d : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → ℝ)
    (e : AlmssRegularVerifierRandomness K p h m scalar → ℝ)
    (hquery : ∀ R s,
      d (almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
        (almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R) s) ≤ e R) :
    (∀ i : Fin p,
      Probability.avg (fun a : Fin m → K =>
        d (Sum.inl (i, almssInputAddressEquiv (K := K) m a))) ≤ Probability.avg e) ∧
    Probability.avg (fun point : Fin (mPrime m + 1) → K =>
      d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar (Sum.inl point)))) ≤ Probability.avg e ∧
    Probability.avg (fun line : AlmssLine K m =>
      d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar (Sum.inr (Sum.inl line))))) ≤ Probability.avg e ∧
    Probability.avg (fun curve :
      AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar =>
      d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar (Sum.inr (Sum.inr curve))))) ≤ Probability.avg e := by
  constructor
  · intro i
    rw [← almssRegularVerifier_inputPrefix_avg_eq nodesFirst hnodesFirst scalar hfield]
    apply Probability.avg_le_avg
    intro R
    simpa [almssSupportedFiniteQuery, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses] using hquery R (finSumFinEquiv (Sum.inl i))
  constructor
  · rw [← almssRegularVerifier_point_avg_eq levelTag blockTag enum nodesTwo nodesFirst hnodesFirst
      nodesRestrict scalar hcard hfield]
    apply Probability.avg_le_avg
    intro R
    simpa [almssSupportedFiniteQuery, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssSupportedThreeProofQueries, almssLineThrough] using
      hquery R (finSumFinEquiv (Sum.inr (0 : Fin 3)))
  constructor
  · rw [← almssRegularVerifier_line_avg_eq levelTag blockTag enum nodesTwo nodesFirst hnodesFirst
      nodesRestrict scalar hcard hfield]
    apply Probability.avg_le_avg
    intro R
    simpa [almssSupportedFiniteQuery, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssSupportedThreeProofQueries, almssLineThrough] using
      hquery R (finSumFinEquiv (Sum.inr (1 : Fin 3)))
  · calc
      Probability.avg (fun curve :
          AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar =>
          d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
            nodesRestrict scalar (Sum.inr (Sum.inr curve))))) =
          Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
            d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
              nodesRestrict scalar (Sum.inr (Sum.inr
                (almssRegularVerifierSupportedCurveAddress levelTag blockTag enum nodesTwo
                  nodesFirst hnodesFirst nodesRestrict scalar R)))))) :=
        (almssRegularVerifier_supportedCurve_avg_eq levelTag blockTag enum nodesTwo hnodesTwo
          nodesFirst hnodesFirst nodesRestrict scalar hcard hfield
          (fun curve =>
            d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
              nodesRestrict scalar (Sum.inr (Sum.inr curve)))))).symm
      _ ≤ Probability.avg e := by
        apply Probability.avg_le_avg
        intro R
        simpa [almssSupportedFiniteQuery, almssRegularSupportedVerifierQueryAddresses,
          almssBatchQueryAddresses, almssSupportedThreeProofQueries] using
          hquery R (finSumFinEquiv (Sum.inr (2 : Fin 3)))

/-- The supported concrete verifier has the same input encoding as the unrestricted data, so the
complete-grid distance estimate supplies its Definition-5.1 `E_dist` field directly. -/
theorem almssSupportedVerifierData_E_dist {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : 2 * (m * (h - 1)) ≤ Fintype.card K) :
    ∀ x y : Fin ell → ZMod 2, x ≠ y →
      (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
        (PCP.RobustLTC.hammingDistance
          ((almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
            nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).E x)
          ((almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
            nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).E y) : ℝ) := by
  intro x y hxy
  have hH : H.card = h := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr enum).symm
  change (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
    (PCP.RobustLTC.hammingDistance
      (almssInputEncoding H Eorig b x)
      (almssInputEncoding H Eorig b y) : ℝ)
  exact almssInputEncoding_hammingDistance_ge_half H hH Eorig b hh hfield x y hxy

/-- The regular tape changes only the verifier randomness and query distribution.  Its input
encoding is the same complete-grid word, so the same relative-distance calculation supplies the
regular Definition-5.1 data's `E_dist` field. -/
theorem almssRegularSupportedVerifierData_E_dist
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (hfield : 2 * (m * (h - 1)) ≤ Fintype.card K) :
    ∀ x y : Fin ell → ZMod 2, x ≠ y →
      (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
        (PCP.RobustLTC.hammingDistance
          ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
            hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).E x)
          ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
            hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).E y) :
          ℝ) := by
  intro x y hxy
  have hH : H.card = h := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr enum).symm
  change (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
    (PCP.RobustLTC.hammingDistance
      (almssInputEncoding H Eorig b x)
      (almssInputEncoding H Eorig b y) : ℝ)
  exact almssInputEncoding_hammingDistance_ge_half H hH Eorig b hh hfield x y hxy

/-- The finite view of the supported canonical word is exactly the supported field-valued answer
tuple expanded into binary coordinates. -/
theorem almssSupportedVerifierData_view_canonical {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin p → Sym (ZMod 2) ell)
    (R : AlmssVerifierRandomness K m) :
    let V := almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let A := almssSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar R
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
      (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag
    V.view L (V.canonical L x) R =
      almssResponseBits b (almssSupportedQueryAnswers hh A O) := by
  unfold LinearInnerVerifierData.view LinearInnerVerifierData.canonical
  dsimp [almssSupportedVerifierData]
  funext z
  let slot := finProdFinEquiv.symm z
  have hz : z = finProdFinEquiv slot := (finProdFinEquiv.apply_symm_apply z).symm
  rw [hz]
  rcases hslot : finSumFinEquiv.symm slot.1 with i | j
  · simp [almssSupportedFiniteQuery, almssSupportedQueryAnswers, almssResponseBits, hslot,
      almssInputEncoding, almssInputAnswerBits, almssInputAnswer,
      almssHonestOracles, almssPadScalar]
    have hflat : (fun j => flatten x (finProdFinEquiv (i, j))) = x i := by
      funext j
      simp [flatten]
    rw [hflat]
  · fin_cases j <;>
      simp [almssSupportedFiniteQuery, almssSupportedQueryAnswers, almssResponseBits, hslot,
        almssSupportedProofTable, almssSupportedProofAnswerBits, almssSupportedProofAnswer,
        almssSupportedThreeProofQueries, almssHonestOracles, almssPadScalar]

/-- The supported concrete verifier accepts its canonical word on every sampled seed whenever the
input tuple satisfies the original homogeneous system. The proof is the same condition-matrix
calculation as for the unrestricted table, but its sampled curve address is tagged by the
witness already carried by `AlmssSupportedVerifierQueryAddresses`. -/
theorem almssSupportedVerifierData_completeness {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin p → Sym (ZMod 2) ell) (hsat : L.Sat (flatten x))
    (R : AlmssVerifierRandomness K m) :
    (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R
      ((almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).canonical L x) := by
  classical
  let y := almssWidthThreeAuxPositive L (flatten x)
  have hy : AlmssWidthThreeSat hq L (flatten x) y :=
    almssWidthThreeAuxPositive_sat hq L (flatten x) hsat
  let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
    (flatten x) y levelTag
  have hC : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O :=
    almssHonestChecks_of_sat H enum blockTag Eorig Eaux hzero hone hq L
      (flatten x) y levelTag hh hy
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  let A := almssSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict scalar R
  have hpoint : ∀ n : AlmssBatchNode p h m, curveEval A.2.2.2.1
      (almssForcedScalar scalar n) =
      almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
        nodesTwo nodesFirst nodesRestrict R.batch n := by
    intro n
    have hi := almssAnchoredBatchCurve_eval_forcedNode
      (h := h) (m := m) (levelTag : Fin (mPrime m + 2) → K)
      (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict R.batch scalar R.anchorPoint hcard n
    change curveEval
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint)
        (scalar (.inl n)) =
      almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
        nodesTwo nodesFirst nodesRestrict R.batch n
    simpa [almssSupportedVerifierQueryAddresses, almssVerifierBatchCurve,
      almssSupportedRawQuery] using hi
  have hinputTail : ∀ i : Fin p,
      A.1 i = almssBatchPrefix R.batch (by
        simp only [mPrime]
        omega) := by
    intro i
    rfl
  have hpointLine : A.2.1 = lineEval A.2.2.1 (R.lineParameter : K) := by
    change (fun j => curveEval
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint) R.curveParameter j +
          (R.lineParameter : K) * R.lineDirection j) =
      lineEval (almssLineThrough
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint) R.curveParameter R.lineDirection) (R.lineParameter : K)
    exact (almssLineThrough_eval_at
      (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch scalar R.anchorPoint) R.curveParameter (R.lineParameter : K)
      R.lineDirection).symm
  have hlineCurve : lineEval A.2.2.1 0 =
      curveEval A.2.2.2.1 R.curveParameter := by
    change lineEval (almssLineThrough
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint) R.curveParameter R.lineDirection) 0 =
      curveEval (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch scalar R.anchorPoint) R.curveParameter
    exact almssLineThrough_eval
      (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch scalar R.anchorPoint) R.curveParameter R.lineDirection
  have hcurveInput : ∀ i : Fin p,
      curveEval A.2.2.2.1 (almssForcedScalar scalar (almssInputBatchNode i)) =
      Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
        (padZero m (Fin.cons (blockTag i.castSucc : K) (A.1 i))) := by
    intro i
    have hi := almssAnchoredBatchCurve_eval_forcedNode
      (h := h) (m := m) (levelTag : Fin (mPrime m + 2) → K)
      (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict R.batch scalar R.anchorPoint hcard
      (almssInputBatchNode i)
    have hbatchPoint :
        almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun i => (blockTag i : K)) (fun i => (enum i : K))
            nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i) =
          almssInputBatchPoint levelTag (fun i => (blockTag i : K)) R.batch i := by
      rfl
    rw [hbatchPoint] at hi
    change curveEval
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint)
        (scalar (.inl (almssInputBatchNode i))) =
      almssInputBatchPoint levelTag (fun i => (blockTag i : K)) R.batch i
    simpa [almssSupportedVerifierQueryAddresses, almssVerifierBatchCurve,
      almssSupportedRawQuery] using hi
  let Araw := almssSupportedRawQuery A
  have hcombined :=
    AlmssChecks.combinedRho_sat_honest enum levelTag blockTag Eorig Eaux hzero hone hq L O hC b hh
      nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict R.batch
      (almssForcedScalar scalar) hcard' Araw hpoint hinputTail R.curveParameter R.lineParameter
      (fun i => almssForcedScalar scalar (almssInputBatchNode i))
      hpointLine hlineCurve hcurveInput
  have hanswers :
      almssSupportedQueryAnswers hh A O =
        almssQueryAnswers hh Araw O := by
    funext s
    rcases hslot : finSumFinEquiv.symm s with i | j
    · simp [Araw, almssSupportedQueryAnswers, almssQueryAnswers, almssSupportedRawQuery, hslot]
    · fin_cases j <;>
        simp [Araw, almssSupportedQueryAnswers, almssQueryAnswers, almssSupportedRawQuery,
          almssSupportedThreeProofQueries, almssThreeProofQueries, almssSupportedProofAnswer,
          almssProofAnswer, hslot]
  have hview := almssSupportedVerifierData_view_canonical enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L x R
  change LinearConditions.Sat (LinearConditions.mk (almssBinaryConditionMatrix
      (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
        (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
        R.curveParameter R.lineParameter
        (fun i => almssForcedScalar scalar (almssInputBatchNode i)))))
    ((almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L
      ((almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).canonical L x) R)
  rw [hview]
  rw [hanswers]
  simpa [O, y, Araw] using hcombined

/-- The regular verifier retains perfect completeness pointwise.  This uses the exact deterministic
query equality above and the identical condition matrix; it does not compare the two randomness
distributions. -/
theorem almssRegularSupportedVerifierData_completeness
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin p → Sym (ZMod 2) ell) (hsat : L.Sat (flatten x))
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts L R
      ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).canonical
        L x) := by
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  have hold := almssSupportedVerifierData_completeness enum levelTag blockTag Eorig Eaux hzero
    hone hq b hh nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
    hcard L x hsat Rold
  have hquery := almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum nodesTwo
    nodesFirst hnodesFirst nodesRestrict scalar R
  have hquery' :
      almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R =
        almssSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar Rold := by
    simpa [Rold] using hquery
  have hcond : Vreg.cond L R = Vold.cond L Rold := by
    rfl
  have hview : Vreg.view L (Vreg.canonical L x) R =
      Vold.view L (Vold.canonical L x) Rold := by
    funext z
    unfold LinearInnerVerifierData.view LinearInnerVerifierData.canonical
    dsimp [Vreg, Vold, almssRegularSupportedVerifierData, almssSupportedVerifierData]
    rw [hquery']
    rfl
  unfold LinearInnerVerifierData.accepts at hold ⊢
  rw [hcond, hview]
  exact hold

/-! ### Transport from the supported proof table to the bounded address domain -/

/-- Forget the support witness and view a supported proof address as an address in the original
bounded proof domain. -/
def almssOldAddressOfSupported
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K}
    (q : AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :
    AlmssProofAddress K h m :=
  match q with
  | .inl alpha => .inl alpha
  | .inr (.inl line) => .inr (.inl line)
  | .inr (.inr curve) => .inr (.inr curve.1)

/-- Choose a supported representative for every bounded curve address, using a fixed point address
when the curve cannot arise from the concrete sampler. The fallback is never queried by the
supported verifier, but makes the transport total on the totalized finite address domain. -/
noncomputable def almssSupportedAddressOfOld
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (q : AlmssProofAddress K h m) :
    AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar :=
  match q with
  | .inl alpha => .inl alpha
  | .inr (.inl line) => .inr (.inl line)
  | .inr (.inr curve) =>
      if hcurve : curve ∈
          AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar then
        .inr (.inr ⟨curve, hcurve⟩)
      else
        .inl (fun _ => 0)

theorem almssSupportedAddressOfOld_retract
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    ∀ q : AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar,
      almssSupportedAddressOfOld levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
        (almssOldAddressOfSupported q) = q := by
  intro q
  cases q with
  | inl alpha => rfl
  | inr q =>
      cases q with
      | inl line => rfl
      | inr curve =>
          simp [almssSupportedAddressOfOld, almssOldAddressOfSupported, curve.property]

/-- Reindex the totalized proof address domain through the supported representative map. -/
noncomputable def almssSupportedProofIndexOfOld
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (q : Fin (Fintype.card (AlmssProofAddress K h m))) :
    Fin (Fintype.card
      (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) :=
  almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
    (almssSupportedAddressOfOld levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
      ((almssProofAddressEquiv (K := K) h m).symm q))

theorem almssSupportedProofIndexOfOld_on_supported
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (q : AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :
    almssSupportedProofIndexOfOld levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
      ((almssProofAddressEquiv (K := K) h m) (almssOldAddressOfSupported q)) =
      almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar q := by
  unfold almssSupportedProofIndexOfOld
  rw [Equiv.symm_apply_apply]
  rw [almssSupportedAddressOfOld_retract levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar q]

theorem almssSupportedAddressOfOld_query
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K}
    (A : AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
    (hcurve : A.2.2.2.1 ∈
      AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
    (j : Fin 3) :
    almssSupportedAddressOfOld levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
        (almssThreeProofQueries (almssSupportedRawQuery A) j) =
      almssSupportedThreeProofQueries A j := by
  fin_cases j
  · rfl
  · rfl
  · simp [almssSupportedAddressOfOld, almssSupportedThreeProofQueries,
      almssThreeProofQueries, almssSupportedRawQuery, hcurve]

/-- Lift a supported arbitrary proof table to the totalized finite address domain. This only
chooses a supported value for each address; generated queries always land in the retraction's
supported part. -/
noncomputable def almssSupportedOracleLift
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m k : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k))
    (q : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m))) :
    Sym (ZMod 2) (ellPP h m * k) :=
  match q with
  | .inl input => X (.inl input)
  | .inr proof =>
      X (.inr (almssSupportedProofIndexOfOld levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar proof))

theorem almssSupportedOracleLift_finiteQuery
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m k : ℕ} {H : Finset K}
    {levelTag : Fin (mPrime m + 2) ↪ K} {blockTag : Fin (p + 1) ↪ H}
    {enum : Fin h ≃ H} {nodesTwo : Fin 2 → K}
    {nodesFirst : Fin (mPrime m + 3) → K}
    {nodesRestrict : Fin (h + 1) → K}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K}
    (A : AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
    (hcurve : A.2.2.2.1 ∈
      AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k))
    (s : Fin (p + 3)) :
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
      (almssFiniteQuery (almssSupportedRawQuery A) s) =
      X (almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar A s) := by
  rcases hslot : finSumFinEquiv.symm s with i | j
  · simp [almssSupportedOracleLift, almssFiniteQuery, almssSupportedFiniteQuery,
      almssSupportedRawQuery, hslot]
  · simp only [almssSupportedOracleLift, almssFiniteQuery, almssSupportedFiniteQuery,
      almssSupportedRawQuery, hslot]
    congr 1
    apply congrArg (fun q => Sum.inr q)
    unfold almssSupportedProofIndexOfOld
    rw [Equiv.symm_apply_apply]
    exact congrArg
      (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
      (almssSupportedAddressOfOld_query A hcurve j)

/-- The concrete finite Definition-5.1 data for the corrected ALMSS construction.  The proof
oracle is the honest merged polynomial and its restrictions, evaluated on the input tuple;
the query and condition fields are the finite reindex and combined row family already defined
above. -/
noncomputable def almssVerifierData {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m) :
    LinearInnerVerifierData (ZMod 2) p ell (p + 3) (ellPP h m * k) :=
  by
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  exact
    { n := Fintype.card (Fin m → K)
      N := Fintype.card (AlmssProofAddress K h m)
      Rand := AlmssVerifierRandomness K m
      E := almssInputEncoding H Eorig b
      P := fun L x =>
        almssProofTable b hh
          (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
            (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag)
      query := fun _ R s =>
        almssFiniteQuery
          (almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            R scalar)
          s
      cond := fun L R =>
        LinearConditions.mk (almssBinaryConditionMatrix
          (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
            (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
            R.curveParameter R.lineParameter
            (fun i => almssForcedScalar scalar (almssInputBatchNode i)))) }

/-- The totalized verifier and the supported verifier have the same binary response view after
lifting a supported proof table.  This is the pointwise sampler-preserving transport needed
before comparing their rejection probabilities. -/
theorem almssSupportedVerifierData_view_lift {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × (Fin (p * ell))) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k)) :
    (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L
      (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X) R =
      (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L X R := by
  classical
  let A := almssSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict scalar R
  have hcurve : A.2.2.2.1 ∈
      AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar := by
    exact ⟨R, rfl⟩
  unfold LinearInnerVerifierData.view
  dsimp [almssVerifierData, almssSupportedVerifierData]
  funext z
  let slot := finProdFinEquiv.symm z
  have hz : z = finProdFinEquiv slot := (finProdFinEquiv.apply_symm_apply z).symm
  rw [hz]
  simp only [Equiv.symm_apply_apply]
  rcases hslot : finSumFinEquiv.symm slot.1 with i | j
  · simp [almssSupportedOracleLift, almssFiniteQuery, almssSupportedFiniteQuery,
      almssVerifierQueryAddresses, almssSupportedVerifierQueryAddresses,
      almssSupportedRawQuery, A, hslot]
  · simp only [almssSupportedOracleLift, almssFiniteQuery, almssSupportedFiniteQuery,
      almssVerifierQueryAddresses, almssSupportedVerifierQueryAddresses,
      almssSupportedRawQuery, A, hslot]
    congr 1
    apply congrArg (fun q => Sum.inr q)
    unfold almssSupportedProofIndexOfOld
    rw [Equiv.symm_apply_apply]
    exact congrArg
      (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
      (almssSupportedAddressOfOld_query A hcurve j)

/-- The same lifted totalized view agrees pointwise with the regular supported view after
forgetting a single regular seed.  This deterministic equality is used by the regular semantic
point/line analysis and does not identify the two seed measures. -/
theorem almssRegularSupportedVerifierData_view_lift
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L
      (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X)
      (almssVerifierRandomnessOfRegular R) =
    (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).view L X R := by
  let Rold := almssVerifierRandomnessOfRegular R
  calc
    _ = (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L X Rold :=
      almssSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Rold X
    _ = _ := by
      funext z
      unfold LinearInnerVerifierData.view
      dsimp [almssSupportedVerifierData, almssRegularSupportedVerifierData]
      rw [almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R]

/-- The supported and totalized concrete verifiers have identical rejection events under the
lift. -/
theorem almssSupportedVerifierData_rejProb_lift_eq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × (Fin (p * ell))) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k)) :
    (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L
      (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X) =
      (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X := by
  unfold LinearInnerVerifierData.rejProb
  apply congrArg Probability.eventProb
  funext R
  have hview := almssSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux hzero hone hq
    b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L R X
  unfold LinearInnerVerifierData.accepts
  rw [hview]
  rfl

/-- The finite view of the canonical word is exactly the field-level answer tuple expanded into
binary coordinates. This is the direct reindex needed by the completeness field below. -/
theorem almssVerifierData_view_canonical {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin p → Sym (ZMod 2) ell)
    (R : AlmssVerifierRandomness K m) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      R scalar
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
      (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag
    V.view L (V.canonical L x) R =
      almssResponseBits b (almssQueryAnswers hh A O) := by
  unfold LinearInnerVerifierData.view LinearInnerVerifierData.canonical
  dsimp [almssVerifierData]
  funext z
  let slot := finProdFinEquiv.symm z
  have hz : z = finProdFinEquiv slot := (finProdFinEquiv.apply_symm_apply z).symm
  rw [hz]
  rcases hslot : finSumFinEquiv.symm slot.1 with i | j
  · simp [almssFiniteQuery, almssQueryAnswers, almssResponseBits, hslot,
      almssInputEncoding, almssInputAnswerBits, almssInputAnswer,
      almssHonestOracles, almssPadScalar]
    have hflat : (fun j => flatten x (finProdFinEquiv (i, j))) = x i := by
      funext j
      simp [flatten]
    rw [hflat]
  · simp [almssFiniteQuery, almssQueryAnswers, almssResponseBits, hslot,
      almssProofTable, almssProofAnswerBits, almssProofAnswer,
      almssHonestOracles]

/-- The arbitrary finite view has the same field-valued proof coordinates as the decoded proof
table.  This is the address-level identification needed before comparing the concrete sampler
with `PCP.ALMSS.lineFailRate`. -/
theorem almssVerifierData_view_proof_coord {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (j : Fin 3) (t : Fin (ellPP h m)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict R scalar
    let value := almssResponseDecode b (V.view L X R)
    value (finSumFinEquiv (Sum.inr j)) t =
      almssAnswerDecode b
        (X (Sum.inr (almssProofAddressEquiv (K := K) h m
          (almssThreeProofQueries A j)))) t := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict R scalar
  let value := almssResponseDecode b (V.view L X R)
  change value (finSumFinEquiv (Sum.inr j)) t =
    almssAnswerDecode b
      (X (Sum.inr (almssProofAddressEquiv (K := K) h m
        (almssThreeProofQueries A j)))) t
  dsimp [value, V, A]
  unfold almssResponseDecode almssAnswerDecode
  apply congrArg b.repr.symm
  apply congrArg Finsupp.equivFunOnFinite.symm
  funext q
  simp [LinearInnerVerifierData.view, almssVerifierData, almssFiniteQuery,
    almssThreeProofQueries]

/-- The concrete verifier accepts its canonical word on every sampled seed whenever the input
tuple satisfies the original homogeneous system. This is the Definition-5.1 completeness field,
with the curve, line, and finite query reindex kept explicit. -/
theorem almssVerifierData_completeness {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin p → Sym (ZMod 2) ell) (hsat : L.Sat (flatten x))
    (R : AlmssVerifierRandomness K m) :
    (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R
      ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).canonical L x) := by
  classical
  let y := almssWidthThreeAuxPositive L (flatten x)
  have hy : AlmssWidthThreeSat hq L (flatten x) y :=
    almssWidthThreeAuxPositive_sat hq L (flatten x) hsat
  let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
    (flatten x) y levelTag
  have hC : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O :=
    almssHonestChecks_of_sat H enum blockTag Eorig Eaux hzero hone hq L
      (flatten x) y levelTag hh hy
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R scalar
  have hpoint : ∀ n : AlmssBatchNode p h m, curveEval A.2.2.2 (almssForcedScalar scalar n) =
      almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
        nodesTwo nodesFirst nodesRestrict R.batch n := by
    intro n
    have hi := almssAnchoredBatchCurve_eval_forcedNode
      (h := h) (m := m) (levelTag : Fin (mPrime m + 2) → K)
      (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict R.batch scalar R.anchorPoint hcard n
    change curveEval
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint)
        (scalar (.inl n)) =
      almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
        nodesTwo nodesFirst nodesRestrict R.batch n
    simpa [almssVerifierBatchCurve] using hi
  have hinputTail : ∀ i : Fin p,
      A.1 i = almssBatchPrefix R.batch (by
        simp only [mPrime]
        omega) := by
    intro i
    rfl
  have hpointLine : A.2.1 = lineEval A.2.2.1 (R.lineParameter : K) := by
    change (fun j => curveEval
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint) R.curveParameter j +
          (R.lineParameter : K) * R.lineDirection j) =
      lineEval (almssLineThrough
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint) R.curveParameter R.lineDirection) (R.lineParameter : K)
    exact (almssLineThrough_eval_at
      (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch scalar R.anchorPoint) R.curveParameter (R.lineParameter : K)
      R.lineDirection).symm
  have hlineCurve : lineEval A.2.2.1 0 =
      curveEval A.2.2.2 R.curveParameter := by
    change lineEval (almssLineThrough
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint) R.curveParameter R.lineDirection) 0 =
      curveEval (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch scalar R.anchorPoint) R.curveParameter
    exact almssLineThrough_eval
      (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch scalar R.anchorPoint) R.curveParameter R.lineDirection
  have hcurveInput : ∀ i : Fin p,
      curveEval A.2.2.2 (almssForcedScalar scalar (almssInputBatchNode i)) =
      Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
        (padZero m (Fin.cons (blockTag i.castSucc : K) (A.1 i))) := by
    intro i
    have hi := almssAnchoredBatchCurve_eval_forcedNode
      (h := h) (m := m) (levelTag : Fin (mPrime m + 2) → K)
      (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict R.batch scalar R.anchorPoint hcard
      (almssInputBatchNode i)
    have hbatchPoint :
        almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun i => (blockTag i : K)) (fun i => (enum i : K))
            nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i) =
          almssInputBatchPoint levelTag (fun i => (blockTag i : K)) R.batch i := by
      rfl
    rw [hbatchPoint] at hi
    change curveEval
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint)
        (scalar (.inl (almssInputBatchNode i))) =
      almssInputBatchPoint levelTag (fun i => (blockTag i : K)) R.batch i
    simpa [almssVerifierBatchCurve] using hi
  have hcombined :=
    AlmssChecks.combinedRho_sat_honest enum levelTag blockTag Eorig Eaux hzero hone hq L O hC b hh
      nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict R.batch
      (almssForcedScalar scalar) hcard' A hpoint hinputTail R.curveParameter R.lineParameter
      (fun i => almssForcedScalar scalar (almssInputBatchNode i))
      hpointLine hlineCurve hcurveInput
  have hview := almssVerifierData_view_canonical enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L x R
  change LinearConditions.Sat (LinearConditions.mk (almssBinaryConditionMatrix
      (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
        (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
        R.curveParameter R.lineParameter
        (fun i => almssForcedScalar scalar (almssInputBatchNode i)))))
    ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L
      ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo
        nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).canonical L x) R)
  rw [hview]
  simpa [O, y] using hcombined

/-- The concrete encoding field of the verifier has the paper's minimum-distance guarantee. -/
theorem almssVerifierData_E_dist {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : 2 * (m * (h - 1)) ≤ Fintype.card K) :
    ∀ x y : Fin ell → ZMod 2, x ≠ y →
      (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
        (PCP.RobustLTC.hammingDistance
          ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
            nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).E x)
          ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
            nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).E y) : ℝ) := by
  intro x y hxy
  have hH : H.card = h := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr enum).symm
  change (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
    (PCP.RobustLTC.hammingDistance
      (almssInputEncoding H Eorig b x)
      (almssInputEncoding H Eorig b y) : ℝ)
  exact almssInputEncoding_hammingDistance_ge_half H hH Eorig b hh hfield x y hxy

/-- An arbitrary accepted view of the concrete verifier, decoded through its chosen field basis,
satisfies the point/line consistency equation. This is the verifier-level form of the preceding
accepted-row implication and is the condition-(1) consequence used by modified soundness. -/
theorem almssVerifierData_accepts_pointLine {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X) :
    ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow (R.lineParameter : K)) a s *
          almssResponseDecode b
            ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
              nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L X R)
            a s = 0 := by
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let w := V.view L X R
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
    almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i)) ))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssVerifierData] using haccept
  have hpoint := almssCombined_sat_pointLine enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w)
    (by simpa [hbits] using hmatrix)
  simpa [V, w] using hpoint

/-- An arbitrary accepted view satisfies the line/curve-at-zero equation after decoding its binary
answer through the selected field basis. -/
theorem almssVerifierData_accepts_lineCurveAtZero {K : Type} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X) :
    ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssLineCurveAtZeroProofRow R.curveParameter) a s *
          almssResponseDecode b
            ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
              nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L X R)
            a s = 0 := by
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let w := V.view L X R
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
    almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i)) ))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssVerifierData] using haccept
  have hlineCurve := almssCombined_sat_lineCurveAtZero enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w)
    (by simpa [hbits] using hmatrix)
  simpa [V, w] using hlineCurve

/-! ### The point-line rejection projection -/

/-- The accepted point/line row, after the padding coordinates have been removed, is exactly the
point-versus-line evaluation equation used in the first case of the modified-soundness proof.
This is a field-level statement so that the later probability argument does not hide the finite
answer-coordinate reindex in a verifier-data assumption. -/
theorem almssPointLineRow_decode_eq {K : Type} [Field K]
    {p h m : ℕ} (hh : 0 < h) (t : K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K)
    (hpoint :
      ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow t) a s * value a s = 0)
    (hpadLine :
      ∀ s : Fin (ellPP h m), dParam h m ≤ (s : ℕ) →
        value (finSumFinEquiv (Sum.inr (1 : Fin 3))) s = 0)
    (hpadPoint :
      ∀ s : Fin (ellPP h m), (s : ℕ) ≠ 0 →
        value (finSumFinEquiv (Sum.inr (0 : Fin 3))) s = 0) :
    value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ =
      ∑ j : Fin (dParam h m),
        value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
          (Fin.castLE (dParam_le_ellPP hh) j) * t ^ (j : ℕ) := by
  classical
  let p0 : Fin (p + 3) := finSumFinEquiv (Sum.inr (0 : Fin 3))
  let p1 : Fin (p + 3) := finSumFinEquiv (Sum.inr (1 : Fin 3))
  let rzero : Fin (ellPP h m) := ⟨0, ellPP_pos hh⟩
  let v : Fin (dParam h m) → K :=
    fun j => value p1 (Fin.castLE (dParam_le_ellPP hh) j)
  let a : K := value p0 rzero
  have hv0 : ∀ r : Fin (ellPP h m),
      value p0 r = if (r : ℕ) = 0 then a else 0 := by
    intro r
    by_cases hr : (r : ℕ) = 0
    · have hr' : r = rzero := by
        apply Fin.ext
        exact hr
      rw [hr']
      rfl
    · have hz := hpadPoint r hr
      simpa [p0, hr] using hz
  have hv1 : ∀ r : Fin (ellPP h m), value p1 r = almssPadLine hh v r := by
    intro r
    by_cases hr : (r : ℕ) < dParam h m
    · let j : Fin (dParam h m) := ⟨r.1, hr⟩
      have hj : Fin.castLE (dParam_le_ellPP hh) j = r := by
        apply Fin.ext
        rfl
      calc
        value p1 r = value p1 (Fin.castLE (dParam_le_ellPP hh) j) := by rw [hj]
        _ = v j := by rfl
        _ = almssPadLine hh v (Fin.castLE (dParam_le_ellPP hh) j) :=
          (almssPadLine_apply hh v j).symm
        _ = almssPadLine hh v r := by rw [hj]
    · have hge : dParam h m ≤ (r : ℕ) := by omega
      have hz := hpadLine r hge
      have hex : ¬ ∃ j : Fin (dParam h m),
          Fin.castLE (dParam_le_ellPP hh) j = r := by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        have hjlt : (j : ℕ) < dParam h m := j.isLt
        have hjeq : (j : ℕ) = (r : ℕ) := by simpa using hv
        omega
      rw [hz]
      unfold almssPadLine
      rw [Function.extend_def]
      simp [hex]
  have hpoint' := hpoint
  rw [almssProofRow_sum] at hpoint'
  have hpoint'' :
      (∑ r : Fin (ellPP h m),
          almssPointLineRow t 0 r * value p0 r) +
        ∑ r : Fin (ellPP h m),
          almssPointLineRow t 1 r * value p1 r = 0 := by
    simpa [almssPointLineProofRow, p0, p1, Fin.sum_univ_three] using hpoint'
  have hsum :
      ∑ i : Fin 2, ∑ r : Fin (ellPP h m), almssPointLineRow t i r *
        (if i = 0 then (if (r : ℕ) = 0 then a else 0)
          else almssPadLine hh v r) = 0 := by
    rw [Fin.sum_univ_two]
    simpa [hv0, hv1] using hpoint''
  have hscalar := almssPointLineRow_sum hh t a v
  have hscalar' := hscalar
  rw [hsum] at hscalar'
  simpa [a, v, p0, p1, rzero, sub_eq_zero] using hscalar'.symm

/-- The at-zero line/curve row, after the line padding coordinates are removed, is exactly the
line's zeroth coefficient minus the curve polynomial evaluated at `u`. -/
theorem almssLineCurveAtZeroRow_decode_eq {K : Type} [Field K]
    {p h m : ℕ} (hh : 0 < h) (u : K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K)
    (hlineCurve :
      ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssLineCurveAtZeroProofRow u) a s * value a s = 0)
    (hpadLine :
      ∀ s : Fin (ellPP h m), dParam h m ≤ (s : ℕ) →
        value (finSumFinEquiv (Sum.inr (1 : Fin 3))) s = 0) :
    value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ =
      ∑ r : Fin (ellPP h m),
        value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * u ^ (r : ℕ) := by
  classical
  let p1 : Fin (p + 3) := finSumFinEquiv (Sum.inr (1 : Fin 3))
  let p2 : Fin (p + 3) := finSumFinEquiv (Sum.inr (2 : Fin 3))
  let rzero : Fin (ellPP h m) := ⟨0, ellPP_pos hh⟩
  let v : Fin (dParam h m) → K :=
    fun j => value p1 (Fin.castLE (dParam_le_ellPP hh) j)
  have hv1 : ∀ r : Fin (ellPP h m), value p1 r = almssPadLine hh v r := by
    intro r
    by_cases hr : (r : ℕ) < dParam h m
    · let j : Fin (dParam h m) := ⟨r.1, hr⟩
      have hj : Fin.castLE (dParam_le_ellPP hh) j = r := by
        apply Fin.ext
        rfl
      calc
        value p1 r = value p1 (Fin.castLE (dParam_le_ellPP hh) j) := by rw [hj]
        _ = v j := by rfl
        _ = almssPadLine hh v (Fin.castLE (dParam_le_ellPP hh) j) :=
          (almssPadLine_apply hh v j).symm
        _ = almssPadLine hh v r := by rw [hj]
    · have hge : dParam h m ≤ (r : ℕ) := by omega
      have hz := hpadLine r hge
      have hex : ¬ ∃ j : Fin (dParam h m),
          Fin.castLE (dParam_le_ellPP hh) j = r := by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        have hjlt : (j : ℕ) < dParam h m := j.isLt
        have hjeq : (j : ℕ) = (r : ℕ) := by simpa using hv
        omega
      rw [hz]
      unfold almssPadLine
      rw [Function.extend_def]
      simp [hex]
  have hlineCurve' := hlineCurve
  rw [almssProofRow_sum] at hlineCurve'
  have hlineCurve'' :
      (∑ r : Fin (ellPP h m),
          almssLineCurveAtZeroRow u 0 r * value p1 r) +
        ∑ r : Fin (ellPP h m),
          almssLineCurveAtZeroRow u 1 r * value p2 r = 0 := by
    simpa [almssLineCurveAtZeroProofRow, p1, p2, Fin.sum_univ_three] using hlineCurve'
  have hsum :
      ∑ i : Fin 2, ∑ r : Fin (ellPP h m), almssLineCurveAtZeroRow u i r *
        (if i = 0 then almssPadLine hh v r else value p2 r) = 0 := by
    rw [Fin.sum_univ_two]
    simpa [hv1] using hlineCurve''
  have hscalar := almssLineCurveAtZeroRow_sum hh u v (fun r => value p2 r)
  have hscalar' := hscalar
  rw [hsum] at hscalar'
  simpa [v, p1, p2, rzero, sub_eq_zero] using hscalar'.symm

/-- On the regular tape, decoded point/line disagreement is contained in the verifier's rejection
event.  The proof extracts the accepted row directly from the regular condition matrix, without
transporting probabilities through the totalized tape. -/
theorem almssRegularSupportedVerifierData_pointLine_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ j : Fin (dParam h m),
          value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
            (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) ≤
      V.rejProb L X := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ j : Fin (dParam h m),
          value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
            (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) ≤
    Probability.eventProb (fun R => ¬ V.accepts L R X)
  apply Probability.eventProb_mono
  intro R hbad
  dsimp at hbad
  intro haccept
  let w := V.view L X R
  let value := almssResponseDecode b w
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
    almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch.1
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i))))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssRegularSupportedVerifierData] using
      haccept
  have hpad := almssCombined_sat_padding enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w) (by simpa [hbits] using hmatrix)
  have hpoint := almssCombined_sat_pointLine enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w) (by simpa [hbits] using hmatrix)
  have hpoint' :
      ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow (R.lineParameter : K)) a s * value a s = 0 := by
    simpa [value] using hpoint
  have hfield := almssPointLineRow_decode_eq hh (R.lineParameter : K) value hpoint'
    hpad.2.1 hpad.2.2
  exact hbad (by simpa [value] using hfield)

/-- The regular point/line rejection projection in the semantic ALMSS oracle language.  The
bounded address table of the totalized verifier is used only as the deterministic decoder of the
supported table; the probability remains over regular seeds. -/
theorem almssRegularSupportedVerifierData_decodedLine_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) ≠
        almssDecodedPointOracle hh b Xold A.2.1) ≤ V.rejProb L X := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) ≠
        almssDecodedPointOracle hh b Xold A.2.1) ≤ V.rejProb L X
  calc
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        let value := almssResponseDecode b (V.view L X R)
        value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
          ∑ j : Fin (dParam h m),
            value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
              (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) := by
      apply congrArg Probability.eventProb
      funext R
      dsimp
      let Rold := almssVerifierRandomnessOfRegular R
      let Aold := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict Rold scalar
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
      let valueOld := almssResponseDecode b (Vold.view L Xold Rold)
      let value := almssResponseDecode b (V.view L X R)
      have hAq := almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      have hAraw := congrArg almssSupportedRawQuery hAq
      change almssSupportedRawQuery A = Aold at hAraw
      have hApoint : A.2.1 = Aold.2.1 := congrArg (fun q => q.2.1) hAraw
      have hAline : A.2.2.1 = Aold.2.2.1 := congrArg (fun q => q.2.2.1) hAraw
      have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard hfresh L R X
      have hvalue : valueOld = value := congrArg (almssResponseDecode b) hview
      have h0 := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard L Rold Xold (⟨0, by omega⟩ : Fin 3) ⟨0, ellPP_pos hh⟩
      have h0' : value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ =
          almssDecodedPointOracle hh b Xold A.2.1 := by
        rw [hApoint]
        rw [← hvalue]
        simpa [valueOld, Vold, Aold, Rold, almssDecodedPointOracle,
          almssThreeProofQueries] using h0
      have hline := almssDecodedLineOracle_eval (hh := hh) b Xold Aold.2.2.1
        (R.lineParameter : K)
      have hline' :
          (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) =
            ∑ j : Fin (dParam h m),
              value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
                (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ) := by
        rw [hAline]
        rw [hline]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
          hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
          hcard L Rold Xold (⟨1, by omega⟩ : Fin 3) (Fin.castLE (dParam_le_ellPP hh) j)
        rw [← hvalue]
        simpa [valueOld, Vold, Aold, Rold, almssThreeProofQueries] using hj'.symm
      change
        ((almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) ≠
          almssDecodedPointOracle hh b Xold A.2.1) =
          (value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
            ∑ j : Fin (dParam h m),
              value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
                (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ))
      rw [hline', ← h0']
      simp [eq_comm]
    _ ≤ V.rejProb L X := by
      simpa [V] using almssRegularSupportedVerifierData_pointLine_rejection_le enum levelTag
        blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh L X

/-- Collision-free regular line sampling removes the batch-collision loss of the totalized
sampler.  The sole additive loss is the zero scalar omitted when the verifier samples a unit line
parameter. -/
theorem almssRegularSupportedVerifierData_lineFailRate_le_rejProb_add
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let f := almssDecodedPointOracle hh b Xold
    let B := almssDecodedLineOracle (hh := hh) b Xold
    PCP.ALMSS.lineFailRate f B ≤ V.rejProb L X + 1 / (Fintype.card K : ℝ) := by
  dsimp
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let f := almssDecodedPointOracle hh b Xold
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let Point := Fin (mPrime m + 1) → K
  let Inner := Point × Kˣ
  let Estandard : ((Point × Point) × Kˣ) → Prop := fun sample =>
    (B sample.1).eval (sample.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1.1 sample.1.2 (sample.2 : K))
  let Eproduct : Point × Inner → Prop := fun sample =>
    (B (sample.1, sample.2.1)).eval (sample.2.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1 sample.2.1 (sample.2.2 : K))
  have hline := almssLineFailRate_le_units (m := mPrime m + 1) f B
  have hassoc : Probability.eventProb Estandard = Probability.eventProb Eproduct := by
    apply Probability.eventProb_equiv (Equiv.prodAssoc Point Point Kˣ)
    intro sample
    rfl
  have hline' :
      PCP.ALMSS.lineFailRate f B ≤ Probability.eventProb Eproduct + 1 / (Fintype.card K : ℝ) := by
    rw [← hassoc]
    simpa [Estandard, Point] using hline
  have hsample := almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum
    nodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh Eproduct
  have hevent :
      Probability.eventProb Eproduct =
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
            nodesFirst hnodesFirst nodesRestrict scalar R
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) := by
    rw [← hsample]
    apply congrArg Probability.eventProb
    funext R
    simp [Eproduct, Point, Inner, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssLineThrough]
    have hpoint :
        PCP.ALMSS.lineMap
            (curveEval
              (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                nodesRestrict scalar R)
              (R.curveParameter : K))
            R.lineDirection (R.lineParameter : K) =
          fun j =>
            curveEval
                (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                  nodesRestrict scalar R)
                (R.curveParameter : K) j +
              (R.lineParameter : K) * R.lineDirection j := by
      funext j
      rfl
    rw [hpoint]
  have hrejection := almssRegularSupportedVerifierData_decodedLine_rejection_le enum levelTag
    blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
    hnodesRestrict scalar hcard hfresh L X
  have hrejection' :
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
            nodesFirst hnodesFirst nodesRestrict scalar R
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) ≤ V.rejProb L X := by
    simpa [B, f, V, Xold] using hrejection
  calc
    PCP.ALMSS.lineFailRate f B ≤
        Probability.eventProb Eproduct + 1 / (Fintype.card K : ℝ) := hline'
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
            nodesFirst hnodesFirst nodesRestrict scalar R
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) +
        1 / (Fintype.card K : ℝ) := by rw [hevent]
    _ ≤ V.rejProb L X + 1 / (Fintype.card K : ℝ) := by gcongr

/-- On the regular tape, decoded line/curve disagreement is likewise contained in rejection.
The fresh curve parameter is kept through the complete curve-answer evaluation. -/
theorem almssRegularSupportedVerifierData_lineCurve_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            (R.curveParameter : K) ^ (r : ℕ)) ≤ V.rejProb L X := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            (R.curveParameter : K) ^ (r : ℕ)) ≤
    Probability.eventProb (fun R => ¬ V.accepts L R X)
  apply Probability.eventProb_mono
  intro R hbad
  dsimp at hbad
  intro haccept
  let w := V.view L X R
  let value := almssResponseDecode b w
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
    almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch.1
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i))))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssRegularSupportedVerifierData] using
      haccept
  have hpad := almssCombined_sat_padding enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w) (by simpa [hbits] using hmatrix)
  have hlineCurve := almssCombined_sat_lineCurveAtZero enum blockTag Eorig Eaux hzero hone hq L b
    hh R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict
    hnodesRestrict hcard' R.curveParameter R.lineParameter
    (fun i => almssForcedScalar scalar (almssInputBatchNode i)) (almssResponseDecode b w)
    (by simpa [hbits] using hmatrix)
  have hlineCurve' :
      ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssLineCurveAtZeroProofRow (R.curveParameter : K)) a s * value a s =
          0 := by
    simpa [value] using hlineCurve
  have hfield := almssLineCurveAtZeroRow_decode_eq hh (R.curveParameter : K) value hlineCurve'
    hpad.2.1
  exact hbad (by simpa [value] using hfield)

/-- The regular line/curve row is exactly the semantic decoded-line/decoded-curve disagreement
on the supported curve query, with the fresh curve parameter retained through all coefficients. -/
theorem almssRegularSupportedVerifierData_decodedCurve_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 ≠
        (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K)) ≤
      V.rejProb L X := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 ≠
        (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K)) ≤
    V.rejProb L X
  calc
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        let value := almssResponseDecode b (V.view L X R)
        value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
          ∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              (R.curveParameter : K) ^ (r : ℕ)) := by
      apply congrArg Probability.eventProb
      funext R
      dsimp
      let Rold := almssVerifierRandomnessOfRegular R
      let Aold := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict Rold scalar
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
      let valueOld := almssResponseDecode b (Vold.view L Xold Rold)
      let value := almssResponseDecode b (V.view L X R)
      have hAq := almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      have hAraw := congrArg almssSupportedRawQuery hAq
      change almssSupportedRawQuery A = Aold at hAraw
      have hAline : A.2.2.1 = Aold.2.2.1 := congrArg (fun q => q.2.2.1) hAraw
      have hAcurve : (A.2.2.2 : AlmssCurve K h m) = Aold.2.2.2 :=
        congrArg (fun q => q.2.2.2) hAraw
      have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard hfresh L R X
      have hvalue : valueOld = value := congrArg (almssResponseDecode b) hview
      have hlinezero :
          (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 =
            value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ := by
        rw [hAline]
        have hline := almssDecodedLineOracle_eval (hh := hh) b Xold Aold.2.2.1 0
        rw [hline]
        let jzero : Fin (dParam h m) := ⟨0, dParam_pos hh⟩
        rw [Finset.sum_eq_single jzero]
        · have h0 := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
            hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
            hcard L Rold Xold (⟨1, by decide⟩ : Fin 3)
            (Fin.castLE (dParam_le_ellPP hh) jzero)
          rw [← hvalue]
          simpa [valueOld, Vold, Aold, Rold, almssThreeProofQueries, jzero] using h0.symm
        · intro j hj hne
          have hjne : (j : ℕ) ≠ 0 := by
            intro hj0
            apply hne
            apply Fin.ext
            exact hj0
          have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hjne
          simp [zero_pow (Nat.ne_of_gt hjpos)]
        · simp
      have hcurve :
          (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K) =
            ∑ r : Fin (ellPP h m),
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                (R.curveParameter : K) ^ (r : ℕ) := by
        rw [hAcurve]
        have hcurve' := almssDecodedCurveOracle_eval b Xold Aold.2.2.2
          (R.curveParameter : K)
        rw [hcurve']
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
          hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
          hcard L Rold Xold (⟨2, by decide⟩ : Fin 3) r
        have hcoef :
            almssAnswerDecode b
                (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
                  (Sum.inr (Sum.inr Aold.2.2.2))))) r =
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r := by
          rw [← hvalue]
          simpa [valueOld, Vold, Aold, Rold, almssThreeProofQueries] using hr'.symm
        rw [hcoef]
      change
        ((almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 ≠
          (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K)) =
          (value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
            ∑ r : Fin (ellPP h m),
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                (R.curveParameter : K) ^ (r : ℕ))
      rw [hlinezero, hcurve]
    _ ≤ V.rejProb L X := by
      simpa [V] using almssRegularSupportedVerifierData_lineCurve_rejection_le enum levelTag
        blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh L X

/-- The concrete verifier's decoded line/curve-at-zero disagreement is contained in its rejection
event.  This is the line/curve case of the modified-soundness trichotomy, with the independent
curve parameter retained in the curve evaluation and the independent nonzero line parameter
retained in the sampler. -/
theorem almssVerifierData_decodedCurve_rejection_le {K : Type} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict R scalar
      (almssDecodedLineOracle (hh := hh) b X A.2.2.1).eval 0 ≠
        (almssDecodedCurveOracle b X A.2.2.2).eval R.curveParameter) ≤ V.rejProb L X := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict R scalar
      (almssDecodedLineOracle (hh := hh) b X A.2.2.1).eval 0 ≠
        (almssDecodedCurveOracle b X A.2.2.2).eval R.curveParameter) ≤ V.rejProb L X
  calc
    _ = Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        let value := almssResponseDecode b (V.view L X R)
        value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
          ∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              R.curveParameter ^ (r : ℕ)) := by
      apply congrArg Probability.eventProb
      funext R
      dsimp
      let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict R scalar
      let value := almssResponseDecode b (V.view L X R)
      have hlinezero :
          (almssDecodedLineOracle (hh := hh) b X A.2.2.1).eval 0 =
            value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ := by
        have hline := almssDecodedLineOracle_eval (hh := hh) b X A.2.2.1 0
        rw [hline]
        let jzero : Fin (dParam h m) := ⟨0, dParam_pos hh⟩
        rw [Finset.sum_eq_single jzero]
        · have h0 := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
            hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
            hcard L R X (⟨1, by decide⟩ : Fin 3) (Fin.castLE (dParam_le_ellPP hh) jzero)
          simpa [value, V, A, almssThreeProofQueries, jzero] using h0.symm
        · intro j hj hne
          have hjne : (j : ℕ) ≠ 0 := by
            intro hj0
            apply hne
            apply Fin.ext
            exact hj0
          have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hjne
          simp [zero_pow (Nat.ne_of_gt hjpos)]
        · simp
      have hcurve :
          (almssDecodedCurveOracle b X A.2.2.2).eval R.curveParameter =
            ∑ r : Fin (ellPP h m),
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                R.curveParameter ^ (r : ℕ) := by
        have hcurve' := almssDecodedCurveOracle_eval b X A.2.2.2 R.curveParameter
        rw [hcurve']
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
          hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
          hcard L R X (⟨2, by decide⟩ : Fin 3) r
        have hcoef :
            almssAnswerDecode b
                (X (Sum.inr (almssProofAddressEquiv (K := K) h m
                  (Sum.inr (Sum.inr A.2.2.2))))) r =
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r := by
          simpa [value, V, A, almssThreeProofQueries] using hr'.symm
        rw [hcoef]
      change
        ((almssDecodedLineOracle (hh := hh) b X A.2.2.1).eval 0 ≠
          (almssDecodedCurveOracle b X A.2.2.2).eval R.curveParameter) =
          (value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
            ∑ r : Fin (ellPP h m),
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                R.curveParameter ^ (r : ℕ))
      rw [hlinezero, hcurve]
    _ ≤ V.rejProb L X := by
      apply Probability.eventProb_mono
      intro R hbad
      dsimp at hbad
      intro haccept
      let w := V.view L X R
      let value := almssResponseDecode b w
      have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
      have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
        almssResponseBits_decode b w
      have hmatrix :
          (LinearConditions.mk (almssBinaryConditionMatrix
            (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
              (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
              R.curveParameter R.lineParameter
              (fun i => almssForcedScalar scalar (almssInputBatchNode i)) ))).Sat w := by
        simpa [V, w, LinearInnerVerifierData.accepts, almssVerifierData] using haccept
      have hpad := almssCombined_sat_padding enum blockTag Eorig Eaux hzero hone hq L b hh
        R.batch (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
        R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
        (almssResponseDecode b w)
        (by simpa [hbits] using hmatrix)
      have hlineCurve := almssVerifierData_accepts_lineCurveAtZero enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
        L R X (by simpa [V] using haccept)
      have hlineCurve' :
          ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
            almssProofRow (almssLineCurveAtZeroProofRow R.curveParameter) a s *
              value a s = 0 := by
        simpa [V, w, value] using hlineCurve
      have hfield := almssLineCurveAtZeroRow_decode_eq hh R.curveParameter value hlineCurve'
        hpad.2.1
      exact hbad (by simpa [value] using hfield)

/-- Point-line disagreement in the decoded arbitrary response can occur only on a rejecting coin.
This is the first, point-line case of the paper's two-query low-degree-test trichotomy, and is
derived from `almssVerifierData_accepts_pointLine` and `almssCombined_sat_padding`. -/
theorem almssVerifierData_pointLine_rejection_le {K : Type} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × (Fin (p * ell))) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ j : Fin (dParam h m),
          value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
            (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) ≤
      V.rejProb L X := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ j : Fin (dParam h m),
          value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
            (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) ≤
    Probability.eventProb (fun R => ¬ V.accepts L R X)
  apply Probability.eventProb_mono
  intro R hbad
  dsimp at hbad
  intro haccept
  let w := V.view L X R
  let value := almssResponseDecode b w
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
    almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i)) ))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssVerifierData] using haccept
  have hpad := almssCombined_sat_padding enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w)
    (by simpa [hbits] using hmatrix)
  have hpoint := almssVerifierData_accepts_pointLine enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L R X (by simpa [V] using haccept)
  have hpoint' :
      ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow (R.lineParameter : K)) a s *
          value a s = 0 := by
    simpa [V, w, value] using hpoint
  have hfield := almssPointLineRow_decode_eq hh (R.lineParameter : K) value hpoint'
    hpad.2.1 hpad.2.2
  exact hbad (by simpa [value] using hfield)

/-- The concrete verifier's point-line event is the standard ALMSS line-test event for the field
oracles decoded from the arbitrary proof table.  This is the sampler-level identification needed
before applying the nonzero-parameter conditioning and the ALMSS low-degree theorem. -/
theorem almssVerifierData_decodedLine_rejection_le {K : Type} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict R scalar
      (almssDecodedLineOracle (hh := hh) b X A.2.2.1).eval (R.lineParameter : K) ≠
        almssDecodedPointOracle hh b X A.2.1) ≤ V.rejProb L X := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict R scalar
      (almssDecodedLineOracle (hh := hh) b X A.2.2.1).eval (R.lineParameter : K) ≠
        almssDecodedPointOracle hh b X A.2.1) ≤ V.rejProb L X
  calc
    _ = Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        let value := almssResponseDecode b (V.view L X R)
        value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
          ∑ j : Fin (dParam h m),
            value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
              (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) := by
      apply congrArg Probability.eventProb
      funext R
      dsimp
      let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict R scalar
      let value := almssResponseDecode b (V.view L X R)
      have h0 := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard L R X (⟨0, by omega⟩ : Fin 3) ⟨0, ellPP_pos hh⟩
      have h0' :
          value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ =
            almssDecodedPointOracle hh b X A.2.1 := by
        simpa [value, V, A, almssDecodedPointOracle, almssThreeProofQueries] using h0
      have hline := almssDecodedLineOracle_eval (hh := hh) b X A.2.2.1
        (R.lineParameter : K)
      have hline' :
          (almssDecodedLineOracle (hh := hh) b X A.2.2.1).eval (R.lineParameter : K) =
            ∑ j : Fin (dParam h m),
              value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
                (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ) := by
        rw [hline]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
          hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
          hcard L R X (⟨1, by omega⟩ : Fin 3) (Fin.castLE (dParam_le_ellPP hh) j)
        simpa [value, V, A, almssThreeProofQueries] using hj'.symm
      change
        ((almssDecodedLineOracle (hh := hh) b X A.2.2.1).eval (R.lineParameter : K) ≠
          almssDecodedPointOracle hh b X A.2.1) =
          (value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
            ∑ j : Fin (dParam h m),
              value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
                (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ))
      rw [hline', ← h0']
      simp [eq_comm]
    _ ≤ V.rejProb L X := by
      simpa [V] using
        (almssVerifierData_pointLine_rejection_le enum levelTag blockTag Eorig Eaux hzero
          hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)

/-- The anchored noncollision estimate remains valid after averaging over the independent batch
seed.  This is the exact product-space lift from the uniform ALMSS line sample to the concrete
verifier sampler. -/
theorem almssVerifierData_decodedLine_noncollision_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode.{u,v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfield : almssBatchNodeCount p h m ≤ Fintype.card K)
    (f : (Fin (mPrime m + 1) → K) → K)
    (B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K) :
    ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
        (Fintype.card K : ℝ) *
      Probability.eventProb (fun sample :
          (Fin (mPrime m + 1) → K) ×
            ((Fin (mPrime m + 1) → K) × Kˣ) =>
        (B (sample.1, sample.2.1)).eval (sample.2.2 : K) ≠
          f (PCP.ALMSS.lineMap sample.1 sample.2.1 (sample.2.2 : K))) ≤
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict R scalar
        (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) := by
  classical
  letI : Nonempty (AlmssBatchRandomness K m) :=
    ⟨{ common := 0, affineOffset := 0, affineScale := 1, firstNodeTuple := none }⟩
  let Point := Fin (mPrime m + 1) → K
  let Inner := Point × Kˣ
  let E : Point × Inner → Prop := fun sample =>
    (B (sample.1, sample.2.1)).eval (sample.2.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1 sample.2.1 (sample.2.2 : K))
  let Hprod :
      AlmssBatchRandomness K m × ((Point × Inner) × K) → Prop := fun q =>
    E
      (curveEval
        (almssAnchoredBatchCurve levelTag
          (fun i => (blockTag i : K)) (fun i => (enum i : K))
          nodesTwo nodesFirst nodesRestrict q.1 scalar q.2.1.1)
        q.2.2,
      q.2.1.2)
  have hfixed :
      ∀ r : AlmssBatchRandomness K m,
        ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
            (Fintype.card K : ℝ) * Probability.eventProb E ≤
          Probability.eventProb (fun sample : (Point × Inner) × K =>
            Hprod (r, sample)) := by
    intro r
    have h := almssAnchoredBatchCurve_noncollision_eventProb_le
      (levelTag : Fin (mPrime m + 2) → K)
      (fun i => (blockTag i : K)) (fun i => (enum i : K))
      nodesTwo nodesFirst nodesRestrict r scalar hcard hfield E
    simpa [Hprod] using h
  have hprod :
      ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
          (Fintype.card K : ℝ) * Probability.eventProb E ≤
        Probability.eventProb Hprod := by
    have hdecomp := Probability.eventProb_prod_eq_avg_right Hprod
    calc
      ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
            (Fintype.card K : ℝ) * Probability.eventProb E =
          Probability.avg (fun _r : AlmssBatchRandomness K m =>
            ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
              (Fintype.card K : ℝ) * Probability.eventProb E) := by
            symm
            apply Probability.avg_const
      _ ≤ Probability.avg (fun r : AlmssBatchRandomness K m =>
          Probability.eventProb (fun sample : (Point × Inner) × K =>
            Hprod (r, sample))) := by
            apply Probability.avg_le_avg
            intro r
            exact hfixed r
      _ = Probability.eventProb Hprod := hdecomp.symm
  have hequiv :
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo
          nodesFirst nodesRestrict R scalar
        (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) =
        Probability.eventProb Hprod := by
    apply Probability.eventProb_equiv (almssVerifierRandomnessEquiv (K := K) (m := m))
    intro R
    rcases R with ⟨r, a, u, s, d⟩
    simp [Hprod, E, almssVerifierRandomnessEquiv, almssVerifierQueryAddresses,
      almssBatchQueryAddresses, almssLineThrough, almssVerifierBatchCurve]
    rfl
  rw [hequiv]
  exact hprod

/-- The standard ALMSS line-failure estimate transfers to the concrete verifier sampler.  The
finite noncollision factor and the omitted zero scalar are retained explicitly for the
subsequent modified-soundness split. -/
theorem almssVerifierData_lineFailRate_mul_le_rejProb_add
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : almssBatchNodeCount p h m ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let f := almssDecodedPointOracle hh b X
    let B := almssDecodedLineOracle (hh := hh) b X
    ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
          (Fintype.card K : ℝ) * PCP.ALMSS.lineFailRate f B ≤
      V.rejProb L X +
        ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
          (Fintype.card K : ℝ) * (1 / (Fintype.card K : ℝ)) := by
  dsimp
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let f := almssDecodedPointOracle hh b X
  let B := almssDecodedLineOracle (hh := hh) b X
  let factor : ℝ :=
    ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
      (Fintype.card K : ℝ)
  have hfactor : 0 ≤ factor := by
    dsimp [factor]
    positivity
  have hline := almssLineFailRate_le_units (m := mPrime m + 1) f B
  let Point := Fin (mPrime m + 1) → K
  let Inner := Point × Kˣ
  let Estandard :
      ((Point × Point) × Kˣ) → Prop := fun sample =>
    (B sample.1).eval (sample.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1.1 sample.1.2 (sample.2 : K))
  let Eproduct : Point × Inner → Prop := fun sample =>
    (B (sample.1, sample.2.1)).eval (sample.2.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1 sample.2.1 (sample.2.2 : K))
  have hassoc : Probability.eventProb Estandard = Probability.eventProb Eproduct := by
    apply Probability.eventProb_equiv (Equiv.prodAssoc Point Point Kˣ)
    intro sample
    rfl
  have hline0 :
      PCP.ALMSS.lineFailRate f B ≤ Probability.eventProb Estandard +
        1 / (Fintype.card K : ℝ) := by
    simpa [Estandard, Point] using hline
  have hline' :
      PCP.ALMSS.lineFailRate f B ≤ Probability.eventProb Eproduct +
        1 / (Fintype.card K : ℝ) := by
    rw [← hassoc]
    exact hline0
  have hline_mul :
      factor * PCP.ALMSS.lineFailRate f B ≤
        factor * (Probability.eventProb Eproduct + 1 / (Fintype.card K : ℝ)) :=
    mul_le_mul_of_nonneg_left hline' hfactor
  have hnoncollision := almssVerifierData_decodedLine_noncollision_le
    (levelTag := levelTag) (blockTag := blockTag) (enum := enum)
    (nodesTwo := nodesTwo) (nodesFirst := nodesFirst) (nodesRestrict := nodesRestrict)
    scalar hcard hfield f B
  have hnoncollision' :
      factor * Probability.eventProb Eproduct ≤
        Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
            nodesRestrict R scalar
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) := by
    simpa [factor, Eproduct, Point, Inner] using hnoncollision
  have hrejection := almssVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig
    Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
    hcard L X
  have hrejection' :
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
            nodesRestrict R scalar
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) ≤ V.rejProb L X := by
    simpa [B, f, V] using hrejection
  calc
    factor * PCP.ALMSS.lineFailRate f B ≤
        factor * (Probability.eventProb Eproduct + 1 / (Fintype.card K : ℝ)) := hline_mul
    _ = factor * Probability.eventProb Eproduct +
        factor * (1 / (Fintype.card K : ℝ)) := by ring
    _ ≤
        Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
            nodesRestrict R scalar
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) +
          factor * (1 / (Fintype.card K : ℝ)) := by
            gcongr
    _ ≤ V.rejProb L X + factor * (1 / (Fintype.card K : ℝ)) := by
          gcongr

/-- The low-line-failure case of the modified-soundness proof supplies a strict
total-degree-`< dParam` polynomial close to the decoded point oracle.  The strict bound matches
the `Fin dParam` coefficient carrier of the decoded line answer. -/
theorem almssDecodedOracles_exists_closePolynomial {K : Type} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K]
    {p h m k : ℕ}
    (hh : 0 < h)
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (hsmall : PCP.ALMSS.lineFailRate (almssDecodedPointOracle hh b X)
      (almssDecodedLineOracle (hh := hh) b X) ≤ 1 / 100000) :
    ∃ g : MvPolynomial (Fin (mPrime m + 1)) K,
      g.totalDegree < dParam h m ∧
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
          (fun x => MvPolynomial.eval x g) ≤
          2 * PCP.ALMSS.lineFailRate (almssDecodedPointOracle hh b X)
            (almssDecodedLineOracle (hh := hh) b X) := by
  have hd : 0 < dParam h m := dParam_pos hh
  have hfieldPred :
      100000 * ((dParam h m - 1) + 1) ^ 3 ≤ Fintype.card K := by
    have hone : 1 ≤ dParam h m := by omega
    have hpow : (dParam h m) ^ 3 ≤ (dParam h m + 1) ^ 3 :=
      Nat.pow_le_pow_left (Nat.le_succ _) 3
    calc
      100000 * ((dParam h m - 1) + 1) ^ 3 =
          100000 * (dParam h m) ^ 3 := by rw [Nat.sub_add_cancel hone]
      _ ≤ 100000 * (dParam h m + 1) ^ 3 := Nat.mul_le_mul_left 100000 hpow
      _ ≤ Fintype.card K := hfield
  obtain ⟨g, hg, hdist⟩ :=
    PCP.ALMSS.almss_strong_unconditional (m := mPrime m + 1) (dParam h m - 1)
      (almssDecodedPointOracle hh b X) hfieldPred
      (almssDecodedLineOracle (hh := hh) b X)
      (almssDecodedLineOracle_degree_pred (hh := hh) b X) hsmall
  exact ⟨g, by omega, hdist⟩

/-- The contrapositive of the preceding ALMSS theorem is the rejection case of the paper's
two-query low-degree test: a point table that stays a fixed distance from every bounded-degree
polynomial cannot have a small line-test failure rate. -/
theorem almssDecodedOracles_lineFailRate_gt_of_no_closePolynomial
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K]
    {p h m k : ℕ}
    (hh : 0 < h)
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (hfar : ∀ g : MvPolynomial (Fin (mPrime m + 1)) K,
      g.totalDegree < dParam h m →
        (1 / 50000 : ℝ) <
          PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
            (fun x => MvPolynomial.eval x g)) :
    (1 / 100000 : ℝ) <
      PCP.ALMSS.lineFailRate (almssDecodedPointOracle hh b X)
        (almssDecodedLineOracle (hh := hh) b X) := by
  by_contra hnot
  have hsmall : PCP.ALMSS.lineFailRate (almssDecodedPointOracle hh b X)
      (almssDecodedLineOracle (hh := hh) b X) ≤ (1 / 100000 : ℝ) :=
    le_of_not_gt hnot
  obtain ⟨g, hgdeg, hgdist⟩ := almssDecodedOracles_exists_closePolynomial
    hh b X hfield hsmall
  have hfar' := hfar g hgdeg
  linarith

/-- The paper's high-rejection case: if the decoded point table is far from every bounded-degree
polynomial, the concrete anchored verifier rejects with a fixed positive probability. -/
theorem almssVerifierData_rejProb_gt_of_no_closePolynomial
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (hfar : ∀ g : MvPolynomial (Fin (mPrime m + 1)) K,
      g.totalDegree ≤ dParam h m →
        (1 / 50000 : ℝ) <
          PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
            (fun x => MvPolynomial.eval x g)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        (by rw [card_almssBatchNode]; exact almssBatchNodeCount_le_wParam hm hp)
    (1 / 1000000 : ℝ) < V.rejProb L X := by
  dsimp
  let hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m := by
    rw [card_almssBatchNode]
    exact almssBatchNodeCount_le_wParam hm hp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change (1 / 1000000 : ℝ) < V.rejProb L X
  have hcountD : almssBatchNodeCount p h m ≤ dParam h m :=
    almssBatchNodeCount_le_dParam hm hp
  have hdpos : 0 < dParam h m := dParam_pos (m := m) hh
  have hd_pow : dParam h m ≤ (dParam h m + 1) ^ 3 := by
    calc
      dParam h m ≤ dParam h m + 1 := by omega
      _ ≤ (dParam h m + 1) ^ 3 := Nat.le_pow (by norm_num)
  have hpowK : (dParam h m + 1) ^ 3 ≤ Fintype.card K := by
    have hmul := Nat.le_mul_of_pos_left ((dParam h m + 1) ^ 3)
      (by norm_num : 0 < 100000)
    exact hmul.trans hfield
  have hcountK : almssBatchNodeCount p h m ≤ Fintype.card K :=
    hcountD.trans (hd_pow.trans hpowK)
  have h2d_pow : 2 * dParam h m ≤ 2 * (dParam h m + 1) ^ 3 :=
    Nat.mul_le_mul_left 2 hd_pow
  have h2powK : 2 * (dParam h m + 1) ^ 3 ≤ Fintype.card K := by
    have hmul := Nat.mul_le_mul_right ((dParam h m + 1) ^ 3)
      (by norm_num : 2 ≤ 100000)
    exact hmul.trans hfield
  have h2countK : 2 * almssBatchNodeCount p h m ≤ Fintype.card K :=
    (Nat.mul_le_mul_left 2 hcountD).trans (h2d_pow.trans h2powK)
  have hpow8 : 8 ≤ (dParam h m + 1) ^ 3 := by
    have hbase2 : 2 ≤ dParam h m + 1 := by omega
    have hpow := Nat.pow_le_pow_left hbase2 3
    norm_num at hpow ⊢
    exact hpow
  have h800000 : 800000 ≤ Fintype.card K := by
    have hmul := Nat.mul_le_mul_left 100000 hpow8
    norm_num at hmul ⊢
    exact hmul.trans hfield
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b X
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b X
  have hline : (1 / 100000 : ℝ) < PCP.ALMSS.lineFailRate f B := by
    simpa [f, B] using
      (almssDecodedOracles_lineFailRate_gt_of_no_closePolynomial hh b X hfield
        (fun g hg => hfar g (Nat.le_of_lt hg)))
  have hbridge := almssVerifierData_lineFailRate_mul_le_rejProb_add
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
    nodesRestrict hnodesRestrict scalar hcard hcountK L X
  let factor : ℝ :=
    ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) /
      (Fintype.card K : ℝ)
  have hKpos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (show 0 < Fintype.card K by omega)
  have hKreal : (800000 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast h800000
  have hcast :
      ((Fintype.card K - almssBatchNodeCount p h m : ℕ) : ℝ) =
        (Fintype.card K : ℝ) - almssBatchNodeCount p h m := by
    rw [Nat.cast_sub hcountK]
  have hfactor : (1 / 2 : ℝ) ≤ factor := by
    dsimp [factor]
    rw [hcast]
    apply (le_div_iff₀ hKpos).2
    have h2countK' : (2 : ℝ) * almssBatchNodeCount p h m ≤ Fintype.card K := by
      exact_mod_cast h2countK
    nlinarith
  have hfactor_pos : (0 : ℝ) < factor := lt_of_lt_of_le (by norm_num) hfactor
  have hfactor_le : factor ≤ 1 := by
    dsimp [factor]
    rw [hcast]
    apply (div_le_iff₀ hKpos).2
    nlinarith [show (0 : ℝ) ≤ almssBatchNodeCount p h m by positivity]
  have hinv : (1 / (Fintype.card K : ℝ)) ≤ (1 / 800000 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hKreal
  have herr : factor * (1 / (Fintype.card K : ℝ)) ≤ (1 / 800000 : ℝ) := by
    calc
      factor * (1 / (Fintype.card K : ℝ)) ≤ 1 * (1 / (Fintype.card K : ℝ)) :=
        mul_le_mul_of_nonneg_right hfactor_le (by positivity)
      _ = 1 / (Fintype.card K : ℝ) := by ring
      _ ≤ (1 / 800000 : ℝ) := hinv
  have hprod : (1 / 200000 : ℝ) < factor * PCP.ALMSS.lineFailRate f B := by
    have hline' := mul_lt_mul_of_pos_left hline hfactor_pos
    have hfactor' := mul_le_mul_of_nonneg_right hfactor
      (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    norm_num at hfactor'
    linarith
  have hbridge' :
      factor * PCP.ALMSS.lineFailRate f B ≤ V.rejProb L X +
        factor * (1 / (Fintype.card K : ℝ)) := by
    simpa [V, f, B, factor] using hbridge
  linarith

/-- The high-rejection case on the regular tape.  Exact collision-free line sampling removes
the noncollision factor of the totalized sampler; only the zero-scalar term `1 / |K|` remains in
the arithmetic. -/
theorem almssRegularSupportedVerifierData_rejProb_gt_of_no_closePolynomial
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (hfar : ∀ g : MvPolynomial (Fin (mPrime m + 1)) K,
      g.totalDegree < dParam h m →
        (1 / 50000 : ℝ) <
          PCP.ALMSS.dist
            (almssDecodedPointOracle hh b
              (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar X))
            (fun x => MvPolynomial.eval x g)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    (1 / 1000000 : ℝ) < V.rejProb L X := by
  dsimp
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b Xold
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b Xold
  have hline : (1 / 100000 : ℝ) < PCP.ALMSS.lineFailRate f B := by
    simpa [f, B, Xold] using
      (almssDecodedOracles_lineFailRate_gt_of_no_closePolynomial hh b Xold hfield hfar)
  have hbridge := almssRegularSupportedVerifierData_lineFailRate_le_rejProb_add enum levelTag
    blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
    hnodesRestrict scalar hcard hfresh L X
  have hbridge' :
      PCP.ALMSS.lineFailRate f B ≤ V.rejProb L X + 1 / (Fintype.card K : ℝ) := by
    simpa [V, Xold, f, B] using hbridge
  have hdpos : 0 < dParam h m := dParam_pos (m := m) hh
  have hpow8 : 8 ≤ (dParam h m + 1) ^ 3 := by
    have hbase2 : 2 ≤ dParam h m + 1 := by omega
    have hpow := Nat.pow_le_pow_left hbase2 3
    norm_num at hpow ⊢
    exact hpow
  have h800000 : 800000 ≤ Fintype.card K := by
    have hmul := Nat.mul_le_mul_left 100000 hpow8
    norm_num at hmul ⊢
    exact hmul.trans hfield
  have hKreal : (800000 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast h800000
  have hinv : (1 / (Fintype.card K : ℝ)) ≤ (1 / 800000 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hKreal
  linarith

/-! ### Decoding accepted condition rows to field equations -/

/-- A K-linear response row that vanishes in every binary basis coordinate vanishes as a field
equation. This is the inverse direction of `almssResponseRowBits_sum`, and is the field-level
statement used by the sampled condition-(2)--(7) soundness extraction. -/
theorem almssResponseRow_field_eq_zero_of_bits
    {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {q ell k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (row : Fin q → Fin ell → K) (value : Fin q → Fin ell → K)
    (hzero : ∀ j : Fin k,
      ∑ z : Fin (q * (ell * k)),
        almssResponseRowBits b row j z * almssResponseBits b value z = 0) :
    ∑ i : Fin q, ∑ t : Fin ell, row i t * value i t = 0 := by
  apply b.repr.injective
  ext j
  change bits b (∑ i : Fin q, ∑ t : Fin ell, row i t * value i t) j =
    bits b 0 j
  rw [← almssResponseRowBits_sum]
  rw [hzero j]
  simp [bits]

/-- The mixed Rule-Zero response row also decodes to a field equation, while preserving the
Booleanity term represented by the characteristic-two linear map `zeroOneCheckₗ`. -/
theorem almssRuleZeroCurveRow_field_eq_zero_of_bits
    {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (alpha : Fin 4 → K) (lambda : K) (parameter : Fin 5 → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K)
    (hzero : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssRuleZeroCurveRowBits b alpha lambda parameter j z *
          almssResponseBits b value z = 0) :
    (∑ i : Fin 3, alpha i.castSucc *
        (∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda +
      alpha 3 * zeroOneCheckₗ K
        (∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 4 ^ (r : ℕ)) -
      ∑ r : Fin (ellPP h m),
        value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 0 ^ (r : ℕ) = 0 := by
  apply b.repr.injective
  ext j
  change bits b
      ((∑ i : Fin 3, alpha i.castSucc *
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda +
        alpha 3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 4 ^ (r : ℕ)) -
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 0 ^ (r : ℕ)) j =
    bits b 0 j
  rw [← almssRuleZeroCurveRowBits_sum]
  rw [hzero j]
  simp [bits]

/-- The arbitrary accepted-view consequence for one of the condition-(2)--(7) rows.  It is stated
at the concrete embedded row, which is the form needed before extracting the individual
polynomial conditions in the modified-soundness argument. -/
theorem almssVerifierData_accepts_batchRow {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (n : AlmssBatchNode.{u} p h m) (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
          (almssForcedScalar scalar)
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict n j z *
          almssResponseBits b
            (almssResponseDecode b
              ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
                nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L X R))
            z = 0 := by
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let w := V.view L X R
  have hcard' : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
    almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i)) ))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssVerifierData] using haccept
  have hsat := ((almssBinaryConditionMatrix_sat_iff
      (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
        (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
        R.curveParameter R.lineParameter
        (fun i => almssForcedScalar scalar (almssInputBatchNode i))) w).1 hmatrix
      (almssCombinedEquationEmbedding (p := p) (h := h) (m := m) hh hcard'
        (Sum.inr n)) j)
  have hrow :
      (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
        (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
        R.curveParameter R.lineParameter
        (fun i => almssForcedScalar scalar (almssInputBatchNode i)))
          (almssCombinedEquationEmbedding (p := p) (h := h) (m := m) hh hcard'
            (Sum.inr n)) j =
        almssBatchNodeRowBits blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
          (almssForcedScalar scalar)
          nodesFirst hnodesFirst nodesRestrict hnodesRestrict n j := by
    dsimp [almssCombinedRho]
    simpa [almssCombinedRowBits] using
      congrFun ((almssCombinedEquationEmbedding (p := p) (h := h) (m := m)
        hh hcard').injective.extend_apply
        (fun n => almssCombinedRowBits blockTag enum Eorig Eaux hzero hone hq L b hh R.batch
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i)) n)
        (fun e j => almssResponseRowBits b (almssPaddingRow e) j) (Sum.inr n)) j
  rw [hrow, ← hbits] at hsat
  exact hsat

/-- The accepted condition-(2) row, after decoding the binary response, is the barycentric field
equation on the sampled first-variable nodes. This is the first field-level condition extracted
from the concrete condition-(2)--(7) carrier. -/
theorem almssVerifierData_accepts_conditionTwo_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (i : Fin (mPrime m + 3)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let value := almssResponseDecode b (V.view L X R)
    ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssProofRow
        (almssConditionTwoProofRow
          (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst)
          (fun q => almssForcedScalar scalar (.inl q))) a t *
        value a t = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  let alpha : Fin (mPrime m + 3) ↪ K :=
    almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst
  have hbits : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssResponseRowBits b
          (almssProofRow (almssConditionTwoProofRow alpha
            (fun q => almssForcedScalar scalar (.inl q)))) j z *
          almssResponseBits b value z = 0 := by
    intro j
    have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X haccept (.inl i) j
    change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b
        (almssProofRow (almssConditionTwoProofRow alpha
          (fun q => almssForcedScalar scalar (.inl q)))) j z *
        almssResponseBits b value z = 0 at hrow
    exact hrow
  exact almssResponseRow_field_eq_zero_of_bits b
    (almssProofRow (almssConditionTwoProofRow alpha
      (fun q => almssForcedScalar scalar (.inl q)))) value hbits

/-- The accepted condition-(3) row, after decoding the binary response, is the RuleStep field
equation at one sampled recurrence index. The carrier contains one copy for each sampled axis
value, but all of those copies carry the same curve-combination row for the fixed index `i`. -/
theorem almssVerifierData_accepts_conditionThree_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (i : Fin (mPrime m)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let value := almssResponseDecode b (V.view L X R)
    ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssProofRow
        (almssRuleStepProofRow (almssForcedScalar scalar) R.batch.common i) a t *
        value a t = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  let q : Fin (h + 1) := ⟨0, by omega⟩
  have hbits : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssResponseRowBits b
          (almssProofRow (almssRuleStepProofRow (almssForcedScalar scalar) R.batch.common i)) j z *
          almssResponseBits b value z = 0 := by
    intro j
    have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X haccept (.inr (.inr (.inl (i, q)))) j
    change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b
        (almssProofRow (almssRuleStepProofRow (almssForcedScalar scalar) R.batch.common i)) j z *
        almssResponseBits b value z = 0 at hrow
    exact hrow
  exact almssResponseRow_field_eq_zero_of_bits b
    (almssProofRow (almssRuleStepProofRow (almssForcedScalar scalar) R.batch.common i)) value hbits

/-- The accepted condition-(4) singleton row, after decoding the binary response, is the final
level-zero field equation. -/
theorem almssVerifierData_accepts_conditionFour_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let value := almssResponseDecode b (V.view L X R)
    ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssProofRow
        (almssConditionFourProofRow (almssForcedScalar scalar almssConditionFourBatchNode)) a t *
        value a t = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  have hbits : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssResponseRowBits b
          (almssProofRow
            (almssConditionFourProofRow (almssForcedScalar scalar almssConditionFourBatchNode))) j z *
          almssResponseBits b value z = 0 := by
    intro j
    have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X haccept
      (.inr (.inr (.inr (.inl (ULift.up 0))))) j
    change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b
        (almssProofRow
          (almssConditionFourProofRow (almssForcedScalar scalar almssConditionFourBatchNode))) j z *
        almssResponseBits b value z = 0 at hrow
    exact hrow
  exact almssResponseRow_field_eq_zero_of_bits b
    (almssProofRow
      (almssConditionFourProofRow (almssForcedScalar scalar almssConditionFourBatchNode))) value hbits

/-- The accepted condition-(4) row is the decoded curve answer evaluated at the forced final-level
node. This is the sampler-level form used in the final-zero
Schwartz--Zippel case. -/
theorem almssVerifierData_accepts_conditionFour_curve_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      R scalar
    (almssDecodedCurveOracle b X A.2.2.2).eval
      (almssForcedScalar scalar almssConditionFourBatchNode) = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R scalar
  let value := almssResponseDecode b (V.view L X R)
  have hrow := almssVerifierData_accepts_conditionFour_field enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L R X (by simpa [V] using haccept)
  have hrow' :
      ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
        almssProofRow
          (almssConditionFourProofRow (almssForcedScalar scalar almssConditionFourBatchNode)) a t *
          value a t = 0 := by
    simpa [V, value] using hrow
  rw [almssProofRow_sum] at hrow'
  have hcurve :
      ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar almssConditionFourBatchNode) ^ (t : ℕ) = 0 := by
    simpa [almssConditionFourProofRow, almssCurveCombinationProofRow,
      Fin.sum_univ_three, mul_comm] using hrow'
  have hcurve' := almssDecodedCurveOracle_eval b X A.2.2.2
    (almssForcedScalar scalar almssConditionFourBatchNode)
  have hcoef :
      ∀ t : Fin (ellPP h m),
        almssAnswerDecode b
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr A.2.2.2))))) t =
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
    intro t
    have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
      hcard L R X (⟨2, by decide⟩ : Fin 3) t
    simpa [value, V, A, almssThreeProofQueries] using ht.symm
  calc
    (almssDecodedCurveOracle b X A.2.2.2).eval
        (almssForcedScalar scalar almssConditionFourBatchNode) =
        ∑ t : Fin (ellPP h m),
          almssAnswerDecode b
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr A.2.2.2))))) t *
            (almssForcedScalar scalar almssConditionFourBatchNode) ^ (t : ℕ) := hcurve'
    _ = ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar almssConditionFourBatchNode) ^ (t : ℕ) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hcoef t]
    _ = 0 := hcurve

/-- The accepted condition-(4) singleton row on the regular tape forces the decoded curve to
vanish at the final-level node.  Only deterministic query/view data is forgotten. -/
theorem almssRegularSupportedVerifierData_accepts_conditionFour_curve_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    (almssDecodedCurveOracle b Xold
      (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch.1 scalar R.anchorPoint)).eval
      (almssForcedScalar scalar almssConditionFourBatchNode) = 0 := by
  classical
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    hfresh L R X
  have hold : Vold.accepts L Rold Xold := by
    unfold LinearInnerVerifierData.accepts at haccept ⊢
    have hcond : Vold.cond L Rold = Vreg.cond L R := by rfl
    rw [hcond]
    rw [hview]
    simpa [Vreg] using haccept
  have hz := almssVerifierData_accepts_conditionFour_curve_zero enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L Rold Xold hold
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    Rold scalar
  have hA : A.2.2.2 =
      almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch.1 scalar R.anchorPoint := by
    dsimp [A, Rold, almssVerifierRandomnessOfRegular, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses]
  change (almssDecodedCurveOracle b Xold A.2.2.2).eval
    (almssForcedScalar scalar almssConditionFourBatchNode) = 0 at hz
  rw [hA] at hz
  simpa [Xold] using hz

/-- Condition (4) for the concrete verifier: for a polynomial `P` of total degree at most
`d = dParam h m`, the probability that `P` is nonzero at the final-level point
`(levelTag (m'+1), r.common)` is at most `3` times the rejection probability plus the distance of
the decoded point oracle from `P` and the two finite-field losses `d/(|K|-1)` and `ℓ''/|K|`. -/
theorem almssVerifierData_fixedHead_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) R.batch.common) P ≠ 0) ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X) (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) R.batch.common) P ≠ 0) ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X) (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b X
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b X
  let curveAt : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) → AlmssCurve K h m :=
    fun r a =>
      almssAnchoredBatchCurve
        (fun i => (levelTag i : K))
        (fun i => (blockTag i : K)) (fun i => (enum i : K))
        nodesTwo nodesFirst nodesRestrict r scalar a
  let Q : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) →
      MvPolynomial (Fin 1) K :=
    fun r a => Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b X (curveAt r a))
  let curveOf : AlmssVerifierRandomness K m → AlmssCurve K h m :=
    fun R => curveAt R.batch R.anchorPoint
  let acceptBad : AlmssVerifierRandomness K m → Prop :=
    fun R => ¬ V.accepts L R X
  let plBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
        f (fun i => point i + (R.lineParameter : K) * R.lineDirection i)
  let lcBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval 0 ≠
        (almssDecodedCurveOracle b X curve).eval R.curveParameter
  let corrGood : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) =
          f (fun i => point i + (R.lineParameter : K) * R.lineDirection i) ∧
        MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
            (Q R.batch R.anchorPoint) =
          (B (point, R.lineDirection)).eval 0 ∧
        ∃ n : AlmssBatchNode.{u} p h m,
          MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
              (Q R.batch R.anchorPoint) ≠
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun i => (blockTag i : K)) (fun i => (enum i : K))
                nodesTwo nodesFirst nodesRestrict R.batch n) P
  have hB : ∀ ab, (B ab).natDegree ≤ dParam h m := by
    intro ab
    exact almssDecodedLineOracle_degree (hh := hh) b X ab
  have hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m := by
    intro r anchorPoint
    exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b X
      (curveAt r anchorPoint)
  have hdegree :
      dParam h m * (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m := by
    have hcardAnchored :
        Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
          Fintype.card (AlmssBatchNode.{u} p h m) + 1 :=
      card_almssAnchoredBatchNode (p := p) (h := h) (m := m)
    rw [hcardAnchored]
    have hmul := Nat.mul_le_mul_left (dParam h m) hcard
    simpa [ellPP, Nat.mul_comm] using hmul
  have hcover : ∀ R : AlmssVerifierRandomness K m,
      (MvPolynomial.eval
          (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) R.batch.common) P ≠ 0) →
        acceptBad R ∨ plBad R ∨ (lcBad R ∨ corrGood R) := by
    intro R hfinal
    by_cases haccept : V.accepts L R X
    · let curve := curveOf R
      let point := curveEval curve R.curveParameter
      by_cases hpl :
          (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
            f (fun i => point i + (R.lineParameter : K) * R.lineDirection i)
      · exact Or.inr (Or.inl hpl)
      · by_cases hlc :
          (B (point, R.lineDirection)).eval 0 ≠
            (almssDecodedCurveOracle b X curve).eval R.curveParameter
        · exact Or.inr (Or.inr (Or.inl hlc))
        · refine Or.inr (Or.inr (Or.inr ?_))
          refine ⟨not_ne_iff.mp hpl, ?_, ?_⟩
          · have hlc' := not_ne_iff.mp hlc
            calc
              MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
                  (Q R.batch R.anchorPoint) =
                  (almssDecodedCurveOracle b X curve).eval R.curveParameter := by
                    dsimp [Q, curveAt, curveOf]
                    rw [MvPolynomial.eval_toMvPolynomial]
              _ = (B (point, R.lineDirection)).eval 0 := hlc'.symm
          · refine ⟨almssConditionFourBatchNode, ?_⟩
            have hz := almssVerifierData_accepts_conditionFour_curve_zero
              enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
              hnodesFirst nodesRestrict hnodesRestrict scalar hcard L R X
              (by simpa [V] using haccept)
            have hz' :
                MvPolynomial.eval (fun _ : Fin 1 =>
                    scalar (.inl almssConditionFourBatchNode)) (Q R.batch R.anchorPoint) = 0 := by
              dsimp [Q, curveAt]
              rw [MvPolynomial.eval_toMvPolynomial]
              simpa [almssVerifierQueryAddresses, almssVerifierBatchCurve,
                almssBatchQueryAddresses, almssLineThrough] using hz
            have hpoint :
                almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                    (fun i => (blockTag i : K)) (fun i => (enum i : K))
                    nodesTwo nodesFirst nodesRestrict R.batch
                    almssConditionFourBatchNode =
                  Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega)))
                    R.batch.common := by
              rfl
            have hcandidate :
                MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun i => (blockTag i : K)) (fun i => (enum i : K))
                      nodesTwo nodesFirst nodesRestrict R.batch
                      almssConditionFourBatchNode) P ≠ 0 := by
              rw [hpoint]
              exact hfinal
            intro heq
            apply hcandidate
            calc
              MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun i => (blockTag i : K)) (fun i => (enum i : K))
                      nodesTwo nodesFirst nodesRestrict R.batch
                      almssConditionFourBatchNode) P =
                  MvPolynomial.eval (fun _ : Fin 1 =>
                    scalar (.inl almssConditionFourBatchNode)) (Q R.batch R.anchorPoint) := heq.symm
              _ = 0 := hz'
    · exact Or.inl haccept
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by
    rfl
  have hplProb : Probability.eventProb plBad ≤ V.rejProb L X := by
    simpa [plBad, curveOf, B, f, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig Eaux hzero
        hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hlcProb : Probability.eventProb lcBad ≤ V.rejProb L X := by
    simpa [lcBad, curveOf, B, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig Eaux hzero hone hq
        b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hcorrProb :
      Probability.eventProb corrGood ≤
        PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    simpa [corrGood, curveOf, curveAt, Q, B, f] using
      (almssFullSampler_forcedNode_correction_eventProb_le
        (levelTag := fun i => (levelTag i : K)) (blockTag := blockTag) (enum := enum)
        (nodesTwo := nodesTwo) (nodesFirst := nodesFirst)
        (nodesRestrict := nodesRestrict) (scalar := scalar) (hcard := hcard)
        (A := f) (B := B) (P := P) (hB := hB) (hP := hP) (Q := Q) (hQ := hQ)
        (hdegree := hdegree))
  have htotal :
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          MvPolynomial.eval
            (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega)))
              R.batch.common) P ≠ 0) ≤
        Probability.eventProb acceptBad + Probability.eventProb plBad +
          (Probability.eventProb lcBad + Probability.eventProb corrGood) := by
    have hsplit := Probability.eventProb_union3_le
      (Bad := fun R : AlmssVerifierRandomness K m =>
        MvPolynomial.eval
          (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega)))
            R.batch.common) P ≠ 0)
      (A := acceptBad) (B := plBad) (C := fun R => lcBad R ∨ corrGood R) hcover
    exact hsplit.trans (add_le_add_right (Probability.eventProb_or_le lcBad corrGood) _)
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        MvPolynomial.eval
          (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega)))
            R.batch.common) P ≠ 0) ≤
      Probability.eventProb acceptBad + Probability.eventProb plBad +
        (Probability.eventProb lcBad + Probability.eventProb corrGood) := htotal
    _ ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X) (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      rw [haccProb]
      linarith [hplProb, hlcProb, hcorrProb]

/-- The condition-(4) case of the modified-soundness argument: a nonzero final-level slice
survives the concrete verifier's event projection with the stated Schwartz--Zippel loss. -/
theorem almssVerifierData_rejProb_ge_of_fixedHead_nonzero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hPne : ¬ ∀ u : Fin (mPrime m) → K,
      MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) u) P = 0) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    ((1 : ℝ) - (dParam h m : ℝ) / (Fintype.card K : ℝ) -
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
          (fun x => MvPolynomial.eval x P) -
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) -
        (ellPP h m : ℕ) / (Fintype.card K : ℝ)) / 3 ≤
      V.rejProb L X := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change ((1 : ℝ) - (dParam h m : ℝ) / (Fintype.card K : ℝ) -
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) -
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) -
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)) / 3 ≤
    V.rejProb L X
  let finalTag : K := levelTag (almssLevelIndex (mPrime m + 1) (by omega))
  let E : (Fin (mPrime m) → K) → Prop := fun u =>
    MvPolynomial.eval (Fin.cons finalTag u) P ≠ 0
  have hF : IsPolyWithBounds
      (fun x : Fin (mPrime m + 1) → K => MvPolynomial.eval x P)
      (dParam h m) (fun _ => dParam h m) := by
    refine ⟨P, hP, ?_, ?_⟩
    · intro j
      exact (MvPolynomial.degreeOf_le_totalDegree P j).trans hP
    · intro x
      rfl
  have hlowUniform :
      1 - (dParam h m : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb E := by
    simpa [E, finalTag] using
      (isPolyWithBounds_fixed_head_eventProb_ge
        (fun x : Fin (mPrime m + 1) → K => MvPolynomial.eval x P)
        hF (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) hPne)
  have hmarg :
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          MvPolynomial.eval (Fin.cons finalTag R.batch.common) P ≠ 0) =
        Probability.eventProb E := by
    let eBatch : AlmssBatchRandomness K m ≃
        (Fin (mPrime m) → K) ×
          ((K × Kˣ) × Option (Fin (mPrime m + 3) ↪ K)) :=
      almssBatchRandomnessEquiv
    calc
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          MvPolynomial.eval (Fin.cons finalTag R.batch.common) P ≠ 0) =
          Probability.eventProb (fun q :
              AlmssBatchRandomness K m ×
                (((Fin (mPrime m + 1) → K) ×
                  ((Fin (mPrime m + 1) → K) × Kˣ)) × K) =>
              MvPolynomial.eval (Fin.cons finalTag q.1.common) P ≠ 0) := by
        apply Probability.eventProb_equiv (almssVerifierRandomnessEquiv (K := K) (m := m))
        intro R
        rfl
      _ = Probability.eventProb (fun r : AlmssBatchRandomness K m =>
          MvPolynomial.eval (Fin.cons finalTag r.common) P ≠ 0) := by
        rw [Probability.eventProb_prod_eq_avg_right]
        simp_rw [Probability.eventProb_const]
        rfl
      _ = Probability.eventProb (fun q :
          (Fin (mPrime m) → K) ×
            ((K × Kˣ) × Option (Fin (mPrime m + 3) ↪ K)) =>
          MvPolynomial.eval (Fin.cons finalTag q.1) P ≠ 0) := by
        apply Probability.eventProb_equiv eBatch
        intro r
        rfl
      _ = Probability.eventProb E := by
        rw [Probability.eventProb_prod_eq_avg_right]
        simp_rw [Probability.eventProb_const]
        rfl
  have hlow :
      1 - (dParam h m : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          MvPolynomial.eval (Fin.cons finalTag R.batch.common) P ≠ 0) := by
    rw [hmarg]
    exact hlowUniform
  have hupper :
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          MvPolynomial.eval (Fin.cons finalTag R.batch.common) P ≠ 0) ≤
        3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    simpa [V, finalTag] using
      (almssVerifierData_fixedHead_eventProb_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
        hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X P hP)
  linarith


/-- The condition-(7) input disagreement is bounded by the concrete verifier rejection and the
curve-correction error. This is the fixed-input projection of the modified-soundness
argument. -/
theorem almssVerifierData_conditionSeven_input_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (i : Fin p)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      MvPolynomial.eval
        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
          (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
        (almssResponseDecode b (V.view L X R))
          (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      MvPolynomial.eval
        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
          (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
        (almssResponseDecode b (V.view L X R))
          (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b X
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b X
  let curveAt : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) → AlmssCurve K h m :=
    fun r a =>
      almssAnchoredBatchCurve
        (fun j => (levelTag j : K))
        (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict r scalar a
  let Q : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) →
      MvPolynomial (Fin 1) K :=
    fun r a => Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b X (curveAt r a))
  let curveOf : AlmssVerifierRandomness K m → AlmssCurve K h m :=
    fun R => curveAt R.batch R.anchorPoint
  let inputBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let value := almssResponseDecode b (V.view L X R)
      MvPolynomial.eval
          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun j => (blockTag j : K)) (fun j => (enum j : K))
            nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
        value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩
  let acceptBad : AlmssVerifierRandomness K m → Prop :=
    fun R => ¬ V.accepts L R X
  let plBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
        f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
  let lcBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval 0 ≠
        (almssDecodedCurveOracle b X curve).eval R.curveParameter
  let corrGood : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) =
          f (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
        MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
            (Q R.batch R.anchorPoint) =
          (B (point, R.lineDirection)).eval 0 ∧
        ∃ n : AlmssBatchNode.{u} p h m,
          MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
              (Q R.batch R.anchorPoint) ≠
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch n) P
  have hB : ∀ ab, (B ab).natDegree ≤ dParam h m := by
    intro ab
    exact almssDecodedLineOracle_degree (hh := hh) b X ab
  have hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m := by
    intro r anchorPoint
    exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b X
      (curveAt r anchorPoint)
  have hdegree :
      dParam h m * (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m := by
    have hcardAnchored :
        Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
          Fintype.card (AlmssBatchNode.{u} p h m) + 1 :=
      card_almssAnchoredBatchNode (p := p) (h := h) (m := m)
    rw [hcardAnchored]
    have hmul := Nat.mul_le_mul_left (dParam h m) hcard
    simpa [ellPP, Nat.mul_comm] using hmul
  have hcover : ∀ R : AlmssVerifierRandomness K m,
      inputBad R → acceptBad R ∨ plBad R ∨ (lcBad R ∨ corrGood R) := by
    intro R hinput
    let value := almssResponseDecode b (V.view L X R)
    change
      MvPolynomial.eval
          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun j => (blockTag j : K)) (fun j => (enum j : K))
            nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
        value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ at hinput
    by_cases haccept : V.accepts L R X
    · let curve := curveOf R
      let point := curveEval curve R.curveParameter
      by_cases hpl :
          (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
            f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
      · exact Or.inr (Or.inl hpl)
      · by_cases hlc :
          (B (point, R.lineDirection)).eval 0 ≠
            (almssDecodedCurveOracle b X curve).eval R.curveParameter
        · exact Or.inr (Or.inr (Or.inl hlc))
        · refine Or.inr (Or.inr (Or.inr ?_))
          refine ⟨not_ne_iff.mp hpl, ?_, ?_⟩
          · have hlc' := not_ne_iff.mp hlc
            calc
              MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
                  (Q R.batch R.anchorPoint) =
                  (almssDecodedCurveOracle b X curve).eval R.curveParameter := by
                    dsimp [Q, curveAt, curveOf]
                    rw [MvPolynomial.eval_toMvPolynomial]
              _ = (B (point, R.lineDirection)).eval 0 := hlc'.symm
          · refine ⟨almssInputBatchNode i, ?_⟩
            have hbits : ∀ j : Fin k,
                ∑ z : Fin ((p + 3) * (ellPP h m * k)),
                  almssResponseRowBits b
                    (almssInputAgreementRow i
                      (almssForcedScalar scalar (almssInputBatchNode i))) j z *
                    almssResponseBits b value z = 0 := by
              intro j
              have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
                hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
                scalar hcard L R X (by simpa [V] using haccept)
                (.inr (.inr (.inr (.inr (.inr (.inr i)))))) j
              change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
                almssResponseRowBits b
                  (almssInputAgreementRow i
                    (almssForcedScalar scalar (almssInputBatchNode i))) j z *
                  almssResponseBits b value z = 0 at hrow
              exact hrow
            have hrow := almssResponseRow_field_eq_zero_of_bits b
              (almssInputAgreementRow i
                (almssForcedScalar scalar (almssInputBatchNode i))) value hbits
            have hrow' :
                ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
                  almssInputAgreementRow i
                      (almssForcedScalar scalar (almssInputBatchNode i)) a t *
                    value a t = 0 := by
              simpa [V, value] using hrow
            rw [almssInputAgreementRow_sum (ellPP_pos hh)] at hrow'
            let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
              nodesRestrict R scalar
            have hcurve' := almssDecodedCurveOracle_eval b X
              (curveAt R.batch R.anchorPoint)
              (almssForcedScalar scalar (almssInputBatchNode i))
            have hcurve'' :
                (almssDecodedCurveOracle b X (curveAt R.batch R.anchorPoint)).eval
                    (scalar (.inl (almssInputBatchNode i))) =
                  ∑ t : Fin (ellPP h m),
                    almssAnswerDecode b
                        (X (Sum.inr (almssProofAddressEquiv (K := K) h m
                          (Sum.inr (Sum.inr (curveAt R.batch R.anchorPoint)))))) t *
                      (scalar (.inl (almssInputBatchNode i))) ^ (t : ℕ) := by
              simpa only [almssForcedScalar_apply] using hcurve'
            have hcoef :
                ∀ t : Fin (ellPP h m),
                  almssAnswerDecode b
                      (X (Sum.inr (almssProofAddressEquiv (K := K) h m
                        (Sum.inr (Sum.inr (curveAt R.batch R.anchorPoint)))))) t =
                    value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
              intro t
              have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
                hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
                scalar hcard L R X (⟨2, by decide⟩ : Fin 3) t
              have hA : A.2.2.2 = curveAt R.batch R.anchorPoint := by
                dsimp [A, curveAt, almssVerifierQueryAddresses, almssVerifierBatchCurve]
                rfl
              dsimp [V, A, value] at ht
              simpa [almssThreeProofQueries, almssVerifierQueryAddresses,
                almssVerifierBatchCurve, almssBatchQueryAddresses, curveAt, hA] using ht.symm
            have hcurve :
                MvPolynomial.eval (fun _ : Fin 1 =>
                    almssForcedScalar scalar (almssInputBatchNode i))
                    (Q R.batch R.anchorPoint) =
                  ∑ t : Fin (ellPP h m),
                    (almssForcedScalar scalar (almssInputBatchNode i)) ^ (t : ℕ) *
                      value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
              dsimp [Q]
              rw [MvPolynomial.eval_toMvPolynomial]
              rw [hcurve'']
              apply Finset.sum_congr rfl
              intro t ht
              rw [hcoef t]
              simp [mul_comm]
            have hQinput :
                MvPolynomial.eval (fun _ : Fin 1 =>
                    almssForcedScalar scalar (almssInputBatchNode i))
                    (Q R.batch R.anchorPoint) =
                  value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ := by
              calc
                MvPolynomial.eval (fun _ : Fin 1 =>
                    almssForcedScalar scalar (almssInputBatchNode i))
                    (Q R.batch R.anchorPoint) =
                    ∑ t : Fin (ellPP h m),
                      (almssForcedScalar scalar (almssInputBatchNode i)) ^ (t : ℕ) *
                        value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := hcurve
                _ = value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ :=
                  sub_eq_zero.mp hrow'
            change
              MvPolynomial.eval (fun _ : Fin 1 =>
                  almssForcedScalar scalar (almssInputBatchNode i))
                  (Q R.batch R.anchorPoint) ≠
                MvPolynomial.eval
                  (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                    (fun j => (blockTag j : K)) (fun j => (enum j : K))
                    nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P
            intro heq
            apply hinput
            calc
              MvPolynomial.eval
                  (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                    (fun j => (blockTag j : K)) (fun j => (enum j : K))
                    nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P =
                  MvPolynomial.eval (fun _ : Fin 1 =>
                    almssForcedScalar scalar (almssInputBatchNode i))
                    (Q R.batch R.anchorPoint) := heq.symm
              _ = value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ := hQinput
    · exact Or.inl haccept
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by
    rfl
  have hplProb : Probability.eventProb plBad ≤ V.rejProb L X := by
    simpa [plBad, curveOf, B, f, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig Eaux hzero
        hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hlcProb : Probability.eventProb lcBad ≤ V.rejProb L X := by
    simpa [lcBad, curveOf, B, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig Eaux hzero hone hq
        b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hcorrProb :
      Probability.eventProb corrGood ≤
        PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    simpa [corrGood, curveOf, curveAt, Q, B, f] using
      (almssFullSampler_forcedNode_correction_eventProb_le
        (levelTag := fun j => (levelTag j : K)) (blockTag := blockTag) (enum := enum)
        (nodesTwo := nodesTwo) (nodesFirst := nodesFirst)
        (nodesRestrict := nodesRestrict) (scalar := scalar) (hcard := hcard)
        (A := f) (B := B) (P := P) (hB := hB) (hP := hP) (Q := Q) (hQ := hQ)
        (hdegree := hdegree))
  have htotal :
      Probability.eventProb inputBad ≤
        Probability.eventProb acceptBad + Probability.eventProb plBad +
          (Probability.eventProb lcBad + Probability.eventProb corrGood) := by
    have hsplit := Probability.eventProb_union3_le
      (Bad := inputBad) (A := acceptBad) (B := plBad)
      (C := fun R => lcBad R ∨ corrGood R) hcover
    exact hsplit.trans (add_le_add_right (Probability.eventProb_or_le lcBad corrGood) _)
  have hbound :
      Probability.eventProb inputBad ≤
        3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    calc
      Probability.eventProb inputBad ≤
          Probability.eventProb acceptBad + Probability.eventProb plBad +
            (Probability.eventProb lcBad + Probability.eventProb corrGood) := htotal
      _ ≤
          3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
        rw [haccProb]
        linarith [hplProb, hlcProb, hcorrProb]
  change Probability.eventProb inputBad ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  exact hbound


/-- The accepted condition-(5) row, after decoding the binary response, is the signed difference
equation for the two sampled values at one tail coordinate. -/
theorem almssVerifierData_accepts_conditionFive_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (c : Fin (3 * m + 7)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let value := almssResponseDecode b (V.view L X R)
    ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssProofRow (almssConditionFiveProofRow (almssForcedScalar scalar) c) a t *
        value a t = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  let q : Fin 2 := ⟨0, by omega⟩
  have hbits : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssResponseRowBits b
          (almssProofRow (almssConditionFiveProofRow (almssForcedScalar scalar) c)) j z *
          almssResponseBits b value z = 0 := by
    intro j
    have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X haccept
      (.inr (.inr (.inr (.inr (.inl (c, q)))))) j
    change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b
        (almssProofRow (almssConditionFiveProofRow (almssForcedScalar scalar) c)) j z *
        almssResponseBits b value z = 0 at hrow
    exact hrow
  exact almssResponseRow_field_eq_zero_of_bits b
    (almssProofRow (almssConditionFiveProofRow (almssForcedScalar scalar) c)) value hbits

/-- The accepted condition-(6) row, after decoding the binary response, is the interpolation
equation on the sampled first-coordinate axis. The cast records the corrected `h+1` node count
used by the degree-`h-1` interpolation theorem. -/
theorem almssVerifierData_accepts_conditionSix_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (c : Fin (m + 1)) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let value := almssResponseDecode b (V.view L X R)
    let hEq : h - 1 + 2 = h + 1 := by omega
    let alpha : Fin (h - 1 + 2) ↪ K :=
      ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x), by
        exact (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
          (Fin.cast_injective hEq)⟩
    ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssProofRow
        (almssConditionSixProofRow alpha
          (fun x => almssForcedScalar scalar
            (almssConditionSixBatchNode c (Fin.cast hEq x)))) a t *
        value a t = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  let hEq : h - 1 + 2 = h + 1 := by omega
  let alpha : Fin (h - 1 + 2) ↪ K :=
    ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x), by
      exact (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
        (Fin.cast_injective hEq)⟩
  let q : Fin (h + 1) := ⟨0, by omega⟩
  have hbits : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssResponseRowBits b
          (almssProofRow
            (almssConditionSixProofRow alpha
              (fun x => almssForcedScalar scalar
                (almssConditionSixBatchNode c (Fin.cast hEq x))))) j z *
          almssResponseBits b value z = 0 := by
    intro j
    have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X haccept
      (.inr (.inr (.inr (.inr (.inr (.inl (c, q))))))) j
    change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b
        (almssProofRow
          (almssConditionSixProofRow alpha
            (fun x => almssForcedScalar scalar
              (almssConditionSixBatchNode c (Fin.cast hEq x))))) j z *
        almssResponseBits b value z = 0 at hrow
    exact hrow
  exact almssResponseRow_field_eq_zero_of_bits b
    (almssProofRow
      (almssConditionSixProofRow alpha
        (fun x => almssForcedScalar scalar
          (almssConditionSixBatchNode c (Fin.cast hEq x))))) value hbits

/-- The accepted condition-(7) row, after decoding the binary response, is the input-agreement
equation for one input index. -/
theorem almssVerifierData_accepts_conditionSeven_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (i : Fin p) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let value := almssResponseDecode b (V.view L X R)
    ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssInputAgreementRow i (almssForcedScalar scalar (almssInputBatchNode i)) a t *
        value a t = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  have hbits : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssResponseRowBits b
          (almssInputAgreementRow i (almssForcedScalar scalar (almssInputBatchNode i))) j z *
          almssResponseBits b value z = 0 := by
    intro j
    have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X haccept
      (.inr (.inr (.inr (.inr (.inr (.inr i)))))) j
    change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b
        (almssInputAgreementRow i (almssForcedScalar scalar (almssInputBatchNode i))) j z *
        almssResponseBits b value z = 0 at hrow
    exact hrow
  exact almssResponseRow_field_eq_zero_of_bits b
    (almssInputAgreementRow i (almssForcedScalar scalar (almssInputBatchNode i))) value hbits

/-- The accepted condition-(7) input-agreement row on the regular tape gives the same complete
decoded-response equation.  Only deterministic query/view data is forgotten. -/
theorem almssRegularSupportedVerifierData_accepts_conditionSeven_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X)
    (i : Fin p) :
    let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq
      b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let value := almssResponseDecode b (Vreg.view L X R)
    ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssInputAgreementRow i (almssForcedScalar scalar (almssInputBatchNode i)) a t *
        value a t = 0 := by
  classical
  dsimp
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    hfresh L R X
  have hold : Vold.accepts L Rold Xold := by
    unfold LinearInnerVerifierData.accepts at haccept ⊢
    have hcond : Vold.cond L Rold = Vreg.cond L R := by rfl
    rw [hcond]
    rw [hview]
    simpa [Vreg] using haccept
  have hrow := almssVerifierData_accepts_conditionSeven_field enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L Rold Xold hold i
  change ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
    almssInputAgreementRow i (almssForcedScalar scalar (almssInputBatchNode i)) a t *
      almssResponseDecode b (Vold.view L Xold Rold) a t = 0 at hrow
  rw [hview] at hrow
  simpa [Vreg] using hrow

/-- The accepted condition-(2) row implies the full barycentric sum of the decoded
curve values at the sampled first-coordinate nodes. The complete node sum is retained for the
modified-soundness event projection below. -/
theorem almssVerifierData_conditionTwo_curve_sum_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X) :
    ∑ j : Fin (mPrime m + 3),
      PCP.ABSSW.weightedBarycentricCoefficient
        (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
        (almssDecodedCurveOracle b X
          (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            R.batch scalar R.anchorPoint)).eval
          (almssForcedScalar scalar (.inl j)) = 0 := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  let alpha : Fin (mPrime m + 3) ↪ K :=
    almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst
  let curve := almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R.batch scalar R.anchorPoint
  have hrow :
      ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
        almssProofRow (almssConditionTwoProofRow alpha
          (fun q => almssForcedScalar scalar (.inl q))) a t * value a t = 0 := by
    simpa [V, value, alpha] using
      (almssVerifierData_accepts_conditionTwo_field enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
        scalar hcard L R X haccept (0 : Fin (mPrime m + 3)))
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict R scalar
  have hA : A.2.2.2 = curve := by
    dsimp [A, curve, almssVerifierQueryAddresses, almssVerifierBatchCurve]
    rfl
  have hcoef :
      ∀ t : Fin (ellPP h m),
        almssAnswerDecode b
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr curve))))) t =
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
    intro t
    have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X (⟨2, by decide⟩ : Fin 3) t
    dsimp [V, A, value] at ht
    simpa [almssThreeProofQueries, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, curve, hA] using ht.symm
  have hcurve : ∀ j : Fin (mPrime m + 3),
      (almssDecodedCurveOracle b X curve).eval
          (almssForcedScalar scalar (.inl j)) =
        ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar (.inl j)) ^ (t : ℕ) := by
    intro j
    have hj := almssDecodedCurveOracle_eval b X curve
      (almssForcedScalar scalar (.inl j))
    rw [hj]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hcoef t]
  rw [almssProofRow_sum] at hrow
  simp [almssConditionTwoProofRow, almssCurveCombinationProofRow] at hrow
  have hsum :
      ∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient alpha j *
          (almssDecodedCurveOracle b X curve).eval
            (almssForcedScalar scalar (.inl j)) = 0 := by
    calc
      (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient alpha j *
            (almssDecodedCurveOracle b X curve).eval
              (almssForcedScalar scalar (.inl j))) =
          ∑ j : Fin (mPrime m + 3),
            PCP.ABSSW.weightedBarycentricCoefficient alpha j *
              (∑ t : Fin (ellPP h m),
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                  (almssForcedScalar scalar (.inl j)) ^ (t : ℕ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcurve j]
      _ = ∑ t : Fin (ellPP h m),
          (∑ j : Fin (mPrime m + 3),
            PCP.ABSSW.weightedBarycentricCoefficient alpha j *
              (almssForcedScalar scalar (.inl j)) ^ (t : ℕ)) *
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
        calc
          (∑ j : Fin (mPrime m + 3),
              PCP.ABSSW.weightedBarycentricCoefficient alpha j *
                ∑ t : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (.inl j)) ^ (t : ℕ)) =
              ∑ j : Fin (mPrime m + 3), ∑ t : Fin (ellPP h m),
                PCP.ABSSW.weightedBarycentricCoefficient alpha j *
                  (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (.inl j)) ^ (t : ℕ)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mul_sum]
          _ = ∑ t : Fin (ellPP h m), ∑ j : Fin (mPrime m + 3),
                PCP.ABSSW.weightedBarycentricCoefficient alpha j *
                  (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (.inl j)) ^ (t : ℕ)) := by
            rw [Finset.sum_comm]
          _ = ∑ t : Fin (ellPP h m),
                (∑ j : Fin (mPrime m + 3),
                  PCP.ABSSW.weightedBarycentricCoefficient alpha j *
                    (almssForcedScalar scalar (.inl j)) ^ (t : ℕ)) *
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = 0 := by
        simpa [alpha, almssForcedScalar_apply] using hrow
  simpa [alpha, curve] using hsum

/-- The accepted condition-(2) row on the regular tape is the same complete barycentric decoded-
curve sum.  The bounded table of the totalized verifier is used only for deterministic decoding
of the supported table; acceptance and the sampled affine injection are preserved pointwise. -/
theorem almssRegularSupportedVerifierData_conditionTwo_curve_sum_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    ∑ j : Fin (mPrime m + 3),
      PCP.ABSSW.weightedBarycentricCoefficient
        (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
        (almssDecodedCurveOracle b Xold
          (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            R.batch.1 scalar R.anchorPoint)).eval
          (almssForcedScalar scalar (.inl j)) = 0 := by
  classical
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    hfresh L R X
  have hold : Vold.accepts L Rold Xold := by
    unfold LinearInnerVerifierData.accepts at haccept ⊢
    have hcond : Vold.cond L Rold = Vreg.cond L R := by rfl
    rw [hcond]
    rw [hview]
    simpa [Vreg] using haccept
  have hsum := almssVerifierData_conditionTwo_curve_sum_eq_zero enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L Rold Xold hold
  simpa [Rold, Xold, almssVerifierRandomnessOfRegular] using hsum

/-- The condition-(2) barycentric violation is bounded by the concrete verifier rejection
and the three consistency/correction errors. -/
theorem almssVerifierData_conditionTwo_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient
          (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P) ≠ 0) ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient
          (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P) ≠ 0) ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b X
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b X
  let curveAt : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) → AlmssCurve K h m :=
    fun r a =>
      almssAnchoredBatchCurve
        (fun j => (levelTag j : K))
        (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict r scalar a
  let Q : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) →
      MvPolynomial (Fin 1) K :=
    fun r a => Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b X (curveAt r a))
  let curveOf : AlmssVerifierRandomness K m → AlmssCurve K h m :=
    fun R => curveAt R.batch R.anchorPoint
  let inputBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      (∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient
          (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P) ≠ 0
  let acceptBad : AlmssVerifierRandomness K m → Prop :=
    fun R => ¬ V.accepts L R X
  let plBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
        f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
  let lcBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval 0 ≠
        (almssDecodedCurveOracle b X curve).eval R.curveParameter
  let corrGood : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) =
          f (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
        MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
            (Q R.batch R.anchorPoint) =
          (B (point, R.lineDirection)).eval 0 ∧
        ∃ n : AlmssBatchNode.{u} p h m,
          MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
              (Q R.batch R.anchorPoint) ≠
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch n) P
  have hB : ∀ ab, (B ab).natDegree ≤ dParam h m := by
    intro ab
    exact almssDecodedLineOracle_degree (hh := hh) b X ab
  have hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m := by
    intro r anchorPoint
    exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b X
      (curveAt r anchorPoint)
  have hdegree :
      dParam h m * (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m := by
    have hcardAnchored :
        Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
          Fintype.card (AlmssBatchNode.{u} p h m) + 1 :=
      card_almssAnchoredBatchNode (p := p) (h := h) (m := m)
    rw [hcardAnchored]
    have hmul := Nat.mul_le_mul_left (dParam h m) hcard
    simpa [ellPP, Nat.mul_comm] using hmul
  have hcover : ∀ R : AlmssVerifierRandomness K m,
      inputBad R → acceptBad R ∨ plBad R ∨ (lcBad R ∨ corrGood R) := by
    intro R hinput
    change
      (∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient
          (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P) ≠ 0 at hinput
    by_cases haccept : V.accepts L R X
    · let curve := curveOf R
      let point := curveEval curve R.curveParameter
      by_cases hpl :
          (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
            f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
      · exact Or.inr (Or.inl hpl)
      · by_cases hlc :
          (B (point, R.lineDirection)).eval 0 ≠
            (almssDecodedCurveOracle b X curve).eval R.curveParameter
        · exact Or.inr (Or.inr (Or.inl hlc))
        · refine Or.inr (Or.inr (Or.inr ?_))
          refine ⟨not_ne_iff.mp hpl, ?_, ?_⟩
          · have hlc' := not_ne_iff.mp hlc
            calc
              MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
                  (Q R.batch R.anchorPoint) =
                  (almssDecodedCurveOracle b X curve).eval R.curveParameter := by
                    dsimp [Q, curveAt, curveOf]
                    rw [MvPolynomial.eval_toMvPolynomial]
              _ = (B (point, R.lineDirection)).eval 0 := hlc'.symm
          · let alpha : Fin (mPrime m + 3) ↪ K :=
              almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst
            have hsum :
                ∑ j : Fin (mPrime m + 3),
                  PCP.ABSSW.weightedBarycentricCoefficient alpha j *
                    MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl (.inl j)))
                      (Q R.batch R.anchorPoint) = 0 := by
              have hcurveSum :=
                almssVerifierData_conditionTwo_curve_sum_eq_zero enum levelTag blockTag Eorig Eaux
                  hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
                  scalar hcard L R X (by simpa [V] using haccept)
              simpa [Q, curveOf, curveAt, curve, alpha, almssForcedScalar_apply,
                almssVerifierBatchCurve] using hcurveSum
            have hnode : ∃ n : AlmssBatchNode.{u} p h m,
                MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
                    (Q R.batch R.anchorPoint) ≠
                  MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun j => (blockTag j : K)) (fun j => (enum j : K))
                      nodesTwo nodesFirst nodesRestrict R.batch n) P := by
              by_contra hno
              have hall : ∀ j : Fin (mPrime m + 3),
                  MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl (.inl j)))
                      (Q R.batch R.anchorPoint) =
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P := by
                intro j
                apply not_ne_iff.mp
                intro hj
                exact hno ⟨.inl j, hj⟩
              have hsumP :
                  ∑ j : Fin (mPrime m + 3),
                    PCP.ABSSW.weightedBarycentricCoefficient alpha j *
                      MvPolynomial.eval
                        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                          (fun j => (blockTag j : K)) (fun j => (enum j : K))
                          nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P = 0 := by
                calc
                  (∑ j : Fin (mPrime m + 3),
                      PCP.ABSSW.weightedBarycentricCoefficient alpha j *
                        MvPolynomial.eval
                          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                            (fun j => (blockTag j : K)) (fun j => (enum j : K))
                            nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P) =
                      ∑ j : Fin (mPrime m + 3),
                        PCP.ABSSW.weightedBarycentricCoefficient alpha j *
                          MvPolynomial.eval
                            (fun _ : Fin 1 => scalar (.inl (.inl j)))
                            (Q R.batch R.anchorPoint) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [hall j]
                  _ = 0 := by
                    simpa [Q, curveOf, curveAt, curve, alpha,
                      almssForcedScalar_apply] using hsum
              exact hinput (by simpa [alpha] using hsumP)
            exact hnode
    · exact Or.inl haccept
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by
    rfl
  have hplProb : Probability.eventProb plBad ≤ V.rejProb L X := by
    simpa [plBad, curveOf, B, f, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig Eaux hzero
        hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hlcProb : Probability.eventProb lcBad ≤ V.rejProb L X := by
    simpa [lcBad, curveOf, B, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig Eaux hzero hone hq
        b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hcorrProb :
      Probability.eventProb corrGood ≤
        PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    simpa [corrGood, curveOf, curveAt, Q, B, f] using
      (almssFullSampler_forcedNode_correction_eventProb_le
        (levelTag := fun j => (levelTag j : K)) (blockTag := blockTag) (enum := enum)
        (nodesTwo := nodesTwo) (nodesFirst := nodesFirst)
        (nodesRestrict := nodesRestrict) (scalar := scalar) (hcard := hcard)
        (A := f) (B := B) (P := P) (hB := hB) (hP := hP) (Q := Q) (hQ := hQ)
        (hdegree := hdegree))
  have htotal :
      Probability.eventProb inputBad ≤
        Probability.eventProb acceptBad + Probability.eventProb plBad +
          (Probability.eventProb lcBad + Probability.eventProb corrGood) := by
    have hsplit := Probability.eventProb_union3_le
      (Ω := AlmssVerifierRandomness K m)
      (Bad := inputBad) (A := acceptBad) (B := plBad)
      (C := (fun R : AlmssVerifierRandomness K m => lcBad R ∨ corrGood R)) hcover
    exact hsplit.trans (add_le_add_right (Probability.eventProb_or_le lcBad corrGood) _)
  have hbound :
      Probability.eventProb inputBad ≤
        3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    calc
      Probability.eventProb inputBad ≤
          Probability.eventProb acceptBad + Probability.eventProb plBad +
            (Probability.eventProb lcBad + Probability.eventProb corrGood) := htotal
      _ ≤
          3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
        rw [haccProb]
        linarith [hplProb, hlcProb, hcorrProb]
  change Probability.eventProb inputBad ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  exact hbound
/-- The accepted condition-(3) RuleStep row gives the corresponding weighted sum of decoded
curve values at all successor and predecessor nodes. -/
theorem almssVerifierData_conditionThree_curve_sum_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (i : Fin (mPrime m)) :
    ∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
      (almssDecodedCurveOracle b X
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint)).eval
        (almssForcedScalar scalar (almssRuleStepBatchNode i q)) = 0 := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  let curve := almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R.batch scalar R.anchorPoint
  have hrow :
      ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
        almssProofRow (almssRuleStepProofRow (almssForcedScalar scalar) R.batch.common i) a t *
          value a t = 0 := by
    simpa [V, value] using
      (almssVerifierData_accepts_conditionThree_field enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
        scalar hcard L R X haccept i)
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict R scalar
  have hA : A.2.2.2 = curve := by
    dsimp [A, curve, almssVerifierQueryAddresses, almssVerifierBatchCurve]
    rfl
  have hcoef :
      ∀ t : Fin (ellPP h m),
        almssAnswerDecode b
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr curve))))) t =
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
    intro t
    have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X (⟨2, by decide⟩ : Fin 3) t
    dsimp [V, A, value] at ht
    simpa [almssThreeProofQueries, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, curve, hA] using ht.symm
  have hcurve : ∀ q : Fin (h + 1),
      (almssDecodedCurveOracle b X curve).eval
          (almssForcedScalar scalar (almssRuleStepBatchNode i q)) =
        ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar (almssRuleStepBatchNode i q)) ^ (t : ℕ) := by
    intro q
    have hq' := almssDecodedCurveOracle_eval b X curve
      (almssForcedScalar scalar (almssRuleStepBatchNode i q))
    rw [hq']
    apply Finset.sum_congr rfl
    intro t ht
    rw [hcoef t]
  rw [almssProofRow_sum] at hrow
  simp [almssRuleStepProofRow, almssCurveCombinationProofRow] at hrow
  have hsum :
      ∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
        (almssDecodedCurveOracle b X curve).eval
          (almssForcedScalar scalar (almssRuleStepBatchNode i q)) = 0 := by
    calc
      (∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
          (almssDecodedCurveOracle b X curve).eval
            (almssForcedScalar scalar (almssRuleStepBatchNode i q))) =
          ∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
            (∑ t : Fin (ellPP h m),
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                (almssForcedScalar scalar (almssRuleStepBatchNode i q)) ^ (t : ℕ)) := by
        apply Finset.sum_congr rfl
        intro q hq'
        rw [hcurve q]
      _ = ∑ t : Fin (ellPP h m),
          (∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
            (almssForcedScalar scalar (almssRuleStepBatchNode i q)) ^ (t : ℕ)) *
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
        calc
          (∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
              ∑ t : Fin (ellPP h m),
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                  (almssForcedScalar scalar (almssRuleStepBatchNode i q)) ^ (t : ℕ)) =
              ∑ q : Fin (h + 1), ∑ t : Fin (ellPP h m),
                almssRuleStepWeights R.batch.common i q *
                  (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (almssRuleStepBatchNode i q)) ^ (t : ℕ)) := by
            apply Finset.sum_congr rfl
            intro q hq'
            rw [Finset.mul_sum]
          _ = ∑ t : Fin (ellPP h m), ∑ q : Fin (h + 1),
                almssRuleStepWeights R.batch.common i q *
                  (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (almssRuleStepBatchNode i q)) ^ (t : ℕ)) := by
            rw [Finset.sum_comm]
          _ = ∑ t : Fin (ellPP h m),
                (∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
                  (almssForcedScalar scalar (almssRuleStepBatchNode i q)) ^ (t : ℕ)) *
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro q hq'
            ring
      _ = 0 := by
        simpa [almssForcedScalar_apply] using hrow
  simpa [curve] using hsum

/-- The accepted condition-(3) RuleStep row on the regular tape gives the same complete weighted
sum of decoded-curve values.  Only deterministic query/view data is forgotten. -/
theorem almssRegularSupportedVerifierData_conditionThree_curve_sum_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X)
    (i : Fin (mPrime m)) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    ∑ q : Fin (h + 1), almssRuleStepWeights R.batch.1.common i q *
      (almssDecodedCurveOracle b Xold
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch.1 scalar R.anchorPoint)).eval
        (almssForcedScalar scalar (almssRuleStepBatchNode i q)) = 0 := by
  classical
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    hfresh L R X
  have hold : Vold.accepts L Rold Xold := by
    unfold LinearInnerVerifierData.accepts at haccept ⊢
    have hcond : Vold.cond L Rold = Vreg.cond L R := by rfl
    rw [hcond]
    rw [hview]
    simpa [Vreg] using haccept
  have hsum := almssVerifierData_conditionThree_curve_sum_eq_zero enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L Rold Xold hold i
  simpa [Rold, Xold, almssVerifierRandomnessOfRegular] using hsum

/-- The condition-(3) RuleStep violation is bounded by the concrete verifier rejection and the
three consistency/correction errors. -/
theorem almssVerifierData_conditionThree_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (i : Fin (mPrime m))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ q : Fin (h + 1),
        almssRuleStepWeights R.batch.common i q *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssRuleStepBatchNode i q)) P) ≠ 0) ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ q : Fin (h + 1),
        almssRuleStepWeights R.batch.common i q *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssRuleStepBatchNode i q)) P) ≠ 0) ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b X
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b X
  let curveAt : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) → AlmssCurve K h m :=
    fun r a =>
      almssAnchoredBatchCurve
        (fun j => (levelTag j : K))
        (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict r scalar a
  let Q : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) →
      MvPolynomial (Fin 1) K :=
    fun r a => Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b X (curveAt r a))
  let curveOf : AlmssVerifierRandomness K m → AlmssCurve K h m :=
    fun R => curveAt R.batch R.anchorPoint
  let inputBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      (∑ q : Fin (h + 1),
        almssRuleStepWeights R.batch.common i q *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssRuleStepBatchNode i q)) P) ≠ 0
  let acceptBad : AlmssVerifierRandomness K m → Prop :=
    fun R => ¬ V.accepts L R X
  let plBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
        f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
  let lcBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval 0 ≠
        (almssDecodedCurveOracle b X curve).eval R.curveParameter
  let corrGood : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) =
          f (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
        MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
            (Q R.batch R.anchorPoint) =
          (B (point, R.lineDirection)).eval 0 ∧
        ∃ n : AlmssBatchNode.{u} p h m,
          MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
              (Q R.batch R.anchorPoint) ≠
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch n) P
  have hB : ∀ ab, (B ab).natDegree ≤ dParam h m := by
    intro ab
    exact almssDecodedLineOracle_degree (hh := hh) b X ab
  have hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m := by
    intro r anchorPoint
    exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b X
      (curveAt r anchorPoint)
  have hdegree :
      dParam h m * (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m := by
    have hcardAnchored :
        Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
          Fintype.card (AlmssBatchNode.{u} p h m) + 1 :=
      card_almssAnchoredBatchNode (p := p) (h := h) (m := m)
    rw [hcardAnchored]
    have hmul := Nat.mul_le_mul_left (dParam h m) hcard
    simpa [ellPP, Nat.mul_comm] using hmul
  have hcover : ∀ R : AlmssVerifierRandomness K m,
      inputBad R → acceptBad R ∨ plBad R ∨ (lcBad R ∨ corrGood R) := by
    intro R hinput
    change
      (∑ q : Fin (h + 1),
        almssRuleStepWeights R.batch.common i q *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssRuleStepBatchNode i q)) P) ≠ 0 at hinput
    by_cases haccept : V.accepts L R X
    · let curve := curveOf R
      let point := curveEval curve R.curveParameter
      by_cases hpl :
          (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
            f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
      · exact Or.inr (Or.inl hpl)
      · by_cases hlc :
          (B (point, R.lineDirection)).eval 0 ≠
            (almssDecodedCurveOracle b X curve).eval R.curveParameter
        · exact Or.inr (Or.inr (Or.inl hlc))
        · refine Or.inr (Or.inr (Or.inr ?_))
          refine ⟨not_ne_iff.mp hpl, ?_, ?_⟩
          · have hlc' := not_ne_iff.mp hlc
            calc
              MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
                  (Q R.batch R.anchorPoint) =
                  (almssDecodedCurveOracle b X curve).eval R.curveParameter := by
                    dsimp [Q, curveAt, curveOf]
                    rw [MvPolynomial.eval_toMvPolynomial]
              _ = (B (point, R.lineDirection)).eval 0 := hlc'.symm
          · have hsum :
                ∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
                  MvPolynomial.eval
                    (fun _ : Fin 1 => scalar (.inl (almssRuleStepBatchNode i q)))
                    (Q R.batch R.anchorPoint) = 0 := by
              have hcurveSum :=
                almssVerifierData_conditionThree_curve_sum_eq_zero enum levelTag blockTag Eorig Eaux
                  hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
                  scalar hcard L R X (by simpa [V] using haccept) i
              simpa [Q, curveOf, curveAt, curve, almssVerifierBatchCurve,
                almssForcedScalar_apply] using hcurveSum
            have hnode : ∃ n : AlmssBatchNode.{u} p h m,
                MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
                    (Q R.batch R.anchorPoint) ≠
                  MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun j => (blockTag j : K)) (fun j => (enum j : K))
                      nodesTwo nodesFirst nodesRestrict R.batch n) P := by
              by_contra hno
              have hall : ∀ q : Fin (h + 1),
                  MvPolynomial.eval
                      (fun _ : Fin 1 => scalar (.inl (almssRuleStepBatchNode i q)))
                      (Q R.batch R.anchorPoint) =
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch
                          (almssRuleStepBatchNode i q)) P := by
                intro q
                apply not_ne_iff.mp
                intro hq'
                exact hno ⟨almssRuleStepBatchNode i q, hq'⟩
              have hsumP :
                  ∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch
                          (almssRuleStepBatchNode i q)) P = 0 := by
                calc
                  (∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
                      MvPolynomial.eval
                        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                          (fun j => (blockTag j : K)) (fun j => (enum j : K))
                          nodesTwo nodesFirst nodesRestrict R.batch
                            (almssRuleStepBatchNode i q)) P) =
                      ∑ q : Fin (h + 1), almssRuleStepWeights R.batch.common i q *
                        MvPolynomial.eval
                          (fun _ : Fin 1 => scalar (.inl (almssRuleStepBatchNode i q)))
                          (Q R.batch R.anchorPoint) := by
                    apply Finset.sum_congr rfl
                    intro q hq'
                    rw [hall q]
                  _ = 0 := hsum
              exact hinput (by simpa using hsumP)
            exact hnode
    · exact Or.inl haccept
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by
    rfl
  have hplProb : Probability.eventProb plBad ≤ V.rejProb L X := by
    simpa [plBad, curveOf, B, f, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig Eaux hzero
        hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hlcProb : Probability.eventProb lcBad ≤ V.rejProb L X := by
    simpa [lcBad, curveOf, B, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig Eaux hzero hone hq
        b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hcorrProb :
      Probability.eventProb corrGood ≤
        PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    simpa [corrGood, curveOf, curveAt, Q, B, f] using
      (almssFullSampler_forcedNode_correction_eventProb_le
        (levelTag := fun j => (levelTag j : K)) (blockTag := blockTag) (enum := enum)
        (nodesTwo := nodesTwo) (nodesFirst := nodesFirst)
        (nodesRestrict := nodesRestrict) (scalar := scalar) (hcard := hcard)
        (A := f) (B := B) (P := P) (hB := hB) (hP := hP) (Q := Q) (hQ := hQ)
        (hdegree := hdegree))
  have htotal :
      Probability.eventProb inputBad ≤
        Probability.eventProb acceptBad + Probability.eventProb plBad +
          (Probability.eventProb lcBad + Probability.eventProb corrGood) := by
    have hsplit := Probability.eventProb_union3_le
      (Ω := AlmssVerifierRandomness K m)
      (Bad := inputBad) (A := acceptBad) (B := plBad)
      (C := (fun R : AlmssVerifierRandomness K m => lcBad R ∨ corrGood R)) hcover
    exact hsplit.trans (add_le_add_right (Probability.eventProb_or_le lcBad corrGood) _)
  have hbound :
      Probability.eventProb inputBad ≤
        3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    calc
      Probability.eventProb inputBad ≤
          Probability.eventProb acceptBad + Probability.eventProb plBad +
            (Probability.eventProb lcBad + Probability.eventProb corrGood) := htotal
      _ ≤
          3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
        rw [haccProb]
        linarith [hplProb, hlcProb, hcorrProb]
  change Probability.eventProb inputBad ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  exact hbound

/-- The accepted condition-(5) row gives the corresponding signed difference of decoded curve
values at the two sampled nodes. -/
theorem almssVerifierData_conditionFive_curve_sum_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (c : Fin (3 * m + 7)) :
    ∑ q : Fin 2, (if q = 0 then 1 else -1) *
      (almssDecodedCurveOracle b X
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch scalar R.anchorPoint)).eval
        (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) = 0 := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  let curve := almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R.batch scalar R.anchorPoint
  have hrow :
      ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
        almssProofRow (almssConditionFiveProofRow (almssForcedScalar scalar) c) a t *
          value a t = 0 := by
    simpa [V, value] using
      (almssVerifierData_accepts_conditionFive_field enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
        scalar hcard L R X haccept c)
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict R scalar
  have hA : A.2.2.2 = curve := by
    dsimp [A, curve, almssVerifierQueryAddresses, almssVerifierBatchCurve]
    rfl
  have hcoef :
      ∀ t : Fin (ellPP h m),
        almssAnswerDecode b
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr curve))))) t =
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
    intro t
    have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X (⟨2, by decide⟩ : Fin 3) t
    dsimp [V, A, value] at ht
    simpa [almssThreeProofQueries, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, curve, hA] using ht.symm
  have hcurve : ∀ q : Fin 2,
      (almssDecodedCurveOracle b X curve).eval
          (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) =
        ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) ^ (t : ℕ) := by
    intro q
    have hq' := almssDecodedCurveOracle_eval b X curve
      (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q))
    rw [hq']
    apply Finset.sum_congr rfl
    intro t ht
    rw [hcoef t]
  rw [almssProofRow_sum] at hrow
  simp [almssConditionFiveProofRow, almssCurveCombinationProofRow] at hrow
  have hsum :
      ∑ q : Fin 2, (if q = 0 then 1 else -1) *
        (almssDecodedCurveOracle b X curve).eval
          (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) = 0 := by
    calc
      (∑ q : Fin 2, (if q = 0 then 1 else -1) *
          (almssDecodedCurveOracle b X curve).eval
            (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q))) =
          ∑ q : Fin 2, (if q = 0 then 1 else -1) *
            (∑ t : Fin (ellPP h m),
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) ^ (t : ℕ)) := by
        apply Finset.sum_congr rfl
        intro q hq'
        rw [hcurve q]
      _ = ∑ t : Fin (ellPP h m),
          (∑ q : Fin 2, (if q = 0 then 1 else -1) *
            (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) ^ (t : ℕ)) *
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
        calc
          (∑ q : Fin 2, (if q = 0 then 1 else -1) *
              ∑ t : Fin (ellPP h m),
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                  (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) ^ (t : ℕ)) =
              ∑ q : Fin 2, ∑ t : Fin (ellPP h m),
                (if q = 0 then 1 else -1) *
                  (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) ^ (t : ℕ)) := by
            apply Finset.sum_congr rfl
            intro q hq'
            rw [Finset.mul_sum]
          _ = ∑ t : Fin (ellPP h m), ∑ q : Fin 2,
                (if q = 0 then 1 else -1) *
                  (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) ^ (t : ℕ)) := by
            rw [Finset.sum_comm]
          _ = ∑ t : Fin (ellPP h m),
                (∑ q : Fin 2, (if q = 0 then 1 else -1) *
                  (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) ^ (t : ℕ)) *
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro q hq'
            ring
      _ = 0 := by
        simpa [almssForcedScalar_apply] using hrow
  simpa [curve] using hsum

/-- The accepted condition-(5) signed row on the regular tape gives the same two-node decoded-
curve difference.  Only deterministic query/view data is forgotten. -/
theorem almssRegularSupportedVerifierData_conditionFive_curve_sum_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X)
    (c : Fin (3 * m + 7)) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    ∑ q : Fin 2, (if q = 0 then 1 else -1) *
      (almssDecodedCurveOracle b Xold
        (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          R.batch.1 scalar R.anchorPoint)).eval
        (almssForcedScalar scalar (almssConditionFiveBatchNode (m := m) c q)) = 0 := by
  classical
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    hfresh L R X
  have hold : Vold.accepts L Rold Xold := by
    unfold LinearInnerVerifierData.accepts at haccept ⊢
    have hcond : Vold.cond L Rold = Vreg.cond L R := by rfl
    rw [hcond]
    rw [hview]
    simpa [Vreg] using haccept
  have hsum := almssVerifierData_conditionFive_curve_sum_eq_zero enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L Rold Xold hold c
  simpa [Rold, Xold, almssVerifierRandomnessOfRegular] using hsum

/-- The condition-(5) degree-zero tail violation is bounded by the concrete verifier rejection
and the three consistency/correction errors. -/
theorem almssVerifierData_conditionFive_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (c : Fin (3 * m + 7))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ q : Fin 2,
        (if q = 0 then 1 else -1) *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssConditionFiveBatchNode (m := m) c q)) P) ≠ 0) ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ q : Fin 2,
        (if q = 0 then 1 else -1) *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssConditionFiveBatchNode (m := m) c q)) P) ≠ 0) ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b X
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b X
  let curveAt : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) → AlmssCurve K h m :=
    fun r a =>
      almssAnchoredBatchCurve
        (fun j => (levelTag j : K))
        (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict r scalar a
  let Q : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) →
      MvPolynomial (Fin 1) K :=
    fun r a => Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b X (curveAt r a))
  let curveOf : AlmssVerifierRandomness K m → AlmssCurve K h m :=
    fun R => curveAt R.batch R.anchorPoint
  let inputBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      (∑ q : Fin 2,
        (if q = 0 then 1 else -1) *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssConditionFiveBatchNode (m := m) c q)) P) ≠ 0
  let acceptBad : AlmssVerifierRandomness K m → Prop :=
    fun R => ¬ V.accepts L R X
  let plBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
        f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
  let lcBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval 0 ≠
        (almssDecodedCurveOracle b X curve).eval R.curveParameter
  let corrGood : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) =
          f (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
        MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
            (Q R.batch R.anchorPoint) =
          (B (point, R.lineDirection)).eval 0 ∧
        ∃ n : AlmssBatchNode.{u} p h m,
          MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
              (Q R.batch R.anchorPoint) ≠
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch n) P
  have hB : ∀ ab, (B ab).natDegree ≤ dParam h m := by
    intro ab
    exact almssDecodedLineOracle_degree (hh := hh) b X ab
  have hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m := by
    intro r anchorPoint
    exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b X
      (curveAt r anchorPoint)
  have hdegree :
      dParam h m * (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m := by
    have hcardAnchored :
        Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
          Fintype.card (AlmssBatchNode.{u} p h m) + 1 :=
      card_almssAnchoredBatchNode (p := p) (h := h) (m := m)
    rw [hcardAnchored]
    have hmul := Nat.mul_le_mul_left (dParam h m) hcard
    simpa [ellPP, Nat.mul_comm] using hmul
  have hcover : ∀ R : AlmssVerifierRandomness K m,
      inputBad R → acceptBad R ∨ plBad R ∨ (lcBad R ∨ corrGood R) := by
    intro R hinput
    change
      (∑ q : Fin 2,
        (if q = 0 then 1 else -1) *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssConditionFiveBatchNode (m := m) c q)) P) ≠ 0 at hinput
    by_cases haccept : V.accepts L R X
    · let curve := curveOf R
      let point := curveEval curve R.curveParameter
      by_cases hpl :
          (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
            f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
      · exact Or.inr (Or.inl hpl)
      · by_cases hlc :
          (B (point, R.lineDirection)).eval 0 ≠
            (almssDecodedCurveOracle b X curve).eval R.curveParameter
        · exact Or.inr (Or.inr (Or.inl hlc))
        · refine Or.inr (Or.inr (Or.inr ?_))
          refine ⟨not_ne_iff.mp hpl, ?_, ?_⟩
          · have hlc' := not_ne_iff.mp hlc
            calc
              MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
                  (Q R.batch R.anchorPoint) =
                  (almssDecodedCurveOracle b X curve).eval R.curveParameter := by
                    dsimp [Q, curveAt, curveOf]
                    rw [MvPolynomial.eval_toMvPolynomial]
              _ = (B (point, R.lineDirection)).eval 0 := hlc'.symm
          · have hsum :
                ∑ q : Fin 2, (if q = 0 then 1 else -1) *
                  MvPolynomial.eval
                    (fun _ : Fin 1 => scalar (.inl (almssConditionFiveBatchNode (m := m) c q)))
                    (Q R.batch R.anchorPoint) = 0 := by
              have hcurveSum :=
                almssVerifierData_conditionFive_curve_sum_eq_zero enum levelTag blockTag Eorig Eaux
                  hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
                  scalar hcard L R X (by simpa [V] using haccept) c
              simpa [Q, curveOf, curveAt, curve, almssVerifierBatchCurve,
                almssForcedScalar_apply] using hcurveSum
            have hnode : ∃ n : AlmssBatchNode.{u} p h m,
                MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
                    (Q R.batch R.anchorPoint) ≠
                  MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun j => (blockTag j : K)) (fun j => (enum j : K))
                      nodesTwo nodesFirst nodesRestrict R.batch n) P := by
              by_contra hno
              have hall : ∀ q : Fin 2,
                  MvPolynomial.eval
                      (fun _ : Fin 1 => scalar (.inl (almssConditionFiveBatchNode (m := m) c q)))
                      (Q R.batch R.anchorPoint) =
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch
                          (almssConditionFiveBatchNode (m := m) c q)) P := by
                intro q
                apply not_ne_iff.mp
                intro hq'
                exact hno ⟨almssConditionFiveBatchNode (m := m) c q, hq'⟩
              have hsumP :
                  ∑ q : Fin 2, (if q = 0 then 1 else -1) *
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch
                          (almssConditionFiveBatchNode (m := m) c q)) P = 0 := by
                calc
                  (∑ q : Fin 2, (if q = 0 then 1 else -1) *
                      MvPolynomial.eval
                        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                          (fun j => (blockTag j : K)) (fun j => (enum j : K))
                          nodesTwo nodesFirst nodesRestrict R.batch
                            (almssConditionFiveBatchNode (m := m) c q)) P) =
                      ∑ q : Fin 2, (if q = 0 then 1 else -1) *
                        MvPolynomial.eval
                          (fun _ : Fin 1 => scalar (.inl (almssConditionFiveBatchNode (m := m) c q)))
                          (Q R.batch R.anchorPoint) := by
                    apply Finset.sum_congr rfl
                    intro q hq'
                    rw [hall q]
                  _ = 0 := hsum
              exact hinput (by simpa using hsumP)
            exact hnode
    · exact Or.inl haccept
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by
    rfl
  have hplProb : Probability.eventProb plBad ≤ V.rejProb L X := by
    simpa [plBad, curveOf, B, f, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig Eaux hzero
        hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hlcProb : Probability.eventProb lcBad ≤ V.rejProb L X := by
    simpa [lcBad, curveOf, B, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig Eaux hzero hone hq
        b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hcorrProb :
      Probability.eventProb corrGood ≤
        PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    simpa [corrGood, curveOf, curveAt, Q, B, f] using
      (almssFullSampler_forcedNode_correction_eventProb_le
        (levelTag := fun j => (levelTag j : K)) (blockTag := blockTag) (enum := enum)
        (nodesTwo := nodesTwo) (nodesFirst := nodesFirst)
        (nodesRestrict := nodesRestrict) (scalar := scalar) (hcard := hcard)
        (A := f) (B := B) (P := P) (hB := hB) (hP := hP) (Q := Q) (hQ := hQ)
        (hdegree := hdegree))
  have htotal :
      Probability.eventProb inputBad ≤
        Probability.eventProb acceptBad + Probability.eventProb plBad +
          (Probability.eventProb lcBad + Probability.eventProb corrGood) := by
    have hsplit := Probability.eventProb_union3_le
      (Ω := AlmssVerifierRandomness K m)
      (Bad := inputBad) (A := acceptBad) (B := plBad)
      (C := (fun R : AlmssVerifierRandomness K m => lcBad R ∨ corrGood R)) hcover
    exact hsplit.trans (add_le_add_right (Probability.eventProb_or_le lcBad corrGood) _)
  have hbound :
      Probability.eventProb inputBad ≤
        3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    calc
      Probability.eventProb inputBad ≤
          Probability.eventProb acceptBad + Probability.eventProb plBad +
            (Probability.eventProb lcBad + Probability.eventProb corrGood) := htotal
      _ ≤
          3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
        rw [haccProb]
        linarith [hplProb, hlcProb, hcorrProb]
  change Probability.eventProb inputBad ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  exact hbound

/-- The accepted condition-(6) row gives the complete-grid interpolation sum of decoded curve
values at the corrected `h+1` sampled nodes. -/
theorem almssVerifierData_conditionSix_curve_sum_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (c : Fin (m + 1)) :
    let hEq : h - 1 + 2 = h + 1 := by omega
    let alpha : Fin (h - 1 + 2) ↪ K :=
      ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x), by
        exact (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
          (Fin.cast_injective hEq)⟩
    ∑ x : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient alpha x *
        (almssDecodedCurveOracle b X
          (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            R.batch scalar R.anchorPoint)).eval
          (almssForcedScalar scalar
            (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) = 0 := by

  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  let hEq : h - 1 + 2 = h + 1 := by omega
  let alpha : Fin (h - 1 + 2) ↪ K :=
    ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x), by
      exact (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
        (Fin.cast_injective hEq)⟩
  let curve := almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R.batch scalar R.anchorPoint
  have hrow :
      ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
        almssProofRow (almssConditionSixProofRow alpha
          (fun q => almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq q)))) a t * value a t = 0 := by
    simpa [V, value, alpha] using
      (almssVerifierData_accepts_conditionSix_field enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
        scalar hcard L R X haccept c)
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict R scalar
  have hA : A.2.2.2 = curve := by
    dsimp [A, curve, almssVerifierQueryAddresses, almssVerifierBatchCurve]
    rfl
  have hcoef :
      ∀ t : Fin (ellPP h m),
        almssAnswerDecode b
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr curve))))) t =
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
    intro t
    have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X (⟨2, by decide⟩ : Fin 3) t
    dsimp [V, A, value] at ht
    simpa [almssThreeProofQueries, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, curve, hA] using ht.symm
  have hcurve : ∀ x : Fin (h - 1 + 2),
      (almssDecodedCurveOracle b X curve).eval
          (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) =
        ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) ^ (t : ℕ) := by
    intro x
    have hx := almssDecodedCurveOracle_eval b X curve
      (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x)))
    rw [hx]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hcoef t]
  rw [almssProofRow_sum] at hrow
  simp [almssConditionSixProofRow, almssCurveCombinationProofRow] at hrow
  have hsum :
      ∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha x *
          (almssDecodedCurveOracle b X curve).eval
            (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) = 0 := by
    calc
      (∑ x : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient alpha x *
            (almssDecodedCurveOracle b X curve).eval
              (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x)))) =
          ∑ x : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient alpha x *
              (∑ t : Fin (ellPP h m),
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                  (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) ^ (t : ℕ)) := by
        apply Finset.sum_congr rfl
        intro x hj
        rw [hcurve x]
      _ = ∑ t : Fin (ellPP h m),
          (∑ x : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient alpha x *
              (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) ^ (t : ℕ)) *
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
        calc
          (∑ x : Fin (h - 1 + 2),
              PCP.ABSSW.weightedBarycentricCoefficient alpha x *
                ∑ t : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) ^ (t : ℕ)) =
              ∑ x : Fin (h - 1 + 2), ∑ t : Fin (ellPP h m),
                PCP.ABSSW.weightedBarycentricCoefficient alpha x *
                  (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) ^ (t : ℕ)) := by
            apply Finset.sum_congr rfl
            intro x hj
            rw [Finset.mul_sum]
          _ = ∑ t : Fin (ellPP h m), ∑ x : Fin (h - 1 + 2),
                PCP.ABSSW.weightedBarycentricCoefficient alpha x *
                  (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
                    (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) ^ (t : ℕ)) := by
            rw [Finset.sum_comm]
          _ = ∑ t : Fin (ellPP h m),
                (∑ x : Fin (h - 1 + 2),
                  PCP.ABSSW.weightedBarycentricCoefficient alpha x *
                    (almssForcedScalar scalar (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) ^ (t : ℕ)) *
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x hj
            ring
      _ = 0 := by
        simpa [alpha, almssForcedScalar_apply] using hrow
  simpa [alpha, curve] using hsum

/-- The accepted condition-(6) complete-grid row on the regular tape gives the same corrected
weighted decoded-curve sum, including the cast to all `h+1` sampled nodes. -/
theorem almssRegularSupportedVerifierData_conditionSix_curve_sum_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X)
    (c : Fin (m + 1)) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let hEq : h - 1 + 2 = h + 1 := by omega
    let alpha : Fin (h - 1 + 2) ↪ K :=
      ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x), by
        exact (almssAffineScalar_injective R.batch.1 nodesRestrict hnodesRestrict).comp
          (Fin.cast_injective hEq)⟩
    ∑ x : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient alpha x *
        (almssDecodedCurveOracle b Xold
          (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            R.batch.1 scalar R.anchorPoint)).eval
          (almssForcedScalar scalar
            (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) = 0 := by
  classical
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    hfresh L R X
  have hold : Vold.accepts L Rold Xold := by
    unfold LinearInnerVerifierData.accepts at haccept ⊢
    have hcond : Vold.cond L Rold = Vreg.cond L R := by rfl
    rw [hcond]
    rw [hview]
    simpa [Vreg] using haccept
  have hsum := almssVerifierData_conditionSix_curve_sum_eq_zero enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L Rold Xold hold c
  simpa [Rold, Xold, almssVerifierRandomnessOfRegular] using hsum

/-- The condition-(6) interpolation violation is bounded by the concrete verifier rejection and
the three consistency/correction errors. -/
theorem almssVerifierData_conditionSix_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (c : Fin (m + 1))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let hEq : h - 1 + 2 = h + 1 := by omega
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
          ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x),
            (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
              (Fin.cast_injective hEq)⟩ x *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) ≠ 0) ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by

  classical
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let hEq : h - 1 + 2 = h + 1 := by omega
  change Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
          ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x),
            (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
              (Fin.cast_injective hEq)⟩ x *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) ≠ 0) ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b X
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b X
  let curveAt : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) → AlmssCurve K h m :=
    fun r a =>
      almssAnchoredBatchCurve
        (fun j => (levelTag j : K))
        (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict r scalar a
  let Q : AlmssBatchRandomness K m → (Fin (mPrime m + 1) → K) →
      MvPolynomial (Fin 1) K :=
    fun r a => Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b X (curveAt r a))
  let curveOf : AlmssVerifierRandomness K m → AlmssCurve K h m :=
    fun R => curveAt R.batch R.anchorPoint
  let inputBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      (∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
          ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x),
            (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
              (Fin.cast_injective hEq)⟩ x *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) ≠ 0
  let acceptBad : AlmssVerifierRandomness K m → Prop :=
    fun R => ¬ V.accepts L R X
  let plBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
        f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
  let lcBad : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval 0 ≠
        (almssDecodedCurveOracle b X curve).eval R.curveParameter
  let corrGood : AlmssVerifierRandomness K m → Prop :=
    fun R =>
      let curve := curveOf R
      let point := curveEval curve R.curveParameter
      (B (point, R.lineDirection)).eval (R.lineParameter : K) =
          f (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
        MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
            (Q R.batch R.anchorPoint) =
          (B (point, R.lineDirection)).eval 0 ∧
        ∃ n : AlmssBatchNode.{u} p h m,
          MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
              (Q R.batch R.anchorPoint) ≠
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch n) P
  have hB : ∀ ab, (B ab).natDegree ≤ dParam h m := by
    intro ab
    exact almssDecodedLineOracle_degree (hh := hh) b X ab
  have hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m := by
    intro r anchorPoint
    exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b X
      (curveAt r anchorPoint)
  have hdegree :
      dParam h m * (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m := by
    have hcardAnchored :
        Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
          Fintype.card (AlmssBatchNode.{u} p h m) + 1 :=
      card_almssAnchoredBatchNode (p := p) (h := h) (m := m)
    rw [hcardAnchored]
    have hmul := Nat.mul_le_mul_left (dParam h m) hcard
    simpa [ellPP, Nat.mul_comm] using hmul
  have hcover : ∀ R : AlmssVerifierRandomness K m,
      inputBad R → acceptBad R ∨ plBad R ∨ (lcBad R ∨ corrGood R) := by
    intro R hinput
    change
      (∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
          ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x),
            (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
              (Fin.cast_injective hEq)⟩ x *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) ≠ 0 at hinput
    by_cases haccept : V.accepts L R X
    · let curve := curveOf R
      let point := curveEval curve R.curveParameter
      by_cases hpl :
          (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
            f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
      · exact Or.inr (Or.inl hpl)
      · by_cases hlc :
          (B (point, R.lineDirection)).eval 0 ≠
            (almssDecodedCurveOracle b X curve).eval R.curveParameter
        · exact Or.inr (Or.inr (Or.inl hlc))
        · refine Or.inr (Or.inr (Or.inr ?_))
          refine ⟨not_ne_iff.mp hpl, ?_, ?_⟩
          · have hlc' := not_ne_iff.mp hlc
            calc
              MvPolynomial.eval (fun _ : Fin 1 => R.curveParameter)
                  (Q R.batch R.anchorPoint) =
                  (almssDecodedCurveOracle b X curve).eval R.curveParameter := by
                    dsimp [Q, curveAt, curveOf]
                    rw [MvPolynomial.eval_toMvPolynomial]
              _ = (B (point, R.lineDirection)).eval 0 := hlc'.symm
          · let alpha : Fin (h - 1 + 2) ↪ K :=
              ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x),
                (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
                  (Fin.cast_injective hEq)⟩
            have hsum :
                ∑ x : Fin (h - 1 + 2),
                  PCP.ABSSW.weightedBarycentricCoefficient alpha x *
                    MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))))
                      (Q R.batch R.anchorPoint) = 0 := by
              have hcurveSum :=
                almssVerifierData_conditionSix_curve_sum_eq_zero enum levelTag blockTag Eorig Eaux
                  hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
                  scalar hcard L R X (by simpa [V] using haccept)
                  c
              simpa [Q, curveOf, curveAt, curve, alpha, almssForcedScalar_apply,
                almssVerifierBatchCurve] using hcurveSum
            have hnode : ∃ n : AlmssBatchNode.{u} p h m,
                MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n))
                    (Q R.batch R.anchorPoint) ≠
                  MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun j => (blockTag j : K)) (fun j => (enum j : K))
                      nodesTwo nodesFirst nodesRestrict R.batch n) P := by
              by_contra hno
              have hall : ∀ x : Fin (h - 1 + 2),
                  MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))))
                      (Q R.batch R.anchorPoint) =
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P := by
                intro x
                apply not_ne_iff.mp
                intro hj
                exact hno ⟨almssConditionSixBatchNode (m := m) c (Fin.cast hEq x), hj⟩
              have hsumP :
                  ∑ x : Fin (h - 1 + 2),
                    PCP.ABSSW.weightedBarycentricCoefficient alpha x *
                      MvPolynomial.eval
                        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                          (fun j => (blockTag j : K)) (fun j => (enum j : K))
                          nodesTwo nodesFirst nodesRestrict R.batch (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P = 0 := by
                calc
                  (∑ x : Fin (h - 1 + 2),
                      PCP.ABSSW.weightedBarycentricCoefficient alpha x *
                        MvPolynomial.eval
                          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                            (fun j => (blockTag j : K)) (fun j => (enum j : K))
                            nodesTwo nodesFirst nodesRestrict R.batch (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) =
                      ∑ x : Fin (h - 1 + 2),
                        PCP.ABSSW.weightedBarycentricCoefficient alpha x *
                          MvPolynomial.eval
                            (fun _ : Fin 1 => scalar (.inl (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))))
                            (Q R.batch R.anchorPoint) := by
                    apply Finset.sum_congr rfl
                    intro x hj
                    rw [hall x]
                  _ = 0 := by
                    simpa [Q, curveOf, curveAt, curve, alpha,
                      almssForcedScalar_apply] using hsum
              exact hinput (by simpa [alpha] using hsumP)
            exact hnode
    · exact Or.inl haccept
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by
    rfl
  have hplProb : Probability.eventProb plBad ≤ V.rejProb L X := by
    simpa [plBad, curveOf, B, f, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig Eaux hzero
        hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hlcProb : Probability.eventProb lcBad ≤ V.rejProb L X := by
    simpa [lcBad, curveOf, B, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses, almssLineThrough] using
      (almssVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig Eaux hzero hone hq
        b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X)
  have hcorrProb :
      Probability.eventProb corrGood ≤
        PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    simpa [corrGood, curveOf, curveAt, Q, B, f] using
      (almssFullSampler_forcedNode_correction_eventProb_le
        (levelTag := fun j => (levelTag j : K)) (blockTag := blockTag) (enum := enum)
        (nodesTwo := nodesTwo) (nodesFirst := nodesFirst)
        (nodesRestrict := nodesRestrict) (scalar := scalar) (hcard := hcard)
        (A := f) (B := B) (P := P) (hB := hB) (hP := hP) (Q := Q) (hQ := hQ)
        (hdegree := hdegree))
  have htotal :
      Probability.eventProb inputBad ≤
        Probability.eventProb acceptBad + Probability.eventProb plBad +
          (Probability.eventProb lcBad + Probability.eventProb corrGood) := by
    have hsplit := Probability.eventProb_union3_le
      (Ω := AlmssVerifierRandomness K m)
      (Bad := inputBad) (A := acceptBad) (B := plBad)
      (C := (fun R : AlmssVerifierRandomness K m => lcBad R ∨ corrGood R)) hcover
    exact hsplit.trans (add_le_add_right (Probability.eventProb_or_le lcBad corrGood) _)
  have hbound :
      Probability.eventProb inputBad ≤
        3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
    calc
      Probability.eventProb inputBad ≤
          Probability.eventProb acceptBad + Probability.eventProb plBad +
            (Probability.eventProb lcBad + Probability.eventProb corrGood) := htotal
      _ ≤
          3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
        rw [haccProb]
        linarith [hplProb, hlcProb, hcorrProb]
  change Probability.eventProb inputBad ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b X)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)
  exact hbound

/-- The decoded point/line consistency estimate transfers to the finite curve carrier.  The
query addresses generated by the totalized verifier are kept, while the supported proof table is
read through the explicit lift. -/
theorem almssSupportedVerifierData_decodedLine_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict R scalar
      (almssDecodedLineOracle (hh := hh) b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X)
        A.2.2.1).eval (R.lineParameter : K) ≠
        almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X)
          A.2.1) ≤
      (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X := by
  classical
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  have hOld :=
    almssVerifierData_decodedLine_rejection_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold
  have hrej :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold =
        (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict R scalar
        (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) ≠
          almssDecodedPointOracle hh b Xold A.2.1) ≤
        (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold := by
      simpa [Xold] using hOld
    _ = (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X := by
      rw [hrej]

/-- The decoded line/curve-at-zero consistency estimate transfers to the finite curve carrier. -/
theorem almssSupportedVerifierData_decodedCurve_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k)) :
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict R scalar
      (almssDecodedLineOracle (hh := hh) b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X)
        A.2.2.1).eval 0 ≠
        (almssDecodedCurveOracle b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X)
          A.2.2.2).eval R.curveParameter) ≤
      (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X := by
  classical
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  have hOld :=
    almssVerifierData_decodedCurve_rejection_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold
  have hrej :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold =
        (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict R scalar
        (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 ≠
          (almssDecodedCurveOracle b Xold A.2.2.2).eval R.curveParameter) ≤
        (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold := by
      simpa [Xold] using hOld
    _ = (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X := by
      rw [hrej]

/-- The high-rejection case of modified soundness transfers to the finite curve carrier.  The
decoded point table is read through the sampler-preserving lift, while rejection is rewritten
only after applying the unconditional ALMSS strong-form estimate for the totalized verifier. -/
theorem almssSupportedVerifierData_rejProb_gt_of_no_closePolynomial
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (hfar : ∀ g : MvPolynomial (Fin (mPrime m + 1)) K,
      g.totalDegree ≤ dParam h m →
        (1 / 50000 : ℝ) <
          PCP.ALMSS.dist
            (almssDecodedPointOracle hh b
              (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
            (fun x => MvPolynomial.eval x g)) :
    let V := almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    (1 / 1000000 : ℝ) < V.rejProb L X := by
  dsimp
  let V := almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change (1 / 1000000 : ℝ) < V.rejProb L X
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  have hOld := almssVerifierData_rejProb_gt_of_no_closePolynomial
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hfield L Xold
    (by simpa [Xold] using hfar)
  have hEq : Vold.rejProb L Xold = V.rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    (1 / 1000000 : ℝ) < Vold.rejProb L Xold := by
      simpa [Vold, Xold] using hOld
    _ = V.rejProb L X := hEq

/-- The condition-(4) nonzero-head rejection lower bound transfers to the finite curve carrier.
The lift changes only the proof-address domain; the fixed-head event and all distance losses
are preserved exactly. -/
theorem almssSupportedVerifierData_rejProb_ge_of_fixedHead_nonzero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hPne : ¬ ∀ u : Fin (mPrime m) → K,
      MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) u) P = 0) :
    let V := almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    ((1 : ℝ) - (dParam h m : ℝ) / (Fintype.card K : ℝ) -
        PCP.ALMSS.dist
          (almssDecodedPointOracle hh b
            (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) -
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) -
        (ellPP h m : ℕ) / (Fintype.card K : ℝ)) / 3 ≤
      V.rejProb L X := by
  dsimp
  let V := almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  change ((1 : ℝ) - (dParam h m : ℝ) / (Fintype.card K : ℝ) -
      PCP.ALMSS.dist
        (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) -
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) -
      (ellPP h m : ℕ) / (Fintype.card K : ℝ)) / 3 ≤
    V.rejProb L X
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  have hOld := almssVerifierData_rejProb_ge_of_fixedHead_nonzero
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
    hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold P hP hPne
  have hEq : Vold.rejProb L Xold = V.rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    ((1 : ℝ) - (dParam h m : ℝ) / (Fintype.card K : ℝ) -
        PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
          (fun x => MvPolynomial.eval x P) -
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) -
        (ellPP h m : ℕ) / (Fintype.card K : ℝ)) / 3 ≤
        Vold.rejProb L Xold := by
      simpa [Vold, Xold] using hOld
    _ = V.rejProb L X := hEq

/-- The condition-(2) barycentric estimate transfers to the finite curve carrier.  The event keeps
the complete node sum; the lift is used only to apply the estimate for the totalized verifier
and identify rejection. -/
theorem almssSupportedVerifierData_conditionTwo_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient
          (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P) ≠ 0) ≤
      3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  have hOld :=
    almssVerifierData_conditionTwo_eventProb_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold P hP
  have hrej :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold =
        (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
            (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch (.inl j)) P) ≠ 0) ≤
        3 * (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      simpa [Xold] using hOld
    _ =
        3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      rw [hrej]

/-- **Lemma 5.6, condition (2), robust supported-verifier inequality.** Failure of the exact
first-variable degree bound forces the displayed positive barycentric rejection mass, and the
condition-(2) projection bounds that very same event by verifier rejection and the three
consistency losses.  The middle event equality is definitional on all nodes and all
affine variables; no sampler law or moment condition is assumed here. -/
theorem almssSupportedVerifierData_conditionTwo_violation_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hdegree : mPrime m + 1 < P.degreeOf 0)
    (hfield : dParam h m < Fintype.card K) :
    ((Fintype.card (Fin (mPrime m + 3) ↪ K) : ℝ) /
        ((Fintype.card (Fin (mPrime m + 3) ↪ K) : ℝ) + 1)) *
      ((1 - (((dParam h m - P.degreeOf 0 : ℕ) : ℝ) /
          (Fintype.card K : ℝ))) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ))) ≤
      3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  have hlower := almssConditionTwo_violation_eventProb_ge
    nodesFirst hnodesFirst P hP hdegree hfield
  have hupper := almssSupportedVerifierData_conditionTwo_eventProb_le
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
    hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X P hP
  have hevent :
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
              (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
            MvPolynomial.eval
              (Fin.cons
                ((almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j)
                R.batch.common) P) ≠ 0) =
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
            (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch
                (Sum.inl j : AlmssBatchNode.{u} p h m)) P) ≠ 0) := by
    apply Probability.eventProb_equiv (Equiv.refl (AlmssVerifierRandomness K m))
    intro R
    rfl
  calc
    ((Fintype.card (Fin (mPrime m + 3) ↪ K) : ℝ) /
        ((Fintype.card (Fin (mPrime m + 3) ↪ K) : ℝ) + 1)) *
      ((1 - (((dParam h m - P.degreeOf 0 : ℕ) : ℝ) /
          (Fintype.card K : ℝ))) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ))) ≤
      Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
              (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
            MvPolynomial.eval
              (Fin.cons
                ((almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j)
                R.batch.common) P) ≠ 0) := hlower
    _ = Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
            (almssConditionTwoAffineEmbedding R.batch nodesFirst hnodesFirst) j *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch
                (Sum.inl j : AlmssBatchNode.{u} p h m)) P) ≠ 0) := hevent
    _ ≤ 3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := hupper

/-- **Lemma 5.6, condition (2), uniform numeric bound.** Under the field-size hypothesis
already required by the ALMSS strong theorem, failure of the first-variable degree condition
forces at least one eighth of the supported verifier's rejection-and-correction mass.  The three
halves are respectively the totalized-injection fallback factor, top-coefficient survival, and
fresh-point disagreement. -/
theorem almssSupportedVerifierData_conditionTwo_one_eighth_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hdegree : mPrime m + 1 < P.degreeOf 0)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K) :
    (1 / 8 : ℝ) ≤
      3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  let d := dParam h m
  let D := P.degreeOf 0
  let q := Fintype.card K
  let c := mPrime m + 2
  let N := Fintype.card (Fin (mPrime m + 3) ↪ K)
  have hD : D ≤ d := by
    dsimp [D, d]
    exact (MvPolynomial.degreeOf_le_totalDegree P 0).trans hP
  have hcD : c ≤ D := by
    dsimp [c, D]
    omega
  have hfield' : 100000 * (d + 1) ^ 3 ≤ q := by
    simpa [d, q] using hfield
  have hdPow : d ≤ (d + 1) ^ 3 := by
    calc
      d ≤ d + 1 := by omega
      _ ≤ (d + 1) ^ 3 := Nat.le_pow (by norm_num)
  have h2powq : 2 * (d + 1) ^ 3 ≤ q := by
    have hmul := Nat.mul_le_mul_right ((d + 1) ^ 3)
      (by norm_num : 2 ≤ 100000)
    exact hmul.trans hfield'
  have h2d : 2 * d ≤ q :=
    (Nat.mul_le_mul_left 2 hdPow).trans h2powq
  have hdpos : 0 < d := by
    simpa [d] using dParam_pos (m := m) hh
  have hdq : d < q := by omega
  have hN : 1 ≤ N := by
    dsimp [N]
    exact Fintype.card_pos_iff.mpr ⟨⟨nodesFirst, hnodesFirst⟩⟩
  have hqposNat : 0 < q := lt_of_le_of_lt (Nat.zero_le d) hdq
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hqposNat
  have hDq : D ≤ q := hD.trans (Nat.le_of_lt hdq)
  have hcq : c ≤ q := hcD.trans hDq
  have hDltq : D < q := lt_of_le_of_lt hD hdq
  have hcltq : c < q := lt_of_le_of_lt hcD hDltq
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hN
  have hfallback :
      (1 / 2 : ℝ) ≤ (N : ℝ) / ((N : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).2
    nlinarith
  have h2diff : 2 * (d - D) ≤ q :=
    (Nat.mul_le_mul_left 2 (Nat.sub_le d D)).trans h2d
  have h2diffReal : (2 : ℝ) * ((d - D : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast h2diff
  have hsurvival :
      (1 / 2 : ℝ) ≤ 1 - ((d - D : ℕ) : ℝ) / (q : ℝ) := by
    have hratio :
        ((d - D : ℕ) : ℝ) / (q : ℝ) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hqpos).2
      nlinarith
    linarith
  have h2D : 2 * D ≤ q :=
    (Nat.mul_le_mul_left 2 hD).trans h2d
  have h2DReal : (2 : ℝ) * (D : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast h2D
  have hden :
      (0 : ℝ) < ((q - c : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hcltq
  have hdisagreement :
      (1 / 2 : ℝ) ≤
        ((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ) := by
    apply (le_div_iff₀ hden).2
    rw [Nat.cast_sub hDq, Nat.cast_sub hcq]
    nlinarith
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsurvival_nonneg :
      (0 : ℝ) ≤ 1 - ((d - D : ℕ) : ℝ) / (q : ℝ) :=
    hhalf_nonneg.trans hsurvival
  have hfallback_nonneg :
      (0 : ℝ) ≤ (N : ℝ) / ((N : ℝ) + 1) :=
    hhalf_nonneg.trans hfallback
  have hinner :
      (1 / 4 : ℝ) ≤
        (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
          (((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ)) := by
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hsurvival hhalf_nonneg
      _ ≤ (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
          (((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hdisagreement hsurvival_nonneg
  have hendpoint :
      (1 / 8 : ℝ) ≤
        (N : ℝ) / ((N : ℝ) + 1) *
          ((1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
            (((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ))) := by
    calc
      (1 / 8 : ℝ) =
          (1 / 2 : ℝ) * (1 / 4 : ℝ) := by norm_num
      _ ≤ (N : ℝ) / ((N : ℝ) + 1) * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hfallback (by norm_num)
      _ ≤ (N : ℝ) / ((N : ℝ) + 1) *
          ((1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
            (((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hinner hfallback_nonneg
  have hrobust :=
    almssSupportedVerifierData_conditionTwo_violation_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X P hP hdegree
      (by simpa [d, q] using hdq)
  calc
    (1 / 8 : ℝ) ≤
        (N : ℝ) / ((N : ℝ) + 1) *
          ((1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
            (((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ))) := hendpoint
    _ ≤ 3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      simpa [N, d, D, q, c] using hrobust

/-- **Lemma 5.6, low-rejection numeric bound.**  At the strong field scale used by the
ALMSS low-degree theorem, rejection at most `1/1000000` and decoding distance at most `1/50000`
make the exact four-term condition-(2) majorant strictly smaller than `1/8`.  This is the direct
upper half of the contradiction with
`almssSupportedVerifierData_conditionTwo_one_eighth_le` in `lemma56`.

The two finite-field corrections are each bounded by `1/100`; the deliberately loose constants
keep the bound independent of the candidate polynomial. -/
theorem almssSupportedVerifierData_lowRejection_error_lt_one_eighth
    {h m q : ℕ} (hh : 0 < h)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ q)
    {r distance : ℝ}
    (hrej : r ≤ 1 / 1000000)
    (hdistance : distance ≤ 1 / 50000) :
    3 * r + distance +
        (dParam h m : ℝ) / ((q - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (q : ℝ) < 1 / 8 := by
  let d := dParam h m
  let w := wParam h m
  have hfield' : 100000 * (d + 1) ^ 3 ≤ q := by
    simpa [d] using hfield
  have hdpos : 0 < d := by
    simpa [d] using dParam_pos (m := m) hh
  have hw_le : w ≤ 2 * d := by
    dsimp [w, d, wParam, dParam, mPrime]
    nlinarith
  have hell_le : ellPP h m ≤ 2 * d ^ 2 := by
    dsimp [ellPP]
    calc
      wParam h m * dParam h m ≤ (2 * d) * d := by
        exact Nat.mul_le_mul_right d hw_le
      _ = 2 * d ^ 2 := by simp [d, pow_two, mul_assoc]
  have hd_cube : d ≤ (d + 1) ^ 3 := by
    nlinarith [sq_nonneg (d : ℝ)]
  have hd2_cube : d ^ 2 ≤ (d + 1) ^ 3 := by
    nlinarith [sq_nonneg (d : ℝ)]
  have hd_den_nat : 100 * d ≤ q - 1 := by
    omega
  have hell_den_nat : 100 * ellPP h m ≤ q := by
    omega
  have hqpos : 0 < q := by omega
  have hqm1pos : 0 < q - 1 := by omega
  have hd_den_real : (100 : ℝ) * d ≤ (q - 1 : ℕ) := by
    exact_mod_cast hd_den_nat
  have hell_den_real : (100 : ℝ) * ellPP h m ≤ q := by
    exact_mod_cast hell_den_nat
  have hdterm :
      (dParam h m : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((q - 1 : ℕ) : ℝ))]
    norm_num
    dsimp [d] at hd_den_real
    nlinarith
  have hellterm :
      (ellPP h m : ℕ) / (q : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ))]
    norm_num
    nlinarith
  calc
    3 * r + distance +
        (dParam h m : ℝ) / ((q - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (q : ℝ) ≤
        3 * (1 / 1000000 : ℝ) + 1 / 50000 + 1 / 100 + 1 / 100 := by
      linarith
    _ < 1 / 8 := by norm_num

/-- **Lemma 5.6, condition (2), low-rejection converse.**  A decoded candidate polynomial
close to a low-rejection supported proof satisfies the first-variable degree bound.  The result
has exactly the `IsPolyWithBounds` type required by `AlmssChecks.firstVarDegree`: the first
coordinate follows by contradicting the condition-(2) `1/8` lower and upper bounds, while all
other coordinate bounds follow from total degree. -/
theorem almssSupportedVerifierData_firstVarDegree_of_lowRejection
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (hrej :
      (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X ≤
        1 / 1000000)
    (hdistance :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000) :
    IsPolyWithBounds (fun x => MvPolynomial.eval x P) (dParam h m)
      (fun j => if j = 0 then mPrime m + 1 else dParam h m) := by
  have hfirst : P.degreeOf 0 ≤ mPrime m + 1 := by
    by_contra hnot
    have hdegree : mPrime m + 1 < P.degreeOf 0 := Nat.lt_of_not_ge hnot
    have hlower :=
      almssSupportedVerifierData_conditionTwo_one_eighth_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
        hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X P hP hdegree hfield
    have hupper :=
      almssSupportedVerifierData_lowRejection_error_lt_one_eighth
        (q := Fintype.card K) hh hfield hrej hdistance
    exact (not_lt_of_ge hlower) hupper
  refine ⟨P, hP, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      simpa using hfirst
    · simpa [hj] using (MvPolynomial.degreeOf_le_totalDegree P j).trans hP
  · intro z
    rfl

/-- The condition-(3) RuleStep estimate transfers to the finite curve carrier while retaining the
complete signed recurrence sum. -/
theorem almssSupportedVerifierData_conditionThree_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (i : Fin (mPrime m))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ q : Fin (h + 1),
        almssRuleStepWeights R.batch.common i q *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssRuleStepBatchNode i q)) P) ≠ 0) ≤
      3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  have hOld :=
    almssVerifierData_conditionThree_eventProb_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold i P hP
  have hrej :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold =
        (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ q : Fin (h + 1),
          almssRuleStepWeights R.batch.common i q *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch
                  (almssRuleStepBatchNode i q)) P) ≠ 0) ≤
        3 * (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      simpa [Xold] using hOld
    _ =
        3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      rw [hrej]

/-- The condition-(5) degree-zero estimate transfers to the finite curve carrier while retaining
both signed nodes. -/
theorem almssSupportedVerifierData_conditionFive_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (c : Fin (3 * m + 7))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ q : Fin 2,
        (if q = 0 then 1 else -1) *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssConditionFiveBatchNode (m := m) c q)) P) ≠ 0) ≤
      3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  have hOld :=
    almssVerifierData_conditionFive_eventProb_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold c P hP
  have hrej :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold =
        (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ q : Fin 2,
          (if q = 0 then 1 else -1) *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch
                  (almssConditionFiveBatchNode (m := m) c q)) P) ≠ 0) ≤
        3 * (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      simpa [Xold] using hOld
    _ =
        3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      rw [hrej]

/-- The condition-(6) complete-grid estimate transfers to the finite curve carrier while retaining
the cast and every interpolation weight. -/
theorem almssSupportedVerifierData_conditionSix_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (c : Fin (m + 1))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let hEq : h - 1 + 2 = h + 1 := by omega
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      (∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
          ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x),
            (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
              (Fin.cast_injective hEq)⟩ x *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch
                (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) ≠ 0) ≤
      3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let hEq : h - 1 + 2 = h + 1 := by omega
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  have hOld :=
    almssVerifierData_conditionSix_eventProb_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold c P hP
  have hrej :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold =
        (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        (∑ x : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient
            ⟨fun x => almssAffineScalar R.batch nodesRestrict (Fin.cast hEq x),
              (almssAffineScalar_injective R.batch nodesRestrict hnodesRestrict).comp
                (Fin.cast_injective hEq)⟩ x *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch
                  (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) ≠ 0) ≤
        3 * (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      simpa [hEq, Xold] using hOld
    _ =
        3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      rw [hrej]

/-- The condition-(4) fixed-head estimate transfers to the finite curve carrier.  Its event is
independent of the proof view, so only the sampler-preserving rejection equality is needed. -/
theorem almssSupportedVerifierData_fixedHead_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) R.batch.common) P ≠ 0) ≤
      3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  have hOld :=
    almssVerifierData_fixedHead_eventProb_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold P hP
  have hrej :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold =
        (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        MvPolynomial.eval
          (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) R.batch.common) P ≠ 0) ≤
        3 * (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      simpa [Xold] using hOld
    _ =
        3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      rw [hrej]

/-- The condition-(7) input disagreement estimate transfers to the finite curve carrier.  The
decoded point oracle is the generated-query oracle of the lifted totalized table; this is the
concrete sampler-preserving form used by the supported modified-soundness proof. -/
theorem almssSupportedVerifierData_conditionSeven_input_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (i : Fin p)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
      MvPolynomial.eval
        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
          (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
        (almssResponseDecode b
          ((almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
            nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L X R))
          (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) ≤
      3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
  classical
  let Xold :=
    almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X
  have hOld :=
    almssVerifierData_conditionSeven_input_eventProb_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Xold i P hP
  have hview :
      ∀ R : AlmssVerifierRandomness K m,
        (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view
            L Xold R =
          (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
            nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view
            L X R :=
    fun R =>
      almssSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L R X
  have hrej :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold =
        (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X :=
    almssSupportedVerifierData_rejProb_lift_eq enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L X
  have hevent :
      (fun R : AlmssVerifierRandomness K m =>
        MvPolynomial.eval
          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun j => (blockTag j : K)) (fun j => (enum j : K))
            nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
          (almssResponseDecode b
            ((almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
              nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view
              L X R))
            (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) =
      (fun R : AlmssVerifierRandomness K m =>
        MvPolynomial.eval
          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun j => (blockTag j : K)) (fun j => (enum j : K))
            nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
          (almssResponseDecode b
            ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
              nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view
              L Xold R))
            (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) := by
    funext R
    rw [hview R]
  calc
    Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
        MvPolynomial.eval
          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun j => (blockTag j : K)) (fun j => (enum j : K))
            nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
          (almssResponseDecode b
            ((almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
              nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view
              L X R))
            (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) =
        Probability.eventProb (fun R : AlmssVerifierRandomness K m =>
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch (almssInputBatchNode i)) P ≠
            (almssResponseDecode b
              ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
                nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view
                L Xold R))
              (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) := by
      rw [hevent]
    _ ≤
        3 * (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L Xold +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      simpa [Xold] using hOld
    _ =
        3 * (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card K : ℝ) := by
      rw [hrej]

end

end
end PCP.GoldreichSudan
