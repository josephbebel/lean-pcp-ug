import PCP.Verifier.AsymptoticScale
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sliding Scale Conjectures: parameter scales and size-aware reductions

This module supplies the two pieces of vocabulary in which the statements of Moshkovitz,
*Sliding Scale Conjectures in PCP* (2019) are phrased and which the rest of the library does
not already provide.

## Parameter scales

The column's conjectures constrain three quantities simultaneously:

* the **alphabet size**, which must be `poly(1/ε)`;
* the **instance size**, which must be `poly(n)` (Conjecture 2.2) or `n^{1+o(1)} poly(1/ε)`
  (Conjecture 2.3);
* the **error** `ε`, which slides down to `ε₀ = 1/poly(n)`.

`PolyIn1OverEps`, `PolyInN` and `AlmostLinearIn` name these three scales.  They follow the
convention of `PCP.MRTwoQuery.PolynomialListBoundWitness` and
`PCP.MRTwoQuery.Theorem10LabelCoverReduction.overhead_sublog`: a polynomial bound is
`∃ C p, 0 < C ∧ 0 ≤ p ∧ … ≤ C * x ^ p` with a real exponent, and `o(log n)` is spelled out
with explicit quantifiers.

## Size-aware gap reductions

`UniqueGames.DKKMS.GapReduces` records a gap-preserving many-one reduction between two promise
problems and is the way this library writes down a hardness conjecture.  It says nothing about
*sizes*, which is fine for the Unique Games Conjecture but not here: Conjectures 2.2 and 2.3
differ only in the size of the produced instance, and the point of Table 1 is its size column.
`SizedGapReduction` is therefore `GapReduces` together with size functions on both sides and a
bound relating them.

As for `UniqueGames.DKKMS.GapReduces`, the polynomial-time clause of the informal notion of
"NP-hard" is not expressed: these statements use no computational model.  What is written down
is the mathematical skeleton: a gap-preserving reduction from an abstract source promise problem
(the role NP plays in the column) whose output is bounded in size.  The module docstring of
`PCP.SlidingScale.Conjectures` discusses the consequences of that choice.
-/

namespace PCP.SlidingScale

noncomputable section

open scoped Real

/-! ## Polynomial and almost-linear scales -/

/-- `f` is bounded by a polynomial in `1 / ε` on the meaningful range `0 < ε < 1`.

This is the column's "alphabet of size `poly(1/ε)`" and "degree `poly(1/ε)`". -/
def PolyIn1OverEps (f : ℝ → ℝ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → f ε ≤ C * (PCP.inverseErrorScale ε) ^ p

/-- `g` is bounded by a polynomial in the input size `n`.

This is the column's "size `poly(n)`" and "`ε₀ = 1/poly(n)`" (the latter through
`PolyLowerBoundInN`). -/
def PolyInN (g : ℕ → ℝ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∀ n : ℕ, 2 ≤ n → g n ≤ C * (n : ℝ) ^ p

/-- `ε₀` is at least inverse-polynomial in `n`: the floor the error is allowed to slide to.

Conjecture 2.1's `ε₀ = ε₀(n) = 1/poly(n)` is `PolyLowerBoundInN ε₀`. -/
def PolyLowerBoundInN (ε₀ : ℕ → ℝ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∀ n : ℕ, 2 ≤ n → 1 / (C * (n : ℝ) ^ p) ≤ ε₀ n

/-- `ε₀` is inverse-polynomial in `n`: bounded both below and above by inverse polynomials
of the same degree.

This is what the column's `ε₀ = ε₀(n) = 1/poly(n)` says, and both halves matter.  The lower
bound is the unavoidable floor: the error of a verifier using `r = O(log n)` random bits
cannot go below `2^{-r} = 1/poly(n)` (see `PCP.SlidingScale.ParameterBounds`).  The upper
bound is where the strength of the conjectures lies: it forces `ε₀` to be small, so that
"for any `ε ≥ ε₀`" reaches all the way down to polynomially small error.  Without it,
`ε₀ = 1/2` would qualify and the conjectures would assert only constant-error hardness.

`PolyLowerBoundInN` records the lower half alone; it is the weaker predicate, and
`InversePolyInN.toPolyLowerBoundInN` extracts it. -/
def InversePolyInN (eps0 : ℕ → ℝ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ n : ℕ, 2 ≤ n →
    1 / (C * (n : ℝ) ^ p) ≤ eps0 n ∧ eps0 n ≤ C / (n : ℝ) ^ p

theorem InversePolyInN.toPolyLowerBoundInN {eps0 : ℕ → ℝ} (h : InversePolyInN eps0) :
    PolyLowerBoundInN eps0 := by
  obtain ⟨C, p, hC, hp, hbound⟩ := h
  exact ⟨C, p, hC, hp.le, fun n hn => (hbound n hn).1⟩

/-- The upper half of `InversePolyInN`: `ε₀` really does tend to zero polynomially fast. -/
theorem InversePolyInN.le_of_two_le {eps0 : ℕ → ℝ} (h : InversePolyInN eps0) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ n : ℕ, 2 ≤ n → eps0 n ≤ C / (n : ℝ) ^ p := by
  obtain ⟨C, p, hC, hp, hbound⟩ := h
  exact ⟨C, p, hC, hp, fun n hn => (hbound n hn).2⟩

/-- `ε₀(n) = 1/n` is inverse-polynomial. -/
theorem inversePolyInN_one_div_natCast : InversePolyInN (fun n : ℕ => 1 / (n : ℝ)) := by
  refine ⟨1, 1, one_pos, one_pos, fun n _ => ?_⟩
  simp [Real.rpow_one]

/-- `ε₀(n) = 1/(n + a)` is inverse-polynomial for any constant `a ≥ 0`. -/
theorem inversePolyInN_one_div_add_const {a : ℝ} (ha : 0 ≤ a) :
    InversePolyInN (fun n : ℕ => 1 / ((n : ℝ) + a)) := by
  refine ⟨1 + a, 1, by linarith, one_pos, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Scaling an inverse-polynomial floor by a positive constant leaves it inverse-polynomial. -/
theorem InversePolyInN.const_mul {f : ℕ → ℝ} (hf : InversePolyInN f) {c : ℝ} (hc : 0 < c) :
    InversePolyInN (fun n => c * f n) := by
  obtain ⟨C, p, hC, hp, hb⟩ := hf
  refine ⟨C / c + c * C, p, by positivity, hp, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hpow : (0 : ℝ) < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn0 p
  obtain ⟨hlow, hhigh⟩ := hb n hn
  constructor
  · have hstep : 1 / (C / c * (n : ℝ) ^ p) = c * (1 / (C * (n : ℝ) ^ p)) := by
      field_simp
    have hmono : 1 / ((C / c + c * C) * (n : ℝ) ^ p) ≤ 1 / (C / c * (n : ℝ) ^ p) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) < c * C := by positivity
      nlinarith
    refine hmono.trans ?_
    rw [hstep]
    exact mul_le_mul_of_nonneg_left hlow hc.le
  · have h1 : c * f n ≤ c * (C / (n : ℝ) ^ p) := mul_le_mul_of_nonneg_left hhigh hc.le
    refine h1.trans ?_
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ hpow hpow]
    have hcC : (0 : ℝ) < C / c := by positivity
    nlinarith

/-- A nonnegative overhead exponent that is `o(log n)`.

Together with `AlmostLinearIn` this spells the column's `n^{1+o(1)}`; the phrasing matches
`PCP.MRTwoQuery.Theorem10LabelCoverReduction.overhead_sublog`. -/
def SubLogOverhead (overhead : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ overhead n) ∧
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → overhead n ≤ c * PCP.logInputSize n

/-- `g n ε ≤ n^{1+o(1)} · poly(1/ε)`: the size bound of Conjecture 2.3. -/
def AlmostLinearIn (g : ℕ → ℝ → ℝ) : Prop :=
  ∃ overhead : ℕ → ℝ, SubLogOverhead overhead ∧
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε < 1 →
        g n ε ≤ C * (n : ℝ) * (2 : ℝ) ^ (overhead n) * (PCP.inverseErrorScale ε) ^ p

/-! ### Elementary facts about the scales

These are used in several modules of this component.  `PCP.inverseErrorScale ε` is `1 / ε`. -/

/-- `1 ≤ 1/ε` on the meaningful range `0 < ε < 1`. -/
theorem one_le_inverseErrorScale {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    1 ≤ PCP.inverseErrorScale ε := by
  rw [PCP.inverseErrorScale, le_div_iff₀ hε]
  linarith

/-- Any nonnegative power of `1/ε` is at least `1`. -/
theorem one_le_inverseErrorScale_rpow {ε p : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hp : 0 ≤ p) :
    1 ≤ (PCP.inverseErrorScale ε) ^ p :=
  Real.one_le_rpow (one_le_inverseErrorScale hε hε1) hp

/-- Any nonnegative power of an input size `n ≥ 2` is at least `1`. -/
theorem one_le_natCast_rpow {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) : 1 ≤ (n : ℝ) ^ p := by
  refine Real.one_le_rpow ?_ hp
  exact_mod_cast Nat.one_le_of_lt hn

/-! ### Elementary closure lemmas -/

theorem PolyIn1OverEps.mono {f g : ℝ → ℝ} (hf : PolyIn1OverEps f)
    (hle : ∀ ε : ℝ, 0 < ε → ε < 1 → g ε ≤ f ε) : PolyIn1OverEps g := by
  obtain ⟨C, p, hC, hp, hbound⟩ := hf
  exact ⟨C, p, hC, hp, fun ε hε hε1 => (hle ε hε hε1).trans (hbound ε hε hε1)⟩

theorem PolyInN.mono {f g : ℕ → ℝ} (hf : PolyInN f) (hle : ∀ n : ℕ, 2 ≤ n → g n ≤ f n) :
    PolyInN g := by
  obtain ⟨C, p, hC, hp, hbound⟩ := hf
  exact ⟨C, p, hC, hp, fun n hn => (hle n hn).trans (hbound n hn)⟩

/-- The sum of two `PolyInN` functions is `PolyInN`: both summands are dominated by the
larger of their two exponents (`x ^ p` is monotone in `p` for a real base `≥ 1`), so the sum
is bounded by `(Cf + Cg) * n ^ (max pf pg)`. -/
theorem PolyInN.add {f g : ℕ → ℝ} (hf : PolyInN f) (hg : PolyInN g) :
    PolyInN (fun n => f n + g n) := by
  obtain ⟨Cf, pf, hCf, hpf, hboundf⟩ := hf
  obtain ⟨Cg, pg, hCg, hpg, hboundg⟩ := hg
  refine ⟨Cf + Cg, max pf pg, by positivity, le_max_of_le_left hpf, ?_⟩
  intro n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hf' : (n : ℝ) ^ pf ≤ (n : ℝ) ^ (max pf pg) :=
    Real.rpow_le_rpow_of_exponent_le h1 (le_max_left pf pg)
  have hg' : (n : ℝ) ^ pg ≤ (n : ℝ) ^ (max pf pg) :=
    Real.rpow_le_rpow_of_exponent_le h1 (le_max_right pf pg)
  nlinarith [hboundf n hn, hboundg n hn, mul_le_mul_of_nonneg_left hf' hCf.le,
    mul_le_mul_of_nonneg_left hg' hCg.le]

/-- Scaling a `PolyInN` function by a nonnegative constant leaves it `PolyInN`: the case
`c = 0` is degenerate (the target function is `0`, bounded by `1 * n ^ 0`), and
otherwise the witness constant scales to `c * C`. -/
theorem PolyInN.const_mul {f : ℕ → ℝ} (hf : PolyInN f) {c : ℝ} (hc : 0 ≤ c) :
    PolyInN (fun n => c * f n) := by
  obtain ⟨C, p, hC, hp, hbound⟩ := hf
  rcases hc.eq_or_lt with hc0 | hc0
  · exact ⟨1, 0, one_pos, le_refl 0, fun n _ => by simp [← hc0]⟩
  · exact ⟨c * C, p, by positivity, hp, fun n hn =>
      by nlinarith [hbound n hn, mul_le_mul_of_nonneg_left (hbound n hn) hc]⟩

theorem AlmostLinearIn.mono {f g : ℕ → ℝ → ℝ} (hf : AlmostLinearIn f)
    (hle : ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε < 1 → g n ε ≤ f n ε) : AlmostLinearIn g := by
  obtain ⟨overhead, hover, C, p, hC, hp, hbound⟩ := hf
  exact ⟨overhead, hover, C, p, hC, hp,
    fun n ε hn hε hε1 => (hle n ε hn hε hε1).trans (hbound n ε hn hε hε1)⟩

/-- A constant function is polynomially bounded in `1/ε`. -/
theorem polyIn1OverEps_const {c : ℝ} (hc : 0 < c) : PolyIn1OverEps (fun _ => c) := by
  refine ⟨c, 0, hc, le_refl 0, fun ε _ _ => ?_⟩
  simp

/-- A constant function is polynomially bounded in `n`. -/
theorem polyInN_const {c : ℝ} (hc : 0 < c) : PolyInN (fun _ => c) := by
  refine ⟨c, 0, hc, le_refl 0, fun n _ => ?_⟩
  simp

/-! ## Size-aware gap-preserving reductions -/

/--
A gap-preserving many-one reduction that additionally controls the **size** of its output.

`srcSize` and `tgtSize` measure the two instance types; `bound` is the permitted growth.
Dropping the size data recovers `UniqueGames.DKKMS.GapReduces` (see `toGapReduces`).

The polynomial-time clause of "NP-hard" is not expressed; see the module docstring.
-/
structure SizedGapReduction {S T : Type*} (srcSize : S → ℕ) (tgtSize : T → ℕ)
    (srcYes srcNo : S → Prop) (tgtYes tgtNo : T → Prop) (bound : ℕ → ℕ) where
  /-- The reduction map. -/
  reduce : S → T
  /-- The output instance is not much bigger than the input. -/
  size_le : ∀ s : S, tgtSize (reduce s) ≤ bound (srcSize s)
  /-- YES instances map to YES instances. -/
  completeness : ∀ s : S, srcYes s → tgtYes (reduce s)
  /-- NO instances map to NO instances. -/
  soundness : ∀ s : S, srcNo s → tgtNo (reduce s)

namespace SizedGapReduction

variable {S T W : Type*}
variable {srcSize : S → ℕ} {tgtSize : T → ℕ} {wSize : W → ℕ}
variable {srcYes srcNo : S → Prop} {tgtYes tgtNo : T → Prop} {wYes wNo : W → Prop}
variable {bound bound' : ℕ → ℕ}

/-- Forgetting the size bound gives an ordinary gap-preserving reduction. -/
theorem toGapReduces (R : SizedGapReduction srcSize tgtSize srcYes srcNo tgtYes tgtNo bound) :
    ∃ f : S → T, (∀ s, srcYes s → tgtYes (f s)) ∧ (∀ s, srcNo s → tgtNo (f s)) :=
  ⟨R.reduce, R.completeness, R.soundness⟩

/-- Weakening the size bound. -/
def mono (R : SizedGapReduction srcSize tgtSize srcYes srcNo tgtYes tgtNo bound)
    (hb : ∀ m : ℕ, bound m ≤ bound' m) :
    SizedGapReduction srcSize tgtSize srcYes srcNo tgtYes tgtNo bound' where
  reduce := R.reduce
  size_le := fun s => (R.size_le s).trans (hb _)
  completeness := R.completeness
  soundness := R.soundness

/-- Composition of size-aware reductions: the size bounds compose, provided the outer bound
is monotone (as every size bound arising in practice is). -/
def comp (R₁ : SizedGapReduction srcSize tgtSize srcYes srcNo tgtYes tgtNo bound)
    (R₂ : SizedGapReduction tgtSize wSize tgtYes tgtNo wYes wNo bound')
    (hmono : Monotone bound') :
    SizedGapReduction srcSize wSize srcYes srcNo wYes wNo (bound' ∘ bound) where
  reduce := R₂.reduce ∘ R₁.reduce
  size_le := fun s => (R₂.size_le _).trans (hmono (R₁.size_le s))
  completeness := fun s hs => R₂.completeness _ (R₁.completeness s hs)
  soundness := fun s hs => R₂.soundness _ (R₁.soundness s hs)

/-- Strengthening the source promise and weakening the target promise. -/
def weaken (R : SizedGapReduction srcSize tgtSize srcYes srcNo tgtYes tgtNo bound)
    {srcYes' srcNo' : S → Prop} {tgtYes' tgtNo' : T → Prop}
    (hy : ∀ s, srcYes' s → srcYes s) (hn : ∀ s, srcNo' s → srcNo s)
    (hy' : ∀ t, tgtYes t → tgtYes' t) (hn' : ∀ t, tgtNo t → tgtNo' t) :
    SizedGapReduction srcSize tgtSize srcYes' srcNo' tgtYes' tgtNo' bound where
  reduce := R.reduce
  size_le := R.size_le
  completeness := fun s hs => hy' _ (R.completeness s (hy s hs))
  soundness := fun s hs => hn' _ (R.soundness s (hn s hs))

end SizedGapReduction

/-- The identity reduction, with the identity size bound. -/
def SizedGapReduction.id {S : Type*} (size : S → ℕ) (yes no : S → Prop) :
    SizedGapReduction size size yes no yes no _root_.id where
  reduce := _root_.id
  size_le := fun _ => le_refl _
  completeness := fun _ h => h
  soundness := fun _ h => h

end

end PCP.SlidingScale
