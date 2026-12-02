import PCP.SlidingScale.Conjectures
import PCP.SlidingScale.ConstantGapSource
import PCP.SlidingScale.Incidence.Resources
import PCP.SlidingScale.Incidence.BundledRepetition

/-!
# Sliding-scale resource comparisons and the constant-gap construction
-/

namespace PCP.SlidingScale

noncomputable section

open PCP

/-- `f ε ≤ C · (1/ε)`: the column's `O(1/ε)` alphabet (row 6). -/
def LinearIn1OverEps (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → f ε ≤ C * inverseErrorScale ε

/-- `f ε ≤ exp(poly(1/ε))`: the alphabet of Table 1 row 1 ([34]).

This is weaker than `PolyIn1OverEps` — that is exactly the gap between the known
construction and Conjecture 2.3, and the column's §6.2 explains why: existing composition
methods "use alphabet that — while independent of `n` — is exponentially large in `1/ε`". -/
def TableExpPolyIn1OverEps (f : ℝ → ℝ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → f ε ≤ Real.exp (C * inverseErrorScale ε ^ p)

/-- `f ε ≤ exp(1/ε)`: the alphabet of Table 1 row 3 ([34] + [21]). -/
def ExpIn1OverEps (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → f ε ≤ Real.exp (C * inverseErrorScale ε)

/-- `g n ε ≤ n^{O(log(1/ε))}`: the size of Table 1 row 2 ([4] + [37]).

The additive `C` in the exponent makes the scale meaningful near `ε = 1`, where `log(1/ε)`
tends to `0` while a construction still produces an instance of size at least `n`; the `O(·)`
of the column absorbs it. -/
def QuasiPolyIn1OverEps (g : ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε < 1 →
    g n ε ≤ (n : ℝ) ^ (C * Real.log (inverseErrorScale ε) + C)

/-- `g n ε ≤ poly(n, 1/ε)`: the size of Table 1 row 3 ([34] + [21]). -/
def PolyInNAnd1OverEps (g : ℕ → ℝ → ℝ) : Prop :=
  ∃ C p q : ℝ, 0 < C ∧ 0 ≤ p ∧ 0 ≤ q ∧ ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε < 1 →
    g n ε ≤ C * (n : ℝ) ^ p * inverseErrorScale ε ^ q

/-- `f n ≤ n^{1+o(1)}`: the size of Table 1 row 5 ([33]).

This is `AlmostLinearIn` with the `poly(1/ε)` factor removed, since row 5 has no free `ε`. -/
def AlmostLinearInN (f : ℕ → ℝ) : Prop :=
  ∃ overhead : ℕ → ℝ, SubLogOverhead overhead ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 2 ≤ n → f n ≤ C * (n : ℝ) * (2 : ℝ) ^ overhead n

/-- `f n ≤ n^{o(1)}`: the alphabet of Table 1 rows 5 and 7. -/
def SubPolyInN (f : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ (n : ℝ) ^ c

/-- `err n ≤ 2^{-c (log n)^β}` for some `β, c > 0`: the error of Table 1 rows 4 and 5.

The explicit constant `c` in the exponent makes the definition insensitive to the base of the
inner logarithm (the column writes `2^{-(log n)^β}` without fixing one, and changing base
multiplies `(log n)^β` by a constant).  `logPowerScale` is the natural-log power scale of
`PCP.Verifier.AsymptoticScale`. -/
def SubExpErrorScale (err : ℕ → ℝ) : Prop :=
  ∃ β c : ℝ, 0 < β ∧ 0 < c ∧
    ∀ n : ℕ, 2 ≤ n → err n ≤ (2 : ℝ) ^ (-(c * logPowerScale β n))

/-- `log log n`, stabilised so as to be at least `log 2 > 0` everywhere. -/
def logLogInputSize (n : ℕ) : ℝ := Real.log (max (logNatSize n) 2)

/-- `f n ≤ poly(log log n)`: the query count of Table 1 row 7 ([19]). -/
def PolyLogLog (f : ℕ → ℝ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ C * logLogInputSize n ^ p

/-- The error `1/n` of Table 1 row 7, stabilised at `n = 2` so that it always lies in `(0,1)`. -/
def inverseSizeError (n : ℕ) : ℝ := 1 / ((Nat.max n 2 : ℕ) : ℝ)

theorem inverseSizeError_pos (n : ℕ) : 0 < inverseSizeError n := by
  have h : (0 : ℝ) < ((Nat.max n 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (Nat.le_max_right n 2)
  exact div_pos one_pos h

theorem inverseSizeError_lt_one (n : ℕ) : inverseSizeError n < 1 := by
  have h2 : (2 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right n 2
  have hpos : (0 : ℝ) < ((Nat.max n 2 : ℕ) : ℝ) := by linarith
  rw [inverseSizeError, div_lt_one hpos]
  linarith

/-- `t ≤ exp t`. -/
theorem self_le_exp (t : ℝ) : t ≤ Real.exp t := by
  have := Real.add_one_le_exp t
  linarith

/-- **`C · x^p ≤ exp((C+p) · x)` for `x ≥ 1`.**

The real-analysis core of `ExpIn1OverEps.of_polyIn1OverEps`: a polynomial in `x` is dominated
by an exponential *linear* in `x`, uniformly over `x ≥ 1`. -/
theorem poly_le_exp_mul {C p x : ℝ} (hC : 0 < C) (hp : 0 ≤ p) (hx : 1 ≤ x) :
    C * x ^ p ≤ Real.exp ((C + p) * x) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hrpow : x ^ p = Real.exp (Real.log x * p) := Real.rpow_def_of_pos hx0 p
  have hlogle : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hlog : Real.log x * p ≤ x * p := mul_le_mul_of_nonneg_right hlogle hp
  have h1 : C * x ^ p ≤ C * Real.exp (x * p) := by
    rw [hrpow]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) hC.le
  have h2 : C * Real.exp (x * p) ≤ Real.exp C * Real.exp (x * p) :=
    mul_le_mul_of_nonneg_right (self_le_exp C) (Real.exp_nonneg _)
  have h4 : C + x * p ≤ (C + p) * x := by nlinarith
  calc C * x ^ p ≤ C * Real.exp (x * p) := h1
    _ ≤ Real.exp C * Real.exp (x * p) := h2
    _ = Real.exp (C + x * p) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((C + p) * x) := Real.exp_le_exp.mpr h4

/-- **`poly(1/ε) ≤ exp(poly(1/ε))`.**  Weakening a polynomial alphabet bound to row 1's. -/
theorem TableExpPolyIn1OverEps.of_polyIn1OverEps {f : ℝ → ℝ} (hf : PolyIn1OverEps f) :
    TableExpPolyIn1OverEps f := by
  obtain ⟨C, p, hC, hp, hb⟩ := hf
  exact ⟨C, p, hC, hp, fun ε hε hε1 => (hb ε hε hε1).trans (self_le_exp _)⟩

/-- **`poly(1/ε) ≤ exp(1/ε)`.**  Weakening a polynomial alphabet bound to row 3's. -/
theorem ExpIn1OverEps.of_polyIn1OverEps {f : ℝ → ℝ} (hf : PolyIn1OverEps f) :
    ExpIn1OverEps f := by
  obtain ⟨C, p, hC, hp, hb⟩ := hf
  refine ⟨C + p, by linarith, fun ε hε hε1 => ?_⟩
  exact (hb ε hε hε1).trans (poly_le_exp_mul hC hp (one_le_inverseErrorScale hε hε1))

/-- **`exp(1/ε) ≤ exp(poly(1/ε))`**: row 3's alphabet scale is a special case of row 1's. -/
theorem TableExpPolyIn1OverEps.of_expIn1OverEps {f : ℝ → ℝ} (hf : ExpIn1OverEps f) :
    TableExpPolyIn1OverEps f := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨C, 1, hC, zero_le_one, fun ε hε hε1 => ?_⟩
  simpa [Real.rpow_one] using hb ε hε hε1

/-- **`O(1/ε) ≤ poly(1/ε)`**: row 6's alphabet scale is a special case of the conjectures'. -/
theorem PolyIn1OverEps.of_linearIn1OverEps {f : ℝ → ℝ} (hf : LinearIn1OverEps f) :
    PolyIn1OverEps f := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨C, 1, hC, zero_le_one, fun ε hε hε1 => ?_⟩
  simpa [Real.rpow_one] using hb ε hε hε1

/-- The literal bounding function of a `poly(1/ε)` bound is itself `poly(1/ε)`. -/
theorem polyIn1OverEps_polyFun {C p : ℝ} (hC : 0 < C) (hp : 0 ≤ p) :
    PolyIn1OverEps fun ε => C * inverseErrorScale ε ^ p :=
  ⟨C, p, hC, hp, fun _ _ _ => le_refl _⟩

/-- A `poly(n)` bound is a `poly(n, 1/ε)` bound (with `1/ε`-exponent `0`). -/
theorem polyInNAnd1OverEps_of_polyInN {b : ℕ → ℝ} (hb : PolyInN b) :
    PolyInNAnd1OverEps fun n _ => b n := by
  obtain ⟨C, p, hC, hp, hbound⟩ := hb
  refine ⟨C, p, 0, hC, hp, le_refl 0, fun n ε hn _ _ => ?_⟩
  simpa using hbound n hn

/-- `bound n` is dominated by a function of the error alone, on the scale `scale`. -/
def ErrorScaleBound (scale : (ℝ → ℝ) → Prop) (eps : ℕ → ℝ) (bound : ℕ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, scale f ∧ ∀ n : ℕ, 2 ≤ n → 0 < eps n → eps n < 1 → bound n ≤ f (eps n)

/-- `bound n` is dominated by a function of the input size and the error, on the scale
`scale`. -/
def SizeScaleBound (scale : (ℕ → ℝ → ℝ) → Prop) (eps : ℕ → ℝ) (bound : ℕ → ℝ) : Prop :=
  ∃ g : ℕ → ℝ → ℝ, scale g ∧ ∀ n : ℕ, 2 ≤ n → 0 < eps n → eps n < 1 → bound n ≤ g n (eps n)

/-- Weakening the scale weakens the column constraint. -/
theorem ErrorScaleBound.mono_scale {scale scale' : (ℝ → ℝ) → Prop} {eps bound : ℕ → ℝ}
    (h : ErrorScaleBound scale eps bound) (hs : ∀ f, scale f → scale' f) :
    ErrorScaleBound scale' eps bound := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨f, hs f hf, hb⟩

/-- Weakening the scale weakens the column constraint. -/
theorem SizeScaleBound.mono_scale {scale scale' : (ℕ → ℝ → ℝ) → Prop} {eps bound : ℕ → ℝ}
    (h : SizeScaleBound scale eps bound) (hs : ∀ g, scale g → scale' g) :
    SizeScaleBound scale' eps bound := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, hs g hg, hb⟩

/-- A bound that already has the right scale as a function of `n` alone satisfies the column
constraint. -/
theorem SizeScaleBound.of_scale {scale : (ℕ → ℝ → ℝ) → Prop} {eps bound : ℕ → ℝ}
    (h : scale fun n _ => bound n) : SizeScaleBound scale eps bound :=
  ⟨fun n _ => bound n, h, fun _ _ _ _ => le_refl _⟩

namespace LabelCoverReduction

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ} (R : LabelCoverReduction P eps)

/-- **`deg poly(1/ε)`**: the "Comments" column of rows 1–3.

The produced graphs are bi-regular with degrees bounded by a polynomial in `1/ε`.  This is
`LabelCoverReduction.HasStructuredGraphs` (Conjecture 2.5) *without* the expander mixing
clause: the column says of the table that "in the projection games constructions in the table
the underlying graph can be made an expander (this is implicit in the constructions)", i.e.
expansion is a remark about the constructions, whereas the stated comment is the degree. -/
def HasPolyDegree : Prop :=
  ∃ degX degY : ℕ → ℕ,
    (∀ (n : ℕ) (x : P.Inst n), (R.reduce x).IsBiregular (degX n) (degY n)) ∧
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∀ n : ℕ, 2 ≤ n → 0 < eps n → eps n < 1 →
      (degX n : ℝ) ≤ C * inverseErrorScale (eps n) ^ p ∧
      (degY n : ℝ) ≤ C * inverseErrorScale (eps n) ^ p

/-- The alphabet bound as a function `ℕ → ℝ`, ready for a column predicate. -/
def alphabetScaleFun : ℕ → ℝ := fun n => (R.alphabetBound n : ℝ)

/-- The size bound as a function `ℕ → ℝ`, ready for a column predicate. -/
def sizeScaleFun : ℕ → ℝ := fun n => (R.sizeBound n : ℝ)

/-- `HasPolyAlphabet` is the `poly(1/ε)` alphabet column. -/
theorem errorScaleBound_of_hasPolyAlphabet (h : R.HasPolyAlphabet) :
    ErrorScaleBound PolyIn1OverEps eps R.alphabetScaleFun := by
  obtain ⟨C, p, hC, hp, hb⟩ := h
  exact ⟨fun ε => C * inverseErrorScale ε ^ p, polyIn1OverEps_polyFun hC hp,
    fun n hn hpos hlt => hb n hn hpos hlt⟩

/-- `HasPolySize` is the `poly(n)` size column, hence also a `poly(n, 1/ε)` size column. -/
theorem sizeScaleBound_of_hasPolySize (h : R.HasPolySize) :
    SizeScaleBound PolyInNAnd1OverEps eps R.sizeScaleFun :=
  SizeScaleBound.of_scale (polyInNAnd1OverEps_of_polyInN h)

/-- `HasAlmostLinearSize` is the `n^{1+o(1)} poly(1/ε)` size column. -/
theorem sizeScaleBound_of_hasAlmostLinearSize (h : R.HasAlmostLinearSize) :
    SizeScaleBound AlmostLinearIn eps R.sizeScaleFun :=
  SizeScaleBound.of_scale h

end LabelCoverReduction

/--
One projection (2-query) row of Table 1: a Label-Cover reduction meeting an alphabet column,
a size column and the `deg poly(1/ε)` comment column.

The `Queries` column is `2` and the `proj` comment is discharged by the *type*: a
`LabelCoverReduction` produces projection Label-Cover instances, which is exactly a 2-query
projection PCP.
-/
structure ProjectionRow (P : SizedPromiseProblem) (eps : ℕ → ℝ)
    (alphabetScale sizeScale : (ℕ → ℝ) → Prop) where
  /-- The reduction to projection Label-Cover. -/
  reduction : LabelCoverReduction P eps
  /-- The "Alphabet" column. -/
  alphabet : alphabetScale reduction.alphabetScaleFun
  /-- The "Size" column. -/
  size : sizeScale reduction.sizeScaleFun
  /-- The "Comments" column: `deg poly(1/ε)`. -/
  degree : reduction.HasPolyDegree

/-- A projection row without the `deg poly(1/ε)` comment column.

The conjectures of `PCP.SlidingScale.Conjectures` other than Conjecture 2.5 say nothing about
degrees, so they can only imply this weaker form; see
`table1_row1_core_of_projectionGamesConjectureAlmostLinear`. -/
def ProjectionRowCore (P : SizedPromiseProblem) (eps : ℕ → ℝ)
    (alphabetScale sizeScale : (ℕ → ℝ) → Prop) : Prop :=
  ∃ R : LabelCoverReduction P eps,
    alphabetScale R.alphabetScaleFun ∧ sizeScale R.sizeScaleFun

/-- Forgetting the degree column. -/
theorem ProjectionRow.toCore {P : SizedPromiseProblem} {eps : ℕ → ℝ}
    {alphabetScale sizeScale : (ℕ → ℝ) → Prop}
    (row : ProjectionRow P eps alphabetScale sizeScale) :
    ProjectionRowCore P eps alphabetScale sizeScale :=
  ⟨row.reduction, row.alphabet, row.size⟩

namespace PCPVerifierFamily

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ} (F : PCPVerifierFamily P eps)

/-- The alphabet size `|Σ| = 2^{answerBits n}`, ready for a column predicate. -/
def alphabetSize : ℕ → ℝ := fun n => (2 : ℝ) ^ F.answerBits n

/-- The "Size" column for a verifier family: the proof length is bounded, uniformly over the
instances of each size, by a function on the given scale. -/
def ProofSizeBoundedBy (scale : (ℕ → ℝ) → Prop) : Prop :=
  ∃ b : ℕ → ℝ, scale b ∧ ∀ (n : ℕ) (x : P.Inst n), 2 ≤ n → (F.proofSize x : ℝ) ≤ b n

/-- `HasPolyProofSize` is the `poly(n)` size column. -/
theorem proofSizeBoundedBy_polyInN (h : F.HasPolyProofSize) : F.ProofSizeBoundedBy PolyInN := by
  obtain ⟨C, p, hC, hp, hb⟩ := h
  exact ⟨fun n => C * (n : ℝ) ^ p, ⟨C, p, hC, hp, fun _ _ => le_refl _⟩, hb⟩

end PCPVerifierFamily

/--
A family of query-bounded PCP verifiers whose query count may depend on the input size.

`PCP.SlidingScale.PCPVerifierFamily` fixes `queryCount : ℕ`, as Conjecture 2.1 requires ("the
number of queries `q` should be a universal constant, independent of the error `ε`") and as
Table 1 rows 4 and 5 (`q = 3` and `q = 7`) allow.  It cannot express rows 6 and 7: row 7 has
`q = poly log log n`, which grows with the input, and row 6 has `q = poly(1/β)` where `β` also
fixes the error range.  This structure makes `queryCount` a function of the input size; a
witness for row 6 may use a `queryCount` that is constant in `n`.

All other fields are as in `PCPVerifierFamily`, including the explicit `@`-applications needed
because `randFintype` is a field.
-/
structure TableVariableQueryPCPFamily (P : SizedPromiseProblem) (eps : ℕ → ℝ) where
  /-- The number of queries at each input size. -/
  queryCount : ℕ → ℕ
  /-- `log₂` of the alphabet size at each input size. -/
  answerBits : ℕ → ℕ
  /-- The proof length for each instance. -/
  proofSize : ∀ {n : ℕ}, P.Inst n → ℕ
  /-- The randomness space for each instance. -/
  Rand : ∀ {n : ℕ}, P.Inst n → Type
  /-- Randomness spaces are finite. -/
  randFintype : ∀ {n : ℕ} (x : P.Inst n), Fintype (Rand x)
  /-- Randomness spaces are nonempty, so that acceptance probabilities are meaningful. -/
  randNonempty : ∀ {n : ℕ} (x : P.Inst n), Nonempty (Rand x)
  /-- The verifier for each instance. -/
  verifier : ∀ {n : ℕ} (x : P.Inst n),
    @QueryPCPVerifier Unit (proofSize x) (answerBits n) (queryCount n) (Rand x) (randFintype x)
  /-- **Completeness.**  A YES instance has a proof the verifier always accepts. -/
  completeness : ∀ {n : ℕ} (x : P.Inst n), P.Yes x →
    ∃ π : QueryProof (proofSize x) (answerBits n),
      ∀ R : Rand x,
        @QueryPCPVerifier.accepts Unit (Rand x) (proofSize x) (answerBits n) (queryCount n)
          (randFintype x) (verifier x) () π R
  /-- **Soundness.**  On a NO instance every proof is accepted with probability at most
  `eps n`. -/
  soundness : ∀ {n : ℕ} (x : P.Inst n), P.No x →
    ∀ π : QueryProof (proofSize x) (answerBits n),
      @QueryPCPVerifier.acceptanceProb Unit (Rand x) (proofSize x) (answerBits n)
        (queryCount n) (randFintype x) (verifier x) () π ≤ eps n

namespace TableVariableQueryPCPFamily

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ} (F : TableVariableQueryPCPFamily P eps)

/-- The number of random bits used on an instance, i.e. `log₂ |Rand x|`. -/
def randomBits {n : ℕ} (x : P.Inst n) : ℝ :=
  Real.log ((@Fintype.card (F.Rand x) (F.randFintype x) : ℝ)) / Real.log 2

/-- **`r = O(log n)`**: the verifier uses logarithmically many random bits. -/
def HasLogarithmicRandomness : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : P.Inst n), 2 ≤ n → F.randomBits x ≤ C * logInputSize n + C

/-- The query count as a function `ℕ → ℝ`, ready for a column predicate. -/
def queryScaleFun : ℕ → ℝ := fun n => (F.queryCount n : ℝ)

/-- The alphabet size `|Σ| = 2^{answerBits n}`, ready for a column predicate. -/
def alphabetSize : ℕ → ℝ := fun n => (2 : ℝ) ^ F.answerBits n

/-- The "Size" column: the proof length is bounded, uniformly over the instances of each size,
by a function on the given scale. -/
def ProofSizeBoundedBy (scale : (ℕ → ℝ) → Prop) : Prop :=
  ∃ b : ℕ → ℝ, scale b ∧ ∀ (n : ℕ) (x : P.Inst n), 2 ≤ n → (F.proofSize x : ℝ) ≤ b n

end TableVariableQueryPCPFamily

/--
One multi-query row of Table 1 with a **constant** query count (rows 4 and 5).

The columns are taken in the same `(ℕ → ℝ) → Prop` shape as `ProjectionRow`, so the rows are
comparable column by column.  `randomness` is not a column of Table 1; it is the standing
convention of the whole column ("the focus is on verifiers that use only `r = O(log n)` random
bits"), and every construction in the table satisfies it.
-/
structure FixedQueryRow (P : SizedPromiseProblem) (eps : ℕ → ℝ) (q : ℕ)
    (alphabetScale sizeScale : (ℕ → ℝ) → Prop) where
  /-- The verifier family. -/
  family : PCPVerifierFamily P eps
  /-- The "Queries" column. -/
  queries : family.queryCount = q
  /-- The "Alphabet" column. -/
  alphabet : alphabetScale family.alphabetSize
  /-- The "Size" column. -/
  size : family.ProofSizeBoundedBy sizeScale
  /-- `r = O(log n)`. -/
  randomness : family.HasLogarithmicRandomness

/--
One multi-query row of Table 1 whose query count depends on the parameters (rows 6 and 7).

Identical to `FixedQueryRow` except that the "Queries" column is itself a scale predicate.
-/
structure VariableQueryRow (P : SizedPromiseProblem) (eps : ℕ → ℝ)
    (queryScale alphabetScale sizeScale : (ℕ → ℝ) → Prop) where
  /-- The verifier family. -/
  family : TableVariableQueryPCPFamily P eps
  /-- The "Queries" column. -/
  queries : queryScale family.queryScaleFun
  /-- The "Alphabet" column. -/
  alphabet : alphabetScale family.alphabetSize
  /-- The "Size" column. -/
  size : family.ProofSizeBoundedBy sizeScale
  /-- `r = O(log n)`. -/
  randomness : family.HasLogarithmicRandomness

-- TODO(sliding-scale): derive `table1_row1_moshkovitzRaz` from
-- `PCP.MRTwoQuery.Theorem10LabelCoverReduction`; this needs uniform edge-count and degree bounds.
/--
**Table 1, row 1** — `2` queries, alphabet `exp(poly(1/ε))`, error `ε`, size
`n^{1+o(1)} poly(1/ε)`, comments `proj, deg poly(1/ε)`; reference **[34]**,
D. Moshkovitz and R. Raz, *Two query PCP with sub-constant error*, J. ACM 57(5), 2010.

This is Conjecture 2.3 (`ProjectionGamesConjectureAlmostLinear`) with the alphabet bound
relaxed from `poly(1/ε)` to `exp(poly(1/ε))`, plus the degree comment.  Closing that gap is
the open problem of §6.2 of the column.

**Relation to the `PCP.MRTwoQuery` formalization of [34].**  Its
`PCP.MRTwoQuery.Theorem10LabelCoverReduction` does not give even the degree-free core of this
row.  Its vertex and label types could be reindexed to `Fin`; the size is the obstruction.  Its
`size_bound` controls only `ProjectionLabelCoverMultigraph.vertexSize = |A| + |B|`, whereas
`ProjectionRowCore` measures the output through
`BundledProjectionGame.size = |A| + |B| + |Edge|`.  Bounding the edge count from regularity
requires a uniform degree bound, and Theorem 10 there gives only per-instance left and right
degrees, with no `poly(1/ε)` bound.  Deriving this row from it needs such an edge-count and
degree bound, in addition to aligning the types and values.
-/
def table1_row1_moshkovitzRaz (P : SizedPromiseProblem) : Prop :=
  ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) →
    Nonempty (ProjectionRow P eps
      (ErrorScaleBound TableExpPolyIn1OverEps eps) (SizeScaleBound AlmostLinearIn eps))

/-- **Table 1, row 1** without the `deg poly(1/ε)` comment column; see `ProjectionRowCore`. -/
def table1_row1_moshkovitzRaz_core (P : SizedPromiseProblem) : Prop :=
  ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) →
    ProjectionRowCore P eps
      (ErrorScaleBound TableExpPolyIn1OverEps eps) (SizeScaleBound AlmostLinearIn eps)

/-- Row 1 implies its degree-free form. -/
theorem table1_row1_core_of_table1_row1 {P : SizedPromiseProblem}
    (h : table1_row1_moshkovitzRaz P) : table1_row1_moshkovitzRaz_core P :=
  fun eps hpos hlt => (h eps hpos hlt).some.toCore

/--
**Conjecture 2.3 implies Table 1 row 1** (in its degree-free form).

The conjecture is strictly stronger in the alphabet column — it asks for `poly(1/ε)` where the
known construction achieves only `exp(poly(1/ε))` — and identical in the size column, so the
implication is the scale weakening `poly(1/ε) ≤ exp(poly(1/ε))`
(`TableExpPolyIn1OverEps.of_polyIn1OverEps`).

The converse fails, and the full row 1 (with the degree column) is *not* implied either:
Conjecture 2.3 says nothing about the degrees of the produced graph.
-/
theorem table1_row1_core_of_projectionGamesConjectureAlmostLinear {P : SizedPromiseProblem}
    (h : ProjectionGamesConjectureAlmostLinear P) : table1_row1_moshkovitzRaz_core P := by
  intro eps hpos hlt
  obtain ⟨R, hAlph, hSize⟩ := h eps hpos hlt
  refine ⟨R, ?_, R.sizeScaleBound_of_hasAlmostLinearSize hSize⟩
  exact (R.errorScaleBound_of_hasPolyAlphabet hAlph).mono_scale
    fun _ hf => TableExpPolyIn1OverEps.of_polyIn1OverEps hf

/--
**Table 1, row 2** — `2` queries, alphabet `poly(1/ε)`, error `ε`, size `n^{O(log(1/ε))}`,
comments `proj, deg poly(1/ε)`; references **[4]**, S. Arora, C. Lund, R. Motwani, M. Sudan and
M. Szegedy, *Proof verification and the hardness of approximation problems*, J. ACM 45(3), 1998,
combined with **[37]**, R. Raz, *A parallel repetition theorem*, SIAM J. Comput. 27, 1998.

`k`-fold parallel repetition of the ALMSS projection PCP drives the error down to `ε` with
alphabet `poly(1/ε)` at the cost of raising the size to the power `k = O(log(1/ε))`.

This row has the alphabet the Projection Games Conjecture asks for and only the size is too
large; it is the reason the column says the lowest error known for Label-Cover requires a
quasi-polynomial reduction.  No implication from Conjecture 2.2 is claimed: the conjecture
carries an `ε₀ = 1/poly(n)` floor while this row, like Conjecture 2.3, is stated for every
error function, so neither statement's quantifier prefix subsumes the other's.

**Proof for 3SAT.** The `PCP.ALMSS` component formalizes line-point testing, not the complete
[4] reduction.  The constant-gap projection game used instead is
`table1_row2_constantGapSource`, obtained from Dinur's gap amplification for 3SAT, degree
reduction and the incidence test; `table1_row2_holds` applies parallel repetition to it with
the row's resource bounds.  Because the incidence test rejects invalid local pairs and hides
the tested endpoint, the repetition step uses the theorem for arbitrary games from Rao's paper
(`Games.Game.parallelRepeat_value_theorem2`, via `incidenceRepeat_soundness`).
-/
def table1_row2_almss_raz (P : SizedPromiseProblem) : Prop :=
  ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) →
    Nonempty (ProjectionRow P eps
      (ErrorScaleBound PolyIn1OverEps eps) (SizeScaleBound QuasiPolyIn1OverEps eps))

/--
**Table 1, row 3** — `2` queries, alphabet `exp(1/ε)`, error `ε`, size `poly(n, 1/ε)`,
comments `proj, deg poly(1/ε)`; references **[34]**, Moshkovitz–Raz, combined with **[21]**,
I. Dinur and D. Steurer, *Analytical approach to parallel repetition*, STOC 2014.

The `ε₀ = 1/poly(n)` floor is stated because a size bound of `poly(n, 1/ε)` is a `poly(n)`
reduction only when `1/ε ≤ poly(n)`; this is the same quantifier prefix as Conjecture 2.2.
The condition `eps0 n < 1` for all `n` makes the range of admissible errors nonempty.

[34] is formalized in `PCP.MRTwoQuery`; the Dinur–Steurer repetition bound for games whose
edge is hidden from the players is `Games.DinurSteurer.Edge.iidRepeat_collisionValueSq_le_phi_pow`,
and its application to projection games with partial projections is
`projectionRepeat_valueAtMost_of_valueAtMost`.  What is missing for 3SAT is the [34] game in
this form, with uniform degree bounds.
-/
def table1_row3_moshkovitzRaz_dinurSteurer (P : SizedPromiseProblem) : Prop :=
  ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧ (∀ n, eps0 n < 1) ∧
    ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
      Nonempty (ProjectionRow P eps
        (ErrorScaleBound ExpIn1OverEps eps) (SizeScaleBound PolyInNAnd1OverEps eps))

/-- **Table 1, row 3** without the `deg poly(1/ε)` comment column. -/
def table1_row3_moshkovitzRaz_dinurSteurer_core (P : SizedPromiseProblem) : Prop :=
  ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧ (∀ n, eps0 n < 1) ∧
    ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
      ProjectionRowCore P eps
        (ErrorScaleBound ExpIn1OverEps eps) (SizeScaleBound PolyInNAnd1OverEps eps)

/-- Row 3 implies its degree-free form. -/
theorem table1_row3_core_of_table1_row3 {P : SizedPromiseProblem}
    (h : table1_row3_moshkovitzRaz_dinurSteurer P) :
    table1_row3_moshkovitzRaz_dinurSteurer_core P := by
  obtain ⟨eps0, heps0, hfloor, hrow⟩ := h
  exact ⟨eps0, heps0, hfloor, fun eps hpos hlt hge => (hrow eps hpos hlt hge).some.toCore⟩

/--
**Conjecture 2.2 implies Table 1 row 3** (in its degree-free form).

The conjecture is stronger in both quantitative columns: `poly(1/ε) ≤ exp(1/ε)` for the
alphabet (`ExpIn1OverEps.of_polyIn1OverEps`) and `poly(n) ≤ poly(n, 1/ε)` for the size, with
the same `ε₀ = 1/poly(n)` prefix.  As for row 1 the degree column is not implied.
-/
theorem table1_row3_core_of_projectionGamesConjecture {P : SizedPromiseProblem}
    (h : ProjectionGamesConjecture P) : table1_row3_moshkovitzRaz_dinurSteurer_core P := by
  obtain ⟨eps0, heps0, hfloor, hR⟩ := h
  refine ⟨eps0, heps0, hfloor, fun eps hpos hlt hge => ?_⟩
  obtain ⟨R, hAlph, hSize⟩ := hR eps hpos hlt hge
  refine ⟨R, ?_, R.sizeScaleBound_of_hasPolySize hSize⟩
  exact (R.errorScaleBound_of_hasPolyAlphabet hAlph).mono_scale
    fun _ hf => ExpIn1OverEps.of_polyIn1OverEps hf

/--
**Table 1, row 4** — `3` queries, alphabet `poly(n)`, error `∃β>0, 2^{-(log n)^β}`, size
`poly(n)`; references **[6]**, S. Arora and M. Sudan, *Improved low-degree testing and its
applications*, Combinatorica 23(3), 2003, and **[38]**, R. Raz and S. Safra, *A sub-constant
error-probability low-degree test and a sub-constant error-probability PCP characterization of
NP*, STOC 1997.

The error is existentially quantified, per the column's caveat that for rows whose error
column names a single small value "one can obtain constructions for every `ε` larger than that
error by … composition", at a cost in queries and size, so only the smallest error is stated.

Raz–Safra [38] is formalized in the `PCP.RazSafra` component; this row is not derived from it
here.
-/
def table1_row4_aroraSudan_razSafra (P : SizedPromiseProblem) : Prop :=
  ∃ eps : ℕ → ℝ, SubExpErrorScale eps ∧ (∀ n, 0 < eps n) ∧ (∀ n, eps n < 1) ∧
    Nonempty (FixedQueryRow P eps 3 PolyInN PolyInN)

/--
**Table 1, row 5** — `7` queries, alphabet `n^{o(1)}`, error `∃β>0, 2^{-(log n)^β}`, size
`n^{1+o(1)}`; reference **[33]**, D. Moshkovitz and R. Raz, *Sub-constant error probabilistically
checkable proof of almost-linear size*, Computational Complexity 19(3), 2010.

[33] is formalized in the `PCP.MRAlmostLinear` component; this row is not derived from it here.
-/
def table1_row5_moshkovitzRazAlmostLinear (P : SizedPromiseProblem) : Prop :=
  ∃ eps : ℕ → ℝ, SubExpErrorScale eps ∧ (∀ n, 0 < eps n) ∧ (∀ n, eps n < 1) ∧
    Nonempty (FixedQueryRow P eps 7 SubPolyInN AlmostLinearInN)

/--
**Table 1, row 6** — `poly(1/β)` queries, alphabet `O(1/ε)`, error `ε ≥ 2^{-(log n)^{1-β}}`,
size `poly(n)`; reference **[17]**, I. Dinur, E. Fischer, G. Kindler, R. Raz and S. Safra,
*PCP characterizations of NP: Toward a polynomially-small error-probability*, Computational
Complexity 20(3), 2011.

Here `β ∈ (0,1)` is a tradeoff parameter: the smaller `β` is, the lower the achievable error
`2^{-(log n)^{1-β}}` and the larger the query count `poly(1/β)`.  The query bound `C · (1/β)^p`
is chosen before the error function and does not depend on `n`.  The row is stated with
`TableVariableQueryPCPFamily`, like row 7, so that rows 6 and 7 share the structure
`VariableQueryRow` with a query column given by a scale predicate.

[17] is formalized in the `PCP.DFKRS` component; this row is not derived from it here.
-/
def table1_row6_dinurFischerKindlerRazSafra (P : SizedPromiseProblem) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 →
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) →
        (∀ n : ℕ, 2 ≤ n → (2 : ℝ) ^ (-(logPowerScale (1 - β) n)) ≤ eps n) →
          Nonempty (VariableQueryRow P eps
            (fun q => ∀ n : ℕ, 2 ≤ n → q n ≤ C * (1 / β) ^ p)
            (ErrorScaleBound LinearIn1OverEps eps) PolyInN)

/--
**Table 1, row 7** — `poly log log n` queries, alphabet `n^{o(1)}`, error `1/n`, size `poly(n)`;
reference **[19]**, I. Dinur, P. Harsha and G. Kindler, *Polynomially low error PCPs with
polyloglog n queries via modular composition*, STOC 2015.

This is the row with polynomially small error, achieved at the price of a query count that is
no longer a constant, hence `TableVariableQueryPCPFamily`.

Parts of [19] and of its predecessor [18] (Dinur–Harsha) are formalized in the `PCP.DHK` and
`PCP.DinurHarsha` components; this row is not derived from them here.
-/
def table1_row7_dinurHarshaKindler (P : SizedPromiseProblem) : Prop :=
  Nonempty (VariableQueryRow P inverseSizeError PolyLogLog SubPolyInN PolyInN)

/-- Table 1 row 2 for 3SAT: parallel repetition of the constant-gap source
`table1_row2_constantGapSource`, with all resource bounds. -/
theorem table1_row2_holds : table1_row2_almss_raz threeSATPromise := by
  classical
  obtain ⟨delta, K, p, d, hdelta, hdelta1, hK, hp, hd, hsource⟩ :=
    table1_row2_constantGapSource
  obtain ⟨C, hC, hcount⟩ := incidenceRepeat_count hdelta hdelta1
  intro eps hpos hlt
  choose t ht hdecay htbound using fun n => hcount (eps n) (hpos n) (hlt n)
  choose m G hE hm hleft hright hcomp hsound hsize using hsource
  let J := fun n (phi : SizedThreeSAT n) => incidenceRepeat (G n phi) (hE n phi) (t n)
  let a : ℕ := max 64 d
  let R : LabelCoverReduction threeSATPromise eps := {
    reduce := fun {n} phi => finiteProjectionGame (J n phi)
    completeness := by
      intro n phi hphi
      exact finiteProjectionGame_completeness _
        (incidenceRepeat_completeness _ _ (hcomp n phi hphi) _)
    soundness := by
      intro n phi hphi L
      rw [finiteProjectionGame_satFrac]
      exact (incidenceRepeat_soundness _ _ hdelta hdelta1 (hsound n phi hphi)
        (t n) _).trans (hdecay n)
    sizeBound := fun n => ⌈(K * (n : ℝ) ^ p) ^ (t n)⌉₊
    size_le := by
      intro n phi
      have hn : 2 ≤ n := by
        obtain ⟨c, _⟩ := List.exists_mem_of_ne_nil phi.1.clauses phi.1.clauses_nonempty
        have hv := c.lit1.var.isLt
        have hmpos := List.length_pos_iff.mpr phi.1.clauses_nonempty
        have hs := phi.2
        simp only [threeSATSize] at hs
        omega
      have hb := incidenceRepeat_fullSize (G n phi) (ht n)
      have hcard : Fintype.card (PCP.Dinur.ConstraintGraph.MultisetPowering.Occ (G n phi)) +
          Fintype.card (Fin (m n phi)) +
          Fintype.card (PCP.Dinur.ConstraintGraph.MultisetPowering.Dart (G n phi)) =
          m n phi + 3 * (G n phi).numEdges := by
        simp [PCP.Dinur.ConstraintGraph.MultisetPowering.Occ,
          PCP.Dinur.ConstraintGraph.MultisetPowering.Dart,
          PCP.Dinur.ConstraintGraph.MultisetPowering.occList_length]
        omega
      rw [hcard] at hb
      have hbR : ((finiteProjectionGame (J n phi)).size : ℝ) ≤
          ((m n phi + 3 * (G n phi).numEdges : ℕ) : ℝ) ^ (t n) := by
        exact_mod_cast hb
      have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
        ((m n phi + 3 * (G n phi).numEdges : ℕ) : ℝ)) (hsize n phi hn) (t n)
      exact_mod_cast (hbR.trans hpow).trans (Nat.le_ceil _)
    alphabetBound := fun n => a ^ (t n)
    leftAlphabet_le := by
      intro n phi
      change Fintype.card (Fin (t n) → Fin 8 × Fin 8) ≤ a ^ (t n)
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      exact Nat.pow_le_pow_left (le_max_left 64 d) _
    rightAlphabet_le := by
      intro n phi
      change Fintype.card (Fin (t n) → Fin 8) ≤ a ^ (t n)
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_left (by dsimp [a]; omega : 8 ≤ a) _ }
  have ha : (1 : ℝ) ≤ a := by
    exact_mod_cast (by dsimp [a]; omega : 1 ≤ a)
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le zero_lt_one ha
  have hq : 0 ≤ C * Real.log a := mul_nonneg hC.le (Real.log_nonneg ha)
  have hpoly (n : ℕ) : (a : ℝ) ^ (t n) ≤
      (a : ℝ) ^ C * (1 / eps n) ^ (C * Real.log a) :=
    row2_constant_power_bound ha (one_div_pos.mpr (hpos n)) (htbound n)
  have hA : R.HasPolyAlphabet := by
    refine ⟨(a : ℝ) ^ C, C * Real.log a, Real.rpow_pos_of_pos ha0 C, hq, ?_⟩
    intro n _ _ _
    change ((a ^ (t n) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow]
    exact hpoly n
  obtain ⟨D, hD, hDbound⟩ := row2_size_power_bound K p C hK hp hC
  refine ⟨⟨R, R.errorScaleBound_of_hasPolyAlphabet hA, ?_, ?_⟩⟩
  · refine ⟨fun n e => (n : ℝ) ^ (D * Real.log (inverseErrorScale e) + D),
      ⟨D, hD, fun _ _ _ _ _ => le_rfl⟩, ?_⟩
    intro n hn _ _
    have hinv : (1 : ℝ) ≤ 1 / eps n := by
      apply (le_div_iff₀ (hpos n)).mpr
      simp only [one_mul]
      exact (hlt n).le
    exact hDbound n (t n) (1 / eps n) hn hinv (htbound n)
  · refine ⟨fun n => 2 ^ (t n), fun n => d ^ (t n), ?_,
      (a : ℝ) ^ C, C * Real.log a, Real.rpow_pos_of_pos ha0 C, hq, ?_⟩
    · intro n phi
      exact finiteProjectionGame_regular (J n phi)
        (incidenceRepeat_leftRegular _ _ _) (incidenceRepeat_rightRegular _ _ (hright n phi) _)
    · intro n _ _ _
      constructor
      · apply le_trans _ (hpoly n)
        exact_mod_cast Nat.pow_le_pow_left (by dsimp [a]; omega : 2 ≤ a) (t n)
      · apply le_trans _ (hpoly n)
        exact_mod_cast Nat.pow_le_pow_left (le_max_right 64 d) (t n)

end

end PCP.SlidingScale
