import PCP.SlidingScale.Bundled
import PCP.Verifier.Query
import PCP.Verifier.ThreeSAT

/-!
# The Sliding Scale Conjectures

This module writes down Conjectures 2.1–2.5 of Moshkovitz, *Sliding Scale Conjectures in PCP*
(2019).

## What is and is not captured

Every one of these conjectures is of the form "it is NP-hard to distinguish …".  As for
`UniqueGames.DKKMS.GapReduces`, this library has no computational model (no notion of a
polynomial-time computable function), so NP-hardness itself is not expressible here.  What is
expressible, and what is written down below, is the mathematical skeleton: a gap-preserving
reduction from an abstract source promise problem (the role NP plays in the column) to the
target, together with explicit bounds on the size and the alphabet of the output.  Those bounds
are essential: Conjectures 2.2 and 2.3 differ only in the size bound, and the content of
Table 1 lies in the size and alphabet columns.  This is why the statements use
`PCP.SlidingScale.SizedGapReduction` (from `PCP.SlidingScale.Basic`) and the size-bounded
reductions below rather than plain `UniqueGames.DKKMS.GapReduces`.

The source promise problem is a `SizedPromiseProblem`: a family of instance types indexed by
input size, with YES and NO predicates.  `threeSATPromise` instantiates it with
`PCP.SizedThreeSAT n`, the type of 3SAT formulas of size `n`.

## Open conjectures and proved implications

Conjectures 2.1–2.5 are open; they are recorded as `Prop`s only and are neither proved nor
assumed here.  The file proves the elementary relations between them that the column asserts
in passing:

* `projectionGamesConjecture_of_structured`: Conjecture 2.5 implies Conjecture 2.2 (forget
  the structure);
* `LinearLabelCoverReduction.forgetLinearity`: a reduction to linear Label-Cover is a
  reduction to Label-Cover with the same soundness, but its completeness is `1 - δ`, not `1`,
  so Conjecture 2.4 does not yield Conjecture 2.2 this way.

The remaining implication the column asserts, that the Projection Games Conjecture implies
the Sliding Scale Conjecture because a projection PCP is a 2-query PCP, is proved in
`PCP.SlidingScale.ProjectionToPCP`, where the Label-Cover-to-verifier conversion is built.
-/

namespace PCP.SlidingScale

noncomputable section

open PCP

/-! ## Source promise problems -/

/--
A promise problem whose instances are stratified by input size.

This plays the role of "an NP language `L`, on inputs `x` of size `n`" in the column.  Keeping
the size as the index (rather than as a function on a single instance type) matches
`PCP.SizedThreeSAT` and makes the "`r = O(log n)`" and "size `poly(n)`" clauses easy to state.
-/
structure SizedPromiseProblem where
  /-- The instances of each input size. -/
  Inst : ℕ → Type
  /-- The YES instances. -/
  Yes : ∀ {n : ℕ}, Inst n → Prop
  /-- The NO instances. -/
  No : ∀ {n : ℕ}, Inst n → Prop

/-- 3SAT, stratified by `PCP.threeSATSize`, as a source promise problem.

It stands in for "every NP language `L`" in the column; the choice is immaterial to the
statements, which is why they are stated for an arbitrary `SizedPromiseProblem`. -/
def threeSATPromise : SizedPromiseProblem where
  Inst := fun n => SizedThreeSAT n
  Yes := fun {_} φ => sizedThreeSATSatisfiable φ
  No := fun {_} φ => ¬ sizedThreeSATSatisfiable φ

/-! ## PCP verifier families (Conjecture 2.1) -/

/--
A family of query-bounded PCP verifiers for a sized promise problem, with error `eps n` at
input size `n`.

`queryCount` is a single natural number, independent of the input size and of the error:
this is the column's requirement that "the number of queries `q` should be a universal
constant, independent of the error `ε`".  The alphabet is `Fin (2 ^ answerBits n)`, following
`PCP.QueryPCPVerifier`.

Because `randFintype` is a field rather than an instance, the field types below use explicit
`@`-applications; the shape follows `PCP.MRTwoQuery.Theorem7LowErrorPCPFamily`.
-/
structure PCPVerifierFamily (P : SizedPromiseProblem) (eps : ℕ → ℝ) where
  /-- The universal constant number of queries. -/
  queryCount : ℕ
  /-- `log₂` of the alphabet size at each input size.  The alphabet depends only on the size
  (and, through `eps`, on the error), as the column demands. -/
  answerBits : ℕ → ℕ
  /-- The proof length for each instance. -/
  proofSize : ∀ {n : ℕ}, P.Inst n → ℕ
  /-- The randomness space for each instance.  This is per-instance rather than
  per-size: the query pattern of a verifier depends on the statement, not only on its
  length.  The bound on its size is `HasLogarithmicRandomness`. -/
  Rand : ∀ {n : ℕ}, P.Inst n → Type
  /-- Randomness spaces are finite. -/
  randFintype : ∀ {n : ℕ} (x : P.Inst n), Fintype (Rand x)
  /-- Randomness spaces are nonempty, so that acceptance probabilities are meaningful. -/
  randNonempty : ∀ {n : ℕ} (x : P.Inst n), Nonempty (Rand x)
  /-- The verifier for each instance.  The statement is baked in, so the `Stmt` parameter of
  `PCP.QueryPCPVerifier` is `Unit`. -/
  verifier : ∀ {n : ℕ} (x : P.Inst n),
    @QueryPCPVerifier Unit (proofSize x) (answerBits n) queryCount (Rand x) (randFintype x)
  /-- **Completeness.**  A YES instance has a proof the verifier always accepts. -/
  completeness : ∀ {n : ℕ} (x : P.Inst n), P.Yes x →
    ∃ π : QueryProof (proofSize x) (answerBits n),
      ∀ R : Rand x,
        @QueryPCPVerifier.accepts Unit (Rand x) (proofSize x) (answerBits n) queryCount
          (randFintype x) (verifier x) () π R
  /-- **Soundness.**  On a NO instance every proof is accepted with probability at most
  `eps n`. -/
  soundness : ∀ {n : ℕ} (x : P.Inst n), P.No x →
    ∀ π : QueryProof (proofSize x) (answerBits n),
      @QueryPCPVerifier.acceptanceProb Unit (Rand x) (proofSize x) (answerBits n)
        queryCount (randFintype x) (verifier x) () π ≤ eps n

namespace PCPVerifierFamily

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ} (F : PCPVerifierFamily P eps)

/-- The number of random bits used on an instance, i.e. `log₂ |Rand x|`. -/
def randomBits {n : ℕ} (x : P.Inst n) : ℝ :=
  Real.log ((@Fintype.card (F.Rand x) (F.randFintype x) : ℝ)) / Real.log 2

/-- **`r = O(log n)`**: the verifier uses logarithmically many random bits. -/
def HasLogarithmicRandomness : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : P.Inst n), 2 ≤ n → F.randomBits x ≤ C * logInputSize n + C

/-- **`|Σ| = poly(1/ε)`**: the alphabet is polynomially large in the inverse error. -/
def HasPolyAlphabet : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ n : ℕ, 2 ≤ n → 0 < eps n → eps n < 1 →
      (2 : ℝ) ^ (F.answerBits n) ≤ C * (inverseErrorScale (eps n)) ^ p

/-- **size `poly(n)`**: the proof is polynomially long.

The column notes that `r = O(log n)` already "implies a standard NP verifier with a `poly(n)`
sized proof by enumerating all possible settings of the random bits"; the conjunct is kept
explicit because the conjectures are about the produced instance, not only about the
verifier. -/
def HasPolyProofSize : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ (n : ℕ) (x : P.Inst n), 2 ≤ n → (F.proofSize x : ℝ) ≤ C * (n : ℝ) ^ p

/-- All three parameter constraints of Conjecture 2.1 at once. -/
def IsSlidingScaleShaped : Prop :=
  F.HasLogarithmicRandomness ∧ F.HasPolyAlphabet ∧ F.HasPolyProofSize

end PCPVerifierFamily

/--
**Conjecture 2.1 (Sliding Scale Conjecture, [11]).**

> There exists `ε₀ = ε₀(n) = 1/poly(n)`, so for any `ε ≥ ε₀`, there exists `Σ` of size
> `poly(1/ε)`, such that every NP language `L` has a PCP verifier that on input `x` of size
> `n` uses `r = O(log n)` random bits to make `q = O(1)` queries to a proof `π` over alphabet
> `Σ`, and: **Completeness** if `x ∈ L` then there exists `π` such that the verifier always
> accepts; **Soundness** if `x ∉ L` then for any `π` the probability that the verifier accepts
> is at most `ε`.

Recorded as a `Prop` only: the library proves conditional consequences, not the open
conjecture.  The condition `∀ n, eps0 n < 1` makes the range of admissible error functions
(positive, below one, at least `eps0`) nonempty at every input size, including the sizes
`n < 2` on which `InversePolyInN` says nothing.
-/
def SlidingScaleConjecture (P : SizedPromiseProblem) : Prop :=
  ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧
    (∀ n, eps0 n < 1) ∧
    ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
      ∃ F : PCPVerifierFamily P eps, F.IsSlidingScaleShaped

/-! ## Label-Cover reductions (Conjectures 2.2, 2.3, 2.5) -/

/--
A gap-preserving reduction from a sized promise problem to projection Label-Cover, with
explicit size and alphabet bounds.

This is `PCP.SlidingScale.SizedGapReduction` specialised to a Label-Cover target and stratified by
input size; the extra `alphabetBound` is what Conjectures 2.2–2.5 constrain to be
`poly(1/ε)`.
-/
structure LabelCoverReduction (P : SizedPromiseProblem) (eps : ℕ → ℝ) where
  /-- The reduction map. -/
  reduce : ∀ {n : ℕ}, P.Inst n → BundledProjectionGame
  /-- **Completeness.**  A YES instance produces a completely satisfiable game. -/
  completeness : ∀ (n : ℕ) (x : P.Inst n), P.Yes x → (reduce x).Perfect
  /-- **Soundness.**  A NO instance produces a game of value at most `eps n`. -/
  soundness : ∀ (n : ℕ) (x : P.Inst n), P.No x → (reduce x).No (eps n)
  /-- The size bound at each input size. -/
  sizeBound : ℕ → ℕ
  /-- The output size is at most `sizeBound n`. -/
  size_le : ∀ (n : ℕ) (x : P.Inst n), (reduce x).size ≤ sizeBound n
  /-- The alphabet-size bound at each input size. -/
  alphabetBound : ℕ → ℕ
  /-- The left alphabet has size at most `alphabetBound n`. -/
  leftAlphabet_le : ∀ (n : ℕ) (x : P.Inst n), (reduce x).sX ≤ alphabetBound n
  /-- The right alphabet has size at most `alphabetBound n`. -/
  rightAlphabet_le : ∀ (n : ℕ) (x : P.Inst n), (reduce x).sY ≤ alphabetBound n

namespace LabelCoverReduction

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ} (R : LabelCoverReduction P eps)

/-- **`|Σ_X|, |Σ_Y| = poly(1/ε)`**. -/
def HasPolyAlphabet : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ n : ℕ, 2 ≤ n → 0 < eps n → eps n < 1 →
      (R.alphabetBound n : ℝ) ≤ C * (inverseErrorScale (eps n)) ^ p

/-- **size `poly(n)`**, the size bound of Conjecture 2.2. -/
def HasPolySize : Prop := PolyInN (fun n => (R.sizeBound n : ℝ))

/-- **size `n^{1+o(1)} poly(1/ε)`**, the size bound of Conjecture 2.3. -/
def HasAlmostLinearSize : Prop := AlmostLinearIn (fun n _ => (R.sizeBound n : ℝ))

/-- The produced graphs are bi-regular with the stated degrees, which are `poly(1/ε)`, and
satisfy the expander mixing bound with parameter `alpha`: the structural clause of
Conjecture 2.5. -/
def HasStructuredGraphs (alpha : ℝ) : Prop :=
  ∃ degX degY : ℕ → ℕ,
    (∀ (n : ℕ) (x : P.Inst n), (reduce (self := R) x).IsBiregular (degX n) (degY n)) ∧
    (∀ (n : ℕ) (x : P.Inst n), (reduce (self := R) x).HasMixing alpha) ∧
    (∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∀ n : ℕ, 2 ≤ n → 0 < eps n → eps n < 1 →
      (degX n : ℝ) ≤ C * (inverseErrorScale (eps n)) ^ p ∧
      (degY n : ℝ) ≤ C * (inverseErrorScale (eps n)) ^ p)

end LabelCoverReduction

/--
**Conjecture 2.2 (Projection Games Conjecture, [31]).**

> There exists `ε₀ = ε₀(n) = 1/poly n`, so for any `ε ≥ ε₀`, there are `Σ_X, Σ_Y` of size
> `poly(1/ε)`, such that it is NP-hard given Label-Cover on inputs of size `n` with alphabets
> `Σ_X, Σ_Y`, to distinguish whether all edges can be satisfied or at most `ε` fraction can be
> satisfied.

Open conjecture; recorded as a `Prop` only.
-/
def ProjectionGamesConjecture (P : SizedPromiseProblem) : Prop :=
  ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧
    (∀ n, eps0 n < 1) ∧
    ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
      ∃ R : LabelCoverReduction P eps, R.HasPolyAlphabet ∧ R.HasPolySize

/--
**Conjecture 2.3 (Projection Games Conjecture, almost linear size, [31]).**

> For any `ε = ε(n) > 0`, Sat on input `φ` of size `n` can be reduced to Label-Cover on inputs
> of size `n^{1+o(1)} poly(1/ε)` with alphabets `Σ_X, Σ_Y` of size `poly(1/ε)`, such that: if
> `φ` is satisfiable then there exists an assignment that satisfies all edges, while if `φ` is
> not satisfiable then at most `ε` fraction of the edges can be satisfied.

Note the absence of an `ε₀` floor: unlike Conjecture 2.2, this asks for *every* error
function.  Open conjecture; recorded as a `Prop` only.
-/
def ProjectionGamesConjectureAlmostLinear (P : SizedPromiseProblem) : Prop :=
  ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) →
    ∃ R : LabelCoverReduction P eps, R.HasPolyAlphabet ∧ R.HasAlmostLinearSize

/--
**Conjecture 2.5 (Projection Games Conjecture, structured graph, [31]).**

Conjecture 2.2 with the additional demand that the underlying graph be a bi-regular bipartite
expander whose degrees are at most `poly(1/ε)`.

Open conjecture; recorded as a `Prop` only.
-/
def ProjectionGamesConjectureStructured (P : SizedPromiseProblem) : Prop :=
  ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧
    (∀ n, eps0 n < 1) ∧
    ∃ alpha : ℝ, 0 < alpha ∧ alpha < 1 ∧
      ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
        ∃ R : LabelCoverReduction P eps,
          R.HasPolyAlphabet ∧ R.HasPolySize ∧ R.HasStructuredGraphs alpha

/-! ## The linear conjecture (Conjecture 2.4)

The column explains why this one cannot have perfect completeness:

> Since there is an efficient algorithm that solves a fully satisfiable system of linear
> equations, in this case there must be completeness error too.

Accordingly the YES side is "value at least `1 - δ`", not "value `1`".
-/

/-- The field `F₂ = ZMod 2` as a `FiniteFieldSpec`: Conjecture 2.4 takes alphabets `F₂^a` and
`F₂^b`. -/
abbrev f2FiniteFieldSpec : FiniteFieldSpec where
  carrier := ZMod 2
  field := inferInstance
  fintype := inferInstance
  decEq := inferInstance

/-- A gap-preserving reduction to *linear* projection Label-Cover, with completeness `1 - δ`
and soundness `ε`. -/
structure LinearLabelCoverReduction (P : SizedPromiseProblem) (K : FiniteFieldSpec)
    (delta eps : ℕ → ℝ) where
  /-- The reduction map. -/
  reduce : ∀ {n : ℕ}, P.Inst n → BundledLinearProjectionGame K
  /-- **Completeness.**  A YES instance produces a game of value at least `1 - δ`. -/
  completeness : ∀ (n : ℕ) (x : P.Inst n), P.Yes x → (reduce x).Yes (1 - delta n)
  /-- **Soundness.**  A NO instance produces a game of value at most `ε`. -/
  soundness : ∀ (n : ℕ) (x : P.Inst n), P.No x → (reduce x).No (eps n)
  /-- The size bound at each input size. -/
  sizeBound : ℕ → ℕ
  /-- The output size is at most `sizeBound n`. -/
  size_le : ∀ (n : ℕ) (x : P.Inst n), (reduce x).size ≤ sizeBound n
  /-- The alphabet-size bound at each input size. -/
  alphabetBound : ℕ → ℕ
  /-- The left alphabet has size at most `alphabetBound n`. -/
  leftAlphabet_le : ∀ (n : ℕ) (x : P.Inst n), (reduce x).leftAlphabetSize ≤ alphabetBound n
  /-- The right alphabet has size at most `alphabetBound n`. -/
  rightAlphabet_le : ∀ (n : ℕ) (x : P.Inst n), (reduce x).rightAlphabetSize ≤ alphabetBound n

namespace LinearLabelCoverReduction

variable {P : SizedPromiseProblem} {K : FiniteFieldSpec} {delta eps : ℕ → ℝ}
variable (R : LinearLabelCoverReduction P K delta eps)

/-- The alphabet-size bound at input size `n` is at most `B (eps n) (delta n)` for some
function `B` of the two parameters.

Conjecture 2.4 is deliberately weaker than Conjecture 2.2 here: it asks only that the
alphabet size "depends on `1/ε, 1/δ`", not that it be polynomial in them.  Since `B` is
chosen after `eps` and `delta`, the condition constrains `alphabetBound` only across input
sizes at which `(eps n, delta n)` takes the same value; for constant `eps` and `delta` it is
a uniform bound. -/
def HasBoundedAlphabet : Prop :=
  ∃ B : ℝ → ℝ → ℝ, ∀ n : ℕ, 2 ≤ n → (R.alphabetBound n : ℝ) ≤ B (eps n) (delta n)

/-- size `poly(n)`. -/
def HasPolySize : Prop := PolyInN (fun n => (R.sizeBound n : ℝ))

end LinearLabelCoverReduction

/--
**Conjecture 2.4 (Linear Projection Games Conjecture, [31]).**

> There exist `ε₀ = ε₀(n) = 1/poly n` and `δ₀ = δ₀(n) = 1/poly n`, so for any `ε ≥ ε₀` and
> `δ ≥ δ₀`, there are `Σ_X = F₂^a` and `Σ_Y = F₂^b` whose dimensions depend on `1/ε, 1/δ`,
> such that it is NP-hard given Label-Cover on inputs of size `n` with alphabets `Σ_X, Σ_Y`
> and `{V_x}_x, {f_e}_{e ∈ E}` that are linear, to distinguish whether `1 - δ` fraction of the
> edges can be satisfied or at most `ε` fraction can be satisfied.

Open conjecture; recorded as a `Prop` only.  The parameter conditions are restricted to
`n ≥ 2`, matching the asymptotic size conventions used by `InversePolyInN`; the floor is also
required to lie below `1` on that range so that the admissible parameter interval is nonempty.
-/

def LinearProjectionGamesConjecture (P : SizedPromiseProblem) : Prop :=
  ∃ eps0 delta0 : ℕ → ℝ, InversePolyInN eps0 ∧
    (∀ n : ℕ, 2 ≤ n → eps0 n < 1) ∧
    InversePolyInN delta0 ∧
    (∀ n : ℕ, 2 ≤ n → delta0 n < 1) ∧
    ∀ eps delta : ℕ → ℝ,
      (∀ n, 2 ≤ n → 0 < eps n) →
      (∀ n, 2 ≤ n → eps n < 1) →
      (∀ n, 2 ≤ n → eps0 n ≤ eps n) →
      (∀ n, 2 ≤ n → 0 < delta n) →
      (∀ n, 2 ≤ n → delta n < 1) →
      (∀ n, 2 ≤ n → delta0 n ≤ delta n) →
        ∃ R : LinearLabelCoverReduction P f2FiniteFieldSpec delta eps,
          R.HasBoundedAlphabet ∧ R.HasPolySize

/-! ## Elementary implications between the conjectures -/

/-- **Conjecture 2.5 implies Conjecture 2.2**: forget the structural demands on the graph. -/
theorem projectionGamesConjecture_of_structured {P : SizedPromiseProblem}
    (h : ProjectionGamesConjectureStructured P) : ProjectionGamesConjecture P := by
  obtain ⟨eps0, heps0, hfloor, alpha, _, _, hR⟩ := h
  refine ⟨eps0, heps0, hfloor, fun eps hpos hlt hge => ?_⟩
  obtain ⟨R, hAlph, hSize, _⟩ := hR eps hpos hlt hge
  exact ⟨R, hAlph, hSize⟩

/-- A `LinearLabelCoverReduction` presented with `Fin`-alphabets, forgetting linearity.

The satisfied fractions are preserved exactly (`BundledLinearProjectionGame.satFrac_toBundled`),
so the gap survives (`no_forgetLinearity`); only the YES side is `1 - δ` rather than `1`, which
is intrinsic to Conjecture 2.4. -/
def LinearLabelCoverReduction.forgetLinearity {P : SizedPromiseProblem} {K : FiniteFieldSpec}
    {delta eps : ℕ → ℝ} (R : LinearLabelCoverReduction P K delta eps)
    (eX : ∀ (n : ℕ) (x : P.Inst n),
      (Fin (R.reduce x).kX → K.carrier) ≃ Fin (R.reduce x).leftAlphabetSize)
    (eY : ∀ (n : ℕ) (x : P.Inst n),
      (Fin (R.reduce x).kY → K.carrier) ≃ Fin (R.reduce x).rightAlphabetSize)
    {n : ℕ} (x : P.Inst n) : BundledProjectionGame :=
  (R.reduce x).toBundled (eX n x) (eY n x)

theorem LinearLabelCoverReduction.no_forgetLinearity {P : SizedPromiseProblem} {K : FiniteFieldSpec}
    {delta eps : ℕ → ℝ} (R : LinearLabelCoverReduction P K delta eps)
    (eX : ∀ (n : ℕ) (x : P.Inst n),
      (Fin (R.reduce x).kX → K.carrier) ≃ Fin (R.reduce x).leftAlphabetSize)
    (eY : ∀ (n : ℕ) (x : P.Inst n),
      (Fin (R.reduce x).kY → K.carrier) ≃ Fin (R.reduce x).rightAlphabetSize)
    {n : ℕ} (x : P.Inst n) (hx : P.No x) :
    (R.forgetLinearity eX eY x).No (eps n) :=
  (R.reduce x).no_toBundled (eX n x) (eY n x) (R.soundness n x hx)

@[simp] theorem LinearLabelCoverReduction.size_forgetLinearity {P : SizedPromiseProblem}
    {K : FiniteFieldSpec} {delta eps : ℕ → ℝ} (R : LinearLabelCoverReduction P K delta eps)
    (eX : ∀ (n : ℕ) (x : P.Inst n),
      (Fin (R.reduce x).kX → K.carrier) ≃ Fin (R.reduce x).leftAlphabetSize)
    (eY : ∀ (n : ℕ) (x : P.Inst n),
      (Fin (R.reduce x).kY → K.carrier) ≃ Fin (R.reduce x).rightAlphabetSize)
    {n : ℕ} (x : P.Inst n) :
    (R.forgetLinearity eX eY x).size = (R.reduce x).size := rfl

end

end PCP.SlidingScale
