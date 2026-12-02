import PCP.SlidingScale.Basic
import PCP.SlidingScale.Conjectures
import PCP.Verifier.Query

/-!
# CSP over a general alphabet, and the exact PCP ↔ CSP correspondence

Moshkovitz, *Sliding Scale Conjectures in PCP* (2019), §5, item 1:

> **Constraint Satisfaction Problem (over large alphabet)**: The input consists of `m` tests
> over `n` variables, where each test depends on `q` variables, and the variables assume
> values from an alphabet `Σ`.  The task is to assign values from `Σ` to the variables in a
> way that satisfies as many tests as possible.  The Sliding Scale Conjecture implies
> hardness up to polynomial factors for polynomial sized `Σ`.

and §7:

> Which hardness of approximation results are equivalent to (rather than just implied by)
> the conjectures?  (Among the implications listed in Section 5 we only know equivalence for
> Constraint Satisfaction Problem with polynomial-sized alphabet).

The mathematical reason for the §7 equivalence is that a `q`-query PCP verifier with `r`
random bits is an arity-`q` CSP with `2^r` tests, one per random string, over the proof
alphabet, and conversely a CSP is a PCP verifier whose random string is a uniformly chosen
test.  The library has many arity-2 CSPs (Label-Cover, constraint graphs) but no general
arity-`q` CSP over a general alphabet; this file supplies it and proves the correspondence
exactly, in both directions:

* `CSP` / `BundledCSP`: the problem of §5, item 1, with `satFrac`, `optValue`, and gap
  predicates `Yes` / `No`;
* `cspOfVerifier`: from a `PCP.QueryPCPVerifier` and a statement to a CSP whose tests
  are the random strings.  `satFrac_cspOfVerifier` says the satisfied fraction of a proof
  table equals the verifier's acceptance probability (definitionally: assignments to this
  CSP are proof tables), and `optValue_cspOfVerifier` identifies the CSP optimum with the
  supremum of acceptance probabilities.  `cspOfVerifier_yes_one` and `cspOfVerifier_no`
  transfer perfect completeness and soundness `ε` to a `(1, ε)` value gap;
* `CSP.toVerifier`: the converse reading, with `acceptanceProb_toVerifier` and the exact
  round trip `cspOfVerifier_toVerifier : cspOfVerifier I.toVerifier () = I`;
* `cspHardUpToPolyFactors_of_slidingScalePCP`: Implication 1 of §5 for a promise problem
  with a single instance type and a size function: a sliding-scale PCP family (alphabet
  `poly(1/ε)`, polynomial size) yields gap-CSP hardness up to polynomial factors over a
  polynomial-sized alphabet, phrased with `SizedGapReduction`, `PolyIn1OverEps`, `PolyInN`
  and `InversePolyInN` from `PCP.SlidingScale.Basic`;
* `cspHardUpToPolyFactors_of_slidingScale`: Implication 1 for the size-stratified
  `PCP.SlidingScale.SlidingScaleConjecture` of `PCP.SlidingScale.Conjectures`, with the CSP
  hardness conclusion (`CSPHardnessUpToPolynomialFactors`, via `CSPReduction`) in the same
  shape as `ProjectionGamesConjecture`;
* `slidingScale_iff_cspHardnessDyadic`: the §7 equivalence: the Sliding Scale Conjecture
  holds iff gap-CSP with uniform power-of-two (`2 ^ answerBits n`) alphabets is hard up to
  polynomial factors.  That theorem's docstring says which form of the alphabet bound is
  needed and which step (padding to a power of two) is not formalized.
-/

namespace PCP.SlidingScale

noncomputable section

open Probability Probability

/-! ## The problem (§5, item 1) -/

/--
**Constraint Satisfaction Problem over a general alphabet** (§5, item 1 of the column):
finitely many tests over variables `Var`, each test reading `q` variables (its `scope`)
and imposing an arbitrary predicate (`rel`) on the values it reads.

The test index type is bundled with its `Fintype` instance, following
`PCP.WeightedMax3Lin`.  A nonempty test set is required so that the satisfied fraction is a
true average, as for `SurveyLabelCover.edges_nonempty`.
-/
structure CSP (Var Alpha : Type*) (q : ℕ) where
  /-- The index type of the tests (the `m` tests of the column). -/
  Test : Type*
  /-- The tests form a finite type. -/
  [testFintype : Fintype Test]
  /-- There is at least one test. -/
  [testNonempty : Nonempty Test]
  /-- The `q` variables each test depends on. -/
  scope : Test → Fin q → Var
  /-- The predicate each test imposes on the values it reads. -/
  rel : Test → (Fin q → Alpha) → Prop

attribute [instance] CSP.testFintype CSP.testNonempty

namespace CSP

variable {Var Alpha : Type*} {q : ℕ}

/-- An assignment of alphabet values to the variables. -/
abbrev Assignment (Var Alpha : Type*) : Type _ := Var → Alpha

variable (I : CSP Var Alpha q)

/-- The assignment `a` satisfies the test `t`. -/
def Satisfies (a : Assignment Var Alpha) (t : I.Test) : Prop :=
  I.rel t fun i => a (I.scope t i)

/-- The fraction of tests satisfied by an assignment: the uniform average over `Test` of
the satisfaction indicator, i.e. `Probability.eventProb` of a uniformly random test being
satisfied. -/
def satFrac (a : Assignment Var Alpha) : ℝ :=
  eventProb fun t : I.Test => I.Satisfies a t

/-- The satisfied fraction is nonnegative. -/
theorem satFrac_nonneg (a : Assignment Var Alpha) : 0 ≤ I.satFrac a :=
  eventProb_nonneg _

/-- The satisfied fraction is at most one. -/
theorem satFrac_le_one (a : Assignment Var Alpha) : I.satFrac a ≤ 1 := by
  have hmono : I.satFrac a ≤ eventProb fun _ : I.Test => True :=
    eventProb_mono fun _ _ => trivial
  have hone : eventProb (fun _ : I.Test => True) = 1 := by
    rw [eventProb_const]
    simp [propIndicator]
  linarith

/-- An assignment satisfying every test has satisfied fraction exactly one. -/
theorem satFrac_eq_one_of_forall {a : Assignment Var Alpha}
    (h : ∀ t : I.Test, I.Satisfies a t) : I.satFrac a = 1 := by
  have hE : (fun t : I.Test => I.Satisfies a t) = fun _ => True :=
    funext fun t => eq_true (h t)
  unfold satFrac
  rw [hE, eventProb_const]
  simp [propIndicator]

/-- The YES side of a gap: some assignment satisfies at least a `t` fraction of tests. -/
def Yes (t : ℝ) : Prop := ∃ a : Assignment Var Alpha, t ≤ I.satFrac a

/-- The NO side of a gap: every assignment satisfies at most a `t` fraction of tests. -/
def No (t : ℝ) : Prop := ∀ a : Assignment Var Alpha, I.satFrac a ≤ t

/-- A fully satisfying assignment witnesses the perfect-completeness side `Yes 1`. -/
theorem yes_one_of_forall {a : Assignment Var Alpha}
    (h : ∀ t : I.Test, I.Satisfies a t) : I.Yes 1 :=
  ⟨a, (I.satFrac_eq_one_of_forall h).ge⟩

section OptValue

variable [Fintype Var] [DecidableEq Var] [Fintype Alpha] [Nonempty Alpha]

/-- The optimum value of the CSP: the largest satisfied fraction over all assignments.
Mirrors `PCP.WeightedMax3Lin.value` (a `Finset.max'` over the image of `satFrac`). -/
def optValue : ℝ := by
  classical
  exact ((Finset.univ : Finset (Assignment Var Alpha)).image I.satFrac).max'
    (by rw [Finset.image_nonempty]; exact Finset.univ_nonempty)

/-- Every assignment's satisfied fraction is at most the optimum. -/
theorem satFrac_le_optValue (a : Assignment Var Alpha) : I.satFrac a ≤ I.optValue := by
  classical
  unfold optValue
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

/-- A uniform upper bound on all satisfied fractions bounds the optimum. -/
theorem optValue_le_of_forall {t : ℝ} (h : ∀ a : Assignment Var Alpha, I.satFrac a ≤ t) :
    I.optValue ≤ t := by
  classical
  unfold optValue
  refine Finset.max'_le _ _ _ ?_
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨a, -, rfl⟩
  exact h a

/-- The optimum value is nonnegative. -/
theorem optValue_nonneg : 0 ≤ I.optValue := by
  obtain ⟨a⟩ : Nonempty (Assignment Var Alpha) := inferInstance
  exact (I.satFrac_nonneg a).trans (I.satFrac_le_optValue a)

/-- The optimum value is at most one. -/
theorem optValue_le_one : I.optValue ≤ 1 :=
  I.optValue_le_of_forall fun a => I.satFrac_le_one a

/-- The NO side of a gap is exactly an upper bound on the optimum. -/
theorem no_iff_optValue_le {t : ℝ} : I.No t ↔ I.optValue ≤ t :=
  ⟨fun h => I.optValue_le_of_forall h,
    fun h a => (I.satFrac_le_optValue a).trans h⟩

end OptValue

end CSP

/-! ## Bundled `Fin`-sized instances

The conjectures quantify over all instances of a given size, so — following
`UniqueGames.DKKMS.BundledGame` and `PCP.SlidingScale.BundledProjectionGame` — we bundle the three
cardinalities into the instance and use `Fin` everywhere.
-/

/--
A finite CSP instance with all three cardinalities bundled in: `nVar` variables, alphabet
`Fin nAlpha`, and `nTest` tests of arity `q`.  Compare `UniqueGames.DKKMS.BundledGame`.
-/
structure BundledCSP (q : ℕ) where
  /-- number of variables (the column's `n`) -/
  nVar : ℕ
  /-- alphabet size (the column's `|Σ|`) -/
  nAlpha : ℕ
  /-- number of tests (the column's `m`) -/
  nTest : ℕ
  /-- there is at least one test -/
  test_pos : 0 < nTest
  /-- the `q` variables each test depends on -/
  scope : Fin nTest → Fin q → Fin nVar
  /-- the predicate each test imposes -/
  rel : Fin nTest → (Fin q → Fin nAlpha) → Prop

namespace BundledCSP

variable {q : ℕ} (P : BundledCSP q)

/-- The underlying `CSP` of a bundled instance. -/
def toCSP : CSP (Fin P.nVar) (Fin P.nAlpha) q where
  Test := Fin P.nTest
  testNonempty := Fin.pos_iff_nonempty.mp P.test_pos
  scope := P.scope
  rel := P.rel

/-- Assignments to a bundled CSP. -/
abbrev Assignment (P : BundledCSP q) : Type :=
  CSP.Assignment (Fin P.nVar) (Fin P.nAlpha)

/-- The fraction of tests satisfied by an assignment. -/
def satFrac (a : P.Assignment) : ℝ := P.toCSP.satFrac a

/-- The YES side of a gap. -/
def Yes (t : ℝ) : Prop := P.toCSP.Yes t

/-- The NO side of a gap. -/
def No (t : ℝ) : Prop := P.toCSP.No t

/-- The instance size: variables plus tests.  This is the `N` a polynomial size bound
speaks about. -/
def size : ℕ := P.nVar + P.nTest

end BundledCSP

/-! ## PCP ⇒ CSP

A `q`-query PCP verifier at a fixed statement is literally an arity-`q` CSP: the tests are
the random strings, the variables are the proof locations, the alphabet is the space of
`answerBits`-bit answers, and the relation is the verifier's local predicate.  Assignments
to this CSP are proof tables *definitionally*, so the correspondence below is exact
(`rfl`), not merely up to reindexing.
-/

/-- `Fin (2 ^ k)` is nonempty: answer alphabets and random-bit-string types are inhabited. -/
instance finTwoPowNonempty (k : ℕ) : Nonempty (Fin (2 ^ k)) :=
  ⟨⟨0, Nat.two_pow_pos k⟩⟩

section PCPToCSP

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ}
variable [Fintype Rand] [Nonempty Rand]

/-- The CSP read off a `q`-query PCP verifier at a fixed statement `φ`: tests are random
strings, variables are proof locations, the alphabet is `Fin (2 ^ answerBits)`, and the
relation is the verifier's local acceptance predicate. -/
def cspOfVerifier (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (φ : Stmt) : CSP (Fin proofSize) (Fin (2 ^ answerBits)) queryCount where
  Test := Rand
  scope := V.query φ
  rel := V.acceptLocal φ

variable (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (φ : Stmt)

/-- A proof table satisfies the test `R` iff the verifier accepts on random string `R`. -/
theorem satisfies_cspOfVerifier (π : QueryProof proofSize answerBits) (R : Rand) :
    (cspOfVerifier V φ).Satisfies π R ↔ V.accepts φ π R :=
  Iff.rfl

/-- **Exact correspondence, value level**: the fraction of tests a proof table satisfies
equals the verifier's acceptance probability on that table. -/
@[simp] theorem satFrac_cspOfVerifier (π : QueryProof proofSize answerBits) :
    (cspOfVerifier V φ).satFrac π = V.acceptanceProb φ π :=
  rfl

/-- **Exact correspondence, optimum level**: the CSP optimum is the best acceptance
probability over all proof tables. -/
theorem optValue_cspOfVerifier :
    (cspOfVerifier V φ).optValue
      = ⨆ π : QueryProof proofSize answerBits, V.acceptanceProb φ π := by
  refine le_antisymm ?_ ?_
  · refine (cspOfVerifier V φ).optValue_le_of_forall fun a => ?_
    exact le_ciSup
      (Set.Finite.bddAbove
        (Set.finite_range fun π : QueryProof proofSize answerBits =>
          V.acceptanceProb φ π)) a
  · exact ciSup_le fun π => (cspOfVerifier V φ).satFrac_le_optValue π

/-- Gap transfer, YES side: a proof accepted with probability one gives `Yes 1`. -/
theorem cspOfVerifier_yes_one
    (h : ∃ π : QueryProof proofSize answerBits, ∀ R : Rand, V.accepts φ π R) :
    (cspOfVerifier V φ).Yes 1 := by
  obtain ⟨π, hπ⟩ := h
  exact (cspOfVerifier V φ).yes_one_of_forall fun t => hπ t

/-- Gap transfer, NO side: an acceptance-probability bound `ε` for every proof gives
`No ε`. -/
theorem cspOfVerifier_no {ε : ℝ}
    (h : ∀ π : QueryProof proofSize answerBits, V.acceptanceProb φ π ≤ ε) :
    (cspOfVerifier V φ).No ε :=
  fun a => h a

/-- Perfect completeness of the verifier gives `Yes 1` on statements with a valid proof. -/
theorem cspOfVerifier_yes_of_completenessOne (hc : V.CompletenessOne)
    (hφ : V.HasValidProof φ) : (cspOfVerifier V φ).Yes 1 :=
  cspOfVerifier_yes_one V φ (hc φ hφ)

/-- Soundness `ε` of the verifier gives `No ε` on statements without a valid proof. -/
theorem cspOfVerifier_no_of_soundness {ε : ℝ} (hs : V.Soundness ε)
    (hφ : ¬ V.HasValidProof φ) : (cspOfVerifier V φ).No ε :=
  cspOfVerifier_no V φ (hs φ hφ)

end PCPToCSP

/-! ## CSP ⇒ PCP (the converse direction of §7's equivalence)

A CSP over the alphabet `Fin (2 ^ answerBits)` is itself a `q`-query PCP verifier: the
random string is a uniformly chosen test, the queried locations are the test's scope, and
the local predicate is the test's relation.  The valid proofs are the fully satisfying
assignments, so perfect completeness holds by construction, and soundness `ε` is exactly
the `No ε` gap for unsatisfiable instances.
-/

namespace CSP

variable {nVar answerBits q : ℕ} (I : CSP (Fin nVar) (Fin (2 ^ answerBits)) q)

/-- The PCP verifier reading a CSP: the random string is a uniformly chosen test, the
queries are the test's scope, and the local predicate is the test's relation. -/
def toVerifier : QueryPCPVerifier Unit nVar answerBits q I.Test where
  query := fun _ => I.scope
  acceptLocal := fun _ => I.rel
  validProof := fun _ a => ∀ t : I.Test, I.Satisfies a t

/-- **Exact correspondence, converse direction**: the verifier's acceptance probability on
a proof table is the fraction of tests the table satisfies as an assignment. -/
@[simp] theorem acceptanceProb_toVerifier (a : Assignment (Fin nVar) (Fin (2 ^ answerBits))) :
    I.toVerifier.acceptanceProb () a = I.satFrac a :=
  rfl

/-- Valid proofs of the induced verifier are exactly the fully satisfying assignments. -/
theorem hasValidProof_toVerifier :
    I.toVerifier.HasValidProof ()
      ↔ ∃ a : Assignment (Fin nVar) (Fin (2 ^ answerBits)), ∀ t : I.Test, I.Satisfies a t :=
  Iff.rfl

/-- The induced verifier has perfect completeness by construction. -/
theorem completenessOne_toVerifier : I.toVerifier.CompletenessOne := by
  intro φ hφ
  obtain ⟨a, ha⟩ := hφ
  exact ⟨a, fun R => ha R⟩

/-- Soundness `ε` of the induced verifier is exactly the `No ε` gap for instances with no
fully satisfying assignment. -/
theorem soundness_toVerifier_iff {ε : ℝ} :
    I.toVerifier.Soundness ε
      ↔ (¬ (∃ a : Assignment (Fin nVar) (Fin (2 ^ answerBits)),
            ∀ t : I.Test, I.Satisfies a t) → I.No ε) := by
  constructor
  · intro h hno a
    exact h () hno a
  · intro h φ hno π
    cases φ
    exact h hno π

/-- **Round trip**: reading a CSP as a verifier and back returns the same CSP on the nose.
This, with `satFrac_cspOfVerifier` and `acceptanceProb_toVerifier`, is the §7 equivalence
of PCP with CSP over a (power-of-two-sized) alphabet. -/
@[simp] theorem cspOfVerifier_toVerifier : cspOfVerifier I.toVerifier () = I :=
  rfl

end CSP

section RoundTrip

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ}
variable [Fintype Rand] [Nonempty Rand]

/-- **Round trip, verifier side**: the verifier induced by the CSP of a verifier has
exactly the original acceptance probabilities. -/
theorem acceptanceProb_toVerifier_cspOfVerifier
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (φ : Stmt)
    (π : QueryProof proofSize answerBits) :
    ((cspOfVerifier V φ).toVerifier).acceptanceProb () π = V.acceptanceProb φ π :=
  rfl

end RoundTrip

/-! ## Implication 1 of §5: Sliding Scale ⇒ gap-CSP hardness over a polynomial alphabet

A verifier with `randBits` random bits and `answerBits`-bit answers is, per statement, a
bundled CSP with `2 ^ randBits` tests over an alphabet of size `2 ^ answerBits`
(`bundledCspOfVerifier`), so a sliding-scale PCP family for a promise problem turns into a
size-bounded gap reduction to CSP with gap `(1, ε)` and alphabet `poly(1/ε)`:
"hardness up to polynomial factors for polynomial sized `Σ`".

This section treats a promise problem with a single instance type and a size function
(`SlidingScalePCPFor`, whose verifiers form a `VerifierFamily`).  The later sections state
Implication 1 for `PCP.SlidingScale.SlidingScaleConjecture`, whose instances are stratified
by input size, and prove the §7 equivalence `slidingScale_iff_cspHardnessDyadic`.
-/

section Implication

variable {Stmt : Type*} {proofSize answerBits queryCount randBits : ℕ}

/-- The bundled CSP of a verifier with `randBits` random bits: `2 ^ randBits` tests over
an alphabet of size `2 ^ answerBits`. -/
def bundledCspOfVerifier
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount (Fin (2 ^ randBits)))
    (φ : Stmt) : BundledCSP queryCount where
  nVar := proofSize
  nAlpha := 2 ^ answerBits
  nTest := 2 ^ randBits
  test_pos := Nat.two_pow_pos randBits
  scope := V.query φ
  rel := V.acceptLocal φ

variable (V : QueryPCPVerifier Stmt proofSize answerBits queryCount (Fin (2 ^ randBits)))
variable (φ : Stmt)

/-- The bundled CSP of a verifier unbundles to `cspOfVerifier`, on the nose. -/
@[simp] theorem toCSP_bundledCspOfVerifier :
    (bundledCspOfVerifier V φ).toCSP = cspOfVerifier V φ :=
  rfl

/-- Gap transfer to the bundled instance, YES side. -/
theorem bundledCspOfVerifier_yes_one
    (h : ∃ π : QueryProof proofSize answerBits, ∀ R, V.accepts φ π R) :
    (bundledCspOfVerifier V φ).Yes 1 :=
  cspOfVerifier_yes_one V φ h

/-- Gap transfer to the bundled instance, NO side. -/
theorem bundledCspOfVerifier_no {ε : ℝ}
    (h : ∀ π : QueryProof proofSize answerBits, V.acceptanceProb φ π ≤ ε) :
    (bundledCspOfVerifier V φ).No ε :=
  cspOfVerifier_no V φ h

end Implication

/-- The per-`ε` content of a sliding-scale PCP for a promise problem `(srcYes, srcNo)`:
one query-bounded verifier per instance — with `proofSize s` proof locations,
`answerBits s`-bit answers, `q` queries and `randBits s` random bits — perfectly complete
on YES instances and `ε`-sound on NO instances.  This is Conjecture 2.1's verifier,
specialized to a promise problem in place of an NP language (the library has no
computational model; compare `UniqueGames.DKKMS.GapReduces`). -/
structure VerifierFamily {S : Type*} (srcYes srcNo : S → Prop) (q : ℕ)
    (proofSize answerBits randBits : S → ℕ) (ε : ℝ) where
  /-- The verifier attached to the instance `s`. -/
  verifier : ∀ s : S,
    QueryPCPVerifier Unit (proofSize s) (answerBits s) q (Fin (2 ^ randBits s))
  /-- Perfect completeness on YES instances: some proof is always accepted. -/
  complete : ∀ s : S, srcYes s →
    ∃ π : QueryProof (proofSize s) (answerBits s), ∀ R, (verifier s).accepts () π R
  /-- Soundness on NO instances: every proof is accepted with probability at most `ε`. -/
  sound : ∀ s : S, srcNo s →
    ∀ π : QueryProof (proofSize s) (answerBits s), (verifier s).acceptanceProb () π ≤ ε

/-- Target promise, YES side: a bundled CSP with alphabet of size at most `A` whose value
is `1`. -/
def cspYesWithAlphabet (q : ℕ) (A : ℝ) : BundledCSP q → Prop :=
  fun P => (P.nAlpha : ℝ) ≤ A ∧ P.Yes 1

/-- Target promise, NO side: a bundled CSP with alphabet of size at most `A` whose value
is at most `ε`. -/
def cspNoWithAlphabet (q : ℕ) (A ε : ℝ) : BundledCSP q → Prop :=
  fun P => (P.nAlpha : ℝ) ≤ A ∧ P.No ε

/-- **Hardness of CSP up to polynomial factors over a polynomial-sized alphabet** — the
conclusion of Implication 1 of §5, for a source promise problem: for every error `ε` above
an inverse-polynomial floor `ε₀`, a size-bounded gap reduction produces arity-`q` CSP
instances with gap `(1, ε)` over an alphabet of size `poly(1/ε)`, with polynomial size
bound. -/
def CSPHardUpToPolyFactors {S : Type*} (srcSize : S → ℕ) (srcYes srcNo : S → Prop)
    (q : ℕ) : Prop :=
  ∃ ε₀ : ℕ → ℝ, InversePolyInN ε₀ ∧ (∀ n, ε₀ n < 1) ∧
    ∃ alphaSize : ℝ → ℝ, PolyIn1OverEps alphaSize ∧
      ∃ bound : ℕ → ℕ, PolyInN (fun n => (bound n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          Nonempty (SizedGapReduction srcSize BundledCSP.size
            (fun s => srcYes s ∧ ε₀ (srcSize s) ≤ ε)
            (fun s => srcNo s ∧ ε₀ (srcSize s) ≤ ε)
            (cspYesWithAlphabet q (alphaSize ε))
            (cspNoWithAlphabet q (alphaSize ε) ε) bound)

/-- Self-contained rendering of the **Sliding Scale Conjecture** (Conjecture 2.1) for a
source promise problem: for every error `ε` above an inverse-polynomial floor, there are
verifier families with `q` queries, alphabet `2 ^ answerBits ≤ poly(1/ε)`, and CSP size
(`proofSize + 2 ^ randBits`, i.e. variables plus tests) polynomial in the instance size. -/
def SlidingScalePCPFor {S : Type*} (srcSize : S → ℕ) (srcYes srcNo : S → Prop)
    (q : ℕ) : Prop :=
  ∃ ε₀ : ℕ → ℝ, InversePolyInN ε₀ ∧ (∀ n, ε₀ n < 1) ∧
    ∃ alphaSize : ℝ → ℝ, PolyIn1OverEps alphaSize ∧
      ∃ bound : ℕ → ℕ, PolyInN (fun n => (bound n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ∃ proofSize answerBits randBits : S → ℕ,
            (∀ s : S, ((2 ^ answerBits s : ℕ) : ℝ) ≤ alphaSize ε) ∧
            (∀ s : S, proofSize s + 2 ^ randBits s ≤ bound (srcSize s)) ∧
            Nonempty (VerifierFamily
              (fun s => srcYes s ∧ ε₀ (srcSize s) ≤ ε)
              (fun s => srcNo s ∧ ε₀ (srcSize s) ≤ ε)
              q proofSize answerBits randBits ε)

/-- **Implication 1 of §5**: the Sliding Scale Conjecture (for a source promise problem)
implies hardness of CSP up to polynomial factors over a polynomial-sized alphabet.  The
reduction is `bundledCspOfVerifier`: a `q`-query verifier with `r` random bits *is* a CSP
with `2 ^ r` tests of arity `q`. -/
theorem cspHardUpToPolyFactors_of_slidingScalePCP {S : Type*} {srcSize : S → ℕ}
    {srcYes srcNo : S → Prop} {q : ℕ}
    (h : SlidingScalePCPFor srcSize srcYes srcNo q) :
    CSPHardUpToPolyFactors srcSize srcYes srcNo q := by
  obtain ⟨ε₀, hε₀, hfloor, alphaSize, hAlpha, bound, hbound, hfam⟩ := h
  refine ⟨ε₀, hε₀, hfloor, alphaSize, hAlpha, bound, hbound, fun ε hε hε1 => ?_⟩
  obtain ⟨proofSize, answerBits, randBits, halpha, hsize, ⟨F⟩⟩ := hfam ε hε hε1
  exact ⟨{ reduce := fun s => bundledCspOfVerifier (F.verifier s) ()
           size_le := fun s => hsize s
           completeness := fun s hs =>
             ⟨halpha s, bundledCspOfVerifier_yes_one _ _ (F.complete s hs)⟩
           soundness := fun s hs =>
             ⟨halpha s, bundledCspOfVerifier_no _ _ (F.sound s hs)⟩ }⟩

/-! ## The size-stratified conjectures of `PCP.SlidingScale.Conjectures`

The remainder of the file restates Implication 1 for
`PCP.SlidingScale.SlidingScaleConjecture` and proves the §7 equivalence.  It first needs
two facts about `CSP`: a strict converse of `satFrac_eq_one_of_forall`, and the presentation
of a `Fin`-typed CSP as a `BundledCSP` by counting its tests.
-/

namespace CSP

variable {Var Alpha : Type*} {q : ℕ} (I : CSP Var Alpha q)

/-- Strict converse of `satFrac_eq_one_of_forall`: if the satisfied fraction is one, every
test is satisfied.  (A single failing test pushes the average strictly below one.) -/
theorem forall_satisfies_of_satFrac_eq_one {a : Assignment Var Alpha}
    (h : I.satFrac a = 1) : ∀ t : I.Test, I.Satisfies a t := by
  classical
  intro t
  by_contra hfail
  have hcard : (0 : ℝ) < (Fintype.card I.Test : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hlt : I.satFrac a < 1 := by
    unfold satFrac eventProb Probability.avg
    rw [div_lt_one hcard]
    have hpoint : ∀ t' ∈ (Finset.univ : Finset I.Test),
        (if I.Satisfies a t' then (1 : ℝ) else 0) ≤ 1 := by
      intro t' _
      by_cases h' : I.Satisfies a t' <;> simp [h']
    calc (∑ t' : I.Test, if I.Satisfies a t' then (1 : ℝ) else 0)
        < ∑ _t' : I.Test, (1 : ℝ) :=
          Finset.sum_lt_sum hpoint ⟨t, Finset.mem_univ t, by simp [hfail]⟩
      _ = (Fintype.card I.Test : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact absurd h hlt.ne

end CSP

namespace CSP

variable {nVar nAlpha q : ℕ} (I : CSP (Fin nVar) (Fin nAlpha) q)

/-- Present a CSP over `Fin`-typed variables and alphabet as a bundled instance, by
counting the tests through `Fintype.equivFin`. -/
def toBundled : BundledCSP q where
  nVar := nVar
  nAlpha := nAlpha
  nTest := Fintype.card I.Test
  test_pos := Fintype.card_pos
  scope := fun t => I.scope ((Fintype.equivFin I.Test).symm t)
  rel := fun t => I.rel ((Fintype.equivFin I.Test).symm t)

/-- Counting the tests does not change the satisfied fraction. -/
theorem satFrac_toBundled (a : Assignment (Fin nVar) (Fin nAlpha)) :
    I.toBundled.toCSP.satFrac a = I.satFrac a := by
  refine Eq.symm (eventProb_equiv (Fintype.equivFin I.Test)
    (fun t => I.Satisfies a t)
    (fun t' => I.toBundled.toCSP.Satisfies a t') fun t => ?_)
  show I.Satisfies a t ↔
    I.Satisfies a ((Fintype.equivFin I.Test).symm ((Fintype.equivFin I.Test) t))
  rw [Equiv.symm_apply_apply]

/-- The YES side of a gap transfers to the bundled presentation. -/
theorem yes_toBundled {t : ℝ} (h : I.Yes t) : I.toBundled.Yes t := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.trans_eq (I.satFrac_toBundled a).symm⟩

/-- The NO side of a gap transfers to the bundled presentation. -/
theorem no_toBundled {t : ℝ} (h : I.No t) : I.toBundled.No t :=
  fun a => (I.satFrac_toBundled a).trans_le (h a)

end CSP

/-! ### Arithmetic helpers for the parameter bookkeeping -/

/-- A natural number is at most the ceiling of any real dominating it. -/
theorem nat_le_natCeil_of_cast_le {m : ℕ} {z : ℝ} (h : (m : ℝ) ≤ z) : m ≤ ⌈z⌉₊ := by
  exact_mod_cast h.trans (Nat.le_ceil z)

/-- Real powers of `n ≥ 2` are monotone in the exponent (helper for taking a common
polynomial exponent). -/
theorem rpow_le_rpow_max {n : ℕ} (hn : 2 ≤ n) (p₁ p₂ : ℝ) :
    (n : ℝ) ^ p₁ ≤ (n : ℝ) ^ (max p₁ p₂) :=
  Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) hn) (le_max_left _ _)

/-- The ceiling of `D·n^p` is still polynomially bounded: `⌈D·n^p⌉ ≤ (D+1)·n^p` for
`n ≥ 2`. -/
theorem natCeil_rpow_le {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    ((⌈D * (n : ℝ) ^ p⌉₊ : ℕ) : ℝ) ≤ (D + 1) * (n : ℝ) ^ p := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) hn
  have hnp : (1 : ℝ) ≤ (n : ℝ) ^ p := by
    calc (1 : ℝ) = (n : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (n : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le h1n hp
  have h0 : 0 ≤ D * (n : ℝ) ^ p := mul_nonneg hD (by linarith)
  have hceil := Nat.ceil_lt_add_one h0
  nlinarith

/-! ### CSP reductions stratified by input size

`CSPReduction` is the CSP analogue of `LabelCoverReduction` from
`PCP.SlidingScale.Conjectures`: a gap-preserving reduction from a `SizedPromiseProblem` to
bundled arity-`q` CSPs, with explicit bounds on size and alphabet.  The size clause assumes
`2 ≤ n` because the polynomial scales (`PolyInN` etc.) only speak about `n ≥ 2`.
-/

/-- A gap-preserving reduction from a sized promise problem to arity-`q` CSPs, with
explicit size and alphabet bounds.  CSP analogue of `LabelCoverReduction`. -/
structure CSPReduction (P : SizedPromiseProblem) (eps : ℕ → ℝ) (q : ℕ) where
  /-- The reduction map. -/
  reduce : ∀ {n : ℕ}, P.Inst n → BundledCSP q
  /-- **Completeness.**  A YES instance produces a fully satisfiable CSP. -/
  completeness : ∀ (n : ℕ) (x : P.Inst n), P.Yes x → (reduce x).Yes 1
  /-- **Soundness.**  A NO instance produces a CSP of value at most `eps n`. -/
  soundness : ∀ (n : ℕ) (x : P.Inst n), P.No x → (reduce x).No (eps n)
  /-- The size bound at each input size. -/
  sizeBound : ℕ → ℕ
  /-- The output size is at most `sizeBound n` (for input sizes `n ≥ 2`). -/
  size_le : ∀ (n : ℕ) (x : P.Inst n), 2 ≤ n → (reduce x).size ≤ sizeBound n
  /-- The alphabet-size bound at each input size. -/
  alphabetBound : ℕ → ℕ
  /-- The output alphabet has size at most `alphabetBound n`. -/
  alphabet_le : ∀ (n : ℕ) (x : P.Inst n), (reduce x).nAlpha ≤ alphabetBound n

namespace CSPReduction

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ} {q : ℕ} (R : CSPReduction P eps q)

/-- **`|Σ| = poly(1/ε)`**, in the shape of `LabelCoverReduction.HasPolyAlphabet`. -/
def HasPolyAlphabet : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ n : ℕ, 2 ≤ n → 0 < eps n → eps n < 1 →
      (R.alphabetBound n : ℝ) ≤ C * (PCP.inverseErrorScale (eps n)) ^ p

/-- **size `poly(n)`**. -/
def HasPolySize : Prop := PolyInN (fun n => (R.sizeBound n : ℝ))

/-- The reduction produces alphabets that are powers of two, of size uniform in the input
size: `|Σ| = 2 ^ answerBits n` exactly.  This is the alphabet bookkeeping under which the
PCP ↔ CSP correspondence round-trips exactly (a `QueryPCPVerifier`'s alphabet is
`Fin (2 ^ answerBits)`). -/
def IsDyadic (answerBits : ℕ → ℕ) : Prop :=
  (∀ (n : ℕ) (x : P.Inst n), (R.reduce x).nAlpha = 2 ^ answerBits n) ∧
    ∀ n : ℕ, 2 ^ answerBits n ≤ R.alphabetBound n

end CSPReduction

/-- **Hardness of CSP up to polynomial factors over a polynomial-sized alphabet**, for a
sized promise problem: the conclusion of Implication 1 of §5, in the same shape as
`ProjectionGamesConjecture`.  (The arity `q` may depend on `eps`, exactly as `queryCount`
does in `SlidingScaleConjecture`; the floor `eps0` is `InversePolyInN` — inverse-polynomial
on both sides — exactly as there.) -/
def CSPHardnessUpToPolynomialFactors (P : SizedPromiseProblem) : Prop :=
  ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧
    (∀ n, eps0 n < 1) ∧
    ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
      ∃ (q : ℕ) (R : CSPReduction P eps q), R.HasPolyAlphabet ∧ R.HasPolySize

/-- The dyadic strengthening of `CSPHardnessUpToPolynomialFactors`: the produced CSPs have
alphabets that are uniform-per-size powers of two.  This is the form that is *equivalent*
to the Sliding Scale Conjecture (`slidingScale_iff_cspHardnessDyadic`). -/
def CSPHardnessUpToPolynomialFactorsDyadic (P : SizedPromiseProblem) : Prop :=
  ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧
    (∀ n, eps0 n < 1) ∧
    ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
      ∃ (q : ℕ) (R : CSPReduction P eps q) (answerBits : ℕ → ℕ),
        R.IsDyadic answerBits ∧ R.HasPolyAlphabet ∧ R.HasPolySize

/-- The dyadic form implies the general form: forget the power-of-two structure. -/
theorem cspHardness_of_dyadic {P : SizedPromiseProblem}
    (h : CSPHardnessUpToPolynomialFactorsDyadic P) : CSPHardnessUpToPolynomialFactors P := by
  obtain ⟨eps0, heps0, hfloor, hred⟩ := h
  refine ⟨eps0, heps0, hfloor, fun eps hpos hlt hge => ?_⟩
  obtain ⟨q, R, _, _, hA, hS⟩ := hred eps hpos hlt hge
  exact ⟨q, R, hA, hS⟩

/-! ### Sliding Scale ⇒ CSP hardness (Implication 1 for `SlidingScaleConjecture`) -/

namespace PCPVerifierFamily

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ}

/-- The bundled CSP read off one verifier of a `PCPVerifierFamily`: tests are the random
strings (counted through `Fintype.equivFin`), variables the proof locations, alphabet
`Fin (2 ^ answerBits n)`. -/
def cspAt (F : PCPVerifierFamily P eps) {n : ℕ} (x : P.Inst n) :
    BundledCSP F.queryCount :=
  letI := F.randFintype x
  letI := F.randNonempty x
  (cspOfVerifier (F.verifier x) ()).toBundled

/-- The CSP alphabet at `x` is exactly `2 ^ answerBits n`. -/
theorem cspAt_nAlpha (F : PCPVerifierFamily P eps) {n : ℕ} (x : P.Inst n) :
    (F.cspAt x).nAlpha = 2 ^ F.answerBits n := rfl

/-- The CSP size at `x` is proof length plus number of random strings. -/
theorem cspAt_size (F : PCPVerifierFamily P eps) {n : ℕ} (x : P.Inst n) :
    (F.cspAt x).size = F.proofSize x + @Fintype.card (F.Rand x) (F.randFintype x) := rfl

set_option linter.style.haveILetI false in
/-- Completeness transfers: YES instances give fully satisfiable CSPs. -/
theorem cspAt_yes (F : PCPVerifierFamily P eps) {n : ℕ} (x : P.Inst n) (hx : P.Yes x) :
    (F.cspAt x).Yes 1 := by
  letI := F.randFintype x
  letI := F.randNonempty x
  exact CSP.yes_toBundled _ (cspOfVerifier_yes_one (F.verifier x) () (F.completeness x hx))

set_option linter.style.haveILetI false in
/-- Soundness transfers: NO instances give CSPs of value at most `eps n`. -/
theorem cspAt_no (F : PCPVerifierFamily P eps) {n : ℕ} (x : P.Inst n) (hx : P.No x) :
    (F.cspAt x).No (eps n) := by
  letI := F.randFintype x
  letI := F.randNonempty x
  exact CSP.no_toBundled _ (cspOfVerifier_no (F.verifier x) () (F.soundness x hx))

/-- Logarithmic randomness gives a polynomial bound on the number of random strings:
`log₂ |Rand| ≤ C·log₂ n + C` exponentiates to `|Rand| ≤ 2^C · n^C`. -/
theorem card_rand_le_of_logRandomness (F : PCPVerifierFamily P eps)
    (h : F.HasLogarithmicRandomness) :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∀ (n : ℕ) (x : P.Inst n), 2 ≤ n →
      (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ) ≤ C * (n : ℝ) ^ p := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨(2 : ℝ) ^ C, C, Real.rpow_pos_of_pos two_pos C, hC.le, fun n x hn => ?_⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hcard : (0 : ℝ) < (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ) := by
    exact_mod_cast @Fintype.card_pos _ (F.randFintype x) (F.randNonempty x)
  have hb' := hb n x hn
  unfold randomBits PCP.logInputSize at hb'
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  rw [hmax] at hb'
  have hkey : Real.log (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ)
      ≤ C * Real.log (n : ℝ) + C * Real.log 2 := by
    have h2 := (div_le_iff₀ hlog2).mp hb'
    have h3 : (C * (Real.log (n : ℝ) / Real.log 2) + C) * Real.log 2
        = C * Real.log (n : ℝ) + C * Real.log 2 := by
      field_simp
    rwa [h3] at h2
  calc (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ)
      = Real.exp (Real.log (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ)) :=
        (Real.exp_log hcard).symm
    _ ≤ Real.exp (C * Real.log (n : ℝ) + C * Real.log 2) := Real.exp_le_exp.mpr hkey
    _ = (2 : ℝ) ^ C * (n : ℝ) ^ C := by
        rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hn0, ← Real.exp_add]
        congr 1
        ring

end PCPVerifierFamily

/-- **Implication 1 of §5, dyadic conclusion**: the Sliding Scale Conjecture
(`SlidingScaleConjecture`) yields gap-CSP hardness with uniform power-of-two alphabets.  The
reduction reads each verifier as a CSP (`PCPVerifierFamily.cspAt`), so the alphabet is
exactly `2 ^ answerBits n`. -/
theorem cspHardnessDyadic_of_slidingScale {P : SizedPromiseProblem}
    (h : SlidingScaleConjecture P) : CSPHardnessUpToPolynomialFactorsDyadic P := by
  obtain ⟨eps0, heps0, hfloor, hfam⟩ := h
  refine ⟨eps0, heps0, hfloor, fun eps hpos hlt hge => ?_⟩
  obtain ⟨F, hrand, halpha, hproof⟩ := hfam eps hpos hlt hge
  obtain ⟨C₁, p₁, hC₁, hp₁, hproofB⟩ := hproof
  obtain ⟨C₂, p₂, hC₂, hp₂, hcardB⟩ := F.card_rand_le_of_logRandomness hrand
  refine ⟨F.queryCount,
    { reduce := fun {n} x => F.cspAt x
      completeness := fun n x hx => F.cspAt_yes x hx
      soundness := fun n x hx => F.cspAt_no x hx
      sizeBound := fun n => ⌈(C₁ + C₂) * (n : ℝ) ^ (max p₁ p₂)⌉₊
      size_le := ?_
      alphabetBound := fun n => 2 ^ F.answerBits n
      alphabet_le := fun n x => le_of_eq (F.cspAt_nAlpha x) },
    F.answerBits, ⟨fun n x => F.cspAt_nAlpha x, fun n => le_rfl⟩, ?_, ?_⟩
  · -- size bound: proof length + number of random strings is polynomial
    intro n x hn
    have h1 := hproofB n x hn
    have h2 := hcardB n x hn
    have h3 := rpow_le_rpow_max hn p₁ p₂
    have h4 : (n : ℝ) ^ p₂ ≤ (n : ℝ) ^ (max p₁ p₂) := by
      rw [max_comm]
      exact rpow_le_rpow_max hn p₂ p₁
    have hcast : ((F.cspAt x).size : ℝ) ≤ (C₁ + C₂) * (n : ℝ) ^ (max p₁ p₂) := by
      rw [F.cspAt_size x]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 hC₁.le, mul_le_mul_of_nonneg_left h4 hC₂.le]
    exact nat_le_natCeil_of_cast_le hcast
  · -- alphabet bound: `2 ^ answerBits n ≤ poly(1/eps n)`
    obtain ⟨C, p, hC, hp, hA⟩ := halpha
    refine ⟨C, p, hC, hp, fun n hn hε hε1 => ?_⟩
    have := hA n hn hε hε1
    push_cast
    exact this
  · -- size bound is polynomial
    refine ⟨C₁ + C₂ + 1, max p₁ p₂, by linarith, le_trans hp₁ (le_max_left _ _),
      fun n hn => ?_⟩
    exact natCeil_rpow_le (by linarith) (le_trans hp₁ (le_max_left _ _)) hn

/-- **Implication 1 of §5**: the Sliding Scale Conjecture
(`PCP.SlidingScale.SlidingScaleConjecture`, Conjecture 2.1) implies hardness of CSP up to
polynomial factors over a polynomial-sized alphabet. -/
theorem cspHardUpToPolyFactors_of_slidingScale {P : SizedPromiseProblem}
    (h : SlidingScaleConjecture P) : CSPHardnessUpToPolynomialFactors P :=
  cspHardness_of_dyadic (cspHardnessDyadic_of_slidingScale h)

/-! ### CSP hardness ⇒ Sliding Scale (the §7 equivalence direction)

A bundled CSP whose alphabet size is exactly `2 ^ answerBits` is read back as a verifier:
the random string is a uniformly chosen test, the queries are its scope, and proof symbols
are decoded through the trivial bit-encoding `finCongr`.  This is `CSP.toVerifier`
transported through the alphabet identification, stated at the bundled level so that the
`Fin`-typed randomness space needed by `PCPVerifierFamily` comes out on the nose.
-/

namespace BundledCSP

variable {q : ℕ}

/-- The PCP verifier of a bundled CSP whose alphabet size is exactly `2 ^ answerBits`:
random strings are tests, queries are the scope, and the local predicate is the relation
read through the alphabet identification `finCongr`. -/
def toVerifierOfDyadic (B : BundledCSP q) (answerBits : ℕ) (h : B.nAlpha = 2 ^ answerBits) :
    QueryPCPVerifier Unit B.nVar answerBits q (Fin B.nTest) where
  query := fun _ t => B.scope t
  acceptLocal := fun _ t v => B.rel t fun i => finCongr h.symm (v i)
  validProof := fun _ π => ∀ t : Fin B.nTest,
    B.toCSP.Satisfies (fun p => finCongr h.symm (π p)) t

/-- The dyadic verifier's acceptance probability is the satisfied fraction of the decoded
assignment — the converse correspondence, again on the nose. -/
theorem acceptanceProb_toVerifierOfDyadic (B : BundledCSP q) (answerBits : ℕ)
    (h : B.nAlpha = 2 ^ answerBits) (π : QueryProof B.nVar answerBits) :
    (B.toVerifierOfDyadic answerBits h).acceptanceProb () π
      = B.toCSP.satFrac fun p => finCongr h.symm (π p) :=
  rfl

/-- A fully satisfying assignment, encoded through `finCongr`, is a proof the dyadic
verifier always accepts. -/
theorem toVerifierOfDyadic_accepts_of_forall (B : BundledCSP q) (answerBits : ℕ)
    (h : B.nAlpha = 2 ^ answerBits) {a : Fin B.nVar → Fin B.nAlpha}
    (ha : ∀ t, B.toCSP.Satisfies a t) :
    ∀ R : Fin B.nTest,
      (B.toVerifierOfDyadic answerBits h).accepts () (fun p => finCongr h (a p)) R :=
  fun R => ha R

/-- A value bound for the CSP is a soundness bound for the dyadic verifier. -/
theorem toVerifierOfDyadic_acceptanceProb_le (B : BundledCSP q) (answerBits : ℕ)
    (h : B.nAlpha = 2 ^ answerBits) {ε : ℝ} (hno : B.No ε)
    (π : QueryProof B.nVar answerBits) :
    (B.toVerifierOfDyadic answerBits h).acceptanceProb () π ≤ ε :=
  hno fun p => finCongr h.symm (π p)

end BundledCSP

namespace CSPReduction

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ} {q : ℕ}

/-- The verifier family of a dyadic CSP reduction: the per-instance verifiers of
`BundledCSP.toVerifierOfDyadic`, with completeness from `forall_satisfies_of_satFrac_eq_one`
and soundness from the value bound. -/
def toVerifierFamily (R : CSPReduction P eps q) (answerBits : ℕ → ℕ)
    (hdy : ∀ (n : ℕ) (x : P.Inst n), (R.reduce x).nAlpha = 2 ^ answerBits n) :
    PCPVerifierFamily P eps where
  queryCount := q
  answerBits := answerBits
  proofSize := fun x => (R.reduce x).nVar
  Rand := fun x => Fin (R.reduce x).nTest
  randFintype := fun _ => inferInstance
  randNonempty := fun x => Fin.pos_iff_nonempty.mp (R.reduce x).test_pos
  verifier := fun {n} x => (R.reduce x).toVerifierOfDyadic (answerBits n) (hdy n x)
  completeness := fun {n} x hx => by
    obtain ⟨a, ha⟩ := R.completeness n x hx
    have hall : ∀ t, (R.reduce x).toCSP.Satisfies a t :=
      CSP.forall_satisfies_of_satFrac_eq_one _
        (le_antisymm (CSP.satFrac_le_one _ a) ha)
    exact ⟨fun p => finCongr (hdy n x) (a p),
      (R.reduce x).toVerifierOfDyadic_accepts_of_forall (answerBits n) (hdy n x) hall⟩
  soundness := fun {n} x hx π =>
    (R.reduce x).toVerifierOfDyadic_acceptanceProb_le (answerBits n) (hdy n x)
      (R.soundness n x hx) π

end CSPReduction

namespace PCPVerifierFamily

variable {P : SizedPromiseProblem} {eps : ℕ → ℝ}

/-- Converse of `card_rand_le_of_logRandomness`: a polynomial bound on the number of
random strings gives logarithmic randomness (`log₂` of a polynomial is `O(log n)`). -/
theorem hasLogarithmicRandomness_of_card_le (F : PCPVerifierFamily P eps) {C p : ℝ}
    (hC : 0 < C) (hp : 0 ≤ p)
    (h : ∀ (n : ℕ) (x : P.Inst n), 2 ≤ n →
      (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ) ≤ C * (n : ℝ) ^ p) :
    F.HasLogarithmicRandomness := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set M := max (Real.log C / Real.log 2) 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hlogC : Real.log C ≤ M * Real.log 2 :=
    (div_le_iff₀ hlog2).mp (le_max_left (Real.log C / Real.log 2) 0)
  refine ⟨p + M + 1, by linarith, fun n x hn => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast hn)
  have hlogn0 : (0 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn
  have hcard : (0 : ℝ) < (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ) := by
    exact_mod_cast @Fintype.card_pos _ (F.randFintype x) (F.randNonempty x)
  have hlogcard : Real.log (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ)
      ≤ Real.log C + p * Real.log (n : ℝ) := by
    calc Real.log (@Fintype.card (F.Rand x) (F.randFintype x) : ℝ)
        ≤ Real.log (C * (n : ℝ) ^ p) := Real.log_le_log hcard (h n x hn)
      _ = Real.log C + p * Real.log (n : ℝ) := by
          rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn0 p).ne', Real.log_rpow hn0]
  unfold randomBits PCP.logInputSize
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  rw [hmax, div_le_iff₀ hlog2]
  have hexp : ((p + M + 1) * (Real.log (n : ℝ) / Real.log 2) + (p + M + 1)) * Real.log 2
      = (p + M + 1) * Real.log (n : ℝ) + (p + M + 1) * Real.log 2 := by
    field_simp
  rw [hexp]
  have hMn : 0 ≤ M * Real.log (n : ℝ) := mul_nonneg hM hlogn0.le
  have hp2 : 0 ≤ p * Real.log 2 := mul_nonneg hp hlog2.le
  nlinarith

/-- The verifier family of a dyadic CSP reduction has logarithmic randomness whenever the
reduction's size bound is polynomial (there are at most `sizeBound n` tests). -/
theorem toVerifierFamily_hasLogRandomness {q : ℕ} (R : CSPReduction P eps q)
    (answerBits : ℕ → ℕ)
    (hdy : ∀ (n : ℕ) (x : P.Inst n), (R.reduce x).nAlpha = 2 ^ answerBits n)
    (hsz : R.HasPolySize) :
    (R.toVerifierFamily answerBits hdy).HasLogarithmicRandomness := by
  obtain ⟨C, p, hC, hp, hb⟩ := hsz
  apply hasLogarithmicRandomness_of_card_le _ hC hp
  intro n x hn
  have hcard : (@Fintype.card ((R.toVerifierFamily answerBits hdy).Rand x)
      ((R.toVerifierFamily answerBits hdy).randFintype x) : ℝ)
      = ((R.reduce x).nTest : ℝ) := by
    show ((Fintype.card (Fin (R.reduce x).nTest) : ℕ) : ℝ) = ((R.reduce x).nTest : ℝ)
    norm_num
  rw [hcard]
  have h1 : ((R.reduce x).nTest : ℝ) ≤ (R.sizeBound n : ℝ) := by
    exact_mod_cast (Nat.le_add_left _ _).trans (R.size_le n x hn)
  exact h1.trans (hb n hn)

/-- The verifier family of a dyadic CSP reduction has a `poly(1/ε)` alphabet whenever the
reduction does. -/
theorem toVerifierFamily_hasPolyAlphabet {q : ℕ} (R : CSPReduction P eps q)
    (answerBits : ℕ → ℕ)
    (hdy : ∀ (n : ℕ) (x : P.Inst n), (R.reduce x).nAlpha = 2 ^ answerBits n)
    (hbits : ∀ n : ℕ, 2 ^ answerBits n ≤ R.alphabetBound n)
    (halph : R.HasPolyAlphabet) :
    (R.toVerifierFamily answerBits hdy).HasPolyAlphabet := by
  obtain ⟨C, p, hC, hp, h⟩ := halph
  refine ⟨C, p, hC, hp, fun n hn hε hε1 => ?_⟩
  have h2 : ((2 : ℝ)) ^ answerBits n ≤ (R.alphabetBound n : ℝ) := by
    exact_mod_cast hbits n
  exact h2.trans (h n hn hε hε1)

/-- The verifier family of a dyadic CSP reduction has polynomially long proofs whenever
the reduction's size bound is polynomial (there are at most `sizeBound n` variables). -/
theorem toVerifierFamily_hasPolyProofSize {q : ℕ} (R : CSPReduction P eps q)
    (answerBits : ℕ → ℕ)
    (hdy : ∀ (n : ℕ) (x : P.Inst n), (R.reduce x).nAlpha = 2 ^ answerBits n)
    (hsz : R.HasPolySize) :
    (R.toVerifierFamily answerBits hdy).HasPolyProofSize := by
  obtain ⟨C, p, hC, hp, hb⟩ := hsz
  refine ⟨C, p, hC, hp, fun n x hn => ?_⟩
  have h1 : ((R.reduce x).nVar : ℝ) ≤ (R.sizeBound n : ℝ) := by
    exact_mod_cast (Nat.le_add_right _ _).trans (R.size_le n x hn)
  exact h1.trans (hb n hn)

end PCPVerifierFamily

/-- **CSP hardness ⇒ Sliding Scale** (the direction that makes §7's remark an
equivalence): a dyadic gap-CSP reduction with polynomial size and `poly(1/ε)` alphabet is
itself a sliding-scale-shaped PCP verifier family — the test is the random string. -/
theorem slidingScale_of_cspHardnessDyadic {P : SizedPromiseProblem}
    (h : CSPHardnessUpToPolynomialFactorsDyadic P) : SlidingScaleConjecture P := by
  obtain ⟨eps0, heps0, hfloor, hred⟩ := h
  refine ⟨eps0, heps0, hfloor, fun eps hpos hlt hge => ?_⟩
  obtain ⟨q, R, answerBits, ⟨hdy, hbits⟩, halph, hsize⟩ := hred eps hpos hlt hge
  exact ⟨R.toVerifierFamily answerBits hdy,
    PCPVerifierFamily.toVerifierFamily_hasLogRandomness R answerBits hdy hsize,
    PCPVerifierFamily.toVerifierFamily_hasPolyAlphabet R answerBits hdy hbits halph,
    PCPVerifierFamily.toVerifierFamily_hasPolyProofSize R answerBits hdy hsize⟩

/-- **The §7 equivalence**: among the implications of §5, CSP over polynomial-sized
alphabet is the one known to be *equivalent* to the Sliding Scale Conjecture.

Precisely: the conjecture is equivalent to the *dyadic* CSP hardness statement, in which
the produced alphabets are powers of two of size uniform in the input size.  This is the
alphabet of a `QueryPCPVerifier`, which is why both directions round-trip exactly.  The
general statement `CSPHardnessUpToPolynomialFactors` (arbitrary per-instance alphabets)
follows from the dyadic one (`cspHardness_of_dyadic`); the converse step, padding an
arbitrary alphabet up to a uniform power of two without changing the value, is not
formalized here. -/
theorem slidingScale_iff_cspHardnessDyadic (P : SizedPromiseProblem) :
    SlidingScaleConjecture P ↔ CSPHardnessUpToPolynomialFactorsDyadic P :=
  ⟨cspHardnessDyadic_of_slidingScale, slidingScale_of_cspHardnessDyadic⟩

end

end PCP.SlidingScale
