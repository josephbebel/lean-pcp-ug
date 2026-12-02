import PCP.GoldreichSudan.Codes.BlockCode
import PCP.Composition.Soundness
import Probability.Events.Zero
import Probability.Average.Fubini

/-!
# Goldreich–Sudan §5.1–5.2 — inner verifiers for linear systems

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes §5.1 ("Problems with using a PCP directly") and §5.2
("Inner verifiers for linear systems: Definition and composition") up to and including
Proposition 5.3: Definition 5.1 of a
`(F, (p,ℓ) → (p',ℓ'), δ, γ)`-linear inner verifier, the warm-up Proposition 5.2 turning a
`(1,ℓ)`-inner verifier into a locally testable code, and Proposition 5.3 composing an outer
locally testable `F`-linear code with an inner verifier.

Lemma 5.4 (composition of two inner verifiers) is in
`PCP.GoldreichSudan.InnerVerifier.Composition` and uses the interface lemmas
`exists_close_of_rejProb_lt` and `LinearInnerVerifier.E_unique_decode` proved here.

## Modeling choices

* **`𝓛_{F,pℓ}` is `LinearConditions F (p*ℓ)` — the matrix as data, never a bare `Submodule`.**
  §5.2 says so explicitly ("specified by a matrix `M` such that `L = {x | Mx = 0}`").
  The proof of Lemma 5.5 samples "a random linear combination of the rows of `M`", and the proof
  of Lemma 5.4 must *construct* `L_{R₁}` as "the conjunction of `F`-linear conditions checked by
  `Verdict₁`" and feed it to `P₂`. With an opaque `Submodule`, `P₂(L_{R₁}, …)` would need a
  non-canonical choice of presentation and `P` would stop being a function of the data, making
  Lemma 5.4 unstatable.
* **Data and properties are split** into `LinearInnerVerifierData` and `LinearInnerVerifier`.
  Lean structure fields cannot mention derived `def`s of the same structure, and Lemma 5.4 needs
  `rejProb`, `epsilon` and `minEpsilon` as first-class definitions on the data.
* **`E` is bundled as a `→ₗ[F]`**, so that "`E` is an `F`-linear code" (Definition 5.1) is
  structural rather than a side condition.
* **`Verdict`'s query pattern and acceptance condition are `query`/`cond` data**, not an opaque
  oracle machine: Definition 5.1 requires the acceptance condition to be a conjunction of
  `F`-linear constraints on the responses, i.e. literally a `LinearConditions F (p' * ℓ')` value,
  and Lemma 5.4 has to read it off.
* **`minEpsilon` is a genuine `Finset.inf'`, not an `if`-guarded minimum.** The index set
  `{x | L.Sat (flatten x)}` is *always* nonempty because GS's linear systems are homogeneous
  (§5.1: "whenever we refer to a linear system, it will be implied that the constraints are
  homogenous"), so the zero tuple satisfies every `L` (`LinearConditions.zero_sat`).
* **The `p+1` relative distances are indexed by `Fin (p+1)`**, so `Finset.univ.sup'`'s
  nonemptiness side condition is discharged by an instance even when `p = 0`.

## Defects in §5.1–5.2 of the paper

* **Definition 5.1, soundness display**: it quantifies `X₁,…,X_p` and `Π`, then writes
  `ε(X₁,…,X_{p+1}, L, x₁,…,x_p)` — `X_{p+1}` is unbound (read `Π` for it) and `L` is free
  (prepend `∀ L`). Both repairs are made here.
* **Definition 5.1, the `ε(…)` display** has a misplaced brace around `Δ(X_i, E(x_i))`; read as
  `max_i Δ(X_i, E(x_i))/n`.
* **Definition 5.1**: "makes **at most** `p'` oracle calls" versus a fixed arity. Modeled as
  *exactly* `p'` calls; padding by repeating a query is WLOG and loses nothing, since the
  acceptance condition may ignore the repeated coordinates.
* **Definition 5.1 vs the proofs of Proposition 5.2 and Lemma 5.6**: `P`'s codomain is
  `(F^{ℓ'})^N` in Definition 5.1 but `F^N` in the proof of Proposition 5.2, and `P`'s `L`
  argument is dropped without comment at the start of the construction in the proof of Lemma 5.6.
  Definition 5.1 is taken as normative here.
* **Proposition 5.2 says the resulting code has relative distance "at most `δ/2`"; it
  must be at least.** "At most" makes the statement vacuous (every code has relative distance at
  most 1). The construction gives at least `δ/2` — one loses a factor 2 relative to `E`'s own
  distance `δ` because the `P`-part of the codeword contributes no guaranteed disagreement and
  occupies about half the length.
* **Proposition 5.2's "mapping `F^ℓ = Σ^{ℓ/ℓ'}`" presumes `ℓ' ∣ ℓ`**, which
  Definition 5.1 nowhere requires. Formalized here with message space `F^ℓ` directly, avoiding
  the artefact.
* **Definition 5.1 never requires `P(L, ·)` to be `F`-linear**, yet Propositions 5.2 and 5.3 both
  claim the resulting code is `F`-linear, which needs exactly that. It is not an oversight one
  has to patch by hypothesis: `P_add`/`P_smul` below *derive* linearity of `P` from augmented
  soundness together with linearity of the acceptance condition.
* **The proof of Proposition 5.3 says "as in the proof of Proposition 5.3"** —
  it means Proposition 5.2 (the replication trick balancing the two parts of the codeword).
* **Proposition 5.3's `M = O(Nn + 2^R m)` hides the balancing replication** of
  footnote 13; the construction here is the unbalanced one, of exact length
  `N·n + 2^R·m`, since the balancing step is literally Proposition 5.2's. The balanced version
  is in `PCP.GoldreichSudan.InnerVerifier.BalancedProp53`.

## Relation to `PCP.BSVW03.LTCFamily` and `PCP.RobustLTC.tannerProduct`

One might expect the codes Proposition 5.3 builds to be presented as Tanner products,
`Set.range encode = PCP.RobustLTC.tannerProduct G C`. Whether a Tanner constraint can see enough
of the word is not the obstruction; the shared local test is.

* *A Tanner constraint can read the relevant positions.* A
  `PCP.RobustLTC.OrderedBipartiteGraph`'s neighbourhood map is `Right → Fin t → Left`: a Tanner
  constraint reads `t` **arbitrary** positions of the whole word, not one contiguous block. That
  is exactly the shape of `Prop53.tester`, whose constraint on coins `(ω, R)` reads `p` positions
  spread across the `E`-blocks `X_{i_{ω,1}}, …, X_{i_{ω,q}}` *and* the `P`-block `Y_ω`. "Whether
  `Y_ω` is valid depends on what the other blocks encode" is precisely what a Tanner constraint
  *can* express. Moreover Definition 5.1's *augmented* soundness exists to make this
  characterization exact (it "guarantees rejection of sequences that are not obtained by the
  unique coding transformation"): by `LinearInnerVerifier.canonical_of_epsilon_eq_zero`, a word
  accepted on every coin sequence is forced to be canonical block by block, so — provided the
  outer tester exactly characterizes the outer code and every outer coordinate is queried by some
  `ω` — `Set.range (Prop53.encode …)` really does equal `{w | ∀ R, (Prop53.tester …).accepts w R}`,
  a submodule by `LinearCodewordTester.acceptedCode_isSubmodule`.
* *A single shared local test is too strong.* `tannerProduct G C` takes **one** local test
  `C : Set (Word (Fin t) Alphabet)`, shared by every right vertex. `Prop53.tester`'s condition
  `V.cond (T.cond ω) R` varies with `ω`, since `L_ω` is the outer test's condition on
  coins `ω`; distinct linear conditions cannot in general be folded into a single set of
  acceptable local views (their union accepts too much, their intersection too little).

This is why `PCP.BSVW03.LTCFamily` carries a per-coin acceptance family `accept k R` rather than
a single Tanner local test; the characterization one can hope for is the per-test one,
`Set.range encode = {w | ∀ R, tester.accepts w R}` in the `LinearCodewordTester` vocabulary.

## Main definitions

* `flatten` — the `F^{pℓ}`-view of a `p`-tuple of `F^ℓ`-vectors, i.e. GS's `(x₁,…,x_p)`
  regarded as a vector of `F^{pℓ}` on which `L` acts.
* `OracleIdx` — the `p+1` oracles `X₁,…,X_p ∈ (F^{ℓ'})^n`, `X_{p+1} ∈ (F^{ℓ'})^N` as one index
  type (Definition 5.1 and footnote 11).
* `LinearInnerVerifierData` — the triple `(E, P, Verdict)` of Definition 5.1.
* `LinearInnerVerifierData.canonical`, `view`, `accepts`, `rejProb` — the honest oracle tuple and
  the verdict machinery.
* `LinearInnerVerifierData.relDistAt`, `epsilon`, `satTuples`, `minEpsilon` — the `ε(…)` of
  Definition 5.1 and its inner minimum over satisfying tuples.
* `LinearInnerVerifier` — Definition 5.1's property bundle.
* `blockEqConditions` — "the responses in slots `t₁` and `t₂` agree", as a `LinearConditions`
  value; the replication test of the proof of Proposition 5.2.
* `Prop52.encode`, `Prop52.tester` — Proposition 5.2's code and codeword test.
* `Prop53.encode`, `Prop53.tester` — Proposition 5.3's composed code and codeword test.

## Main results

* `LinearInnerVerifierData.exists_close_of_rejProb_lt` — the contrapositive of augmented
  soundness in the form the proof of Lemma 5.4 uses.
* `LinearInnerVerifier.E_unique_decode` — GS's decoder `D₂` from the proof of Lemma 5.4, stated
  as the uniqueness fact it is used for; note the **strict** inequalities.
* `LinearInnerVerifier.E_injective`, `canonical_of_epsilon_eq_zero`, `P_add`, `P_smul` — `P` is
  automatically `F`-linear.
* `Prop52.tester_completeness`, `Prop53.tester_completeness` — perfect completeness of both
  constructions.
* `Prop52.prop52_distance`, `Prop53.prop53_distance` — the distance halves of Propositions 5.2
  and 5.3, via the `Distance helpers` section below.
* `Prop52.prop52_soundness`, `Prop53.prop53_soundness` — the rejection-probability halves.
  Proposition 5.2 is proved by the direct selector/replica argument. Proposition 5.3 is proved
  under an additional outer-query-coverage hypothesis, because the printed statement omits the
  regularity its proof needs.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## Distance helpers

The two distance bounds of Propositions 5.2 and 5.3 both re-normalize a Hamming distance along
the sum/product decomposition of `OracleIdx`: an `OracleIdx p n N`-indexed word is re-indexed as a
`Fin (p*n + N)`-word, its `E`-part splits into `p` blocks and its `P`-part is left alone. These
are the three elementary steps that decomposition needs.
`PCP.GoldreichSudan.InnerVerifier.Composition` builds the relative-distance forms on top of
them. -/

section Distance

variable {A : Type*} [DecidableEq A]

/-- Hamming distance is invariant under re-indexing the positions by an equivalence. Needed
because the composed encoding of Lemma 5.4 is a `Fin (n₁ · n₂)`-word while the paper's distance
display reasons about it as an `n₁`-block word. -/
theorem hammingDistance_congr_equiv {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] (e : I ≃ I') (x y : I' → A) :
    PCP.RobustLTC.hammingDistance (fun i => x (e i)) (fun i => y (e i))
      = PCP.RobustLTC.hammingDistance x y := by
  classical
  unfold PCP.RobustLTC.hammingDistance
  have himg : ((Finset.univ.filter fun i : I => x (e i) ≠ y (e i)).image e)
      = Finset.univ.filter fun i' : I' => x i' ≠ y i' := by
    ext i'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hi
      exact ⟨e.symm i', by simpa using hi, by simp⟩
  rw [← himg, Finset.card_image_of_injective _ e.injective]

/-- Hamming distance over a product index splits as the sum of the block distances. The
absolute-count companion of `PCP.RobustLTC.relativeDistance_prod_eq_avg_block`, used for the
minimum-distance computation of the composed encoding in Lemma 5.4. -/
theorem hammingDistance_prod_eq_sum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (x y : I × J → A) :
    PCP.RobustLTC.hammingDistance x y
      = ∑ i : I, PCP.RobustLTC.hammingDistance (fun j => x (i, j)) (fun j => y (i, j)) := by
  classical
  unfold PCP.RobustLTC.hammingDistance
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- Hamming distance over a sum index splits as the sum of the two parts' distances, the
`OracleIdx` decomposition of Definition 5.1. -/
theorem hammingDistance_sum_eq_add {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (x y : I ⊕ J → A) :
    PCP.RobustLTC.hammingDistance x y
      = PCP.RobustLTC.hammingDistance (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i))
        + PCP.RobustLTC.hammingDistance (fun j => x (Sum.inr j)) (fun j => y (Sum.inr j)) := by
  classical
  unfold PCP.RobustLTC.hammingDistance
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type]

end Distance

/-! ## Flattening a `p`-tuple of `F^ℓ`-vectors -/

/-- **GS's `(x₁,…,x_p) ∈ F^{pℓ}`** (Definition 5.1): a `p`-tuple of vectors of `F^ℓ`,
regarded as a single vector of `F^{pℓ}`, which is what a condition system `L ∈ 𝓛_{F,pℓ}` acts on.

The identification is the standard `Fin p × Fin ℓ ≃ Fin (p * ℓ)`, matching
`LinearCodewordTester.view` in `PCP.GoldreichSudan.Basic`. -/
def flatten {F : Type*} {p ℓ : ℕ} (x : Fin p → Sym F ℓ) : Fin (p * ℓ) → F :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp]
theorem flatten_zero {F : Type*} [Field F] {p ℓ : ℕ} :
    flatten (0 : Fin p → Sym F ℓ) = 0 := by
  funext i; simp [flatten]

theorem flatten_add {F : Type*} [Field F] {p ℓ : ℕ} (x y : Fin p → Sym F ℓ) :
    flatten (x + y) = flatten x + flatten y := by
  funext i; simp [flatten]

theorem flatten_smul {F : Type*} [Field F] {p ℓ : ℕ} (a : F) (x : Fin p → Sym F ℓ) :
    flatten (a • x) = a • flatten x := by
  funext i; simp [flatten]

/-- The tuples `(x₁, …, x_p)` satisfying `L`, over which Definition 5.1's inner minimum ranges.

**This `Finset` is always nonempty** because GS's linear systems are homogeneous (§5.1:
"whenever we refer to a linear system, it will be implied that the constraints are homogenous"),
so the zero tuple satisfies every `L`; see `satTuples_nonempty`. That is exactly what makes
`LinearInnerVerifierData.minEpsilon`'s `inf'` well defined without an `if`-guard. -/
def satTuples {F : Type*} [Field F] [Fintype F] {p ℓ : ℕ} (L : LinearConditions F (p * ℓ)) :
    Finset (Fin p → Sym F ℓ) := by
  classical
  exact Finset.univ.filter fun x => L.Sat (flatten x)

@[simp]
theorem mem_satTuples {F : Type*} [Field F] [Fintype F] {p ℓ : ℕ}
    {L : LinearConditions F (p * ℓ)} {x : Fin p → Sym F ℓ} :
    x ∈ satTuples L ↔ L.Sat (flatten x) := by
  classical
  unfold satTuples
  simp

theorem satTuples_nonempty {F : Type*} [Field F] [Fintype F] {p ℓ : ℕ}
    (L : LinearConditions F (p * ℓ)) : (satTuples L).Nonempty :=
  ⟨0, mem_satTuples.mpr (by simp)⟩

/-! ## Distance helpers -/

namespace Aux

variable {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
  [DecidableEq Index] [DecidableEq Alphabet]

omit [Fintype Alphabet] [DecidableEq Index] in
/-- Words at Hamming distance zero are equal. -/
theorem eq_of_hammingDistance_eq_zero {x y : PCP.RobustLTC.Word Index Alphabet}
    (h : PCP.RobustLTC.hammingDistance x y = 0) : x = y := by
  classical
  have hempty : (Finset.univ.filter fun i => x i ≠ y i) = ∅ := Finset.card_eq_zero.mp h
  funext i
  by_contra hne
  have hi : i ∈ (Finset.univ.filter fun i => x i ≠ y i) := by simp [hne]
  rw [hempty] at hi
  exact absurd hi (Finset.notMem_empty i)

omit [Fintype Alphabet] [DecidableEq Index] in
/-- Words at relative distance zero are equal. No positivity hypothesis on the index type is
needed: over an empty index type all words are equal anyway. -/
theorem eq_of_relativeDistance_eq_zero {x y : PCP.RobustLTC.Word Index Alphabet}
    (h : PCP.RobustLTC.relativeDistance x y = 0) : x = y := by
  classical
  refine eq_of_hammingDistance_eq_zero ?_
  rcases Nat.eq_zero_or_pos (Fintype.card Index) with hc | hc
  · have : IsEmpty Index := Fintype.card_eq_zero_iff.mp hc
    simp [PCP.RobustLTC.hammingDistance, Finset.univ_eq_empty]
  · have hne : ((Fintype.card Index : ℝ)) ≠ 0 := by positivity
    have := (div_eq_zero_iff.mp h).resolve_right hne
    exact_mod_cast this

/-- On a nonempty finite code, `distanceToCode` is attained by a codeword. -/
theorem exists_relativeDistance_eq_distanceToCode
    {C : Set (PCP.RobustLTC.Word Index Alphabet)}
    (r : PCP.RobustLTC.Word Index Alphabet) (hC : C.Nonempty) :
    ∃ c, c ∈ C ∧ PCP.RobustLTC.relativeDistance r c =
      PCP.RobustLTC.distanceToCode C r := by
  classical
  unfold PCP.RobustLTC.distanceToCode
  dsimp
  split
  · next hnonempty =>
      obtain ⟨c, hc, hcmin⟩ := Finset.exists_mem_eq_inf' hnonempty
        (PCP.RobustLTC.relativeDistance r)
      exact ⟨c, (Finset.mem_filter.mp hc).2, hcmin.symm⟩
  · next hempty =>
      rcases hC with ⟨c, hc⟩
      exact (hempty ⟨c, by simp [hc]⟩).elim

/-- Distance zero from a nonempty finite code means that the word belongs to the code. -/
theorem mem_of_distanceToCode_eq_zero {C : Set (PCP.RobustLTC.Word Index Alphabet)}
    {r : PCP.RobustLTC.Word Index Alphabet} (hC : C.Nonempty)
    (hzero : PCP.RobustLTC.distanceToCode C r = 0) : r ∈ C := by
  classical
  unfold PCP.RobustLTC.distanceToCode at hzero
  dsimp at hzero
  split at hzero
  · next hnonempty =>
      obtain ⟨c, hc, hcmin⟩ := Finset.exists_mem_eq_inf' hnonempty
        (PCP.RobustLTC.relativeDistance r)
      have hrel : PCP.RobustLTC.relativeDistance r c = 0 := by
        rw [← hcmin]
        exact hzero
      have hrc : r = c := eq_of_relativeDistance_eq_zero hrel
      have hcC : c ∈ C := (Finset.mem_filter.mp hc).2
      simpa [hrc] using hcC
  · next hempty =>
      rcases hC with ⟨c, hc⟩
      exact (hempty ⟨c, by simp [hc]⟩).elim

omit [Fintype Alphabet] [DecidableEq Index] in
/-- Turning an absolute minimum-distance bound `δ · |Index| ≤ Δ(x,y)` into the relative bound
`δ ≤ Δ(x,y)/|Index|`. -/
theorem le_relativeDistance_of_le_hammingDistance {δ : ℝ} (hc : 0 < Fintype.card Index)
    {x y : PCP.RobustLTC.Word Index Alphabet}
    (h : δ * (Fintype.card Index : ℝ) ≤ (PCP.RobustLTC.hammingDistance x y : ℝ)) :
    δ ≤ PCP.RobustLTC.relativeDistance x y := by
  have hcR : (0 : ℝ) < (Fintype.card Index : ℝ) := by exact_mod_cast hc
  rw [PCP.RobustLTC.relativeDistance, le_div_iff₀ hcR]
  exact h

end Aux

/-- If `min a b < a` then the minimum is attained on the right. Used to unpack Definition 5.1's
`min {δ/2, minEpsilon}` into the paper's case split. -/
theorem min_eq_right_of_min_lt {a b : ℝ} (h : min a b < a) : min a b = b := by
  rcases min_cases a b with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at h; exact absurd h (lt_irrefl a)
  · exact he

/-! ## The `p+1` oracles -/

/-- **The `p+1` oracles of Definition 5.1** (footnote 11): the
`p` "input" oracles `X₁,…,X_p ∈ (F^{ℓ'})^n` and the proof oracle `X_{p+1} ∈ (F^{ℓ'})^N`, gathered
into a single index type so that a query is one value and `Verdict`'s query function is a plain
map `Fin p' → OracleIdx p n N`. -/
abbrev OracleIdx (p n N : ℕ) := (Fin p × Fin n) ⊕ Fin N

/-- The linear identification `OracleIdx p n N ≃ Fin (p * n + N)`, used to present the codes of
Propositions 5.2 and 5.3 as `Fin`-indexed words. -/
def oracleIdxEquiv (p n N : ℕ) : OracleIdx p n N ≃ Fin (p * n + N) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin N))).trans finSumFinEquiv

/-! ## Definition 5.1: the data -/

/-- **Definition 5.1, the data part**: the triple `(E, P, Verdict)` of a
`(F, (p,ℓ) → (p',ℓ'), δ, γ)`-linear inner verifier, stripped of its completeness and soundness
requirements (which live in `LinearInnerVerifier` below, because Lean structure fields cannot
refer to derived `def`s of the same structure).

* `n`, `N` — the encoding and proof lengths ("encodings of length `n` and proofs of
  length `N`").
* `Rand` — the coin space `{0,1}^r`; kept abstract and finite rather than as bit
  strings, matching `LinearCodewordTester` in `PCP.GoldreichSudan.Basic`.
* `E : F^ℓ → (F^{ℓ'})^n`, bundled as an `F`-linear map so that "`E` is an `F`-linear
  code" is structural. Its minimum-distance requirement is `LinearInnerVerifier.E_dist`.
* `P : 𝓛_{F,pℓ} × (F^ℓ)^p → (F^{ℓ'})^N`, the proving function.
* `query`, `cond` — `Verdict`'s nonadaptive query pattern and its acceptance condition:
  for every `L` and `R`, `Verdict` makes `p'` oracle calls and its acceptance
  condition is a conjunction of `F`-linear constraints on the `p' · ℓ'` field elements read,
  i.e. literally a `LinearConditions F (p' * ℓ')` value.

Definition 5.1 says "at most `p'` oracle calls"; a fixed arity `Fin p'` is WLOG, since a verifier
making fewer calls may repeat a query and ignore the duplicate coordinates in `cond`. -/
structure LinearInnerVerifierData (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p ℓ p' ℓ' : ℕ) where
  /-- The encoding length `n` (Definition 5.1). -/
  n : ℕ
  /-- The proof length `N` (Definition 5.1). -/
  N : ℕ
  /-- The coin space, GS's `{0,1}^r` (Definition 5.1). -/
  Rand : Type
  [randFintype : Fintype Rand]
  [randNonempty : Nonempty Rand]
  /-- `E : F^ℓ → (F^{ℓ'})^n`, an `F`-linear code (Definition 5.1). -/
  E : (Fin ℓ → F) →ₗ[F] (Fin n → Sym F ℓ')
  /-- `P : 𝓛_{F,pℓ} × (F^ℓ)^p → (F^{ℓ'})^N`, the proving function (Definition 5.1). -/
  P : LinearConditions F (p * ℓ) → (Fin p → Sym F ℓ) → (Fin N → Sym F ℓ')
  /-- `Verdict`'s `p'` nonadaptive oracle calls, as a function of `L` and the coins
  (Definition 5.1). -/
  query : LinearConditions F (p * ℓ) → Rand → Fin p' → OracleIdx p n N
  /-- `Verdict`'s acceptance condition, a conjunction of `F`-linear constraints on the `p' · ℓ'`
  field elements read (Definition 5.1). -/
  cond : LinearConditions F (p * ℓ) → Rand → LinearConditions F (p' * ℓ')

attribute [instance] LinearInnerVerifierData.randFintype LinearInnerVerifierData.randNonempty

namespace LinearInnerVerifierData

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p ℓ p' ℓ' : ℕ}
variable (V : LinearInnerVerifierData F p ℓ p' ℓ')

/-- **The canonical (honest) oracle tuple** of Definition 5.1:
`(E(x₁), …, E(x_p), P(L, x₁, …, x_p))`. -/
def canonical (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ) :
    OracleIdx p V.n V.N → Sym F ℓ' :=
  Sum.elim (fun q => V.E (x q.1) q.2) (V.P L x)

/-- The `p' · ℓ'` field elements read by `Verdict` on input `L`, coins `R`, and oracles `X`
(Definition 5.1, footnote 11). -/
def view (L : LinearConditions F (p * ℓ)) (X : OracleIdx p V.n V.N → Sym F ℓ') (R : V.Rand) :
    Fin (p' * ℓ') → F :=
  fun i => X (V.query L R (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- `view` is `F`-linear in the oracle tuple, for fixed `L` and `R`. This is the formal content of
"the acceptance condition of `Verdict` is a conjunction of `F`-linear constraints on the responses
to the queries" (Definition 5.1). -/
def viewLin (L : LinearConditions F (p * ℓ)) (R : V.Rand) :
    (OracleIdx p V.n V.N → Sym F ℓ') →ₗ[F] (Fin (p' * ℓ') → F) where
  toFun X := V.view L X R
  map_add' X Y := by funext i; simp [view]
  map_smul' a X := by funext i; simp [view]

/-- `Verdict(L, R, X₁, …, X_{p+1}) = 1` (Definition 5.1). -/
def accepts (L : LinearConditions F (p * ℓ)) (R : V.Rand)
    (X : OracleIdx p V.n V.N → Sym F ℓ') : Prop :=
  (V.cond L R).Sat (V.view L X R)

/-- `Pr_R[Verdict(L, R, X₁, …, X_p, Π) = 0]` (Definition 5.1). -/
def rejProb (L : LinearConditions F (p * ℓ)) (X : OracleIdx p V.n V.N → Sym F ℓ') : ℝ :=
  Probability.eventProb fun R => ¬ V.accepts L R X

variable {V}

/-- Acceptance is closed under addition of oracle tuples: `Verdict`'s acceptance condition is a
conjunction of *homogeneous* `F`-linear constraints on the responses (§5.1, Definition 5.1). -/
theorem accepts_add (L : LinearConditions F (p * ℓ)) (R : V.Rand)
    {X Y : OracleIdx p V.n V.N → Sym F ℓ'} (hX : V.accepts L R X) (hY : V.accepts L R Y) :
    V.accepts L R (X + Y) := by
  have hlin : V.view L (X + Y) R = V.view L X R + V.view L Y R := by
    funext i; simp [view]
  unfold accepts at hX hY ⊢
  rw [hlin]
  exact LinearConditions.sat_add hX hY

/-- Acceptance is closed under scaling of the oracle tuple (Definition 5.1). -/
theorem accepts_smul (L : LinearConditions F (p * ℓ)) (R : V.Rand) (a : F)
    {X : OracleIdx p V.n V.N → Sym F ℓ'} (hX : V.accepts L R X) :
    V.accepts L R (a • X) := by
  have hlin : V.view L (a • X) R = a • V.view L X R := by
    funext i; simp [view]
  unfold accepts at hX ⊢
  rw [hlin]
  exact LinearConditions.sat_smul a hX

/-- An oracle tuple accepted on every coin sequence has rejection probability `0`. -/
theorem rejProb_eq_zero (L : LinearConditions F (p * ℓ))
    (X : OracleIdx p V.n V.N → Sym F ℓ') (h : ∀ R, V.accepts L R X) :
    V.rejProb L X = 0 :=
  le_antisymm
    (by
      refine le_trans (Probability.eventProb_mono (F := fun _ : V.Rand => False) ?_) (by simp)
      intro R hR
      exact hR (h R))
    (Probability.eventProb_nonneg _)

variable (V)

/-- The `p+1` relative distances of Definition 5.1: for `i ≤ p` the distance of `X_i` from
`E(x_i)` (normalized by `n`), and for `i = p+1` the distance of `X_{p+1}` from `P(L, x₁, …, x_p)`
(normalized by `N`).

Indexing by `Fin (p+1)` rather than by a `Finset` makes the nonemptiness side condition of
`Finset.sup'` an instance, even at `p = 0`. -/
def relDistAt (L : LinearConditions F (p * ℓ)) (X : OracleIdx p V.n V.N → Sym F ℓ')
    (x : Fin p → Sym F ℓ) : Fin (p + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ)
    (fun i : Fin p =>
      PCP.RobustLTC.relativeDistance (fun j => X (Sum.inl (i, j))) (V.E (x i)))
    (PCP.RobustLTC.relativeDistance (fun j => X (Sum.inr j)) (V.P L x))

/-- **`ε(X₁, …, X_{p+1}, L, x₁, …, x_p)`** (Definition 5.1): the maximum of the `p+1` relative
distances of `relDistAt`.

The displayed formula in Definition 5.1 has a misplaced brace around `Δ(X_i, E(x_i))`; it is read
here as `max_i Δ(X_i, E(x_i))/n`. -/
def epsilon (L : LinearConditions F (p * ℓ)) (X : OracleIdx p V.n V.N → Sym F ℓ')
    (x : Fin p → Sym F ℓ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (V.relDistAt L X x)

variable {V}

theorem relDistAt_nonneg (L : LinearConditions F (p * ℓ))
    (X : OracleIdx p V.n V.N → Sym F ℓ') (x : Fin p → Sym F ℓ) (i : Fin (p + 1)) :
    0 ≤ V.relDistAt L X x i := by
  induction i using Fin.lastCases with
  | last =>
      simp only [relDistAt, Fin.snoc_last]
      exact PCP.RobustLTC.relativeDistance_nonneg _ _
  | cast i =>
      simp only [relDistAt, Fin.snoc_castSucc]
      exact PCP.RobustLTC.relativeDistance_nonneg _ _

theorem relDistAt_le_epsilon (L : LinearConditions F (p * ℓ))
    (X : OracleIdx p V.n V.N → Sym F ℓ') (x : Fin p → Sym F ℓ) (i : Fin (p + 1)) :
    V.relDistAt L X x i ≤ V.epsilon L X x :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem epsilon_nonneg (L : LinearConditions F (p * ℓ))
    (X : OracleIdx p V.n V.N → Sym F ℓ') (x : Fin p → Sym F ℓ) :
    0 ≤ V.epsilon L X x :=
  le_trans (relDistAt_nonneg L X x 0) (relDistAt_le_epsilon L X x 0)

variable (V)

/-- **`min_{(x₁,…,x_p) ∈ L} ε(X₁, …, X_{p+1}, L, x₁, …, x_p)`** (Definition 5.1). Well defined
because `satTuples` is nonempty (homogeneity, §5.1). -/
def minEpsilon (L : LinearConditions F (p * ℓ)) (X : OracleIdx p V.n V.N → Sym F ℓ') : ℝ :=
  (satTuples L).inf' (satTuples_nonempty L) (V.epsilon L X)

end LinearInnerVerifierData

/-! ## Definition 5.1: the properties -/

/-- **Definition 5.1**: a
`(F, (p,ℓ) → (p',ℓ'), δ, γ)`-linear inner verifier.

The completeness and augmented-soundness clauses are legitimate structure fields: a linear inner
verifier is an object one *exhibits*, and §5.3 (Lemmas 5.5, 5.6) constructs one. What would be
illegitimate is taking "there exists a linear inner verifier with parameters X" as a hypothesis of
Theorem 5.7 instead of constructing it.

Two repairs to the soundness display of Definition 5.1 are built into `augmented_soundness`: the
display leaves `X_{p+1}` unbound (it means `Π`) and leaves `L` free (it must be universally
quantified). -/
structure LinearInnerVerifier (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p ℓ p' ℓ' : ℕ) (δ γ : ℝ) extends LinearInnerVerifierData F p ℓ p' ℓ' where
  /-- `δ` is a positive real (Definition 5.1). -/
  δ_pos : 0 < δ
  /-- `γ` is a positive real (Definition 5.1). -/
  γ_pos : 0 < γ
  /-- The encoding length is positive; needed for `Δ(·,·)/n` to carry information. -/
  n_pos : 0 < toLinearInnerVerifierData.n
  /-- **`E` has minimum distance at least `δ n`** (Definition 5.1). -/
  E_dist : ∀ x y : Fin ℓ → F, x ≠ y →
    δ * (toLinearInnerVerifierData.n : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        (toLinearInnerVerifierData.E x) (toLinearInnerVerifierData.E y) : ℝ)
  /-- **Completeness** (Definition 5.1): if `(x₁,…,x_p) ∈ L` then `Verdict` accepts the
  canonical oracles on every coin sequence. -/
  completeness : ∀ (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ), L.Sat (flatten x) →
    ∀ R, toLinearInnerVerifierData.accepts L R (toLinearInnerVerifierData.canonical L x)
  /-- **Augmented soundness** (Definition 5.1), with the display's unbound `X_{p+1}` read as
  `Π` and its free `L` universally quantified. -/
  augmented_soundness : ∀ (L : LinearConditions F (p * ℓ))
      (X : OracleIdx p toLinearInnerVerifierData.n toLinearInnerVerifierData.N → Sym F ℓ'),
    γ * min (δ / 2) (toLinearInnerVerifierData.minEpsilon L X) ≤
      toLinearInnerVerifierData.rejProb L X

/-! ## The two interface lemmas used by Lemma 5.4 -/

namespace LinearInnerVerifierData

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p ℓ p' ℓ' : ℕ} {δ γ : ℝ}

/-- **The contrapositive of augmented soundness**, in the form GS use in the proof of Lemma 5.4
("by the (basic) soundness of `V₂`, these `p'` sub-oracles are at relative distance at most
`p₂(R₁)/γ₂` …"). The `min {δ/2, ·}` of Definition 5.1 is exactly the paper's case split on
`p₂(R₁) < γ₂δ₂/2`: below that threshold the minimum is attained by `minEpsilon`, and the bound
becomes the usable `ε ≤ rejProb/γ`.

The literal `γ · min {δ/2, ·}` form is unusable inside a proof; this is the unpacked version
Lemma 5.4 uses. -/
theorem exists_close_of_rejProb_lt (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ)
    (L : LinearConditions F (p * ℓ)) (X : OracleIdx p V.n V.N → Sym F ℓ')
    (h : V.rejProb L X < γ * (δ / 2)) :
    ∃ x, L.Sat (flatten x) ∧ V.epsilon L X x ≤ V.rejProb L X / γ := by
  have hγ : 0 < γ := V.γ_pos
  have hsound := V.augmented_soundness L X
  have hlt : γ * min (δ / 2) (V.minEpsilon L X) < γ * (δ / 2) := lt_of_le_of_lt hsound h
  have hmin : min (δ / 2) (V.minEpsilon L X) < δ / 2 := lt_of_mul_lt_mul_left hlt hγ.le
  have hEq : min (δ / 2) (V.minEpsilon L X) = V.minEpsilon L X := min_eq_right_of_min_lt hmin
  have hbound : γ * V.minEpsilon L X ≤ V.rejProb L X := by rw [← hEq]; exact hsound
  obtain ⟨x, hx, hxeq⟩ :=
    Finset.exists_mem_eq_inf' (satTuples_nonempty L) (V.epsilon L X)
  refine ⟨x, mem_satTuples.mp hx, ?_⟩
  have : V.epsilon L X x = V.minEpsilon L X := hxeq.symm
  rw [this, le_div_iff₀ hγ]
  linarith [hbound]

end LinearInnerVerifierData

namespace LinearInnerVerifier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p ℓ p' ℓ' : ℕ} {δ γ : ℝ}

/-- `E`'s minimum-distance guarantee, in relative form: distinct messages have `E`-encodings at
relative distance at least `δ` (Definition 5.1). -/
theorem relativeDistance_E_ge (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) {x y : Fin ℓ → F}
    (hxy : x ≠ y) : δ ≤ PCP.RobustLTC.relativeDistance (V.E x) (V.E y) := by
  refine Aux.le_relativeDistance_of_le_hammingDistance ?_ ?_
  · simpa using V.n_pos
  · simpa using V.E_dist x y hxy

/-- **GS's unique decoder `D₂`** (proof of Lemma 5.4), stated as the fact it is used for: no two
distinct messages have `E`-encodings within relative distance `< δ/2` of the same word, so
"the unique `x` with `Δ(X, E(x))/n < δ/2`" is well defined.

The paper introduces `D₂` without proof. Note that **both inequalities must be strict**: with
`≤ δ/2` the conclusion is false (a word exactly halfway between two codewords at distance exactly
`δ` witnesses the failure). -/
theorem E_unique_decode (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) {x y : Fin ℓ → F}
    {X : Fin V.n → Sym F ℓ'}
    (hx : PCP.RobustLTC.relativeDistance (V.E x) X < δ / 2)
    (hy : PCP.RobustLTC.relativeDistance (V.E y) X < δ / 2) :
    x = y := by
  by_contra hne
  have hmin : δ ≤ PCP.RobustLTC.relativeDistance (V.E x) (V.E y) := V.relativeDistance_E_ge hne
  have htri := PCP.RobustLTC.relativeDistance_triangle (V.E x) X (V.E y)
  rw [PCP.RobustLTC.relativeDistance_comm X (V.E y)] at htri
  linarith

/-- `E` is injective: it is a code of positive minimum distance (Definition 5.1). -/
theorem E_injective (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) :
    Function.Injective (V.E : (Fin ℓ → F) → _) := by
  intro x y hxy
  by_contra hne
  have h := V.E_dist x y hne
  rw [hxy] at h
  simp only [PCP.RobustLTC.hammingDistance_self, Nat.cast_zero] at h
  have hn : (0 : ℝ) < (V.n : ℝ) := by exact_mod_cast V.n_pos
  nlinarith [V.δ_pos]

/-- An oracle tuple at `ε(…) = 0` from `(x₁,…,x_p)` *is* the canonical tuple. This is the
degenerate case of Definition 5.1 and the workhorse behind `P_add`/`P_smul` below. -/
theorem canonical_of_epsilon_eq_zero (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ)
    (L : LinearConditions F (p * ℓ)) (X : OracleIdx p V.n V.N → Sym F ℓ')
    (x : Fin p → Sym F ℓ) (h : V.epsilon L X x = 0) :
    X = V.canonical L x := by
  have hzero : ∀ i, V.relDistAt L X x i = 0 := fun i =>
    le_antisymm (h ▸ LinearInnerVerifierData.relDistAt_le_epsilon L X x i)
      (LinearInnerVerifierData.relDistAt_nonneg L X x i)
  funext o
  cases o with
  | inl z =>
      obtain ⟨i, j⟩ := z
      have h0 := hzero i.castSucc
      simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_castSucc] at h0
      have := congrFun (Aux.eq_of_relativeDistance_eq_zero h0) j
      simpa [LinearInnerVerifierData.canonical] using this
  | inr j =>
      have h0 := hzero (Fin.last p)
      simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_last] at h0
      have := congrFun (Aux.eq_of_relativeDistance_eq_zero h0) j
      simpa [LinearInnerVerifierData.canonical] using this

/-- **`P(L, ·)` is automatically additive.**

Definition 5.1 never requires the proving function `P` to be `F`-linear,
yet Propositions 5.2 and 5.3 both assert that the code they build is `F`-linear, which needs
exactly that. It is not a missing hypothesis: linearity of `P(L, ·)` on the solution set of `L`
*follows* from augmented soundness. Since the acceptance condition is a conjunction of
homogeneous `F`-linear constraints on the responses, the sum of two accepted oracle
tuples is accepted on every coin sequence, so its rejection probability is `0`; augmented
soundness then forces `ε(…) = 0` for some `z ∈ L`, and `E`'s injectivity identifies `z` with
`x + y`. -/
theorem P_add (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) (L : LinearConditions F (p * ℓ))
    {x y : Fin p → Sym F ℓ} (hx : L.Sat (flatten x)) (hy : L.Sat (flatten y)) :
    V.P L (x + y) = V.P L x + V.P L y := by
  set X : OracleIdx p V.n V.N → Sym F ℓ' := V.canonical L x + V.canonical L y with hX
  have hacc : ∀ R, V.accepts L R X :=
    fun R => LinearInnerVerifierData.accepts_add L R (V.completeness L x hx R)
      (V.completeness L y hy R)
  have hrej : V.rejProb L X = 0 := LinearInnerVerifierData.rejProb_eq_zero L X hacc
  have hlt : V.rejProb L X < γ * (δ / 2) := by
    rw [hrej]; have := V.δ_pos; have := V.γ_pos; positivity
  obtain ⟨z, hz, hzle⟩ := LinearInnerVerifierData.exists_close_of_rejProb_lt V L X hlt
  have hze : V.epsilon L X z = 0 :=
    le_antisymm (by rw [hrej] at hzle; simpa using hzle)
      (LinearInnerVerifierData.epsilon_nonneg L X z)
  have hcan : X = V.canonical L z := V.canonical_of_epsilon_eq_zero L X z hze
  have hzx : z = x + y := by
    funext i
    refine V.E_injective ?_
    funext j
    have := congrFun hcan (Sum.inl (i, j))
    simp only [hX, LinearInnerVerifierData.canonical, Sum.elim_inl, Pi.add_apply] at this
    simp only [Pi.add_apply, map_add]
    exact this.symm
  funext j
  have := congrFun hcan (Sum.inr j)
  simp only [hX, LinearInnerVerifierData.canonical, Sum.elim_inr, Pi.add_apply] at this
  rw [hzx] at this
  exact this.symm

/-- **`P(L, ·)` is automatically homogeneous.** See `P_add` for the argument; this is the scalar
half of the same derivation. -/
theorem P_smul (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) (L : LinearConditions F (p * ℓ))
    (a : F) {x : Fin p → Sym F ℓ} (hx : L.Sat (flatten x)) :
    V.P L (a • x) = a • V.P L x := by
  set X : OracleIdx p V.n V.N → Sym F ℓ' := a • V.canonical L x with hX
  have hacc : ∀ R, V.accepts L R X :=
    fun R => LinearInnerVerifierData.accepts_smul L R a (V.completeness L x hx R)
  have hrej : V.rejProb L X = 0 := LinearInnerVerifierData.rejProb_eq_zero L X hacc
  have hlt : V.rejProb L X < γ * (δ / 2) := by
    rw [hrej]; have := V.δ_pos; have := V.γ_pos; positivity
  obtain ⟨z, hz, hzle⟩ := LinearInnerVerifierData.exists_close_of_rejProb_lt V L X hlt
  have hze : V.epsilon L X z = 0 :=
    le_antisymm (by rw [hrej] at hzle; simpa using hzle)
      (LinearInnerVerifierData.epsilon_nonneg L X z)
  have hcan : X = V.canonical L z := V.canonical_of_epsilon_eq_zero L X z hze
  have hzx : z = a • x := by
    funext i
    refine V.E_injective ?_
    funext j
    have := congrFun hcan (Sum.inl (i, j))
    simp only [hX, LinearInnerVerifierData.canonical, Sum.elim_inl, Pi.smul_apply] at this
    simp only [Pi.smul_apply, map_smul]
    exact this.symm
  funext j
  have := congrFun hcan (Sum.inr j)
  simp only [hX, LinearInnerVerifierData.canonical, Sum.elim_inr, Pi.smul_apply] at this
  rw [hzx] at this
  exact this.symm

end LinearInnerVerifier

/-! ## Two auxiliary condition systems -/

/-- **`L = F^ℓ`, "satisfied by every vector"** (proof of Proposition 5.2): the condition system
whose matrix is zero. -/
def trivialConditions (F : Type*) [Field F] (m : ℕ) : LinearConditions F m := ⟨0⟩

@[simp]
theorem trivialConditions_sat (F : Type*) [Field F] {m : ℕ} (x : Fin m → F) :
    (trivialConditions F m).Sat x := by
  simp [trivialConditions, LinearConditions.Sat]

/-- **The replication test's condition** (proof of Proposition 5.2, "testing that `(X_{j₁})_i =
(X_{j₂})_i`"), as a `LinearConditions` value on the `p' · ℓ'` field elements read: the responses
in query slots `t₁` and `t₂` agree.

Every row of the matrix repeats one of the `ℓ'` scalar equations `z_{t₁,s} = z_{t₂,s}`; the
redundancy is harmless and keeps the matrix square, as `LinearConditions` requires
(§5.2). -/
def blockEqConditions (F : Type*) [Field F] (p' ℓ' : ℕ) (t₁ t₂ : Fin p') :
    LinearConditions F (p' * ℓ') :=
  ⟨Matrix.of fun r c =>
    (if c = finProdFinEquiv (t₁, (finProdFinEquiv.symm r).2) then (1 : F) else 0) -
    (if c = finProdFinEquiv (t₂, (finProdFinEquiv.symm r).2) then (1 : F) else 0)⟩

theorem blockEqConditions_mulVec (F : Type*) [Field F] {p' ℓ' : ℕ} (t₁ t₂ : Fin p')
    (z : Fin (p' * ℓ') → F) (r : Fin (p' * ℓ')) :
    (blockEqConditions F p' ℓ' t₁ t₂).matrix.mulVec z r =
      z (finProdFinEquiv (t₁, (finProdFinEquiv.symm r).2)) -
        z (finProdFinEquiv (t₂, (finProdFinEquiv.symm r).2)) := by
  simp [blockEqConditions, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem blockEqConditions_sat_iff (F : Type*) [Field F] {p' ℓ' : ℕ} (t₁ t₂ : Fin p')
    (z : Fin (p' * ℓ') → F) :
    (blockEqConditions F p' ℓ' t₁ t₂).Sat z ↔
      ∀ s : Fin ℓ', z (finProdFinEquiv (t₁, s)) = z (finProdFinEquiv (t₂, s)) := by
  constructor
  · intro h s
    have hr := congrFun h (finProdFinEquiv (t₁, s))
    rw [blockEqConditions_mulVec] at hr
    simpa [sub_eq_zero] using hr
  · intro h
    funext r
    rw [blockEqConditions_mulVec]
    simp [h]

/-! ## Proposition 5.2: a linear inner verifier yields a locally testable code -/

namespace Prop52

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ℓ p' ℓ' : ℕ} {δ γ : ℝ}

/-- The condition system fed to the inner verifier throughout Proposition 5.2: `L = F^ℓ`,
satisfied by every vector (proof of Proposition 5.2). -/
abbrev Ltriv (ℓ : ℕ) (F : Type*) [Field F] : LinearConditions F (1 * ℓ) :=
  trivialConditions F (1 * ℓ)

/-- **Proposition 5.2's codeword, before re-indexing** (proof of Proposition 5.2):
`(E(x), …, E(x), P(L, x))` with `E(x)` replicated `k` times. GS takes `k = ⌈N/n⌉`; carrying `k` as
a parameter subject to `N ≤ k·n` and `2 ≤ k` is the same thing without the ceiling arithmetic. -/
def raw (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (x : Fin ℓ → F) :
    OracleIdx k V.n V.N → Sym F ℓ' :=
  Sum.elim (fun z : Fin k × Fin V.n => V.E x z.2) (V.P (Ltriv ℓ F) (fun _ => x))

/-- Proposition 5.2's encoding `E' : F^ℓ → Σ^{k·n+N}` (proof of Proposition 5.2). -/
def encode (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (x : Fin ℓ → F) :
    Fin (k * V.n + V.N) → Sym F ℓ' :=
  fun i => raw V k x ((oracleIdxEquiv k V.n V.N).symm i)

@[simp]
theorem encode_apply_equiv (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (x : Fin ℓ → F)
    (z : OracleIdx k V.n V.N) :
    encode V k x (oracleIdxEquiv k V.n V.N z) = raw V k x z := by
  simp [encode]

/-- **The coin space of Proposition 5.2's test**: a bit selecting which of the
two tests to run, then a position `i ∈ [n]` and two replica indices `j₁, j₂ ∈ [k]` for the
replication test, then a replica index and the inner verifier's coins for the emulated test. -/
abbrev Rand52 (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) : Type :=
  Bool × (Fin V.n × Fin k × Fin k) × (Fin k × V.Rand)

/-- Re-indexing the inner verifier's oracle calls: its single input oracle is replaced by replica
`js`, and its proof oracle by the `P`-part of the new codeword (proof of Proposition 5.2). -/
def remap (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (js : Fin k) :
    OracleIdx 1 V.n V.N → OracleIdx k V.n V.N :=
  Sum.elim (fun z : Fin 1 × Fin V.n => Sum.inl (js, z.2)) Sum.inr

theorem raw_remap (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (x : Fin ℓ → F)
    (js : Fin k) (w : OracleIdx 1 V.n V.N) :
    raw V k x (remap V k js w) = V.canonical (Ltriv ℓ F) (fun _ => x) w := by
  cases w with
  | inl z => simp [raw, remap, LinearInnerVerifierData.canonical]
  | inr j => simp [raw, remap, LinearInnerVerifierData.canonical]

/-- The `p'` query positions of Proposition 5.2's test. Slots `t₁` and `t₂`
carry the replication test; every other slot repeats slot `t₂`, which is the padding recorded as
WLOG for Definition 5.1's "at most `p'` oracle calls". -/
def query (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (t₁ _t₂ : Fin p') :
    Rand52 V k → Fin p' → Fin (k * V.n + V.N) :=
  fun R t => oracleIdxEquiv k V.n V.N
    (if R.1 then Sum.inl ((if t = t₁ then R.2.1.2.1 else R.2.1.2.2), R.2.1.1)
     else remap V k R.2.2.1 (V.query (Ltriv ℓ F) R.2.2.2 t))

/-- The linear condition checked by Proposition 5.2's test (proof of Proposition 5.2). -/
def cond (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (t₁ t₂ : Fin p') :
    Rand52 V k → LinearConditions F (p' * ℓ') :=
  fun R => if R.1 then blockEqConditions F p' ℓ' t₁ t₂ else V.cond (Ltriv ℓ F) R.2.2.2

/-- **Proposition 5.2's codeword test**: with probability `1/2` check that
the `k` replicas of `E(x)` agree at a random position, and otherwise run the inner verifier's own
test against a randomly chosen replica.

The two branches are equiprobable because the selector is one uniform `Bool`. -/
def tester (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (t₁ t₂ : Fin p') :
    LinearCodewordTester F (k * V.n + V.N) ℓ' p' (Rand52 V k) where
  query := query V k t₁ t₂
  cond := cond V k t₁ t₂

/-- **Perfect completeness of Proposition 5.2's test**. -/
theorem tester_completeness (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (t₁ t₂ : Fin p')
    (x : Fin ℓ → F) (R : Rand52 V k) :
    (tester V k t₁ t₂).accepts (encode V k x) R := by
  obtain ⟨sel, ⟨i, j₁, j₂⟩, ⟨js, R₂⟩⟩ := R
  cases sel
  · -- The emulated inner-verifier test.
    have hview : (tester V k t₁ t₂).view (encode V k x) (false, (i, j₁, j₂), (js, R₂))
        = V.view (Ltriv ℓ F) (V.canonical (Ltriv ℓ F) (fun _ => x)) R₂ := by
      funext idx
      simp [LinearCodewordTester.view, tester, query, LinearInnerVerifierData.view, raw_remap]
    have hc : (tester V k t₁ t₂).cond (false, (i, j₁, j₂), (js, R₂)) = V.cond (Ltriv ℓ F) R₂ := rfl
    have hgoal := V.completeness (Ltriv ℓ F) (fun _ => x) (trivialConditions_sat F _) R₂
    unfold LinearInnerVerifierData.accepts at hgoal
    show ((tester V k t₁ t₂).cond _).Sat ((tester V k t₁ t₂).view (encode V k x) _)
    rw [hc, hview]
    exact hgoal
  · -- The replication test.
    have hc : (tester V k t₁ t₂).cond (true, (i, j₁, j₂), (js, R₂))
        = blockEqConditions F p' ℓ' t₁ t₂ := rfl
    show ((tester V k t₁ t₂).cond _).Sat ((tester V k t₁ t₂).view (encode V k x) _)
    rw [hc, blockEqConditions_sat_iff]
    intro s
    simp [LinearCodewordTester.view, tester, query, raw]

/-- **Proposition 5.2's code is `F`-linear** ("a linear locally-testable
code"). Definition 5.1 does not require `P(L, ·)` to be linear, so this rests on
`LinearInnerVerifier.P_add`/`P_smul`, which derive that from augmented soundness. -/
theorem encode_linear (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (c d : F)
    (x y : Fin ℓ → F) :
    encode V k (c • x + d • y) = c • encode V k x + d • encode V k y := by
  have hP : V.P (Ltriv ℓ F) (fun _ => c • x + d • y)
      = c • V.P (Ltriv ℓ F) (fun _ => x) + d • V.P (Ltriv ℓ F) (fun _ => y) := by
    have hsplit : (fun _ : Fin 1 => c • x + d • y)
        = c • (fun _ : Fin 1 => x) + d • (fun _ : Fin 1 => y) := by
      funext t; simp
    rw [hsplit, V.P_add (Ltriv ℓ F) (trivialConditions_sat F _) (trivialConditions_sat F _),
      V.P_smul (Ltriv ℓ F) c (trivialConditions_sat F _),
      V.P_smul (Ltriv ℓ F) d (trivialConditions_sat F _)]
  funext idx
  rcases hz : (oracleIdxEquiv k V.n V.N).symm idx with z | j
  · simp [encode, raw, hz]
  · simp [encode, raw, hz, hP]

/-- **The relative distance of Proposition 5.2's code is at least `δ/2`**.

Proposition 5.2 states the bound as "relative distance **at most** `δ/2`", which is vacuous and
must read "at least". The factor `2` comes from the length balancing: the `E`-part has `k·n`
coordinates and contributes at least `k·δ·n` disagreements, while the `P`-part contributes
nothing that is guaranteed and has `N ≤ k·n` coordinates.

The proof reindexes by `oracleIdxEquiv`, decomposes Hamming distance over the sum/product carrier,
and applies `LinearInnerVerifier.E_dist` to every replica. -/
theorem prop52_distance (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (hk : 0 < k)
    (hkN : V.N ≤ k * V.n) {x y : Fin ℓ → F} (hxy : x ≠ y) :
    δ / 2 ≤ PCP.RobustLTC.relativeDistance (encode V k x) (encode V k y) := by
  classical
  have hreindex :
      PCP.RobustLTC.hammingDistance (encode V k x) (encode V k y) =
        PCP.RobustLTC.hammingDistance (raw V k x) (raw V k y) :=
    hammingDistance_congr_equiv (oracleIdxEquiv k V.n V.N).symm (raw V k x) (raw V k y)
  have hsplit :
      PCP.RobustLTC.hammingDistance (raw V k x) (raw V k y) =
        PCP.RobustLTC.hammingDistance
            (fun z : Fin k × Fin V.n => raw V k x (Sum.inl z))
            (fun z : Fin k × Fin V.n => raw V k y (Sum.inl z)) +
          PCP.RobustLTC.hammingDistance
            (fun z : Fin V.N => raw V k x (Sum.inr z))
            (fun z : Fin V.N => raw V k y (Sum.inr z)) :=
    hammingDistance_sum_eq_add (raw V k x) (raw V k y)
  have hprod :
      PCP.RobustLTC.hammingDistance
          (fun z : Fin k × Fin V.n => raw V k x (Sum.inl z))
          (fun z : Fin k × Fin V.n => raw V k y (Sum.inl z)) =
        k * PCP.RobustLTC.hammingDistance (V.E x) (V.E y) := by
    rw [hammingDistance_prod_eq_sum]
    simp [raw, Finset.sum_const]
  have hraw :
      k * PCP.RobustLTC.hammingDistance (V.E x) (V.E y) ≤
        PCP.RobustLTC.hammingDistance (raw V k x) (raw V k y) := by
    rw [hsplit, hprod]
    omega
  have hrawR :
      (k : ℝ) * (δ * (V.n : ℝ)) ≤
        (PCP.RobustLTC.hammingDistance (raw V k x) (raw V k y) : ℝ) := by
    calc
      (k : ℝ) * (δ * (V.n : ℝ)) ≤
          (k : ℝ) * (PCP.RobustLTC.hammingDistance (V.E x) (V.E y) : ℝ) :=
        mul_le_mul_of_nonneg_left (V.E_dist x y hxy) (Nat.cast_nonneg k)
      _ = (k * PCP.RobustLTC.hammingDistance (V.E x) (V.E y) : ℕ) := by
        norm_num
      _ ≤ (PCP.RobustLTC.hammingDistance (raw V k x) (raw V k y) : ℝ) := by
        exact_mod_cast hraw
  have hkn : 0 < k * V.n := Nat.mul_pos hk V.n_pos
  have htotal : 0 < k * V.n + V.N := lt_of_lt_of_le hkn (Nat.le_add_right _ _)
  have hdenomNat : k * V.n + V.N ≤ 2 * (k * V.n) := by omega
  have hdenomR : ((k * V.n + V.N : ℕ) : ℝ) ≤ 2 * ((k : ℝ) * (V.n : ℝ)) := by
    exact_mod_cast hdenomNat
  unfold PCP.RobustLTC.relativeDistance
  rw [hreindex, Fintype.card_fin, le_div_iff₀ (by exact_mod_cast htotal :
    (0 : ℝ) < (k * V.n + V.N : ℕ))]
  calc
    δ / 2 * (k * V.n + V.N : ℕ) ≤ δ / 2 * (2 * ((k : ℝ) * (V.n : ℝ))) :=
      mul_le_mul_of_nonneg_left hdenomR (div_nonneg (le_of_lt V.δ_pos) (by norm_num))
    _ = (k : ℝ) * (δ * (V.n : ℝ)) := by ring
    _ ≤ (PCP.RobustLTC.hammingDistance (raw V k x) (raw V k y) : ℝ) := hrawR

/-- A received word of Proposition 5.2 reindexed on `OracleIdx k n N`: the
`(replica, position)` data part and the proof part, as used in the soundness proof. -/
def rawWord (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (w : Fin (k * V.n + V.N) → Sym F ℓ') : OracleIdx k V.n V.N → Sym F ℓ' :=
  fun z => w (oracleIdxEquiv k V.n V.N z)

/-- The replication error of a received word: the probability, over a uniform position `i` and
replica pair `(j₁, j₂)`, that replicas `j₁` and `j₂` disagree at `i`. -/
def replicationError (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (w : Fin (k * V.n + V.N) → Sym F ℓ') : ℝ :=
  Probability.avg (fun z : Fin V.n × Fin k × Fin k =>
    if rawWord V k w (Sum.inl (z.2.1, z.1)) =
        rawWord V k w (Sum.inl (z.2.2, z.1)) then 0 else 1)

/-- The inner error of a received word: the inner verifier's rejection probability on
`L = F^ℓ`, averaged over a uniformly chosen replica together with the shared proof part. -/
def innerError (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (w : Fin (k * V.n + V.N) → Sym F ℓ') : ℝ :=
  Probability.avg (fun js : Fin k =>
    V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)))

/-- The relative distance between replicas `js` and `j` of a received word. -/
def replicaDistance (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (w : Fin (k * V.n + V.N) → Sym F ℓ') (js j : Fin k) : ℝ :=
  PCP.RobustLTC.relativeDistance
    (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
    (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))

theorem accepts_true_iff (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (t₁ t₂ : Fin p') (ht : t₁ ≠ t₂) (w : Fin (k * V.n + V.N) → Sym F ℓ')
    (i : Fin V.n) (j₁ j₂ : Fin k) (js : Fin k) (R : V.Rand) :
    (tester V k t₁ t₂).accepts w (true, (i, j₁, j₂), (js, R)) ↔
      rawWord V k w (Sum.inl (j₁, i)) = rawWord V k w (Sum.inl (j₂, i)) := by
  change (blockEqConditions F p' ℓ' t₁ t₂).Sat
      ((tester V k t₁ t₂).view w (true, (i, j₁, j₂), (js, R))) ↔ _
  rw [blockEqConditions_sat_iff]
  constructor
  · intro h
    funext s
    simpa [LinearCodewordTester.view, tester, query, rawWord, Ne.symm ht] using h s
  · intro h s
    simpa [LinearCodewordTester.view, tester, query, rawWord, Ne.symm ht] using congrFun h s

theorem accepts_false_iff (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (t₁ t₂ : Fin p') (w : Fin (k * V.n + V.N) → Sym F ℓ')
    (i : Fin V.n) (j₁ j₂ : Fin k) (js : Fin k) (R : V.Rand) :
    (tester V k t₁ t₂).accepts w (false, (i, j₁, j₂), (js, R)) ↔
      V.accepts (Ltriv ℓ F) R (fun z => rawWord V k w (remap V k js z)) := by
  change (V.cond (Ltriv ℓ F) R).Sat
      ((tester V k t₁ t₂).view w (false, (i, j₁, j₂), (js, R))) ↔ _
  rw [show (V.accepts (Ltriv ℓ F) R
      (fun z => rawWord V k w (remap V k js z))) =
      (V.cond (Ltriv ℓ F) R).Sat
        (V.view (Ltriv ℓ F) (fun z => rawWord V k w (remap V k js z)) R) by rfl]
  have hview : (tester V k t₁ t₂).view w (false, (i, j₁, j₂), (js, R)) =
      V.view (Ltriv ℓ F) (fun z => rawWord V k w (remap V k js z)) R := by
    funext z
    simp [LinearCodewordTester.view, tester, query, rawWord,
      LinearInnerVerifierData.view]
  rw [hview]

theorem tester_rejProb_selector_split (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (t₁ t₂ : Fin p') (w : Fin (k * V.n + V.N) → Sym F ℓ') :
    (tester V k t₁ t₂).rejProb w =
      (1 / 2 : ℝ) * Probability.eventProb (fun z :
          (Fin V.n × Fin k × Fin k) × (Fin k × V.Rand) =>
        ¬ (tester V k t₁ t₂).accepts w (true, z.1, z.2)) +
      (1 / 2 : ℝ) * Probability.eventProb (fun z :
          (Fin V.n × Fin k × Fin k) × (Fin k × V.Rand) =>
        ¬ (tester V k t₁ t₂).accepts w (false, z.1, z.2)) := by
  unfold LinearCodewordTester.rejProb
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.avg
  rw [Fintype.sum_bool]
  norm_num [Fintype.card_bool]
  ring

theorem replication_branch_eq (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (hk : 0 < k) (t₁ t₂ : Fin p') (ht : t₁ ≠ t₂)
    (w : Fin (k * V.n + V.N) → Sym F ℓ') :
    Probability.eventProb (fun z :
          (Fin V.n × Fin k × Fin k) × (Fin k × V.Rand) =>
        ¬ (tester V k t₁ t₂).accepts w (true, z.1, z.2)) =
      Probability.avg (fun z : Fin V.n × Fin k × Fin k =>
        if rawWord V k w (Sum.inl (z.2.1, z.1)) =
            rawWord V k w (Sum.inl (z.2.2, z.1)) then 0 else 1) := by
  classical
  letI : Nonempty (Fin k × V.Rand) :=
    ⟨⟨⟨0, hk⟩, Classical.choice inferInstance⟩⟩
  rw [Probability.eventProb_prod_eq_avg_right]
  apply congrArg Probability.avg
  funext z
  change Probability.eventProb (fun b : Fin k × V.Rand =>
      ¬ (tester V k t₁ t₂).accepts w (true, z, b)) = _
  have hconst (b : Fin k × V.Rand) :
      (¬ (tester V k t₁ t₂).accepts w (true, z, b)) ↔
        ¬ (rawWord V k w (Sum.inl (z.2.1, z.1)) =
          rawWord V k w (Sum.inl (z.2.2, z.1))) :=
    not_congr (accepts_true_iff V k t₁ t₂ ht w z.1 z.2.1 z.2.2 b.1 b.2)
  simp_rw [hconst]
  rw [Probability.eventProb_const]
  simp only [Probability.propIndicator]
  by_cases h : rawWord V k w (Sum.inl (z.2.1, z.1)) =
      rawWord V k w (Sum.inl (z.2.2, z.1))
  · simp [h]
  · simp [h]

theorem inner_branch_eq (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (hk : 0 < k) (t₁ t₂ : Fin p') (w : Fin (k * V.n + V.N) → Sym F ℓ') :
    Probability.eventProb (fun z :
          (Fin V.n × Fin k × Fin k) × (Fin k × V.Rand) =>
        ¬ (tester V k t₁ t₂).accepts w (false, z.1, z.2)) =
      Probability.avg (fun js : Fin k =>
        V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q))) := by
  classical
  letI : Nonempty (Fin k × V.Rand) :=
    ⟨⟨⟨0, hk⟩, Classical.choice inferInstance⟩⟩
  letI : Nonempty (Fin V.n × Fin k × Fin k) :=
    ⟨⟨⟨0, V.n_pos⟩, ⟨0, hk⟩, ⟨0, hk⟩⟩⟩
  rw [Probability.eventProb_prod_eq_avg_right]
  change Probability.avg (fun z : Fin V.n × Fin k × Fin k =>
      Probability.eventProb (fun b : Fin k × V.Rand =>
        ¬ (tester V k t₁ t₂).accepts w (false, z, b))) = _
  let G : ℝ := Probability.avg (fun js : Fin k =>
    V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)))
  have hA (z : Fin V.n × Fin k × Fin k) :
      Probability.eventProb (fun b : Fin k × V.Rand =>
        ¬ (tester V k t₁ t₂).accepts w (false, z, b)) = G := by
    rw [Probability.eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext js
    change Probability.eventProb (fun R : V.Rand =>
        ¬ (tester V k t₁ t₂).accepts w (false, z, (js, R))) = _
    have hfalse (R : V.Rand) :
        (¬ (tester V k t₁ t₂).accepts w (false, z, (js, R))) ↔
          ¬ V.accepts (Ltriv ℓ F) R
            (fun q => rawWord V k w (remap V k js q)) :=
      not_congr (accepts_false_iff V k t₁ t₂ w z.1 z.2.1 z.2.2 js R)
    simp_rw [hfalse]
    rfl
  calc
    Probability.avg (fun z : Fin V.n × Fin k × Fin k =>
        Probability.eventProb (fun b : Fin k × V.Rand =>
          ¬ (tester V k t₁ t₂).accepts w (false, z, b))) =
        Probability.avg (fun _ : Fin V.n × Fin k × Fin k => G) := by
          apply congrArg Probability.avg
          funext z
          exact hA z
    _ = G := Probability.avg_const G
    _ = Probability.avg (fun js : Fin k =>
        V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q))) := rfl

theorem tester_rejProb_eq_half_add (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (hk : 0 < k) (t₁ t₂ : Fin p') (ht : t₁ ≠ t₂)
    (w : Fin (k * V.n + V.N) → Sym F ℓ') :
    (tester V k t₁ t₂).rejProb w =
      (1 / 2 : ℝ) * replicationError V k w +
        (1 / 2 : ℝ) * innerError V k w := by
  rw [tester_rejProb_selector_split V k t₁ t₂ w,
    replication_branch_eq V k hk t₁ t₂ ht w,
    inner_branch_eq V k hk t₁ t₂ w]
  rfl

theorem branch_errors_le_twice_rej (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ)
    (hk : 0 < k) (t₁ t₂ : Fin p') (ht : t₁ ≠ t₂)
    (w : Fin (k * V.n + V.N) → Sym F ℓ') :
    replicationError V k w ≤ 2 * (tester V k t₁ t₂).rejProb w ∧
      innerError V k w ≤ 2 * (tester V k t₁ t₂).rejProb w := by
  classical
  letI : Nonempty (Fin V.n × Fin k × Fin k) :=
    ⟨⟨⟨0, V.n_pos⟩, ⟨0, hk⟩, ⟨0, hk⟩⟩⟩
  have hrep : 0 ≤ replicationError V k w := by
    rw [show replicationError V k w =
      Probability.eventProb (fun z : (Fin V.n × Fin k × Fin k) × (Fin k × V.Rand) =>
        ¬ (tester V k t₁ t₂).accepts w (true, z.1, z.2)) by
      simp [replicationError, replication_branch_eq V k hk t₁ t₂ ht w]]
    exact Probability.eventProb_nonneg _
  have hinner : 0 ≤ innerError V k w := by
    rw [show innerError V k w =
      Probability.eventProb (fun z : (Fin V.n × Fin k × Fin k) × (Fin k × V.Rand) =>
        ¬ (tester V k t₁ t₂).accepts w (false, z.1, z.2)) by
      simp [innerError, inner_branch_eq V k hk t₁ t₂ w]]
    exact Probability.eventProb_nonneg _
  have htotal := tester_rejProb_eq_half_add V k hk t₁ t₂ ht w
  constructor <;> nlinarith

theorem relativeDistance_eq_avg_disagreement {I A : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq A] (x y : I → A) :
    PCP.RobustLTC.relativeDistance x y =
      Probability.avg (fun i : I => if x i = y i then 0 else 1) := by
  classical
  unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance Probability.avg
  simp only [Finset.card_filter]
  have hsum :
      (∑ i : I, if x i = y i then (0 : ℝ) else 1) =
        ((∑ i : I, if x i ≠ y i then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    calc
      (∑ i : I, if x i = y i then (0 : ℝ) else 1) =
          ∑ i : I, ((if x i ≠ y i then (1 : ℕ) else 0 : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h : x i = y i <;> simp [h]
      _ = ((∑ i : I, if x i ≠ y i then (1 : ℕ) else 0 : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
  rw [hsum]

theorem replication_avg_eq_pairwise_distance
    (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (hk : 0 < k)
    (w : Fin (k * V.n + V.N) → Sym F ℓ') :
    Probability.avg (fun z : Fin V.n × Fin k × Fin k =>
        if rawWord V k w (Sum.inl (z.2.1, z.1)) =
            rawWord V k w (Sum.inl (z.2.2, z.1)) then 0 else 1) =
      Probability.avg (fun z : Fin k × Fin k =>
        PCP.RobustLTC.relativeDistance
          (fun i : Fin V.n => rawWord V k w (Sum.inl (z.1, i)))
          (fun i : Fin V.n => rawWord V k w (Sum.inl (z.2, i)))) := by
  classical
  letI : Nonempty (Fin V.n) := ⟨⟨0, V.n_pos⟩⟩
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let f : Fin V.n → (Fin k × Fin k) → ℝ := fun i z =>
    if rawWord V k w (Sum.inl (z.1, i)) =
        rawWord V k w (Sum.inl (z.2, i)) then 0 else 1
  change Probability.avg (fun z : Fin V.n × (Fin k × Fin k) => f z.1 z.2) = _
  rw [Probability.avg_prod_eq_avg_avg]
  rw [Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext i
  rw [relativeDistance_eq_avg_disagreement]

theorem exists_le_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a, f a ≤ Probability.avg f := by
  classical
  obtain ⟨a, ha, hEq⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty :
    (Finset.univ : Finset α).Nonempty) f
  refine ⟨a, ?_⟩
  have hmin : ∀ b : α, f a ≤ f b := by
    intro b
    rw [← hEq]
    exact Finset.inf'_le _ (Finset.mem_univ b)
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  unfold Probability.avg
  rw [le_div_iff₀ hcard]
  calc
    f a * (Fintype.card α : ℝ) = ∑ _b : α, f a := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b : α, f b := Finset.sum_le_sum fun b _hb => hmin b

theorem exists_replica_cost_le
    (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (hk : 0 < k)
    (t₁ t₂ : Fin p') (w : Fin (k * V.n + V.N) → Sym F ℓ') :
    ∃ js : Fin k,
      V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) +
          Probability.avg (fun j : Fin k =>
            PCP.RobustLTC.relativeDistance
              (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
              (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))) ≤
        Probability.avg (fun js : Fin k =>
          V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q))) +
          Probability.avg (fun z : Fin k × Fin k =>
            PCP.RobustLTC.relativeDistance
              (fun i : Fin V.n => rawWord V k w (Sum.inl (z.1, i)))
              (fun i : Fin V.n => rawWord V k w (Sum.inl (z.2, i)))) := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let f : Fin k → ℝ := fun js =>
    V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) +
      Probability.avg (fun j : Fin k =>
        PCP.RobustLTC.relativeDistance
          (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
          (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i))))
  obtain ⟨js, hjs⟩ := exists_le_avg f
  refine ⟨js, ?_⟩
  calc
    f js ≤ Probability.avg f := hjs
    _ = Probability.avg (fun js : Fin k =>
          V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q))) +
        Probability.avg (fun js : Fin k =>
          Probability.avg (fun j : Fin k =>
            PCP.RobustLTC.relativeDistance
              (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
              (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i))))) := by
      dsimp [f]
      rw [Probability.avg_add]
    _ = Probability.avg (fun js : Fin k =>
          V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q))) +
        Probability.avg (fun z : Fin k × Fin k =>
          PCP.RobustLTC.relativeDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (z.1, i)))
            (fun i : Fin V.n => rawWord V k w (Sum.inl (z.2, i)))) := by
      rw [← Probability.avg_prod_eq_avg_avg]

theorem exists_close_replica_of_small_rej
    (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (hk : 0 < k)
    (hkN : V.N ≤ k * V.n) (t₁ t₂ : Fin p') (ht : t₁ ≠ t₂)
    (w : Fin (k * V.n + V.N) → Sym F ℓ')
    (hsmall : (tester V k t₁ t₂).rejProb w < γ * (δ / 8)) :
    ∃ js : Fin k, ∃ x : Fin 1 → Sym F ℓ,
      V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) +
          Probability.avg (fun j : Fin k => replicaDistance V k w js j) ≤
        4 * (tester V k t₁ t₂).rejProb w ∧
      (Ltriv ℓ F).Sat (flatten x) ∧
      V.epsilon (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) x ≤
        V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) / γ := by
  classical
  letI : Nonempty (Fin V.n × Fin k × Fin k) :=
    ⟨⟨⟨0, V.n_pos⟩, ⟨0, hk⟩, ⟨0, hk⟩⟩⟩
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin k × Fin k) :=
    ⟨⟨⟨0, hk⟩, ⟨0, hk⟩⟩⟩
  have hbranches := branch_errors_le_twice_rej V k hk t₁ t₂ ht w
  obtain ⟨js, hcost⟩ := exists_replica_cost_le V k hk t₁ t₂ w
  have hcost' :
      V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) +
          Probability.avg (fun j : Fin k => replicaDistance V k w js j) ≤
        4 * (tester V k t₁ t₂).rejProb w := by
    have hpair :
        Probability.avg (fun z : Fin k × Fin k =>
          PCP.RobustLTC.relativeDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (z.1, i)))
            (fun i : Fin V.n => rawWord V k w (Sum.inl (z.2, i)))) =
          replicationError V k w := by
      symm
      exact replication_avg_eq_pairwise_distance V k hk w
    have hright :
        Probability.avg (fun js : Fin k =>
            V.rejProb (Ltriv ℓ F)
              (fun q => rawWord V k w (remap V k js q))) +
            Probability.avg (fun z : Fin k × Fin k =>
              PCP.RobustLTC.relativeDistance
                (fun i : Fin V.n => rawWord V k w (Sum.inl (z.1, i)))
                (fun i : Fin V.n => rawWord V k w (Sum.inl (z.2, i)))) ≤
          4 * (tester V k t₁ t₂).rejProb w := by
      rw [hpair]
      change innerError V k w + replicationError V k w ≤
        4 * (tester V k t₁ t₂).rejProb w
      nlinarith [hbranches.1, hbranches.2]
    have hsel := hcost
    have hsel' :
        V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) +
            Probability.avg (fun j : Fin k => replicaDistance V k w js j) ≤
          Probability.avg (fun js : Fin k =>
            V.rejProb (Ltriv ℓ F)
              (fun q => rawWord V k w (remap V k js q))) +
            Probability.avg (fun z : Fin k × Fin k =>
              PCP.RobustLTC.relativeDistance
                (fun i : Fin V.n => rawWord V k w (Sum.inl (z.1, i)))
                (fun i : Fin V.n => rawWord V k w (Sum.inl (z.2, i)))) := by
      simpa [replicaDistance] using hsel
    exact hsel'.trans hright
  have hinner_nonneg :
      0 ≤ V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) := by
    unfold LinearInnerVerifierData.rejProb
    exact Probability.eventProb_nonneg _
  have hinner_lt :
      V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q)) < γ * (δ / 2) := by
    have hcost_nonneg : 0 ≤ Probability.avg (fun j : Fin k => replicaDistance V k w js j) := by
      apply Probability.avg_nonneg
      intro j
      exact PCP.RobustLTC.relativeDistance_nonneg _ _
    nlinarith [hcost', hsmall, V.δ_pos, V.γ_pos]
  obtain ⟨x, hx, heps⟩ :=
    LinearInnerVerifierData.exists_close_of_rejProb_lt V (Ltriv ℓ F)
      (fun q => rawWord V k w (remap V k js q)) hinner_lt
  exact ⟨js, x, hcost', hx, heps⟩

theorem selected_blocks_close
    (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (hk : 0 < k)
    (js : Fin k) (w : Fin (k * V.n + V.N) → Sym F ℓ')
    (x : Fin 1 → Sym F ℓ) (rho : ℝ)
    (heps : V.epsilon (Ltriv ℓ F)
      (fun q => rawWord V k w (remap V k js q)) x ≤ rho) :
    Probability.avg (fun j : Fin k =>
        PCP.RobustLTC.relativeDistance
          (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
          (V.E (x 0))) ≤
        Probability.avg (fun j : Fin k => replicaDistance V k w js j) + rho ∧
      PCP.RobustLTC.relativeDistance
        (fun j : Fin V.N => rawWord V k w (Sum.inr j))
        (V.P (Ltriv ℓ F) (fun _ : Fin 1 => x 0)) ≤ rho := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hx0 : x = (fun _ : Fin 1 => x 0) := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    simp [hi]
  have hE0 :
      PCP.RobustLTC.relativeDistance
          (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
          (V.E (x 0)) ≤ rho := by
    have h := LinearInnerVerifierData.relDistAt_le_epsilon
      (Ltriv ℓ F)
      (fun q => rawWord V k w (remap V k js q)) x (0 : Fin (1 + 1))
    have h' := h.trans heps
    simpa [LinearInnerVerifierData.relDistAt, remap, rawWord] using h'
  have hP0 :
      PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V k w (Sum.inr j))
          (V.P (Ltriv ℓ F) (fun _ : Fin 1 => x 0)) ≤ rho := by
    have h := LinearInnerVerifierData.relDistAt_le_epsilon
      (Ltriv ℓ F)
      (fun q => rawWord V k w (remap V k js q)) x (Fin.last 1)
    have h' := h.trans heps
    have hPraw :
        PCP.RobustLTC.relativeDistance
            (fun j : Fin V.N => rawWord V k w (Sum.inr j))
            (V.P (Ltriv ℓ F) x) ≤ rho := by
      simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_last] at h'
      simpa [remap, rawWord] using h'
    rw [hx0] at hPraw
    exact hPraw
  have hpoint : ∀ j : Fin k,
      PCP.RobustLTC.relativeDistance
          (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
          (V.E (x 0)) ≤ replicaDistance V k w js j + rho := by
    intro j
    have htri := PCP.RobustLTC.relativeDistance_triangle
      (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
      (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
      (V.E (x 0))
    calc
      PCP.RobustLTC.relativeDistance
          (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
          (V.E (x 0)) ≤
          PCP.RobustLTC.relativeDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
            (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i))) +
          PCP.RobustLTC.relativeDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
            (V.E (x 0)) := htri
      _ = replicaDistance V k w js j +
          PCP.RobustLTC.relativeDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
            (V.E (x 0)) := by
        unfold replicaDistance
        rw [PCP.RobustLTC.relativeDistance_comm]
      _ ≤ replicaDistance V k w js j + rho :=
        calc
          replicaDistance V k w js j +
              PCP.RobustLTC.relativeDistance
                (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
                (V.E (x 0)) =
              PCP.RobustLTC.relativeDistance
                (fun i : Fin V.n => rawWord V k w (Sum.inl (js, i)))
                (V.E (x 0)) + replicaDistance V k w js j := by
                  rw [add_comm]
          _ ≤ rho + replicaDistance V k w js j :=
            add_le_add_left hE0 _
          _ = replicaDistance V k w js j + rho := by rw [add_comm]
  constructor
  · calc
      Probability.avg (fun j : Fin k =>
          PCP.RobustLTC.relativeDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
            (V.E (x 0))) ≤
          Probability.avg (fun j : Fin k => replicaDistance V k w js j + rho) :=
        Probability.avg_le_avg hpoint
      _ = Probability.avg (fun j : Fin k => replicaDistance V k w js j) + rho := by
        rw [Probability.avg_add, Probability.avg_const]
  · exact hP0

theorem global_distance_le
    (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (hk : 0 < k)
    (hkN : V.N ≤ k * V.n) (w : Fin (k * V.n + V.N) → Sym F ℓ')
    (x : Fin ℓ → F) (B : ℝ)
    (hE : Probability.avg (fun j : Fin k =>
      PCP.RobustLTC.relativeDistance
        (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i))) (V.E x)) ≤ B)
    (hP : PCP.RobustLTC.relativeDistance
      (fun j : Fin V.N => rawWord V k w (Sum.inr j))
      (V.P (Ltriv ℓ F) (fun _ : Fin 1 => x)) ≤ B) :
    PCP.RobustLTC.relativeDistance w (encode V k x) ≤ B := by
  classical
  let e := oracleIdxEquiv k V.n V.N
  have hreindex :
      PCP.RobustLTC.relativeDistance w (encode V k x) =
        PCP.RobustLTC.relativeDistance (rawWord V k w) (raw V k x) := by
    unfold PCP.RobustLTC.relativeDistance
    have hham := hammingDistance_congr_equiv e (w) (encode V k x)
    rw [← hham, Fintype.card_congr e]
    have hw : (fun i : OracleIdx k V.n V.N => w (e i)) = rawWord V k w := by
      funext i
      rfl
    have hx : (fun i : OracleIdx k V.n V.N => encode V k x (e i)) = raw V k x := by
      funext i
      simpa [e] using encode_apply_equiv V k x i
    rw [hw, hx]
  have hsplit := hammingDistance_sum_eq_add (rawWord V k w) (raw V k x)
  have hprod :
      PCP.RobustLTC.hammingDistance
          (fun z : Fin k × Fin V.n => rawWord V k w (Sum.inl z))
          (fun z : Fin k × Fin V.n => raw V k x (Sum.inl z)) =
        ∑ j : Fin k, PCP.RobustLTC.hammingDistance
          (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
          (fun i : Fin V.n => raw V k x (Sum.inl (j, i))) :=
    hammingDistance_prod_eq_sum _ _
  have hsumE :
      ∑ j : Fin k,
          (PCP.RobustLTC.hammingDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i))) (V.E x) : ℝ) ≤
        (k : ℝ) * B * (V.n : ℝ) := by
    have havgE := hE
    unfold Probability.avg at havgE
    simp only [Fintype.card_fin] at havgE
    unfold PCP.RobustLTC.relativeDistance at havgE
    simp only [Fintype.card_fin] at havgE
    have hsumDiv :
        (∑ j : Fin k,
          (PCP.RobustLTC.hammingDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i))) (V.E x) : ℝ) /
            (V.n : ℝ)) ≤ B * (k : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ))] at havgE
      exact havgE
    have hn : (0 : ℝ) < (V.n : ℝ) := by exact_mod_cast V.n_pos
    calc
      ∑ j : Fin k,
          (PCP.RobustLTC.hammingDistance
            (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i))) (V.E x) : ℝ) =
          (V.n : ℝ) * ∑ j : Fin k,
            (PCP.RobustLTC.hammingDistance
              (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i))) (V.E x) : ℝ) /
              (V.n : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        field_simp [ne_of_gt hn]
      _ ≤ (V.n : ℝ) * (B * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumDiv hn.le
      _ = (k : ℝ) * B * (V.n : ℝ) := by ring
  have hproof :
      (PCP.RobustLTC.hammingDistance
        (fun j : Fin V.N => rawWord V k w (Sum.inr j))
        (fun j : Fin V.N => raw V k x (Sum.inr j)) : ℝ) ≤
        B * (V.N : ℝ) := by
    rcases Nat.eq_zero_or_pos V.N with hN | hN
    · have hcardN : Fintype.card (Fin V.N) = 0 := by
        simpa using hN
      letI : IsEmpty (Fin V.N) := Fintype.card_eq_zero_iff.mp hcardN
      simp [PCP.RobustLTC.hammingDistance, hN]
    · have hp := hP
      unfold PCP.RobustLTC.relativeDistance at hp
      simp only [Fintype.card_fin] at hp
      rw [div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < (V.N : ℝ))] at hp
      simpa [raw] using hp
  have hcount :
      (PCP.RobustLTC.hammingDistance (rawWord V k w) (raw V k x) : ℝ) ≤
        B * (k * V.n + V.N : ℕ) := by
    have hsplitR :
        (PCP.RobustLTC.hammingDistance (rawWord V k w) (raw V k x) : ℝ) =
          (PCP.RobustLTC.hammingDistance
            (fun z : Fin k × Fin V.n => rawWord V k w (Sum.inl z))
            (fun z : Fin k × Fin V.n => raw V k x (Sum.inl z)) : ℝ) +
          (PCP.RobustLTC.hammingDistance
            (fun j : Fin V.N => rawWord V k w (Sum.inr j))
            (fun j : Fin V.N => raw V k x (Sum.inr j)) : ℝ) := by
      exact_mod_cast hsplit
    have hprodR :
        (PCP.RobustLTC.hammingDistance
            (fun z : Fin k × Fin V.n => rawWord V k w (Sum.inl z))
            (fun z : Fin k × Fin V.n => raw V k x (Sum.inl z)) : ℝ) =
          ∑ j : Fin k,
            (PCP.RobustLTC.hammingDistance
              (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
              (fun i : Fin V.n => raw V k x (Sum.inl (j, i))) : ℝ) := by
      exact_mod_cast hprod
    calc
      (PCP.RobustLTC.hammingDistance (rawWord V k w) (raw V k x) : ℝ) =
          (∑ j : Fin k,
            (PCP.RobustLTC.hammingDistance
              (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i)))
              (fun i : Fin V.n => raw V k x (Sum.inl (j, i))) : ℝ)) +
            (PCP.RobustLTC.hammingDistance
              (fun j : Fin V.N => rawWord V k w (Sum.inr j))
              (fun j : Fin V.N => raw V k x (Sum.inr j)) : ℝ) := by
        rw [hsplitR, hprodR]
      _ ≤ (k : ℝ) * B * (V.n : ℝ) + B * (V.N : ℝ) :=
        add_le_add (by simpa [raw] using hsumE) hproof
      _ = B * (k * V.n + V.N : ℕ) := by
        norm_num
        ring
  rw [hreindex]
  unfold PCP.RobustLTC.relativeDistance
  have hcard : Fintype.card (OracleIdx k V.n V.N) = k * V.n + V.N := by
    simp [OracleIdx]
  rw [hcard]
  rw [div_le_iff₀ (by exact_mod_cast
    (Nat.mul_pos hk V.n_pos : 0 < k * V.n) |>.trans_le (Nat.le_add_right _ _) :
      (0 : ℝ) < (k * V.n + V.N : ℕ))]
  exact hcount

theorem relativeDistance_le_one_of_finite {I A : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq A] (x y : I → A) :
    PCP.RobustLTC.relativeDistance x y ≤ 1 := by
  classical
  unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
  rcases Nat.eq_zero_or_pos (Fintype.card I) with hc | hc
  · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp hc
    simp
  · have hcR : (0 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast hc
    rw [div_le_one hcR]
    have hcard := Finset.card_filter_le (Finset.univ : Finset I)
      (fun i => x i ≠ y i)
    simpa [Finset.card_univ] using (by exact_mod_cast hcard :
      ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℝ) ≤
        (Fintype.card I : ℝ))

/-- **The rejection bound of Proposition 5.2**.
The proof splits the selector, selects a replica by the complete finite average, applies augmented
soundness to its shared proof, and normalizes the resulting E/proof block distances. -/
theorem prop52_soundness (V : LinearInnerVerifier F 1 ℓ p' ℓ' δ γ) (k : ℕ) (hk : 0 < k)
    (hkN : V.N ≤ k * V.n) (t₁ t₂ : Fin p') (ht : t₁ ≠ t₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin (k * V.n + V.N) → Sym F ℓ',
      c * γ * PCP.RobustLTC.distanceToCode (Set.range (encode V k)) w
        ≤ (tester V k t₁ t₂).rejProb w := by
  let c : ℝ := min (δ / 16) (1 / (16 * (γ + 1)))
  have hgamma1 : 0 < γ + 1 := by linarith [V.γ_pos]
  have hc_pos : 0 < c := by
    dsimp [c]
    have hden : 0 < (16 : ℝ) * (γ + 1) := mul_pos (by norm_num) hgamma1
    have hdelta16 : 0 < δ / 16 := by linarith [V.δ_pos]
    exact lt_min hdelta16 (one_div_pos.mpr hden)
  refine ⟨c, hc_pos, ?_⟩
  have hc_delta : c ≤ δ / 16 := by
    dsimp [c]
    exact min_le_left _ _
  have hc_gamma : c ≤ 1 / (16 * (γ + 1)) := by
    dsimp [c]
    exact min_le_right _ _
  intro w
  let r : ℝ := (tester V k t₁ t₂).rejProb w
  let D : ℝ := PCP.RobustLTC.distanceToCode (Set.range (encode V k)) w
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    unfold LinearCodewordTester.rejProb
    exact Probability.eventProb_nonneg _
  by_cases hsmall : r < γ * (δ / 8)
  · obtain ⟨js, x, hcost, hx, heps⟩ :=
      exists_close_replica_of_small_rej V k hk hkN t₁ t₂ ht w (by simpa [r] using hsmall)
    let inner : ℝ :=
      V.rejProb (Ltriv ℓ F) (fun q => rawWord V k w (remap V k js q))
    let pair : ℝ := Probability.avg (fun j : Fin k => replicaDistance V k w js j)
    have hcost' : inner + pair ≤ 4 * r := by
      simpa [inner, pair, r] using hcost
    have hpair_nonneg : 0 ≤ pair := by
      dsimp [pair]
      apply Probability.avg_nonneg
      intro j
      exact PCP.RobustLTC.relativeDistance_nonneg _ _
    have hinner_nonneg : 0 ≤ inner := by
      dsimp [inner]
      unfold LinearInnerVerifierData.rejProb
      exact Probability.eventProb_nonneg _
    have hinner_le : inner ≤ 4 * r := by linarith [hcost', hpair_nonneg]
    let B : ℝ := pair + inner / γ
    have hB_le : B ≤ 4 * r + 4 * r / γ := by
      have hdiv := div_le_div_of_nonneg_right hinner_le (le_of_lt V.γ_pos)
      dsimp [B]
      linarith [hcost', hdiv]
    have hblocks := selected_blocks_close V k hk js w x (inner / γ) (by
      simpa [inner] using heps)
    have hE : Probability.avg (fun j : Fin k =>
        PCP.RobustLTC.relativeDistance
          (fun i : Fin V.n => rawWord V k w (Sum.inl (j, i))) (V.E (x 0))) ≤ B := by
      simpa [B, pair, inner, replicaDistance] using hblocks.1
    have hproof0 :
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V k w (Sum.inr j))
          (V.P (Ltriv ℓ F) (fun _ : Fin 1 => x 0)) ≤ B := by
      have hB_lower : inner / γ ≤ B := by
        dsimp [B]
        linarith [hpair_nonneg]
      exact (by
        have := hblocks.2
        exact this.trans hB_lower)
    have hglobal := global_distance_le V k hk hkN w (x 0) B hE hproof0
    have hD_le : D ≤ B := by
      have hcode : D ≤ PCP.RobustLTC.relativeDistance w (encode V k (x 0)) := by
        dsimp [D]
        exact PCP.RobustLTC.distanceToCode_le ⟨x 0, rfl⟩
      exact hcode.trans (by simpa [D] using hglobal)
    have hD_bound : D ≤ 4 * r + 4 * r / γ := hD_le.trans hB_le
    have hcg_nonneg : 0 ≤ c * γ := mul_nonneg hc_pos.le V.γ_pos.le
    have hmul := mul_le_mul_of_nonneg_left hD_bound hcg_nonneg
    have hident : c * γ * (4 * r + 4 * r / γ) = 4 * c * (γ + 1) * r := by
      field_simp [ne_of_gt V.γ_pos]
    have hcoef : 4 * c * (γ + 1) ≤ 1 := by
      have hmulc := mul_le_mul_of_nonneg_right hc_gamma hgamma1.le
      have hcancel : (1 / (16 * (γ + 1))) * (γ + 1) = (1 / 16 : ℝ) := by
        field_simp [ne_of_gt hgamma1]
      nlinarith
    have hmulr : 4 * c * (γ + 1) * r ≤ r := by
      calc
        4 * c * (γ + 1) * r ≤ 1 * r :=
          mul_le_mul_of_nonneg_right hcoef hr_nonneg
        _ = r := by ring
    dsimp [D, r] at hmul ⊢
    rw [hident] at hmul
    exact hmul.trans hmulr
  · have hlarge : γ * (δ / 8) ≤ r := le_of_not_gt hsmall
    have hD_one : D ≤ 1 := by
      have hcode : D ≤ PCP.RobustLTC.relativeDistance w (encode V k (0 : Fin ℓ → F)) := by
        dsimp [D]
        exact PCP.RobustLTC.distanceToCode_le ⟨0, rfl⟩
      exact hcode.trans (relativeDistance_le_one_of_finite w (encode V k (0 : Fin ℓ → F)))
    have hmul := mul_le_mul_of_nonneg_left hD_one (mul_nonneg hc_pos.le V.γ_pos.le)
    have hcd : c * γ ≤ γ * (δ / 16) := by
      have h := mul_le_mul_of_nonneg_right hc_delta V.γ_pos.le
      nlinarith
    have hthreshold : γ * (δ / 16) ≤ γ * (δ / 8) := by
      have : δ / 16 ≤ δ / 8 := by nlinarith [V.δ_pos]
      exact mul_le_mul_of_nonneg_left this V.γ_pos.le
    dsimp [D, r] at hmul ⊢
    have hmul' : c * γ * PCP.RobustLTC.distanceToCode
        (Set.range (encode V k)) w ≤ c * γ := by
      simpa using hmul
    exact hmul'.trans (hcd.trans (hthreshold.trans hlarge))

end Prop52

/-! ## Proposition 5.3: composing an outer code with an inner verifier -/

namespace Prop53

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K Nout b q p a : ℕ} {δ γ : ℝ}
variable {RandOut : Type} [Fintype RandOut]

/-- The index type of Proposition 5.3's composed codeword: one `E`-block per
outer coordinate, and one `P`-block per outer random string. -/
abbrev ComposedIdx (Nout n : ℕ) (RandOut : Type) (N : ℕ) :=
  (Fin Nout × Fin n) ⊕ (RandOut × Fin N)

/-- Re-indexing `ComposedIdx` as `Fin M` with `M = N·n + 2^R·m`, GS's `M = O(Nn + 2^R m)`
(Proposition 5.3) before the balancing replication of footnote 13. -/
def composedIdxEquiv (Nout n : ℕ) (RandOut : Type) [Fintype RandOut] (N : ℕ) :
    ComposedIdx Nout n RandOut N ≃ Fin (Nout * n + Fintype.card RandOut * N) :=
  (Equiv.sumCongr finProdFinEquiv
      (((Fintype.equivFin RandOut).prodCongr (Equiv.refl (Fin N))).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- A received flat word reindexed on Proposition 5.3's two physical carriers. -/
def rawWord (V : LinearInnerVerifier F q b p a δ γ)
    (w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a) :
    ComposedIdx Nout V.n RandOut V.N → Sym F a :=
  fun z => w (composedIdxEquiv Nout V.n RandOut V.N z)

/-- **Proposition 5.3's codeword, before re-indexing** (proof of Proposition 5.3):
`(E(y₁), …, E(y_N); P(L_ω, y_{i_{ω,1}}, …, y_{i_{ω,q}})_{ω ∈ {0,1}^R})` where `y = C(x)`.

**This is the construction that forces `LinearCodewordTester.cond` (and hence
`LinearConditions`) to be structural data**: the condition `L_ω` handed to `P` is *read off* the
outer tester's acceptance condition on coins `ω`. With an opaque acceptance predicate there is
nothing to hand to `P`. -/
def raw (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (x : Fin K → F) :
    ComposedIdx Nout V.n RandOut V.N → Sym F a :=
  Sum.elim (fun z => V.E (C.encode x z.1) z.2)
    (fun z => V.P (T.cond z.1) (fun t => C.encode x (T.query z.1 t)) z.2)

/-- Proposition 5.3's encoding `Σ^K → Σ'^M`, of exact block length
`M = N·n + 2^R·m`. GS write `M = O(Nn + 2^R m)` because footnote 13's balancing replication —
which is literally Proposition 5.2's trick, attributed in the proof of Proposition 5.3 to
"Proposition 5.3" itself — is applied afterwards; the construction here is the unbalanced one. -/
def encode (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (x : Fin K → F) :
    Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a :=
  fun i => raw C T V x ((composedIdxEquiv Nout V.n RandOut V.N).symm i)

/-- Proposition 5.3's encoding as a heterogeneous block code, retaining the outer field-symbol
message carrier and the inner verifier's output blocks. -/
def composedBlockCode (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) :
    BlockCode F a K (Nout * V.n + Fintype.card RandOut * V.N) where
  encode := encode C T V

@[simp]
theorem encode_apply_equiv (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (x : Fin K → F)
    (z : ComposedIdx Nout V.n RandOut V.N) :
    encode C T V x (composedIdxEquiv Nout V.n RandOut V.N z) = raw C T V x z := by
  simp [encode]

/-- Re-indexing the inner verifier's oracle calls on outer coins `ω`: its `q` input oracles become
the `E`-blocks at the outer test's query positions, and its proof oracle becomes the `P`-block
belonging to `ω` (proof of Proposition 5.3). -/
def remap (T : LinearCodewordTester F Nout b q RandOut) (V : LinearInnerVerifier F q b p a δ γ)
    (ω : RandOut) : OracleIdx q V.n V.N → ComposedIdx Nout V.n RandOut V.N :=
  Sum.elim (fun z : Fin q × Fin V.n => Sum.inl (T.query ω z.1, z.2)) (fun j => Sum.inr (ω, j))

theorem raw_remap (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (x : Fin K → F) (ω : RandOut)
    (w : OracleIdx q V.n V.N) :
    raw C T V x (remap T V ω w)
      = V.canonical (T.cond ω) (fun t => C.encode x (T.query ω t)) w := by
  cases w with
  | inl z => simp [raw, remap, LinearInnerVerifierData.canonical]
  | inr j => simp [raw, remap, LinearInnerVerifierData.canonical]

/-- **Proposition 5.3's composed codeword test** (proof of Proposition 5.3): pick outer coins `ω`,
determine `(i_{ω,1}, …, i_{ω,q}, L_ω)`, and run the inner verifier on input `L_ω` with oracle
access to the `E`-blocks at those positions and the `P`-block of `ω`. -/
def tester (T : LinearCodewordTester F Nout b q RandOut) (V : LinearInnerVerifier F q b p a δ γ) :
    LinearCodewordTester F (Nout * V.n + Fintype.card RandOut * V.N) a p (RandOut × V.Rand) where
  query := fun R t =>
    composedIdxEquiv Nout V.n RandOut V.N (remap T V R.1 (V.query (T.cond R.1) R.2 t))
  cond := fun R => V.cond (T.cond R.1) R.2

/-- One composed test is exactly the inner test on the outer tester's selected blocks. -/
theorem tester_accepts_iff (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ)
    (w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a)
    (ω : RandOut) (R : V.Rand) :
    (tester T V).accepts w (ω, R) ↔
      V.accepts (T.cond ω) R (fun z => rawWord V w (remap T V ω z)) := by
  rfl

/-- Proposition 5.3's composed rejection probability is the outer average of the local
inner-verifier rejection probabilities. -/
theorem tester_rejProb_eq_avg_localRej [Nonempty RandOut]
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ)
    (w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a) :
    (tester T V).rejProb w =
      Probability.avg (fun omega : RandOut =>
        V.rejProb (T.cond omega)
          (fun z => rawWord V w (remap T V omega z))) := by
  classical
  unfold LinearCodewordTester.rejProb LinearInnerVerifierData.rejProb Probability.eventProb
  rw [← Probability.avg_prod_eq_avg_avg]
  apply congrArg Probability.avg
  funext R
  have hiff := tester_accepts_iff T V w R.1 R.2
  by_cases hT : (tester T V).accepts w R
  · have hV := hiff.mp hT
    simp [hT, hV]
  · have hV : ¬V.accepts (T.cond R.1) R.2
        (fun z => rawWord V w (remap T V R.1 z)) := fun h => hT (hiff.mpr h)
    simp [hT, hV]

/-- **Perfect completeness of Proposition 5.3's composed test**: if the outer
tester accepts `C(x)` on every coin sequence, the composed tester accepts `encode C T V x` on
every coin sequence. -/
theorem tester_completeness (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut) (V : LinearInnerVerifier F q b p a δ γ)
    (x : Fin K → F) (hT : ∀ ω, T.accepts (C.encode x) ω) (R : RandOut × V.Rand) :
    (tester T V).accepts (encode C T V x) R := by
  obtain ⟨ω, R₂⟩ := R
  have hflat : flatten (fun t => C.encode x (T.query ω t)) = T.view (C.encode x) ω := by
    funext i; rfl
  have hsat : (T.cond ω).Sat (flatten (fun t => C.encode x (T.query ω t))) := by
    rw [hflat]; exact hT ω
  have hview : (tester T V).view (encode C T V x) (ω, R₂)
      = V.view (T.cond ω) (V.canonical (T.cond ω) (fun t => C.encode x (T.query ω t))) R₂ := by
    funext idx
    simp [LinearCodewordTester.view, tester, LinearInnerVerifierData.view, raw_remap]
  have hc : (tester T V).cond (ω, R₂) = V.cond (T.cond ω) R₂ := rfl
  have hgoal := V.completeness (T.cond ω) (fun t => C.encode x (T.query ω t)) hsat R₂
  unfold LinearInnerVerifierData.accepts at hgoal
  show ((tester T V).cond _).Sat ((tester T V).view (encode C T V x) _)
  rw [hc, hview]
  exact hgoal

/-- **Linearity of Proposition 5.3's composed code**.  The input blocks use
linearity of `C` and `E`.  For a proof block, perfect completeness puts both genuine outer query
tuples in the homogeneous condition `T.cond omega`, so `P_add` and `P_smul` apply. -/
theorem composedBlockCode_isBlockLinearCode
    (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ)
    (hC : BlockCode.IsBlockLinearCode C)
    (hT : T.PerfectCompleteness C.codewords) :
    BlockCode.IsBlockLinearCode (composedBlockCode C T V) := by
  intro c d x y
  funext i
  let z := (composedIdxEquiv Nout V.n RandOut V.N).symm i
  change raw C T V (c • x + d • y) z =
    c • raw C T V x z + d • raw C T V y z
  cases z with
  | inl z =>
      obtain ⟨j, s⟩ := z
      have hCj := congrFun (hC c d x y) j
      simp only [raw, Sum.elim_inl]
      rw [hCj]
      change V.E (c • C.encode x j + d • C.encode y j) s =
        (c • V.E (C.encode x j) + d • V.E (C.encode y j)) s
      rw [map_add, map_smul, map_smul]
  | inr z =>
      obtain ⟨omega, j⟩ := z
      let X : Fin q → Sym F b := fun t => C.encode x (T.query omega t)
      let Y : Fin q → Sym F b := fun t => C.encode y (T.query omega t)
      have hX : (T.cond omega).Sat (flatten X) := by
        have hx := hT (C.encode x) ⟨x, rfl⟩ omega
        unfold LinearCodewordTester.accepts at hx
        rw [show flatten X = T.view (C.encode x) omega by
          funext s
          rfl]
        exact hx
      have hY : (T.cond omega).Sat (flatten Y) := by
        have hy := hT (C.encode y) ⟨y, rfl⟩ omega
        unfold LinearCodewordTester.accepts at hy
        rw [show flatten Y = T.view (C.encode y) omega by
          funext s
          rfl]
        exact hy
      have htuple :
          (fun t => C.encode (c • x + d • y) (T.query omega t)) = c • X + d • Y := by
        funext t s
        simpa [X, Y] using
          congrFun (congrFun (hC c d x y) (T.query omega t)) s
      have hcX : (T.cond omega).Sat (flatten (c • X)) := by
        rw [show flatten (c • X) = c • flatten X by rfl]
        exact LinearConditions.sat_smul c hX
      have hdY : (T.cond omega).Sat (flatten (d • Y)) := by
        rw [show flatten (d • Y) = d • flatten Y by rfl]
        exact LinearConditions.sat_smul d hY
      have hP : V.P (T.cond omega) (c • X + d • Y) =
          c • V.P (T.cond omega) X + d • V.P (T.cond omega) Y := by
        rw [V.P_add (T.cond omega) hcX hdY,
          V.P_smul (T.cond omega) c hX, V.P_smul (T.cond omega) d hY]
      have hPj := congrFun hP j
      simp only [raw, Sum.elim_inr]
      rw [htuple]
      exact hPj

/-- **Proposition 5.3's distance bound**, "the resulting code has distance at least `δ n D`, where
`D` is the distance of `C`".

Each of the `≥ D` outer coordinates where `C(x)` and `C(x')`
differ contributes an `E`-block differing in `≥ δ n` positions, by
`LinearInnerVerifier.E_dist`; the `P`-part only helps. The proof performs the exact
`ComposedIdx` sum/product Hamming decomposition. -/
theorem prop53_distance (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) {x y : Fin K → F} {D : ℕ}
    (hD : D ≤ PCP.RobustLTC.hammingDistance (C.encode x) (C.encode y)) :
    δ * (V.n : ℝ) * (D : ℝ) ≤
      (PCP.RobustLTC.hammingDistance (encode C T V x) (encode C T V y) : ℝ) := by
  classical
  have hreindex :
      PCP.RobustLTC.hammingDistance (encode C T V x) (encode C T V y) =
        PCP.RobustLTC.hammingDistance (raw C T V x) (raw C T V y) :=
    hammingDistance_congr_equiv (composedIdxEquiv Nout V.n RandOut V.N).symm
      (raw C T V x) (raw C T V y)
  have hsplit :
      PCP.RobustLTC.hammingDistance (raw C T V x) (raw C T V y) =
        PCP.RobustLTC.hammingDistance
            (fun z : Fin Nout × Fin V.n => raw C T V x (Sum.inl z))
            (fun z : Fin Nout × Fin V.n => raw C T V y (Sum.inl z)) +
          PCP.RobustLTC.hammingDistance
            (fun z : RandOut × Fin V.N => raw C T V x (Sum.inr z))
            (fun z : RandOut × Fin V.N => raw C T V y (Sum.inr z)) :=
    hammingDistance_sum_eq_add (raw C T V x) (raw C T V y)
  have hprod :
      PCP.RobustLTC.hammingDistance
          (fun z : Fin Nout × Fin V.n => raw C T V x (Sum.inl z))
          (fun z : Fin Nout × Fin V.n => raw C T V y (Sum.inl z)) =
        ∑ i : Fin Nout,
          PCP.RobustLTC.hammingDistance (V.E (C.encode x i)) (V.E (C.encode y i)) := by
    rw [hammingDistance_prod_eq_sum]
    simp [raw]
  let S := Finset.univ.filter fun i : Fin Nout => C.encode x i ≠ C.encode y i
  have houter : PCP.RobustLTC.hammingDistance (C.encode x) (C.encode y) = S.card := rfl
  have hblocks :
      δ * (V.n : ℝ) *
          (PCP.RobustLTC.hammingDistance (C.encode x) (C.encode y) : ℝ) ≤
        ((∑ i : Fin Nout,
          PCP.RobustLTC.hammingDistance (V.E (C.encode x i)) (V.E (C.encode y i)) : ℕ) : ℝ) := by
    rw [houter, Nat.cast_sum]
    calc
      δ * (V.n : ℝ) * (S.card : ℝ) = ∑ _i ∈ S, δ * (V.n : ℝ) := by
        simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ i ∈ S,
          (PCP.RobustLTC.hammingDistance (V.E (C.encode x i)) (V.E (C.encode y i)) : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact V.E_dist _ _ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin Nout,
          (PCP.RobustLTC.hammingDistance (V.E (C.encode x i)) (V.E (C.encode y i)) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_
        intro i _ _
        exact Nat.cast_nonneg _
  have hleft :
      PCP.RobustLTC.hammingDistance
          (fun z : Fin Nout × Fin V.n => raw C T V x (Sum.inl z))
          (fun z : Fin Nout × Fin V.n => raw C T V y (Sum.inl z)) ≤
        PCP.RobustLTC.hammingDistance (raw C T V x) (raw C T V y) := by
    rw [hsplit]
    omega
  have hDreal : (D : ℝ) ≤
      (PCP.RobustLTC.hammingDistance (C.encode x) (C.encode y) : ℝ) := by
    exact_mod_cast hD
  calc
    δ * (V.n : ℝ) * (D : ℝ) ≤
        δ * (V.n : ℝ) *
          (PCP.RobustLTC.hammingDistance (C.encode x) (C.encode y) : ℝ) :=
      mul_le_mul_of_nonneg_left hDreal
        (mul_nonneg (le_of_lt V.δ_pos) (Nat.cast_nonneg V.n))
    _ ≤ ((∑ i : Fin Nout,
        PCP.RobustLTC.hammingDistance (V.E (C.encode x i)) (V.E (C.encode y i)) : ℕ) : ℝ) :=
      hblocks
    _ = (PCP.RobustLTC.hammingDistance
          (fun z : Fin Nout × Fin V.n => raw C T V x (Sum.inl z))
          (fun z : Fin Nout × Fin V.n => raw C T V y (Sum.inl z)) : ℝ) := by
      rw [hprod]
    _ ≤ (PCP.RobustLTC.hammingDistance (raw C T V x) (raw C T V y) : ℝ) := by
      exact_mod_cast hleft
    _ = (PCP.RobustLTC.hammingDistance (encode C T V x) (encode C T V y) : ℝ) := by
      rw [hreindex]

set_option maxHeartbeats 2000000 in
/-- Under outer coordinate coverage, the zero-rejection kernel of the composed tester is exactly
the composed code. -/
theorem mem_range_encode_of_rejProb_eq_zero [Nonempty RandOut]
    (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ)
    (hOut : T.RejectsFar (Set.range C.encode) cOut 0)
    (hcOut : 0 < cOut)
    (hCover : ∀ i : Fin Nout, ∃ (ω : RandOut) (t : Fin q), T.query ω t = i)
    (w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a)
    (hzero : (tester T V).rejProb w = 0) :
    w ∈ Set.range (encode C T V) := by
  classical
  have hall : ∀ (ω : RandOut) (R : V.Rand), (tester T V).accepts w (ω, R) := by
    have hnever := (Probability.eventProb_eq_zero_iff_forall_not
      (fun z : RandOut × V.Rand => ¬ (tester T V).accepts w z)).mp hzero
    intro ω R
    exact Classical.not_not.mp (hnever (ω, R))
  let localOracle (ω : RandOut) : OracleIdx q V.n V.N → Sym F a :=
    fun z => rawWord V w (remap T V ω z)
  have hlocalRej : ∀ ω : RandOut, V.rejProb (T.cond ω) (localOracle ω) = 0 := by
    intro ω
    apply (Probability.eventProb_eq_zero_iff_forall_not
      (fun R : V.Rand => ¬ V.accepts (T.cond ω) R (localOracle ω))).2
    intro R hreject
    exact hreject ((tester_accepts_iff T V w ω R).mp (hall ω R))
  have hthreshold : 0 < γ * (δ / 2) := by
    have hgamma : 0 < γ := V.γ_pos
    have hdelta : 0 < δ := V.δ_pos
    positivity
  have hlocal : ∀ ω : RandOut, ∃ x : Fin q → Sym F b,
      (T.cond ω).Sat (flatten x) ∧ V.epsilon (T.cond ω) (localOracle ω) x = 0 := by
    intro ω
    obtain ⟨x, hsat, heps⟩ := LinearInnerVerifierData.exists_close_of_rejProb_lt V
      (T.cond ω) (localOracle ω) (by simpa [hlocalRej ω] using hthreshold)
    refine ⟨x, hsat, le_antisymm ?_ (LinearInnerVerifierData.epsilon_nonneg _ _ _)⟩
    simpa [hlocalRej ω] using heps
  let localTuple (ω : RandOut) : Fin q → Sym F b := Classical.choose (hlocal ω)
  have hlocalSat (ω : RandOut) : (T.cond ω).Sat (flatten (localTuple ω)) :=
    (Classical.choose_spec (hlocal ω)).1
  have hlocalEps (ω : RandOut) :
      V.epsilon (T.cond ω) (localOracle ω) (localTuple ω) = 0 :=
    (Classical.choose_spec (hlocal ω)).2
  have hcanonical (ω : RandOut) :
      localOracle ω = V.canonical (T.cond ω) (localTuple ω) :=
    V.canonical_of_epsilon_eq_zero (T.cond ω) (localOracle ω) (localTuple ω) (hlocalEps ω)
  let coverCoin (i : Fin Nout) : RandOut := Classical.choose (hCover i)
  let coverSlot (i : Fin Nout) : Fin q :=
    Classical.choose (Classical.choose_spec (hCover i))
  have hcover (i : Fin Nout) : T.query (coverCoin i) (coverSlot i) = i :=
    Classical.choose_spec (Classical.choose_spec (hCover i))
  let Xblock (i : Fin Nout) : Fin V.n → Sym F a :=
    fun j => rawWord V w (Sum.inl (i, j))
  have hlocalInput (ω : RandOut) (t : Fin q) :
      V.E (localTuple ω t) = Xblock (T.query ω t) := by
    funext j
    have h := congrFun (hcanonical ω) (Sum.inl (t, j))
    simpa [localOracle, Xblock, remap, LinearInnerVerifierData.canonical] using h.symm
  let y : Fin Nout → Sym F b := fun i => localTuple (coverCoin i) (coverSlot i)
  have hoccurrence (ω : RandOut) (t : Fin q) :
      localTuple ω t = y (T.query ω t) := by
    apply V.E_injective
    rw [hlocalInput ω t]
    dsimp [y]
    rw [hlocalInput (coverCoin (T.query ω t)) (coverSlot (T.query ω t)),
      hcover (T.query ω t)]
  have htuple (ω : RandOut) : localTuple ω = fun t => y (T.query ω t) := by
    funext t
    exact hoccurrence ω t
  have hyAccepts (ω : RandOut) : T.accepts y ω := by
    unfold LinearCodewordTester.accepts
    have hsat := hlocalSat ω
    rw [htuple ω] at hsat
    exact hsat
  have hyRej : T.rejProb y = 0 := by
    apply (Probability.eventProb_eq_zero_iff_forall_not
      (fun ω : RandOut => ¬ T.accepts y ω)).2
    intro ω hreject
    exact hreject (hyAccepts ω)
  have hout := hOut y
  have hyDist : PCP.RobustLTC.distanceToCode (Set.range C.encode) y = 0 := by
    have hnonneg := PCP.RobustLTC.distanceToCode_nonneg (Set.range C.encode) y
    rw [hyRej] at hout
    nlinarith
  have hyMem : y ∈ Set.range C.encode :=
    Aux.mem_of_distanceToCode_eq_zero ⟨C.encode 0, ⟨0, rfl⟩⟩ hyDist
  obtain ⟨message, hmessage⟩ := hyMem
  have hglobalInput (i : Fin Nout) : Xblock i = V.E (y i) := by
    calc
      Xblock i = V.E (localTuple (coverCoin i) (coverSlot i)) := by
        rw [hlocalInput (coverCoin i) (coverSlot i), hcover i]
      _ = V.E (y i) := congrArg V.E (by
        simpa [hcover i] using hoccurrence (coverCoin i) (coverSlot i))
  have hlocalProof (ω : RandOut) :
      (fun j : Fin V.N => rawWord V w (Sum.inr (ω, j))) =
        V.P (T.cond ω) (fun t => y (T.query ω t)) := by
    funext j
    have h := congrFun (hcanonical ω) (Sum.inr j)
    simpa [localOracle, remap, LinearInnerVerifierData.canonical, htuple ω] using h
  have hraw : rawWord V w = raw C T V message := by
    funext z
    cases z with
    | inl z =>
        obtain ⟨i, j⟩ := z
        have hi := congrFun (hglobalInput i) j
        simpa [Xblock, raw, hmessage] using hi
    | inr z =>
        obtain ⟨ω, j⟩ := z
        have hj := congrFun (hlocalProof ω) j
        simpa [raw, hmessage] using hj
  refine ⟨message, ?_⟩
  funext i
  have hi := congrFun hraw ((composedIdxEquiv Nout V.n RandOut V.N).symm i)
  simpa [rawWord, encode] using hi.symm

/-- **Proposition 5.3, local testability**, under an added outer-coverage hypothesis.

The construction, completeness, and distance bound are formalized.  The paper's hypotheses are
insufficient as printed: `hOut` alone does not control E blocks at outer coordinates that
`T.query` never reads.  A full outer code with a trivial tester and a nonsurjective admissible
inner encoding gives a candidate with zero composed rejection but positive distance from the
composed code.

The statement therefore adds the missing finite coverage condition `hCover`:
every coordinate of the outer word occurs in at least one tester view.  Since all carriers are
finite and the conclusion only existentially chooses its positive constant, this qualitative
coverage supplies the positive minimum query marginal needed by the proof.  It is strictly weaker
than uniform or smooth queries and is exactly what rules out the counterexample above. -/
theorem prop53_soundness (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (cOut : ℝ) (hcOut : 0 < cOut)
    (hOut : T.RejectsFar (Set.range C.encode) cOut 0)
    (hCover : ∀ i : Fin Nout, ∃ (ω : RandOut) (t : Fin q), T.query ω t = i) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a,
      c * γ * PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w
        ≤ (tester T V).rejProb w := by
  classical
  cases isEmpty_or_nonempty RandOut with
  | inl _ =>
      have hnout : Nout = 0 := by
        by_contra hne
        have hpos : 0 < Nout := Nat.pos_of_ne_zero hne
        obtain ⟨ω, _t, _ht⟩ := hCover ⟨0, hpos⟩
        exact isEmptyElim ω
      refine ⟨1, one_pos, ?_⟩
      intro w
      have hcode : PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w ≤
          PCP.RobustLTC.relativeDistance w (encode C T V 0) :=
        PCP.RobustLTC.distanceToCode_le ⟨0, rfl⟩
      have hrel : PCP.RobustLTC.relativeDistance w (encode C T V 0) = 0 := by
        simp [PCP.RobustLTC.relativeDistance, hnout]
      have hdist : PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w = 0 :=
        le_antisymm (hcode.trans hrel.le) (PCP.RobustLTC.distanceToCode_nonneg _ _)
      rw [hdist]
      simpa [LinearCodewordTester.rejProb] using
        (Probability.eventProb_nonneg
          (fun z : RandOut × V.Rand => ¬ (tester T V).accepts w z))
  | inr hnonempty =>
      letI : Nonempty RandOut := hnonempty
      let Word := Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a
      let Bad : Finset Word :=
        Finset.univ.filter fun w => w ∉ Set.range (encode C T V)
      by_cases hBad : Bad.Nonempty
      · let eta : ℝ := Bad.inf' hBad fun w => (tester T V).rejProb w
        have heta_pos : 0 < eta := by
          apply (Finset.lt_inf'_iff hBad).2
          intro w hw
          have hwNot : w ∉ Set.range (encode C T V) := (Finset.mem_filter.mp hw).2
          have hr_nonneg : 0 ≤ (tester T V).rejProb w := Probability.eventProb_nonneg _
          have hr_ne : (tester T V).rejProb w ≠ 0 := by
            intro hr
            exact hwNot (mem_range_encode_of_rejProb_eq_zero C T V hOut hcOut hCover w hr)
          exact lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
        let c : ℝ := eta / γ
        have hc : 0 < c := div_pos heta_pos V.γ_pos
        refine ⟨c, hc, ?_⟩
        intro w
        by_cases hw : w ∈ Set.range (encode C T V)
        · have hdist : PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w = 0 := by
            apply le_antisymm
            · have hle := PCP.RobustLTC.distanceToCode_le
                (C := Set.range (encode C T V)) (r := w) (c := w) hw
              exact hle.trans (by simp [PCP.RobustLTC.relativeDistance])
            · exact PCP.RobustLTC.distanceToCode_nonneg _ _
          rw [hdist]
          simpa [LinearCodewordTester.rejProb] using
            (Probability.eventProb_nonneg
              (fun z : RandOut × V.Rand => ¬ (tester T V).accepts w z))
        · have hwBad : w ∈ Bad := by
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          have heta_le : eta ≤ (tester T V).rejProb w := Finset.inf'_le _ hwBad
          have hdist_le : PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w ≤ 1 := by
            exact (PCP.RobustLTC.distanceToCode_le (show encode C T V 0 ∈
              Set.range (encode C T V) from ⟨0, rfl⟩)).trans
                (Prop52.relativeDistance_le_one_of_finite w (encode C T V 0))
          have hdist_nonneg :=
            PCP.RobustLTC.distanceToCode_nonneg (Set.range (encode C T V)) w
          have hmul : eta * PCP.RobustLTC.distanceToCode
              (Set.range (encode C T V)) w ≤ eta := by
            nlinarith [heta_pos.le]
          have hcgamma : c * γ = eta := by
            dsimp [c]
            field_simp [V.γ_pos.ne']
          rw [hcgamma]
          exact hmul.trans heta_le
      · refine ⟨1, one_pos, ?_⟩
        intro w
        have hw : w ∈ Set.range (encode C T V) := by
          by_contra hwNot
          exact hBad ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwNot⟩⟩
        have hdist : PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w = 0 := by
          apply le_antisymm
          · have hle := PCP.RobustLTC.distanceToCode_le
              (C := Set.range (encode C T V)) (r := w) (c := w) hw
            exact hle.trans (by simp [PCP.RobustLTC.relativeDistance])
          · exact PCP.RobustLTC.distanceToCode_nonneg _ _
        rw [hdist]
        simpa [LinearCodewordTester.rejProb] using
          (Probability.eventProb_nonneg
            (fun z : RandOut × V.Rand => ¬ (tester T V).accepts w z))

end Prop53

end
end
end PCP.GoldreichSudan
