import PCP.BGHSV05.Coloring.DeBruijnGraph

/-!
# Bounded Halting as a CSP (BGHSV §4, Lemma 4.6)

This file formalizes **Lemma 4.6** of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time* (§4): the reduction, via the
identity transformation on the instance `(y, t)`, of the Bounded Halting problem `BH_M` of a
Turing machine `M` to a constraint satisfaction problem over a *tree*-indexed family of functions
`𝕋_0, …, 𝕋_t` and `ℍ_0, …, ℍ_t`, governed by four **fixed** constraint functions
`ψ_0, ψ_1, ψ_2, ψ_3`.

It builds directly on `PCP.BGHSV05.Coloring.DeBruijnGraph`, which contains the abstract
single-tape Turing-machine apparatus (`TuringMachine`, `TMConfig`, `IsSuccessor`,
`IsNthSuccessor`, `Safe`, `Good`, `TMConfig.restrict`) and **Lemma 4.5** (the recursive
characterization of good configuration triples), on which the induction of Lemma 4.6 rests.

Both directions of Lemma 4.6 are proved:

* the forward direction (`accepts_to_cspSatisfies`) uses `lemma4_5`'s forward direction as its
  only external input;
* the reverse direction (`cspSatisfies_to_accepts`) does not use `lemma4_5` at all. It *could*
  not: see the "Lemma 4.6, reverse direction" section below for why `lemma4_5`'s `mpr` is
  unusable here, and what replaces it.

## Modeling notes

### The bounded-halting predicate

`PCP.BGHSV05.Coloring.DeBruijnGraph` defines `BoundedHalting Accept K y t := Accept y t` with the
acceptance predicate `Accept` left abstract. This file supplies a concrete Turing-machine
acceptance predicate, `BHMachine.Accepts`, and `boundedHalting_accepts` records that instantiating
`Accept` with it gives `BHMachine.Accepts` back definitionally.

The concrete encoding is read off from Lemma 4.6's own Items 3 and 4:

* the tape alphabet is `Γ = {0,1} ∪ {⊔}`, modeled as `TapeAlphabet := Option Bool` (`none` is the
  blank `⊔`);
* a `BHMachine` is a `TuringMachine TapeAlphabet Q` together with its start and accept states
  (`TuringMachine` itself records only `δ_M`, since Lemma 4.5 does not depend on distinguished
  states);
* the initial configuration `initialConfig` is the `8·2^t`-cell window with the head in state
  `q_start` on tape position `2·2^t` scanning a blank, the input `y_1,…,y_K` in positions
  `2·2^t+1, …, 2·2^t+K`, and blanks everywhere else (Item 3). This is the position convention
  of `GeneralizedDeBruijnGraphColoring.ConsistentWithInput`;
* `Mach.Accepts K y t` says that the triple `(initialConfig, σ_M, σ_F)` is `Good` for step count
  `2^t` — i.e. `σ_M` is reached after `2^t` steps and `σ_F` after `2·2^t` steps, none of which
  leave the window — and that `σ_F` has the head in state `q_accept` on tape position `2·2^t`
  (Item 4). This is precisely the paper's own phrasing: "there is a `𝕋_0` that satisfies these two
  constraints and constitutes a good configuration-triple if and only if `M` accepts `y` within
  `2^t` steps".

### The CSP unknowns

The paper's `𝕋_i : {0,…,2^i-1} × {0,…,8·2^{t-i}-1} → Λ³` is a *family* of functions whose domains
depend on the layer index `i`. Rather than a dependent `Fin` tower, we model the whole family by a
single uncurried function on plain natural numbers,

  `𝕋 : ℕ → ℕ → ℕ → ConfigTriple Γ Q`   (`𝕋 i j k` = the paper's `𝕋_i(j,k)`),
  `ℍ : ℕ → ℕ → Fin 5 × Fin 5`          (`ℍ i j` = the paper's `ℍ_i(j) ∈ [0,4]²`),

with *all* domain restrictions (`i ≤ t`, `j < 2^i`, `k < 8·2^{t-i}`) appearing as ordinary
hypotheses on the constraints rather than in types. Values outside the intended domains are junk
that no constraint ever mentions, so this is faithful: existence of a satisfying `𝕋` in this
encoding is equivalent to existence of a satisfying family in the paper's. The payoff is that no
proof below ever has to transport a configuration along a `Nat`-subtraction equality of window
lengths.

`Λ³` is `ConfigTriple Γ Q`, a structure with fields `I`, `M`, `F` (the paper's own component
names).

### The constraint functions

`ψ_0, ψ_1, ψ_2, ψ_3` are defined concretely (`psi0`–`psi3` below) and are `Prop`-valued rather
than `{0,1}`-valued. This is immaterial to Lemma 4.6's content — what matters is that they are
*fixed*, i.e. independent of `t`, `i`, `j`, `k` and `y`, and that each constraint touches only
`O(1)` unknowns in the stated pattern — and it avoids requiring `DecidableEq`/`Fintype` on the
state set merely to phrase them. (Under `[Fintype Q] [DecidableEq Q]` all four are decidable, so
the `{0,1}`-valued form is recoverable. Lemma 4.7, in `PCP.BGHSV05.Coloring.DeBruijnEmbedding`,
converts them with `constraintBool`, using classical decidability.)

One deviation: the paper's `ψ_2 : Λ³ × [0,4]² → {0,1}` is applied as
`ψ_2(𝕋_i(j,k), ℍ_i(j)) = 1` (Item 6), but the condition it is meant to express — "the *unfitted*
portions of `𝕋_i(j,·)` remain unchanged", i.e. Lemma 4.5's items (2) and (3) — depends on *where*
`k` sits relative to the window `[h·2^{t-i}, h·2^{t-i}+4·2^{t-i})`. With only `𝕋_i(j,k)` and
`ℍ_i(j)` as inputs, `ψ_2` cannot see this, so as literally stated Item 6 is not expressible. We
therefore give `psi2` the extra argument `b = ⌊k / 2^{t-i}⌋ ∈ [0,7]` (the "block index" of `k`),
which is all the positional information needed. This is not a strengthening of the lemma: in
Lemma 4.7 this datum is supplied for free by the vertex type (`f_v-type` is allowed to depend on
the vertex name, and `b` is a fixed 3-bit field of it), which is presumably why the paper's own
statement elides it.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## A concrete bounded-halting predicate -/

/-- The tape alphabet `Γ = {0,1} ∪ {⊔}` of Lemma 4.6's Turing machine: `none` is the blank symbol
`⊔`, and `some b` is the bit `b`. -/
abbrev TapeAlphabet : Type := Option Bool

/-- A Turing machine together with the two distinguished states Lemma 4.6 refers to: `q_start`
(Item 3) and `q_accept` (Item 4). `TuringMachine` itself records only
the transition function `δ_M`, since Lemma 4.5 does not depend on distinguished states. -/
structure BHMachine (Q : Type*) where
  /-- The underlying transition function, as a `TuringMachine` over `Γ = {0,1} ∪ {⊔}`. -/
  M : TuringMachine TapeAlphabet Q
  /-- The start state `q_start`. -/
  qStart : Q
  /-- The accept state `q_accept`. -/
  qAccept : Q

variable {Q : Type*}

/-- The tape symbol `k` cells to the right of the input's first cell in the initial configuration:
the input bit `y_{k+1}` if `k < K`, and the blank symbol `⊔` otherwise. -/
def inputSymbol (K : ℕ) (y : Fin K → Bool) (k : ℕ) : TapeAlphabet :=
  if h : k < K then some (y ⟨k, h⟩) else none

/-- **Lemma 4.6, Item 3**: the initial configuration of `M` on input `y ∈ {0,1}^K`, as an
`8·2^t`-cell window. The head is in state `q_start` on tape position `2·2^t` (scanning a blank),
the input occupies positions `2·2^t+1, …, 2·2^t+K`, and every other cell is blank. -/
def initialConfig (K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ) :
    TMConfig TapeAlphabet Q (8 * 2 ^ t) :=
  fun i =>
    (if 2 * 2 ^ t < i.val then inputSymbol K y (i.val - 2 * 2 ^ t - 1) else none,
      if i.val = 2 * 2 ^ t then some qStart else none)

/-- Tape position `2·2^t` (the head's starting cell, and the cell Item 4 inspects) lies inside the
`8·2^t`-cell window. -/
lemma two_mul_two_pow_lt (t : ℕ) : 2 * 2 ^ t < 8 * 2 ^ t := by
  have : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

/-- The cell `2·2^t` of the `8·2^t`-cell window: the head's starting position. -/
def startCell (t : ℕ) : Fin (8 * 2 ^ t) := ⟨2 * 2 ^ t, two_mul_two_pow_lt t⟩

/-- The initial configuration has its head exactly at cell `2·2^t`. -/
lemma headAt_initialConfig_iff {K : ℕ} {y : Fin K → Bool} {qStart : Q} {t : ℕ}
    {i : Fin (8 * 2 ^ t)} :
    (initialConfig K y qStart t).headAt i ↔ i = startCell t := by
  constructor
  · intro hi
    have : i.val = 2 * 2 ^ t := by
      by_contra hne
      exact hi (by simp [initialConfig, hne])
    exact Fin.ext this
  · rintro rfl
    simp [initialConfig, TMConfig.headAt, startCell]

/-- The initial configuration is a valid configuration (exactly one cell carries the head). -/
lemma valid_initialConfig (K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ) :
    (initialConfig K y qStart t).Valid :=
  ⟨startCell t, headAt_initialConfig_iff.mpr rfl, fun _ hi => headAt_initialConfig_iff.mp hi⟩

/-- The head of the initial configuration is at cell `2·2^t`. -/
lemma head_initialConfig (K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ) :
    (initialConfig K y qStart t).head (valid_initialConfig K y qStart t) = startCell t :=
  ((initialConfig K y qStart t).eq_head_of_headAt (valid_initialConfig K y qStart t)
    (headAt_initialConfig_iff.mpr rfl)).symm

/-- **The initial configuration is safe** (`head ∈ [2L, 6L-1]` for `L = 2^t`), as the paper's proof
sketch of Lemma 4.6 observes parenthetically ("Thus, `𝕋_0(·)_I` is safe"). This is what makes
Lemma 4.5 applicable at the root of the recursion tree. -/
lemma safe_initialConfig (K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ) :
    Safe (2 ^ t) (initialConfig K y qStart t) := by
  refine ⟨valid_initialConfig K y qStart t, ?_, ?_⟩ <;>
    rw [head_initialConfig] <;>
    · have : 0 < 2 ^ t := Nat.two_pow_pos t
      simp only [startCell]
      omega

/-- **The concrete bounded-halting predicate** (`BH_M`): `M` accepts `y ∈ {0,1}^K` within `2^t`
steps, in the sense used by Lemma 4.6 Items 3–4. That is, there are configurations `σ_M`, `σ_F` of
the `8·2^t`-cell window such that `(initialConfig, σ_M, σ_F)` is a *good* triple for step count
`2^t` (so `σ_M` is reached from the initial configuration after `2^t` steps and `σ_F` after
`2·2^t` steps, none of which leave the window), and `σ_F` has the head in state `q_accept` on tape
position `2·2^t`. -/
def BHMachine.Accepts (Mach : BHMachine Q) (K : ℕ) (y : Fin K → Bool) (t : ℕ) : Prop :=
  ∃ σM σF : TMConfig TapeAlphabet Q (8 * 2 ^ t),
    Good Mach.M (2 ^ t) (initialConfig K y Mach.qStart t) σM σF ∧
      (σF (startCell t)).2 = some Mach.qAccept

/-- Instantiating the abstract `BoundedHalting` predicate of
`PCP.BGHSV05.Coloring.DeBruijnGraph` with `BHMachine.Accepts` gives `BHMachine.Accepts` itself,
definitionally. -/
lemma boundedHalting_accepts (Mach : BHMachine Q) (K : ℕ) (y : Fin K → Bool) (t : ℕ) :
    BoundedHalting (fun {K} y t => Mach.Accepts K y t) K y t ↔ Mach.Accepts K y t :=
  Iff.rfl

/-! ## The CSP unknowns and the four fixed constraint functions -/

variable {Γ : Type*}

/-- `Λ³`: the value of one of Lemma 4.6's tree-indexed unknowns `𝕋_i(j,k)`. The three components
are indexed by `I`, `M` and `F` ("initial", "middle", "final"), as in the paper. -/
structure ConfigTriple (Γ Q : Type*) where
  /-- The `I` ("initial") component. -/
  I : TMCell Γ Q
  /-- The `M` ("middle") component. -/
  M : TMCell Γ Q
  /-- The `F` ("final") component. -/
  F : TMCell Γ Q

/-- The `I`-component of a single node's unknowns `𝕋_i(j,·)`, read as a length-`len`
configuration. -/
def nodeI (x : ℕ → ConfigTriple Γ Q) (len : ℕ) : TMConfig Γ Q len := fun k => (x k.val).I

/-- The `M`-component of a single node's unknowns `𝕋_i(j,·)`, read as a length-`len`
configuration. -/
def nodeM (x : ℕ → ConfigTriple Γ Q) (len : ℕ) : TMConfig Γ Q len := fun k => (x k.val).M

/-- The `F`-component of a single node's unknowns `𝕋_i(j,·)`, read as a length-`len`
configuration. -/
def nodeF (x : ℕ → ConfigTriple Γ Q) (len : ℕ) : TMConfig Γ Q len := fun k => (x k.val).F

/-- The type of Lemma 4.6's `ψ_0` and `ψ_1 : Λ^{(5+1)·3} × [0,4]² → {0,1}`: five parent triples
(the five shifts `h ∈ [0,4]`), one child triple, and the pair `(h,h') ∈ [0,4]²`. -/
abbrev Psi01 (Γ Q : Type*) : Type _ :=
  (Fin 5 → ConfigTriple Γ Q) → ConfigTriple Γ Q → Fin 5 × Fin 5 → Prop

/-- The type of Lemma 4.6's `ψ_2 : Λ³ × [0,4]² → {0,1}`, with the extra "block index"
`b = ⌊k / 2^{t-i}⌋ ∈ [0,7]` argument discussed in the module docstring. -/
abbrev Psi2 (Γ Q : Type*) : Type _ := ConfigTriple Γ Q → Fin 5 × Fin 5 → ℕ → Prop

/-- The type of Lemma 4.6's `ψ_3 : Λ^{8·3} → {0,1}`: the eight triples of a leaf node. -/
abbrev Psi3 (Γ Q : Type*) : Type _ := (Fin 8 → ConfigTriple Γ Q) → Prop

/-- **`ψ_0`** (Item 5, first constraint): the child `𝕋_{i+1}(2j,·)` *fits* the parent as
`(σ_I', σ_F') = (σ_I, σ_M)` shifted by `h·2^{t-i}` — i.e. Lemma 4.5's item (1), first two
equations, with `h = ℍ_i(j).1` selecting one of the five supplied parent shifts. -/
def psi0 : Psi01 Γ Q := fun p c hh => c.I = (p hh.1).I ∧ c.F = (p hh.1).M

/-- **`ψ_1`** (Item 5, second constraint): the child `𝕋_{i+1}(2j+1,·)` fits the parent as
`(σ_I'', σ_F'') = (σ_M, σ_F)` shifted by `h'·2^{t-i}` — i.e. Lemma 4.5's item (1), last two
equations, with `h' = ℍ_i(j).2`. -/
def psi1 : Psi01 Γ Q := fun p c hh => c.I = (p hh.2).M ∧ c.F = (p hh.2).F

/-- **`ψ_2`** (Item 6): outside the fitted window the configurations do not change — Lemma 4.5's
items (2) and (3). Here `b` is the block index `⌊k / 2^{t-i}⌋` of the cell `k`, so that
`k ∉ [h·2^{t-i}, h·2^{t-i} + 4·2^{t-i})` is exactly `b < h ∨ h + 4 ≤ b`. -/
def psi2 : Psi2 Γ Q := fun c hh b =>
  ((b < hh.1.val ∨ hh.1.val + 4 ≤ b) → c.M = c.I) ∧
    ((b < hh.2.val ∨ hh.2.val + 4 ≤ b) → c.F = c.M)

/-- **`ψ_3`** (Item 7): a leaf `𝕋_t(j,·)` is a good triple of `8`-cell configurations for step
count `1`, i.e. `σ_M` is the direct successor of `σ_I` and `σ_F` the direct successor of `σ_M`.
This is the only one of the four constraint functions that depends on `M`'s transition
function. -/
def psi3 (M : TuringMachine Γ Q) : Psi3 Γ Q := fun x =>
  Good M 1 (fun k : Fin (8 * 1) => (x k).I) (fun k : Fin (8 * 1) => (x k).M)
    (fun k : Fin (8 * 1) => (x k).F)

/-! ## The CSP itself (Items 1–7 of Lemma 4.6)

Items 1 and 2 are the typing declarations `𝕋_i : {0,…,2^i-1} × {0,…,8·2^{t-i}-1} → Λ³` and
`ℍ_i : {0,…,2^i-1} → [0,4]²`; in the `ℕ`-indexed encoding described in the module docstring they
are absorbed into the types of `𝕋` and `ℍ`, and the domain restrictions appear as the bounds
`j < 2^i`, `k < 8·2^{t-i}` on Items 5–7 below. -/

/-- **Item 3**: `𝕋_0(0,·)_I` encodes the initial configuration on input `y`. -/
def CSPInitial (K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ)
    (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) : Prop :=
  ∀ k : Fin (8 * 2 ^ t), (𝕋 0 0 k.val).I = initialConfig K y qStart t k

/-- **Item 4**: `𝕋_0(0,·)_F` encodes an accepting configuration, with the head in state
`q_accept` on tape position `2·2^t`. -/
def CSPAccepting (qAccept : Q) (t : ℕ) (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) : Prop :=
  (𝕋 0 0 (2 * 2 ^ t)).F.2 = some qAccept

/-- **Item 5**: each node's triple decomposes into its two children's triples, via `ψ_0`/`ψ_1`
and the shifts recorded by `ℍ_i(j)` (Lemma 4.5's item (1)). -/
def CSPRecursive (ψ₀ ψ₁ : Psi01 Γ Q) (t : ℕ) (𝕋 : ℕ → ℕ → ℕ → ConfigTriple Γ Q)
    (ℍ : ℕ → ℕ → Fin 5 × Fin 5) : Prop :=
  ∀ i < t, ∀ j < 2 ^ i, ∀ k < 4 * 2 ^ (t - i),
    ψ₀ (fun h : Fin 5 => 𝕋 i j (k + h.val * 2 ^ (t - i))) (𝕋 (i + 1) (2 * j) k) (ℍ i j) ∧
      ψ₁ (fun h : Fin 5 => 𝕋 i j (k + h.val * 2 ^ (t - i))) (𝕋 (i + 1) (2 * j + 1) k) (ℍ i j)

/-- **Item 6**: the "unfitted" portions of each node's triple remain unchanged (Lemma 4.5's items
(2) and (3)). -/
def CSPUnchanged (ψ₂ : Psi2 Γ Q) (t : ℕ) (𝕋 : ℕ → ℕ → ℕ → ConfigTriple Γ Q)
    (ℍ : ℕ → ℕ → Fin 5 × Fin 5) : Prop :=
  ∀ i < t, ∀ j < 2 ^ i, ∀ k < 8 * 2 ^ (t - i), ψ₂ (𝕋 i j k) (ℍ i j) (k / 2 ^ (t - i))

/-- **Item 7**: every leaf `𝕋_t(j,·)` encodes single computation steps of `M`. -/
def CSPLeaves (ψ₃ : Psi3 Γ Q) (t : ℕ) (𝕋 : ℕ → ℕ → ℕ → ConfigTriple Γ Q) : Prop :=
  ∀ j < 2 ^ t, ψ₃ (fun k : Fin 8 => 𝕋 t j k.val)

/-- **Lemma 4.6's CSP**: Items 3–7 together, for a given machine, input `y ∈ {0,1}^K` and size
parameter `t`. -/
def CSPSatisfies (ψ₀ ψ₁ : Psi01 TapeAlphabet Q) (ψ₂ : Psi2 TapeAlphabet Q)
    (ψ₃ : Psi3 TapeAlphabet Q) (Mach : BHMachine Q) (K : ℕ) (y : Fin K → Bool) (t : ℕ)
    (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5) : Prop :=
  CSPInitial K y Mach.qStart t 𝕋 ∧ CSPAccepting Mach.qAccept t 𝕋 ∧
    CSPRecursive ψ₀ ψ₁ t 𝕋 ℍ ∧ CSPUnchanged ψ₂ t 𝕋 ℍ ∧ CSPLeaves ψ₃ t 𝕋

/-! ## Lemma 4.6, forward direction

Given an accepting computation, the satisfying assignment `𝕋`, `ℍ` is built one *layer* of the
recursion tree at a time: layer `0` is the root triple `(σ_I, σ_M, σ_F)` read off from the
accepting computation, and each further layer is produced from the previous one by applying
Lemma 4.5 (`lemma4_5`, forward direction) at each of the layer's nodes. The invariant maintained
by the construction is that every node of layer `i` is a *good* triple of `8·2^{t-i}`-cell
configurations; Items 5 and 6 are exactly Lemma 4.5's items (1)–(3) at each node, and Item 7 is
the invariant at layer `t`, where the step count has come down to `2^0 = 1`.
-/

/-- One node's unknowns `𝕋_i(j,·)`, assembled from a triple of length-`len` configurations, with
`junk` filling the out-of-range indices (which no constraint of the CSP ever mentions). -/
def tripleFun {len : ℕ} (σI σM σF : TMConfig Γ Q len) (junk : ConfigTriple Γ Q) :
    ℕ → ConfigTriple Γ Q :=
  fun k => if h : k < len then ⟨σI ⟨k, h⟩, σM ⟨k, h⟩, σF ⟨k, h⟩⟩ else junk

lemma tripleFun_apply {len : ℕ} (σI σM σF : TMConfig Γ Q len) (junk : ConfigTriple Γ Q) {k : ℕ}
    (h : k < len) : tripleFun σI σM σF junk k = ⟨σI ⟨k, h⟩, σM ⟨k, h⟩, σF ⟨k, h⟩⟩ := dite_eq_left h

@[simp] lemma nodeI_tripleFun {len : ℕ} (σI σM σF : TMConfig Γ Q len)
    (junk : ConfigTriple Γ Q) : nodeI (tripleFun σI σM σF junk) len = σI := by
  funext k
  show (tripleFun σI σM σF junk k.val).I = σI k
  rw [tripleFun_apply _ _ _ _ k.isLt]

@[simp] lemma nodeM_tripleFun {len : ℕ} (σI σM σF : TMConfig Γ Q len)
    (junk : ConfigTriple Γ Q) : nodeM (tripleFun σI σM σF junk) len = σM := by
  funext k
  show (tripleFun σI σM σF junk k.val).M = σM k
  rw [tripleFun_apply _ _ _ _ k.isLt]

@[simp] lemma nodeF_tripleFun {len : ℕ} (σI σM σF : TMConfig Γ Q len)
    (junk : ConfigTriple Γ Q) : nodeF (tripleFun σI σM σF junk) len = σF := by
  funext k
  show (tripleFun σI σM σF junk k.val).F = σF k
  rw [tripleFun_apply _ _ _ _ k.isLt]

/-- The invariant of the layer construction: layer `Li` consists of `n` *good*
triples of step count `L` (hence of `8·L`-cell configurations). -/
def LayerGood (M : TuringMachine Γ Q) (Li : ℕ → ℕ → ConfigTriple Γ Q) (n L : ℕ) : Prop :=
  ∀ j < n, Good M L (nodeI (Li j) (8 * L)) (nodeM (Li j) (8 * L)) (nodeF (Li j) (8 * L))

/-- The data Lemma 4.5 produces at a single node `x = 𝕋_i(j,·)` of window length `8·(2ℓ)`: the two
children's unknowns `c0`, `c1`, the pair `(h,h') = ℍ_i(j)`, the goodness of both children, and the
node's own instances of Items 5 and 6. -/
def NodeSpec (M : TuringMachine Γ Q) (x c0 c1 : ℕ → ConfigTriple Γ Q) (hh : Fin 5 × Fin 5)
    (ℓ : ℕ) : Prop :=
  Good M ℓ (nodeI c0 (8 * ℓ)) (nodeM c0 (8 * ℓ)) (nodeF c0 (8 * ℓ)) ∧
    Good M ℓ (nodeI c1 (8 * ℓ)) (nodeM c1 (8 * ℓ)) (nodeF c1 (8 * ℓ)) ∧
    (∀ k < 4 * (2 * ℓ), psi0 (fun h : Fin 5 => x (k + h.val * (2 * ℓ))) (c0 k) hh ∧
      psi1 (fun h : Fin 5 => x (k + h.val * (2 * ℓ))) (c1 k) hh) ∧
    (∀ k < 8 * (2 * ℓ), psi2 (x k) hh (k / (2 * ℓ)))

/-- **Lemma 4.5 at a single node**, transcribed into the CSP's `ℕ`-indexed encoding: a good triple
of `8·(2ℓ)`-cell configurations yields two children's unknowns together with a pair `(h,h')`
satisfying that node's instances of Items 5 and 6. -/
lemma exists_nodeSpec (M : TuringMachine Γ Q) (ℓ : ℕ) (hℓ : 0 < ℓ) (x : ℕ → ConfigTriple Γ Q)
    (hgood : Good M (2 * ℓ) (nodeI x (8 * (2 * ℓ))) (nodeM x (8 * (2 * ℓ)))
      (nodeF x (8 * (2 * ℓ)))) :
    ∃ (c0 c1 : ℕ → ConfigTriple Γ Q) (hh : Fin 5 × Fin 5), NodeSpec M x c0 c1 hh ℓ := by
  obtain ⟨hd, hd', σI', σM', σF', σI'', σM'', σF'', hg0, hg1, h1, h2, h3⟩ :=
    (lemma4_5 M ℓ _ _ _ hgood.1).mp hgood
  refine ⟨tripleFun σI' σM' σF' (x 0), tripleFun σI'' σM'' σF'' (x 0), (hd, hd'), ?_, ?_, ?_, ?_⟩
  · simpa using hg0
  · simpa using hg1
  · intro k hk
    have hk' : k < 8 * ℓ := by omega
    obtain ⟨e1, e2, e3, e4⟩ := h1 ⟨k, hk'⟩
    rw [tripleFun_apply _ _ _ _ hk', tripleFun_apply _ _ _ _ hk']
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show σI' ⟨k, hk'⟩ = (x (k + hd.val * (2 * ℓ))).I
      rw [Nat.add_comm]; exact e1
    · show σF' ⟨k, hk'⟩ = (x (k + hd.val * (2 * ℓ))).M
      rw [Nat.add_comm]; exact e2
    · show σI'' ⟨k, hk'⟩ = (x (k + hd'.val * (2 * ℓ))).M
      rw [Nat.add_comm]; exact e3
    · show σF'' ⟨k, hk'⟩ = (x (k + hd'.val * (2 * ℓ))).F
      rw [Nat.add_comm]; exact e4
  · intro k hk
    have h2ℓ : 0 < 2 * ℓ := by omega
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · refine h2 ⟨k, hk⟩ ?_
      rcases hb with hb | hb
      · exact Or.inl ((Nat.div_lt_iff_lt_mul h2ℓ).mp hb)
      · exact Or.inr (by
          have := (Nat.le_div_iff_mul_le h2ℓ).mp hb
          nlinarith [this])
    · refine h3 ⟨k, hk⟩ ?_
      rcases hb with hb | hb
      · exact Or.inl ((Nat.div_lt_iff_lt_mul h2ℓ).mp hb)
      · exact Or.inr (by
          have := (Nat.le_div_iff_mul_le h2ℓ).mp hb
          nlinarith [this])

/-- Items 5 and 6 for a whole layer `Li` of `n` nodes of window length `8·(2ℓ)`, together with the
invariant `LayerGood` at the next layer `Li1` (of `2n` nodes of window length `8ℓ`). -/
def StepSpec (M : TuringMachine Γ Q) (Li Li1 : ℕ → ℕ → ConfigTriple Γ Q)
    (Hi : ℕ → Fin 5 × Fin 5) (n ℓ : ℕ) : Prop :=
  LayerGood M Li1 (2 * n) ℓ ∧
    (∀ j < n, ∀ k < 4 * (2 * ℓ),
      psi0 (fun h : Fin 5 => Li j (k + h.val * (2 * ℓ))) (Li1 (2 * j) k) (Hi j) ∧
        psi1 (fun h : Fin 5 => Li j (k + h.val * (2 * ℓ))) (Li1 (2 * j + 1) k) (Hi j)) ∧
    (∀ j < n, ∀ k < 8 * (2 * ℓ), psi2 (Li j k) (Hi j) (k / (2 * ℓ)))

/-- **One layer of the construction**: applying `exists_nodeSpec` (i.e. Lemma 4.5) at each of the
`n` nodes of a good layer produces the whole next layer, together with the layer's shift
assignment `ℍ_i`. The two children of node `j` are placed at indices `2j` and `2j+1`, as Item 5
requires. -/
lemma exists_stepSpec (M : TuringMachine Γ Q) (Li : ℕ → ℕ → ConfigTriple Γ Q) (n ℓ : ℕ)
    (hℓ : 0 < ℓ) (hgood : LayerGood M Li n (2 * ℓ)) :
    ∃ (Li1 : ℕ → ℕ → ConfigTriple Γ Q) (Hi : ℕ → Fin 5 × Fin 5), StepSpec M Li Li1 Hi n ℓ := by
  have key : ∀ j : ℕ, ∃ (c0 c1 : ℕ → ConfigTriple Γ Q) (hh : Fin 5 × Fin 5),
      j < n → NodeSpec M (Li j) c0 c1 hh ℓ := by
    intro j
    by_cases hj : j < n
    · obtain ⟨c0, c1, hh, hspec⟩ := exists_nodeSpec M ℓ hℓ (Li j) (hgood j hj)
      exact ⟨c0, c1, hh, fun _ => hspec⟩
    · exact ⟨Li j, Li j, (0, 0), fun h => absurd h hj⟩
  choose c0 c1 hh hspec using key
  refine ⟨fun j' k => if j' % 2 = 0 then c0 (j' / 2) k else c1 (j' / 2) k, hh, ?_, ?_, ?_⟩
  · intro j' hj'
    have hjn : j' / 2 < n := by omega
    by_cases hp : j' % 2 = 0
    · simpa [hp] using (hspec (j' / 2) hjn).1
    · simpa [hp] using (hspec (j' / 2) hjn).2.1
  · intro j hj k hk
    have e0 : (2 * j) % 2 = 0 := by omega
    have e0' : (2 * j) / 2 = j := by omega
    have e1 : ¬ ((2 * j + 1) % 2 = 0) := by omega
    have e1' : (2 * j + 1) / 2 = j := by omega
    simpa [e0, e0', e1, e1'] using (hspec j hj).2.2.1 k hk
  · intro j hj k hk
    exact (hspec j hj).2.2.2 k hk

/-- One step of the layer construction, as a function: a choice of next layer and shift assignment
satisfying `StepSpec` whenever one exists (and an unused junk value otherwise). -/
noncomputable def stepLayer (M : TuringMachine Γ Q) (Li : ℕ → ℕ → ConfigTriple Γ Q) (n ℓ : ℕ) :
    (ℕ → ℕ → ConfigTriple Γ Q) × (ℕ → Fin 5 × Fin 5) :=
  haveI : Decidable (∃ p : (ℕ → ℕ → ConfigTriple Γ Q) × (ℕ → Fin 5 × Fin 5),
      StepSpec M Li p.1 p.2 n ℓ) := Classical.propDecidable _
  if h : ∃ p : (ℕ → ℕ → ConfigTriple Γ Q) × (ℕ → Fin 5 × Fin 5), StepSpec M Li p.1 p.2 n ℓ then
    h.choose
  else (Li, fun _ => (0, 0))

lemma stepLayer_spec (M : TuringMachine Γ Q) (Li : ℕ → ℕ → ConfigTriple Γ Q) (n ℓ : ℕ)
    (hℓ : 0 < ℓ) (hgood : LayerGood M Li n (2 * ℓ)) :
    StepSpec M Li (stepLayer M Li n ℓ).1 (stepLayer M Li n ℓ).2 n ℓ := by
  have hex : ∃ p : (ℕ → ℕ → ConfigTriple Γ Q) × (ℕ → Fin 5 × Fin 5),
      StepSpec M Li p.1 p.2 n ℓ := by
    obtain ⟨a, b, hab⟩ := exists_stepSpec M Li n ℓ hℓ hgood
    exact ⟨(a, b), hab⟩
  unfold stepLayer
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The `i`-th layer of the recursion tree, i.e. the paper's `𝕋_i`, built by iterating
`stepLayer` from the root layer. -/
noncomputable def buildLayer (M : TuringMachine Γ Q) (t : ℕ) (root : ℕ → ℕ → ConfigTriple Γ Q) :
    ℕ → (ℕ → ℕ → ConfigTriple Γ Q)
  | 0 => root
  | i + 1 => (stepLayer M (buildLayer M t root i) (2 ^ i) (2 ^ (t - (i + 1)))).1

/-- The `i`-th layer's shift assignment, i.e. the paper's `ℍ_i`. -/
noncomputable def buildH (M : TuringMachine Γ Q) (t : ℕ) (root : ℕ → ℕ → ConfigTriple Γ Q)
    (i : ℕ) : ℕ → Fin 5 × Fin 5 :=
  (stepLayer M (buildLayer M t root i) (2 ^ i) (2 ^ (t - (i + 1)))).2

/-- The root layer `𝕋_0`, read off from a triple of `8L`-cell configurations. -/
def rootLayer {L : ℕ} (σI σM σF : TMConfig Γ Q L) (junk : ConfigTriple Γ Q) :
    ℕ → ℕ → ConfigTriple Γ Q := fun _ => tripleFun σI σM σF junk

lemma layerGood_rootLayer (M : TuringMachine Γ Q) {L : ℕ} (σI σM σF : TMConfig Γ Q (8 * L))
    (junk : ConfigTriple Γ Q) (n : ℕ) (hgood : Good M L σI σM σF) :
    LayerGood M (rootLayer σI σM σF junk) n L := by
  intro j _
  simpa [rootLayer] using hgood

/-- **The construction's invariant**: every node of layer `i` is a good triple of
`8·2^{t-i}`-cell configurations. Proved by induction on `i`, each step being one application of
Lemma 4.5 at every node of the layer (`stepLayer_spec`). -/
lemma buildLayer_good (M : TuringMachine Γ Q) (t : ℕ) (root : ℕ → ℕ → ConfigTriple Γ Q)
    (hroot : LayerGood M root 1 (2 ^ t)) :
    ∀ i ≤ t, LayerGood M (buildLayer M t root i) (2 ^ i) (2 ^ (t - i)) := by
  intro i
  induction i with
  | zero => intro _; simpa [buildLayer] using hroot
  | succ i ih =>
    intro hle
    have hpow : (2 : ℕ) ^ (t - i) = 2 * 2 ^ (t - (i + 1)) := by
      have h : t - i = (t - (i + 1)) + 1 := by omega
      rw [h, pow_succ]; ring
    have hgood : LayerGood M (buildLayer M t root i) (2 ^ i) (2 * 2 ^ (t - (i + 1))) := by
      rw [← hpow]; exact ih (by omega)
    have hstep := stepLayer_spec M (buildLayer M t root i) (2 ^ i) (2 ^ (t - (i + 1)))
      (Nat.two_pow_pos _) hgood
    have hnext := hstep.1
    have hpow2 : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [hpow2]
    exact hnext

/-- Arithmetic for the layer construction: at layer `i < t` the window length `2^{t-i}`
is twice the children's `2^{t-(i+1)}`. -/
private lemma two_pow_sub_succ {t i : ℕ} (hi : i < t) :
    (2 : ℕ) ^ (t - i) = 2 * 2 ^ (t - (i + 1)) := by
  have h : t - i = (t - (i + 1)) + 1 := by omega
  rw [h, pow_succ]; ring

/-- **Lemma 4.6, forward direction**: an accepting computation of `M` on `y` within `2^t` steps
yields a satisfying assignment `𝕋`, `ℍ` for the CSP of Items 3–7. -/
theorem accepts_to_cspSatisfies (Mach : BHMachine Q) (t K : ℕ) (y : Fin K → Bool)
    (hacc : Mach.Accepts K y t) :
    ∃ (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5),
      CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ := by
  obtain ⟨σM, σF, hgood, hacc4⟩ := hacc
  set σI := initialConfig K y Mach.qStart t with hσI
  set root := rootLayer σI σM σF ⟨σI (startCell t), σM (startCell t), σF (startCell t)⟩
    with hroot_def
  have hroot : LayerGood Mach.M root 1 (2 ^ t) :=
    layerGood_rootLayer Mach.M _ _ _ _ 1 hgood
  refine ⟨buildLayer Mach.M t root, buildH Mach.M t root, ?_, ?_, ?_, ?_, ?_⟩
  · -- Item 3
    intro k
    show (root 0 k.val).I = σI k
    rw [hroot_def]
    simp only [rootLayer, tripleFun_apply _ _ _ _ k.isLt, Fin.eta]
  · -- Item 4
    show (root 0 (2 * 2 ^ t)).F.2 = some Mach.qAccept
    rw [hroot_def]
    simp only [rootLayer, tripleFun_apply _ _ _ _ (two_mul_two_pow_lt t)]
    exact hacc4
  · -- Item 5
    intro i hi j hj k hk
    have hpow := two_pow_sub_succ (t := t) hi
    have hstep := stepLayer_spec Mach.M (buildLayer Mach.M t root i) (2 ^ i) (2 ^ (t - (i + 1)))
      (Nat.two_pow_pos _) (by rw [← hpow]; exact buildLayer_good Mach.M t root hroot i (by omega))
    have hres := hstep.2.1 j hj k (by rw [← hpow]; exact hk)
    rw [hpow]
    exact hres
  · -- Item 6
    intro i hi j hj k hk
    have hpow := two_pow_sub_succ (t := t) hi
    have hstep := stepLayer_spec Mach.M (buildLayer Mach.M t root i) (2 ^ i) (2 ^ (t - (i + 1)))
      (Nat.two_pow_pos _) (by rw [← hpow]; exact buildLayer_good Mach.M t root hroot i (by omega))
    have hres := hstep.2.2 j hj k (by rw [← hpow]; exact hk)
    rw [hpow]
    exact hres
  · -- Item 7
    intro j hj
    have hleaf := buildLayer_good Mach.M t root hroot t (le_refl t) j (by simpa using hj)
    rw [Nat.sub_self, pow_zero] at hleaf
    exact hleaf

/-! ## Lemma 4.6, reverse direction

The reverse direction cannot simply run the forward construction backwards through
`lemma4_5`'s `mpr`: that direction's hypothesis is that the two *children* are `Good`, and
`Good` includes `Safe` — but nothing in Items 3–7 forces an *internal* node's `I`-configuration
to be safe (only the root's is pinned, by Item 3, and only the leaves' are, by Item 7). What the
CSP does force, and all that is needed, is:

* **head existence** (`LayerHead`, propagated *upwards* from the leaves through Item 5: a node's
  `I`-configuration contains its `0`-child's `I`-configuration as a window, and the leaves' are
  safe hence have a head); and
* the two **successor relations** at each node (`LayerSteps`), also propagated upwards from the
  leaves, *conditionally* on the node's `I`-configuration being valid.

Validity then travels back *down* the tree from the root (which Item 3 pins to the valid
`initialConfig`) inside the induction: a node's `I`-configuration being valid, plus head
existence in the child's window, makes the child's `I`-configuration valid, which unlocks the
child's successor relations, which — via `isNthSuccessor_unrestrict`, the "un-windowing" converse
of `isNthSuccessor_restrict` — reassemble into the node's own successor relations, and in
particular make the node's `M`-configuration valid so that the same argument applies to the second
child.
-/

/-- Transporting an `n`-step run along an equality of step counts. (Stated separately because
`rw` cannot do this in place: the step count and the window length of `IsNthSuccessor` are
different arguments, but in our applications the window length mentions the step count, so
rewriting the latter makes the motive ill-typed.) -/
lemma isNthSuccessor_count_congr {M : TuringMachine Γ Q} {L a b : ℕ} (h : a = b)
    {σ σ' : TMConfig Γ Q L} (hs : IsNthSuccessor M a σ σ') : IsNthSuccessor M b σ σ' := h ▸ hs

/-- The head position of a valid configuration, when a head is visible in one of its windows. -/
lemma head_val_of_restrict_headAt {L off w : ℕ} (hle : off + w ≤ L) (σ : TMConfig Γ Q L)
    (hv : σ.Valid) {p : Fin w} (hp : (σ.restrict off w hle).headAt p) :
    (σ.head hv : ℕ) = off + p.val := by
  have hph : σ.headAt ⟨off + p.val, by omega⟩ := hp
  have := σ.eq_head_of_headAt hv hph
  exact (congrArg Fin.val this).symm

/-- A window of a valid configuration is itself valid, as soon as it contains a head. -/
lemma valid_restrict {L off w : ℕ} (hle : off + w ≤ L) (σ : TMConfig Γ Q L) (hv : σ.Valid)
    {p : Fin w} (hp : (σ.restrict off w hle).headAt p) : (σ.restrict off w hle).Valid := by
  refine ⟨p, hp, ?_⟩
  intro q hq
  have hqh : σ.headAt ⟨off + q.val, by omega⟩ := hq
  have h1 : (σ.head hv : ℕ) = off + q.val := (congrArg Fin.val (σ.eq_head_of_headAt hv hqh)).symm
  have h2 : (σ.head hv : ℕ) = off + p.val := head_val_of_restrict_headAt hle σ hv hp
  exact Fin.ext (by omega)

/-- If a valid configuration's head is visible inside a window, then it has no head outside that
window — the side condition of `isNthSuccessor_unrestrict`. -/
lemma eq_none_outside_of_restrict_headAt {L off w : ℕ} (hle : off + w ≤ L) (σ : TMConfig Γ Q L)
    (hv : σ.Valid) {p : Fin w} (hp : (σ.restrict off w hle).headAt p) :
    ∀ k : Fin L, ((k : ℕ) < off ∨ off + w ≤ (k : ℕ)) → (σ k).2 = none := by
  intro k hk
  refine σ.eq_none_of_ne_head hv ?_
  intro hcontra
  have h2 : (σ.head hv : ℕ) = off + p.val := head_val_of_restrict_headAt hle σ hv hp
  have hkv : (k : ℕ) = off + p.val := by rw [hcontra]; exact h2
  have := p.isLt
  omega

/-- **The un-windowing step**, used for each of the two successor relations of every node in the
reverse direction: if a child's `I`- and `F`-configurations are the corresponding windows of `σ`
and `σ'`, the child's window contains a head, `σ` is valid, `σ'` agrees with `σ` outside the
window, and the child satisfies its two `ℓ`-step successor relations, then `σ'` is the `2ℓ`-th
successor of `σ`. -/
lemma isNthSuccessor_of_child {M : TuringMachine Γ Q} {ℓ off : ℕ}
    {σ σ' : TMConfig Γ Q (8 * (2 * ℓ))} {c : ℕ → ConfigTriple Γ Q}
    (hle : off + 8 * ℓ ≤ 8 * (2 * ℓ)) (hvalid : σ.Valid)
    (hI : nodeI c (8 * ℓ) = σ.restrict off (8 * ℓ) hle)
    (hF : nodeF c (8 * ℓ) = σ'.restrict off (8 * ℓ) hle)
    (hhead : ∃ p : Fin (8 * ℓ), (nodeI c (8 * ℓ)).headAt p)
    (hchild : (nodeI c (8 * ℓ)).Valid →
      IsNthSuccessor M ℓ (nodeI c (8 * ℓ)) (nodeM c (8 * ℓ)) ∧
        IsNthSuccessor M ℓ (nodeM c (8 * ℓ)) (nodeF c (8 * ℓ)))
    (hout : ∀ k : Fin (8 * (2 * ℓ)), ((k : ℕ) < off ∨ off + 8 * ℓ ≤ (k : ℕ)) → σ' k = σ k) :
    IsNthSuccessor M (2 * ℓ) σ σ' := by
  obtain ⟨p, hp⟩ := hhead
  rw [hI] at hp
  have hcvalid : (nodeI c (8 * ℓ)).Valid := by rw [hI]; exact valid_restrict hle σ hvalid hp
  obtain ⟨hleg1, hleg2⟩ := hchild hcvalid
  have hcomp : IsNthSuccessor M (ℓ + ℓ) (nodeI c (8 * ℓ)) (nodeF c (8 * ℓ)) :=
    (isNthSuccessor_add M ℓ ℓ _ _).mpr ⟨nodeM c (8 * ℓ), hleg1, hleg2⟩
  rw [hI, hF] at hcomp
  refine isNthSuccessor_count_congr (a := ℓ + ℓ) (by ring) ?_
  refine isNthSuccessor_unrestrict M off (8 * ℓ) hle (ℓ + ℓ) σ σ' ?_ hout hcomp
  exact eq_none_outside_of_restrict_headAt hle σ hvalid hp

/-- A shift `h ∈ [0,4]` places the length-`8ℓ` child window inside the length-`8·(2ℓ)` parent
window. -/
private lemma finFive_off_le {ℓ : ℕ} (h : Fin 5) : h.val * (2 * ℓ) + 8 * ℓ ≤ 8 * (2 * ℓ) := by
  have h5 : h.val ≤ 4 := by have := h.isLt; omega
  have hA : h.val * (2 * ℓ) ≤ 8 * ℓ := by
    calc h.val * (2 * ℓ) ≤ 4 * (2 * ℓ) := by gcongr
      _ = 8 * ℓ := by ring
  omega

/-- Items 5 and 6 between two consecutive layers — the CSP constraints alone, with no goodness
claim attached (contrast `StepSpec`, which additionally asserts the next layer is good). -/
def StepCons (Li Li1 : ℕ → ℕ → ConfigTriple Γ Q) (Hi : ℕ → Fin 5 × Fin 5) (n ℓ : ℕ) : Prop :=
  (∀ j < n, ∀ k < 4 * (2 * ℓ),
      psi0 (fun h : Fin 5 => Li j (k + h.val * (2 * ℓ))) (Li1 (2 * j) k) (Hi j) ∧
        psi1 (fun h : Fin 5 => Li j (k + h.val * (2 * ℓ))) (Li1 (2 * j + 1) k) (Hi j)) ∧
    (∀ j < n, ∀ k < 8 * (2 * ℓ), psi2 (Li j k) (Hi j) (k / (2 * ℓ)))

/-- Every node of the layer has *at least one* head cell in its `I`-configuration. This is the
weakest consequence of Item 7 that still propagates upwards through Item 5, and it is what makes
a node's window of a valid parent configuration valid in turn. -/
def LayerHead (Li : ℕ → ℕ → ConfigTriple Γ Q) (n L : ℕ) : Prop :=
  ∀ j < n, ∃ p : Fin (8 * L), (nodeI (Li j) (8 * L)).headAt p

/-- Every node of the layer satisfies the two `L`-step successor relations, *provided* its
`I`-configuration is valid. (The CSP does not force validity at internal nodes; the conditional
form lets `layerSteps_of_stepCons` derive a child's validity from its parent's, starting from the
root.) -/
def LayerSteps (M : TuringMachine Γ Q) (Li : ℕ → ℕ → ConfigTriple Γ Q) (n L : ℕ) : Prop :=
  ∀ j < n, (nodeI (Li j) (8 * L)).Valid →
    IsNthSuccessor M L (nodeI (Li j) (8 * L)) (nodeM (Li j) (8 * L)) ∧
      IsNthSuccessor M L (nodeM (Li j) (8 * L)) (nodeF (Li j) (8 * L))

/-- **Head existence propagates upwards** through Item 5: a node's `I`-configuration contains its
`0`-child's `I`-configuration as a window, so a head in the child is a head in the node. -/
lemma layerHead_of_stepCons {Li Li1 : ℕ → ℕ → ConfigTriple Γ Q} {Hi : ℕ → Fin 5 × Fin 5}
    {n ℓ : ℕ} (hcons : StepCons Li Li1 Hi n ℓ) (hhead : LayerHead Li1 (2 * n) ℓ) :
    LayerHead Li n (2 * ℓ) := by
  intro j hj
  obtain ⟨p, hp⟩ := hhead (2 * j) (by omega)
  have hpl : p.val < 8 * ℓ := p.isLt
  have hk : p.val < 4 * (2 * ℓ) := by omega
  have hoff := finFive_off_le (ℓ := ℓ) (Hi j).1
  have hpsi := (hcons.1 j hj p.val hk).1
  refine ⟨⟨p.val + (Hi j).1.val * (2 * ℓ), by omega⟩, ?_⟩
  show ((Li j (p.val + (Hi j).1.val * (2 * ℓ))).I).2 ≠ none
  rw [← hpsi.1]
  exact hp

/-- **The successor relations propagate upwards** through Items 5 and 6. Given a node whose
`I`-configuration is valid: its `0`-child's `I`-configuration is a window of it containing a head,
hence valid, so the child's two `ℓ`-step successor relations are available and
`isNthSuccessor_of_child` reassembles them into the node's first `2ℓ`-step successor relation.
That relation makes the node's `M`-configuration valid, and the same argument with the `1`-child
gives the second one. -/
lemma layerSteps_of_stepCons (M : TuringMachine Γ Q) {Li Li1 : ℕ → ℕ → ConfigTriple Γ Q}
    {Hi : ℕ → Fin 5 × Fin 5} {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (hcons : StepCons Li Li1 Hi n ℓ) (hhead : LayerHead Li1 (2 * n) ℓ)
    (hsteps : LayerSteps M Li1 (2 * n) ℓ) :
    LayerSteps M Li n (2 * ℓ) := by
  intro j hj hvalid
  have h2 : 0 < 2 * ℓ := by omega
  have hle : (Hi j).1.val * (2 * ℓ) + 8 * ℓ ≤ 8 * (2 * ℓ) := finFive_off_le _
  have hle' : (Hi j).2.val * (2 * ℓ) + 8 * ℓ ≤ 8 * (2 * ℓ) := finFive_off_le _
  -- The `0`-child's windows (Item 5, `ψ_0`).
  have hI0 : nodeI (Li1 (2 * j)) (8 * ℓ)
      = (nodeI (Li j) (8 * (2 * ℓ))).restrict ((Hi j).1.val * (2 * ℓ)) (8 * ℓ) hle := by
    funext k
    have hk : k.val < 4 * (2 * ℓ) := by have := k.isLt; omega
    have hpsi := (hcons.1 j hj k.val hk).1
    show (Li1 (2 * j) k.val).I = (Li j ((Hi j).1.val * (2 * ℓ) + k.val)).I
    rw [hpsi.1, Nat.add_comm]
  have hF0 : nodeF (Li1 (2 * j)) (8 * ℓ)
      = (nodeM (Li j) (8 * (2 * ℓ))).restrict ((Hi j).1.val * (2 * ℓ)) (8 * ℓ) hle := by
    funext k
    have hk : k.val < 4 * (2 * ℓ) := by have := k.isLt; omega
    have hpsi := (hcons.1 j hj k.val hk).1
    show (Li1 (2 * j) k.val).F = (Li j ((Hi j).1.val * (2 * ℓ) + k.val)).M
    rw [hpsi.2, Nat.add_comm]
  -- Outside the `0`-child's window nothing changes (Item 6, `ψ_2`, first component).
  have hout0 : ∀ k : Fin (8 * (2 * ℓ)),
      ((k : ℕ) < (Hi j).1.val * (2 * ℓ) ∨ (Hi j).1.val * (2 * ℓ) + 8 * ℓ ≤ (k : ℕ)) →
      nodeM (Li j) (8 * (2 * ℓ)) k = nodeI (Li j) (8 * (2 * ℓ)) k := by
    intro k hk
    have hpsi2 := hcons.2 j hj k.val k.isLt
    show (Li j k.val).M = (Li j k.val).I
    refine hpsi2.1 ?_
    rcases hk with hk | hk
    · exact Or.inl ((Nat.div_lt_iff_lt_mul h2).mpr hk)
    · refine Or.inr ((Nat.le_div_iff_mul_le h2).mpr ?_)
      have hring : ((Hi j).1.val + 4) * (2 * ℓ) = (Hi j).1.val * (2 * ℓ) + 8 * ℓ := by ring
      omega
  have hleg1 : IsNthSuccessor M (2 * ℓ) (nodeI (Li j) (8 * (2 * ℓ)))
      (nodeM (Li j) (8 * (2 * ℓ))) :=
    isNthSuccessor_of_child hle hvalid hI0 hF0 (hhead (2 * j) (by omega))
      (hsteps (2 * j) (by omega)) hout0
  obtain ⟨hvM, -, -⟩ := isNthSuccessor_locality M hleg1 hvalid
  -- The `1`-child's windows (Item 5, `ψ_1`).
  have hI1 : nodeI (Li1 (2 * j + 1)) (8 * ℓ)
      = (nodeM (Li j) (8 * (2 * ℓ))).restrict ((Hi j).2.val * (2 * ℓ)) (8 * ℓ) hle' := by
    funext k
    have hk : k.val < 4 * (2 * ℓ) := by have := k.isLt; omega
    have hpsi := (hcons.1 j hj k.val hk).2
    show (Li1 (2 * j + 1) k.val).I = (Li j ((Hi j).2.val * (2 * ℓ) + k.val)).M
    rw [hpsi.1, Nat.add_comm]
  have hF1 : nodeF (Li1 (2 * j + 1)) (8 * ℓ)
      = (nodeF (Li j) (8 * (2 * ℓ))).restrict ((Hi j).2.val * (2 * ℓ)) (8 * ℓ) hle' := by
    funext k
    have hk : k.val < 4 * (2 * ℓ) := by have := k.isLt; omega
    have hpsi := (hcons.1 j hj k.val hk).2
    show (Li1 (2 * j + 1) k.val).F = (Li j ((Hi j).2.val * (2 * ℓ) + k.val)).F
    rw [hpsi.2, Nat.add_comm]
  have hout1 : ∀ k : Fin (8 * (2 * ℓ)),
      ((k : ℕ) < (Hi j).2.val * (2 * ℓ) ∨ (Hi j).2.val * (2 * ℓ) + 8 * ℓ ≤ (k : ℕ)) →
      nodeF (Li j) (8 * (2 * ℓ)) k = nodeM (Li j) (8 * (2 * ℓ)) k := by
    intro k hk
    have hpsi2 := hcons.2 j hj k.val k.isLt
    show (Li j k.val).F = (Li j k.val).M
    refine hpsi2.2 ?_
    rcases hk with hk | hk
    · exact Or.inl ((Nat.div_lt_iff_lt_mul h2).mpr hk)
    · refine Or.inr ((Nat.le_div_iff_mul_le h2).mpr ?_)
      have hring : ((Hi j).2.val + 4) * (2 * ℓ) = (Hi j).2.val * (2 * ℓ) + 8 * ℓ := by ring
      omega
  have hleg2 : IsNthSuccessor M (2 * ℓ) (nodeM (Li j) (8 * (2 * ℓ)))
      (nodeF (Li j) (8 * (2 * ℓ))) :=
    isNthSuccessor_of_child hle' hvM hI1 hF1 (hhead (2 * j + 1) (by omega))
      (hsteps (2 * j + 1) (by omega)) hout1
  exact ⟨hleg1, hleg2⟩

/-- Items 5 and 6 of the CSP, read at a single layer `i < t` as a `StepCons` between layers `i`
and `i+1` with children's window exponent `d` (so `t - i = d + 1`). -/
lemma stepCons_of_csp {t : ℕ} {𝕋 : ℕ → ℕ → ℕ → ConfigTriple Γ Q}
    {ℍ : ℕ → ℕ → Fin 5 × Fin 5} (h5 : CSPRecursive psi0 psi1 t 𝕋 ℍ)
    (h6 : CSPUnchanged psi2 t 𝕋 ℍ) {i d : ℕ} (hi : i < t) (hd : t - i = d + 1) :
    StepCons (𝕋 i) (𝕋 (i + 1)) (ℍ i) (2 ^ i) (2 ^ d) := by
  have hpow : (2 : ℕ) ^ (t - i) = 2 * 2 ^ d := by rw [hd]; ring
  constructor
  · intro j hj k hk
    have hres := h5 i hi j hj k (by rw [hpow]; exact hk)
    rw [hpow] at hres
    exact hres
  · intro j hj k hk
    have hres := h6 i hi j hj k (by rw [hpow]; exact hk)
    rw [hpow] at hres
    exact hres

/-- **The reverse direction's induction**: at every layer `t - d` of the tree, every node's
`I`-configuration contains a head, and every node satisfies its two `2^d`-step successor
relations as soon as its `I`-configuration is valid. Proved by induction on the depth-from-leaves
`d`: the base case `d = 0` is Item 7, and the inductive step is
`layerHead_of_stepCons`/`layerSteps_of_stepCons` applied to Items 5 and 6. -/
lemma cspSatisfies_layer_invariants (M : TuringMachine Γ Q) {t : ℕ}
    {𝕋 : ℕ → ℕ → ℕ → ConfigTriple Γ Q} {ℍ : ℕ → ℕ → Fin 5 × Fin 5}
    (h5 : CSPRecursive psi0 psi1 t 𝕋 ℍ) (h6 : CSPUnchanged psi2 t 𝕋 ℍ)
    (h7 : CSPLeaves (psi3 M) t 𝕋) :
    ∀ d ≤ t, LayerHead (𝕋 (t - d)) (2 ^ (t - d)) (2 ^ d) ∧
      LayerSteps M (𝕋 (t - d)) (2 ^ (t - d)) (2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, pow_zero]
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨hv, -, -⟩ := (h7 j hj).1
      exact ⟨(nodeI (𝕋 t j) (8 * 1)).head hv, (nodeI (𝕋 t j) (8 * 1)).headAt_head hv⟩
    · intro j hj _
      exact ⟨(h7 j hj).2.1, (h7 j hj).2.2⟩
  | succ d ih =>
    intro hle
    have hi : t - (d + 1) < t := by omega
    have hid : t - d = t - (d + 1) + 1 := by omega
    obtain ⟨hh, hs⟩ := ih (by omega)
    rw [hid, show (2 : ℕ) ^ (t - (d + 1) + 1) = 2 * 2 ^ (t - (d + 1)) from by ring] at hh hs
    have hcons := stepCons_of_csp h5 h6 hi (by omega : t - (t - (d + 1)) = d + 1)
    rw [show (2 : ℕ) ^ (d + 1) = 2 * 2 ^ d from by ring]
    exact ⟨layerHead_of_stepCons hcons hh,
      layerSteps_of_stepCons M (Nat.two_pow_pos d) hcons hh hs⟩

/-- **Lemma 4.6, reverse direction**: a satisfying assignment for the CSP of Items 3–7 yields an
accepting computation of `M` on `y` within `2^t` steps. -/
theorem cspSatisfies_to_accepts (Mach : BHMachine Q) (t K : ℕ) (y : Fin K → Bool)
    {𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q} {ℍ : ℕ → ℕ → Fin 5 × Fin 5}
    (hcsp : CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ) :
    Mach.Accepts K y t := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := hcsp
  have hinv := cspSatisfies_layer_invariants Mach.M h5 h6 h7 t (le_refl t)
  rw [Nat.sub_self, pow_zero] at hinv
  have hroot : nodeI (𝕋 0 0) (8 * 2 ^ t) = initialConfig K y Mach.qStart t := by
    funext k; exact h3 k
  have hvalid : (nodeI (𝕋 0 0) (8 * 2 ^ t)).Valid := by
    rw [hroot]; exact valid_initialConfig K y Mach.qStart t
  obtain ⟨hleg1, hleg2⟩ := hinv.2 0 Nat.one_pos hvalid
  rw [hroot] at hleg1
  exact ⟨nodeM (𝕋 0 0) (8 * 2 ^ t), nodeF (𝕋 0 0) (8 * 2 ^ t),
    ⟨safe_initialConfig K y Mach.qStart t, hleg1, hleg2⟩, h4⟩

/-! ## Lemma 4.6 -/

/-- **Lemma 4.6 (Reduction to a CSP)**, concrete form: `M` accepts `y ∈ {0,1}^K` within `2^t`
steps if and only if the CSP of Items 3–7, with the four fixed constraint functions `psi0`–`psi3`,
is satisfiable. -/
theorem accepts_iff_cspSatisfies (Mach : BHMachine Q) (t K : ℕ) (y : Fin K → Bool) :
    Mach.Accepts K y t ↔
      ∃ (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5),
        CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ :=
  ⟨accepts_to_cspSatisfies Mach t K y, fun ⟨_, _, h⟩ => cspSatisfies_to_accepts Mach t K y h⟩

/-- **Lemma 4.6 (Reduction to a CSP)**, in the paper's own existential phrasing: for every Turing
machine `M` there exist *fixed* functions `ψ_0, ψ_1, ψ_2, ψ_3` — independent of `t`, `K`, `y` and
of the tree indices `i`, `j`, `k` — such that for every `t` and every `K < 2^t`, `M` accepts
`y ∈ {0,1}^K` within `2^t` steps iff there are functions `𝕋_0,…,𝕋_t` and `ℍ_0,…,ℍ_t` satisfying
Items 1–7. (The hypothesis `K < 2^t` is stated for faithfulness; the proof does not need it,
because `initialConfig` truncates the input to the `8·2^t`-cell window anyway.) -/
theorem lemma4_6 (Mach : BHMachine Q) :
    ∃ (ψ₀ ψ₁ : Psi01 TapeAlphabet Q) (ψ₂ : Psi2 TapeAlphabet Q) (ψ₃ : Psi3 TapeAlphabet Q),
      ∀ (t K : ℕ) (y : Fin K → Bool), K < 2 ^ t →
        (Mach.Accepts K y t ↔
          ∃ (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5),
            CSPSatisfies ψ₀ ψ₁ ψ₂ ψ₃ Mach K y t 𝕋 ℍ) :=
  ⟨psi0, psi1, psi2, psi3 Mach.M, fun t K y _ => accepts_iff_cspSatisfies Mach t K y⟩

/-- Lemma 4.6 for the abstract `BoundedHalting` predicate of `PCP.BGHSV05.Coloring.DeBruijnGraph`,
instantiated at `BHMachine.Accepts`: bounded halting holds iff the CSP of Items 3–7, with the
constraint functions `psi0`–`psi3`, is satisfiable. -/
theorem boundedHalting_iff_cspSatisfies (Mach : BHMachine Q) (K : ℕ) (y : Fin K → Bool) (t : ℕ) :
    BoundedHalting (fun {K} y t => Mach.Accepts K y t) K y t ↔
      ∃ (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5),
        CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ :=
  accepts_iff_cspSatisfies Mach t K y

end

end
end PCP.BGHSV05
