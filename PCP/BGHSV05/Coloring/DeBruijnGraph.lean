import Mathlib

/-!
# A Universal Graph Coloring Problem (BGHSV §4)

This file formalizes **Definition 4.1** (`DeBruijnVertex`, `ExtendedDeBruijnGraph`, the extended
de Bruijn graph `𝒟ℬ_{k,l}`) and **Definition 4.3** (`GeneralizedDeBruijnGraphColoring`, the
Generalized deBruijn Graph Coloring problem) of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short
PCPs Verifiable in Polylogarithmic Time* (§4), together with Lemma 4.5 and the Turing-machine
apparatus it needs.

These are the combinatorial objects on which §4's reduction (Theorem 4.4, via the
Pippenger–Fischer oblivious Turing-machine simulation, Lemma 4.5, and the CSP reduction,
Lemma 4.6) and the arithmetization of §5–§6 are built. The file also defines the abstract
bounded-halting predicate `BoundedHalting` (Definition 4.2).

Theorem 4.4 itself, as the paper states it, is unprovable: it universally quantifies over an
arbitrary (possibly uncomputable) `Accept` predicate, which no fixed coloring problem can decide,
and its consistency condition inherits the monotone-decreasing defect of Definition 4.3 (see
`PCP/BGHSV05/ERRATA.md`, entry E6). Theorem 4.4 is instead proved for concrete Turing machines
and the corrected consistency condition: `PCP.BGHSV05.exists_deBruijnColoringUniversal_corrected` in
`PCP.BGHSV05.Coloring.DeBruijnEmbedding`.

## Modeling notes

* A vertex of `𝒟ℬ_{k,l}` (Definition 4.1) is a layer index together with a `k`-bit string. We
  represent the `k`-bit string as a Boolean-valued function `Fin k → Bool` (as elsewhere in this
  library, e.g. `PCP.RobustLTC.Word`), and the layer as `Fin l`.
* Definition 4.3's fifth parameter, the "uniform `NC₁` family of type-assignments", is recorded
  here as a plain function `(t : ℕ) → DeBruijnVertex (t + 3) ((t + 3) ^ 2) → VType` — i.e. we
  keep the *data* (one type-assignment map per size parameter `t`) but do not additionally encode
  or enforce the `NC₁`/logspace-uniformity complexity bound on how that map is computed. This
  mirrors the treatment of `timeBound` in `PCP.BGHSV05.Basic`: the complexity bound is part of
  the paper's efficiency claim, not part of the definition of the coloring problem as a
  combinatorial object, and omitting it does not change which inputs are accepted.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- **Definition 4.1** (vertices of the extended de Bruijn graph `𝒟ℬ_{k,l}`): a layer index in
`Fin l` together with a `k`-bit string, represented as a Boolean-valued function `Fin k → Bool`. -/
def DeBruijnVertex (k l : ℕ) : Type := Fin l × (Fin k → Bool)

namespace DeBruijnVertex

variable {k l : ℕ}

/-- The layer `i` of a de Bruijn vertex. -/
def layer (v : DeBruijnVertex k l) : Fin l := v.1

/-- The `k`-bit string `(b_0, …, b_{k-1})` labeling a de Bruijn vertex. -/
def bits (v : DeBruijnVertex k l) : Fin k → Bool := v.2

end DeBruijnVertex

/-- Flip the `i`-th bit of a `k`-bit string, leaving all other bits unchanged. -/
def flipBit {k : ℕ} (v : Fin k → Bool) (i : Fin k) : Fin k → Bool :=
  Function.update v i (!v i)

variable {k l : ℕ} [NeZero k] [NeZero l]

/-- `i* = i mod k` (Definition 4.1): the bit position flipped by the "branching" out-edge leaving
a vertex in layer `i`. -/
def deBruijnFlipIndex (i : Fin l) : Fin k :=
  ⟨i.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩

/-- **Definition 4.1**: the two out-edges of the extended de Bruijn graph `𝒟ℬ_{k,l}` leaving a
vertex `v` in layer `i`, both pointing into layer `i + 1 mod l`: the "straight" edge `Γ_{i,0}`
(`branch = false`) leaves the `k`-bit string unchanged, while the "flipped" edge `Γ_{i,1}`
(`branch = true`) flips its `i mod k`-th bit. -/
def deBruijnSucc (v : DeBruijnVertex k l) (branch : Bool) : DeBruijnVertex k l :=
  (v.layer + 1, if branch then flipBit v.bits (deBruijnFlipIndex v.layer) else v.bits)

/-- `Γ_{i,0}`: the "straight" out-edge of Definition 4.1. -/
def deBruijnSucc0 (v : DeBruijnVertex k l) : DeBruijnVertex k l := deBruijnSucc v false

/-- `Γ_{i,1}`: the "flipped" out-edge of Definition 4.1. -/
def deBruijnSucc1 (v : DeBruijnVertex k l) : DeBruijnVertex k l := deBruijnSucc v true

/-- **Definition 4.1**: the extended de Bruijn graph `𝒟ℬ_{k,l} = (V, E)`, presented as
its edge relation on `DeBruijnVertex k l` (the vertex set `V` is `DeBruijnVertex k l` itself): an
edge from `v` to `w` exists iff `w` is one of `v`'s two labeled out-neighbors `Γ_{i,0}(v)` or
`Γ_{i,1}(v)`. -/
def ExtendedDeBruijnGraph (k l : ℕ) [NeZero k] [NeZero l] :
    DeBruijnVertex k l → DeBruijnVertex k l → Prop :=
  fun v w => w = deBruijnSucc0 v ∨ w = deBruijnSucc1 v

/-- `t + 3 ≠ 0`, so `DeBruijnVertex (t + 3) l` and `deBruijnSucc` are well-defined for the graph
`𝒢_t = 𝒟ℬ_{t+3,(t+3)²}` of Definition 4.3. -/
instance instNeZeroAddThree (t : ℕ) : NeZero (t + 3) := ⟨by omega⟩

/-- `(t + 3) ^ 2 ≠ 0`, the layer-count instance for `𝒢_t = 𝒟ℬ_{t+3,(t+3)²}` (Definition 4.3). -/
instance instNeZeroSqAddThree (t : ℕ) : NeZero ((t + 3) ^ 2) := ⟨by positivity⟩

/-- Encode a natural number `n` as a `k`-bit string via its base-2 digits (bit `i` is
`Nat.testBit n i`): the numbering convention Definition 4.3 uses for "vertex number `n`" within a
layer. -/
def natToDeBruijnBits (k : ℕ) (n : ℕ) : Fin k → Bool := fun i => n.testBit i.val

/-- The vertex numbered `n` in layer `0` of `𝒢_t = 𝒟ℬ_{t+3,(t+3)²}` (Definition 4.3's "vertex
number `n` in layer `0`" indexing convention, used to state the input-consistency condition). -/
def deBruijnVertexOfIndex (t n : ℕ) : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
  (⟨0, by positivity⟩, natToDeBruijnBits (t + 3) n)

/-- **Definition 4.3** (Generalized deBruijn Graph Coloring), the five fixed finite parameters
defining an instance of the problem, with respect to the family `𝒢_t = 𝒟ℬ_{t+3,(t+3)²}` of
extended de Bruijn graphs (Definition 4.1). -/
structure GeneralizedDeBruijnGraphColoring where
  /-- (1) the finite color set `𝒞`. -/
  Color : Type
  [colorFintype : Fintype Color]
  /-- (2) the extraction function `f_extract : 𝒞 → {0,1} ∪ {⊥}` (`none` standing for `⊥`). -/
  extract : Color → Option Bool
  /-- (3) the finite vertex-type set `𝒱`. -/
  VType : Type
  [vtypeFintype : Fintype VType]
  /-- (4) the type-coloring constraint `f_color : 𝒱 × 𝒞³ → {0,1}` (`false` standing for `0`,
  i.e. "constraint satisfied", matching condition (1) of Definition 4.3 below). -/
  colorConstraint : VType → Color → Color → Color → Bool
  /-- (5) the uniform `NC₁` family of type-assignments `f_{v-type} = {f_{v-type}^{(t)} : V_t →
  𝒱}_{t ∈ ℕ}`, one map per size parameter `t`; the `NC₁` complexity bound is not modeled
  (see the module docstring). -/
  vType : (t : ℕ) → DeBruijnVertex (t + 3) ((t + 3) ^ 2) → VType

namespace GeneralizedDeBruijnGraphColoring

attribute [instance] colorFintype vtypeFintype

variable (P : GeneralizedDeBruijnGraphColoring)

/-- Condition (1) of Definition 4.3: the coloring `C` of `𝒢_t` satisfies the coloring constraints
induced by `vType` and `colorConstraint` — for every vertex `v`, `f_color` applied to `v`'s type
and the colors of `v` and its two out-neighbors evaluates to `0` (`false`). -/
def SatisfiesColoringConstraints (t : ℕ)
    (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color) : Prop :=
  ∀ v, P.colorConstraint (P.vType t v) (C v) (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v)) = false

/-- Condition (2) of Definition 4.3: the coloring `C` of `𝒢_t` is consistent with the input
`y : Fin K → Bool`, i.e. for `1 ≤ i ≤ K`, extracting the color of the `(2 · 2^t + i)`-th vertex in
layer `0` recovers `y_i` (indices shifted to `Fin K`, i.e. `0 ≤ i.val < K`). -/
def ConsistentWithInput (t K : ℕ) (y : Fin K → Bool)
    (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color) : Prop :=
  ∀ i : Fin K,
    P.extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val))) = some (y i)

/-- **Definition 4.3**: the decision problem itself. For a size parameter `t` and an input
`y : Fin K → Bool`, there exists a coloring of `𝒢_t` that both satisfies the coloring constraints
and is consistent with `y`. The paper restricts to `K < 2^t` (so that `y` fits within `𝒢_t`'s
layer-`0` numbering); the definition does not impose this. -/
def Accepts (t K : ℕ) (y : Fin K → Bool) : Prop :=
  ∃ C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color,
    P.SatisfiesColoringConstraints t C ∧ P.ConsistentWithInput t K y C

end GeneralizedDeBruijnGraphColoring

/-! ## Lemma 4.5: the recursive characterization of "good" configuration triples

This section formalizes the abstract single-tape Turing-machine apparatus (`Λ`, configurations,
validity, `head`, successors) that BGHSV set up in the paragraph preceding Lemma 4.5, and then
**Lemma 4.5** itself: the "windowed recursive doubling" fact underlying the Pippenger–Fischer
oblivious simulation, which Lemma 4.6/4.7 use to reduce `BoundedHalting` to a CSP and thence to
`GeneralizedDeBruijnGraphColoring`.

**Modeling note on Lemma 4.5's own statement.** The paper states Lemma 4.5 for `8L`-symbol
configurations recursing into "good triples of `4L`-symbol configurations". Under the general
"good triple" notion (parameterized by a step-count `n`, for configurations of length `8n`), a
"good triple of `4L`-symbol configurations" implicitly has step-count `L / 2`, so `4L = 8·(L/2)`
— which requires `L` even. The paper never states this evenness hypothesis explicitly, but it
holds automatically at every recursive call actually made by Lemma 4.6 (there `L = 2^{t-i}` for
`i < t`, always even). Rather than adding a `2 ∣ L` hypothesis to `Good`/`Safe`
(which are otherwise stated for a general step-count parameter), `lemma4_5` below is stated
directly with the *even* case built in: its step-count parameter is `ℓ`, standing for `L / 2`, so
the parent triple has step-count `2 * ℓ` (`= L`) and the child triples have step-count `ℓ`
(`= L / 2`) — an equivalent, faithful restatement for exactly the even `L` this lemma is ever
applied to.

**Proof outline.** `lemma4_5` is proved in both directions out of two dual
windowing principles:

* big → small (`isSuccessor_restrict` / `isNthSuccessor_restrict`): a run of the full tape
  restricts to a run of a window, provided the head keeps margin `n` inside it. Specialized to
  Lemma 4.5 in `good_restrict`, whose window offset comes from `exists_window_offset` (the paper's
  `h = ⌊head/L⌋ - 1` or `- 2` case split).
* small → big (`isSuccessor_unrestrict` / `isNthSuccessor_unrestrict`, via `TMConfig.graft`): a
  run of a window lifts to a run of the full tape, provided nothing outside the window carries a
  head or changes. Specialized to Lemma 4.5 in `isNthSuccessor_of_good_restrict`.

The paper's own proof sketch does the first informally ("the head remains in the interval `[hL,
hL+4L]`") and dismisses the second as "straightforward"; both are spelled out here.
-/

/-- The three possible head-movement directions of a Turing-machine step: `δ_M : Q × Γ → Q × Γ ×
{-1,0,+1}` (paragraph preceding Lemma 4.5). -/
inductive TMDir
  | left
  | stay
  | right
  deriving DecidableEq

/-- The integer displacement (`-1`, `0`, or `+1`) corresponding to a `TMDir`. -/
def TMDir.toInt : TMDir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A (single-tape) Turing machine: a state set `Q`, tape alphabet `Γ`, and transition function
`δ_M : Q × Γ → Q × Γ × {-1,0,+1}` (paragraph preceding Lemma 4.5). We do not separately track a
start/accept state or require `Γ = {0,1,⊔}` concretely, since Lemma 4.5 (unlike `BoundedHalting`)
does not depend on those choices. -/
structure TuringMachine (Γ Q : Type*) where
  /-- The transition function `δ_M`. -/
  δ : Q → Γ → Q × Γ × TMDir

variable {Γ Q : Type*}

/-- A cell's contents `Λ = Γ × ({⊥} ∪ Q)`: a tape symbol, together with `none` (standing for `⊥`)
or `some q` recording that the head is at this cell in state `q` (paragraph preceding Lemma 4.5).
-/
abbrev TMCell (Γ Q : Type*) := Γ × Option Q

/-- A (partial) configuration of length `L`: a function `σ : [0,L-1] → Λ` (paragraph preceding
Lemma 4.5). -/
def TMConfig (Γ Q : Type*) (L : ℕ) : Type _ := Fin L → TMCell Γ Q

namespace TMConfig

variable {L : ℕ}

/-- `σ`'s tape symbol `σ_s(i)` at cell `i`. -/
def sym (σ : TMConfig Γ Q L) (i : Fin L) : Γ := (σ i).1

/-- Whether `σ`'s head is at cell `i`, i.e. `σ_q(i) ≠ ⊥`. -/
def headAt (σ : TMConfig Γ Q L) (i : Fin L) : Prop := (σ i).2 ≠ none

/-- `σ` is a *valid* configuration: exactly one cell has the head (paragraph preceding
Lemma 4.5). -/
def Valid (σ : TMConfig Γ Q L) : Prop := ∃! i, σ.headAt i

/-- The (unique) head position `head(σ)` of a valid configuration. -/
noncomputable def head (σ : TMConfig Γ Q L) (hv : σ.Valid) : Fin L := hv.choose

lemma headAt_head (σ : TMConfig Γ Q L) (hv : σ.Valid) : σ.headAt (σ.head hv) := hv.choose_spec.1

lemma eq_head_of_headAt (σ : TMConfig Γ Q L) (hv : σ.Valid) {i : Fin L} (hi : σ.headAt i) :
    i = σ.head hv := hv.choose_spec.2 i hi

/-- In a valid configuration every cell other than the head cell carries `⊥` (no state). -/
lemma eq_none_of_ne_head (σ : TMConfig Γ Q L) (hv : σ.Valid) {k : Fin L} (hk : k ≠ σ.head hv) :
    (σ k).2 = none := by
  by_contra hc
  exact hk (σ.eq_head_of_headAt hv hc)

end TMConfig

/-- `σ'` is the successor of `σ` (both configurations of length `L`): `σ'` results from one step
of `M` applied to `σ`'s (unique) head cell, and that step does not move the head outside the
window `[0,L-1]` (paragraph preceding Lemma 4.5). Spelled out equationally (rather than via
`TMConfig.head`) so that validity of `σ` and the successor equations are both witnessed by the
same existential data. -/
def IsSuccessor (M : TuringMachine Γ Q) {L : ℕ} (σ σ' : TMConfig Γ Q L) : Prop :=
  ∃ (i : Fin L) (q : Q), (σ i).2 = some q ∧ (∀ k : Fin L, k ≠ i → (σ k).2 = none) ∧
    ∃ j : ℤ, j = (i : ℤ) + (M.δ q (σ.sym i)).2.2.toInt ∧ 0 ≤ j ∧ j < L ∧
      ∀ k : Fin L,
        σ' k = (if k = i then (M.δ q (σ.sym i)).2.1 else σ.sym k,
                 if (k : ℤ) = j then some (M.δ q (σ.sym i)).1 else none)

/-- `σ'` is the `n`-th successor of `σ`: `σ'` results from `n` steps of `M`, none of which leave
the window (paragraph preceding Lemma 4.5). -/
def IsNthSuccessor (M : TuringMachine Γ Q) {L : ℕ} : ℕ → TMConfig Γ Q L → TMConfig Γ Q L → Prop
  | 0, σ, σ' => σ' = σ
  | n + 1, σ, σ' => ∃ σm, IsNthSuccessor M n σ σm ∧ IsSuccessor M σm σ'

/-- A valid `8L`-symbol configuration `σ` is *safe* if its head is in the "middle half"
`[2L,6L-1]` (paragraph preceding Lemma 4.5). -/
def Safe (L : ℕ) (σ : TMConfig Γ Q (8 * L)) : Prop :=
  ∃ hv : σ.Valid, 2 * L ≤ (σ.head hv : ℕ) ∧ (σ.head hv : ℕ) ≤ 6 * L - 1

/-- A triple `(σ_I,σ_M,σ_F)` of `8L`-symbol configurations is *good* if `σ_I` is safe, `σ_M` is
the `L`-th successor of `σ_I`, and `σ_F` is the `L`-th successor of `σ_M` (paragraph preceding
Lemma 4.5). -/
def Good (M : TuringMachine Γ Q) (L : ℕ) (σI σM σF : TMConfig Γ Q (8 * L)) : Prop :=
  Safe L σI ∧ IsNthSuccessor M L σI σM ∧ IsNthSuccessor M L σM σF

/-- **Single-step locality** (the TM-step reasoning underlying Lemma 4.5, elided by the
paper's own proof sketch): a single step of `M` produces a valid configuration whose head moved by
at most one cell from `σ`'s head, and leaves every cell other than the old and new head positions
unchanged. This is the fact that lets a bounded number of steps only affect a bounded window
of the tape. -/
lemma isSuccessor_locality (M : TuringMachine Γ Q) {L : ℕ} {σ σ' : TMConfig Γ Q L}
    (hs : IsSuccessor M σ σ') (hv : σ.Valid) :
    ∃ hv' : σ'.Valid,
      |(σ'.head hv' : ℤ) - (σ.head hv : ℤ)| ≤ 1 ∧
      ∀ k : Fin L, k ≠ σ.head hv → k ≠ σ'.head hv' → σ' k = σ k := by
  obtain ⟨i, q, hiq, hu, j, hjdef, hj0, hjL, heq⟩ := hs
  have hii : σ.headAt i := by simp [TMConfig.headAt, hiq]
  have hi : i = σ.head hv := σ.eq_head_of_headAt hv hii
  have hjnat : j.toNat < L := by omega
  have hjval : ((⟨j.toNat, hjnat⟩ : Fin L) : ℤ) = j := by
    simp only; omega
  set j' : Fin L := ⟨j.toNat, hjnat⟩ with hj'_def
  have hheadAt' : ∀ k : Fin L, σ'.headAt k ↔ (k : ℤ) = j := by
    intro k
    unfold TMConfig.headAt
    rw [heq k]
    by_cases hk : (k : ℤ) = j <;> simp [hk]
  have hv' : σ'.Valid := by
    refine ⟨j', (hheadAt' j').mpr hjval, ?_⟩
    intro k hk
    have hkj : (k : ℤ) = j := (hheadAt' k).mp hk
    have hkj2 : (k : ℤ) = (j' : ℤ) := by rw [hjval]; exact hkj
    exact Fin.ext (by exact_mod_cast hkj2)
  have hheadR : σ'.head hv' = j' := (σ'.eq_head_of_headAt hv' ((hheadAt' j').mpr hjval)).symm
  refine ⟨hv', ?_, ?_⟩
  · have hdiff : (j' : ℤ) - (i : ℤ) = (M.δ q (σ.sym i)).2.2.toInt := by
      rw [hjval, hjdef]; ring
    rw [← hi, hheadR, hdiff]
    rcases (M.δ q (σ.sym i)).2.2 <;> simp [TMDir.toInt]
  · intro k hk1 hk2
    have hki : k ≠ i := hi ▸ hk1
    have hkj' : k ≠ j' := hheadR ▸ hk2
    have hknj : (k : ℤ) ≠ j := by
      intro hcontra
      exact hkj' (Fin.ext (by rw [← hjval] at hcontra; exact_mod_cast hcontra))
    have hunone : (σ k).2 = none := hu k hki
    rw [heq k]
    simp only [ite_eq_right hki, ite_eq_right hknj]
    exact Prod.ext rfl hunone.symm

/-- **`n`-step locality.** Iterating `isSuccessor_locality`: `n` steps of `M` move the head by at
most `n` cells, and leave every cell more than `n` away from the original head position
unchanged. This is exactly the "head cannot move outside the window" fact BGHSV's own text
invokes (parenthetically) to justify that `σ_M`/`σ_F` in a good triple are well-defined, and is
also used in Lemma 4.5's forward direction. -/
lemma isNthSuccessor_locality (M : TuringMachine Γ Q) {L n : ℕ} {σ σ' : TMConfig Γ Q L}
    (hn : IsNthSuccessor M n σ σ') (hv : σ.Valid) :
    ∃ hv' : σ'.Valid,
      |(σ'.head hv' : ℤ) - (σ.head hv : ℤ)| ≤ (n : ℤ) ∧
      ∀ k : Fin L, (n : ℤ) < |(k : ℤ) - (σ.head hv : ℤ)| → σ' k = σ k := by
  induction n generalizing σ' with
  | zero =>
    simp only [IsNthSuccessor] at hn
    subst hn
    exact ⟨hv, by simp, fun k _ => rfl⟩
  | succ n ih =>
    obtain ⟨σm, hnm, hstep⟩ := hn
    obtain ⟨hvm, hboundm, hfarm⟩ := ih hnm
    obtain ⟨hv', hbound1, hfar1⟩ := isSuccessor_locality M hstep hvm
    have hboundm' := abs_le.mp hboundm
    have hbound1' := abs_le.mp hbound1
    refine ⟨hv', ?_, ?_⟩
    · rw [abs_le]
      push_cast
      omega
    · intro k hk
      rw [lt_abs] at hk
      push_cast at hk
      have hkm : (1 : ℤ) < |(k : ℤ) - (σm.head hvm : ℤ)| := by
        rw [lt_abs]
        omega
      have hkne1 : k ≠ σm.head hvm := by
        intro hcontra
        rw [hcontra] at hkm
        simp at hkm
      have hkne2 : k ≠ σ'.head hv' := by
        intro hcontra
        rw [hcontra] at hkm
        linarith [hbound1]
      have hstep_eq : σ' k = σm k := hfar1 k hkne1 hkne2
      have hfar_eq : σm k = σ k := by
        apply hfarm k
        rw [lt_abs]
        omega
      rw [hstep_eq, hfar_eq]

/-- **Composition of `IsNthSuccessor`.** Splitting an `(a+b)`-step run into an `a`-step run
followed by a `b`-step run (used to extract the "halfway" configuration in Lemma 4.5). -/
lemma isNthSuccessor_add (M : TuringMachine Γ Q) {L : ℕ} (a b : ℕ) (σ σ'' : TMConfig Γ Q L) :
    IsNthSuccessor M (a + b) σ σ'' ↔
      ∃ σm, IsNthSuccessor M a σ σm ∧ IsNthSuccessor M b σm σ'' := by
  induction b generalizing σ'' with
  | zero => simp [IsNthSuccessor]
  | succ b ih =>
    constructor
    · rintro ⟨σp, hp, hs⟩
      obtain ⟨σm, ham, hmp⟩ := (ih σp).mp hp
      exact ⟨σm, ham, σp, hmp, hs⟩
    · rintro ⟨σm, ham, σp, hmp, hs⟩
      exact ⟨σp, (ih σp).mpr ⟨σm, ham, hmp⟩, hs⟩

/-- The length-`width` window of `σ` starting at offset `off`: `i ↦ σ(off + i)` (used to state
Lemma 4.5's recursive decomposition, items (1)–(3)). -/
def TMConfig.restrict {L : ℕ} (σ : TMConfig Γ Q L) (off width : ℕ) (h : off + width ≤ L) :
    TMConfig Γ Q width :=
  fun i => σ ⟨off + i, by omega⟩

/-- If a valid configuration's head lies inside the window, then the windowed configuration is
again valid, with its head at the shifted index. -/
lemma TMConfig.restrict_valid_head {L : ℕ} (σ : TMConfig Γ Q L) (hv : σ.Valid) (off width : ℕ)
    (h : off + width ≤ L) (hlo : off ≤ (σ.head hv : ℕ)) (hhi : (σ.head hv : ℕ) < off + width) :
    ∃ hv' : (σ.restrict off width h).Valid,
      ((σ.restrict off width h).head hv' : ℕ) + off = (σ.head hv : ℕ) := by
  have hw : (σ.head hv : ℕ) - off < width := by omega
  have hidx : (⟨off + ((σ.head hv : ℕ) - off), by omega⟩ : Fin L) = σ.head hv :=
    Fin.ext (by simp only; omega)
  have hhead' : (σ.restrict off width h).headAt ⟨(σ.head hv : ℕ) - off, hw⟩ := by
    show σ.headAt ⟨off + ((σ.head hv : ℕ) - off), by omega⟩
    rw [hidx]
    exact σ.headAt_head hv
  have hv' : (σ.restrict off width h).Valid := by
    refine ⟨⟨(σ.head hv : ℕ) - off, hw⟩, hhead', ?_⟩
    intro y hy
    have hylt : (y : ℕ) < width := y.isLt
    have hy' : σ.headAt ⟨off + (y : ℕ), by omega⟩ := hy
    have hval := congrArg Fin.val (σ.eq_head_of_headAt hv hy')
    simp only at hval
    exact Fin.ext (by simp only; omega)
  refine ⟨hv', ?_⟩
  rw [((σ.restrict off width h).eq_head_of_headAt hv' hhead').symm]
  simp only
  omega

/-- **Restriction commutes with a single step**, provided the head stays strictly inside the
window (margin `1` on each side, room enough for the `±1` head movement of a single step). This is
the local, one-step core of the "windowed recursive doubling" fact (Lemma 4.5). -/
lemma isSuccessor_restrict (M : TuringMachine Γ Q) {L : ℕ} {σ σ' : TMConfig Γ Q L}
    (hs : IsSuccessor M σ σ') (hv : σ.Valid) (off width : ℕ) (h : off + width ≤ L)
    (hlo : off + 1 ≤ (σ.head hv : ℕ)) (hhi : (σ.head hv : ℕ) + 1 ≤ off + width - 1) :
    IsSuccessor M (σ.restrict off width h) (σ'.restrict off width h) := by
  obtain ⟨i, q, hiq, hu, j, hjdef, hj0, hjL, heq⟩ := hs
  have hii : σ.headAt i := by simp [TMConfig.headAt, hiq]
  have hi : i = σ.head hv := σ.eq_head_of_headAt hv hii
  have hilo : off ≤ (i : ℕ) := by rw [← hi] at hlo; omega
  have hihi : (i : ℕ) + 2 ≤ off + width := by rw [← hi] at hhi; omega
  -- `i' : Fin width` is `i`'s position within the window; `hidxN` is the clean `ℕ`-level
  -- identity connecting the two indices (all further arithmetic routes through it, rather than
  -- letting `omega` see raw unreduced `Fin`-literal projections).
  have hi'lt : (i : ℕ) - off < width := by omega
  set i' : Fin width := ⟨(i : ℕ) - off, hi'lt⟩ with hi'_def
  have hi'val : (i' : ℕ) = (i : ℕ) - off := rfl
  have hidxN : off + (i' : ℕ) = (i : ℕ) := by omega
  have hsymeq0 : (σ.restrict off width h).sym i' = σ.sym i := by
    have hidx : (⟨off + (i' : ℕ), by omega⟩ : Fin L) = i := Fin.ext hidxN
    show (σ ⟨off + (i' : ℕ), by omega⟩).1 = (σ i).1
    rw [hidx]
  have hd_bound : -1 ≤ (M.δ q (σ.sym i)).2.2.toInt ∧ (M.δ q (σ.sym i)).2.2.toInt ≤ 1 := by
    rcases (M.δ q (σ.sym i)).2.2 <;> simp [TMDir.toInt]
  refine ⟨i', q, ?_, ?_, j - off, ?_, by omega, by omega, ?_⟩
  · have hidx : (⟨off + (i' : ℕ), by omega⟩ : Fin L) = i := Fin.ext hidxN
    show (σ.restrict off width h i').2 = some q
    show (σ ⟨off + (i' : ℕ), by omega⟩).2 = some q
    rw [hidx, hiq]
  · intro k hk
    show (σ.restrict off width h k).2 = none
    show (σ ⟨off + (k : ℕ), by omega⟩).2 = none
    apply hu
    intro hcontra
    apply hk
    have hkN : off + (k : ℕ) = (i : ℕ) := by
      have := congrArg Fin.val hcontra
      simpa using this
    exact Fin.ext (by omega)
  · rw [hsymeq0, hjdef]
    push_cast [hidxN.symm]
    ring
  · intro k
    show σ'.restrict off width h k =
        (if k = i' then (M.δ q ((σ.restrict off width h).sym i')).2.1
           else σ.sym (⟨off + (k : ℕ), by omega⟩ : Fin L),
          if ((k : Fin width) : ℤ) = j - off then
            some (M.δ q ((σ.restrict off width h).sym i')).1 else none)
    rw [hsymeq0]
    show σ' ⟨off + (k : ℕ), by omega⟩ =
        (if k = i' then (M.δ q (σ.sym i)).2.1 else σ.sym (⟨off + (k : ℕ), by omega⟩ : Fin L),
          if ((k : Fin width) : ℤ) = j - off then some (M.δ q (σ.sym i)).1 else none)
    rw [heq ⟨off + (k : ℕ), by omega⟩]
    congr 1
    · by_cases hk : k = i'
      · have hkN : (k : ℕ) = (i' : ℕ) := by rw [hk]
        have heqi : (⟨off + (k : ℕ), by omega⟩ : Fin L) = i := Fin.ext (by simp only; omega)
        rw [ite_eq_left heqi, ite_eq_left hk]
      · have hkN : (k : ℕ) ≠ (i' : ℕ) := fun hcontra => hk (Fin.ext hcontra)
        have hne : (⟨off + (k : ℕ), by omega⟩ : Fin L) ≠ i := by
          intro hcontra
          exact hkN (by have := congrArg Fin.val hcontra; simp only at this; omega)
        rw [ite_eq_right hne, ite_eq_right hk]
    · by_cases hk : ((k : Fin width) : ℤ) = j - off
      · have heq2 : ((⟨off + (k : ℕ), by omega⟩ : Fin L) : ℤ) = j := by
          simp only; push_cast; omega
        rw [ite_eq_left heq2, ite_eq_left hk]
      · have hne : ¬ ((⟨off + (k : ℕ), by omega⟩ : Fin L) : ℤ) = j := by
          simp only; push_cast; omega
        rw [ite_eq_right hne, ite_eq_right hk]

/-- **Restriction commutes with `n` steps**, provided the head stays with margin `n` on each
side of the window throughout (enough room to absorb `n` further steps of `±1` drift without ever
leaving the window). Obtained from `isSuccessor_restrict` by induction, using
`isNthSuccessor_locality` to control how far the head can have drifted at each intermediate step.
This is the main step of Lemma 4.5's forward direction: it lets us pass from the top-level `L`-step
good triple to the two `L/2`-step good triples on the `4L`-windows. -/
lemma isNthSuccessor_restrict (M : TuringMachine Γ Q) {L : ℕ} {σ σ' : TMConfig Γ Q L}
    (hv : σ.Valid) (off width : ℕ) (h : off + width ≤ L) :
    ∀ n : ℕ, IsNthSuccessor M n σ σ' →
      off + n ≤ (σ.head hv : ℕ) → (σ.head hv : ℕ) + n ≤ off + width - 1 →
      IsNthSuccessor M n (σ.restrict off width h) (σ'.restrict off width h) := by
  intro n
  induction n generalizing σ' with
  | zero =>
    intro hn _ _
    simp only [IsNthSuccessor] at hn
    subst hn
    rfl
  | succ n ih =>
    intro hn hlo hhi
    obtain ⟨σm, hnm, hstep⟩ := hn
    have hlo' : off + n ≤ (σ.head hv : ℕ) := by omega
    have hhi' : (σ.head hv : ℕ) + n ≤ off + width - 1 := by omega
    obtain ⟨hvm, hboundm, -⟩ := isNthSuccessor_locality M hnm hv
    have hboundm' := abs_le.mp hboundm
    have hlom : off + 1 ≤ (σm.head hvm : ℕ) := by
      have h1 : (off : ℤ) + (n + 1) ≤ (σ.head hv : ℤ) := by exact_mod_cast hlo
      omega
    have hhim : (σm.head hvm : ℕ) + 1 ≤ off + width - 1 := by
      have h1 : (σ.head hv : ℤ) + (n + 1) ≤ (off : ℤ) + width - 1 := by
        have hw : (1 : ℕ) ≤ off + width := by omega
        exact_mod_cast hhi
      omega
    have hrestr : IsNthSuccessor M n (σ.restrict off width h) (σm.restrict off width h) :=
      ih hnm hlo' hhi'
    have hstep' : IsSuccessor M (σm.restrict off width h) (σ'.restrict off width h) :=
      isSuccessor_restrict M hstep hvm off width h hlom hhim
    exact ⟨σm.restrict off width h, hrestr, hstep'⟩

/-- The configuration `σ` with its length-`width` window at offset `off` overwritten by `τ`: the
inverse operation to `TMConfig.restrict`. It is used to rebuild the intermediate *full*
configurations of an `n`-step run out of the intermediate *windowed* ones, which is what makes the
"un-windowing" induction (`isNthSuccessor_unrestrict`) go through. -/
def TMConfig.graft {L : ℕ} (σ : TMConfig Γ Q L) (off width : ℕ) (τ : TMConfig Γ Q width) :
    TMConfig Γ Q L :=
  fun k => if hk : (k : ℕ) < off ∨ off + width ≤ (k : ℕ) then σ k else τ ⟨(k : ℕ) - off, by omega⟩

/-- Outside the grafted window, `σ.graft off width τ` agrees with `σ`. -/
lemma TMConfig.graft_outside {L : ℕ} (σ : TMConfig Γ Q L) (off width : ℕ)
    (τ : TMConfig Γ Q width) (k : Fin L) (hk : (k : ℕ) < off ∨ off + width ≤ (k : ℕ)) :
    σ.graft off width τ k = σ k := dite_eq_left hk

/-- Grafting is a section of restriction: the window of `σ.graft off width τ` is `τ` itself. -/
lemma TMConfig.restrict_graft {L : ℕ} (σ : TMConfig Γ Q L) (off width : ℕ)
    (h : off + width ≤ L) (τ : TMConfig Γ Q width) :
    (σ.graft off width τ).restrict off width h = τ := by
  funext i
  have hi : (i : ℕ) < width := i.isLt
  show σ.graft off width τ ⟨off + (i : ℕ), by omega⟩ = τ i
  show (if _ : off + (i : ℕ) < off ∨ off + width ≤ off + (i : ℕ) then _
    else τ ⟨off + (i : ℕ) - off, by omega⟩) = τ i
  rw [dite_eq_right (by omega)]
  exact congrArg τ (Fin.ext (by simp))

/-- **Restriction reflects a single step** (the converse of `isSuccessor_restrict`): if `σ` has no
head outside the window, `σ'` agrees with `σ` outside the window, and the two windows are related
by one step of `M`, then the *full* configurations are related by one step of `M`.

Note no margin hypothesis is needed here: `IsSuccessor` on the window already asserts that the new
head position stays inside the window, and the head of `σ` is forced to be the (unique) head of
the window. -/
lemma isSuccessor_unrestrict (M : TuringMachine Γ Q) {L : ℕ} {σ σ' : TMConfig Γ Q L}
    (off width : ℕ) (h : off + width ≤ L)
    (hnohead : ∀ k : Fin L, ((k : ℕ) < off ∨ off + width ≤ (k : ℕ)) → (σ k).2 = none)
    (houtside : ∀ k : Fin L, ((k : ℕ) < off ∨ off + width ≤ (k : ℕ)) → σ' k = σ k)
    (hs : IsSuccessor M (σ.restrict off width h) (σ'.restrict off width h)) :
    IsSuccessor M σ σ' := by
  obtain ⟨i', q, hiq, hu, j', hjdef, hj0, hjw, heq⟩ := hs
  have hi'lt : (i' : ℕ) < width := i'.isLt
  have hsym : σ.sym ⟨off + (i' : ℕ), by omega⟩ = (σ.restrict off width h).sym i' := rfl
  -- Every cell of `σ` other than the windowed head cell `off + i'` carries `⊥`.
  have hnone : ∀ k : Fin L, k ≠ (⟨off + (i' : ℕ), by omega⟩ : Fin L) → (σ k).2 = none := by
    intro k hk
    by_cases hin : (k : ℕ) < off ∨ off + width ≤ (k : ℕ)
    · exact hnohead k hin
    · simp only [not_or, not_lt, not_le] at hin
      have hkw : (k : ℕ) - off < width := by omega
      have hres := hu ⟨(k : ℕ) - off, hkw⟩ (by
        intro hcontra
        have hval : (k : ℕ) - off = (i' : ℕ) := congrArg Fin.val hcontra
        exact hk (Fin.ext (by simp only; omega)))
      have hidx : (⟨off + ((k : ℕ) - off), by omega⟩ : Fin L) = k := Fin.ext (by simp only; omega)
      rw [← hidx]
      exact hres
  refine ⟨⟨off + (i' : ℕ), by omega⟩, q, hiq, hnone, j' + off, ?_, by omega, by omega, ?_⟩
  · rw [hsym, hjdef]
    push_cast
    ring
  · intro k
    rw [hsym]
    by_cases hin : (k : ℕ) < off ∨ off + width ≤ (k : ℕ)
    · rw [houtside k hin]
      have hki : k ≠ (⟨off + (i' : ℕ), by omega⟩ : Fin L) := by
        intro hc
        rw [hc] at hin
        simp only at hin
        omega
      have hkj : ¬ ((k : ℤ) = j' + off) := by
        have : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
        rcases hin with hin | hin
        · have : ((k : ℕ) : ℤ) < off := by exact_mod_cast hin
          omega
        · have : ((off + width : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hin
          push_cast at this
          omega
      rw [ite_eq_right hki, ite_eq_right hkj]
      exact Prod.ext rfl (hnone k hki)
    · simp only [not_or, not_lt, not_le] at hin
      have hkw : (k : ℕ) - off < width := by omega
      have hidx : (⟨off + ((k : ℕ) - off), by omega⟩ : Fin L) = k := Fin.ext (by simp only; omega)
      have hlhs : (σ'.restrict off width h) ⟨(k : ℕ) - off, hkw⟩ = σ' k := by
        show σ' ⟨off + ((k : ℕ) - off), by omega⟩ = σ' k
        rw [hidx]
      rw [← hlhs, heq ⟨(k : ℕ) - off, hkw⟩]
      have hcond1 : ((⟨(k : ℕ) - off, hkw⟩ : Fin width) = i') ↔
          (k = (⟨off + (i' : ℕ), by omega⟩ : Fin L)) := by
        rw [Fin.ext_iff, Fin.ext_iff]
        simp only
        omega
      have hcond2 : (((⟨(k : ℕ) - off, hkw⟩ : Fin width) : ℤ) = j') ↔ ((k : ℤ) = j' + off) := by
        simp only
        omega
      congr 1
      · by_cases hc : (⟨(k : ℕ) - off, hkw⟩ : Fin width) = i'
        · rw [ite_eq_left hc, ite_eq_left (hcond1.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun hcc => hc (hcond1.mpr hcc))]
          exact congrArg (fun x => (σ x).1) hidx
      · by_cases hc : (((⟨(k : ℕ) - off, hkw⟩ : Fin width) : ℤ) = j')
        · rw [ite_eq_left hc, ite_eq_left (hcond2.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun hcc => hc (hcond2.mpr hcc))]

/-- **Restriction reflects `n` steps** (the converse of `isNthSuccessor_restrict`): if `σ` has no
head outside the window and `σ'` agrees with `σ` outside the window, then an `n`-step run *of the
windows* lifts to an `n`-step run of the full configurations.

This is the "un-windowing" fact behind Lemma 4.5's reverse direction. The induction works
because the intermediate windowed configurations can be `graft`ed back into `σ` to produce
intermediate *full* configurations satisfying the very same two side conditions. -/
lemma isNthSuccessor_unrestrict (M : TuringMachine Γ Q) {L : ℕ} (off width : ℕ)
    (h : off + width ≤ L) :
    ∀ (n : ℕ) (σ σ' : TMConfig Γ Q L),
      (∀ k : Fin L, ((k : ℕ) < off ∨ off + width ≤ (k : ℕ)) → (σ k).2 = none) →
      (∀ k : Fin L, ((k : ℕ) < off ∨ off + width ≤ (k : ℕ)) → σ' k = σ k) →
      IsNthSuccessor M n (σ.restrict off width h) (σ'.restrict off width h) →
      IsNthSuccessor M n σ σ' := by
  intro n
  induction n with
  | zero =>
    intro σ σ' _ houtside hn
    simp only [IsNthSuccessor] at hn ⊢
    funext k
    by_cases hin : (k : ℕ) < off ∨ off + width ≤ (k : ℕ)
    · exact houtside k hin
    · simp only [not_or, not_lt, not_le] at hin
      have hkw : (k : ℕ) - off < width := by omega
      have hidx : (⟨off + ((k : ℕ) - off), by omega⟩ : Fin L) = k := Fin.ext (by simp only; omega)
      have := congrFun hn ⟨(k : ℕ) - off, hkw⟩
      show σ' k = σ k
      rw [← hidx]
      exact this
  | succ n ih =>
    intro σ σ' hnohead houtside hn
    obtain ⟨ρw, hnρ, hsρ⟩ := hn
    refine ⟨σ.graft off width ρw, ?_, ?_⟩
    · refine ih σ (σ.graft off width ρw) hnohead
        (fun k hk => σ.graft_outside off width ρw k hk) ?_
      rw [σ.restrict_graft off width h ρw]
      exact hnρ
    · refine isSuccessor_unrestrict M off width h ?_ ?_ ?_
      · intro k hk
        rw [σ.graft_outside off width ρw k hk]
        exact hnohead k hk
      · intro k hk
        rw [σ.graft_outside off width ρw k hk]
        exact houtside k hk
      · rw [σ.restrict_graft off width h ρw]
        exact hsρ

/-- **The offset arithmetic of Lemma 4.5's forward direction.** Writing `L = 2ℓ`, a head position
`p ∈ [L, 7L-1]` admits an offset `h ∈ [0,4]` with `p ∈ [hL + L, hL + 3L - 1]`, i.e. `p` lies in
the middle half of the length-`4L` window `[hL, hL + 4L - 1]`.

This is the paper's two-case construction `h = ⌊p/L⌋ - 1` if `⌊p/L⌋ < 5`, and `h = ⌊p/L⌋ - 2`
otherwise (the case split is what keeps `h ≥ 0` while also keeping the window inside `[0,8L-1]`).
Applied to `head(σ_I)` it yields the paper's `h`, and applied to `head(σ_M)` its `h'`. -/
lemma exists_window_offset {ℓ p : ℕ} (hℓ : 0 < ℓ) (hlo : 2 * ℓ ≤ p) (hhi : p < 14 * ℓ) :
    ∃ c : ℕ, c ≤ 4 ∧ c * (2 * ℓ) + 2 * ℓ ≤ p ∧ p ≤ c * (2 * ℓ) + 6 * ℓ - 1 := by
  have h2ℓ : 0 < 2 * ℓ := by omega
  have hdm := Nat.div_add_mod p (2 * ℓ)
  have hmod : p % (2 * ℓ) < 2 * ℓ := Nat.mod_lt _ h2ℓ
  have hb1 : 1 ≤ p / (2 * ℓ) := (Nat.le_div_iff_mul_le h2ℓ).mpr (by omega)
  have hb7 : p / (2 * ℓ) < 7 := (Nat.div_lt_iff_lt_mul h2ℓ).mpr (by omega)
  by_cases hcase : p / (2 * ℓ) < 5
  · obtain ⟨c, hc⟩ : ∃ c, p / (2 * ℓ) = c + 1 := ⟨p / (2 * ℓ) - 1, by omega⟩
    have hring : 2 * ℓ * (c + 1) = c * (2 * ℓ) + 2 * ℓ := by ring
    rw [hc] at hdm
    exact ⟨c, by omega, by omega, by omega⟩
  · obtain ⟨c, hc⟩ : ∃ c, p / (2 * ℓ) = c + 2 := ⟨p / (2 * ℓ) - 2, by omega⟩
    have hring : 2 * ℓ * (c + 2) = c * (2 * ℓ) + 4 * ℓ := by ring
    rw [hc] at hdm
    exact ⟨c, by omega, by omega, by omega⟩

/-- **The forward direction of Lemma 4.5, in reusable form.** If the head of `σ` lies in the
middle half `[off + 2ℓ, off + 6ℓ - 1]` of the length-`8ℓ` window at offset `off`, then restricting
a `2ℓ`-step run `σ ⤳ τ` to that window yields a *good* triple with step count `ℓ`, whose middle
configuration is the window of the run's halfway configuration.

Both child triples of Lemma 4.5 are instances of this: the first with `σ = σ_I`, `τ = σ_M` and
`off = h·L`, the second with `σ = σ_M`, `τ = σ_F` and `off = h'·L`. -/
lemma good_restrict (M : TuringMachine Γ Q) {ℓ : ℕ} {σ τ : TMConfig Γ Q (8 * (2 * ℓ))}
    (hℓ : 0 < ℓ) (off : ℕ) (hoff : off + 8 * ℓ ≤ 8 * (2 * ℓ)) (hv : σ.Valid)
    (hlo : off + 2 * ℓ ≤ (σ.head hv : ℕ)) (hhi : (σ.head hv : ℕ) ≤ off + 6 * ℓ - 1)
    (hn : IsNthSuccessor M (2 * ℓ) σ τ) :
    ∃ σmid : TMConfig Γ Q (8 * ℓ),
      Good M ℓ (σ.restrict off (8 * ℓ) hoff) σmid (τ.restrict off (8 * ℓ) hoff) := by
  obtain ⟨σh, h1, h2⟩ := (isNthSuccessor_add M ℓ ℓ σ τ).mp (by rwa [← two_mul])
  obtain ⟨hv', hhead'⟩ := σ.restrict_valid_head hv off (8 * ℓ) hoff (by omega) (by omega)
  obtain ⟨hvh, hboundh, -⟩ := isNthSuccessor_locality M h1 hv
  have hboundh' := abs_le.mp hboundh
  refine ⟨σh.restrict off (8 * ℓ) hoff, ⟨hv', by omega, by omega⟩, ?_, ?_⟩
  · exact isNthSuccessor_restrict M hv off (8 * ℓ) hoff ℓ h1 (by omega) (by omega)
  · exact isNthSuccessor_restrict M hvh off (8 * ℓ) hoff ℓ h2 (by omega) (by omega)

/-- **The reverse direction of Lemma 4.5, in reusable form.** If a `2ℓ`-step run happens *inside*
the length-`8ℓ` window at offset `off` — witnessed by a good length-`8ℓ` triple with step count
`ℓ` whose end configurations are the windows of `σ` and `τ` — and `τ` agrees with `σ` outside that
window, then `τ` is the `2ℓ`-th successor of `σ` on the full length-`16ℓ` tape.

This is the exact converse of `good_restrict`, and is where `isNthSuccessor_unrestrict` is used:
the child triple's safety supplies the validity of the *window* of `σ`, which (given `σ`'s own
validity) pins `σ`'s head inside the window and hence forces `σ` to carry no head outside it. -/
lemma isNthSuccessor_of_good_restrict (M : TuringMachine Γ Q) {ℓ : ℕ}
    {σ τ : TMConfig Γ Q (8 * (2 * ℓ))} (off : ℕ) (hoff : off + 8 * ℓ ≤ 8 * (2 * ℓ))
    (hv : σ.Valid) {β : TMConfig Γ Q (8 * ℓ)}
    (hg : Good M ℓ (σ.restrict off (8 * ℓ) hoff) β (τ.restrict off (8 * ℓ) hoff))
    (houtside : ∀ i : Fin (8 * (2 * ℓ)), ((i : ℕ) < off ∨ off + 8 * ℓ ≤ (i : ℕ)) → τ i = σ i) :
    IsNthSuccessor M (2 * ℓ) σ τ := by
  obtain ⟨hsafe', h1, h2⟩ := hg
  obtain ⟨hv', -, -⟩ := hsafe'
  -- `σ`'s head is the head of its window, hence lies inside the window.
  have hwlt : (((σ.restrict off (8 * ℓ) hoff).head hv') : ℕ) < 8 * ℓ :=
    ((σ.restrict off (8 * ℓ) hoff).head hv').isLt
  have hheadin : off + (((σ.restrict off (8 * ℓ) hoff).head hv') : ℕ) = (σ.head hv : ℕ) := by
    have hh : σ.headAt ⟨off + (((σ.restrict off (8 * ℓ) hoff).head hv') : ℕ), by omega⟩ :=
      (σ.restrict off (8 * ℓ) hoff).headAt_head hv'
    have := congrArg Fin.val (σ.eq_head_of_headAt hv hh)
    simpa using this
  refine isNthSuccessor_unrestrict M off (8 * ℓ) hoff (2 * ℓ) σ τ ?_ houtside ?_
  · intro k hk
    refine σ.eq_none_of_ne_head hv ?_
    intro hc
    have := congrArg Fin.val hc
    omega
  · have hsplit : IsNthSuccessor M (ℓ + ℓ) (σ.restrict off (8 * ℓ) hoff)
        (τ.restrict off (8 * ℓ) hoff) := (isNthSuccessor_add M ℓ ℓ _ _).mpr ⟨β, h1, h2⟩
    rwa [← two_mul] at hsplit

/-- Arithmetic helper for Lemma 4.5's statement: `h·(2ℓ) + i < 16ℓ` for `h ∈ [0,4]` and
`i < 8ℓ`. -/
lemma finFive_mul_two_add_lt {ℓ i : ℕ} (hd : Fin 5) (hi : i < 8 * ℓ) :
    hd.val * (2 * ℓ) + i < 8 * (2 * ℓ) := by
  have h5 : hd.val < 5 := hd.isLt
  interval_cases hd.val <;> omega

/-- **The forward direction of Lemma 4.5**: a good triple of length-`16ℓ` configurations
decomposes into two good triples of length-`8ℓ` configurations, sitting at offsets `h·2ℓ` and
`h'·2ℓ` determined by the head positions of `σ_I` and `σ_M` (`exists_window_offset`), outside of
which `σ_M` (resp. `σ_F`) agrees with `σ_I` (resp. `σ_M`). -/
private lemma lemma4_5_mp (M : TuringMachine Γ Q) (ℓ : ℕ) (σI σM σF : TMConfig Γ Q (8 * (2 * ℓ)))
    (hgood : Good M (2 * ℓ) σI σM σF) :
    ∃ (hd hd' : Fin 5) (σI' σM' σF' σI'' σM'' σF'' : TMConfig Γ Q (8 * ℓ)),
      Good M ℓ σI' σM' σF' ∧ Good M ℓ σI'' σM'' σF'' ∧
      (∀ i : Fin (8 * ℓ),
        σI' i = σI ⟨hd.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd i.isLt⟩ ∧
        σF' i = σM ⟨hd.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd i.isLt⟩ ∧
        σI'' i = σM ⟨hd'.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd' i.isLt⟩ ∧
        σF'' i = σF ⟨hd'.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd' i.isLt⟩) ∧
      (∀ i : Fin (8 * (2 * ℓ)),
        ((i : ℕ) < hd.val * (2 * ℓ) ∨ hd.val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σM i = σI i) ∧
      (∀ i : Fin (8 * (2 * ℓ)),
        ((i : ℕ) < hd'.val * (2 * ℓ) ∨ hd'.val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σF i = σM i) := by
  obtain ⟨hsafe, hIM, hMF⟩ := hgood
  obtain ⟨hvI, hIlo, hIhi⟩ := hsafe
  have hIlt : (σI.head hvI : ℕ) < 8 * (2 * ℓ) := (σI.head hvI).isLt
  have hℓ : 0 < ℓ := by omega
  obtain ⟨hvM, hboundM, hfarM⟩ := isNthSuccessor_locality M hIM hvI
  obtain ⟨hvF, hboundF, hfarF⟩ := isNthSuccessor_locality M hMF hvM
  have hboundM' := abs_le.mp hboundM
  -- The two window offsets `h·L` and `h'·L`, from the head positions of `σ_I` and `σ_M`.
  obtain ⟨c, hc4, hclo, hchi⟩ :=
    exists_window_offset (ℓ := ℓ) (p := (σI.head hvI : ℕ)) hℓ (by omega) (by omega)
  obtain ⟨c', hc'4, hc'lo, hc'hi⟩ :=
    exists_window_offset (ℓ := ℓ) (p := (σM.head hvM : ℕ)) hℓ (by omega) (by omega)
  have hoff : c * (2 * ℓ) + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    have := Nat.mul_le_mul_right (2 * ℓ) hc4
    omega
  have hoff' : c' * (2 * ℓ) + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    have := Nat.mul_le_mul_right (2 * ℓ) hc'4
    omega
  obtain ⟨σmid1, hgood1⟩ := good_restrict M hℓ (c * (2 * ℓ)) hoff hvI hclo hchi hIM
  obtain ⟨σmid2, hgood2⟩ := good_restrict M hℓ (c' * (2 * ℓ)) hoff' hvM hc'lo hc'hi hMF
  -- Items (2) and (3): outside the respective windows nothing changes, by `n`-step locality.
  have hitem2 : ∀ i : Fin (8 * (2 * ℓ)),
      ((i : ℕ) < c * (2 * ℓ) ∨ c * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σM i = σI i := by
    intro i hi
    refine hfarM i ?_
    rw [lt_abs]
    omega
  have hitem3 : ∀ i : Fin (8 * (2 * ℓ)),
      ((i : ℕ) < c' * (2 * ℓ) ∨ c' * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σF i = σM i := by
    intro i hi
    refine hfarF i ?_
    rw [lt_abs]
    omega
  exact ⟨⟨c, by omega⟩, ⟨c', by omega⟩, _, σmid1, _, _, σmid2, _, hgood1, hgood2,
    fun i => ⟨rfl, rfl, rfl, rfl⟩, hitem2, hitem3⟩

/-- **The reverse direction of Lemma 4.5**: two good length-`8ℓ` child triples sitting at offsets
`h·2ℓ` and `h'·2ℓ`, outside of which nothing changes, reassemble into a good length-`16ℓ` triple.
Each of the two `2ℓ`-step successor relations is recovered by `isNthSuccessor_of_good_restrict`. -/
private lemma lemma4_5_mpr (M : TuringMachine Γ Q) (ℓ : ℕ) (σI σM σF : TMConfig Γ Q (8 * (2 * ℓ)))
    (hsafe : Safe (2 * ℓ) σI)
    (hdec : ∃ (hd hd' : Fin 5) (σI' σM' σF' σI'' σM'' σF'' : TMConfig Γ Q (8 * ℓ)),
      Good M ℓ σI' σM' σF' ∧ Good M ℓ σI'' σM'' σF'' ∧
      (∀ i : Fin (8 * ℓ),
        σI' i = σI ⟨hd.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd i.isLt⟩ ∧
        σF' i = σM ⟨hd.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd i.isLt⟩ ∧
        σI'' i = σM ⟨hd'.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd' i.isLt⟩ ∧
        σF'' i = σF ⟨hd'.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd' i.isLt⟩) ∧
      (∀ i : Fin (8 * (2 * ℓ)),
        ((i : ℕ) < hd.val * (2 * ℓ) ∨ hd.val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σM i = σI i) ∧
      (∀ i : Fin (8 * (2 * ℓ)),
        ((i : ℕ) < hd'.val * (2 * ℓ) ∨ hd'.val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σF i = σM i)) :
    Good M (2 * ℓ) σI σM σF := by
  obtain ⟨hd, hd', σI', σM', σF', σI'', σM'', σF'', hg1, hg2, hitem1, hitem2, hitem3⟩ := hdec
  obtain ⟨hvI, -⟩ := id hsafe
  -- The two windows fit inside the length-`16ℓ` tape because `h, h' ≤ 4`.
  have hoff : hd.val * (2 * ℓ) + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    have h4 : hd.val ≤ 4 := by omega
    have := Nat.mul_le_mul_right (2 * ℓ) h4
    omega
  have hoff' : hd'.val * (2 * ℓ) + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    have h4 : hd'.val ≤ 4 := by omega
    have := Nat.mul_le_mul_right (2 * ℓ) h4
    omega
  -- Item (1) says precisely that the child configurations *are* the windows.
  have eI : σI.restrict (hd.val * (2 * ℓ)) (8 * ℓ) hoff = σI' := funext fun i => (hitem1 i).1.symm
  have eF : σM.restrict (hd.val * (2 * ℓ)) (8 * ℓ) hoff = σF' :=
    funext fun i => (hitem1 i).2.1.symm
  have eI' : σM.restrict (hd'.val * (2 * ℓ)) (8 * ℓ) hoff' = σI'' :=
    funext fun i => (hitem1 i).2.2.1.symm
  have eF' : σF.restrict (hd'.val * (2 * ℓ)) (8 * ℓ) hoff' = σF'' :=
    funext fun i => (hitem1 i).2.2.2.symm
  have hIM : IsNthSuccessor M (2 * ℓ) σI σM := by
    refine isNthSuccessor_of_good_restrict M (β := σM') (hd.val * (2 * ℓ)) hoff hvI ?_ hitem2
    rw [eI, eF]
    exact hg1
  obtain ⟨hvM, -, -⟩ := isNthSuccessor_locality M hIM hvI
  refine ⟨hsafe, hIM, ?_⟩
  refine isNthSuccessor_of_good_restrict M (β := σM'') (hd'.val * (2 * ℓ)) hoff' hvM ?_ hitem3
  rw [eI', eF']
  exact hg2

/-- **Lemma 4.5** (implicit in Pippenger–Fischer [PF79]). The recursive characterization of "good"
configuration triples: a triple `(σ_I,σ_M,σ_F)` of `8L`-symbol configurations with `σ_I` safe is
good iff there exist `h, h' ∈ [0,4]` and two good triples of `4L`-symbol configurations
`(σ_I',σ_M',σ_F')`, `(σ_I'',σ_M'',σ_F'')` with:

1. for every `i ∈ [0,4L-1]`: `σ_I'(i) = σ_I(hL+i)`, `σ_F'(i) = σ_M(hL+i)`, `σ_I''(i) = σ_M(h'L+i)`,
   `σ_F''(i) = σ_F(h'L+i)`;
2. `σ_M(i) = σ_I(i)` for `i ∈ [0,8L-1] \ [hL,hL+4L-1]`;
3. `σ_F(i) = σ_M(i)` for `i ∈ [0,8L-1] \ [h'L,h'L+4L-1]`.

**Modeling note**: stated with `L := 2 * ℓ` (see the module-docstring section above for why: the
even-`L` case is the only one Lemma 4.6 ever invokes, and reparametrizing by `ℓ = L / 2` from the
start lets the child triples' step-count `ℓ` and window length `8 * ℓ = 4 * L` be plain `ℕ`
values rather than needing a `2 ∣ L` hypothesis on `Good`/`Safe`). -/
theorem lemma4_5 (M : TuringMachine Γ Q) (ℓ : ℕ) (σI σM σF : TMConfig Γ Q (8 * (2 * ℓ)))
    (hsafe : Safe (2 * ℓ) σI) :
    Good M (2 * ℓ) σI σM σF ↔
      ∃ (hd hd' : Fin 5) (σI' σM' σF' σI'' σM'' σF'' : TMConfig Γ Q (8 * ℓ)),
        Good M ℓ σI' σM' σF' ∧ Good M ℓ σI'' σM'' σF'' ∧
        (∀ i : Fin (8 * ℓ),
          σI' i = σI ⟨hd.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd i.isLt⟩ ∧
          σF' i = σM ⟨hd.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd i.isLt⟩ ∧
          σI'' i = σM ⟨hd'.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd' i.isLt⟩ ∧
          σF'' i = σF ⟨hd'.val * (2 * ℓ) + i.val, finFive_mul_two_add_lt hd' i.isLt⟩) ∧
        (∀ i : Fin (8 * (2 * ℓ)),
          ((i : ℕ) < hd.val * (2 * ℓ) ∨ hd.val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σM i = σI i) ∧
        (∀ i : Fin (8 * (2 * ℓ)),
          ((i : ℕ) < hd'.val * (2 * ℓ) ∨ hd'.val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σF i = σM i) := by
  constructor
  · exact lemma4_5_mp M ℓ σI σM σF
  · exact lemma4_5_mpr M ℓ σI σM σF hsafe

/-- **Definition 4.2** (Bounded Halting Problem), abstracted: "`M` accepts `y` within `2^t` steps"
is an arbitrary predicate `Accept`. `Nat.testBit`/`natToDeBruijnBits` above fix the encoding
convention relating `y`'s bits to `M`'s tape contents. The concrete Turing-machine acceptance
predicate `BHMachine.Accepts` is defined in `PCP.BGHSV05.Coloring.BoundedHalting`, where
`boundedHalting_accepts` shows that instantiating `Accept` with it gives it back definitionally. -/
def BoundedHalting (Accept : {K : ℕ} → (Fin K → Bool) → ℕ → Prop) (K : ℕ) (y : Fin K → Bool)
    (t : ℕ) : Prop :=
  Accept y t

/- **Theorem 4.4** (Universality of Generalized deBruijn Graph Coloring), as the paper literally
states it.

This statement is false and is not formalized. For any Turing machine `M`, the paper claims there
exist finite parameters (a `GeneralizedDeBruijnGraphColoring`) such that the bounded-halting
problem for `M` is reducible, via the identity mapping on `(y, t)`, to the corresponding
Generalized deBruijn Graph Coloring problem: `M` halts on `y` within `2^t` steps iff
`P.Accepts t K y`. This fails for two independent reasons (see `PCP/BGHSV05/ERRATA.md`, entry E6,
for the second):

1. Quantifying over a fully arbitrary `Accept : {K : ℕ} → (Fin K → Bool) → ℕ → Prop` (rather than
   a concrete, computable Turing-machine acceptance predicate) asks a single *fixed* finite
   coloring problem `P` (with a uniform `NC₁` type assignment, in the paper) to decide an
   arbitrary proposition — false already for, e.g., an uncomputable `Accept`.
2. Even restricted to a concrete machine, `P.Accepts` (Definition 4.3's literal consistency
   condition) is monotone-decreasing in the input length `K`, which bounded halting is not (E6's
   counterexample).

The corrected statement, for a concrete `M : BHMachine Q` and the E6-corrected consistency
condition, is `PCP.BGHSV05.exists_deBruijnColoringUniversal_corrected` in
`PCP.BGHSV05.Coloring.DeBruijnEmbedding`; `exists_deBruijnColoringUniversal_forward` there
records the half of this literal statement that does survive. -/

end

end
end PCP.BGHSV05
