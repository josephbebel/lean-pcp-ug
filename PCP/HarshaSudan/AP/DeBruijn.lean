import Mathlib.Data.ZMod.Basic
import PCP.HarshaSudan.Encoded.BooleanRule.LayerColor
import Mathlib.Data.Fin.Rev
import PCP.Verifier.ThreeSAT
import PCP.BenSassonSudan.Theorem9.CnfEmbedding

/-!
# Definitions 14–16 and Proposition 17: the wrapped de Bruijn graph coloring problem

> Prahladh Harsha, Madhu Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

This file formalizes **Definition 14** (the de Bruijn graph `B_n`),
**Definition 15** (the wrapped de Bruijn graph `𝓑_n`), **Definition 16**
(the coloring problem `de-Bruijn-graph-Color`), and **Proposition 17**
(its NP-hardness, cited from Polishchuk–Spielman [12] / Spielman [16]).

## Relation to the other de Bruijn graphs in the library

Harsha–Sudan's `B_n` (Definition 14) is the **cyclic-shift** graph on `n`-bit strings: vertex
`(x_1,…,x_n)` has out-edges to `(x_2,…,x_n,x_1)` and `(x_2,…,x_n,x_1 ⊕ 1)`, i.e. *shift left,
append a (possibly flipped) copy of the vacated first bit at the end*.

* `PCP.BGHSV05.DeBruijnVertex`/`ExtendedDeBruijnGraph` (Definition 4.1 of BGHSV05) is the
  **bit-flip** de Bruijn graph: a vertex is a *layer* `i : Fin l` together with a `k`-bit string,
  and the branching out-edge flips a *single* bit at a layer-determined position `i mod k`, with
  the non-branching edge advancing only the layer. There is no shift at all.
* `PCP.BenSassonSudan.WrappedDeBruijnVertex` (Ben-Sasson–Sudan's Definition 5.5) pairs a `k`-bit
  word with a cyclic counter `Fin m` and moves along a right cyclic shift, optionally toggling the
  first bit. Bit reversal `reverseWord` conjugates this rule to the left-shift rule
  `deBruijnSucc` used here (`reverseWord_deBruijnSucc`), and `wrappedVertexEquiv` identifies the
  two wrapped vertex types. Proposition 17 is proved by transporting Ben-Sasson–Sudan's de Bruijn
  routing along this equivalence.

The shift graph and the bit-flip graph are isomorphic as unlabelled graphs (the standard de
Bruijn correspondence), but no such isomorphism is stated or used here.

## Erratum: the codomain of `φ : C_1 × C_2^3 → ℤ⁺`

Definition 16 states the coloring condition as `φ(T(v), A(v), A(ϱ_1(v)), A(ϱ_2(v))) = 0` for a
function `φ : C_1 × C_2^3 → ℤ^+` (the **positive** integers). No positive integer is ever equal to
`0`, so as literally stated the coloring condition `φ(⋯) = 0` is satisfiable by no assignment at
all — `de-Bruijn-graph-Color` would trivially have no YES-instances, contradicting Proposition 17's
NP-hardness claim (which needs YES-instances to exist). The evident intent, matching every other
`φ(⋯) = 0`-style constraint in this paper (e.g. Definitions 7, 9, 22), is a codomain that actually
contains `0`; we use `ℕ` (`ℤ^+ ∪ {0}`, the closest reading of the typo) as `DeBruijnColorProblem`'s
`varphi` codomain below.

## Modeling notes

* **`deBruijnSucc`** (Definition 14's successor rule, generalized to a parametrized "bit to append"
  `b : Bool` so it covers both of `B_n`'s two out-edges: `b = false` is the `ϱ_1`-edge, `b = true`
  is the `ϱ_2`-edge) needs `[NeZero n]` so `(0 : Fin n)` (the vacated first bit) and `Fin n`'s
  cyclic `+1` (used only where it provably does not wrap, since the `if` branch handles the
  wraparound case by hand) are meaningful.
* **The wrapped de Bruijn graph `𝓑_n`** (Definition 15) pairs an `n`-bit string with a counter
  modulo `5n`; we use `ZMod (5 * n)` for the counter, whose `+1` is the paper's "addition ... is
  performed modulo `5n`" directly.
* **The extended de Bruijn graph** (the un-numbered paragraph after Definition 15) instead uses a
  *line*, `Fin (5 * n + 1)`, rather than a cycle; it is recorded as the vertex type
  `ExtendedDeBruijnVertex`, without its edge relation.
* **`C_1, C_2` "independent of `n`"** (Definition 16): as with `ψ`'s "constant degree" in
  `PCP.HarshaSudan.AP.Basic`, "independent of `n`" is a claim about a *family*, not
  expressible for a single instance; `DeBruijnColorProblem` fixes one pair of color types, as
  `APInstance.psiDeg` is tracked per instance.
-/

namespace PCP.HarshaSudan
section
open Games

open scoped BigOperators

/-! ## Definition 14: the de Bruijn graph `B_n` -/

/-- The de Bruijn graph successor of `x : Fin n → Bool` appending bit `b`: shift left (drop
`x 0`), append `x 0 ⊕ b` at the end. `b = false` is `B_n`'s first out-edge, `b = true` its
second. -/
def deBruijnSucc {n : ℕ} [NeZero n] (x : Fin n → Bool) (b : Bool) : Fin n → Bool :=
  fun i => if i.val + 1 = n then xor (x 0) b else x (i + 1)

/-- `deBruijnSucc · b` is injective: `x` can be reconstructed from `deBruijnSucc x b` and the
(known) bit `b`, since the shift only ever forgets `x 0`, which is recovered as `xor` of the last
output coordinate with `b`. -/
theorem deBruijnSucc_injective_left {n : ℕ} [NeZero n] (b : Bool) :
    Function.Injective (fun x : Fin n → Bool => deBruijnSucc x b) := by
  intro x1 x2 h
  simp only at h
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  funext j
  by_cases hj : j.val = 0
  · set i0 : Fin n := ⟨n - 1, by omega⟩ with hi0
    have hcond : i0.val + 1 = n := by simp [hi0]; omega
    have heq := congrFun h i0
    simp only [deBruijnSucc, ite_eq_left hcond] at heq
    have hj0 : j = (0 : Fin n) := Fin.ext hj
    subst hj0
    cases hb : x1 0 <;> cases hb2 : x2 0 <;> cases b <;> simp_all [xor]
  · set i : Fin n := ⟨j.val - 1, by omega⟩ with hi
    have hcond : ¬ (i.val + 1 = n) := by simp [hi]; omega
    have heq := congrFun h i
    simp only [deBruijnSucc, ite_eq_right hcond] at heq
    have hij : i + 1 = j := by
      have hival : i.val = j.val - 1 := by rw [hi]
      have hjm1 : j.val - 1 + 1 = j.val := by omega
      apply Fin.ext
      have hval : (i + 1 : Fin n).val = (i.val + 1) % n := by simp [Fin.add_def]
      rw [hval, hival, hjm1, Nat.mod_eq_of_lt j.isLt]
    rwa [hij] at heq

/-- `deBruijnSucc x false ≠ deBruijnSucc x true`: the two out-edges of a de Bruijn vertex are
always distinct, since they differ (at least) at the wrapped-around coordinate. -/
theorem deBruijnSucc_ne {n : ℕ} [NeZero n] (x : Fin n → Bool) :
    deBruijnSucc x false ≠ deBruijnSucc x true := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set i0 : Fin n := ⟨n - 1, by omega⟩ with hi0
  have hcond : i0.val + 1 = n := by simp [hi0]; omega
  intro h
  have heq := congrFun h i0
  simp only [deBruijnSucc, ite_eq_left hcond] at heq
  cases hb : x 0 <;> simp_all [xor]

/-! ### Bit reversal and the Ben-Sasson--Sudan presentation -/

/-- Reverse the coordinates of a Boolean word.  This conjugates the left-shift
presentation used by Harsha--Sudan with Ben-Sasson--Sudan's right cyclic shift. -/
def reverseWord {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => x i.rev

@[simp] theorem reverseWord_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    reverseWord x i = x i.rev := rfl

@[simp] theorem reverseWord_reverseWord {n : ℕ} (x : Fin n → Bool) :
    reverseWord (reverseWord x) = x := by
  funext i
  simp [reverseWord]

/-- Bit reversal sends Harsha--Sudan's left-shift successor to Ben-Sasson--Sudan's
right shift, with the same branch bit. -/
theorem reverseWord_deBruijnSucc {n : ℕ} [NeZero n]
    (x : Fin n → Bool) (b : Bool) :
    reverseWord (deBruijnSucc x b) =
      if b then PCP.BenSassonSudan.toggleFirst (PCP.BenSassonSudan.cyclicShift (reverseWord x))
      else PCP.BenSassonSudan.cyclicShift (reverseWord x) := by
  funext i
  by_cases hi : i = PCP.BenSassonSudan.firstBit
  · subst i
    have hrev : (PCP.BenSassonSudan.firstBit : Fin n).rev = PCP.BenSassonSudan.lastBit := by
      apply Fin.ext
      simp [PCP.BenSassonSudan.firstBit, PCP.BenSassonSudan.lastBit]
    have hrevlast : (PCP.BenSassonSudan.lastBit : Fin n).rev = 0 := by
      apply Fin.ext
      simp [PCP.BenSassonSudan.lastBit]
      omega
    have hlast : (PCP.BenSassonSudan.lastBit : Fin n).val + 1 = n := by
      simp [PCP.BenSassonSudan.lastBit]
      omega
    rw [reverseWord, hrev]
    simp only [deBruijnSucc, hlast, ↓reduceIte]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [PCP.BenSassonSudan.cyclicShift_eq_lastBit]
      simp [reverseWord, hrevlast]
    | true =>
      simp only [↓reduceIte]
      rw [PCP.BenSassonSudan.toggleFirst_eq_not, PCP.BenSassonSudan.cyclicShift_eq_lastBit]
      simp only [reverseWord, hrevlast]
      cases x 0 <;> rfl
  · have hiv : i.val ≠ 0 := by
      intro h
      apply hi
      apply Fin.ext
      simpa [PCP.BenSassonSudan.firstBit] using h
    have hn2 : 2 ≤ n := by omega
    have hrevlt : i.rev.val + 1 < n := by
      simp only [Fin.val_rev]
      omega
    have hrev : i.rev.val + 1 ≠ n := by omega
    have hbound : n - (i.val + 1) + 1 < n := by omega
    have hidx : (i.rev + 1 : Fin n) = (⟨i.val - 1, by omega⟩ : Fin n).rev := by
      apply Fin.ext
      simp [Fin.add_def, Fin.val_rev, Nat.mod_eq_of_lt hbound]
      omega
    rw [reverseWord]
    simp only [deBruijnSucc, hrev, ↓reduceIte]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [PCP.BenSassonSudan.cyclicShift_eq_previous _ hi]
      exact congrArg x hidx
    | true =>
      simp only [↓reduceIte]
      rw [PCP.BenSassonSudan.toggleFirst_eq_self_of_ne _ hi,
        PCP.BenSassonSudan.cyclicShift_eq_previous _ hi]
      exact congrArg x hidx

/-- The inverse conjugacy, used when transporting a Ben-Sasson--Sudan local rule onto
the Harsha--Sudan graph. -/
theorem reverseWord_rspcppSucc {n : ℕ} [NeZero n]
    (x : Fin n → Bool) (b : Bool) :
    reverseWord (if b then PCP.BenSassonSudan.toggleFirst (PCP.BenSassonSudan.cyclicShift x)
      else PCP.BenSassonSudan.cyclicShift x) = deBruijnSucc (reverseWord x) b := by
  have h := congrArg reverseWord (reverseWord_deBruijnSucc (reverseWord x) b)
  simpa using h.symm

/-! ## Definition 15: the wrapped de Bruijn graph `𝓑_n` -/

/-- **Definition 15**: a vertex of the wrapped de Bruijn graph `𝓑_n`, an
`n`-bit string paired with a counter modulo `5n`. -/
abbrev WrappedDeBruijnVertex (n : ℕ) : Type := (Fin n → Bool) × ZMod (5 * n)

/-- The wrapped de Bruijn graph successor: advance the underlying de Bruijn vertex (via
`deBruijnSucc`) and increment the counter modulo `5n`. -/
def wrappedDeBruijnSucc {n : ℕ} [NeZero n] (v : WrappedDeBruijnVertex n) (b : Bool) :
    WrappedDeBruijnVertex n :=
  (deBruijnSucc v.1 b, v.2 + 1)

/-- `ϱ_1`, the first neighbor of `v` in `𝓑_n`. -/
def varrho₁ {n : ℕ} [NeZero n] (v : WrappedDeBruijnVertex n) : WrappedDeBruijnVertex n :=
  wrappedDeBruijnSucc v false

/-- `ϱ_2`, the second neighbor of `v` in `𝓑_n`. -/
def varrho₂ {n : ℕ} [NeZero n] (v : WrappedDeBruijnVertex n) : WrappedDeBruijnVertex n :=
  wrappedDeBruijnSucc v true

/-- The standard equivalence between the Ben-Sasson--Sudan and Harsha--Sudan wrapped
vertex presentations: reverse the word and identify `Fin (5n)` with
`ZMod (5n)`. -/
def wrappedVertexEquiv (n : ℕ) [NeZero n] :
    PCP.BenSassonSudan.WrappedDeBruijnVertex n (5 * n) ≃ WrappedDeBruijnVertex n where
  toFun v := (reverseWord v.1, (ZMod.finEquiv (5 * n)) v.2)
  invFun v := (reverseWord v.1, (ZMod.finEquiv (5 * n)).symm v.2)
  left_inv := by
    intro v
    ext
    · exact congrFun (reverseWord_reverseWord v.1) _
    · simp
  right_inv := by
    intro v
    ext
    · exact congrFun (reverseWord_reverseWord v.1) _
    · simp

theorem finEquiv_wrappedNext {m : ℕ} [NeZero m] (i : Fin m) :
    (ZMod.finEquiv m) (PCP.BenSassonSudan.wrappedNext i) =
      (ZMod.finEquiv m) i + 1 := by
  have hnext : PCP.BenSassonSudan.wrappedNext i = i + 1 := by
    apply Fin.ext
    simp [PCP.BenSassonSudan.wrappedNext, Fin.add_def]
  rw [hnext, map_add, map_one]

/-- `wrappedVertexEquiv` preserves each labelled successor. -/
theorem wrappedVertexEquiv_neighbor {n : ℕ} [NeZero n]
    (b : Bool) (v : PCP.BenSassonSudan.WrappedDeBruijnVertex n (5 * n)) :
    wrappedVertexEquiv n (PCP.BenSassonSudan.wrappedDeBruijnNeighbor b v) =
      wrappedDeBruijnSucc (wrappedVertexEquiv n v) b := by
  apply Prod.ext
  · exact reverseWord_rspcppSucc v.1 b
  · exact finEquiv_wrappedNext v.2

/-- The extended de Bruijn graph's vertex type: an `n`-bit string paired with a counter running
`0, …, 5n` on a *line* rather than a cycle (the un-numbered paragraph after Definition 15). -/
abbrev ExtendedDeBruijnVertex (n : ℕ) : Type := (Fin n → Bool) × Fin (5 * n + 1)

/-! ## Definition 16: `de-Bruijn-graph-Color` -/

/-- **Definition 16**: the fixed, `n`-independent data of the coloring problem
`de-Bruijn-graph-Color` — the two color sets `C_1, C_2` and the local constraint `φ`. See the
module docstring for the `φ : C_1 × C_2^3 → ℤ^+` errata (codomain corrected to `ℕ`). -/
structure DeBruijnColorProblem where
  /-- The color set `C_1` that `T` (the given coloring) takes values in. -/
  C₁ : Type
  [c₁Fintype : Fintype C₁]
  /-- The color set `C_2` that the sought assignment `A` takes values in. -/
  C₂ : Type
  [c₂Fintype : Fintype C₂]
  /-- `φ : C_1 × C_2^3 → ℕ` (see the module docstring for the codomain correction). -/
  varphi : C₁ → C₂ → C₂ → C₂ → ℕ

namespace DeBruijnColorProblem

attribute [instance] c₁Fintype c₂Fintype

variable (P : DeBruijnColorProblem) {n : ℕ} [NeZero n]

/-- **Definition 16**: the coloring `A : V(𝓑_n) → C_2` satisfies the given coloring
`T : V(𝓑_n) → C_1`, i.e. `φ(T(v), A(v), A(ϱ_1(v)), A(ϱ_2(v))) = 0` for every vertex `v`. -/
def SatisfiesColoring (T : WrappedDeBruijnVertex n → P.C₁) (A : WrappedDeBruijnVertex n → P.C₂) :
    Prop :=
  ∀ v : WrappedDeBruijnVertex n, P.varphi (T v) (A v) (A (varrho₁ v)) (A (varrho₂ v)) = 0

/-- **Definition 16** (decision problem): does a satisfying coloring `A` exist for the
given coloring `T`? -/
def Accepts (T : WrappedDeBruijnVertex n → P.C₁) : Prop :=
  ∃ A : WrappedDeBruijnVertex n → P.C₂, P.SatisfiesColoring T A

end DeBruijnColorProblem

/-! ## Proposition 17: NP-hardness of `de-Bruijn-graph-Color` -/

/-! ### A fixed finite symmetric problem of Boolean local truth tables -/

/-- The fixed Proposition 17 problem.  The port tag makes the two-neighbor
constraint symmetric, while `none` is the off-image wildcard needed by
Proposition 23. -/
def booleanRuleColorProblem : DeBruijnColorProblem :=
  { C₁ := BooleanRuleTheoremColor
    C₂ := BooleanRuleProofColor
    varphi := fun t a b c => if ruleColorAccepted t a b c then 0 else 1 }

theorem booleanRuleColorProblem_varphi_eq_zero_iff (t : BooleanRuleTheoremColor)
    (a b c : BooleanRuleProofColor) :
    booleanRuleColorProblem.varphi t a b c = 0 ↔ ruleColorAccepted t a b c := by
  classical
  by_cases h : ruleColorAccepted t a b c <;> simp [booleanRuleColorProblem, h]

@[simp] theorem booleanRuleColorProblem_wildcard (a b c : BooleanRuleProofColor) :
    booleanRuleColorProblem.varphi none a b c = 0 := by
  simp [booleanRuleColorProblem, ruleColorAccepted]

theorem booleanRuleColorProblem_symmetric (t : BooleanRuleTheoremColor)
    (a b c : BooleanRuleProofColor) :
    booleanRuleColorProblem.varphi t a b c = 0 ↔
      booleanRuleColorProblem.varphi t a c b = 0 := by
  rcases t with _ | ⟨unary, selfTag, falseTag, table⟩
  · simp [booleanRuleColorProblem, ruleColorAccepted]
  · cases unary <;>
      simp [booleanRuleColorProblem, ruleColorAccepted, and_comm, or_comm]

theorem booleanRuleColorProblem_localRuleColor
    (R : Bool → Bool → Bool → Bool) (selfTag falseTag a b c : Bool) :
    booleanRuleColorProblem.varphi (localRuleColor selfTag falseTag R)
        (selfTag, a) (falseTag, b) (!falseTag, c) = 0 ↔ R a b c = true := by
  classical
  cases falseTag <;> cases h : R a b c <;>
    simp [booleanRuleColorProblem, ruleColorAccepted, localRuleColor, localRuleTable, h]

theorem booleanRuleColorProblem_unaryRuleColor
    (R : Bool → Bool) (selfTag a : Bool) (b c : BooleanRuleProofColor) :
    booleanRuleColorProblem.varphi (unaryRuleColor selfTag R) (selfTag, a) b c = 0 ↔
      R a = true := by
  classical
  cases h : R a <;>
    simp [booleanRuleColorProblem, ruleColorAccepted, unaryRuleColor, h]

/-- The last layer `5n - 1` of the wrapped de Bruijn graph `𝓑_n`, as an element of `Fin (5n)`. -/
def lastRouterLayer (n : ℕ) [NeZero n] : Fin (5 * n) :=
  ⟨5 * n - 1, by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega⟩

theorem ruleTheoremColor_selfTag {n : ℕ} [NeZero n]
    (Rule : Fin (5 * n) → (Fin n → Bool) → Bool → Bool → Bool → Bool)
    (i : Fin (5 * n)) (u : Fin n → Bool) (a b c : BooleanRuleProofColor)
    (hzero : booleanRuleColorProblem.varphi (ruleTheoremColor Rule i u) a b c = 0) :
    a.1 = u PCP.BenSassonSudan.firstBit := by
  have hacc := (booleanRuleColorProblem_varphi_eq_zero_iff _ _ _ _).mp hzero
  rw [ruleTheoremColor] at hacc
  split at hacc <;> exact hacc.1

theorem ruleTheoremColor_eq_zero_iff {n : ℕ} [NeZero n]
    (Rule : Fin (5 * n) → (Fin n → Bool) → Bool → Bool → Bool → Bool)
    (hfinal : ∀ (i : Fin (5 * n)) (u : Fin n → Bool) (a t0 t1 t0' t1' : Bool),
      i.val + 1 = 5 * n → (Rule i u a t0 t1 = true ↔ Rule i u a t0' t1' = true))
    (i : Fin (5 * n)) (u : Fin n → Bool) (a b c : BooleanRuleProofColor)
    (ha : a.1 = u PCP.BenSassonSudan.firstBit)
    (hb : b.1 = u PCP.BenSassonSudan.lastBit)
    (hc : c.1 = !(u PCP.BenSassonSudan.lastBit)) :
    booleanRuleColorProblem.varphi (ruleTheoremColor Rule i u) a b c = 0 ↔
      Rule i u a.2 b.2 c.2 = true := by
  obtain ⟨atag, av⟩ := a
  obtain ⟨btag, bv⟩ := b
  obtain ⟨ctag, cv⟩ := c
  simp only at ha hb hc
  subst atag
  subst btag
  subst ctag
  by_cases hlast : i.val + 1 = 5 * n
  · rw [ruleTheoremColor, ite_eq_left hlast]
    exact (booleanRuleColorProblem_unaryRuleColor
      (fun a => Rule i u a false false) _ _ _ _).trans
        (hfinal i u av false false bv cv hlast)
  · rw [ruleTheoremColor, ite_eq_right hlast]
    exact booleanRuleColorProblem_localRuleColor (Rule i u)
      (u PCP.BenSassonSudan.firstBit) (u PCP.BenSassonSudan.lastBit) av bv cv

/-- Transport a complete Ben-Sasson--Sudan layered rule family through the graph
equivalence.  Port tags make every nonfinal rule symmetric in its two neighbor
arguments; the exact router's final rule is encoded as unary. -/
theorem accepts_ruleTable_iff {n : ℕ} [NeZero n]
    (Rule : Fin (5 * n) → (Fin n → Bool) → Bool → Bool → Bool → Bool)
    (hfinal : ∀ (i : Fin (5 * n)) (u : Fin n → Bool) (a t0 t1 t0' t1' : Bool),
      i.val + 1 = 5 * n → (Rule i u a t0 t1 = true ↔ Rule i u a t0' t1' = true)) :
    booleanRuleColorProblem.Accepts
        (fun v => ruleTheoremColor Rule
          ((wrappedVertexEquiv n).symm v).2 ((wrappedVertexEquiv n).symm v).1) ↔
      ∃ c : PCP.BenSassonSudan.WrappedDeBruijnVertex n (5 * n) → Bool,
        ∀ (i : Fin (5 * n)) (u : Fin n → Bool),
          Rule i u (c (u, i))
            (c (PCP.BenSassonSudan.wrappedDeBruijnNeighbor false (u, i)))
            (c (PCP.BenSassonSudan.wrappedDeBruijnNeighbor true (u, i))) = true := by
  classical
  let e := wrappedVertexEquiv n
  let T : WrappedDeBruijnVertex n → booleanRuleColorProblem.C₁ :=
    fun v => ruleTheoremColor Rule (e.symm v).2 (e.symm v).1
  change booleanRuleColorProblem.Accepts T ↔ _
  constructor
  · rintro ⟨A, hA⟩
    let c : PCP.BenSassonSudan.WrappedDeBruijnVertex n (5 * n) → Bool :=
      fun r => (A (e r)).2
    have htag : ∀ r : PCP.BenSassonSudan.WrappedDeBruijnVertex n (5 * n),
        (A (e r)).1 = r.1 PCP.BenSassonSudan.firstBit := by
      intro r
      apply ruleTheoremColor_selfTag Rule r.2 r.1
      simpa [T] using hA (e r)
    refine ⟨c, ?_⟩
    intro i u
    let r : PCP.BenSassonSudan.WrappedDeBruijnVertex n (5 * n) := (u, i)
    have hfalse : varrho₁ (e r) =
        e (PCP.BenSassonSudan.wrappedDeBruijnNeighbor false r) := by
      simpa [varrho₁, e] using (wrappedVertexEquiv_neighbor false r).symm
    have htrue : varrho₂ (e r) =
        e (PCP.BenSassonSudan.wrappedDeBruijnNeighbor true r) := by
      simpa [varrho₂, e] using (wrappedVertexEquiv_neighbor true r).symm
    have hv := hA (e r)
    have ht : T (e r) = ruleTheoremColor Rule i u := by
      dsimp only [T]
      rw [e.symm_apply_apply]
    rw [ht, hfalse, htrue] at hv
    apply (ruleTheoremColor_eq_zero_iff Rule hfinal i u (A (e r))
      (A (e (PCP.BenSassonSudan.wrappedDeBruijnNeighbor false r)))
      (A (e (PCP.BenSassonSudan.wrappedDeBruijnNeighbor true r)))
      (htag r) ?_ ?_).mp hv
    · simpa [r, PCP.BenSassonSudan.wrappedDeBruijnNeighbor,
        PCP.BenSassonSudan.cyclicShift_eq_lastBit] using
        htag (PCP.BenSassonSudan.wrappedDeBruijnNeighbor false r)
    · simpa [r, PCP.BenSassonSudan.wrappedDeBruijnNeighbor,
        PCP.BenSassonSudan.toggleFirst_eq_not, PCP.BenSassonSudan.cyclicShift_eq_lastBit] using
        htag (PCP.BenSassonSudan.wrappedDeBruijnNeighbor true r)
  · rintro ⟨c, hc⟩
    refine ⟨fun v => ((e.symm v).1 PCP.BenSassonSudan.firstBit, c (e.symm v)), ?_⟩
    intro v
    let r := e.symm v
    have hv : e r = v := e.apply_symm_apply v
    have hfalse : e.symm (varrho₁ v) =
        PCP.BenSassonSudan.wrappedDeBruijnNeighbor false r := by
      apply e.injective
      rw [e.apply_symm_apply]
      rw [← hv]
      simpa [varrho₁, e] using (wrappedVertexEquiv_neighbor false r).symm
    have htrue : e.symm (varrho₂ v) =
        PCP.BenSassonSudan.wrappedDeBruijnNeighbor true r := by
      apply e.injective
      rw [e.apply_symm_apply]
      rw [← hv]
      simpa [varrho₂, e] using (wrappedVertexEquiv_neighbor true r).symm
    have hr := hc r.2 r.1
    have ht : T v = ruleTheoremColor Rule r.2 r.1 := by
      dsimp only [T, r]
    change booleanRuleColorProblem.varphi (T v)
        ((e.symm v).1 PCP.BenSassonSudan.firstBit, c (e.symm v))
        ((e.symm (varrho₁ v)).1 PCP.BenSassonSudan.firstBit, c (e.symm (varrho₁ v)))
        ((e.symm (varrho₂ v)).1 PCP.BenSassonSudan.firstBit, c (e.symm (varrho₂ v))) = 0
    rw [ht, hfalse, htrue]
    have hbtag :
        (PCP.BenSassonSudan.wrappedDeBruijnNeighbor false r).1 PCP.BenSassonSudan.firstBit =
          r.1 PCP.BenSassonSudan.lastBit := by
      simp [PCP.BenSassonSudan.wrappedDeBruijnNeighbor, PCP.BenSassonSudan.cyclicShift_eq_lastBit]
    have hctag :
        (PCP.BenSassonSudan.wrappedDeBruijnNeighbor true r).1 PCP.BenSassonSudan.firstBit =
          !(r.1 PCP.BenSassonSudan.lastBit) := by
      simp [PCP.BenSassonSudan.wrappedDeBruijnNeighbor, PCP.BenSassonSudan.toggleFirst_eq_not,
        PCP.BenSassonSudan.cyclicShift_eq_lastBit]
    apply (ruleTheoremColor_eq_zero_iff Rule hfinal r.2 r.1 _ _ _ rfl hbtag hctag).mpr
    simpa only [Prod.eta] using hr

end
end PCP.HarshaSudan
