import PCP.BGHSV05.Coloring.DeBruijnRouting
import PCP.BGHSV05.Coloring.BoundedHalting

/-!
# Embedding the bounded-halting CSP into the de Bruijn coloring (BGHSV §4, Lemma 4.7)

This file formalizes **Lemma 4.7** of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time* (§4, "Reducing CSP to deBruijn Coloring"): the CSP of
Lemma 4.6 (`PCP.BGHSV05.CSPSatisfies`, in `PCP.BGHSV05.Coloring.BoundedHalting`) is
embedded, by the identity map on instances `(y,t)`, into the Generalized deBruijn Graph Coloring
problem (`PCP.BGHSV05.GeneralizedDeBruijnGraphColoring`, in `PCP.BGHSV05.Coloring.DeBruijnGraph`).
Composed with Lemma 4.6 this gives Theorem 4.4 for a concrete machine, with the corrected
consistency condition (`exists_deBruijnColoringUniversal_corrected`).

## The construction

Recall (Definition 4.3) that `𝒢_t = 𝒟ℬ_{t+3,(t+3)²}` has `(t+3)²` layers of `2^{t+3} = 8·2^t`
vertices each, a vertex being a `(t+3)`-bit string, and that the two out-edges of a vertex in
layer `L` go to layer `L+1`, one keeping the string and one flipping its `L mod (t+3)`-th bit.
Following the paper we view the layers as pairs `(i,i')`, `layerNum t i i' = i·(t+3) + i'`; the
flip index of layer `(i,i')` is then exactly `i'` (`layerNum_mod`), so the `t+3` steps from layer
`(i,0)` to layer `(i+1,0)` visit each bit position once.

A vertex `w` of layer `(i,0)` is read as the pair `(j,k)` with `j = bitField w (t-i+3) i` (the
high `i` bits) and `k = bitField w 0 (t-i+3)` (the low `t-i+3` bits), so that the vertex number is
`j·2^{t-i+3} + k` — the numbering `deBruijnVertexOfIndex` already fixes for layer `0`. Its color's
*own-value* slot is the pair `(𝕋_i(j,k), ℍ_i(j,k)) ∈ Λ³ × [0,4]²` of Lemma 4.6's unknowns.

### One gather channel instead of five routes

The paper routes five values `𝕋_i(j', k+h·2^{t-i})`, `h ∈ [0,4]`, from layer `(i,0)` to each
vertex of layer `(i+1,0)`, via a constant number of fixed XOR patterns. We use a single, uniform
*gather* channel instead, which delivers more (all eight, rather than five, of the relevant
parent values):

* the `k`-field of a layer-`(i,0)` vertex splits as `k = d·2^{t-i} + k₀` with the *block index*
  `d ∈ [0,7]` sitting at bit positions `t-i, t-i+1, t-i+2` and `k₀ < 2^{t-i}` at positions
  `0, …, t-i-1`;
* the color's *transport* slot is an `8`-tuple `Fin 8 → Λ³ × [0,4]²`. Along the layers
  `(i,1), …, (i,t-i)` it carries the vertex's own value (all eight entries equal); at the
  three layers whose flip index is a block bit (`i' = t-i, t-i+1, t-i+2`) it *doubles*, each step
  merging the two values sitting at the two vertices differing in that block bit; and along the
  remaining layers `(i,t-i+3), …, (i,t+2)` it carries the finished `8`-tuple unchanged.

Consequently the vertex reached at layer `(i+1,0)` holds `b ↦ (𝕋_i(j', b·2^{t-i}+k₀), ℍ_i(j'))`
for *all* `b ∈ [0,7]`, where `j'` is its own `j`-index divided by two and `k₀` its own low
`t-i` bits — exactly the data Items 5 and 6 of Lemma 4.6 constrain. Which of `ψ_0`, `ψ_1` to apply
is decided by `τ = j mod 2`, the bit at position `t-i+3`, and which five of the eight entries to
feed to it by `c = ⌊k/2^{t-i}⌋ mod 4`, the two bits at positions `t-i+1, t-i+2`; both are fields
of the vertex name, hence available to `f_v-type`. Item 6's `ψ_2` is applied to all eight entries
(its block-index argument being the tuple index), and Item 7's `ψ_3` is the *same* gather run at
`i = t`, where `t-i = 0` makes the three block bits the three lowest bits and the eight gathered
values are exactly the leaf `𝕋_t(j,0), …, 𝕋_t(j,7)`; it is applied at layer `(t+1,0)`.

### The auxiliary condition `ℍ_i(j,k) = ℍ_i(j,k')`

Lemma 4.6's `ℍ_i` depends only on `j`, while a coloring can only supply an `ℍ_i(j,k)`. As the
paper does, we enforce agreement across `k` by comparing Hamming neighbours: along the carrying
layers `(i,i')` with `i' < t-i` the constraint additionally compares the `[0,4]²` component of the
straight successor's transport slot with that of the flipped successor's, which pins
`ℍ_i(j,k) = ℍ_i(j, k ⊕ 2^{i'})` for every bit `i'` of the low part of `k`; and the arrival check
at layer `(i+1,0)` requires all eight gathered `[0,4]²` components to agree, which covers the
three block bits. Together these give agreement across all of `k`.

### The blank suffix of the input (a defect in the paper's Lemma 4.7)

Item 3 of Lemma 4.6 pins `𝕋_0(0,·)_I` to `initialConfig K y q_start t`, i.e. the head at cell
`2·2^t`, the input `y_1 … y_K` at cells `2·2^t+1, …, 2·2^t+K`, and **blanks everywhere else** — in
particular at all cells beyond `2·2^t+K`. `ConsistentWithInput` (Definition 4.3) only constrains
the *first* `K` input cells, and neither `f_color` nor `f_v-type` is given `K`, so no local
constraint can say "the input has ended here". The paper's proof sketch ("This correspondence is
enforced by an adequate choice of the function `f_extract`") passes over this — and it cannot be
repaired by any choice of the five parameters: `P.Accepts t K y` is automatically *monotone
decreasing* in the input length, while bounded halting is not, so the reverse implication of
Lemma 4.7 is **false** as literally stated. See the section docstring on `L47ConsistentWithInput`
below for the explicit counterexample, and for the corrected consistency condition (Definition
4.3's condition (2) plus a clause pinning where the input ends) against which `lemma4_7` is proved
here, in both directions.

The construction nevertheless realizes the paper's routing intent, via a further routing channel:
a single `Bool` slot carries a "this cell is blank" flag from vertex `n` of layer `(0,0)` to vertex
`n+1` of layer `(1,0)` along the *increment route* — at layer `(0,i')` the flag moves along the
flipped edge iff the low `i'` bits of the current vertex are all zero, which is exactly binary
increment performed one carry at a time, and is a permutation of each layer because the branch does
not depend on bit `i'`. The vertex of layer `(1,0)` receiving it holds `𝕋_0(0,n+1)` among its
gathered values, so the constraint "blank at `n` implies blank at `n+1`", restricted to
`n > 2·2^t`, is local there. It forces the input region to be a block of bits followed by blanks,
so the added consistency clause only has to pin *where* the blanks begin.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Turning a `Prop` into Definition 4.3's `{0,1}`-valued constraint -/

/-- Definition 4.3's convention is that the value `0` (`false`) of `f_color` means "constraint
satisfied". `constraintBool P` is therefore `false` exactly when `P` holds. Classical decidability
is used (the whole development is `noncomputable`); what Lemma 4.7 needs of `f_color` is only that
it is a *fixed* function of the vertex type and the three colors. -/
def constraintBool (P : Prop) : Bool := @ite Bool P (Classical.propDecidable P) false true

@[simp] lemma constraintBool_eq_false_iff (P : Prop) : constraintBool P = false ↔ P := by
  unfold constraintBool
  by_cases h : P
  · simp [h]
  · simp [h]

/-! ## Finiteness of the color set -/

variable {Γ Q : Type*}

/-- `Λ³ = ConfigTriple Γ Q` is a product of three cells; this equivalence supplies its `Fintype`
instance. -/
def configTripleEquivProd (Γ Q : Type*) :
    ConfigTriple Γ Q ≃ TMCell Γ Q × TMCell Γ Q × TMCell Γ Q where
  toFun c := (c.I, c.M, c.F)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeConfigTriple [Fintype Γ] [Fintype Q] : Fintype (ConfigTriple Γ Q) :=
  Fintype.ofEquiv _ (configTripleEquivProd Γ Q).symm

/-! ## The color set and the vertex types -/

/-- The paper's "basic color" `Λ³ × [0,4]²`: the value `(𝕋_i(j,k), ℍ_i(j,k))` attached to a vertex
of a layer `(i,0)`. -/
abbrev BasicValue (Q : Type) : Type := ConfigTriple TapeAlphabet Q × (Fin 5 × Fin 5)

/-- **Definition 4.3, parameter (1)**: the color set. A color consists of

* the vertex's *own value* (meaningful at layers `(i,0)`),
* the `8`-tuple currently *in transport* through this vertex (see the module docstring), and
* the *blank flag* in transit along the increment route of the layer-`0` segment. -/
abbrev L47Color (Q : Type) : Type := BasicValue Q × (Fin 8 → BasicValue Q) × Bool

/-- The rule the coloring constraint applies to a vertex's *transport* slot. `src` records
whether the payload leaving this vertex is its own value (true, at layers `(i,0)`) or the tuple
already in transit (false). -/
inductive TransportKind
  /-- No transport rule (unused layers, and the final layer `(t+1,0)` of the recursion). -/
  | inert
  /-- A carrying layer below the block bits: pass the tuple on, and compare the `[0,4]²`
  components of the two successors (the auxiliary condition `ℍ_i(j,k) = ℍ_i(j,k')`). -/
  | low (src : Bool)
  /-- A carrying layer above the block bits: pass the finished tuple on. -/
  | high (src : Bool)
  /-- A gather layer: the flip index is the `s`-th block bit, whose value at this vertex is
  `bit`. -/
  | block (src : Bool) (s : Fin 3) (bit : Bool)
  deriving DecidableEq, Fintype

/-- The rule the coloring constraint applies at a layer `(·,0)`, where a transported tuple
arrives. -/
inductive ArrivalKind
  /-- Not an arrival layer. -/
  | inert
  /-- Layer `(0,0)`: Items 3 and 4. `pos` says whether the cell index is below, at, or above the
  head's start cell `2·2^t`. -/
  | root (pos : Fin 3)
  /-- Layer `(i+1,0)` for `i < t`: Items 5 and 6, with `τ = j mod 2` selecting `ψ_0` vs `ψ_1` and
  `c = ⌊k/2^{t-i}⌋ mod 4` selecting which five of the eight gathered values to feed them. -/
  | node (tau : Bool) (c : Fin 4)
  /-- Layer `(t+1,0)`: Item 7. -/
  | leaf
  deriving DecidableEq, Fintype

/-- **Definition 4.3, parameter (3)**: the vertex types. -/
structure L47VType where
  /-- Which arrival check (Items 3–7) to apply. -/
  arrival : ArrivalKind
  /-- Which transport rule to apply to the gather channel. -/
  transport : TransportKind
  /-- Whether the blank flag leaving this vertex is read off its own value (layer `(0,0)`). -/
  blankSrc : Bool
  /-- Which successor the blank flag travels to (`none`: no blank channel here). -/
  blankBranch : Option Bool
  /-- Whether to apply the blank-monotonicity check, and at which gathered entry. -/
  blankCheck : Option (Fin 8)
  deriving DecidableEq, Fintype

/-! ## The coloring constraint -/

variable {Q : Type}

/-- The payload leaving a vertex: its own value at a layer `(i,0)`, the tuple in transit
elsewhere. -/
def srcVal : Bool → L47Color Q → Fin 8 → BasicValue Q
  | true, a, _ => a.1
  | false, a, x => a.2.1 x

/-- The entry of the gathered `8`-tuple holding `𝕋_i(j', k + h·2^{t-i})` at a vertex whose own
block index is `c` (`c + h ≤ 3 + 4 = 7`). -/
def blockIdx (c : Fin 4) (h : Fin 5) : Fin 8 :=
  ⟨c.val + h.val, by have := c.isLt; have := h.isLt; omega⟩

/-- The transport rule, as a condition on the vertex's color `a` and its two successors'
colors `b` (straight) and `c` (flipped). -/
def transportCheck (tk : TransportKind) (a b c : L47Color Q) : Prop :=
  match tk with
  | .inert => True
  | .low src => (∀ x, b.2.1 x = srcVal src a x) ∧ ((c.2.1 0).2 = (srcVal src a 0).2)
  | .high src => ∀ x, b.2.1 x = srcVal src a x
  | .block src s bit =>
      ∀ x : Fin 8, x.val.testBit s.val = bit →
        b.2.1 x = srcVal src a x ∧ c.2.1 x = srcVal src a x

/-- The arrival check (Items 3–7 of Lemma 4.6), as a condition on the vertex's own color. -/
def arrivalCheck (Mach : BHMachine Q) (ak : ArrivalKind) (a : L47Color Q) : Prop :=
  match ak with
  | .inert => True
  | .root pos =>
      if pos.val = 0 then a.1.1.I = (none, none)
      else if pos.val = 1 then a.1.1.I = (none, some Mach.qStart) ∧ a.1.1.F.2 = some Mach.qAccept
      else a.1.1.I.2 = none
  | .node tau cc =>
      (∀ x : Fin 8, (a.2.1 x).2 = (a.2.1 0).2) ∧
      (match tau with
        | true => psi1 (fun h : Fin 5 => (a.2.1 (blockIdx cc h)).1) a.1.1 (a.2.1 0).2
        | false => psi0 (fun h : Fin 5 => (a.2.1 (blockIdx cc h)).1) a.1.1 (a.2.1 0).2) ∧
      (∀ x : Fin 8, psi2 (a.2.1 x).1 (a.2.1 0).2 x.val)
  | .leaf => psi3 Mach.M (fun x : Fin 8 => (a.2.1 x).1)

/-- The blank flag's transport rule along the increment route. -/
def blankTransCheck (src : Bool) (br : Option Bool) (a b c : L47Color Q) : Prop :=
  match br with
  | none => True
  | some β =>
      (match β with | true => c.2.2 | false => b.2.2) =
        (match src with | true => (a.1.1.I.1).isNone | false => a.2.2)

/-- The blank-monotonicity check: if the cell one to the left is blank, so is this one. -/
def blankFinalCheck (bc : Option (Fin 8)) (a : L47Color Q) : Prop :=
  match bc with
  | none => True
  | some d => a.2.2 = true → (a.2.1 d).1.I.1 = none

/-- The whole condition a vertex of type `vt` imposes on its own color and its two out-neighbors'
colors. -/
def L47Check (Mach : BHMachine Q) (vt : L47VType) (a b c : L47Color Q) : Prop :=
  transportCheck vt.transport a b c ∧ arrivalCheck Mach vt.arrival a ∧
    blankTransCheck vt.blankSrc vt.blankBranch a b c ∧ blankFinalCheck vt.blankCheck a

/-! ## The type assignment `f_v-type` -/

variable (t : ℕ)

/-- The transport rule of layer `(i,i')`, for `i ≤ t`: the flip index `i'` is either below the
three block bits (`i' < t-i`), one of them, or above them. -/
def transportOf (i i' : ℕ) (w : Fin (t + 3) → Bool) : TransportKind :=
  if _ : i' < t - i then TransportKind.low (decide (i' = 0))
  else if h : i' ≤ t - i + 2 then
    TransportKind.block (decide (i' = 0)) ⟨i' - (t - i), by omega⟩ (decide (bitAt w i' = 1))
  else TransportKind.high (decide (i' = 0))

/-- Where the cell index of a layer-`(0,0)` vertex sits relative to the head's start cell
`2·2^t` (Item 3's case split). -/
def rootPos (w : Fin (t + 3) → Bool) : Fin 3 :=
  if bitField w 0 (t + 3) < 2 ^ (t + 1) then 0
  else if bitField w 0 (t + 3) = 2 ^ (t + 1) then 1 else 2

/-- The arrival check of layer `(i,i')`. -/
def arrivalOf (i i' : ℕ) (w : Fin (t + 3) → Bool) : ArrivalKind :=
  if i' ≠ 0 then ArrivalKind.inert
  else if i = 0 then ArrivalKind.root (rootPos t w)
  else if i ≤ t then
    ArrivalKind.node (decide (bitAt w (t - i + 3) = 1))
      ⟨bitField w (t - i + 1) 2, bitField_lt _ _ _⟩
  else if i = t + 1 then ArrivalKind.leaf
  else ArrivalKind.inert

/-- **Definition 4.3, parameter (5)**: the type assignment `f_v-type^{(t)}`. Every field is a
fixed, simple function of the layer number and of `O(1)` bit fields of the vertex name. -/
def vTypeOf (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : L47VType :=
  let i := v.layer.val / (t + 3)
  let i' := v.layer.val % (t + 3)
  let w := v.bits
  { arrival := arrivalOf t i i' w
    transport := if i ≤ t then transportOf t i i' w else TransportKind.inert
    blankSrc := decide (i' = 0)
    blankBranch := if i = 0 then some (decide (bitField w 0 i' = 0)) else none
    blankCheck :=
      if i = 1 ∧ i' = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some ⟨bitField w t 3, bitField_lt _ _ _⟩
      else none }

/-! ## The coloring problem instance -/

variable {t}

/-- **Definition 4.3, parameter (2)**: the extraction function. A color extracts to a bit exactly
when its own value's `I`-cell carries that bit and no head; this is what makes
`ConsistentWithInput` say `𝕋_0(0, 2·2^t+1+i)_I = (y_i, ⊥)`, i.e. Item 3 at the input cells. -/
def L47Extract (col : L47Color Q) : Option Bool :=
  if (col.1.1.I.2).isNone then col.1.1.I.1 else none

/-- **Lemma 4.7's coloring problem**: the five fixed finite parameters
`𝒞, f_extract, 𝒱, f_color, f_v-type` produced from a machine `M` (only `f_color` depends on `M`,
through `ψ_3` and the two distinguished states, exactly as in Lemma 4.6). -/
def l47Coloring (Mach : BHMachine Q) [Fintype Q] : GeneralizedDeBruijnGraphColoring where
  Color := L47Color Q
  extract := L47Extract
  VType := L47VType
  colorConstraint vt a b c := constraintBool (L47Check Mach vt a b c)
  vType t v := vTypeOf t v

@[simp] lemma l47Coloring_colorConstraint_eq_false_iff (Mach : BHMachine Q) [Fintype Q]
    (vt : L47VType) (a b c : L47Color Q) :
    (l47Coloring Mach).colorConstraint vt a b c = false ↔ L47Check Mach vt a b c :=
  constraintBool_eq_false_iff _

/-! ## Reading a vertex name as a tree index and a cell index

A vertex `w` of layer `(i,0)` is the pair `(j,k)` with `j` the high `i` bits and `k` the low
`t-i+3` bits, i.e. the vertex number is `j·2^{t-i+3} + k`. -/

/-- The tree index `j` of a layer-`(i,0)` vertex: the high `i` bits of its name. -/
def jOf (t i : ℕ) (w : Fin (t + 3) → Bool) : ℕ := bitField w (t - i + 3) i

/-- The cell index `k` of a layer-`(i,0)` vertex: the low `t-i+3` bits of its name. -/
def kOf (t i : ℕ) (w : Fin (t + 3) → Bool) : ℕ := bitField w 0 (t - i + 3)

lemma jOf_lt (t i : ℕ) (w : Fin (t + 3) → Bool) : jOf t i w < 2 ^ i := bitField_lt _ _ _

lemma kOf_lt (t i : ℕ) (w : Fin (t + 3) → Bool) : kOf t i w < 2 ^ (t - i + 3) := bitField_lt _ _ _

/-- The vertex number of a layer-`(i,0)` vertex, in terms of its two fields. -/
lemma vertexNum_eq (t i : ℕ) (hi : i ≤ t) (w : Fin (t + 3) → Bool) :
    bitField w 0 (t + 3) = kOf t i w + 2 ^ (t - i + 3) * jOf t i w := by
  have hs := bitField_split w 0 (t - i + 3) i
  rw [show t - i + 3 + i = t + 3 from by omega] at hs
  simpa [jOf, kOf] using hs

/-! ## The gather channel's transit state -/

/-- `mixBits w lo s b`: the string `w` with its bits at positions `lo, …, lo+s-1` overwritten by
the low `s` bits of `b`. This is the state of a value in transit through the gather channel: at
layer `(i, t-i+s)` the vertex `w` carries, in entry `b` of its transport tuple, the own-value of
the layer-`(i,0)` vertex `mixBits w (t-i) s b`. -/
def mixBits {k : ℕ} (w : Fin k → Bool) (lo s b : ℕ) : Fin k → Bool :=
  fun q => if lo ≤ q.val ∧ q.val < lo + s then b.testBit (q.val - lo) else w q

@[simp] lemma mixBits_zero {k : ℕ} (w : Fin k → Bool) (lo b : ℕ) : mixBits w lo 0 b = w := by
  funext q; simp [mixBits]

lemma mixBits_apply_inside {k : ℕ} (w : Fin k → Bool) (lo s b : ℕ) (q : Fin k)
    (h1 : lo ≤ q.val) (h2 : q.val < lo + s) : mixBits w lo s b q = b.testBit (q.val - lo) :=
  ite_eq_left ⟨h1, h2⟩

lemma mixBits_apply_outside {k : ℕ} (w : Fin k → Bool) (lo s b : ℕ) (q : Fin k)
    (h : q.val < lo ∨ lo + s ≤ q.val) : mixBits w lo s b q = w q := ite_eq_right (by omega)

lemma bitAt_mixBits_of_outside {k : ℕ} (w : Fin k → Bool) (lo s b q : ℕ)
    (h : q < lo ∨ lo + s ≤ q) : bitAt (mixBits w lo s b) q = bitAt w q := by
  unfold bitAt
  by_cases hq : q < k
  · rw [dite_eq_left hq, dite_eq_left hq, mixBits_apply_outside w lo s b ⟨q, hq⟩ (by simpa using h)]
  · rw [dite_eq_right hq, dite_eq_right hq]

lemma bitAt_mixBits_of_inside {k : ℕ} (w : Fin k → Bool) (lo s b q : ℕ) (hq : q < k)
    (h1 : lo ≤ q) (h2 : q < lo + s) :
    bitAt (mixBits w lo s b) q = if b.testBit (q - lo) then 1 else 0 := by
  rw [bitAt_of_lt _ hq, mixBits_apply_inside w lo s b ⟨q, hq⟩ (by simpa using h1)
    (by simpa using h2)]

lemma bitField_mixBits_of_outside {k : ℕ} (w : Fin k → Bool) (lo s b flo flen : ℕ)
    (h : flo + flen ≤ lo ∨ lo + s ≤ flo) :
    bitField (mixBits w lo s b) flo flen = bitField w flo flen :=
  bitField_congr (fun r hr => bitAt_mixBits_of_outside w lo s b (flo + r) (by omega))

/-- Once the bit at position `lo+s` already agrees with bit `s` of `b`, one further gather step
changes nothing — this is what makes the gather constraint say "pass the entry on unchanged". -/
lemma mixBits_succ_of_agree {k : ℕ} (w : Fin k → Bool) (lo s b : ℕ)
    (h : ∀ hq : lo + s < k, b.testBit s = w ⟨lo + s, hq⟩) :
    mixBits w lo (s + 1) b = mixBits w lo s b := by
  funext q
  show (if lo ≤ q.val ∧ q.val < lo + (s + 1) then _ else _) =
    (if lo ≤ q.val ∧ q.val < lo + s then _ else _)
  by_cases h1 : lo ≤ q.val ∧ q.val < lo + s
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : lo ≤ q.val ∧ q.val < lo + (s + 1)
    · rw [ite_eq_left h2]
      have hq : q.val = lo + s := by omega
      rw [show q.val - lo = s from by omega, show q = ⟨lo + s, by omega⟩ from Fin.ext hq]
      exact h _
    · rw [ite_eq_right h2]

/-- Flipping a bit *inside* the mixed window is invisible after mixing. -/
lemma mixBits_flipBit_inside {k : ℕ} (w : Fin k → Bool) (q : Fin k) (lo s b : ℕ)
    (h1 : lo ≤ q.val) (h2 : q.val < lo + s) :
    mixBits (flipBit w q) lo s b = mixBits w lo s b := by
  funext p
  show (if lo ≤ p.val ∧ p.val < lo + s then _ else flipBit w q p) =
    (if lo ≤ p.val ∧ p.val < lo + s then _ else w p)
  by_cases hp : lo ≤ p.val ∧ p.val < lo + s
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact Function.update_of_ne (fun hc => hp (by rw [hc]; exact ⟨h1, h2⟩)) _ _

/-- Flipping a bit *outside* the mixed window commutes with mixing. -/
lemma mixBits_flipBit_outside {k : ℕ} (w : Fin k → Bool) (q : Fin k) (lo s b : ℕ)
    (h : q.val < lo ∨ lo + s ≤ q.val) :
    mixBits (flipBit w q) lo s b = flipBit (mixBits w lo s b) q := by
  funext p
  by_cases hp : lo ≤ p.val ∧ p.val < lo + s
  · have hne : p ≠ q := by intro hc; rw [hc] at hp; omega
    show (if lo ≤ p.val ∧ p.val < lo + s then _ else _) =
      flipBit (mixBits w lo s b) q p
    rw [ite_eq_left hp, show flipBit (mixBits w lo s b) q p = mixBits w lo s b p from
      Function.update_of_ne hne _ _]
    show _ = (if lo ≤ p.val ∧ p.val < lo + s then _ else _)
    rw [ite_eq_left hp]
  · by_cases hpq : p = q
    · subst hpq
      show (if lo ≤ p.val ∧ p.val < lo + s then _ else flipBit w p p) = flipBit _ p p
      rw [ite_eq_right hp, show flipBit w p p = !w p from Function.update_self _ _ _,
        show flipBit (mixBits w lo s b) p p = !(mixBits w lo s b p) from
          Function.update_self _ _ _]
      congr 1
      show w p = (if lo ≤ p.val ∧ p.val < lo + s then _ else w p)
      rw [ite_eq_right hp]
    · show (if lo ≤ p.val ∧ p.val < lo + s then _ else flipBit w q p) = _
      rw [ite_eq_right hp, show flipBit (mixBits w lo s b) q p = mixBits w lo s b p from
        Function.update_of_ne hpq _ _,
        show flipBit w q p = w p from Function.update_of_ne hpq _ _]
      show _ = (if lo ≤ p.val ∧ p.val < lo + s then _ else w p)
      rw [ite_eq_right hp]

/-- Mixing a string's own field value back in is the identity. -/
lemma mixBits_self {k : ℕ} (w : Fin k → Bool) (lo s : ℕ) :
    mixBits w lo s (bitField w lo s) = w := by
  funext q
  show (if lo ≤ q.val ∧ q.val < lo + s then _ else _) = w q
  by_cases hq : lo ≤ q.val ∧ q.val < lo + s
  · rw [ite_eq_left hq, testBit_bitField w lo s (q.val - lo) (by omega),
      show lo + (q.val - lo) = q.val from by omega, bitAt_of_lt w q.isLt]
    have : (⟨q.val, q.isLt⟩ : Fin k) = q := Fin.ext rfl
    rw [this]
    cases hw : w q <;> simp
  · rw [ite_eq_right hq]

/-- The `bitField` of a mixed string over the mixed window is `b`'s low bits. -/
lemma bitField_mixBits_window {k : ℕ} (w : Fin k → Bool) (lo s b : ℕ) (h : lo + s ≤ k) :
    bitField (mixBits w lo s b) lo s = b % 2 ^ s := by
  induction s with
  | zero => simp [Nat.mod_one]
  | succ s ih =>
    have hkey : ∀ r, r < s → bitAt (mixBits w lo (s + 1) b) (lo + r) =
        bitAt (mixBits w lo s b) (lo + r) := by
      intro r hr
      rw [bitAt_mixBits_of_inside w lo (s + 1) b (lo + r) (by omega) (by omega) (by omega),
        bitAt_mixBits_of_inside w lo s b (lo + r) (by omega) (by omega) (by omega)]
    rw [bitField_succ, bitField_congr hkey, ih (by omega),
      bitAt_mixBits_of_inside w lo (s + 1) b (lo + s) (by omega) (by omega) (by omega),
      show lo + s - lo = s from by omega]
    have hsplit : b % 2 ^ (s + 1) = b % 2 ^ s + 2 ^ s * (b / 2 ^ s % 2) := by
      have h1 : b % 2 ^ (s + 1) % 2 ^ s = b % 2 ^ s :=
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
      have h2 : b % 2 ^ (s + 1) / 2 ^ s = b / 2 ^ s % 2 := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      have h3 := Nat.div_add_mod (b % 2 ^ (s + 1)) (2 ^ s)
      rw [h1, h2] at h3
      omega
    have hb : b / 2 ^ s % 2 = if b.testBit s then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ s) with h0 | h0 <;> simp [h0]
    rw [hsplit, hb]

/-! ## The transport channel's stage bookkeeping

The transport slot at layer `(i,i')` carries a tuple gathered over `stageOf t i i'` of the three
block bits: none while `i' ≤ t-i`, one more at each of the layers `i' = t-i, t-i+1, t-i+2`, and
all three afterwards. Since layer `(i+1,0)` is the *end* of the segment leaving `(i,0)`, the
level and offset of a layer number `L ≥ 1` are read off `L - 1`. -/

/-- After `s` steps of the segment leaving layer `(i,0)`, this many of the three block bits have
been gathered. -/
def stageOf (t i s : ℕ) : ℕ := if s ≤ t - i then 0 else min 3 (s - (t - i))

/-- The tree level whose values are in transit at layer `L` (for `L ≥ 1`). -/
def transLev (t L : ℕ) : ℕ := (L - 1) / (t + 3)

/-- The position of layer `L` within its transport segment (between `1` and `t+3`). -/
def transOff (t L : ℕ) : ℕ := (L - 1) % (t + 3) + 1

/-- How many block bits are gathered into the tuple sitting at layer `L`. -/
def transStage (t L : ℕ) : ℕ := stageOf t (transLev t L) (transOff t L)

@[simp] lemma stageOf_zero (t i : ℕ) : stageOf t i 0 = 0 := by simp [stageOf]

lemma stageOf_of_lt {t i s : ℕ} (h : s ≤ t - i) : stageOf t i s = 0 := by simp [stageOf, h]

lemma stageOf_of_mem {t i s : ℕ} (h1 : t - i ≤ s) (h2 : s ≤ t - i + 2) :
    stageOf t i s = s - (t - i) := by
  unfold stageOf
  by_cases h : s ≤ t - i
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

lemma stageOf_of_gt {t i s : ℕ} (h : t - i + 2 < s) : stageOf t i s = 3 := by
  unfold stageOf
  rw [ite_eq_right (by omega)]
  omega

lemma stageOf_of_pos {t i s : ℕ} (h : t - i < s) : stageOf t i s = min 3 (s - (t - i)) := by
  unfold stageOf
  rw [ite_eq_right (by omega)]

lemma transLev_layerNum_succ {t i i' : ℕ} (hi' : i' < t + 3) :
    transLev t (layerNum t i i' + 1) = i := by
  show (layerNum t i i' + 1 - 1) / (t + 3) = i
  rw [Nat.add_sub_cancel]
  exact layerNum_div hi'

lemma transOff_layerNum_succ {t i i' : ℕ} (hi' : i' < t + 3) :
    transOff t (layerNum t i i' + 1) = i' + 1 := by
  show (layerNum t i i' + 1 - 1) % (t + 3) + 1 = i' + 1
  rw [Nat.add_sub_cancel, layerNum_mod hi']

lemma transStage_layerNum_succ {t i i' : ℕ} (hi' : i' < t + 3) :
    transStage t (layerNum t i i' + 1) = stageOf t i (i' + 1) := by
  unfold transStage
  rw [transLev_layerNum_succ hi', transOff_layerNum_succ hi']

lemma transLev_layerNum {t i i' : ℕ} (hi' : i' < t + 3) (h1 : 1 ≤ i') :
    transLev t (layerNum t i i') = i := by
  obtain ⟨r, rfl⟩ : ∃ r, i' = r + 1 := ⟨i' - 1, by omega⟩
  rw [← layerNum_succ]
  exact transLev_layerNum_succ (by omega)

lemma transStage_layerNum {t i i' : ℕ} (hi' : i' < t + 3) (h1 : 1 ≤ i') :
    transStage t (layerNum t i i') = stageOf t i i' := by
  obtain ⟨r, rfl⟩ : ∃ r, i' = r + 1 := ⟨i' - 1, by omega⟩
  rw [← layerNum_succ]
  exact transStage_layerNum_succ (by omega)

/-! ## The forward direction: building a coloring out of `𝕋` and `ℍ` -/

section Forward

variable (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5)

/-- The own value `(𝕋_i(j,k), ℍ_i(j))` with which a layer-`(i,0)` vertex is coloured. -/
def ownVal (t i : ℕ) (w : Fin (t + 3) → Bool) : BasicValue Q :=
  (𝕋 i (jOf t i w) (kOf t i w), ℍ i (jOf t i w))

/-- The source cell of the increment route reaching cell `m` after `L` steps: the low `L` bits of
the route's current position are `0` exactly while the carry is still propagating. -/
def srcNum (L m : ℕ) : ℕ := if m % 2 ^ L = 0 then m + 2 ^ L - 1 else m - 1

/-- The forward direction's colour of the vertex `w` of layer `L`. -/
def fwdColor (t L : ℕ) (w : Fin (t + 3) → Bool) : L47Color Q :=
  (ownVal 𝕋 ℍ t (L / (t + 3)) w,
    (fun b : Fin 8 =>
      ownVal 𝕋 ℍ t (transLev t L) (mixBits w (t - transLev t L) (transStage t L) b.val)),
    ((𝕋 0 0 (srcNum L (bitField w 0 (t + 3)))).I.1).isNone)

/-- The forward direction's coloring of `𝒢_t`. -/
def fwdColoring (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : L47Color Q :=
  fwdColor 𝕋 ℍ t v.layer.val v.bits

lemma fwdColoring_succ0 (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (h : v.layer.val + 1 < (t + 3) ^ 2) :
    fwdColoring 𝕋 ℍ t (deBruijnSucc0 v) = fwdColor 𝕋 ℍ t (v.layer.val + 1) v.bits := by
  show fwdColor 𝕋 ℍ t ((v.layer + 1 : Fin ((t + 3) ^ 2)) : ℕ) v.bits = _
  rw [layer_val_add_one_of_lt v.layer h]

lemma fwdColoring_succ1 (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (h : v.layer.val + 1 < (t + 3) ^ 2) (q : Fin (t + 3)) (hq : (q : ℕ) = v.layer.val % (t + 3)) :
    fwdColoring 𝕋 ℍ t (deBruijnSucc1 v) =
      fwdColor 𝕋 ℍ t (v.layer.val + 1) (flipBit v.bits q) := by
  have hb : (deBruijnSucc1 v).bits = flipBit v.bits q := by
    show flipBit v.bits (deBruijnFlipIndex v.layer) = flipBit v.bits q
    exact congrArg (flipBit v.bits) (Fin.ext hq.symm)
  show fwdColor 𝕋 ℍ t ((v.layer + 1 : Fin ((t + 3) ^ 2)) : ℕ) _ = _
  rw [layer_val_add_one_of_lt v.layer h, hb]

/-- The transport slot at the layer *after* `(i,i')`. -/
lemma fwdColor_trans_succ (t i i' : ℕ) (hi' : i' < t + 3) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    (fwdColor 𝕋 ℍ t (layerNum t i i' + 1) w).2.1 x =
      ownVal 𝕋 ℍ t i (mixBits w (t - i) (stageOf t i (i' + 1)) x.val) := by
  show ownVal 𝕋 ℍ t (transLev t (layerNum t i i' + 1))
    (mixBits w (t - transLev t (layerNum t i i' + 1))
      (transStage t (layerNum t i i' + 1)) x.val) = _
  rw [transLev_layerNum_succ hi', transStage_layerNum_succ hi']

/-- The payload leaving the vertex `w` of layer `(i,i')` — its own value if `i' = 0`, the tuple in
transit otherwise — is uniformly the own-value of the layer-`(i,0)` vertex obtained by mixing in
the already-gathered block bits. -/
lemma fwdColor_srcVal (t i i' : ℕ) (hi' : i' < t + 3) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    srcVal (decide (i' = 0)) (fwdColor 𝕋 ℍ t (layerNum t i i') w) x =
      ownVal 𝕋 ℍ t i (mixBits w (t - i) (stageOf t i i') x.val) := by
  by_cases h : i' = 0
  · subst h
    rw [show (decide (0 = 0)) = true from rfl]
    show ownVal 𝕋 ℍ t (layerNum t i 0 / (t + 3)) w = _
    rw [layerNum_div (by omega), stageOf_zero, mixBits_zero]
  · rw [show (decide (i' = 0)) = false from decide_eq_false h]
    show ownVal 𝕋 ℍ t (transLev t (layerNum t i i'))
      (mixBits w (t - transLev t (layerNum t i i')) (transStage t (layerNum t i i')) x.val) = _
    rw [transLev_layerNum hi' (by omega), transStage_layerNum hi' (by omega)]

/-! ### Unfolding `f_v-type` at a vertex -/

lemma vTypeOf_transport_eq (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    (vTypeOf t v).transport =
      if v.layer.val / (t + 3) ≤ t then
        transportOf t (v.layer.val / (t + 3)) (v.layer.val % (t + 3)) v.bits
      else TransportKind.inert := rfl

lemma vTypeOf_arrival_eq (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    (vTypeOf t v).arrival =
      arrivalOf t (v.layer.val / (t + 3)) (v.layer.val % (t + 3)) v.bits := rfl

lemma vTypeOf_blankSrc_eq (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    (vTypeOf t v).blankSrc = decide (v.layer.val % (t + 3) = 0) := rfl

lemma vTypeOf_blankBranch_eq (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    (vTypeOf t v).blankBranch =
      if v.layer.val / (t + 3) = 0 then
        some (decide (bitField v.bits 0 (v.layer.val % (t + 3)) = 0))
      else none := rfl

lemma vTypeOf_blankCheck_eq (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    (vTypeOf t v).blankCheck =
      if v.layer.val / (t + 3) = 1 ∧ v.layer.val % (t + 3) = 0 ∧
          2 ^ (t + 1) + 2 ≤ bitField v.bits 0 (t + 3) then
        some ⟨bitField v.bits t 3, bitField_lt _ _ _⟩
      else none := rfl

/-- Decomposition of a vertex's layer number into the paper's pair `(i,i')`. -/
lemma exists_layerPair (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    ∃ i i', i' < t + 3 ∧ v.layer.val = layerNum t i i' :=
  ⟨v.layer.val / (t + 3), v.layer.val % (t + 3), Nat.mod_lt _ (by omega),
    (Nat.div_add_mod' _ _).symm⟩

/-- Below the last layer of the tree (`i ≤ t`) the successor layer does not wrap around. -/
lemma layerNum_succ_lt {t i i' : ℕ} (hi : i ≤ t) (hi' : i' < t + 3) :
    layerNum t i i' + 1 < (t + 3) ^ 2 := by
  have h1 : i * (t + 3) ≤ t * (t + 3) := Nat.mul_le_mul_right _ hi
  unfold layerNum
  nlinarith

/-- `ℍ`'s value only depends on the tree index, which flipping a bit of the cell index leaves
alone. -/
lemma ownVal_snd_flipBit (t i : ℕ) (w : Fin (t + 3) → Bool) (q : Fin (t + 3))
    (hq : (q : ℕ) < t - i + 3) :
    (ownVal 𝕋 ℍ t i (flipBit w q)).2 = (ownVal 𝕋 ℍ t i w).2 := by
  show ℍ i (jOf t i (flipBit w q)) = ℍ i (jOf t i w)
  rw [show jOf t i (flipBit w q) = jOf t i w from
    bitField_flipBit_of_outside w q (t - i + 3) i (Or.inl hq)]

/-! ### The transport rule holds for the forward coloring -/

lemma fwd_transport (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    transportCheck (vTypeOf t v).transport (fwdColoring 𝕋 ℍ t v)
      (fwdColoring 𝕋 ℍ t (deBruijnSucc0 v)) (fwdColoring 𝕋 ℍ t (deBruijnSucc1 v)) := by
  obtain ⟨i, i', hi'lt, hL⟩ := exists_layerPair t v
  rw [vTypeOf_transport_eq, hL, layerNum_div hi'lt, layerNum_mod hi'lt]
  by_cases hit : i ≤ t
  swap
  · rw [ite_eq_right hit]; trivial
  rw [ite_eq_left hit]
  have hsucclt : v.layer.val + 1 < (t + 3) ^ 2 := by
    rw [hL]; exact layerNum_succ_lt hit hi'lt
  rw [fwdColoring_succ0 𝕋 ℍ t v hsucclt,
    fwdColoring_succ1 𝕋 ℍ t v hsucclt ⟨i', by omega⟩ (by rw [hL, layerNum_mod hi'lt])]
  show transportCheck (transportOf t i i' v.bits) (fwdColoring 𝕋 ℍ t v) _ _
  rw [show fwdColoring 𝕋 ℍ t v = fwdColor 𝕋 ℍ t (layerNum t i i') v.bits from by
    show fwdColor 𝕋 ℍ t v.layer.val v.bits = _; rw [hL], hL]
  set w := v.bits with hw
  unfold transportOf
  by_cases h1 : i' < t - i
  · rw [dite_eq_left h1]
    refine ⟨fun x => ?_, ?_⟩
    · rw [fwdColor_trans_succ 𝕋 ℍ t i i' hi'lt, fwdColor_srcVal 𝕋 ℍ t i i' hi'lt,
        stageOf_of_lt (t := t) (i := i) (s := i' + 1) (by omega),
        stageOf_of_lt (t := t) (i := i) (s := i') (by omega)]
    · rw [fwdColor_trans_succ 𝕋 ℍ t i i' hi'lt, fwdColor_srcVal 𝕋 ℍ t i i' hi'lt,
        stageOf_of_lt (t := t) (i := i) (s := i' + 1) (by omega),
        stageOf_of_lt (t := t) (i := i) (s := i') (by omega),
        mixBits_zero, mixBits_zero]
      exact ownVal_snd_flipBit 𝕋 ℍ t i w ⟨i', by omega⟩ (by simp; omega)
  · rw [dite_eq_right h1]
    by_cases h2 : i' ≤ t - i + 2
    · rw [dite_eq_left h2]
      intro x hx
      have hb1 : t - i ≤ i' := by omega
      have hstage : stageOf t i i' = i' - (t - i) := stageOf_of_mem hb1 h2
      have hstage' : stageOf t i (i' + 1) = (i' - (t - i)) + 1 := by
        have hs := stageOf_of_pos (t := t) (i := i) (s := i' + 1) (by omega)
        omega
      have hx' : (x : ℕ).testBit (i' - (t - i)) = decide (bitAt w i' = 1) := hx
      have hagree : mixBits w (t - i) ((i' - (t - i)) + 1) x.val
          = mixBits w (t - i) (i' - (t - i)) x.val := by
        refine mixBits_succ_of_agree w (t - i) (i' - (t - i)) x.val (fun hq => ?_)
        have hfin : (⟨t - i + (i' - (t - i)), hq⟩ : Fin (t + 3)) = ⟨i', show i' < t + 3 by omega⟩ :=
          Fin.ext (show t - i + (i' - (t - i)) = i' from by omega)
        rw [hfin, hx', bitAt_of_lt w (show i' < t + 3 by omega)]
        cases hb : w ⟨i', show i' < t + 3 by omega⟩ <;> simp
      constructor
      · rw [fwdColor_trans_succ 𝕋 ℍ t i i' hi'lt, fwdColor_srcVal 𝕋 ℍ t i i' hi'lt,
          hstage, hstage', hagree]
      · rw [fwdColor_trans_succ 𝕋 ℍ t i i' hi'lt, fwdColor_srcVal 𝕋 ℍ t i i' hi'lt,
          hstage, hstage',
          mixBits_flipBit_inside w ⟨i', by omega⟩ (t - i) ((i' - (t - i)) + 1) x.val
            (by simp; omega) (by simp; omega), hagree]
    · rw [dite_eq_right h2]
      intro x
      rw [fwdColor_trans_succ 𝕋 ℍ t i i' hi'lt, fwdColor_srcVal 𝕋 ℍ t i i' hi'lt,
        stageOf_of_gt (t := t) (i := i) (s := i' + 1) (by omega),
        stageOf_of_gt (t := t) (i := i) (s := i') (by omega)]

/-! ### The arrival checks hold for the forward coloring

At a layer `(i,0)` the gathered tuple has completed all three doubling steps, so its entry `b` is
the own-value of the layer-`(i-1,0)` vertex whose block index is `b` and whose remaining bits agree
with this vertex's. Feeding those eight values to `ψ_0`/`ψ_1`/`ψ_2` (or, at layer `(t+1,0)`, to
`ψ_3`) reproduces exactly Items 5–7 of Lemma 4.6. -/

lemma transLev_layerNum_zero {t i : ℕ} (h : 1 ≤ i) : transLev t (layerNum t i 0) = i - 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  rw [show layerNum t (p + 1) 0 = layerNum t p (t + 2) + 1 from by unfold layerNum; ring,
    transLev_layerNum_succ (by omega)]
  omega

lemma transStage_layerNum_zero {t i : ℕ} (h : 1 ≤ i) : transStage t (layerNum t i 0) = 3 := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  rw [show layerNum t (p + 1) 0 = layerNum t p (t + 2) + 1 from by unfold layerNum; ring,
    transStage_layerNum_succ (by omega)]
  exact stageOf_of_gt (by omega)

lemma fwdColor_own_zero (t i : ℕ) (w : Fin (t + 3) → Bool) :
    (fwdColor 𝕋 ℍ t (layerNum t i 0) w).1 = ownVal 𝕋 ℍ t i w := by
  show ownVal 𝕋 ℍ t (layerNum t i 0 / (t + 3)) w = _
  rw [layerNum_div (by omega)]

lemma fwdColor_trans_zero (t i : ℕ) (hi : 1 ≤ i) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    (fwdColor 𝕋 ℍ t (layerNum t i 0) w).2.1 x =
      ownVal 𝕋 ℍ t (i - 1) (mixBits w (t - (i - 1)) 3 x.val) := by
  show ownVal 𝕋 ℍ t (transLev t (layerNum t i 0))
    (mixBits w (t - transLev t (layerNum t i 0)) (transStage t (layerNum t i 0)) x.val) = _
  rw [transLev_layerNum_zero hi, transStage_layerNum_zero hi]

/-- The own-value of the layer-`(p,0)` vertex reached by overwriting the three block bits with
`x`: same tree index, cell index `k₀ + x·2^{t-p}`. -/
lemma ownVal_mixBits (t p : ℕ) (w : Fin (t + 3) → Bool) (x : ℕ) (hx : x < 8) :
    ownVal 𝕋 ℍ t p (mixBits w (t - p) 3 x) =
      (𝕋 p (jOf t p w) (bitField w 0 (t - p) + 2 ^ (t - p) * x), ℍ p (jOf t p w)) := by
  have hj : jOf t p (mixBits w (t - p) 3 x) = jOf t p w :=
    bitField_mixBits_of_outside w (t - p) 3 x (t - p + 3) p (Or.inr (by omega))
  have hk : kOf t p (mixBits w (t - p) 3 x) = bitField w 0 (t - p) + 2 ^ (t - p) * x := by
    show bitField (mixBits w (t - p) 3 x) 0 (t - p + 3) = _
    rw [bitField_split, bitField_mixBits_of_outside w (t - p) 3 x 0 (t - p) (Or.inl (by omega)),
      show (0 : ℕ) + (t - p) = t - p from by omega,
      bitField_mixBits_window w (t - p) 3 x (by omega),
      show x % 2 ^ 3 = x from Nat.mod_eq_of_lt (by norm_num; omega)]
  show (𝕋 p (jOf t p _) (kOf t p _), ℍ p (jOf t p _)) = _
  rw [hj, hk]

lemma fwd_arrival (Mach : BHMachine Q) (t K : ℕ) (y : Fin K → Bool)
    (h : CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    arrivalCheck Mach (vTypeOf t v).arrival (fwdColoring 𝕋 ℍ t v) := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := h
  obtain ⟨i, i', hi'lt, hL⟩ := exists_layerPair t v
  rw [vTypeOf_arrival_eq, hL, layerNum_div hi'lt, layerNum_mod hi'lt]
  by_cases hi'0 : i' = 0
  swap
  · rw [show arrivalOf t i i' v.bits = ArrivalKind.inert from by
      unfold arrivalOf; rw [ite_eq_left hi'0]]
    trivial
  subst hi'0
  rw [show fwdColoring 𝕋 ℍ t v = fwdColor 𝕋 ℍ t (layerNum t i 0) v.bits from by
    show fwdColor 𝕋 ℍ t v.layer.val v.bits = _; rw [hL]]
  set w := v.bits with hw
  unfold arrivalOf
  rw [ite_eq_right (by simp)]
  by_cases hi0 : i = 0
  · -- **Items 3 and 4** at the root layer `(0,0)`.
    subst hi0
    rw [ite_eq_left rfl]
    have hn : bitField w 0 (t + 3) < 8 * 2 ^ t := by
      have h1 := bitField_lt w 0 (t + 3)
      have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
      omega
    have hown : (fwdColor 𝕋 ℍ t (layerNum t 0 0) w).1.1 = 𝕋 0 0 (bitField w 0 (t + 3)) := by
      rw [fwdColor_own_zero]
      rfl
    have hI := h3 ⟨bitField w 0 (t + 3), hn⟩
    have hinit : (𝕋 0 0 (bitField w 0 (t + 3))).I =
        (if 2 * 2 ^ t < bitField w 0 (t + 3) then
            inputSymbol K y (bitField w 0 (t + 3) - 2 * 2 ^ t - 1) else none,
          if bitField w 0 (t + 3) = 2 * 2 ^ t then some Mach.qStart else none) := hI
    have h2t : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
    by_cases hp1 : bitField w 0 (t + 3) < 2 ^ (t + 1)
    · rw [show rootPos t w = 0 from by unfold rootPos; rw [ite_eq_left hp1]]
      show (fwdColor 𝕋 ℍ t (layerNum t 0 0) w).1.1.I = (none, none)
      rw [hown, hinit, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hp2 : bitField w 0 (t + 3) = 2 ^ (t + 1)
    · rw [show rootPos t w = 1 from by unfold rootPos; rw [ite_eq_right hp1, ite_eq_left hp2]]
      refine ⟨?_, ?_⟩
      · show (fwdColor 𝕋 ℍ t (layerNum t 0 0) w).1.1.I = (none, some Mach.qStart)
        rw [hown, hinit, ite_eq_right (by omega), ite_eq_left (by omega)]
      · show (fwdColor 𝕋 ℍ t (layerNum t 0 0) w).1.1.F.2 = some Mach.qAccept
        rw [hown, show bitField w 0 (t + 3) = 2 * 2 ^ t from by omega]
        exact h4
    · rw [show rootPos t w = 2 from by unfold rootPos; rw [ite_eq_right hp1, ite_eq_right hp2]]
      show (fwdColor 𝕋 ℍ t (layerNum t 0 0) w).1.1.I.2 = none
      rw [hown, hinit]
      exact ite_eq_right (by omega)
  rw [ite_eq_right hi0]
  by_cases hit : i ≤ t
  · -- **Items 5 and 6** at an internal layer `(p+1,0)`.
    rw [ite_eq_left hit]
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    have hpt : p < t := by omega
    have htrans : ∀ x : Fin 8, (fwdColor 𝕋 ℍ t (layerNum t (p + 1) 0) w).2.1 x =
        (𝕋 p (jOf t p w) (bitField w 0 (t - p) + 2 ^ (t - p) * x.val), ℍ p (jOf t p w)) := by
      intro x
      rw [fwdColor_trans_zero 𝕋 ℍ t (p + 1) (by omega) w x, Nat.add_sub_cancel,
        ownVal_mixBits 𝕋 ℍ t p w x.val x.isLt]
    have hjsplit : jOf t (p + 1) w = bitAt w (t - (p + 1) + 3) + 2 * jOf t p w := by
      have hs := bitField_split w (t - (p + 1) + 3) 1 p
      rw [show 1 + p = p + 1 from by omega, bitField_one,
        show t - (p + 1) + 3 + 1 = t - p + 3 from by omega] at hs
      show bitField w (t - (p + 1) + 3) (p + 1) = _
      rw [hs]
      show _ = bitAt w (t - (p + 1) + 3) + 2 * bitField w (t - p + 3) p
      ring
    have hksplit : kOf t (p + 1) w =
        bitField w 0 (t - p) + 2 ^ (t - p) * bitField w (t - (p + 1) + 1) 2 := by
      have hs := bitField_split w 0 (t - p) 2
      rw [show (0 : ℕ) + (t - p) = t - (p + 1) + 1 from by omega] at hs
      show bitField w 0 (t - (p + 1) + 3) = _
      rw [show t - (p + 1) + 3 = (t - p) + 2 from by omega, hs]
    have hkbound : kOf t (p + 1) w < 4 * 2 ^ (t - p) := by
      have h1 := kOf_lt t (p + 1) w
      have h2 : (2 : ℕ) ^ (t - (p + 1) + 3) = 4 * 2 ^ (t - p) := by
        rw [show t - (p + 1) + 3 = (t - p) + 2 from by omega]; ring
      omega
    have hrec := h5 p hpt (jOf t p w) (jOf_lt t p w) (kOf t (p + 1) w) hkbound
    refine ⟨fun x => by rw [htrans x, htrans 0], ?_, ?_⟩
    · have hfun : (fun hh : Fin 5 =>
            ((fwdColor 𝕋 ℍ t (layerNum t (p + 1) 0) w).2.1
              (blockIdx ⟨bitField w (t - (p + 1) + 1) 2, bitField_lt _ _ _⟩ hh)).1)
          = (fun hh : Fin 5 => 𝕋 p (jOf t p w) (kOf t (p + 1) w + hh.val * 2 ^ (t - p))) := by
        funext hh
        rw [htrans, hksplit]
        show 𝕋 p (jOf t p w) (bitField w 0 (t - p) +
          2 ^ (t - p) * (bitField w (t - (p + 1) + 1) 2 + hh.val)) = _
        ring_nf
      have hbnd := bitAt_le_one w (t - (p + 1) + 3)
      by_cases htau : bitAt w (t - (p + 1) + 3) = 1
      · rw [show decide (bitAt w (t - (p + 1) + 3) = 1) = true from decide_eq_true htau]
        show psi1 _ _ _
        rw [hfun, htrans 0,
          show (fwdColor 𝕋 ℍ t (layerNum t (p + 1) 0) w).1.1
            = 𝕋 (p + 1) (2 * jOf t p w + 1) (kOf t (p + 1) w) from by
            rw [fwdColor_own_zero]
            show 𝕋 (p + 1) (jOf t (p + 1) w) (kOf t (p + 1) w) = _
            rw [hjsplit, htau]
            ring_nf]
        exact hrec.2
      · rw [show decide (bitAt w (t - (p + 1) + 3) = 1) = false from decide_eq_false htau]
        show psi0 _ _ _
        rw [hfun, htrans 0,
          show (fwdColor 𝕋 ℍ t (layerNum t (p + 1) 0) w).1.1
            = 𝕋 (p + 1) (2 * jOf t p w) (kOf t (p + 1) w) from by
            rw [fwdColor_own_zero]
            show 𝕋 (p + 1) (jOf t (p + 1) w) (kOf t (p + 1) w) = _
            rw [hjsplit, show bitAt w (t - (p + 1) + 3) = 0 from by omega]
            ring_nf]
        exact hrec.1
    · intro x
      have hkx : bitField w 0 (t - p) + 2 ^ (t - p) * x.val < 8 * 2 ^ (t - p) := by
        have h1 := bitField_lt w 0 (t - p)
        have h2 : x.val ≤ 7 := by have := x.isLt; omega
        have h3 : 2 ^ (t - p) * x.val ≤ 2 ^ (t - p) * 7 := by gcongr
        omega
      have hunc := h6 p hpt (jOf t p w) (jOf_lt t p w) _ hkx
      rw [show (bitField w 0 (t - p) + 2 ^ (t - p) * x.val) / 2 ^ (t - p) = x.val from by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (bitField_lt w 0 (t - p))]
        omega] at hunc
      rw [htrans x, htrans 0]
      exact hunc
  rw [ite_eq_right hit]
  by_cases hit1 : i = t + 1
  · -- **Item 7** at the leaf layer `(t+1,0)`.
    rw [ite_eq_left hit1]
    subst hit1
    have htrans : ∀ x : Fin 8, (fwdColor 𝕋 ℍ t (layerNum t (t + 1) 0) w).2.1 x =
        (𝕋 t (jOf t t w) x.val, ℍ t (jOf t t w)) := by
      intro x
      rw [fwdColor_trans_zero 𝕋 ℍ t (t + 1) (by omega) w x, Nat.add_sub_cancel,
        ownVal_mixBits 𝕋 ℍ t t w x.val x.isLt, Nat.sub_self]
      simp
    show psi3 Mach.M (fun x : Fin 8 => ((fwdColor 𝕋 ℍ t (layerNum t (t + 1) 0) w).2.1 x).1)
    rw [show (fun x : Fin 8 => ((fwdColor 𝕋 ℍ t (layerNum t (t + 1) 0) w).2.1 x).1)
        = (fun x : Fin 8 => 𝕋 t (jOf t t w) x.val) from funext fun x => by rw [htrans x]]
    exact h7 (jOf t t w) (jOf_lt t t w)
  · rw [ite_eq_right hit1]
    trivial

/-! ### The blank-propagation channel holds for the forward coloring

The increment route sends the vertex `n` of layer `(0,0)` to the vertex `n+1` of layer `(1,0)`, one
carry at a time: at layer `(0,q)` the flag moves along the flipped edge exactly when the low `q`
bits of the current vertex are all zero. `srcNum` inverts that route. -/

/-- Splitting a vertex name and its bit-`q` flip around position `q`. -/
private lemma bitField_flip_decomp (t q : ℕ) (hq : q < t + 3) (w : Fin (t + 3) → Bool) :
    ∃ A B bq : ℕ, A < 2 ^ q ∧ bq ≤ 1 ∧ bitField w 0 q = A ∧
      bitField w 0 (q + 1) = A + 2 ^ q * bq ∧
      bitField (flipBit w ⟨q, hq⟩) 0 (q + 1) = A + 2 ^ q * (1 - bq) ∧
      bitField w 0 (t + 3) = A + 2 ^ q * bq + 2 ^ (q + 1) * B ∧
      bitField (flipBit w ⟨q, hq⟩) 0 (t + 3) = A + 2 ^ q * (1 - bq) + 2 ^ (q + 1) * B := by
  have hlow := bitField_split w 0 q 1
  rw [bitField_one, show (0 : ℕ) + q = q from by omega] at hlow
  have hlow' := bitField_split (flipBit w ⟨q, hq⟩) 0 q 1
  rw [bitField_one, show (0 : ℕ) + q = q from by omega,
    bitField_flipBit_of_outside w ⟨q, hq⟩ 0 q (Or.inr (by simp)),
    bitAt_flipBit_self w ⟨q, hq⟩] at hlow'
  have hsplit := bitField_split w 0 (q + 1) (t + 3 - (q + 1))
  rw [show q + 1 + (t + 3 - (q + 1)) = t + 3 from by omega,
    show (0 : ℕ) + (q + 1) = q + 1 from by omega] at hsplit
  have hsplit' := bitField_split (flipBit w ⟨q, hq⟩) 0 (q + 1) (t + 3 - (q + 1))
  rw [show q + 1 + (t + 3 - (q + 1)) = t + 3 from by omega,
    show (0 : ℕ) + (q + 1) = q + 1 from by omega,
    bitField_flipBit_of_outside w ⟨q, hq⟩ (q + 1) (t + 3 - (q + 1)) (Or.inl (by simp))] at hsplit'
  have hlow'' : bitField (flipBit w ⟨q, hq⟩) 0 (q + 1)
      = bitField w 0 q + 2 ^ q * (1 - bitAt w q) := hlow'
  exact ⟨bitField w 0 q, bitField w (q + 1) (t + 3 - (q + 1)), bitAt w q,
    bitField_lt _ _ _, bitAt_le_one _ _, rfl, hlow, hlow'', by rw [hsplit, hlow],
    by rw [hsplit', hlow'']⟩

private lemma bitField_mod_pow (t q : ℕ) (hq : q ≤ t + 3) (w : Fin (t + 3) → Bool) :
    bitField w 0 (t + 3) % 2 ^ q = bitField w 0 q := by
  have h := bitField_mod w 0 q (t + 3 - q)
  rwa [show q + (t + 3 - q) = t + 3 from by omega] at h

/-- Along the flipped edge of layer `(0,q)`, taken when the low `q` bits are zero (the carry is
still propagating), `srcNum` is unchanged. -/
lemma srcNum_step_flip (t q : ℕ) (hq : q < t + 3) (w : Fin (t + 3) → Bool)
    (h0 : bitField w 0 q = 0) :
    srcNum (q + 1) (bitField (flipBit w ⟨q, hq⟩) 0 (t + 3)) = srcNum q (bitField w 0 (t + 3)) := by
  obtain ⟨A, B, bq, hA, hbq, hAdef, hlow, hlow', hn, hn'⟩ := bitField_flip_decomp t q hq w
  have hA0 : A = 0 := by omega
  have hpow : (2 : ℕ) ^ (q + 1) = 2 * 2 ^ q := by ring
  have hpos : 0 < 2 ^ q := Nat.two_pow_pos q
  have hm : bitField w 0 (t + 3) % 2 ^ q = 0 := by rw [bitField_mod_pow t q (by omega) w, h0]
  have hm' : bitField (flipBit w ⟨q, hq⟩) 0 (t + 3) % 2 ^ (q + 1) = 2 ^ q * (1 - bq) := by
    rw [bitField_mod_pow t (q + 1) (by omega), hlow']
    omega
  unfold srcNum
  rw [ite_eq_left hm, hm']
  interval_cases bq <;> simp_all <;> omega

/-- Along the straight edge of layer `(0,q)`, taken when the low `q` bits are not all zero (the
carry has been absorbed), `srcNum` is unchanged. -/
lemma srcNum_step_straight (t q : ℕ) (hq : q ≤ t + 3) (w : Fin (t + 3) → Bool)
    (h0 : bitField w 0 q ≠ 0) (hq1 : q + 1 ≤ t + 3) :
    srcNum (q + 1) (bitField w 0 (t + 3)) = srcNum q (bitField w 0 (t + 3)) := by
  have hm : bitField w 0 (t + 3) % 2 ^ q = bitField w 0 q := bitField_mod_pow t q hq w
  have hm1 : bitField w 0 (t + 3) % 2 ^ (q + 1) = bitField w 0 (q + 1) :=
    bitField_mod_pow t (q + 1) hq1 w
  have hlow := bitField_split w 0 q 1
  rw [bitField_one, show (0 : ℕ) + q = q from by omega] at hlow
  have hne : bitField w 0 (q + 1) ≠ 0 := by omega
  unfold srcNum
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma fwd_blankTrans (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    blankTransCheck (vTypeOf t v).blankSrc (vTypeOf t v).blankBranch (fwdColoring 𝕋 ℍ t v)
      (fwdColoring 𝕋 ℍ t (deBruijnSucc0 v)) (fwdColoring 𝕋 ℍ t (deBruijnSucc1 v)) := by
  obtain ⟨i, i', hi'lt, hL⟩ := exists_layerPair t v
  rw [vTypeOf_blankBranch_eq, hL, layerNum_div hi'lt, layerNum_mod hi'lt]
  by_cases hi0 : i = 0
  swap
  · rw [ite_eq_right hi0]; trivial
  subst hi0
  rw [ite_eq_left rfl, vTypeOf_blankSrc_eq, hL, layerNum_mod hi'lt]
  have hL0 : v.layer.val = i' := by rw [hL]; unfold layerNum; omega
  have hsucclt : v.layer.val + 1 < (t + 3) ^ 2 := by
    rw [hL]; exact layerNum_succ_lt (by omega) hi'lt
  rw [fwdColoring_succ0 𝕋 ℍ t v hsucclt,
    fwdColoring_succ1 𝕋 ℍ t v hsucclt ⟨i', hi'lt⟩ (by rw [hL, layerNum_mod hi'lt]),
    show fwdColoring 𝕋 ℍ t v = fwdColor 𝕋 ℍ t i' v.bits from by
      show fwdColor 𝕋 ℍ t v.layer.val v.bits = _; rw [hL0], hL0]
  set w := v.bits with hw
  by_cases hb : bitField w 0 i' = 0
  · rw [show decide (bitField w 0 i' = 0) = true from decide_eq_true hb]
    show ((𝕋 0 0 (srcNum (i' + 1) (bitField (flipBit w ⟨i', hi'lt⟩) 0 (t + 3)))).I.1).isNone = _
    rw [srcNum_step_flip t i' hi'lt w hb]
    by_cases hz : i' = 0
    · subst hz
      rw [show decide (0 = 0) = true from rfl]
      show ((𝕋 0 0 (srcNum 0 (bitField w 0 (t + 3)))).I.1).isNone
        = ((fwdColor 𝕋 ℍ t 0 w).1.1.I.1).isNone
      rw [show (fwdColor 𝕋 ℍ t 0 w).1.1 = 𝕋 0 0 (bitField w 0 (t + 3)) from by
        show (ownVal 𝕋 ℍ t (0 / (t + 3)) w).1 = _
        rw [Nat.zero_div]
        rfl,
        show srcNum 0 (bitField w 0 (t + 3)) = bitField w 0 (t + 3) from by
          unfold srcNum
          rw [pow_zero, Nat.mod_one, ite_eq_left rfl]
          omega]
    · rw [show decide (i' = 0) = false from decide_eq_false hz]
      rfl
  · rw [show decide (bitField w 0 i' = 0) = false from decide_eq_false hb]
    show ((𝕋 0 0 (srcNum (i' + 1) (bitField w 0 (t + 3)))).I.1).isNone = _
    rw [srcNum_step_straight t i' (by omega) w hb (by omega)]
    by_cases hz : i' = 0
    · exact absurd (by rw [hz]; rfl) hb
    · rw [show decide (i' = 0) = false from decide_eq_false hz]
      rfl

/-- If cell `m` of the input region is blank, so is cell `m + 1`. -/
lemma inputSymbol_step_none {K : ℕ} (y : Fin K → Bool) (m : ℕ)
    (h : inputSymbol K y m = none) : inputSymbol K y (m + 1) = none := by
  unfold inputSymbol at h ⊢
  by_cases hm : m < K
  · rw [dite_eq_left hm] at h; exact absurd h (by simp)
  · rw [dite_eq_right (by omega)]

lemma fwd_blankFinal (Mach : BHMachine Q) (t K : ℕ) (y : Fin K → Bool)
    (h3 : CSPInitial K y Mach.qStart t 𝕋) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    blankFinalCheck (vTypeOf t v).blankCheck (fwdColoring 𝕋 ℍ t v) := by
  obtain ⟨i, i', hi'lt, hL⟩ := exists_layerPair t v
  rw [vTypeOf_blankCheck_eq]
  by_cases hc : v.layer.val / (t + 3) = 1 ∧ v.layer.val % (t + 3) = 0 ∧
      2 ^ (t + 1) + 2 ≤ bitField v.bits 0 (t + 3)
  swap
  · rw [ite_eq_right hc]; trivial
  rw [ite_eq_left hc]
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hLval : v.layer.val = layerNum t 1 0 := by
    rw [hL, layerNum_div hi'lt] at hc1
    rw [hL, layerNum_mod hi'lt] at hc2
    rw [hL, hc1, hc2]
  set w := v.bits with hw
  have hcol : fwdColoring 𝕋 ℍ t v = fwdColor 𝕋 ℍ t (layerNum t 1 0) w := by
    show fwdColor 𝕋 ℍ t v.layer.val w = _; rw [hLval]
  rw [hcol]
  have h2t : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
  have hn8 : bitField w 0 (t + 3) < 8 * 2 ^ t := by
    have h1 := bitField_lt w 0 (t + 3)
    have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
    omega
  -- the arriving flag reports the blankness of cell `n - 1`
  have hflag : (fwdColor 𝕋 ℍ t (layerNum t 1 0) w).2.2
      = ((𝕋 0 0 (bitField w 0 (t + 3) - 1)).I.1).isNone := by
    show ((𝕋 0 0 (srcNum (layerNum t 1 0) (bitField w 0 (t + 3)))).I.1).isNone = _
    rw [show srcNum (layerNum t 1 0) (bitField w 0 (t + 3)) = bitField w 0 (t + 3) - 1 from by
      unfold srcNum layerNum
      rw [ite_eq_right (by
        rw [show 1 * (t + 3) + 0 = t + 3 from by ring,
          Nat.mod_eq_of_lt (bitField_lt w 0 (t + 3))]
        omega)]]
  -- the vertex's own layer-`(0,0)` value sits in the gathered tuple at its own block index
  have hcell : ((fwdColor 𝕋 ℍ t (layerNum t 1 0) w).2.1
      ⟨bitField w t 3, bitField_lt _ _ _⟩).1 = 𝕋 0 0 (bitField w 0 (t + 3)) := by
    rw [fwdColor_trans_zero 𝕋 ℍ t 1 (by omega) w ⟨bitField w t 3, bitField_lt _ _ _⟩]
    show (ownVal 𝕋 ℍ t 0 (mixBits w (t - 0) 3 (bitField w t 3))).1 = _
    rw [show t - 0 = t from by omega, mixBits_self]
    rfl
  intro hblank
  rw [hcell]
  rw [hflag] at hblank
  have hI1 := h3 ⟨bitField w 0 (t + 3) - 1, by omega⟩
  have hI2 := h3 ⟨bitField w 0 (t + 3), hn8⟩
  have hfst1 : (𝕋 0 0 (bitField w 0 (t + 3) - 1)).I.1 =
      inputSymbol K y (bitField w 0 (t + 3) - 1 - 2 * 2 ^ t - 1) := by
    rw [hI1]
    show (if 2 * 2 ^ t < bitField w 0 (t + 3) - 1 then _ else _) = _
    rw [ite_eq_left (by omega)]
  have hfst2 : (𝕋 0 0 (bitField w 0 (t + 3))).I.1 =
      inputSymbol K y (bitField w 0 (t + 3) - 2 * 2 ^ t - 1) := by
    rw [hI2]
    show (if 2 * 2 ^ t < bitField w 0 (t + 3) then _ else _) = _
    rw [ite_eq_left (by omega)]
  rw [hfst2]
  rw [hfst1] at hblank
  have hnone : inputSymbol K y (bitField w 0 (t + 3) - 1 - 2 * 2 ^ t - 1) = none := by
    revert hblank
    cases hs : inputSymbol K y (bitField w 0 (t + 3) - 1 - 2 * 2 ^ t - 1) <;> simp
  have := inputSymbol_step_none y _ hnone
  rwa [show bitField w 0 (t + 3) - 1 - 2 * 2 ^ t - 1 + 1
    = bitField w 0 (t + 3) - 2 * 2 ^ t - 1 from by omega] at this

/-! ### The forward direction of Lemma 4.7 -/

/-- The forward coloring `fwdColoring 𝕋 ℍ t` satisfies every coloring constraint of
`l47Coloring Mach` when `𝕋`, `ℍ` satisfy the CSP of Lemma 4.6. -/
theorem fwd_satisfiesColoringConstraints (Mach : BHMachine Q) [Fintype Q] (t K : ℕ)
    (y : Fin K → Bool) (h : CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ) :
    (l47Coloring Mach).SatisfiesColoringConstraints t (fwdColoring 𝕋 ℍ t) := by
  intro v
  have hcheck : L47Check Mach (vTypeOf t v) (fwdColoring 𝕋 ℍ t v)
      (fwdColoring 𝕋 ℍ t (deBruijnSucc0 v)) (fwdColoring 𝕋 ℍ t (deBruijnSucc1 v)) :=
    ⟨fwd_transport 𝕋 ℍ t v, fwd_arrival 𝕋 ℍ Mach t K y h v, fwd_blankTrans 𝕋 ℍ t v,
      fwd_blankFinal 𝕋 ℍ Mach t K y h.1 v⟩
  exact (constraintBool_eq_false_iff _).mpr hcheck

/-- The forward coloring is consistent with `y` in the sense of Definition 4.3's condition (2),
given Item 3 of the CSP and `K < 2^t`. -/
theorem fwd_consistentWithInput (Mach : BHMachine Q) [Fintype Q] (t K : ℕ) (y : Fin K → Bool)
    (hK : K < 2 ^ t) (h3 : CSPInitial K y Mach.qStart t 𝕋) :
    (l47Coloring Mach).ConsistentWithInput t K y (fwdColoring 𝕋 ℍ t) := by
  intro idx
  have hidx : idx.val < K := idx.isLt
  have hm8 : 2 * 2 ^ t + 1 + idx.val < 8 * 2 ^ t := by
    have : (0 : ℕ) < 2 ^ t := Nat.two_pow_pos t
    omega
  have hmpow : 2 * 2 ^ t + 1 + idx.val < 2 ^ (t + 3) := by
    have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
    omega
  set w := natToDeBruijnBits (t + 3) (2 * 2 ^ t + 1 + idx.val) with hwdef
  have hbf : bitField w 0 (t + 3) = 2 * 2 ^ t + 1 + idx.val :=
    bitField_natToDeBruijnBits_full (t + 3) _ hmpow
  have hown : (fwdColoring 𝕋 ℍ t (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + idx.val))).1.1
      = 𝕋 0 0 (2 * 2 ^ t + 1 + idx.val) := by
    show (ownVal 𝕋 ℍ t (0 / (t + 3)) w).1 = _
    rw [Nat.zero_div]
    show 𝕋 0 (jOf t 0 w) (kOf t 0 w) = _
    rw [show jOf t 0 w = 0 from rfl, show kOf t 0 w = bitField w 0 (t + 3) from rfl, hbf]
  have hI := h3 ⟨2 * 2 ^ t + 1 + idx.val, hm8⟩
  have hIval : (𝕋 0 0 (2 * 2 ^ t + 1 + idx.val)).I = (some (y idx), none) := by
    rw [hI]
    show (if 2 * 2 ^ t < 2 * 2 ^ t + 1 + idx.val then
        inputSymbol K y (2 * 2 ^ t + 1 + idx.val - 2 * 2 ^ t - 1) else none,
      if 2 * 2 ^ t + 1 + idx.val = 2 * 2 ^ t then some Mach.qStart else none) = _
    rw [ite_eq_left (by omega), ite_eq_right (by omega),
      show 2 * 2 ^ t + 1 + idx.val - 2 * 2 ^ t - 1 = idx.val from by omega]
    show (inputSymbol K y idx.val, _) = _
    rw [show inputSymbol K y idx.val = some (y idx) from by
      unfold inputSymbol; rw [dite_eq_left hidx]]
  show L47Extract (fwdColoring 𝕋 ℍ t (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + idx.val)))
    = some (y idx)
  unfold L47Extract
  rw [hown, hIval]
  rfl

/-- **Lemma 4.7, forward direction**: a satisfying assignment of the CSP of Lemma 4.6 yields a
coloring of `𝒢_t` satisfying the coloring constraints and consistent with `y`. -/
theorem cspSatisfies_to_l47Accepts (Mach : BHMachine Q) [Fintype Q] (t K : ℕ) (y : Fin K → Bool)
    (hK : K < 2 ^ t) (h : CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ) :
    (l47Coloring Mach).Accepts t K y :=
  ⟨fwdColoring 𝕋 ℍ t, fwd_satisfiesColoringConstraints 𝕋 ℍ Mach t K y h,
    fwd_consistentWithInput 𝕋 ℍ Mach t K y hK h.1⟩

end Forward

/-! ## The reverse direction: reading `𝕋` and `ℍ` off a coloring -/

section Reverse

/-- The layer `(i,i')` of `𝒢_t`, as an element of `Fin ((t+3)²)`. -/
def layerFin (t i i' : ℕ) : Fin ((t + 3) ^ 2) :=
  ⟨layerNum t i i' % (t + 3) ^ 2, Nat.mod_lt _ (by positivity)⟩

lemma layerFin_val {t i i' : ℕ} (hi : i < t + 3) (hi' : i' < t + 3) :
    (layerFin t i i').val = layerNum t i i' :=
  Nat.mod_eq_of_lt (layerNum_lt hi hi')

/-- The last layer of a segment is the first layer of the next: `layerNum t i (t+3)` and
`layerNum t (i+1) 0` are the same number. -/
lemma layerFin_last (t i : ℕ) : layerFin t i (t + 3) = layerFin t (i + 1) 0 := by
  unfold layerFin layerNum
  exact Fin.ext (by ring_nf)

/-- The vertex `(j,k)` of layer `(i,0)`: the high `i` bits of its name are `j` and the low
`t-i+3` bits are `k`, i.e. its number within the layer is `j·2^{t-i+3} + k`. -/
def l47Vertex (t i j k : ℕ) : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
  (layerFin t i 0, natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + k))

/-- `𝕋_i(j,k)` as read off a coloring: the `Λ³` half of the own-value slot of the corresponding
layer-`(i,0)` vertex. -/
def extractT (t : ℕ) (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q) :
    ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q :=
  fun i j k => (C (l47Vertex t i j k)).1.1

/-- `ℍ_i(j)` as read off a coloring, at the cell `k = 0`. Lemma 4.6's `ℍ_i` does not depend on
`k`; that this is legitimate is exactly what the auxiliary constraints
`ℍ_i(j,k) = ℍ_i(j,k')` (the `low`-layer comparisons and the arrival layer's eight-fold agreement
check) guarantee. -/
def extractH (t : ℕ) (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q) :
    ℕ → ℕ → Fin 5 × Fin 5 :=
  fun i j => (C (l47Vertex t i j 0)).1.2

/-! ### The gather channel's propagation law

The reverse direction's central fact: entry `x` of the tuple in transit at layer `(i,i')` is the
own-value of the layer-`(i,0)` vertex obtained from `w` by overwriting the already-gathered block
bits with the low bits of `x`. Every `block` step needs *two* source vertices — `w` and its flip in
the block bit being gathered — since each only pins the half of its successors' tuples selected by
its own value of that bit. -/

lemma flipBit_flipBit {k : ℕ} (w : Fin k → Bool) (q : Fin k) : flipBit (flipBit w q) q = w := by
  funext p
  by_cases h : p = q
  · subst h
    rw [show flipBit (flipBit w p) p p = !(flipBit w p p) from Function.update_self _ _ _,
      show flipBit w p p = !w p from Function.update_self _ _ _]
    cases w p <;> simp
  · rw [show flipBit (flipBit w q) q p = flipBit w q p from Function.update_of_ne h _ _,
      show flipBit w q p = w p from Function.update_of_ne h _ _]

/-- One further gather step, when the incoming entry *disagrees* with the vertex's own block bit:
the mixed string is the flip of the previous one. -/
lemma mixBits_succ_of_disagree {k : ℕ} (w : Fin k → Bool) (lo s b : ℕ) (h : lo + s < k)
    (hne : b.testBit s = !w ⟨lo + s, h⟩) :
    mixBits w lo (s + 1) b = flipBit (mixBits w lo s b) ⟨lo + s, h⟩ := by
  funext p
  by_cases hp : p = ⟨lo + s, h⟩
  · subst hp
    rw [show flipBit (mixBits w lo s b) ⟨lo + s, h⟩ ⟨lo + s, h⟩
        = !(mixBits w lo s b ⟨lo + s, h⟩) from Function.update_self _ _ _,
      mixBits_apply_outside w lo s b ⟨lo + s, h⟩ (by simp),
      mixBits_apply_inside w lo (s + 1) b ⟨lo + s, h⟩ (by simp) (by simp),
      show ((⟨lo + s, h⟩ : Fin k) : ℕ) - lo = s from by simp, hne]
  · have hne2 : p.val ≠ lo + s := fun hc => hp (Fin.ext hc)
    rw [show flipBit (mixBits w lo s b) ⟨lo + s, h⟩ p = mixBits w lo s b p from
      Function.update_of_ne hp _ _]
    by_cases hin : lo ≤ p.val ∧ p.val < lo + s
    · rw [mixBits_apply_inside w lo (s + 1) b p hin.1 (by omega),
        mixBits_apply_inside w lo s b p hin.1 hin.2]
    · rw [mixBits_apply_outside w lo (s + 1) b p (by omega),
        mixBits_apply_outside w lo s b p (by omega)]

lemma layerFin_succ {t i i' : ℕ} (hi : i ≤ t) (hi' : i' < t + 3) :
    (layerFin t i i' + 1 : Fin ((t + 3) ^ 2)) = layerFin t i (i' + 1) := by
  have hlv : (layerFin t i i').val = layerNum t i i' := layerFin_val (by omega) hi'
  have hlt : layerNum t i i' + 1 < (t + 3) ^ 2 := layerNum_succ_lt hi hi'
  refine Fin.ext ?_
  rw [layer_val_add_one_of_lt _ (by rw [hlv]; exact hlt), hlv]
  show layerNum t i i' + 1 = layerNum t i (i' + 1) % (t + 3) ^ 2
  rw [layerNum_succ, Nat.mod_eq_of_lt (by rw [← layerNum_succ]; exact hlt)]

lemma deBruijnFlipIndex_layerFin {t i i' : ℕ} (hi : i < t + 3) (hi' : i' < t + 3) :
    deBruijnFlipIndex (layerFin t i i') = (⟨i', hi'⟩ : Fin (t + 3)) :=
  Fin.ext (by
    show (layerFin t i i').val % (t + 3) = i'
    rw [layerFin_val hi hi']
    exact layerNum_mod hi')

lemma deBruijnSucc0_layerFin {t i i' : ℕ} (hi : i ≤ t) (hi' : i' < t + 3)
    (w : Fin (t + 3) → Bool) :
    deBruijnSucc0 ((layerFin t i i', w) : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
      = (layerFin t i (i' + 1), w) := by
  show ((layerFin t i i' + 1 : Fin ((t + 3) ^ 2)), w) = _
  rw [layerFin_succ hi hi']

lemma deBruijnSucc1_layerFin {t i i' : ℕ} (hi : i ≤ t) (hi' : i' < t + 3)
    (w : Fin (t + 3) → Bool) :
    deBruijnSucc1 ((layerFin t i i', w) : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
      = (layerFin t i (i' + 1), flipBit w ⟨i', hi'⟩) := by
  show ((layerFin t i i' + 1 : Fin ((t + 3) ^ 2)),
    flipBit w (deBruijnFlipIndex (layerFin t i i'))) = _
  rw [layerFin_succ hi hi', deBruijnFlipIndex_layerFin (by omega) hi']

lemma vTypeOf_transport_layerFin {t i i' : ℕ} (hi : i ≤ t) (hi' : i' < t + 3)
    (w : Fin (t + 3) → Bool) :
    (vTypeOf t ((layerFin t i i', w) : DeBruijnVertex (t + 3) ((t + 3) ^ 2))).transport
      = transportOf t i i' w := by
  show (if (layerFin t i i').val / (t + 3) ≤ t then
      transportOf t ((layerFin t i i').val / (t + 3)) ((layerFin t i i').val % (t + 3)) w
    else TransportKind.inert) = _
  rw [layerFin_val (by omega) hi', layerNum_div hi', layerNum_mod hi', ite_eq_left hi]

lemma l47_transportCheck_at (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i i' : ℕ} (hi : i ≤ t) (hi' : i' < t + 3) (w : Fin (t + 3) → Bool) :
    transportCheck (transportOf t i i' w) (C (layerFin t i i', w))
      (C (layerFin t i (i' + 1), w)) (C (layerFin t i (i' + 1), flipBit w ⟨i', hi'⟩)) := by
  have h := (constraintBool_eq_false_iff _).mp (hsat ((layerFin t i i', w)))
  rw [deBruijnSucc0_layerFin hi hi', deBruijnSucc1_layerFin hi hi'] at h
  rw [← vTypeOf_transport_layerFin hi hi' w]
  exact h.1

/-- **The gather channel's propagation law.** The payload leaving the vertex `w` of layer `(i,i')`
is the own-value of the layer-`(i,0)` vertex `mixBits w (t-i) (stageOf t i i') x`. -/
lemma l47_transport_propagation (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i ≤ t) :
    ∀ i', i' ≤ t + 3 → ∀ (w : Fin (t + 3) → Bool) (x : Fin 8),
      srcVal (decide (i' = 0)) (C (layerFin t i i', w)) x
        = (C (layerFin t i 0, mixBits w (t - i) (stageOf t i i') x.val)).1 := by
  intro i'
  induction i' with
  | zero =>
    intro _ w x
    rw [stageOf_zero, mixBits_zero]
    rfl
  | succ n ih =>
    intro hn w x
    have hnlt : n < t + 3 := by omega
    have hstep := l47_transportCheck_at Mach hsat hi hnlt w
    rw [show decide (n + 1 = 0) = false from rfl]
    show (C (layerFin t i (n + 1), w)).2.1 x = _
    unfold transportOf at hstep
    by_cases h1 : n < t - i
    · rw [dite_eq_left h1] at hstep
      rw [hstep.1 x, ih (by omega) w x, stageOf_of_lt (t := t) (i := i) (s := n) (by omega),
        stageOf_of_lt (t := t) (i := i) (s := n + 1) (by omega)]
    rw [dite_eq_right h1] at hstep
    by_cases h2 : n ≤ t - i + 2
    · rw [dite_eq_left h2] at hstep
      have hs : stageOf t i n = n - (t - i) := stageOf_of_mem (by omega) h2
      have hs' : stageOf t i (n + 1) = (n - (t - i)) + 1 := by
        have hp := stageOf_of_pos (t := t) (i := i) (s := n + 1) (by omega)
        omega
      have hidx : t - i + (n - (t - i)) = n := by omega
      rw [hs']
      by_cases hxb : (x : ℕ).testBit (n - (t - i)) = decide (bitAt w n = 1)
      · -- the incoming entry agrees with this vertex's block bit: the gather step is a copy
        have hagree : mixBits w (t - i) ((n - (t - i)) + 1) x.val
            = mixBits w (t - i) (n - (t - i)) x.val := by
          refine mixBits_succ_of_agree w (t - i) (n - (t - i)) x.val (fun hq => ?_)
          rw [show (⟨t - i + (n - (t - i)), hq⟩ : Fin (t + 3)) = ⟨n, hnlt⟩ from Fin.ext hidx,
            hxb, bitAt_of_lt w hnlt]
          cases hb : w ⟨n, hnlt⟩ <;> simp
        rw [hagree, (hstep x hxb).1, ih (by omega) w x, hs]
      · -- it disagrees: the entry comes from the vertex flipped in that block bit
        have hle := bitAt_le_one w n
        have hbf : bitAt (flipBit w ⟨n, hnlt⟩) n = 1 - bitAt w n := bitAt_flipBit_self w ⟨n, hnlt⟩
        have hstep' := l47_transportCheck_at Mach hsat hi hnlt (flipBit w ⟨n, hnlt⟩)
        unfold transportOf at hstep'
        rw [dite_eq_right h1, dite_eq_left h2] at hstep'
        have hdec : decide (bitAt (flipBit w ⟨n, hnlt⟩) n = 1) = !decide (bitAt w n = 1) := by
          rw [hbf, bitAt_of_lt w hnlt]
          cases hb : w ⟨n, hnlt⟩ <;> simp
        have hxb' : (x : ℕ).testBit (n - (t - i))
            = decide (bitAt (flipBit w ⟨n, hnlt⟩) n = 1) := by
          rw [hdec]
          cases hx2 : (x : ℕ).testBit (n - (t - i)) <;>
            cases hd : decide (bitAt w n = 1) <;> simp_all
        have hkey := (hstep' x hxb').2
        rw [flipBit_flipBit] at hkey
        have hq : (⟨t - i + (n - (t - i)), (by omega : t - i + (n - (t - i)) < t + 3)⟩
            : Fin (t + 3)) = ⟨n, hnlt⟩ := Fin.ext hidx
        have hdis : (x : ℕ).testBit (n - (t - i))
            = !w ⟨t - i + (n - (t - i)), (by omega : t - i + (n - (t - i)) < t + 3)⟩ := by
          rw [hq, hxb', hdec, bitAt_of_lt w hnlt]
          cases hb : w ⟨n, hnlt⟩ <;> simp
        have hmix : mixBits (flipBit w ⟨n, hnlt⟩) (t - i) (n - (t - i)) x.val
            = mixBits w (t - i) ((n - (t - i)) + 1) x.val := by
          rw [mixBits_succ_of_disagree w (t - i) (n - (t - i)) x.val (by omega) hdis,
            mixBits_flipBit_outside w ⟨n, hnlt⟩ (t - i) (n - (t - i)) x.val (by simp; omega), hq]
        rw [hkey, ih (by omega) (flipBit w ⟨n, hnlt⟩) x, hs, hmix]
    · rw [dite_eq_right h2] at hstep
      rw [hstep x, ih (by omega) w x, stageOf_of_gt (t := t) (i := i) (s := n) (by omega),
        stageOf_of_gt (t := t) (i := i) (s := n + 1) (by omega)]

/-! ### Reading indices off a vertex name -/

lemma jOf_natToDeBruijnBits {t i : ℕ} (hi : i ≤ t) {j k : ℕ} (hj : j < 2 ^ i)
    (hk : k < 2 ^ (t - i + 3)) :
    jOf t i (natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + k)) = j := by
  show bitField (natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + k)) (t - i + 3) i = j
  have hdiv : (j * 2 ^ (t - i + 3) + k) / 2 ^ (t - i + 3) = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hk]
    omega
  rw [bitField_natToDeBruijnBits (t + 3) _ (t - i + 3) i (by omega), hdiv,
    Nat.mod_eq_of_lt hj]

lemma kOf_natToDeBruijnBits {t i : ℕ} (hi : i ≤ t) {j k : ℕ} (hk : k < 2 ^ (t - i + 3)) :
    kOf t i (natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + k)) = k := by
  show bitField (natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + k)) 0 (t - i + 3) = k
  rw [bitField_natToDeBruijnBits (t + 3) _ 0 (t - i + 3) (by omega), pow_zero, Nat.div_one,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

lemma l47Vertex_jOf_kOf {t p : ℕ} (hp : p ≤ t) (u : Fin (t + 3) → Bool) :
    l47Vertex t p (jOf t p u) (kOf t p u)
      = ((layerFin t p 0, u) : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) := by
  have hnum : natToDeBruijnBits (t + 3) (jOf t p u * 2 ^ (t - p + 3) + kOf t p u) = u := by
    rw [show jOf t p u * 2 ^ (t - p + 3) + kOf t p u = bitField u 0 (t + 3) from by
      rw [vertexNum_eq t p hp u]; ring]
    exact natToDeBruijnBits_bitField u
  show (layerFin t p 0, natToDeBruijnBits (t + 3) (jOf t p u * 2 ^ (t - p + 3) + kOf t p u)) = _
  rw [hnum]

lemma l47Vertex_root (t n : ℕ) :
    l47Vertex t 0 0 n
      = ((layerFin t 0 0, natToDeBruijnBits (t + 3) n) : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) := by
  show (layerFin t 0 0, natToDeBruijnBits (t + 3) (0 * 2 ^ (t - 0 + 3) + n)) = _
  rw [Nat.zero_mul, Nat.zero_add]

lemma deBruijnVertexOfIndex_eq (t n : ℕ) :
    deBruijnVertexOfIndex t n
      = ((layerFin t 0 0, natToDeBruijnBits (t + 3) n) : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) := by
  show ((⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)), natToDeBruijnBits (t + 3) n) = _
  have : (⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) = layerFin t 0 0 :=
    Fin.ext (by show 0 = layerNum t 0 0 % (t + 3) ^ 2; unfold layerNum; simp)
  rw [this]

lemma jOf_mixBits (t p : ℕ) (w : Fin (t + 3) → Bool) (x : ℕ) :
    jOf t p (mixBits w (t - p) 3 x) = jOf t p w :=
  bitField_mixBits_of_outside w (t - p) 3 x (t - p + 3) p (Or.inr (by omega))

lemma kOf_mixBits (t p : ℕ) (w : Fin (t + 3) → Bool) (x : ℕ) (hx : x < 8) :
    kOf t p (mixBits w (t - p) 3 x) = bitField w 0 (t - p) + 2 ^ (t - p) * x := by
  show bitField (mixBits w (t - p) 3 x) 0 (t - p + 3) = _
  rw [bitField_split, bitField_mixBits_of_outside w (t - p) 3 x 0 (t - p) (Or.inl (by omega)),
    show (0 : ℕ) + (t - p) = t - p from by omega,
    bitField_mixBits_window w (t - p) 3 x (by omega),
    show x % 2 ^ 3 = x from Nat.mod_eq_of_lt (by norm_num; omega)]

/-! ### The arrival checks, at a vertex -/

lemma vTypeOf_arrival_layerFin {t i : ℕ} (hi : i < t + 3) (w : Fin (t + 3) → Bool) :
    (vTypeOf t ((layerFin t i 0, w) : DeBruijnVertex (t + 3) ((t + 3) ^ 2))).arrival
      = arrivalOf t i 0 w := by
  show arrivalOf t ((layerFin t i 0).val / (t + 3)) ((layerFin t i 0).val % (t + 3)) w = _
  rw [layerFin_val hi (by omega), layerNum_div (by omega), layerNum_mod (by omega)]

lemma l47_arrivalCheck_at (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t + 3) (w : Fin (t + 3) → Bool) :
    arrivalCheck Mach (arrivalOf t i 0 w) (C (layerFin t i 0, w)) := by
  have h := (constraintBool_eq_false_iff _).mp (hsat ((layerFin t i 0, w)))
  rw [← vTypeOf_arrival_layerFin hi w]
  exact h.2.1

lemma arrivalOf_root (t : ℕ) (w : Fin (t + 3) → Bool) :
    arrivalOf t 0 0 w = ArrivalKind.root (rootPos t w) := by
  unfold arrivalOf; rw [ite_eq_right (by simp), ite_eq_left rfl]

lemma arrivalOf_node {t i : ℕ} (hi1 : i ≠ 0) (hit : i ≤ t) (w : Fin (t + 3) → Bool) :
    arrivalOf t i 0 w = ArrivalKind.node (decide (bitAt w (t - i + 3) = 1))
      ⟨bitField w (t - i + 1) 2, bitField_lt _ _ _⟩ := by
  unfold arrivalOf; rw [ite_eq_right (by simp), ite_eq_right hi1, ite_eq_left hit]

lemma arrivalOf_leaf (t : ℕ) (w : Fin (t + 3) → Bool) :
    arrivalOf t (t + 1) 0 w = ArrivalKind.leaf := by
  unfold arrivalOf; rw [ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- The eight values arriving at a layer-`(p+1,0)` vertex, as own-values of layer-`(p,0)`
vertices — the propagation law read at the end of a segment. -/
lemma l47_arrival_tuple (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {p : ℕ} (hp : p ≤ t) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    (C (layerFin t (p + 1) 0, w)).2.1 x = (C (layerFin t p 0, mixBits w (t - p) 3 x.val)).1 := by
  have h := l47_transport_propagation Mach hsat hp (t + 3) (le_refl _) w x
  rw [show decide (t + 3 = 0) = false from by simp,
    stageOf_of_gt (t := t) (i := p) (s := t + 3) (by omega)] at h
  rw [← layerFin_last t p]
  exact h

lemma l47_arrival_tuple_vertex (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {p : ℕ} (hp : p ≤ t) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    (C (layerFin t (p + 1) 0, w)).2.1 x
      = (C (l47Vertex t p (jOf t p w) (bitField w 0 (t - p) + 2 ^ (t - p) * x.val))).1 := by
  rw [l47_arrival_tuple Mach hsat hp w x, ← l47Vertex_jOf_kOf hp (mixBits w (t - p) 3 x.val),
    jOf_mixBits, kOf_mixBits t p w x.val x.isLt]

/-! ### `ℍ` does not depend on the cell index

Lemma 4.6's `ℍ_i` depends only on `j`, while a coloring supplies an `ℍ_i(j,k)`; the two
mechanisms enforcing agreement across `k` are the `low` layers' successor comparison (bits below
the block bits) and the arrival layer's eight-fold agreement check (the three block bits). -/

lemma H_flip_invariant (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i ≤ t) (q : Fin (t + 3)) (hq : (q : ℕ) < t - i) (w : Fin (t + 3) → Bool) :
    ((C (layerFin t i 0, flipBit w q)).1).2 = ((C (layerFin t i 0, w)).1).2 := by
  have hstep := l47_transportCheck_at Mach hsat hi q.isLt w
  unfold transportOf at hstep
  rw [dite_eq_left hq, show (⟨(q : ℕ), q.isLt⟩ : Fin (t + 3)) = q from Fin.ext rfl] at hstep
  have h2 := hstep.2
  have hL := l47_transport_propagation Mach hsat hi ((q : ℕ) + 1) (by omega) (flipBit w q) 0
  have hR := l47_transport_propagation Mach hsat hi (q : ℕ) (by omega) w 0
  rw [show decide ((q : ℕ) + 1 = 0) = false from by simp,
    stageOf_of_lt (t := t) (i := i) (s := (q : ℕ) + 1) (by omega), mixBits_zero] at hL
  rw [stageOf_of_lt (t := t) (i := i) (s := (q : ℕ)) (by omega), mixBits_zero] at hR
  rw [← hL, ← hR]
  exact h2

lemma H_block_invariant (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    ((C (layerFin t i 0, mixBits w (t - i) 3 x.val)).1).2
      = ((C (layerFin t i 0, mixBits w (t - i) 3 0)).1).2 := by
  have harr := l47_arrivalCheck_at Mach hsat (show i + 1 < t + 3 by omega) w
  rw [arrivalOf_node (by omega) (by omega) w] at harr
  have h1 := harr.1 x
  rw [l47_arrival_tuple Mach hsat (le_of_lt hi) w x,
    l47_arrival_tuple Mach hsat (le_of_lt hi) w 0] at h1
  exact h1

lemma H_low_invariant (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i ≤ t) :
    ∀ m, m ≤ t - i → ∀ u u' : Fin (t + 3) → Bool,
      (∀ q : Fin (t + 3), m ≤ (q : ℕ) → u q = u' q) →
      ((C (layerFin t i 0, u)).1).2 = ((C (layerFin t i 0, u')).1).2 := by
  intro m
  induction m with
  | zero =>
    intro _ u u' hag
    rw [show u = u' from funext fun q => hag q (by omega)]
  | succ m ih =>
    intro hm u u' hag
    have hmk : m < t + 3 := by omega
    by_cases hb : u ⟨m, hmk⟩ = u' ⟨m, hmk⟩
    · refine ih (by omega) u u' (fun q hq => ?_)
      rcases Nat.lt_or_ge (q : ℕ) (m + 1) with h | h
      · rw [show q = ⟨m, hmk⟩ from Fin.ext (show (q : ℕ) = m from by omega)]
        exact hb
      · exact hag q h
    · have hflip : ∀ q : Fin (t + 3), m ≤ (q : ℕ) → flipBit u ⟨m, hmk⟩ q = u' q := by
        intro q hq
        rcases Nat.lt_or_ge (q : ℕ) (m + 1) with h | h
        · rw [show q = ⟨m, hmk⟩ from Fin.ext (show (q : ℕ) = m from by omega),
            show flipBit u ⟨m, hmk⟩ ⟨m, hmk⟩ = !(u ⟨m, hmk⟩) from Function.update_self _ _ _]
          cases hu : u ⟨m, hmk⟩ <;> cases hu' : u' ⟨m, hmk⟩ <;> simp_all
        · have hne : q ≠ ⟨m, hmk⟩ := by
            intro hc
            have := congrArg Fin.val hc
            simp only at this
            omega
          rw [show flipBit u ⟨m, hmk⟩ q = u q from Function.update_of_ne hne _ _]
          exact hag q h
      rw [← ih (by omega) (flipBit u ⟨m, hmk⟩) u' hflip,
        H_flip_invariant Mach hsat hi ⟨m, hmk⟩ (by simp; omega) u]

lemma H_eq_of_high_agree (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t) (u u' : Fin (t + 3) → Bool)
    (hag : ∀ q : Fin (t + 3), t - i + 3 ≤ (q : ℕ) → u q = u' q) :
    ((C (layerFin t i 0, u)).1).2 = ((C (layerFin t i 0, u')).1).2 := by
  have hb : ∀ v : Fin (t + 3) → Bool,
      ((C (layerFin t i 0, v)).1).2 = ((C (layerFin t i 0, mixBits v (t - i) 3 0)).1).2 := by
    intro v
    have hx : bitField v (t - i) 3 < 8 := by have := bitField_lt v (t - i) 3; omega
    have h := H_block_invariant Mach hsat hi v ⟨bitField v (t - i) 3, hx⟩
    rwa [show mixBits v (t - i) 3 ((⟨bitField v (t - i) 3, hx⟩ : Fin 8) : ℕ) = v from
      mixBits_self v (t - i) 3] at h
  rw [hb u, hb u']
  refine H_low_invariant Mach hsat (le_of_lt hi) (t - i) (le_refl _) _ _ (fun q hq => ?_)
  by_cases hqq : (q : ℕ) < t - i + 3
  · rw [mixBits_apply_inside u (t - i) 3 0 q (by omega) (by omega),
      mixBits_apply_inside u' (t - i) 3 0 q (by omega) (by omega)]
  · rw [mixBits_apply_outside u (t - i) 3 0 q (by omega),
      mixBits_apply_outside u' (t - i) 3 0 q (by omega)]
    exact hag q (by omega)

lemma extractH_eq (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t) {j m : ℕ} (hm : m < 2 ^ (t - i + 3)) :
    ((C (l47Vertex t i j m)).1).2 = extractH t C i j := by
  show ((C (layerFin t i 0, natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + m))).1).2
    = ((C (layerFin t i 0, natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + 0))).1).2
  refine H_eq_of_high_agree Mach hsat hi _ _ (fun q hq => ?_)
  have hd1 : (j * 2 ^ (t - i + 3) + m) / 2 ^ (t - i + 3) = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hm]
    omega
  have hd2 : (j * 2 ^ (t - i + 3) + 0) / 2 ^ (t - i + 3) = j := by
    rw [Nat.add_zero, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have e1 := Nat.testBit_div_two_pow (n := t - i + 3) (j * 2 ^ (t - i + 3) + m)
    ((q : ℕ) - (t - i + 3))
  have e2 := Nat.testBit_div_two_pow (n := t - i + 3) (j * 2 ^ (t - i + 3) + 0)
    ((q : ℕ) - (t - i + 3))
  rw [hd1, show (q : ℕ) - (t - i + 3) + (t - i + 3) = (q : ℕ) from by omega] at e1
  rw [hd2, show (q : ℕ) - (t - i + 3) + (t - i + 3) = (q : ℕ) from by omega] at e2
  show Nat.testBit (j * 2 ^ (t - i + 3) + m) (q : ℕ)
    = Nat.testBit (j * 2 ^ (t - i + 3) + 0) (q : ℕ)
  rw [← e1, ← e2]

/-! ### The bit fields of a layer-`(i+1,0)` vertex named by `(j,k)` -/

/-- The name of the layer-`(i+1,0)` vertex numbered `(jv, kv)`. -/
def nodeBits (t i jv kv : ℕ) : Fin (t + 3) → Bool :=
  natToDeBruijnBits (t + 3) (jv * 2 ^ (t - i + 2) + kv)

lemma l47Vertex_node {t i : ℕ} (hi : i < t) (jv kv : ℕ) :
    l47Vertex t (i + 1) jv kv
      = ((layerFin t (i + 1) 0, nodeBits t i jv kv)
        : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) := by
  show (layerFin t (i + 1) 0,
    natToDeBruijnBits (t + 3) (jv * 2 ^ (t - (i + 1) + 3) + kv)) = _
  rw [show t - (i + 1) + 3 = t - i + 2 from by omega]
  rfl

/-- The four bit fields of a layer-`(i+1,0)` vertex named by `(jv, kv)`: its parent's tree index
`⌊jv/2⌋`, the low `t-i` bits of `kv`, the selector `τ = jv mod 2` between `ψ_0` and `ψ_1`, and the
block index `c = ⌊kv/2^{t-i}⌋`. -/
lemma node_fields {t i : ℕ} (hi : i < t) {jv kv : ℕ} (hkv : kv < 2 ^ (t - i + 2))
    (hjv : jv < 2 ^ (i + 1)) :
    jOf t i (nodeBits t i jv kv) = jv / 2 ∧
      bitField (nodeBits t i jv kv) 0 (t - i) = kv % 2 ^ (t - i) ∧
      bitAt (nodeBits t i jv kv) (t - i + 2) = jv % 2 ∧
      bitField (nodeBits t i jv kv) (t - i) 2 = kv / 2 ^ (t - i) := by
  have hrw : jv * 2 ^ (t - i + 2) + kv = kv + 2 ^ (t - i) * (jv * 4) := by
    rw [pow_add]; ring
  have hdiv : (jv * 2 ^ (t - i + 2) + kv) / 2 ^ (t - i + 2) = jv := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hkv]
    omega
  have hpow : (2 : ℕ) ^ (t - i + 3) = 2 ^ (t - i + 2) * 2 := by
    rw [show t - i + 3 = (t - i + 2) + 1 from by omega, pow_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show bitField (natToDeBruijnBits (t + 3) (jv * 2 ^ (t - i + 2) + kv)) (t - i + 3) i = jv / 2
    have hj2 : jv / 2 < 2 ^ i := by
      refine Nat.div_lt_of_lt_mul ?_
      have : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
      omega
    rw [bitField_natToDeBruijnBits (t + 3) _ (t - i + 3) i (by omega), hpow,
      ← Nat.div_div_eq_div_mul, hdiv, Nat.mod_eq_of_lt hj2]
  · show bitField (natToDeBruijnBits (t + 3) (jv * 2 ^ (t - i + 2) + kv)) 0 (t - i)
      = kv % 2 ^ (t - i)
    rw [bitField_natToDeBruijnBits (t + 3) _ 0 (t - i) (by omega), pow_zero, Nat.div_one, hrw,
      Nat.add_mul_mod_self_left]
  · rw [bitAt_of_lt _ (show t - i + 2 < t + 3 by omega)]
    show (if Nat.testBit (jv * 2 ^ (t - i + 2) + kv) (t - i + 2) then 1 else 0) = jv % 2
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    rcases Nat.mod_two_eq_zero_or_one jv with h0 | h0 <;> rw [h0] <;> simp
  · show bitField (natToDeBruijnBits (t + 3) (jv * 2 ^ (t - i + 2) + kv)) (t - i) 2
      = kv / 2 ^ (t - i)
    have hlt4 : kv / 2 ^ (t - i) < 4 := by
      refine Nat.div_lt_of_lt_mul ?_
      have h4 : (2 : ℕ) ^ (t - i + 2) = 2 ^ (t - i) * 4 := by rw [pow_add]; ring
      omega
    rw [bitField_natToDeBruijnBits (t + 3) _ (t - i) 2 (by omega), hrw,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), show (2 : ℕ) ^ 2 = 4 from by norm_num,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt4]

/-! ### Items 3–7 -/

lemma extract_item7 (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C) :
    CSPLeaves (psi3 Mach.M) t (extractT t C) := by
  intro j hj
  set w := natToDeBruijnBits (t + 3) (j * 2 ^ 3) with hwdef
  have harr := l47_arrivalCheck_at Mach hsat (show t + 1 < t + 3 by omega) w
  rw [arrivalOf_leaf t w] at harr
  have hj3 : jOf t t w = j := by
    show bitField w (t - t + 3) t = j
    rw [Nat.sub_self, Nat.zero_add,
      bitField_natToDeBruijnBits (t + 3) _ 3 t (by omega),
      Nat.mul_div_cancel _ (Nat.two_pow_pos 3), Nat.mod_eq_of_lt hj]
  have hval : ∀ x : Fin 8,
      ((C (layerFin t (t + 1) 0, w)).2.1 x).1 = extractT t C t j x.val := by
    intro x
    rw [l47_arrival_tuple_vertex Mach hsat (le_refl t) w x, hj3, Nat.sub_self]
    show (C (l47Vertex t t j (bitField w 0 0 + 2 ^ 0 * x.val))).1.1 = _
    rw [bitField_zero, pow_zero, Nat.zero_add, Nat.one_mul]
    rfl
  rw [show (fun k : Fin 8 => extractT t C t j (k : ℕ))
      = (fun x : Fin 8 => ((C (layerFin t (t + 1) 0, w)).2.1 x).1) from
    funext fun x => (hval x).symm]
  exact harr

lemma extract_item56 (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t) {jv kv : ℕ} (hjv : jv < 2 ^ (i + 1)) (hkv : kv < 2 ^ (t - i + 2)) :
    (∀ x : Fin 8, ((C (layerFin t (i + 1) 0, nodeBits t i jv kv)).2.1 x).1
        = extractT t C i (jv / 2) (kv % 2 ^ (t - i) + 2 ^ (t - i) * (x : ℕ))) ∧
      ((C (layerFin t (i + 1) 0, nodeBits t i jv kv)).2.1 0).2 = extractH t C i (jv / 2) := by
  set w := nodeBits t i jv kv with hwdef
  obtain ⟨hjf, hkf, -, -⟩ := node_fields hi hkv hjv
  have hbound : ∀ x : Fin 8,
      kv % 2 ^ (t - i) + 2 ^ (t - i) * (x : ℕ) < 2 ^ (t - i + 3) := by
    intro x
    have h1 : kv % 2 ^ (t - i) < 2 ^ (t - i) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : (x : ℕ) ≤ 7 := by have := x.isLt; omega
    have h3 : 2 ^ (t - i) * (x : ℕ) ≤ 2 ^ (t - i) * 7 := by gcongr
    have h4 : (2 : ℕ) ^ (t - i + 3) = 2 ^ (t - i) * 8 := by rw [pow_add]; ring
    omega
  constructor
  · intro x
    rw [l47_arrival_tuple_vertex Mach hsat (le_of_lt hi) w x, hjf, hkf]
    rfl
  · rw [l47_arrival_tuple_vertex Mach hsat (le_of_lt hi) w 0, hjf, hkf]
    exact extractH_eq Mach hsat hi (hbound 0)

lemma arrivalOf_node_succ {t i : ℕ} (hit : i < t) (w : Fin (t + 3) → Bool) :
    arrivalOf t (i + 1) 0 w = ArrivalKind.node (decide (bitAt w (t - i + 2) = 1))
      ⟨bitField w (t - i) 2, bitField_lt _ _ _⟩ := by
  unfold arrivalOf
  rw [ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  · rw [show t - (i + 1) + 3 = t - i + 2 from by omega]
  · refine Fin.ext ?_
    show bitField w (t - (i + 1) + 1) 2 = bitField w (t - i) 2
    rw [show t - (i + 1) + 1 = t - i from by omega]

/-- **Item 5** of Lemma 4.6, read off the `ψ_0`/`ψ_1` clause of the arrival check at layer
`(i+1,0)`. -/
lemma extract_item5 (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C) :
    CSPRecursive psi0 psi1 t (extractT t C) (extractH t C) := by
  intro i hi j hj k hk
  have hpow2 : (2 : ℕ) ^ (t - i + 2) = 4 * 2 ^ (t - i) := by rw [pow_add]; ring
  have hk2 : k < 2 ^ (t - i + 2) := by omega
  have hpowi : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
  have main : ∀ jv : ℕ, jv < 2 ^ (i + 1) → jv / 2 = j → ∀ cc : Fin 4,
      (cc : ℕ) = k / 2 ^ (t - i) →
      (∀ h : Fin 5, ((C (layerFin t (i + 1) 0, nodeBits t i jv k)).2.1 (blockIdx cc h)).1
          = extractT t C i j (k + (h : ℕ) * 2 ^ (t - i))) ∧
        ((C (layerFin t (i + 1) 0, nodeBits t i jv k)).2.1 0).2 = extractH t C i j ∧
        (C (layerFin t (i + 1) 0, nodeBits t i jv k)).1.1 = extractT t C (i + 1) jv k := by
    intro jv hjv hjj cc hcc
    obtain ⟨h56a, h56b⟩ := extract_item56 Mach hsat hi hjv hk2
    rw [hjj] at h56a h56b
    refine ⟨fun h => ?_, h56b, ?_⟩
    · rw [h56a (blockIdx cc h)]
      congr 1
      show k % 2 ^ (t - i) + 2 ^ (t - i) * ((cc : ℕ) + (h : ℕ)) = k + (h : ℕ) * 2 ^ (t - i)
      rw [hcc]
      have hmd : k % 2 ^ (t - i) + 2 ^ (t - i) * (k / 2 ^ (t - i)) = k :=
        Nat.mod_add_div k (2 ^ (t - i))
      calc k % 2 ^ (t - i) + 2 ^ (t - i) * (k / 2 ^ (t - i) + (h : ℕ))
          = (k % 2 ^ (t - i) + 2 ^ (t - i) * (k / 2 ^ (t - i))) + (h : ℕ) * 2 ^ (t - i) := by ring
        _ = k + (h : ℕ) * 2 ^ (t - i) := by rw [hmd]
    · show _ = (C (l47Vertex t (i + 1) jv k)).1.1
      rw [l47Vertex_node hi]
  constructor
  · -- `τ = 0`: the `ψ_0` clause
    have harr := l47_arrivalCheck_at Mach hsat (show i + 1 < t + 3 by omega)
      (nodeBits t i (2 * j) k)
    rw [arrivalOf_node_succ hi] at harr
    obtain ⟨-, -, hb, hc⟩ := node_fields hi hk2 (show 2 * j < 2 ^ (i + 1) by omega)
    rw [show decide (bitAt (nodeBits t i (2 * j) k) (t - i + 2) = 1) = false from by
      rw [hb]; simp [Nat.mul_mod_right]] at harr
    obtain ⟨m1, m2, m3⟩ := main (2 * j) (by omega) (by omega)
      ⟨bitField (nodeBits t i (2 * j) k) (t - i) 2, bitField_lt _ _ _⟩ hc
    have hps := harr.2.1
    rw [show (fun h : Fin 5 => ((C (layerFin t (i + 1) 0, nodeBits t i (2 * j) k)).2.1
        (blockIdx ⟨bitField (nodeBits t i (2 * j) k) (t - i) 2, bitField_lt _ _ _⟩ h)).1)
        = (fun h : Fin 5 => extractT t C i j (k + (h : ℕ) * 2 ^ (t - i))) from funext m1,
      m2, m3] at hps
    exact hps
  · -- `τ = 1`: the `ψ_1` clause
    have harr := l47_arrivalCheck_at Mach hsat (show i + 1 < t + 3 by omega)
      (nodeBits t i (2 * j + 1) k)
    rw [arrivalOf_node_succ hi] at harr
    obtain ⟨-, -, hb, hc⟩ := node_fields hi hk2 (show 2 * j + 1 < 2 ^ (i + 1) by omega)
    rw [show decide (bitAt (nodeBits t i (2 * j + 1) k) (t - i + 2) = 1) = true from by
      rw [hb]; simp] at harr
    obtain ⟨m1, m2, m3⟩ := main (2 * j + 1) (by omega) (by omega)
      ⟨bitField (nodeBits t i (2 * j + 1) k) (t - i) 2, bitField_lt _ _ _⟩ hc
    have hps := harr.2.1
    rw [show (fun h : Fin 5 => ((C (layerFin t (i + 1) 0, nodeBits t i (2 * j + 1) k)).2.1
        (blockIdx ⟨bitField (nodeBits t i (2 * j + 1) k) (t - i) 2, bitField_lt _ _ _⟩ h)).1)
        = (fun h : Fin 5 => extractT t C i j (k + (h : ℕ) * 2 ^ (t - i))) from funext m1,
      m2, m3] at hps
    exact hps

/-- **Item 6** of Lemma 4.6, read off the `ψ_2` clause of the arrival check at layer `(i+1,0)`. -/
lemma extract_item6 (Mach : BHMachine Q) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C) :
    CSPUnchanged psi2 t (extractT t C) (extractH t C) := by
  intro i hi j hj k hk
  have hpos : 0 < 2 ^ (t - i) := Nat.two_pow_pos _
  have hpow2 : (2 : ℕ) ^ (t - i + 2) = 4 * 2 ^ (t - i) := by rw [pow_add]; ring
  have hpowi : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
  have hmod : k % 2 ^ (t - i) < 2 ^ (t - i) := Nat.mod_lt _ hpos
  have hkv2 : k % 2 ^ (t - i) < 2 ^ (t - i + 2) := by omega
  have hjv : 2 * j < 2 ^ (i + 1) := by omega
  have hx8 : k / 2 ^ (t - i) < 8 := by
    refine Nat.div_lt_of_lt_mul ?_
    have h8 : (2 : ℕ) ^ (t - i) * 8 = 8 * 2 ^ (t - i) := by ring
    omega
  have harr := l47_arrivalCheck_at Mach hsat (show i + 1 < t + 3 by omega)
    (nodeBits t i (2 * j) (k % 2 ^ (t - i)))
  rw [arrivalOf_node_succ hi] at harr
  obtain ⟨h56a, h56b⟩ := extract_item56 Mach hsat hi hjv hkv2
  rw [show (2 * j) / 2 = j from by omega] at h56a h56b
  have h3 := harr.2.2 ⟨k / 2 ^ (t - i), hx8⟩
  rw [h56a ⟨k / 2 ^ (t - i), hx8⟩, h56b] at h3
  rw [show k % 2 ^ (t - i) % 2 ^ (t - i) + 2 ^ (t - i) * ((⟨k / 2 ^ (t - i), hx8⟩ : Fin 8) : ℕ) = k
      from by
    rw [Nat.mod_eq_of_lt hmod]
    exact Nat.mod_add_div k (2 ^ (t - i))] at h3
  exact h3

/-- **Items 3 and 4** of Lemma 4.6, read off the root arrival check at layer `(0,0)` together with
the consistency conditions on the input region. -/
lemma extract_item34 (Mach : BHMachine Q) [Fintype Q] {t K : ℕ} {y : Fin K → Bool}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q}
    (hsat : (l47Coloring Mach).SatisfiesColoringConstraints t C)
    (hcons : ∀ i : Fin K,
      L47Extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + (i : ℕ)))) = some (y i))
    (hblank : ∀ m : ℕ, K ≤ m → 2 * 2 ^ t + 1 + m < 8 * 2 ^ t →
      L47Extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none) :
    CSPInitial K y Mach.qStart t (extractT t C) ∧ CSPAccepting Mach.qAccept t (extractT t C) := by
  have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
  have h2t : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
  have hpos : (0 : ℕ) < 2 ^ t := Nat.two_pow_pos t
  -- The root arrival check, at the layer-`(0,0)` vertex numbered `n`.
  have root : ∀ n : ℕ, n < 8 * 2 ^ t →
      arrivalCheck Mach (ArrivalKind.root (rootPos t (natToDeBruijnBits (t + 3) n)))
        (C (l47Vertex t 0 0 n)) ∧
      bitField (natToDeBruijnBits (t + 3) n) 0 (t + 3) = n := by
    intro n hn
    refine ⟨?_, bitField_natToDeBruijnBits_full (t + 3) n (by omega)⟩
    have h := l47_arrivalCheck_at Mach hsat (show 0 < t + 3 by omega)
      (natToDeBruijnBits (t + 3) n)
    rw [arrivalOf_root] at h
    rwa [l47Vertex_root t n]
  have hI : ∀ n : ℕ, ∀ hn : n < 8 * 2 ^ t,
      (extractT t C 0 0 n).I = initialConfig K y Mach.qStart t ⟨n, hn⟩ := by
    intro n hn
    obtain ⟨harr, hbf⟩ := root n hn
    show (C (l47Vertex t 0 0 n)).1.1.I = _
    by_cases hp1 : n < 2 ^ (t + 1)
    · rw [show rootPos t (natToDeBruijnBits (t + 3) n) = 0 from by
        unfold rootPos; rw [hbf, ite_eq_left hp1]] at harr
      have : (C (l47Vertex t 0 0 n)).1.1.I = (none, none) := harr
      rw [this]
      show _ = (if 2 * 2 ^ t < n then _ else none, if n = 2 * 2 ^ t then _ else none)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hp2 : n = 2 ^ (t + 1)
    · rw [show rootPos t (natToDeBruijnBits (t + 3) n) = 1 from by
        unfold rootPos; rw [hbf, ite_eq_right hp1, ite_eq_left hp2]] at harr
      have : (C (l47Vertex t 0 0 n)).1.1.I = (none, some Mach.qStart) := harr.1
      rw [this]
      show _ = (if 2 * 2 ^ t < n then _ else none, if n = 2 * 2 ^ t then _ else none)
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [show rootPos t (natToDeBruijnBits (t + 3) n) = 2 from by
        unfold rootPos; rw [hbf, ite_eq_right hp1, ite_eq_right hp2]] at harr
      have hsnd : (C (l47Vertex t 0 0 n)).1.1.I.2 = none := harr
      have hidx : n = 2 * 2 ^ t + 1 + (n - 2 * 2 ^ t - 1) := by omega
      have hext : L47Extract (C (deBruijnVertexOfIndex t n)) = (C (l47Vertex t 0 0 n)).1.1.I.1 := by
        show (if ((C (deBruijnVertexOfIndex t n)).1.1.I.2).isNone then
          (C (deBruijnVertexOfIndex t n)).1.1.I.1 else none) = _
        rw [deBruijnVertexOfIndex_eq, ← l47Vertex_root t n, hsnd]
        rfl
      have hfst : (C (l47Vertex t 0 0 n)).1.1.I.1
          = inputSymbol K y (n - 2 * 2 ^ t - 1) := by
        by_cases hm : n - 2 * 2 ^ t - 1 < K
        · have := hcons ⟨n - 2 * 2 ^ t - 1, hm⟩
          rw [← hidx, hext] at this
          rw [this]
          unfold inputSymbol
          rw [dite_eq_left hm]
        · have := hblank (n - 2 * 2 ^ t - 1) (by omega) (by omega)
          rw [← hidx, hext] at this
          rw [this]
          unfold inputSymbol
          rw [dite_eq_right hm]
      show _ = (if 2 * 2 ^ t < n then inputSymbol K y (n - 2 * 2 ^ t - 1) else none,
        if n = 2 * 2 ^ t then _ else none)
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      exact Prod.ext hfst hsnd
  refine ⟨fun k => hI k.val k.isLt, ?_⟩
  -- Item 4
  obtain ⟨harr, hbf⟩ := root (2 * 2 ^ t) (by omega)
  rw [show rootPos t (natToDeBruijnBits (t + 3) (2 * 2 ^ t)) = 1 from by
    unfold rootPos; rw [hbf, ite_eq_right (by omega), ite_eq_left (by omega)]] at harr
  exact harr.2

/-! ### A defect in Definition 4.3's consistency condition, and its repair

Item 3 of Lemma 4.6 pins `𝕋_0(0,·)_I` to `initialConfig K y q_start t`, which is **blank at every
cell beyond `2·2^t + K`**. Definition 4.3's `ConsistentWithInput` constrains only the *first* `K`
input cells, and neither `f_color` nor `f_v-type` is given `K`. Consequently
`P.Accepts t K y` is *monotone decreasing* in the input length — a coloring witnessing
`P.Accepts t K' y'` for an extension `y'` of `y` witnesses `P.Accepts t K y` too, since it
satisfies strictly fewer consistency constraints — whereas bounded halting is not.

Concretely: let `M` accept iff the cell immediately to the right of its starting head position
holds the bit `1`, and take `K = 0` (so `K < 2^t` holds). Then `M` does *not* accept the empty
input, since that cell is blank in `initialConfig 0 y q_start t`; yet `𝒢_t` does have a satisfying
coloring that is (vacuously) consistent with the empty `y`, namely the one this file's forward
direction builds from the input `y' = (1)`. So **the reverse implication of Lemma 4.7 is false as
literally stated**, for any choice of the five parameters whatsoever — in particular no choice of
`f_extract` repairs it, contrary to the paper's proof sketch.

The repair is to add to Definition 4.3's condition (2) the missing clause saying where the input
*ends*: the input region beyond `y` extracts to `⊥`. `L47ConsistentWithInput` is condition (2)
plus that clause and `L47Accepts` the corresponding decision problem; Lemma 4.7 is proved below in
exactly that corrected form, in both directions. The paper's own routing intent is still realized
by the construction: the blank-propagation channel forces the input region to be a block of bits
followed by blanks, so the added clause only pins *where* the blanks begin. -/

/-- Definition 4.3's condition (2) together with the clause it omits: the input region beyond `y`
extracts to `⊥`. See the section docstring for why the omitted clause is necessary. -/
def L47ConsistentWithInput (t K : ℕ) (y : Fin K → Bool)
    (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q) : Prop :=
  (∀ i : Fin K, L47Extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + (i : ℕ)))) = some (y i)) ∧
    ∀ m : ℕ, K ≤ m → 2 * 2 ^ t + 1 + m < 8 * 2 ^ t →
      L47Extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none

/-- Definition 4.3's decision problem with the corrected consistency condition. -/
def L47Accepts (Mach : BHMachine Q) [Fintype Q] (t K : ℕ) (y : Fin K → Bool) : Prop :=
  ∃ C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → L47Color Q,
    (l47Coloring Mach).SatisfiesColoringConstraints t C ∧ L47ConsistentWithInput t K y C

/-- The corrected problem implies Definition 4.3's literal one. -/
lemma l47Accepts_to_accepts {Mach : BHMachine Q} [Fintype Q] {t K : ℕ} {y : Fin K → Bool}
    (h : L47Accepts Mach t K y) : (l47Coloring Mach).Accepts t K y := by
  obtain ⟨C, hsat, hcons, -⟩ := h
  exact ⟨C, hsat, hcons⟩

/-- **Lemma 4.7, reverse direction** (corrected): a coloring satisfying the coloring constraints
and consistent with `y` in the corrected sense yields a satisfying assignment of the CSP of
Lemma 4.6, namely `extractT`/`extractH`. -/
theorem l47Accepts_to_cspSatisfies (Mach : BHMachine Q) [Fintype Q] (t K : ℕ) (y : Fin K → Bool)
    (h : L47Accepts Mach t K y) :
    ∃ (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5),
      CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ := by
  obtain ⟨C, hsat, hcons, hblank⟩ := h
  obtain ⟨h3, h4⟩ := extract_item34 Mach hsat hcons hblank
  exact ⟨extractT t C, extractH t C, h3, h4, extract_item5 Mach hsat, extract_item6 Mach hsat,
    extract_item7 Mach hsat⟩

/-- **Lemma 4.7, forward direction** (corrected): the coloring built from a satisfying assignment
is consistent with `y` in the corrected sense as well — Item 3 makes the input region a block of
bits followed by blanks. -/
theorem cspSatisfies_to_l47AcceptsStrict (Mach : BHMachine Q) [Fintype Q] (t K : ℕ)
    (y : Fin K → Bool) (hK : K < 2 ^ t) (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q)
    (ℍ : ℕ → ℕ → Fin 5 × Fin 5)
    (h : CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ) :
    L47Accepts Mach t K y := by
  refine ⟨fwdColoring 𝕋 ℍ t, fwd_satisfiesColoringConstraints 𝕋 ℍ Mach t K y h,
    fwd_consistentWithInput 𝕋 ℍ Mach t K y hK h.1, ?_⟩
  intro m hm hbound
  have hmpow : 2 * 2 ^ t + 1 + m < 2 ^ (t + 3) := by
    have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
    omega
  set w := natToDeBruijnBits (t + 3) (2 * 2 ^ t + 1 + m) with hwdef
  have hbf : bitField w 0 (t + 3) = 2 * 2 ^ t + 1 + m :=
    bitField_natToDeBruijnBits_full (t + 3) _ hmpow
  have hown : (fwdColoring 𝕋 ℍ t (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))).1.1
      = 𝕋 0 0 (2 * 2 ^ t + 1 + m) := by
    show (ownVal 𝕋 ℍ t (0 / (t + 3)) w).1 = _
    rw [Nat.zero_div]
    show 𝕋 0 (jOf t 0 w) (kOf t 0 w) = _
    rw [show jOf t 0 w = 0 from rfl, show kOf t 0 w = bitField w 0 (t + 3) from rfl, hbf]
  have hI := h.1 ⟨2 * 2 ^ t + 1 + m, hbound⟩
  have hIval : (𝕋 0 0 (2 * 2 ^ t + 1 + m)).I = (none, none) := by
    rw [hI]
    show (if 2 * 2 ^ t < 2 * 2 ^ t + 1 + m then
        inputSymbol K y (2 * 2 ^ t + 1 + m - 2 * 2 ^ t - 1) else none,
      if 2 * 2 ^ t + 1 + m = 2 * 2 ^ t then some Mach.qStart else none) = _
    rw [ite_eq_left (by omega), ite_eq_right (by omega),
      show 2 * 2 ^ t + 1 + m - 2 * 2 ^ t - 1 = m from by omega]
    show (inputSymbol K y m, _) = _
    rw [show inputSymbol K y m = none from by unfold inputSymbol; rw [dite_eq_right (by omega)]]
  show L47Extract (fwdColoring 𝕋 ℍ t (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none
  unfold L47Extract
  rw [hown, hIval]
  rfl

end Reverse

/-! ## Lemma 4.7 -/

/-- **Lemma 4.7 (Reducing CSP to deBruijn Coloring)**, in the corrected form: the CSP of Lemma 4.6
for `(y,t)` is satisfiable **iff** `𝒢_t` admits a coloring satisfying `l47Coloring`'s constraints
and consistent with `y` in the sense of `L47ConsistentWithInput` (Definition 4.3's condition (2)
plus the clause pinning where the input ends — see the section docstring above for why that clause
cannot be dispensed with). -/
theorem lemma4_7 (Mach : BHMachine Q) [Fintype Q] (t K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t) :
    (∃ (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5),
        CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ) ↔ L47Accepts Mach t K y :=
  ⟨fun ⟨𝕋, ℍ, hcsp⟩ => cspSatisfies_to_l47AcceptsStrict Mach t K y hK 𝕋 ℍ hcsp,
    l47Accepts_to_cspSatisfies Mach t K y⟩

/-- **Lemma 4.7**, in the paper's "fixed parameters" phrasing: the five parameters
`𝒞, f_extract, 𝒱, f_color, f_v-type` are chosen once and for all — `l47Coloring M`, independent of
`t`, `K` and `y` — and the two problems then coincide instance by instance. -/
theorem lemma4_7_fixedParameters (Mach : BHMachine Q) [Fintype Q] :
    ∀ (t K : ℕ) (y : Fin K → Bool), K < 2 ^ t →
      ((∃ (𝕋 : ℕ → ℕ → ℕ → ConfigTriple TapeAlphabet Q) (ℍ : ℕ → ℕ → Fin 5 × Fin 5),
          CSPSatisfies psi0 psi1 psi2 (psi3 Mach.M) Mach K y t 𝕋 ℍ) ↔ L47Accepts Mach t K y) :=
  fun t K y hK => lemma4_7 Mach t K y hK

/-- **Lemmas 4.6 and 4.7 composed** — Theorem 4.4 for the concrete machine `M`: the bounded-halting
problem of `M` reduces, by the identity map on instances `(y,t)`, to the Generalized deBruijn Graph
Coloring problem for the fixed parameters `l47Coloring M` (with Definition 4.3's consistency
condition corrected as above). -/
theorem accepts_iff_l47Accepts (Mach : BHMachine Q) [Fintype Q] (t K : ℕ) (y : Fin K → Bool)
    (hK : K < 2 ^ t) : Mach.Accepts K y t ↔ L47Accepts Mach t K y :=
  (accepts_iff_cspSatisfies Mach t K y).trans (lemma4_7 Mach t K y hK)

/-- The half of the reduction that survives with Definition 4.3's *literal* consistency condition:
if `M` accepts, then `𝒢_t` has a coloring satisfying the constraints and consistent with `y`. (The
converse is false; see the section docstring on `L47ConsistentWithInput`.) -/
theorem accepts_to_deBruijnAccepts (Mach : BHMachine Q) [Fintype Q] (t K : ℕ) (y : Fin K → Bool)
    (hK : K < 2 ^ t) (h : Mach.Accepts K y t) : (l47Coloring Mach).Accepts t K y :=
  l47Accepts_to_accepts ((accepts_iff_l47Accepts Mach t K y hK).mp h)

/-! ## Theorem 4.4 (Universality of Generalized deBruijn Graph Coloring), corrected

`PCP.BGHSV05.Coloring.DeBruijnGraph` records, in a plain comment, Theorem 4.4 in the paper's own
words. That statement is not formalized: it is false as stated, for two independent reasons:

1. *Over-generality.* It quantifies over a completely arbitrary acceptance predicate
   `Accept : {K : ℕ} → (Fin K → Bool) → ℕ → Prop` and asserts a *fixed finite* coloring problem
   decides it. In the paper, where `f_v-type` is uniform `NC₁`, every coloring problem decides a
   fixed language in `NEXP`, so no single instance can match an arbitrary `Accept`. Theorem 4.4's
   content is about a concrete Turing machine, which is what `BHMachine` supplies
   (`boundedHalting_accepts` in `PCP.BGHSV05.Coloring.BoundedHalting` records that instantiating
   the abstract parameter at `BHMachine.Accepts` gives `BHMachine.Accepts` back).
2. *Erratum E6* (see `PCP/BGHSV05/ERRATA.md`). Even for a concrete machine, the conclusion is
   phrased against `GeneralizedDeBruijnGraphColoring.Accepts`, i.e. Definition 4.3's literal
   condition (2), which cannot say where the input ends; `P.Accepts t K y` is therefore monotone
   decreasing in the input length while bounded halting is not, so the `↔` is false. See the
   section docstring on `L47ConsistentWithInput` above for the explicit counterexample.

`exists_deBruijnColoringUniversal_corrected` below is Theorem 4.4 with exactly those two
corrections and nothing else (same existential shape, same argument order, same `K < 2^t`
side condition), proved from `accepts_iff_l47Accepts` (Lemmas 4.5 + 4.6 + 4.7 composed).
`exists_deBruijnColoringUniversal_forward` records the half of the paper's literal statement that
does survive.
-/

namespace GeneralizedDeBruijnGraphColoring

/-- Definition 4.3's condition (2), **corrected** as erratum E6 requires: consistency with `y`
*plus* the clause saying where the input ends (every later cell of the input region extracts to
`⊥`). Stated for an arbitrary coloring problem `P`, so that Theorem 4.4 can be phrased in the
paper's own existential form. -/
def ConsistentWithInput' (P : GeneralizedDeBruijnGraphColoring) (t K : ℕ) (y : Fin K → Bool)
    (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color) : Prop :=
  P.ConsistentWithInput t K y C ∧
    ∀ m : ℕ, K ≤ m → 2 * 2 ^ t + 1 + m < 8 * 2 ^ t →
      P.extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none

/-- **Definition 4.3**'s decision problem with condition (2) corrected (erratum E6). -/
def Accepts' (P : GeneralizedDeBruijnGraphColoring) (t K : ℕ) (y : Fin K → Bool) : Prop :=
  ∃ C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color,
    P.SatisfiesColoringConstraints t C ∧ P.ConsistentWithInput' t K y C

lemma Accepts'.toAccepts {P : GeneralizedDeBruijnGraphColoring} {t K : ℕ} {y : Fin K → Bool}
    (h : P.Accepts' t K y) : P.Accepts t K y := by
  obtain ⟨C, hsat, hcons, -⟩ := h
  exact ⟨C, hsat, hcons⟩

end GeneralizedDeBruijnGraphColoring

/-- `L47Accepts` *is* the corrected Definition 4.3 problem for the parameters `l47Coloring M`. -/
lemma l47Accepts_iff_accepts' (Mach : BHMachine Q) [Fintype Q] (t K : ℕ) (y : Fin K → Bool) :
    L47Accepts Mach t K y ↔ (l47Coloring Mach).Accepts' t K y := Iff.rfl

/-- **Theorem 4.4 (Universality of Generalized deBruijn Graph Coloring)**, corrected.

For every Turing machine `M` (a concrete `BHMachine`, replacing the paper's over-general abstract
`Accept` — see the section docstring), there exist finite parameters, given as a
`GeneralizedDeBruijnGraphColoring`, such that the bounded-halting problem for `M` reduces, **via
the identity mapping on `(y, t)`**, to the corresponding Generalized deBruijn Graph Coloring
problem: `M` accepts `y` within `2^t` steps iff `P` has a coloring of `𝒢_t` satisfying its
coloring constraints and consistent with `y` in the corrected sense of `ConsistentWithInput'`
(erratum E6).

Proved by composing Lemma 4.5 (`lemma4_5`), Lemma 4.6 (`lemma4_6`) and Lemma 4.7 (`lemma4_7`);
the witness is the explicit instance `l47Coloring M`. The paper's literal claim is false; see the
plain comment on Theorem 4.4 in `PCP.BGHSV05.Coloring.DeBruijnGraph`, and
`PCP/BGHSV05/ERRATA.md` entry E6. -/
theorem exists_deBruijnColoringUniversal_corrected (Mach : BHMachine Q) [Fintype Q] :
    ∃ P : GeneralizedDeBruijnGraphColoring,
      ∀ (K : ℕ) (y : Fin K → Bool) (t : ℕ), K < 2 ^ t →
        (BoundedHalting (fun {K} (y : Fin K → Bool) t => Mach.Accepts K y t) K y t ↔
          P.Accepts' t K y) :=
  ⟨l47Coloring Mach, fun K y t hK =>
    (accepts_iff_l47Accepts Mach t K y hK).trans (l47Accepts_iff_accepts' Mach t K y)⟩

/-- The half of the paper's *literal* Theorem 4.4 that survives erratum E6: bounded halting still
implies the existence of a satisfying coloring consistent with `y` in Definition 4.3's own sense.
(The converse is what E6 refutes.) -/
theorem exists_deBruijnColoringUniversal_forward (Mach : BHMachine Q) [Fintype Q] :
    ∃ P : GeneralizedDeBruijnGraphColoring,
      ∀ (K : ℕ) (y : Fin K → Bool) (t : ℕ), K < 2 ^ t →
        (BoundedHalting (fun {K} (y : Fin K → Bool) t => Mach.Accepts K y t) K y t →
          P.Accepts t K y) :=
  ⟨l47Coloring Mach, fun K y t hK h => accepts_to_deBruijnAccepts Mach t K y hK h⟩

end

end
end PCP.BGHSV05
