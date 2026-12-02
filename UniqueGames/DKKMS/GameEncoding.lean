import UniqueGames.DKKMS.Statements
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import UniqueGames.DKKMS.WirePair
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bit encodings for label-cover instances

## The encoding format

```
encode G = wirePair (unary nA) (wirePair (unary nB) (wirePair (unary sA) (wirePair (unary sB)
             (wirePair edgeBits constraintBits))))
```

`wirePair` is self-delimiting pairing (doubled bits, `01` separator).
`unary n = List.replicate n true`.  `edgeBits` is the `nA * nB`-bit incidence table of
`G.game.edges` and `constraintBits` the `(nA * nB) * (sA * sB)`-bit table of
`G.game.constraint`, both laid out along `finProdFinEquiv`.  The unary sizes cost nothing
asymptotically, since the constraint table already has `nA * nB * sA * sB` bits, and they make
the round-trip proof a length computation.
-/

namespace UniqueGames.DKKMS

/-! ## Encodings of instance types -/

/-- An encoding of an instance type as bit strings, with a decoder and a round-trip law.

This is data, not an assumption: `bundledGameEncoding` below constructs one for `BundledGame`.  It
lets a promise problem on an abstract type `S` be stated in a model whose inputs are
`List Bool`. -/
structure InstanceEncoding (S : Type*) where
  /-- the encoder -/
  encode : S → List Bool
  /-- the decoder -/
  decode? : List Bool → Option S
  /-- the round-trip law -/
  decode?_encode : ∀ s, decode? (encode s) = some s

namespace InstanceEncoding

variable {S : Type*}

/-- An encoder with a decoder is injective. -/
theorem encode_injective (E : InstanceEncoding S) : Function.Injective E.encode := by
  intro s₁ s₂ h
  have h₁ : E.decode? (E.encode s₁) = some s₁ := E.decode?_encode s₁
  rw [h, E.decode?_encode s₂] at h₁
  exact (Option.some_inj.1 h₁).symm

/-- The instance encoding as the injective bit representation used by CSLib complexity classes. -/
def embedding (E : InstanceEncoding S) : S ↪ List Bool :=
  ⟨E.encode, E.encode_injective⟩

/-- Decoding an encoded instance and taking the value back is the identity. -/
theorem getD_decode?_encode (E : InstanceEncoding S) (s d : S) :
    (E.decode? (E.encode s)).getD d = s := by
  rw [E.decode?_encode s]; rfl

open Classical in
/-- **An injective encoder is already an `InstanceEncoding`.**

The decoder sends `l` to `some s` if some `s` encodes to `l` (chosen classically) and to `none`
otherwise.  Injectivity makes the choice unambiguous, and hence makes the round-trip law hold.

So a new instance type needs only an injective bit layout, not a parser that re-establishes the
type's invariants. -/
noncomputable def ofInjective {S : Type*} (enc : S → List Bool)
    (hinj : Function.Injective enc) : InstanceEncoding S where
  encode := enc
  decode? := fun l => if h : ∃ s, enc s = l then some h.choose else none
  decode?_encode := by
    intro s
    have h : ∃ s', enc s' = enc s := ⟨s, rfl⟩
    simp only [h, ↓reduceDIte, Option.some_inj]
    exact hinj h.choose_spec

end InstanceEncoding

/-! ## Bit tables -/

/-- Read bit `i` of a bit string, `false` past the end. -/
def bitAt (l : List Bool) (i : ℕ) : Bool := l.getD i false

/-- Reading back a bit table built by `List.ofFn`. -/
@[simp] theorem bitAt_ofFn {N : ℕ} (f : Fin N → Bool) (i : Fin N) :
    bitAt (List.ofFn f) (i : ℕ) = f i := by
  simp [bitAt, List.getD]

/-- Unary encoding of a natural number: `n` copies of `true`. -/
def unary (n : ℕ) : List Bool := List.replicate n true

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := by
  simp [unary]

/-! ## Encoding a bundled game

The four sizes go in unary, then the edge incidence table, then the constraint table.  Both
tables are laid out along `finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)`, and every field is
separated by `wirePair`, which is self-delimiting.
-/

namespace BundledGame
open Games

/-- The `nA * nB`-bit incidence table of the edge set. -/
def edgeBits (G : BundledGame) : List Bool :=
  List.ofFn fun i : Fin (G.nA * G.nB) => decide (finProdFinEquiv.symm i ∈ G.game.edges)

/-- The `(nA * nB) * (sA * sB)`-bit table of the constraint map: bit
`finProdFinEquiv (finProdFinEquiv (a, b), finProdFinEquiv (α, β))` says whether the label pair
`(α, β)` satisfies the constraint at `(a, b)`. -/
def constraintBits (G : BundledGame) : List Bool :=
  List.ofFn fun i : Fin (G.nA * G.nB * (G.sA * G.sB)) =>
    decide (finProdFinEquiv.symm (finProdFinEquiv.symm i).2 ∈
      G.game.constraint (finProdFinEquiv.symm (finProdFinEquiv.symm i).1))

/-- The bit-string encoding of a bundled game. -/
def encode (G : BundledGame) : List Bool :=
  wirePair (unary G.nA) (wirePair (unary G.nB) (wirePair (unary G.sA) (wirePair (unary G.sB)
    (wirePair G.edgeBits G.constraintBits))))

open Turing.MultiTapeTM in
/-- Compile the shared game writer from unary dimensions and the two dense bit tables. -/
theorem encode_computableInPolyTime {α : Type} {enc : α ↪ List Bool} {game : α → BundledGame}
    (hnA : ComputableInPolyTime (fun a => (game a).nA) enc encUnary)
    (hnB : ComputableInPolyTime (fun a => (game a).nB) enc encUnary)
    (hsA : ComputableInPolyTime (fun a => (game a).sA) enc encUnary)
    (hsB : ComputableInPolyTime (fun a => (game a).sB) enc encUnary)
    (hedges : ComputableInPolyTime (fun a => (game a).edgeBits) enc encBits)
    (hconstraints : ComputableInPolyTime (fun a => (game a).constraintBits) enc encBits) :
    ComputableInPolyTime (fun a => (game a).encode) enc encBits := by
  have hu : ComputableInPolyTime unary encUnary encBits :=
    ComputableInPolyTime.of_eq (fun _ => by simp [unary])
  have hp {f g : α → List Bool}
      (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
      ComputableInPolyTime (fun a => wirePair (f a) (g a)) enc encBits :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  exact hp (hu.comp hnA) (hp (hu.comp hnB) (hp (hu.comp hsA)
    (hp (hu.comp hsB) (hp hedges hconstraints))))

/-- The edge set read back out of a bit table. -/
def decodeEdges (nA nB : ℕ) (eb : List Bool) : Finset (Fin nA × Fin nB) :=
  Finset.univ.filter fun p => bitAt eb (finProdFinEquiv p) = true

/-- The constraint map read back out of a bit table. -/
def decodeConstraint (nA nB sA sB : ℕ) (cb : List Bool) (p : Fin nA × Fin nB) :
    Finset (Fin sA × Fin sB) :=
  Finset.univ.filter fun q =>
    bitAt cb (finProdFinEquiv (finProdFinEquiv p, finProdFinEquiv q)) = true

/-- Reassemble a game from decoded sizes and tables.  Fails when the decoded edge set is empty:
`LabelCover` requires a nonempty edge set, so the empty table is not the encoding of any
instance. -/
def build (nA nB sA sB : ℕ) (eb cb : List Bool) : Option BundledGame :=
  if h : (decodeEdges nA nB eb).Nonempty then
    some { nA := nA, nB := nB, sA := sA, sB := sB,
           game := { edges := decodeEdges nA nB eb
                     constraint := decodeConstraint nA nB sA sB cb
                     edges_nonempty := h } }
  else none

/-- The decoder parses five wire pairs and then reassembles the game. -/
def decode? (l : List Bool) : Option BundledGame :=
  match decodeWirePair? l with
  | none => none
  | some (a, r₁) =>
    match decodeWirePair? r₁ with
    | none => none
    | some (b, r₂) =>
      match decodeWirePair? r₂ with
      | none => none
      | some (c, r₃) =>
        match decodeWirePair? r₃ with
        | none => none
        | some (d, r₄) =>
          match decodeWirePair? r₄ with
          | none => none
          | some (eb, cb) => build a.length b.length c.length d.length eb cb

/-- Two `LabelCover`s with the same edges and the same constraint map are equal: the third
field is a proof. -/
theorem _root_.Games.LabelCover.ext' {A B LA LB : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]
    {G₁ G₂ : LabelCover A B LA LB} (he : G₁.edges = G₂.edges)
    (hc : G₁.constraint = G₂.constraint) : G₁ = G₂ := by
  obtain ⟨e₁, c₁, h₁⟩ := G₁
  obtain ⟨e₂, c₂, h₂⟩ := G₂
  simp only at he hc
  subst he; subst hc; rfl

theorem decodeEdges_edgeBits (G : BundledGame) :
    decodeEdges G.nA G.nB G.edgeBits = G.game.edges := by
  ext p
  simp only [decodeEdges, edgeBits, Finset.mem_filter, Finset.mem_univ, true_and, bitAt_ofFn,
    Equiv.symm_apply_apply, decide_eq_true_eq]

theorem decodeConstraint_constraintBits (G : BundledGame) :
    decodeConstraint G.nA G.nB G.sA G.sB G.constraintBits = G.game.constraint := by
  funext p
  ext q
  simp only [decodeConstraint, constraintBits, Finset.mem_filter, Finset.mem_univ, true_and,
    bitAt_ofFn, Equiv.symm_apply_apply, decide_eq_true_eq]

theorem build_edgeBits (G : BundledGame) :
    build G.nA G.nB G.sA G.sB G.edgeBits G.constraintBits = some G := by
  have hedges := decodeEdges_edgeBits G
  have hcon := decodeConstraint_constraintBits G
  have hne : (decodeEdges G.nA G.nB G.edgeBits).Nonempty := by
    rw [hedges]; exact G.game.edges_nonempty
  simp only [build, hne, ↓reduceDIte, Option.some_inj]
  exact congrArg (fun g : LabelCover (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) =>
    ({ nA := G.nA, nB := G.nB, sA := G.sA, sB := G.sB, game := g } : BundledGame))
    (LabelCover.ext' hedges hcon)

/-- **Round trip.**  Decoding the encoding of a bundled game returns it. -/
theorem decode?_encode (G : BundledGame) : decode? G.encode = some G := by
  have h : decode? G.encode = build G.nA G.nB G.sA G.sB G.edgeBits G.constraintBits := by
    simp [decode?, encode]
  rw [h, build_edgeBits]

end BundledGame

/-- The instance encoding of `BundledGame` used by `GapReducesPoly` below. -/
def bundledGameEncoding : InstanceEncoding BundledGame where
  encode := BundledGame.encode
  decode? := BundledGame.decode?
  decode?_encode := BundledGame.decode?_encode

open Turing.MultiTapeTM in
/-- A compiler for the wire output also computes the typed game in its shared encoding. -/
theorem bundledGame_computableInPolyTime_of_encode {α : Type} {enc : α ↪ List Bool}
    {game : α → BundledGame}
    (h : ComputableInPolyTime (fun a => (game a).encode) enc encBits) :
    ComputableInPolyTime game enc bundledGameEncoding.embedding :=
  h.of_enc_eq (fun _ => rfl)

/-- The label-cover gap as a typed Frontier promise problem. -/
def bundledGameGap (yesThreshold noThreshold : ℝ) (h : noThreshold < yesThreshold) :
    Cslib.Complexity.PromiseProblem BundledGame where
  yes := {G | G.Yes yesThreshold}
  no := {G | G.No noThreshold}
  disjoint := Set.disjoint_left.mpr fun _ ⟨labels, hyes⟩ hno =>
    (not_le_of_gt h) (hyes.trans (hno labels))

open Turing.MultiTapeTM Cslib.Complexity in
/-- A verified wire writer and its two correctness bounds give a typed promise reduction. -/
theorem bundledGameGap_reduces_of_encode {α : Type} {enc : α ↪ List Bool}
    {source : PromiseProblem α} {game : α → BundledGame}
    {yesThreshold noThreshold : ℝ} (h : noThreshold < yesThreshold)
    (hwriter : ComputableInPolyTime (fun a => (game a).encode) enc encBits)
    (hyes : ∀ a ∈ source.yes, (game a).Yes yesThreshold)
    (hno : ∀ a ∈ source.no, (game a).No noThreshold) :
    PromiseProblem.PolyTimeReducible enc bundledGameEncoding.embedding source
      (bundledGameGap yesThreshold noThreshold h) :=
  ⟨game, bundledGame_computableInPolyTime_of_encode hwriter,
    fun a ha => hyes a ha, fun a ha => hno a ha⟩

/-- A one-edge, one-label game.  It shows that `BundledGame` is nonempty, which
`GapReducesPoly.gapReduces` needs to produce a total map into it. -/
def trivialGame : BundledGame where
  nA := 1
  nB := 1
  sA := 1
  sB := 1
  game :=
    { edges := {(0, 0)}
      constraint := fun _ => Finset.univ
      edges_nonempty := ⟨(0, 0), Finset.mem_singleton_self _⟩ }

instance : Nonempty BundledGame := ⟨trivialGame⟩

end UniqueGames.DKKMS
