import PCP.MRTwoQuery.Section15.Encoder
import PCP.MRTwoQuery.Section18.RMHadDomain
import PCP.MRTwoQuery.Section18.SatReconstruction
import PCP.MRTwoQuery.Section18.ProjCoreReduction
import PCP.MRTwoQuery.TreePath
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic

/-!
# The §15 function-space left alphabet

A model, on the function-space left alphabet `Σ_{A,dec} = {f | Ω → 𝒟̃_dec}`, of the four
reader laws of Definition 7.5 of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant
Error", that are fields of `RMRRTreeReaderData` (module `PCP.MRTwoQuery.RMRRTreeReader`).
The model is self-contained and does not build a `RightReaderLDRC` graph.

The decoded left message is `Decoded Ω K w := Ω → MvPolynomial (Fin w) K`: at each leaf
`ξ ∈ Ω` it names a polynomial of the Reed-Muller domain `𝒟̃_dec`.  The four laws are:

* `sat_treeSat_iff` (Def 7.5(1)): `Sat` is `TreeConsistent`, by `Iff.rfl`;
* `proj_eq_leaf` and `leafProj_eq` (Def 7.5(3), `proj(a,σ,ξ) = σ(ξ)`), by `rfl`;
* `leafEvalOf_eq` (the codeword readout `Q_ξ(P_{a,ξ}(h))`), by `rfl` through `rmEncode`.

The two nontrivial fields of the reader, `treeShape` (the §17 outer tree `T_a`) and
`pointSpec` (the ancestor point specification `P_{a,ξ}`), are arbitrary data attached to each
left vertex, and every law holds for all such data.  `exampleWitness` shows the model is
inhabited.  The last section restates the read-forcing and Hadamard-symbol identities of
`PCP.MRTwoQuery.Section18.RMHadDomain` for the decoded messages of this alphabet.
-/

namespace PCP.MRTwoQuery
section

noncomputable section


open RMHadEncoder
open RegularTreeShape

namespace FnAlphabetM1

/-! ## The function-space left alphabet `Σ_{A,dec}` -/

/-- **The function-space left decoded alphabet** `Σ_{A,dec} = {f | Ω → 𝒟̃_dec}`, where
`𝒟̃_dec` is the Reed-Muller domain: a decoded target message at a leaf is an RM message
polynomial `MvPolynomial (Fin w) K`, named by its RM codeword.  So a decoded left assignment is
`σ : Ω → MvPolynomial (Fin w) K`. -/
abbrev Decoded (Omega K : Type) [CommSemiring K] (w : ℕ) : Type :=
  Omega → MvPolynomial (Fin w) K

/-- **The function-space left reader**: the data that the outer reader attaches to a single
left vertex `a` (one `(tuple, a)` entry of the maps of `RMRRTreeReaderData`):

* `treeShape`: the §17 satisfiability tree `T_a`;
* `leafEquiv`: the identification of the tree's leaves with the elements of `Ω`;
* `pointSpec`: the ancestor point specification `P_{a,ξ}(h)`. -/
structure FnAlphabetReader (Omega K : Type) [CommSemiring K] (w : ℕ) where
  /-- The §17 satisfiability tree `T_a`. -/
  treeShape : RegularTreeShape
  /-- The tree leaves are the elements of `Ω`. -/
  leafEquiv : treeShape.Leaf ≃ Omega
  /-- The ancestor point specification `P_{a,ξ}(h) ∈ 𝔽^w`. -/
  pointSpec : Omega → Fin treeShape.depth → (Fin w → K)

namespace FnAlphabetReader

variable {Omega K : Type} [CommSemiring K] {w : ℕ}

/-! ## Def 7.5(3): the projection `proj(a,σ,ξ) = σ(ξ)` -/

/-- **The Def 7.5(3) leaf-evaluation map** `leafProj σ ξ = σ(ξ)`: the decoded left
assignment read off at the label `ξ`.  On the function-space alphabet this is function
application. -/
def leafProj (_R : FnAlphabetReader Omega K w) (σ : Decoded Omega K w) (ξ : Omega) :
    MvPolynomial (Fin w) K :=
  σ ξ

/-- **The Def 7.5(3) projection** `proj(a,σ,ξ) = σ(ξ)`.  The slice's single left vertex `a`
is `Unit`; the projection discards it and evaluates `σ` at `ξ`. -/
def proj (_R : FnAlphabetReader Omega K w) (_a : Unit) (σ : Decoded Omega K w) (ξ : Omega) :
    MvPolynomial (Fin w) K :=
  σ ξ

/-! ## Def 7.5(1): satisfaction is tree-consistency -/

/-- **The Def 7.5(1) codeword-evaluation table** `leafEval σ ξ h = Q_ξ(P_{a,ξ}(h))`: the
value, at the depth-`h` ancestor point `P_{a,ξ}(h)`, of the RM codeword `Q_ξ = rmEncode (σ ξ)`
of the decoded message `σ ξ` (`rmEncode P x = MvPolynomial.eval x P`). -/
def leafEvalOf (R : FnAlphabetReader Omega K w)
    (σ : Decoded Omega K w) (ξ : R.treeShape.Leaf) (h : Fin R.treeShape.depth) : K :=
  rmEncode (σ (R.leafEquiv ξ)) (R.pointSpec (R.leafEquiv ξ) h)

/-- **The Def 7.5(1) satisfaction predicate**: `σ` satisfies the reader exactly when its
codeword-evaluation table `leafEvalOf σ` is tree-consistent. -/
def Sat (R : FnAlphabetReader Omega K w) (σ : Decoded Omega K w) : Prop :=
  TreeConsistent R.treeShape (R.leafEvalOf σ)

/-! ## The four Def 7.5 reader laws -/

/-- **Def 7.5(1) law**: `Sat σ ↔ TreeConsistent treeShape (leafEvalOf σ)`, by definition of
`Sat`. -/
theorem sat_treeSat_iff (R : FnAlphabetReader Omega K w)
    (σ : Decoded Omega K w) :
    R.Sat σ ↔ TreeConsistent R.treeShape (R.leafEvalOf σ) :=
  Iff.rfl

/-- **Def 7.5(3) law**: `proj a σ ξ = leafProj σ ξ`; both reduce to `σ ξ`. -/
theorem proj_eq_leaf (R : FnAlphabetReader Omega K w) (a : Unit)
    (σ : Decoded Omega K w) (ξ : Omega) :
    R.proj a σ ξ = R.leafProj σ ξ :=
  rfl

/-- **Def 7.5(3) law, pointwise form** (as in `ProjCoreConcrete.projConcrete_eq_iff`):
`proj a σ ξ = target ↔ σ ξ = target`. -/
theorem proj_eq_iff (R : FnAlphabetReader Omega K w) (a : Unit)
    (σ : Decoded Omega K w) (ξ : Omega) (target : MvPolynomial (Fin w) K) :
    R.proj a σ ξ = target ↔ σ ξ = target :=
  Iff.rfl

/-- `leafProj` is leaf evaluation: `leafProj σ ξ = σ ξ`. -/
theorem leafProj_eq (R : FnAlphabetReader Omega K w)
    (σ : Decoded Omega K w) (ξ : Omega) :
    R.leafProj σ ξ = σ ξ :=
  rfl

/-- **The codeword readout `Q_ξ(P_{a,ξ}(h))`**: the Def 7.5(1) table value is the RM
codeword value `MvPolynomial.eval (P_{a,ξ}(h)) (σ ξ)`, by unfolding `rmEncode`. -/
theorem leafEvalOf_eq (R : FnAlphabetReader Omega K w)
    (σ : Decoded Omega K w) (ξ : R.treeShape.Leaf) (h : Fin R.treeShape.depth) :
    R.leafEvalOf σ ξ h =
      MvPolynomial.eval (R.pointSpec (R.leafEquiv ξ) h) (σ (R.leafEquiv ξ)) :=
  rfl

end FnAlphabetReader

/-! ## The four reader laws as one structure -/

/-- **The Def 7.5 reader-law witness** for the function-space alphabet: a reader together
with the four reader laws corresponding to the `RMRRTreeReaderData` fields
(`sat_treeSat_iff`, `proj_eq_leaf`, `leafProj_eq`, `leafEvalOf_eq`). -/
structure ReaderLawWitness (Omega K : Type) (w : ℕ) [CommSemiring K] where
  reader : FnAlphabetReader Omega K w
  sat_treeSat_iff : ∀ σ : Decoded Omega K w,
    reader.Sat σ ↔ TreeConsistent reader.treeShape (reader.leafEvalOf σ)
  proj_eq_leaf : ∀ (a : Unit) (σ : Decoded Omega K w) (ξ : Omega),
    reader.proj a σ ξ = reader.leafProj σ ξ
  leafProj_eq : ∀ (σ : Decoded Omega K w) (ξ : Omega), reader.leafProj σ ξ = σ ξ
  leafEvalOf_eq : ∀ (σ : Decoded Omega K w) (ξ : reader.treeShape.Leaf)
      (h : Fin reader.treeShape.depth),
    reader.leafEvalOf σ ξ h =
      MvPolynomial.eval (reader.pointSpec (reader.leafEquiv ξ) h) (σ (reader.leafEquiv ξ))

/-- Every `FnAlphabetReader` yields a `ReaderLawWitness`: the four Def 7.5 reader laws hold
by `rfl`/`Iff.rfl`, for arbitrary `treeShape` and `pointSpec`. -/
def readerLawWitness {Omega K : Type} {w : ℕ} [CommSemiring K]
    (R : FnAlphabetReader Omega K w) : ReaderLawWitness Omega K w where
  reader := R
  sat_treeSat_iff := R.sat_treeSat_iff
  proj_eq_leaf := R.proj_eq_leaf
  leafProj_eq := R.leafProj_eq
  leafEvalOf_eq := R.leafEvalOf_eq

/-! ## An instance over a depth-0 tree -/

/-- A depth-0 `RegularTreeShape` (a single leaf, no branches): the trivial outer tree. -/
def trivialShape : RegularTreeShape where
  depth := 0
  Branch := fun h => h.elim0
  branchFintype := fun h => h.elim0
  branchNonempty := fun h => h.elim0

/-- The single leaf of the depth-0 tree is the empty branch sequence; there is exactly one,
so `trivialShape.Leaf ≃ Unit`. -/
def trivialLeafEquivUnit : trivialShape.Leaf ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => fun j => j.elim0
  left_inv := fun _ => by
    funext j
    exact j.elim0
  right_inv := fun _ => rfl

/-- An `FnAlphabetReader` over `Ω = Unit`, `K = ZMod 2`, `w = 1` and the depth-0 tree,
showing the model is inhabited. -/
def exampleReader : FnAlphabetReader Unit (ZMod 2) 1 where
  treeShape := trivialShape
  leafEquiv := trivialLeafEquivUnit
  pointSpec := fun _ h => h.elim0

/-- The four reader laws for `exampleReader`, as a `ReaderLawWitness`. -/
def exampleWitness : ReaderLawWitness Unit (ZMod 2) 1 :=
  readerLawWitness exampleReader

/-! ## Reading soundness on the alphabet model

The read-forcing identity `hRM : eval p Q = eval p P` and the Hadamard symbol identity are
proved in `PCP.MRTwoQuery.Section18.RMHadDomain` (`reads_force_agreement`,
`ReadingSoundnessConcrete.readingSoundness_concrete`).  Here they are stated for the decoded
messages of this alphabet. -/

section M2

open RMHadEncoder

variable {Omega K : Type} [CommSemiring K] {w : ℕ}

/-- **Read forcing on the alphabet.**  Let the inner read see `innerEval ξ = σ (innerLeaf ξ)`
and the outer read see `outerEval ξ = σ' (outerLeaf ξ)`.  If at `ξ0` the two reads use the
same leaf and see the same value, then `σ` and `σ'` agree at the outer-read leaf
`outerLeaf ξ0`.  This is `reads_force_agreement` with `fin := σ` and `fout := σ'`. -/
theorem reads_force_leaf_agreement (σ σ' : Decoded Omega K w)
    (innerEval outerEval : Omega → MvPolynomial (Fin w) K)
    (innerLeaf outerLeaf : Omega → Omega) (ξ0 : Omega)
    (hInner : ∀ ξ, innerEval ξ = σ (innerLeaf ξ))
    (hOuter : ∀ ξ, outerEval ξ = σ' (outerLeaf ξ))
    (hSameLeaf : innerLeaf ξ0 = outerLeaf ξ0)
    (hSameEval : innerEval ξ0 = outerEval ξ0) :
    σ (outerLeaf ξ0) = σ' (outerLeaf ξ0) :=
  reads_force_agreement innerEval outerEval innerLeaf outerLeaf σ σ' ξ0
    hInner hOuter hSameLeaf hSameEval

/-- **The Hadamard symbol identity on this alphabet's RM codewords.**  Once the inner and outer
RM messages agree at the read point `p` (`eval p Q = eval p P`, as supplied by
`reads_force_leaf_agreement`), the inner `𝕃`-Hadamard symbol equals the transport symbol.
This is `ReadingSoundnessConcrete.readingSoundness_concrete`. -/
theorem leafValue_transport_eq {F L : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field L] [Fintype L] [DecidableEq L] {τ : ℕ} (vecOf : F → (Fin τ → L))
    (P Q : MvPolynomial (Fin w) F) (p : Fin w → F) (y : Fin τ → L)
    (hRM : MvPolynomial.eval p Q = MvPolynomial.eval p P) :
    ReadingSoundnessConcrete.innerValue vecOf Q (p, y)
      = ReadingSoundnessConcrete.messageTransport vecOf P (p, y) :=
  ReadingSoundnessConcrete.readingSoundness_concrete vecOf P Q p y hRM

end M2

end FnAlphabetM1

end

end
end PCP.MRTwoQuery
