import PCP.Verifier.AsymptoticScale
import Probability.Events.Basic
import PCP.EncodedLabelCover.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Choose.Central

/-!
# Locally decode/reject code interfaces

This module records the parameter language used in Sections 6, 8, 16 and 18 of Moshkovitz–Raz,
*Two-query PCP with subconstant error*: function domains, list-size profiles, locally
decode/reject codes (LDRCs), Reed-Muller reader construction algorithms, and the outputs of the
two composition theorems.

The reader variants follow the paper's abbreviations: RM-LR and RM-LPR are Reed-Muller
left-readers and left+point-readers (Definitions 7.1 and 7.2), RM-RR and RM-RPR are Reed-Muller
right-readers and right+point-readers, Had-LR is the Hadamard left-reader of Lemma 8.3, and
`RM ⋄ Had` is the composed Reed-Muller/Hadamard domain. The construction lemmas 8.1–8.7 and
9.1–9.5 each have input and output records here, as does the composition Lemma 18.1.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/-- A finite function domain `⟨D, R, D_enc, D_dec⟩` from Definition 6.2. -/
structure FunctionDomain where
  Point : Type
  Value : Type
  pointFintype : Fintype Point
  valueFintype : Fintype Value
  pointDecEq : DecidableEq Point
  valueDecEq : DecidableEq Value
  encoded : Set (Point → Value)
  decoded : Set (Point → Value)
  encoded_subset_decoded : encoded ⊆ decoded

namespace FunctionDomain

attribute [instance] pointFintype valueFintype pointDecEq valueDecEq

/-- Encoded messages of a function domain. -/
abbrev Encoded (D : FunctionDomain) : Type :=
  {f : D.Point → D.Value // f ∈ D.encoded}

/-- Decoded messages of a function domain. -/
abbrev Decoded (D : FunctionDomain) : Type :=
  {f : D.Point → D.Value // f ∈ D.decoded}

/-- Encoded messages of a function domain form a finite type. -/
noncomputable instance encodedFintype (D : FunctionDomain) : Fintype D.Encoded := by
  classical
  infer_instance

/-- Decoded messages of a function domain form a finite type. -/
noncomputable instance decodedFintype (D : FunctionDomain) : Fintype D.Decoded := by
  classical
  infer_instance

/-- Encoded messages are admissible decoded messages. -/
def encodedToDecoded (D : FunctionDomain) (f : D.Encoded) : D.Decoded :=
  ⟨f.1, D.encoded_subset_decoded f.2⟩

end FunctionDomain

/-- The pointwise function-space domain `Ω → inner`, modeling the composed left alphabet
`Σ_A,dec = {f | Ω → inner.dec}` of the Section-18 composition: a point is a pair `(ω, p)`, a value
is an inner value, and `f` is encoded/decoded iff each restriction `p ↦ f (ω, p)` is an
encoded/decoded inner function. -/
def FunctionDomain.functionSpace (Omega : Type) [Fintype Omega] [DecidableEq Omega]
    (inner : FunctionDomain) : FunctionDomain where
  Point := Omega × inner.Point
  Value := inner.Value
  pointFintype := inferInstance
  valueFintype := inner.valueFintype
  pointDecEq := inferInstance
  valueDecEq := inner.valueDecEq
  encoded := {f | ∀ w : Omega, (fun p => f (w, p)) ∈ inner.encoded}
  decoded := {f | ∀ w : Omega, (fun p => f (w, p)) ∈ inner.decoded}
  encoded_subset_decoded := fun _ hf w => inner.encoded_subset_decoded (hf w)

/--
Decoded messages in the pointwise function-space domain are exactly functions
from the outer label set into decoded inner messages.
-/
def FunctionDomain.functionSpaceDecodedPiEquiv
    (Omega : Type) [Fintype Omega] [DecidableEq Omega] (inner : FunctionDomain) :
    (FunctionDomain.functionSpace Omega inner).Decoded ≃ (Omega → inner.Decoded) where
  toFun sigma := fun w => ⟨fun p => sigma.1 (w, p), sigma.2 w⟩
  invFun sigma := ⟨fun wp => (sigma wp.1).1 wp.2, fun w => (sigma w).2⟩
  left_inv := by
    intro sigma
    ext wp
    rfl
  right_inv := by
    intro sigma
    funext w
    ext p
    rfl

/-- Cardinality of decoded messages in a pointwise function-space domain. -/
theorem FunctionDomain.functionSpace_decoded_card
    (Omega : Type) [Fintype Omega] [DecidableEq Omega] (inner : FunctionDomain) :
    Fintype.card (FunctionDomain.functionSpace Omega inner).Decoded =
      Fintype.card inner.Decoded ^ Fintype.card Omega := by
  classical
  rw [Fintype.card_congr (FunctionDomain.functionSpaceDecodedPiEquiv Omega inner),
    Fintype.card_fun]

/-- Equality of function domains transports decoded messages by equivalence. -/
def FunctionDomain.decodedEquivOfEq {D E : FunctionDomain} (h : D = E) :
    D.Decoded ≃ E.Decoded := by
  subst h
  exact Equiv.refl D.Decoded

/-- Equality of function domains transports encoded messages by equivalence. -/
def FunctionDomain.encodedEquivOfEq {D E : FunctionDomain} (h : D = E) :
    D.Encoded ≃ E.Encoded := by
  subst h
  exact Equiv.refl D.Encoded

/-- Equality of function domains transports point spaces by equivalence. -/
def FunctionDomain.pointEquivOfEq {D E : FunctionDomain} (h : D = E) :
    D.Point ≃ E.Point := by
  subst h
  exact Equiv.refl D.Point

/-- Equality of function domains transports value carriers by equivalence. -/
def FunctionDomain.valueEquivOfEq {D E : FunctionDomain} (h : D = E) :
    D.Value ≃ E.Value := by
  subst h
  exact Equiv.refl D.Value

/-- The value transport of the reverse equality is the inverse of the forward transport. -/
@[simp]
theorem FunctionDomain.valueEquivOfEq_symm {D E : FunctionDomain} (h : D = E) :
    FunctionDomain.valueEquivOfEq h.symm = (FunctionDomain.valueEquivOfEq h).symm := by
  subst h; rfl

/-- The inverse of the reverse point transport is the forward point transport. -/
@[simp]
theorem FunctionDomain.pointEquivOfEq_symm_symm {D E : FunctionDomain} (h : D = E) :
    (FunctionDomain.pointEquivOfEq h.symm).symm = FunctionDomain.pointEquivOfEq h := by
  subst h; rfl

/-- **Value-transport factoring.**  The backward value transport along `h₁.trans h₂`,
post-composed with an equiv `e : X.Value ≃ V`, factors as the backward transport along `h₂`
post-composed with (the backward transport along `h₁` post-composed with `e`).  Used to push the
substSigmaA-lift / §8.6-switch per-tuple value transports to a tuple-independent fixed transport. -/
theorem FunctionDomain.valueEquivOfEq_symm_trans_factor {X Y Z : FunctionDomain} {V : Type*}
    (h₁ : X = Y) (h₂ : Y = Z) (e : X.Value ≃ V) :
    (FunctionDomain.valueEquivOfEq (h₁.trans h₂)).symm.trans e =
      (FunctionDomain.valueEquivOfEq h₂).symm.trans
        ((FunctionDomain.valueEquivOfEq h₁).symm.trans e) := by
  subst h₁; subst h₂; rfl

/-- Decoded-message transport reads the underlying point evaluation through the
point/value transports. -/
theorem FunctionDomain.decodedEquivOfEq_apply {D E : FunctionDomain} (h : D = E)
    (σ : D.Decoded) (p : E.Point) :
    (FunctionDomain.decodedEquivOfEq h σ).1 p =
      FunctionDomain.valueEquivOfEq h (σ.1 (FunctionDomain.pointEquivOfEq h |>.symm p)) := by
  subst h
  rfl

/-- Equality transport on encoded messages commutes with `encodedToDecoded`. -/
theorem FunctionDomain.encodedEquivOfEq_decoded {D E : FunctionDomain} (h : D = E)
    (f : D.Encoded) :
    FunctionDomain.encodedToDecoded E (FunctionDomain.encodedEquivOfEq h f) =
      FunctionDomain.decodedEquivOfEq h (FunctionDomain.encodedToDecoded D f) := by
  subst h
  rfl

/-- **Decoded transport from a decoded-set coincidence.**  When two function domains
`D` and `E` share the *same* point/value carriers (so `D.Point → D.Value` and `E.Point → E.Value`
are the same type, definitionally) and their `decoded` sets coincide as predicates on that common
carrier, their decoded message types are equivalent.

This reconciles, for statements that only use `Decoded`, the §16/§18 realization's
`rmCodeDomWithDegree F d' w` shape (encoded = decoded = `{deg ≤ d'}`) with the §9.3 construction's
two-degree `reedMullerFunctionDomain F w d d'` (encoded = `{deg ≤ d}`, decoded =
`{deg ≤ d'}`): the two domains are not equal (their encoded sets differ when `d ≠ d'`), but their
decoded sets coincide (`rmCodeDomWithDegree_decoded_eq_reedMuller`), so a `Decoded`-message
transport is available without a full-domain equality.

Built on `Equiv.subtypeEquivRight` over the common carrier — no `▸`/`subst`/`cases` on the
`FunctionDomain.Point`/`.Value` projections (which does not reduce). -/
def FunctionDomain.decodedEquivOfDecodedEq {P V : Type}
    {pf₁ pf₂ : Fintype P} {vf₁ vf₂ : Fintype V}
    {pd₁ pd₂ : DecidableEq P} {vd₁ vd₂ : DecidableEq V}
    {enc₁ enc₂ dec₁ dec₂ : Set (P → V)}
    {h₁ : enc₁ ⊆ dec₁} {h₂ : enc₂ ⊆ dec₂}
    (hdec : dec₁ = dec₂) :
    (FunctionDomain.mk P V pf₁ vf₁ pd₁ vd₁ enc₁ dec₁ h₁).Decoded ≃
      (FunctionDomain.mk P V pf₂ vf₂ pd₂ vd₂ enc₂ dec₂ h₂).Decoded :=
  Equiv.subtypeEquivRight (by subst hdec; intro f; rfl)

/-- Reindex a function-space decoded alphabet along a label equivalence and an inner-domain
equality.  This is the uniform-alphabet transport used by §14 switching sides. -/
def FunctionDomain.functionSpaceDecodedEquiv {Omega Omega' : Type}
    [Fintype Omega] [DecidableEq Omega] [Fintype Omega'] [DecidableEq Omega']
    {inner inner' : FunctionDomain} (eOmega : Omega ≃ Omega') (hinner : inner = inner') :
    (FunctionDomain.functionSpace Omega inner).Decoded ≃
      (FunctionDomain.functionSpace Omega' inner').Decoded := by
  subst hinner
  refine
    { toFun := fun σ =>
        ⟨fun x => σ.1 (eOmega.symm x.1, x.2), fun w => σ.2 (eOmega.symm w)⟩
      invFun := fun τ =>
        ⟨fun x => τ.1 (eOmega x.1, x.2), fun w => τ.2 (eOmega w)⟩
      left_inv := by
        intro σ
        ext x
        cases x
        simp
      right_inv := by
        intro τ
        ext x
        cases x
        simp }

/-- Reindex a function-space encoded alphabet along a label equivalence and an inner-domain
equality. -/
def FunctionDomain.functionSpaceEncodedEquiv {Omega Omega' : Type}
    [Fintype Omega] [DecidableEq Omega] [Fintype Omega'] [DecidableEq Omega']
    {inner inner' : FunctionDomain} (eOmega : Omega ≃ Omega') (hinner : inner = inner') :
    (FunctionDomain.functionSpace Omega inner).Encoded ≃
      (FunctionDomain.functionSpace Omega' inner').Encoded := by
  subst hinner
  refine
    { toFun := fun σ =>
        ⟨fun x => σ.1 (eOmega.symm x.1, x.2), fun w => σ.2 (eOmega.symm w)⟩
      invFun := fun τ =>
        ⟨fun x => τ.1 (eOmega x.1, x.2), fun w => τ.2 (eOmega w)⟩
      left_inv := by
        intro σ
        ext x
        cases x
        simp
      right_inv := by
        intro τ
        ext x
        cases x
        simp }

/-- Function-space encoded reindexing commutes with `encodedToDecoded`. -/
theorem FunctionDomain.functionSpaceEncodedEquiv_decoded {Omega Omega' : Type}
    [Fintype Omega] [DecidableEq Omega] [Fintype Omega'] [DecidableEq Omega']
    {inner inner' : FunctionDomain} (eOmega : Omega ≃ Omega') (hinner : inner = inner')
    (σ : (FunctionDomain.functionSpace Omega inner).Encoded) :
    FunctionDomain.encodedToDecoded (FunctionDomain.functionSpace Omega' inner')
        (FunctionDomain.functionSpaceEncodedEquiv eOmega hinner σ) =
      FunctionDomain.functionSpaceDecodedEquiv eOmega hinner
        (FunctionDomain.encodedToDecoded (FunctionDomain.functionSpace Omega inner) σ) := by
  subst hinner
  ext x
  rfl

/-- Definition 6.1: a finite bipartite projection constraint graph. -/
structure BipartiteConstraintGraph where
  A : Type
  B : Type
  Edge : Type
  Omega : Type
  SigmaA : Type
  SigmaB : Type
  fintypeA : Fintype A
  fintypeB : Fintype B
  fintypeEdge : Fintype Edge
  fintypeOmega : Fintype Omega
  fintypeSigmaA : Fintype SigmaA
  fintypeSigmaB : Fintype SigmaB
  decEqA : DecidableEq A
  decEqB : DecidableEq B
  left : Edge → A
  right : Edge → B
  sat : A → SigmaA → Prop
  label : Edge → Omega
  proj : A → SigmaA → Omega → SigmaB

namespace BipartiteConstraintGraph

attribute [instance] fintypeA fintypeB fintypeEdge fintypeOmega
attribute [instance] fintypeSigmaA fintypeSigmaB decEqA decEqB

/-- Edge satisfaction under local endpoint labels, Definition 6.1. -/
def SatisfiesEdge (G : BipartiteConstraintGraph)
    (e : G.Edge) (sigmaA : G.SigmaA) (sigmaB : G.SigmaB) : Prop :=
  G.sat (G.left e) sigmaA ∧ G.proj (G.left e) sigmaA (G.label e) = sigmaB

/-- Edge satisfaction under global assignments to the two sides. -/
def SatisfiesEdgeUnder (G : BipartiteConstraintGraph)
    (CA : G.A → G.SigmaA) (CB : G.B → G.SigmaB) (e : G.Edge) : Prop :=
  G.SatisfiesEdge e (CA (G.left e)) (CB (G.right e))

/-- The degree of a left vertex in the underlying finite multigraph. -/
def leftDegreeAt (G : BipartiteConstraintGraph) (a : G.A) : ℕ :=
  Fintype.card {e : G.Edge // G.left e = a}

/-- The degree of a right vertex in the underlying finite multigraph. -/
def rightDegreeAt (G : BipartiteConstraintGraph) (b : G.B) : ℕ :=
  Fintype.card {e : G.Edge // G.right e = b}

end BipartiteConstraintGraph

/--
Definition 6.5 constraint layer: a projection constraint graph whose vertex
alphabets are decoded function-domain alphabets.
-/
structure ComposableConstraintGraph (SigmaA SigmaB : FunctionDomain) where
  A : Type
  B : Type
  Edge : Type
  Omega : Type
  fintypeA : Fintype A
  fintypeB : Fintype B
  fintypeEdge : Fintype Edge
  fintypeOmega : Fintype Omega
  decEqA : DecidableEq A
  decEqB : DecidableEq B
  left : Edge → A
  right : Edge → B
  sat : A → SigmaA.Decoded → Prop
  label : Edge → Omega
  proj : A → SigmaA.Decoded → Omega → SigmaB.Decoded

namespace ComposableConstraintGraph

attribute [instance] fintypeA fintypeB fintypeEdge fintypeOmega decEqA decEqB

variable {SigmaA SigmaB : FunctionDomain}

/-- Edge satisfaction under local decoded endpoint labels. -/
def SatisfiesEdge (G : ComposableConstraintGraph SigmaA SigmaB)
    (e : G.Edge) (sigmaA : SigmaA.Decoded) (sigmaB : SigmaB.Decoded) : Prop :=
  G.sat (G.left e) sigmaA ∧ G.proj (G.left e) sigmaA (G.label e) = sigmaB

/-- Edge satisfaction under global decoded assignments. -/
def SatisfiesEdgeUnder (G : ComposableConstraintGraph SigmaA SigmaB)
    (CA : G.A → SigmaA.Decoded) (CB : G.B → SigmaB.Decoded) (e : G.Edge) : Prop :=
  G.SatisfiesEdge e (CA (G.left e)) (CB (G.right e))

/-- The degree of a left vertex in the underlying finite multigraph. -/
def leftDegreeAt (G : ComposableConstraintGraph SigmaA SigmaB) (a : G.A) : ℕ :=
  Fintype.card {e : G.Edge // G.left e = a}

/-- The degree of a right vertex in the underlying finite multigraph. -/
def rightDegreeAt (G : ComposableConstraintGraph SigmaA SigmaB) (b : G.B) : ℕ :=
  Fintype.card {e : G.Edge // G.right e = b}

/-- The underlying Definition 6.1 graph over decoded alphabet types. -/
def toConstraintGraph (G : ComposableConstraintGraph SigmaA SigmaB) :
    BipartiteConstraintGraph where
  A := G.A
  B := G.B
  Edge := G.Edge
  Omega := G.Omega
  SigmaA := SigmaA.Decoded
  SigmaB := SigmaB.Decoded
  fintypeA := G.fintypeA
  fintypeB := G.fintypeB
  fintypeEdge := G.fintypeEdge
  fintypeOmega := G.fintypeOmega
  fintypeSigmaA := inferInstance
  fintypeSigmaB := inferInstance
  decEqA := G.decEqA
  decEqB := G.decEqB
  left := G.left
  right := G.right
  sat := G.sat
  label := G.label
  proj := G.proj

end ComposableConstraintGraph

/-- The side whose vertices carry the tuple evaluations in Definition 6.3. -/
inductive EvaluationSide
  | left
  | right
deriving DecidableEq, Repr

/--
Definition 6.3, left-evaluator form.

Every left vertex carries one hard-wired tuple index and evaluates the tuple
from its left label.  The regularity fields encode: all evaluating vertices
have the same graph degree, and every tuple index occurs the same positive
number of times among evaluating vertices.
-/
structure LeftBipartiteEvaluationGraph
    (D : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  graph : BipartiteConstraintGraph
  tupleIndex : graph.A → Fin N
  eval : graph.A → graph.SigmaA → Fin k → D.Value
  evaluatorDegree : ℕ
  tupleMultiplicity : ℕ
  tupleMultiplicity_pos : 0 < tupleMultiplicity
  evaluatorDegree_eq :
    ∀ a : graph.A, graph.leftDegreeAt a = evaluatorDegree
  tupleIndex_regular :
    ∀ i : Fin N, Fintype.card {a : graph.A // tupleIndex a = i} = tupleMultiplicity

/-- Definition 6.3, right-evaluator form. -/
structure RightBipartiteEvaluationGraph
    (D : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  graph : BipartiteConstraintGraph
  tupleIndex : graph.B → Fin N
  eval : graph.B → graph.SigmaB → Fin k → D.Value
  evaluatorDegree : ℕ
  tupleMultiplicity : ℕ
  tupleMultiplicity_pos : 0 < tupleMultiplicity
  evaluatorDegree_eq :
    ∀ b : graph.B, graph.rightDegreeAt b = evaluatorDegree
  tupleIndex_regular :
    ∀ i : Fin N, Fintype.card {b : graph.B // tupleIndex b = i} = tupleMultiplicity

/-- Definition 6.3 with the evaluating side left explicit. -/
inductive BipartiteEvaluationGraph
    (D : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  | left (G : LeftBipartiteEvaluationGraph D k N tuple)
  | right (G : RightBipartiteEvaluationGraph D k N tuple)

namespace LeftBipartiteEvaluationGraph

variable {D : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- A left evaluating vertex reads `f` under a local assignment. -/
def VertexReads (G : LeftBipartiteEvaluationGraph D k N tuple)
    (a : G.graph.A) (sigmaA : G.graph.SigmaA) (f : D.Point → D.Value) : Prop :=
  ∀ j : Fin k, G.eval a sigmaA j = f (tuple (G.tupleIndex a) j)

/-- An edge reads `f` under local endpoint assignments. -/
def EdgeReads (G : LeftBipartiteEvaluationGraph D k N tuple)
    (e : G.graph.Edge) (sigmaA : G.graph.SigmaA) (_sigmaB : G.graph.SigmaB)
    (f : D.Point → D.Value) : Prop :=
  G.VertexReads (G.graph.left e) sigmaA f

/-- An edge reads `f` under global assignments. -/
def EdgeReadsUnder (G : LeftBipartiteEvaluationGraph D k N tuple)
    (CA : G.graph.A → G.graph.SigmaA) (CB : G.graph.B → G.graph.SigmaB)
    (e : G.graph.Edge) (f : D.Point → D.Value) : Prop :=
  G.EdgeReads e (CA (G.graph.left e)) (CB (G.graph.right e)) f

end LeftBipartiteEvaluationGraph

namespace RightBipartiteEvaluationGraph

variable {D : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- A right evaluating vertex reads `f` under a local assignment. -/
def VertexReads (G : RightBipartiteEvaluationGraph D k N tuple)
    (b : G.graph.B) (sigmaB : G.graph.SigmaB) (f : D.Point → D.Value) : Prop :=
  ∀ j : Fin k, G.eval b sigmaB j = f (tuple (G.tupleIndex b) j)

/-- An edge reads `f` under local endpoint assignments. -/
def EdgeReads (G : RightBipartiteEvaluationGraph D k N tuple)
    (e : G.graph.Edge) (_sigmaA : G.graph.SigmaA) (sigmaB : G.graph.SigmaB)
    (f : D.Point → D.Value) : Prop :=
  G.VertexReads (G.graph.right e) sigmaB f

/-- An edge reads `f` under global assignments. -/
def EdgeReadsUnder (G : RightBipartiteEvaluationGraph D k N tuple)
    (CA : G.graph.A → G.graph.SigmaA) (CB : G.graph.B → G.graph.SigmaB)
    (e : G.graph.Edge) (f : D.Point → D.Value) : Prop :=
  G.EdgeReads e (CA (G.graph.left e)) (CB (G.graph.right e)) f

end RightBipartiteEvaluationGraph

/-- Definition 6.5, left-evaluator form over decoded alphabet domains. -/
structure LeftComposableEvaluationGraph
    (D SigmaA SigmaB : FunctionDomain) (k N : ℕ)
    (tuple : Fin N → Fin k → D.Point) where
  graph : ComposableConstraintGraph SigmaA SigmaB
  tupleIndex : graph.A → Fin N
  eval : graph.A → SigmaA.Decoded → Fin k → D.Value
  evaluatorDegree : ℕ
  tupleMultiplicity : ℕ
  tupleMultiplicity_pos : 0 < tupleMultiplicity
  evaluatorDegree_eq :
    ∀ a : graph.A, graph.leftDegreeAt a = evaluatorDegree
  tupleIndex_regular :
    ∀ i : Fin N, Fintype.card {a : graph.A // tupleIndex a = i} = tupleMultiplicity

/-- Definition 6.5, right-evaluator form over decoded alphabet domains. -/
structure RightComposableEvaluationGraph
    (D SigmaA SigmaB : FunctionDomain) (k N : ℕ)
    (tuple : Fin N → Fin k → D.Point) where
  graph : ComposableConstraintGraph SigmaA SigmaB
  tupleIndex : graph.B → Fin N
  eval : graph.B → SigmaB.Decoded → Fin k → D.Value
  evaluatorDegree : ℕ
  tupleMultiplicity : ℕ
  tupleMultiplicity_pos : 0 < tupleMultiplicity
  evaluatorDegree_eq :
    ∀ b : graph.B, graph.rightDegreeAt b = evaluatorDegree
  tupleIndex_regular :
    ∀ i : Fin N, Fintype.card {b : graph.B // tupleIndex b = i} = tupleMultiplicity

/-- Definition 6.5 with the evaluating side explicit. -/
inductive ComposableEvaluationGraph
    (D SigmaA SigmaB : FunctionDomain) (k N : ℕ)
    (tuple : Fin N → Fin k → D.Point) where
  | left (G : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple)
  | right (G : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple)

namespace LeftComposableEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/-- A left evaluating vertex reads `f` under a local decoded assignment. -/
def VertexReads (G : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (a : G.graph.A) (sigmaA : SigmaA.Decoded) (f : D.Decoded) : Prop :=
  ∀ j : Fin k, G.eval a sigmaA j = f.1 (tuple (G.tupleIndex a) j)

/-- An edge reads `f` under local decoded endpoint assignments. -/
def EdgeReads (G : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (e : G.graph.Edge) (sigmaA : SigmaA.Decoded) (_sigmaB : SigmaB.Decoded)
    (f : D.Decoded) : Prop :=
  G.VertexReads (G.graph.left e) sigmaA f

/-- An edge reads `f` under global decoded assignments. -/
def EdgeReadsUnder (G : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (CA : G.graph.A → SigmaA.Decoded) (CB : G.graph.B → SigmaB.Decoded)
    (e : G.graph.Edge) (f : D.Decoded) : Prop :=
  G.EdgeReads e (CA (G.graph.left e)) (CB (G.graph.right e)) f

end LeftComposableEvaluationGraph

namespace RightComposableEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/-- A right evaluating vertex reads `f` under a local decoded assignment. -/
def VertexReads (G : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (b : G.graph.B) (sigmaB : SigmaB.Decoded) (f : D.Decoded) : Prop :=
  ∀ j : Fin k, G.eval b sigmaB j = f.1 (tuple (G.tupleIndex b) j)

/-- An edge reads `f` under local decoded endpoint assignments. -/
def EdgeReads (G : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (e : G.graph.Edge) (_sigmaA : SigmaA.Decoded) (sigmaB : SigmaB.Decoded)
    (f : D.Decoded) : Prop :=
  G.VertexReads (G.graph.right e) sigmaB f

/-- An edge reads `f` under global decoded assignments. -/
def EdgeReadsUnder (G : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (CA : G.graph.A → SigmaA.Decoded) (CB : G.graph.B → SigmaB.Decoded)
    (e : G.graph.Edge) (f : D.Decoded) : Prop :=
  G.EdgeReads e (CA (G.graph.left e)) (CB (G.graph.right e)) f

end RightComposableEvaluationGraph

/-- Definition 6.6, point variant of a left evaluator: point vertices are on `B`. -/
structure LeftTuplePointEvaluationGraph
    (D SigmaA SigmaB : FunctionDomain) (k N : ℕ)
    (tuple : Fin N → Fin k → D.Point) where
  base : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple
  point : base.graph.B → D.Point
  evalPoint : base.graph.B → SigmaB.Decoded → D.Value
  pointDegree : ℕ
  pointMultiplicity : ℕ
  pointMultiplicity_pos : 0 < pointMultiplicity
  pointDegree_eq :
    ∀ b : base.graph.B, base.graph.rightDegreeAt b = pointDegree
  point_regular :
    ∀ p : D.Point, Fintype.card {b : base.graph.B // point b = p} = pointMultiplicity

/-- Definition 6.6, point variant of a right evaluator: point vertices are on `A`. -/
structure RightTuplePointEvaluationGraph
    (D SigmaA SigmaB : FunctionDomain) (k N : ℕ)
    (tuple : Fin N → Fin k → D.Point) where
  base : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple
  point : base.graph.A → D.Point
  evalPoint : base.graph.A → SigmaA.Decoded → D.Value
  pointDegree : ℕ
  pointMultiplicity : ℕ
  pointMultiplicity_pos : 0 < pointMultiplicity
  pointDegree_eq :
    ∀ a : base.graph.A, base.graph.leftDegreeAt a = pointDegree
  point_regular :
    ∀ p : D.Point, Fintype.card {a : base.graph.A // point a = p} = pointMultiplicity

/-- Definition 6.6 with the evaluating side explicit. -/
inductive TuplePointEvaluationGraph
    (D SigmaA SigmaB : FunctionDomain) (k N : ℕ)
    (tuple : Fin N → Fin k → D.Point) where
  | left (G : LeftTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
  | right (G : RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)

namespace LeftTuplePointEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/-- A `B` point vertex reads `f` under a local decoded assignment. -/
def PointVertexReads (G : LeftTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (b : G.base.graph.B) (sigmaB : SigmaB.Decoded) (f : D.Decoded) : Prop :=
  G.evalPoint b sigmaB = f.1 (G.point b)

/-- An edge reads `f` when both its tuple and point evaluations read `f`. -/
def EdgeReads (G : LeftTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (e : G.base.graph.Edge) (sigmaA : SigmaA.Decoded) (sigmaB : SigmaB.Decoded)
    (f : D.Decoded) : Prop :=
  G.base.EdgeReads e sigmaA sigmaB f ∧
    G.PointVertexReads (G.base.graph.right e) sigmaB f

/-- An edge reads `f` under global decoded assignments. -/
def EdgeReadsUnder (G : LeftTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (CA : G.base.graph.A → SigmaA.Decoded) (CB : G.base.graph.B → SigmaB.Decoded)
    (e : G.base.graph.Edge) (f : D.Decoded) : Prop :=
  G.EdgeReads e (CA (G.base.graph.left e)) (CB (G.base.graph.right e)) f

end LeftTuplePointEvaluationGraph

namespace RightTuplePointEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/-- An `A` point vertex reads `f` under a local decoded assignment. -/
def PointVertexReads (G : RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (a : G.base.graph.A) (sigmaA : SigmaA.Decoded) (f : D.Decoded) : Prop :=
  G.evalPoint a sigmaA = f.1 (G.point a)

/-- An edge reads `f` when both its tuple and point evaluations read `f`. -/
def EdgeReads (G : RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (e : G.base.graph.Edge) (sigmaA : SigmaA.Decoded) (sigmaB : SigmaB.Decoded)
    (f : D.Decoded) : Prop :=
  G.base.EdgeReads e sigmaA sigmaB f ∧
    G.PointVertexReads (G.base.graph.left e) sigmaA f

/-- An edge reads `f` under global decoded assignments. -/
def EdgeReadsUnder (G : RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (CA : G.base.graph.A → SigmaA.Decoded) (CB : G.base.graph.B → SigmaB.Decoded)
    (e : G.base.graph.Edge) (f : D.Decoded) : Prop :=
  G.EdgeReads e (CA (G.base.graph.left e)) (CB (G.base.graph.right e)) f

end RightTuplePointEvaluationGraph

/--
The numerical profile of a Reed-Muller domain used by Lemmas 8.8 and 8.9.

The polynomial sets themselves are defined elsewhere; this record keeps the
paper parameters needed by the composition statements.
-/
structure ReedMullerDomainProfile where
  fieldCard : ℕ
  dimension : ℕ
  encodingDegree : ℕ
  decodingDegree : ℕ
  one_lt_fieldCard : 1 < fieldCard
  encodingDegree_pos : 0 < encodingDegree
  encodingDegree_le_decodingDegree : encodingDegree ≤ decodingDegree
  decodingDegree_lt_fieldCard : decodingDegree < fieldCard

/--
The numerical profile of an `RM ⋄ Had` domain from Definition 6.2, associated
with an outer Reed-Muller domain and a subfield.
-/
structure RMHadamardDomainProfile where
  rm : ReedMullerDomainProfile
  subfieldCard : ℕ
  extensionDegree : ℕ
  one_lt_subfieldCard : 1 < subfieldCard
  extensionDegree_pos : 0 < extensionDegree

/-- The numerical profile of a Hadamard domain from Definition 7.3. -/
structure HadamardDomainProfile where
  fieldCard : ℕ
  dimension : ℕ
  one_lt_fieldCard : 1 < fieldCard
  fieldCard_prime : Nat.Prime fieldCard

/-- A decreasing positive list-size function `l_max : (0,1) → R+`. -/
structure ListBoundProfile where
  bound : ℝ → ℝ
  positive : ∀ δ : ℝ, 0 < δ → δ < 1 → 0 < bound δ
  decreasing :
    ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < 1 → bound δ₂ ≤ bound δ₁

/-- Explicit witnesses for the paper shorthand `l_max(δ) ≤ δ^{-O(1)}`. -/
structure PolynomialListBoundWitness (lMax : ℝ → ℝ) where
  constant : ℝ
  exponent : ℝ
  constant_pos : 0 < constant
  exponent_nonneg : 0 ≤ exponent
  bound :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      lMax δ ≤ constant * Real.rpow (PCP.inverseErrorScale δ) exponent

/-- The paper shorthand `l_max(δ) ≤ δ^{-O(1)}`. -/
def PolynomialListBound (lMax : ℝ → ℝ) : Prop :=
  Nonempty (PolynomialListBoundWitness lMax)

/--
Explicit witness that a natural-valued three-parameter function is bounded by a
fixed polynomial in its arguments.

This is used for the polynomial `q(k, log d, Δ)` in Lemmas 9.3 and 9.5.  The
separate positivity field records the paper's use of `q` as a degree multiplier.
-/
structure NatTernaryPolynomialBoundWitness (q : ℕ → ℕ → ℕ → ℕ) where
  constant : ℝ
  exponent : ℝ
  constant_pos : 0 < constant
  exponent_nonneg : 0 ≤ exponent
  positive : ∀ k logd Delta : ℕ, 0 < q k logd Delta
  bound :
    ∀ k logd Delta : ℕ,
      ((q k logd Delta : ℕ) : ℝ) ≤
        constant *
          Real.rpow (((1 + k + logd + Delta : ℕ) : ℝ)) exponent

/-- The paper shorthand that `q(k, log d, Δ)` is polynomially bounded. -/
def NatTernaryPolynomialBound (q : ℕ → ℕ → ℕ → ℕ) : Prop :=
  Nonempty (NatTernaryPolynomialBoundWitness q)

/-- The pair `(δ_min, l_max)` attached to an LDRC construction. -/
structure LDRCQuality where
  deltaMin : ℝ
  listMax : ListBoundProfile
  deltaMin_pos : 0 < deltaMin
  deltaMin_lt_one : deltaMin < 1

/-- Definition 6.9: a generic decoded-alphabet evaluation graph with a read relation. -/
structure GenericComposableEvaluationGraph
    (D SigmaA SigmaB : FunctionDomain) where
  graph : ComposableConstraintGraph SigmaA SigmaB
  read : graph.Edge → SigmaA.Decoded → SigmaB.Decoded → D.Decoded → Prop

namespace GenericComposableEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain}

/-- Edge satisfaction under global decoded assignments. -/
def SatisfiesEdgeUnder (G : GenericComposableEvaluationGraph D SigmaA SigmaB)
    (CA : G.graph.A → SigmaA.Decoded) (CB : G.graph.B → SigmaB.Decoded)
    (e : G.graph.Edge) : Prop :=
  G.graph.SatisfiesEdgeUnder CA CB e

/-- Edge reading under global decoded assignments. -/
def ReadsUnder (G : GenericComposableEvaluationGraph D SigmaA SigmaB)
    (CA : G.graph.A → SigmaA.Decoded) (CB : G.graph.B → SigmaB.Decoded)
    (e : G.graph.Edge) (f : D.Decoded) : Prop :=
  G.read e (CA (G.graph.left e)) (CB (G.graph.right e)) f

end GenericComposableEvaluationGraph

namespace LeftComposableEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/-- The generic read-relation view induced by a left composable evaluator. -/
def toGeneric (G : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple) :
    GenericComposableEvaluationGraph D SigmaA SigmaB where
  graph := G.graph
  read := fun e sigmaA sigmaB f => G.EdgeReads e sigmaA sigmaB f

end LeftComposableEvaluationGraph

namespace RightComposableEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/-- The generic read-relation view induced by a right composable evaluator. -/
def toGeneric (G : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple) :
    GenericComposableEvaluationGraph D SigmaA SigmaB where
  graph := G.graph
  read := fun e sigmaA sigmaB f => G.EdgeReads e sigmaA sigmaB f

end RightComposableEvaluationGraph

namespace LeftTuplePointEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/-- The generic read-relation view induced by a left tuple-point evaluator. -/
def toGeneric (G : LeftTuplePointEvaluationGraph D SigmaA SigmaB k N tuple) :
    GenericComposableEvaluationGraph D SigmaA SigmaB where
  graph := G.base.graph
  read := fun e sigmaA sigmaB f => G.EdgeReads e sigmaA sigmaB f

end LeftTuplePointEvaluationGraph

namespace RightTuplePointEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/-- The generic read-relation view induced by a right tuple-point evaluator. -/
def toGeneric (G : RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple) :
    GenericComposableEvaluationGraph D SigmaA SigmaB where
  graph := G.base.graph
  read := fun e sigmaA sigmaB f => G.EdgeReads e sigmaA sigmaB f

end RightTuplePointEvaluationGraph

/--
Definition 6.10: a generic composable bipartite LDRC.

The paper's `O(δ)` error term is recorded as a positive instance constant.
The encoding uses encoded alphabet-domain assignments, coerced into decoded
assignments for satisfaction/reading.
-/
structure GenericLDRC (D : FunctionDomain) where
  SigmaA : FunctionDomain
  SigmaB : FunctionDomain
  evalGraph : GenericComposableEvaluationGraph D SigmaA SigmaB
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  encoding :
    ∀ f : D.Encoded,
      ∃ (CA : evalGraph.graph.A → SigmaA.Encoded)
        (CB : evalGraph.graph.B → SigmaB.Encoded),
        ∀ e : evalGraph.graph.Edge,
          evalGraph.SatisfiesEdgeUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded SigmaB (CB b)) e ∧
            evalGraph.ReadsUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded SigmaB (CB b)) e
              (FunctionDomain.encodedToDecoded D f)
  listDecoding :
    ∀ (CB : evalGraph.graph.B → SigmaB.Decoded) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List D.Decoded,
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : evalGraph.graph.A → SigmaA.Decoded,
              @Probability.eventProb evalGraph.graph.Edge evalGraph.graph.fintypeEdge
                (fun e : evalGraph.graph.Edge =>
                  evalGraph.SatisfiesEdgeUnder CA CB e ∧
                    ∀ f, f ∈ messages → ¬ evalGraph.ReadsUnder CA CB e f)
                ≤ soundnessConstant * δ

namespace GenericLDRC

/-- The graph size `|A| + |B| + |E|` from the paper's size convention. -/
def graphSize (C : GenericLDRC D) : ℕ :=
  @Fintype.card C.evalGraph.graph.A C.evalGraph.graph.fintypeA +
    @Fintype.card C.evalGraph.graph.B C.evalGraph.graph.fintypeB +
      @Fintype.card C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge

end GenericLDRC

/--
A left-reader LDRC, keeping the left-evaluator structure from Definition 6.5
instead of erasing it to a generic read relation.
-/
structure LeftReaderLDRC
    (D : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  SigmaA : FunctionDomain
  SigmaB : FunctionDomain
  evalGraph : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  encoding :
    ∀ f : D.Encoded,
      ∃ (CA : evalGraph.graph.A → SigmaA.Encoded)
        (CB : evalGraph.graph.B → SigmaB.Encoded),
        ∀ e : evalGraph.graph.Edge,
          evalGraph.graph.SatisfiesEdgeUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded SigmaB (CB b)) e ∧
            evalGraph.EdgeReadsUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded SigmaB (CB b)) e
              (FunctionDomain.encodedToDecoded D f)
  listDecoding :
    ∀ (CB : evalGraph.graph.B → SigmaB.Decoded) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List D.Decoded,
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : evalGraph.graph.A → SigmaA.Decoded,
              @Probability.eventProb evalGraph.graph.Edge evalGraph.graph.fintypeEdge
                (fun e : evalGraph.graph.Edge =>
                  evalGraph.graph.SatisfiesEdgeUnder CA CB e ∧
                    ∀ f, f ∈ messages → ¬ evalGraph.EdgeReadsUnder CA CB e f)
                ≤ soundnessConstant * δ

namespace LeftReaderLDRC

variable {D : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- The generic LDRC view induced by a structured left reader. -/
def toGeneric (C : LeftReaderLDRC D k N tuple) : GenericLDRC D where
  SigmaA := C.SigmaA
  SigmaB := C.SigmaB
  evalGraph := C.evalGraph.toGeneric
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, CB, ?_⟩
    intro e
    exact h e
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.listDecoding CB hδ hδ_lt with ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    exact hsound CA

/-- The graph size `|A| + |B| + |E|` from the paper's size convention. -/
def graphSize (C : LeftReaderLDRC D k N tuple) : ℕ :=
  @Fintype.card C.evalGraph.graph.A C.evalGraph.graph.fintypeA +
    @Fintype.card C.evalGraph.graph.B C.evalGraph.graph.fintypeB +
      @Fintype.card C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge

end LeftReaderLDRC

/--
The tuple-independent structure from Definition 6.2.5 for a left-reader
construction algorithm: fixed vertex sets, fixed label set, fixed alphabet
domains, and a fixed tuple associator on the evaluating `A` side.
-/
structure UniformLeftReaderStructure
    (D : FunctionDomain) (k N : ℕ) where
  SigmaA : FunctionDomain
  SigmaB : FunctionDomain
  A : Type
  B : Type
  Omega : Type
  fintypeA : Fintype A
  fintypeB : Fintype B
  fintypeOmega : Fintype Omega
  decEqA : DecidableEq A
  decEqB : DecidableEq B
  tupleIndex : A → Fin N
  tupleMultiplicity : ℕ
  tupleMultiplicity_pos : 0 < tupleMultiplicity
  tupleIndex_regular :
    ∀ i : Fin N, Fintype.card {a : A // tupleIndex a = i} = tupleMultiplicity

namespace UniformLeftReaderStructure

attribute [instance] fintypeA fintypeB fintypeOmega decEqA decEqB

end UniformLeftReaderStructure

/--
The tuple-independent maps from Definition 6.2.5: the right-side encoder and
the list decoder are independent of the input tuple collection, while the
left-side encoder may depend on that collection.
-/
structure UniformLeftReaderMaps
    (D : FunctionDomain) (k N : ℕ)
    (U : UniformLeftReaderStructure D k N) where
  rightEncoder : D.Encoded → U.B → U.SigmaB.Encoded
  leftEncoder :
    (Fin N → Fin k → D.Point) → D.Encoded → U.A → U.SigmaA.Encoded
  listDecoder : (U.B → U.SigmaB.Decoded) → ℝ → List D.Decoded

/--
A left-reader output whose structure is uniform over all tuple collections.
Only the edge set, constraints, projections, and evaluation map are allowed to
depend on the concrete input tuples.
-/
structure UniformLeftReaderLDRC
    (D : FunctionDomain) (k N : ℕ)
    (U : UniformLeftReaderStructure D k N)
    (tuple : Fin N → Fin k → D.Point) where
  Edge : Type
  fintypeEdge : Fintype Edge
  left : Edge → U.A
  right : Edge → U.B
  sat : U.A → U.SigmaA.Decoded → Prop
  label : Edge → U.Omega
  proj : U.A → U.SigmaA.Decoded → U.Omega → U.SigmaB.Decoded
  eval : U.A → U.SigmaA.Decoded → Fin k → D.Value
  evaluatorDegree : ℕ
  evaluatorDegree_eq :
    ∀ a : U.A, Fintype.card {e : Edge // left e = a} = evaluatorDegree
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  encoding :
    ∀ f : D.Encoded,
      ∃ (CA : U.A → U.SigmaA.Encoded)
        (CB : U.B → U.SigmaB.Encoded),
        ∀ e : Edge,
          (sat (left e)
              (FunctionDomain.encodedToDecoded U.SigmaA (CA (left e))) ∧
            proj (left e)
                (FunctionDomain.encodedToDecoded U.SigmaA (CA (left e)))
                (label e) =
              FunctionDomain.encodedToDecoded U.SigmaB (CB (right e))) ∧
            (∀ j : Fin k,
              eval (left e)
                  (FunctionDomain.encodedToDecoded U.SigmaA (CA (left e))) j =
                (FunctionDomain.encodedToDecoded D f).1
                  (tuple (U.tupleIndex (left e)) j))
  listDecoding :
    ∀ (CB : U.B → U.SigmaB.Decoded) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List D.Decoded,
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : U.A → U.SigmaA.Decoded,
              @Probability.eventProb Edge fintypeEdge
                (fun e : Edge =>
                  (sat (left e) (CA (left e)) ∧
                    proj (left e) (CA (left e)) (label e) = CB (right e)) ∧
                    ∀ f, f ∈ messages →
                      ¬ ∀ j : Fin k,
                        eval (left e) (CA (left e)) j =
                          f.1 (tuple (U.tupleIndex (left e)) j))
                ≤ soundnessConstant * δ

namespace UniformLeftReaderLDRC

variable {D : FunctionDomain} {k N : ℕ}
variable {U : UniformLeftReaderStructure D k N}
variable {tuple : Fin N → Fin k → D.Point}

/-- The decoded-alphabet constraint graph carried by a uniform left-reader output. -/
def constraintGraph (C : UniformLeftReaderLDRC D k N U tuple) :
    ComposableConstraintGraph U.SigmaA U.SigmaB where
  A := U.A
  B := U.B
  Edge := C.Edge
  Omega := U.Omega
  fintypeA := U.fintypeA
  fintypeB := U.fintypeB
  fintypeEdge := C.fintypeEdge
  fintypeOmega := U.fintypeOmega
  decEqA := U.decEqA
  decEqB := U.decEqB
  left := C.left
  right := C.right
  sat := C.sat
  label := C.label
  proj := C.proj

/-- The left degree of a fixed uniform `A` vertex in a concrete output. -/
def leftDegreeAt (C : UniformLeftReaderLDRC D k N U tuple) (a : U.A) : ℕ :=
  by
    classical
    letI := C.fintypeEdge
    exact Fintype.card {e : C.Edge // C.left e = a}

/-- The right degree of a fixed uniform `B` vertex in a concrete output. -/
def rightDegreeAt (C : UniformLeftReaderLDRC D k N U tuple) (b : U.B) : ℕ :=
  by
    classical
    letI := C.fintypeEdge
    exact Fintype.card {e : C.Edge // C.right e = b}

/-- The graph size `|A| + |B| + |E|` from the paper's size convention. -/
def graphSize (C : UniformLeftReaderLDRC D k N U tuple) : ℕ :=
  @Fintype.card U.A U.fintypeA +
    @Fintype.card U.B U.fintypeB +
      @Fintype.card C.Edge C.fintypeEdge

/-- Forget the uniform-family wrapper and view the output as an ordinary left reader. -/
def toLeftReader (C : UniformLeftReaderLDRC D k N U tuple) :
    LeftReaderLDRC D k N tuple where
  SigmaA := U.SigmaA
  SigmaB := U.SigmaB
  evalGraph := {
    graph := C.constraintGraph
    tupleIndex := U.tupleIndex
    eval := C.eval
    evaluatorDegree := C.evaluatorDegree
    tupleMultiplicity := U.tupleMultiplicity
    tupleMultiplicity_pos := U.tupleMultiplicity_pos
    evaluatorDegree_eq := C.evaluatorDegree_eq
    tupleIndex_regular := U.tupleIndex_regular
  }
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    exact ⟨CA, CB, h⟩
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.listDecoding CB hδ hδ_lt with ⟨messages, hlen, hsound⟩
    exact ⟨messages, hlen, hsound⟩

end UniformLeftReaderLDRC

/--
A left-reader LDRC reducing a source domain to a target domain.  The right
alphabet is the target domain, so the RM-LR construction statement keeps the
target Reed-Muller domain visible.
-/
structure LeftTargetReaderLDRC
    (D Target : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  SigmaA : FunctionDomain
  evalGraph : LeftComposableEvaluationGraph D SigmaA Target k N tuple
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  encoding :
    ∀ f : D.Encoded,
      ∃ (CA : evalGraph.graph.A → SigmaA.Encoded)
        (CB : evalGraph.graph.B → Target.Encoded),
        ∀ e : evalGraph.graph.Edge,
          evalGraph.graph.SatisfiesEdgeUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded Target (CB b)) e ∧
            evalGraph.EdgeReadsUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded Target (CB b)) e
              (FunctionDomain.encodedToDecoded D f)
  listDecoding :
    ∀ (CB : evalGraph.graph.B → Target.Decoded) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List D.Decoded,
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : evalGraph.graph.A → SigmaA.Decoded,
              @Probability.eventProb evalGraph.graph.Edge evalGraph.graph.fintypeEdge
                (fun e : evalGraph.graph.Edge =>
                  evalGraph.graph.SatisfiesEdgeUnder CA CB e ∧
                    ∀ f, f ∈ messages → ¬ evalGraph.EdgeReadsUnder CA CB e f)
                ≤ soundnessConstant * δ

namespace LeftTargetReaderLDRC

variable {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- The generic LDRC view induced by a structured left target reader. -/
def toGeneric (C : LeftTargetReaderLDRC D Target k N tuple) : GenericLDRC D where
  SigmaA := C.SigmaA
  SigmaB := Target
  evalGraph := C.evalGraph.toGeneric
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, CB, ?_⟩
    intro e
    exact h e
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.listDecoding CB hδ hδ_lt with ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    exact hsound CA

/-- The graph size `|A| + |B| + |E|` from the paper's size convention. -/
def graphSize (C : LeftTargetReaderLDRC D Target k N tuple) : ℕ :=
  @Fintype.card C.evalGraph.graph.A C.evalGraph.graph.fintypeA +
    @Fintype.card C.evalGraph.graph.B C.evalGraph.graph.fintypeB +
      @Fintype.card C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge

/-- **§12 power-reduction alphabet substitution (Lemma 8.4).**

Retarget an RM-LR's A-side alphabet `Σ_A` (`= C.SigmaA`, the reduced RM domain `𝒟₁`) to a
new domain `new` (`= 𝒟₂`, the power-reduced domain) via the §12 polynomial-substitution
embedding, represented here by its decoding action `φdec : new.Decoded → old.Decoded` and its
encoding action `φenc : old.Encoded → new.Encoded`.  The graph carriers, `sat`, `proj`,
`eval`, label and edge structure are inherited verbatim, with `sat`/`proj`/`eval` precomposed
by `φdec` so the new reader reads a `𝒟₂` polynomial by first mapping it back to the `𝒟₁`
polynomial the §10 graph understands.

The two §12 facts feeding the analysis are:

* `hφ` — the **codeword round-trip** `φdec (encode (φenc g)) = encode g` (Prop 12.1 encoding
  direction: every `𝒟₁` codeword `Q = C_A(a)` lifts to the multilinear `𝒟₂` codeword
  `Q_φ = (φenc g)` with `Q ≡ Q_φ ∘ φ`).  This is the only §12 fact `encoding` needs.
* The list-decoding bound transports for **free** by definitional precomposition (Prop 12.1
  list-decoding direction): the substituted bad event under `CA'` is `C`'s bad event under
  `fun a => φdec (CA' a)`, so no hypothesis on φ is required there.

`hφ` is a property of the **concrete** power-substitution embedding (see
`substSigmaA_reedMuller`, which constructs `φdec`/`φenc` from `MvPolynomial.aeval` and
proves `hφ`). Here it is a hypothesis of the generic retargeting operation, discharged by the
concrete instance. -/
noncomputable def substSigmaA (C : LeftTargetReaderLDRC D Target k N tuple)
    (new : FunctionDomain) (φdec : new.Decoded → C.SigmaA.Decoded)
    (φenc : C.SigmaA.Encoded → new.Encoded)
    (hφ : ∀ g : C.SigmaA.Encoded,
        φdec (new.encodedToDecoded (φenc g)) = C.SigmaA.encodedToDecoded g) :
    LeftTargetReaderLDRC D Target k N tuple where
  SigmaA := new
  evalGraph :=
    { graph :=
        { A := C.evalGraph.graph.A
          B := C.evalGraph.graph.B
          Edge := C.evalGraph.graph.Edge
          Omega := C.evalGraph.graph.Omega
          fintypeA := C.evalGraph.graph.fintypeA
          fintypeB := C.evalGraph.graph.fintypeB
          fintypeEdge := C.evalGraph.graph.fintypeEdge
          fintypeOmega := C.evalGraph.graph.fintypeOmega
          decEqA := C.evalGraph.graph.decEqA
          decEqB := C.evalGraph.graph.decEqB
          left := C.evalGraph.graph.left
          right := C.evalGraph.graph.right
          sat := fun a σ => C.evalGraph.graph.sat a (φdec σ)
          label := C.evalGraph.graph.label
          proj := fun a σ ξ => C.evalGraph.graph.proj a (φdec σ) ξ }
      tupleIndex := C.evalGraph.tupleIndex
      eval := fun a σ j => C.evalGraph.eval a (φdec σ) j
      evaluatorDegree := C.evalGraph.evaluatorDegree
      tupleMultiplicity := C.evalGraph.tupleMultiplicity
      tupleMultiplicity_pos := C.evalGraph.tupleMultiplicity_pos
      evaluatorDegree_eq := C.evalGraph.evaluatorDegree_eq
      tupleIndex_regular := C.evalGraph.tupleIndex_regular }
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  -- §12 encoding transport (Prop 12.1 encoding direction / Lemma 12.2): lift each `𝒟₁` codeword
  -- `C_A(a)` to the `𝒟₂` codeword `φenc (C_A a)`.  The graph's `sat'/proj'/eval'` are
  -- `old ∘ φdec`, and `hφ` rewrites `φdec (encode (φenc g)) = encode g`, collapsing the
  -- substituted sat/reads to `C`'s original sat/reads, which hold by `C.encoding`.
  encoding := by
    intro f
    obtain ⟨CA, CB, h⟩ := C.encoding f
    refine ⟨fun a => φenc (CA a), CB, fun e => ?_⟩
    have hrw : ∀ a, φdec (new.encodedToDecoded (φenc (CA a)))
        = C.SigmaA.encodedToDecoded (CA a) := fun a => hφ (CA a)
    obtain ⟨hsat, hreads⟩ := h e
    refine ⟨?_, ?_⟩
    · show C.evalGraph.graph.SatisfiesEdge e
        (φdec (new.encodedToDecoded (φenc (CA _)))) _
      rw [hrw]; exact hsat
    · show C.evalGraph.VertexReads _ (φdec (new.encodedToDecoded (φenc (CA _)))) _
      rw [hrw]; exact hreads
  -- §12 list-decoding transport (Prop 12.1 / Lemma 12.2): the substituted graph's
  -- `sat'/proj'/eval'` are `old ∘ φdec` by construction, so the bad-event predicate under any
  -- `CA' : A → new.Decoded` is *definitionally equal* to `C`'s bad-event predicate under
  -- `fun a => φdec (CA' a)`. Hence `C.listDecoding`'s bound transports verbatim; no hypothesis
  -- on φ is needed here.
  listDecoding := by
    intro CB δ hδ hδ'
    obtain ⟨messages, hlen, hsound⟩ := C.listDecoding CB hδ hδ'
    exact ⟨messages, hlen, fun CA => hsound (fun a => φdec (CA a))⟩

end LeftTargetReaderLDRC

/--
A left+point-reader LDRC reducing a source domain to a target domain, retaining
the point-evaluation structure required by Lemma 8.1 and the point-variant
transformations.
-/
structure LeftPointReaderLDRC
    (D Target : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  SigmaA : FunctionDomain
  evalGraph : LeftTuplePointEvaluationGraph D SigmaA Target k N tuple
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  encoding :
    ∀ f : D.Encoded,
      ∃ (CA : evalGraph.base.graph.A → SigmaA.Encoded)
        (CB : evalGraph.base.graph.B → Target.Encoded),
        ∀ e : evalGraph.base.graph.Edge,
          evalGraph.base.graph.SatisfiesEdgeUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded Target (CB b)) e ∧
            evalGraph.EdgeReadsUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded Target (CB b)) e
              (FunctionDomain.encodedToDecoded D f)
  listDecoding :
    ∀ (CB : evalGraph.base.graph.B → Target.Decoded) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List D.Decoded,
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : evalGraph.base.graph.A → SigmaA.Decoded,
              @Probability.eventProb evalGraph.base.graph.Edge evalGraph.base.graph.fintypeEdge
                (fun e : evalGraph.base.graph.Edge =>
                  evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
                    ∀ f, f ∈ messages → ¬ evalGraph.EdgeReadsUnder CA CB e f)
                ≤ soundnessConstant * δ

namespace LeftPointReaderLDRC

variable {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- The generic LDRC view induced by a structured left+point reader. -/
def toGeneric (C : LeftPointReaderLDRC D Target k N tuple) : GenericLDRC D where
  SigmaA := C.SigmaA
  SigmaB := Target
  evalGraph := C.evalGraph.toGeneric
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, CB, ?_⟩
    intro e
    exact h e
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.listDecoding CB hδ hδ_lt with ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    exact hsound CA

/-- The graph size `|A| + |B| + |E|` from the paper's size convention. -/
def graphSize (C : LeftPointReaderLDRC D Target k N tuple) : ℕ :=
  @Fintype.card C.evalGraph.base.graph.A C.evalGraph.base.graph.fintypeA +
    @Fintype.card C.evalGraph.base.graph.B C.evalGraph.base.graph.fintypeB +
      @Fintype.card C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge

/--
**Forgetful map RM-LPR ⟹ RM-LR.**  A left+point reader is, in particular, a left
target reader once the point-evaluation read is dropped from the edge-reads
predicate.  The underlying composable graph is `C.evalGraph.base` (unchanged), so
`SigmaA`, `quality`, `soundnessConstant`, and the graph size are all defeq-preserved.

- `encoding`: the point reader proves the stronger conjunction
  `base.EdgeReadsUnder ∧ PointVertexReads`; drop the second conjunct.
- `listDecoding`: the target-reader bad event `SatisfiesEdgeUnder ∧
  (∀ f, ¬ base.EdgeReadsUnder)` *implies* the point-reader bad event
  `SatisfiesEdgeUnder ∧ (∀ f, ¬(base.EdgeReadsUnder ∧ PointVertexReads))`, because
  `¬ base.EdgeReadsUnder → ¬(base.EdgeReadsUnder ∧ _)`.  Hence its `eventProb` is
  `≤` the point reader's bound by `Probability.eventProb_mono`.  This is the one
  non-`rfl` step; no new soundness is introduced. -/
def toTargetReader (C : LeftPointReaderLDRC D Target k N tuple) :
    LeftTargetReaderLDRC D Target k N tuple where
  SigmaA := C.SigmaA
  evalGraph := C.evalGraph.base
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    exact ⟨CA, CB, fun e => ⟨(h e).1, (h e).2.1⟩⟩
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.listDecoding CB hδ hδ_lt with ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    refine le_trans (Probability.eventProb_mono ?_) (hsound CA)
    intro e he
    refine ⟨he.1, ?_⟩
    intro g hg hbad
    exact he.2 g hg hbad.1

/--
**Forgetful map with a relaxed (larger) `δ_min`.**  Same as `toTargetReader`, but
the quality is replaced by `Q` with a strictly weaker error threshold `Q.deltaMin ≥
C.quality.deltaMin` and the same list-bound profile.  The list-decoding clause still
holds because the precondition `Q.deltaMin ≤ δ` is *stronger*, hence implies
`C.quality.deltaMin ≤ δ`, so the point reader's clause applies verbatim.

This is exactly the Lemma 8.2 situation: the subfield RM-LR reader is the §10
RM-LPR reader at the displayed (larger) threshold `rmLeftReaderDeltaMin`
(`1/|K|` in place of `1/|F|`), which dominates the §10 internal threshold
`rmLeftPointReaderDeltaMin` since `|K| ≤ |F|`. -/
def toTargetReaderWithQuality (C : LeftPointReaderLDRC D Target k N tuple)
    (Q : LDRCQuality) (hlist : Q.listMax = C.quality.listMax)
    (hdom : C.quality.deltaMin ≤ Q.deltaMin) :
    LeftTargetReaderLDRC D Target k N tuple where
  SigmaA := C.SigmaA
  evalGraph := C.evalGraph.base
  quality := Q
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    exact ⟨CA, CB, fun e => ⟨(h e).1, (h e).2.1⟩⟩
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.listDecoding CB (le_trans hdom hδ) hδ_lt with ⟨messages, hlen, hsound⟩
    refine ⟨messages, by rw [hlist]; exact hlen, ?_⟩
    intro CA
    refine le_trans (Probability.eventProb_mono ?_) (hsound CA)
    intro e he
    refine ⟨he.1, ?_⟩
    intro g hg hbad
    exact he.2 g hg hbad.1

/-- **§12 power-reduction alphabet substitution (point variant, Lemma 8.4(2)).**

The RM-LPR analogue of `LeftTargetReaderLDRC.substSigmaA`.  Retarget a left+point reader's
A-side alphabet `Σ_A` (`= C.SigmaA`) to a new domain `new` via the §12 polynomial-substitution
embedding `φdec : new.Decoded → old.Decoded` / `φenc : old.Encoded → new.Encoded`, precomposing
`sat`/`proj`/`eval` on the underlying composable base graph with `φdec`.  The point-evaluation
data (`point`, `evalPoint`, `pointDegree`, `pointMultiplicity`, the regularity laws) is carried
verbatim, since `evalPoint : B → SigmaB.Decoded → D.Value` does not depend on `Σ_A`.

The same two §12 facts feed the analysis as in the target-reader case: the codeword round-trip
`hφ` (the only hypothesis) handles `encoding`, and the list-decoding bound transports for free by
definitional precomposition.  The point-side `PointVertexReads` conjunct is unaffected by the
substitution, so it carries through unchanged in both directions. -/
noncomputable def substSigmaA (C : LeftPointReaderLDRC D Target k N tuple)
    (new : FunctionDomain) (φdec : new.Decoded → C.SigmaA.Decoded)
    (φenc : C.SigmaA.Encoded → new.Encoded)
    (hφ : ∀ g : C.SigmaA.Encoded,
        φdec (new.encodedToDecoded (φenc g)) = C.SigmaA.encodedToDecoded g) :
    LeftPointReaderLDRC D Target k N tuple where
  SigmaA := new
  evalGraph :=
    { base :=
        { graph :=
            { A := C.evalGraph.base.graph.A
              B := C.evalGraph.base.graph.B
              Edge := C.evalGraph.base.graph.Edge
              Omega := C.evalGraph.base.graph.Omega
              fintypeA := C.evalGraph.base.graph.fintypeA
              fintypeB := C.evalGraph.base.graph.fintypeB
              fintypeEdge := C.evalGraph.base.graph.fintypeEdge
              fintypeOmega := C.evalGraph.base.graph.fintypeOmega
              decEqA := C.evalGraph.base.graph.decEqA
              decEqB := C.evalGraph.base.graph.decEqB
              left := C.evalGraph.base.graph.left
              right := C.evalGraph.base.graph.right
              sat := fun a σ => C.evalGraph.base.graph.sat a (φdec σ)
              label := C.evalGraph.base.graph.label
              proj := fun a σ ξ => C.evalGraph.base.graph.proj a (φdec σ) ξ }
          tupleIndex := C.evalGraph.base.tupleIndex
          eval := fun a σ j => C.evalGraph.base.eval a (φdec σ) j
          evaluatorDegree := C.evalGraph.base.evaluatorDegree
          tupleMultiplicity := C.evalGraph.base.tupleMultiplicity
          tupleMultiplicity_pos := C.evalGraph.base.tupleMultiplicity_pos
          evaluatorDegree_eq := C.evalGraph.base.evaluatorDegree_eq
          tupleIndex_regular := C.evalGraph.base.tupleIndex_regular }
      point := C.evalGraph.point
      evalPoint := C.evalGraph.evalPoint
      pointDegree := C.evalGraph.pointDegree
      pointMultiplicity := C.evalGraph.pointMultiplicity
      pointMultiplicity_pos := C.evalGraph.pointMultiplicity_pos
      pointDegree_eq := C.evalGraph.pointDegree_eq
      point_regular := C.evalGraph.point_regular }
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    obtain ⟨CA, CB, h⟩ := C.encoding f
    refine ⟨fun a => φenc (CA a), CB, fun e => ?_⟩
    have hrw : ∀ a, φdec (new.encodedToDecoded (φenc (CA a)))
        = C.SigmaA.encodedToDecoded (CA a) := fun a => hφ (CA a)
    obtain ⟨hsat, hreads, hpt⟩ := h e
    refine ⟨?_, ?_, ?_⟩
    · show C.evalGraph.base.graph.SatisfiesEdge e
        (φdec (new.encodedToDecoded (φenc (CA _)))) _
      rw [hrw]; exact hsat
    · show C.evalGraph.base.VertexReads _ (φdec (new.encodedToDecoded (φenc (CA _)))) _
      rw [hrw]; exact hreads
    · exact hpt
  listDecoding := by
    intro CB δ hδ hδ'
    obtain ⟨messages, hlen, hsound⟩ := C.listDecoding CB hδ hδ'
    exact ⟨messages, hlen, fun CA => hsound (fun a => φdec (CA a))⟩

end LeftPointReaderLDRC

/--
A right-reader LDRC reducing a source domain to a target domain.  The right
alphabet is the target domain, so the tuple evaluation data needed by RM-RR
composition remains available.
-/
structure RightReaderLDRC
    (D Target : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  SigmaA : FunctionDomain
  evalGraph : RightComposableEvaluationGraph D SigmaA Target k N tuple
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  encoding :
    ∀ f : D.Encoded,
      ∃ (CA : evalGraph.graph.A → SigmaA.Encoded)
        (CB : evalGraph.graph.B → Target.Encoded),
        ∀ e : evalGraph.graph.Edge,
          evalGraph.graph.SatisfiesEdgeUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded Target (CB b)) e ∧
            evalGraph.EdgeReadsUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded Target (CB b)) e
              (FunctionDomain.encodedToDecoded D f)
  listDecoding :
    ∀ (CB : evalGraph.graph.B → Target.Decoded) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List D.Decoded,
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : evalGraph.graph.A → SigmaA.Decoded,
              @Probability.eventProb evalGraph.graph.Edge evalGraph.graph.fintypeEdge
                (fun e : evalGraph.graph.Edge =>
                  evalGraph.graph.SatisfiesEdgeUnder CA CB e ∧
                    ∀ f, f ∈ messages → ¬ evalGraph.EdgeReadsUnder CA CB e f)
                ≤ soundnessConstant * δ

namespace RightReaderLDRC

variable {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- The generic LDRC view induced by a structured right reader. -/
def toGeneric (C : RightReaderLDRC D Target k N tuple) : GenericLDRC D where
  SigmaA := C.SigmaA
  SigmaB := Target
  evalGraph := C.evalGraph.toGeneric
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, CB, ?_⟩
    intro e
    exact h e
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.listDecoding CB hδ hδ_lt with ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    exact hsound CA

/-- The graph size `|A| + |B| + |E|` from the paper's size convention. -/
def graphSize (C : RightReaderLDRC D Target k N tuple) : ℕ :=
  @Fintype.card C.evalGraph.graph.A C.evalGraph.graph.fintypeA +
    @Fintype.card C.evalGraph.graph.B C.evalGraph.graph.fintypeB +
      @Fintype.card C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge

end RightReaderLDRC

/--
A right+point-reader LDRC reducing a source domain to a target domain, retaining
the point-evaluation structure required by Lemma 8.8 / Lemma 16.1.
-/
structure RightPointReaderLDRC
    (D Target : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  SigmaA : FunctionDomain
  evalGraph : RightTuplePointEvaluationGraph D SigmaA Target k N tuple
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  encoding :
    ∀ f : D.Encoded,
      ∃ (CA : evalGraph.base.graph.A → SigmaA.Encoded)
        (CB : evalGraph.base.graph.B → Target.Encoded),
        ∀ e : evalGraph.base.graph.Edge,
          evalGraph.base.graph.SatisfiesEdgeUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded Target (CB b)) e ∧
            evalGraph.EdgeReadsUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded Target (CB b)) e
              (FunctionDomain.encodedToDecoded D f)
  listDecoding :
    ∀ (CB : evalGraph.base.graph.B → Target.Decoded) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List D.Decoded,
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : evalGraph.base.graph.A → SigmaA.Decoded,
              @Probability.eventProb evalGraph.base.graph.Edge evalGraph.base.graph.fintypeEdge
                (fun e : evalGraph.base.graph.Edge =>
                  evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
                    ∀ f, f ∈ messages → ¬ evalGraph.EdgeReadsUnder CA CB e f)
                ≤ soundnessConstant * δ

namespace RightPointReaderLDRC

variable {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- The generic LDRC view induced by a structured right+point reader. -/
def toGeneric (C : RightPointReaderLDRC D Target k N tuple) : GenericLDRC D where
  SigmaA := C.SigmaA
  SigmaB := Target
  evalGraph := C.evalGraph.toGeneric
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, CB, ?_⟩
    intro e
    exact h e
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.listDecoding CB hδ hδ_lt with ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    exact hsound CA

/-- The graph size `|A| + |B| + |E|` from the paper's size convention. -/
def graphSize (C : RightPointReaderLDRC D Target k N tuple) : ℕ :=
  @Fintype.card C.evalGraph.base.graph.A C.evalGraph.base.graph.fintypeA +
    @Fintype.card C.evalGraph.base.graph.B C.evalGraph.base.graph.fintypeB +
      @Fintype.card C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge

end RightPointReaderLDRC

/--
Definition 6.12: an edge-reading bipartite LDRC.

Here the hard-wired tuple is attached to the edge itself, and the edge reads a
decoded message by evaluating its `A`-endpoint decoded assignment on that tuple.
-/
structure EdgeReadingLDRC
    (D : FunctionDomain) (k N : ℕ) (tuple : Fin N → Fin k → D.Point) where
  SigmaA : FunctionDomain
  SigmaB : FunctionDomain
  graph : ComposableConstraintGraph SigmaA SigmaB
  tupleIndex : graph.Edge → Fin N
  tupleMultiplicity : ℕ
  tupleMultiplicity_pos : 0 < tupleMultiplicity
  tupleIndex_regular :
    ∀ i : Fin N, Fintype.card {e : graph.Edge // tupleIndex e = i} = tupleMultiplicity
  eval : graph.Edge → SigmaA.Decoded → Fin k → D.Value
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  completeness :
    ∀ f : D.Encoded,
      ∃ (CA : graph.A → SigmaA.Encoded) (CB : graph.B → SigmaB.Encoded),
        ∀ e : graph.Edge,
          graph.SatisfiesEdgeUnder
              (fun a => FunctionDomain.encodedToDecoded SigmaA (CA a))
              (fun b => FunctionDomain.encodedToDecoded SigmaB (CB b)) e ∧
            ∀ j : Fin k,
              eval e (FunctionDomain.encodedToDecoded SigmaA (CA (graph.left e))) j =
                f.1 (tuple (tupleIndex e) j)
  soundness :
    ∀ (CB : graph.B → SigmaB.Decoded) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List D.Decoded,
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : graph.A → SigmaA.Decoded,
              @Probability.eventProb graph.Edge graph.fintypeEdge
                (fun e : graph.Edge =>
                  graph.SatisfiesEdgeUnder CA CB e ∧
                    ∀ f, f ∈ messages →
                      ¬ ∀ j : Fin k,
                        eval e (CA (graph.left e)) j = f.1 (tuple (tupleIndex e) j))
                ≤ soundnessConstant * δ

namespace EdgeReadingLDRC

variable {D : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- Edge-reading predicate under local decoded endpoint assignments. -/
def Reads (C : EdgeReadingLDRC D k N tuple)
    (e : C.graph.Edge) (sigmaA : C.SigmaA.Decoded) (_sigmaB : C.SigmaB.Decoded)
    (f : D.Decoded) : Prop :=
  ∀ j : Fin k, C.eval e sigmaA j = f.1 (tuple (C.tupleIndex e) j)

/-- Edge-reading predicate under global decoded endpoint assignments. -/
def ReadsUnder (C : EdgeReadingLDRC D k N tuple)
    (CA : C.graph.A → C.SigmaA.Decoded) (CB : C.graph.B → C.SigmaB.Decoded)
    (e : C.graph.Edge) (f : D.Decoded) : Prop :=
  C.Reads e (CA (C.graph.left e)) (CB (C.graph.right e)) f

/-- The generic LDRC view induced by an edge-reading LDRC. -/
def toGeneric (C : EdgeReadingLDRC D k N tuple) : GenericLDRC D where
  SigmaA := C.SigmaA
  SigmaB := C.SigmaB
  evalGraph := {
    graph := C.graph
    read := fun e sigmaA sigmaB f => C.Reads e sigmaA sigmaB f
  }
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    rcases C.completeness f with ⟨CA, CB, h⟩
    refine ⟨CA, CB, ?_⟩
    intro e
    exact h e
  listDecoding := by
    intro CB δ hδ hδ_lt
    rcases C.soundness CB hδ hδ_lt with ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    exact hsound CA

/-- The graph size `|A| + |B| + |E|` from the paper's size convention. -/
def graphSize (C : EdgeReadingLDRC D k N tuple) : ℕ :=
  @Fintype.card C.graph.A C.graph.fintypeA +
    @Fintype.card C.graph.B C.graph.fintypeB +
      @Fintype.card C.graph.Edge C.graph.fintypeEdge

end EdgeReadingLDRC

/--
The binary bipartite LDRC object from Definition 2.2.

The hard-wired tuple collection is `tuple : Fin N → Fin k → Fin n`; each edge
selects one tuple by `tupleIndex`, carries a projection constraint from the
left alphabet to the right alphabet, and evaluates the left label as `k` output
bits.  The soundness field keeps the paper's `O(δ)` as an explicit constant
factor attached to the instance.
-/
structure BinaryBipartiteLDRC
    (n k N : ℕ) (tuple : Fin N → Fin k → Fin n) where
  A : Type*
  B : Type*
  Edge : Type*
  SigmaA : Type*
  SigmaB : Type*
  fintypeA : Fintype A
  fintypeB : Fintype B
  fintypeEdge : Fintype Edge
  fintypeSigmaA : Fintype SigmaA
  fintypeSigmaB : Fintype SigmaB
  decEqA : DecidableEq A
  decEqB : DecidableEq B
  left : Edge → A
  right : Edge → B
  project : Edge → SigmaA → Option SigmaB
  tupleIndex : Edge → Fin N
  eval : Edge → SigmaA → Fin k → Bool
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  leftDegree : ℕ
  rightDegree : ℕ
  tupleMultiplicity : ℕ
  tupleMultiplicity_pos : 0 < tupleMultiplicity
  tupleIndex_regular :
    ∀ i : Fin N, Fintype.card {e : Edge // tupleIndex e = i} = tupleMultiplicity
  leftDegree_eq :
    ∀ a : A, Fintype.card {e : Edge // left e = a} = leftDegree
  rightDegree_eq :
    ∀ b : B, Fintype.card {e : Edge // right e = b} = rightDegree
  completeness :
    ∀ x : Fin n → Bool,
      ∃ (CA : A → SigmaA) (CB : B → SigmaB),
        ∀ e : Edge,
          project e (CA (left e)) = some (CB (right e)) ∧
            ∀ j : Fin k, eval e (CA (left e)) j = x (tuple (tupleIndex e) j)
  soundness :
    ∀ (CB : B → SigmaB) {δ : ℝ},
      quality.deltaMin ≤ δ → δ < 1 →
        ∃ messages : List (Fin n → Bool),
          (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : A → SigmaA,
              @Probability.eventProb Edge fintypeEdge
                  (fun e : Edge =>
                    project e (CA (left e)) = some (CB (right e)) ∧
                      ∀ x, x ∈ messages →
                        ∃ j : Fin k,
                          eval e (CA (left e)) j ≠ x (tuple (tupleIndex e) j))
                ≤ soundnessConstant * δ

namespace BinaryBipartiteLDRC

variable {n k N : ℕ} {tuple : Fin N → Fin k → Fin n}

/-- The graph size `|A| + |B| + |E|` from Definition 2.2. -/
def graphSize (C : BinaryBipartiteLDRC n k N tuple) : ℕ :=
  @Fintype.card C.A C.fintypeA +
    @Fintype.card C.B C.fintypeB +
      @Fintype.card C.Edge C.fintypeEdge

/-- Positive tuple multiplicity makes the explicit edge carrier nonempty when `N > 0`. -/
theorem edge_nonempty_of_tupleCount_pos
    (C : BinaryBipartiteLDRC n k N tuple) (hN : 0 < N) :
    Nonempty C.Edge := by
  classical
  let := C.fintypeEdge
  let i : Fin N := ⟨0, hN⟩
  have hcard := C.tupleIndex_regular i
  have hpos : 0 < Fintype.card {e : C.Edge // C.tupleIndex e = i} := by
    rw [hcard]
    exact C.tupleMultiplicity_pos
  rcases Fintype.card_pos_iff.mp hpos with ⟨e⟩
  exact ⟨e.1⟩

/--
The explicit multigraph Label-Cover instance underlying a binary bipartite LDRC.

The edge carrier is `C.Edge`, so parallel edges and edge-dependent projections are
preserved rather than collapsed to pairs `(A × B)`.
-/
def toProjectionLabelCoverMultigraph
    (C : BinaryBipartiteLDRC n k N tuple) (hN : 0 < N) :
    PCP.ProjectionLabelCoverMultigraph C.A C.B C.Edge C.SigmaA C.SigmaB where
  left := C.left
  right := C.right
  project := C.project
  edge_nonempty := C.edge_nonempty_of_tupleCount_pos hN

/-- The Label-Cover multigraph extracted from an LDRC is left-regular. -/
theorem toProjectionLabelCoverMultigraph_leftRegular
    (C : BinaryBipartiteLDRC n k N tuple) (hN : 0 < N) :
    @PCP.ProjectionLabelCoverMultigraph.LeftRegular
      C.A C.B C.Edge C.SigmaA C.SigmaB C.fintypeEdge C.decEqA
      (C.toProjectionLabelCoverMultigraph hN) C.leftDegree :=
  C.leftDegree_eq

/-- The Label-Cover multigraph extracted from an LDRC is right-regular. -/
theorem toProjectionLabelCoverMultigraph_rightRegular
    (C : BinaryBipartiteLDRC n k N tuple) (hN : 0 < N) :
    @PCP.ProjectionLabelCoverMultigraph.RightRegular
      C.A C.B C.Edge C.SigmaA C.SigmaB C.fintypeEdge C.decEqB
      (C.toProjectionLabelCoverMultigraph hN) C.rightDegree :=
  C.rightDegree_eq

/-- Completeness of the binary LDRC gives complete satisfiability of its Label-Cover graph. -/
theorem toProjectionLabelCoverMultigraph_completelySatisfiable
    (C : BinaryBipartiteLDRC n k N tuple) (hN : 0 < N) :
    (C.toProjectionLabelCoverMultigraph hN).CompletelySatisfiable := by
  classical
  let x : Fin n → Bool := fun _ => false
  obtain ⟨CA, CB, hcomplete⟩ := C.completeness x
  exact ⟨(CA, CB), fun e => (hcomplete e).1⟩

end BinaryBipartiteLDRC

/-- Structural parameters `(size, block, degleft, degright, depth)` for RM-RRs.

The paper's "construction algorithm with structural parameters" always produces a
concrete uniform graph with positive size and positive left/right degrees; the
positivity fields record this and rule out the degenerate empty-graph reading that
would make soundness vacuous. -/
structure RMReaderStructuralParameters where
  size : ℕ
  block : ℕ
  degLeft : ℕ
  degRight : ℕ
  depth : ℕ
  size_pos : 0 < size
  degLeft_pos : 0 < degLeft
  degRight_pos : 0 < degRight

/-- Structural parameters `(size, block, degleft, degright)` for edge readers.

As with `RMReaderStructuralParameters`, the size and the left/right degrees are
positive for every construction. -/
structure EdgeReaderStructuralParameters where
  size : ℕ
  block : ℕ
  degLeft : ℕ
  degRight : ℕ
  size_pos : 0 < size
  degLeft_pos : 0 < degLeft
  degRight_pos : 0 < degRight

/--
The paper's tuple-uniform structure data for an RM left-reader construction algorithm.

The outer mirror of `RMLeftPointReaderUniformStructure` for the point-free RM-LR side:
it fixes the structural carriers (`A`, `B`, `Ω`), the per-tuple identifications with the
concrete graph carriers, and the uniform projection.  Unlike the LPR variant it carries no
point associator (RM-LR has no point side) and no alphabet equivalences (the fixed left
alphabet `Σ_A = sigmaAFixed` is handled by `output_sigmaA_eq` at the algorithm level).

This is the LDRC-level carrier the §8.6 switching-sides reshape swaps (A↔B, Ω↦`Fin
degright`) to produce the swapped RM-RR's `RMRROuterUniformStructure`, mirroring how the
RM-LPR's `uniform` flows into the inner RM-RPR's `uniform`. -/
structure RMLeftReaderUniformStructure
    (sourceDomain targetDomain : FunctionDomain) (tupleArity tupleCount : ℕ)
    (instanceOf :
      ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
        LeftTargetReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple) where
  /-- The fixed left/query vertex set. -/
  A : Type
  /-- The fixed right/evaluating vertex set. -/
  B : Type
  /-- The fixed label set. -/
  Omega : Type
  /-- The fixed left/query vertex set is finite. -/
  fintypeA : Fintype A
  /-- The fixed right/evaluating vertex set is finite. -/
  fintypeB : Fintype B
  /-- The fixed label set is finite. -/
  fintypeOmega : Fintype Omega
  /-- The fixed left/query vertex set has decidable equality. -/
  decEqA : DecidableEq A
  /-- The fixed right/evaluating vertex set has decidable equality. -/
  decEqB : DecidableEq B
  /-- The fixed label set has decidable equality. -/
  decEqOmega : DecidableEq Omega
  /-- Per-tuple identification of concrete left/query vertices with the fixed carrier. -/
  aEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.graph.A ≃ A
  /-- Per-tuple identification of concrete right/evaluating vertices with the fixed carrier. -/
  bEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.graph.B ≃ B
  /-- Per-tuple identification of concrete label sets with the fixed label set. -/
  labelEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.graph.Omega ≃ Omega
  /-- The fixed projection map. -/
  proj :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      A → (instanceOf tuple).SigmaA.Decoded → Omega → targetDomain.Decoded
  /-- Concrete projections agree with the fixed projection. -/
  proj_uniform :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (ξ : (instanceOf tuple).evalGraph.graph.Omega),
      (instanceOf tuple).evalGraph.graph.proj a σ ξ =
        proj tuple (aEquiv tuple a) σ (labelEquiv tuple ξ)

/-- A `(D,k,N)` RM left-reader construction algorithm reducing `D ↦ D₁`. -/
structure RMLeftReaderConstructionAlgorithm where
  sourceDomain : FunctionDomain
  targetDomain : FunctionDomain
  source : ReedMullerDomainProfile
  target : ReedMullerDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : EdgeReaderStructuralParameters
  quality : LDRCQuality
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is positive. -/
  soundnessConstant_pos : 0 < soundnessConstant
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      LeftTargetReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple
  /-- The paper's tuple-uniform left-reader geometry (the source of the §8.6 swapped
  RM-RR's `outerUniform`).  Carries the fixed graph carriers, label set, and uniform
  projection carried from the §10 RM-LPR base through §8.2/§8.5; the §8.6 reshape swaps
  it (A↔B, Ω↦`Fin degright`) into the switched RM-RR's `RMRROuterUniformStructure`. -/
  leftUniform :
    RMLeftReaderUniformStructure sourceDomain targetDomain tupleArity tupleCount instanceOf
  /-- Def. 7.1 fixes the left alphabet `Σ_A` uniformly across tuple inputs. -/
  sigmaAFixed : FunctionDomain
  /-- The concrete left alphabet of every output is the fixed construction alphabet. -/
  output_sigmaA_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).SigmaA = sigmaAFixed
  /-- Def. 7.1(1): RM-LR left-side satisfaction is trivial. -/
  output_sat_trivial :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded),
        (instanceOf tuple).evalGraph.graph.sat a σ
  /-- **Def 7.5(4) left tuple-evaluation points.**  Each left/query vertex `a` reads its
  decoded left-alphabet message `σ : Σ_A` at `k` fixed points of the left-alphabet point space.
  After §8.6 switching sides the left alphabet becomes the swapped RM-RR's *target* domain, so
  these are exactly the per-vertex target query points used by the swapped RM-RR's Def-7.5(4)
  evaluation law.  Carried from the RM-LPR base `leftEvalPoints` through
  `toLeftReader`/§13-LR. -/
  leftEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_a : (instanceOf tuple).evalGraph.graph.A)
      (_j : Fin tupleArity),
      (instanceOf tuple).SigmaA.Point
  /-- The left-alphabet and source value carriers are the paper's common field `𝔽`; this
  per-tuple equivalence records the identification used by the Def-7.5(4) tuple evaluation law. -/
  leftEvalValueEquiv :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (instanceOf tuple).SigmaA.Value ≃ sourceDomain.Value
  /-- **Def 7.5(4) Tuple Evaluation (left form).**  The left tuple evaluator reads the decoded
  left-alphabet message at the fixed `leftEvalPoints`, transported through `leftEvalValueEquiv`.
  For the §10 construction this is `rfl` (`section10Eval a σ j = σ.1 (section10TupleNodePoint
  scalars j)`); it passes unchanged through §8.4/§8.5/§13-LR and is the LR-side source of the
  §8.6 swapped RM-RR's Def-7.5(4) `eval_targetEvalPoints` law. -/
  eval_leftEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (j : Fin tupleArity),
      (instanceOf tuple).evalGraph.eval a σ j =
        leftEvalValueEquiv tuple (σ.1 (leftEvalPoints tuple a j))
  /-- **§14 op.6 ancestor points (Def 7.5(5)).**  Each query vertex `a` and
  reader label `ξ` reads its decoded left message `σ` at a fixed point of the left-alphabet
  point space; this is the point `P` such that `proj a σ ξ` is the encode of `σ` evaluated
  at `P`.  Carried from the §10 base `section10LabelPoint` through `toLeftReader`/§8.4/§13-LR. -/
  leftProjPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_a : (instanceOf tuple).evalGraph.graph.A)
      (_ξ : (instanceOf tuple).evalGraph.graph.Omega),
      (instanceOf tuple).SigmaA.Point
  /-- The encode `Σ_A.Value → Target.Decoded` identifying a projected field value with its
  B-side decoded message (the §10 `fieldValueDecoded`). -/
  leftProjEncode :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (instanceOf tuple).SigmaA.Value → targetDomain.Decoded
  /-- **Def 7.5(5) per-point projection law.**  The graph projection equals the
  encode of `σ` read at the fixed `leftProjPoints`.  For §10 this is `rfl`.  This is not a
  universal projection-agreement claim: it concerns one projection, at the per-`(a,ξ)` point. -/
  proj_leftProjValue :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (ξ : (instanceOf tuple).evalGraph.graph.Omega),
      (instanceOf tuple).evalGraph.graph.proj a σ ξ =
        leftProjEncode tuple (σ.1 (leftProjPoints tuple a ξ))
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      LeftTargetReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A),
        (instanceOf tuple).evalGraph.graph.leftDegreeAt a = params.degLeft
  output_rightDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.graph.B),
        (instanceOf tuple).evalGraph.graph.rightDegreeAt b = params.degRight
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant

/--
A profiled `(D,k,N)` RM left-reader construction algorithm reducing `D ↦ D₁`.

This is the tuple-independent profile variant of `RMLeftReaderConstructionAlgorithm`:
it carries the same uniform RM-left-reader geometry, but replaces exact constant
right-regularity by a fixed right-degree profile on the uniform right carrier.
The almost-linear balanced-curve Lemma 8.2 graph can have tuple-dependent right
degrees, so its raw Construction-2 layer should use
`MaxDegreeRMLeftReaderConstructionAlgorithm` instead of this tuple-independent
profile record.
-/
structure ProfiledRMLeftReaderConstructionAlgorithm where
  sourceDomain : FunctionDomain
  targetDomain : FunctionDomain
  source : ReedMullerDomainProfile
  target : ReedMullerDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : EdgeReaderStructuralParameters
  quality : LDRCQuality
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is positive. -/
  soundnessConstant_pos : 0 < soundnessConstant
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      LeftTargetReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple
  /-- The same tuple-uniform left-reader geometry carried by exact RM-LR algorithms. -/
  leftUniform :
    RMLeftReaderUniformStructure sourceDomain targetDomain tupleArity tupleCount instanceOf
  /-- Def. 7.1 fixes the left alphabet `Σ_A` uniformly across tuple inputs. -/
  sigmaAFixed : FunctionDomain
  /-- The concrete left alphabet of every output is the fixed construction alphabet. -/
  output_sigmaA_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).SigmaA = sigmaAFixed
  /-- Def. 7.1(1): RM-LR left-side satisfaction is trivial. -/
  output_sat_trivial :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded),
        (instanceOf tuple).evalGraph.graph.sat a σ
  /-- Def. 7.5(4) left tuple-evaluation points. -/
  leftEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_a : (instanceOf tuple).evalGraph.graph.A)
      (_j : Fin tupleArity),
      (instanceOf tuple).SigmaA.Point
  /-- The left-alphabet/source value identification for tuple evaluation. -/
  leftEvalValueEquiv :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (instanceOf tuple).SigmaA.Value ≃ sourceDomain.Value
  /-- Def. 7.5(4) tuple evaluation in left-reader form. -/
  eval_leftEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (j : Fin tupleArity),
      (instanceOf tuple).evalGraph.eval a σ j =
        leftEvalValueEquiv tuple (σ.1 (leftEvalPoints tuple a j))
  /-- §14 op.6 ancestor points for the per-label projection law. -/
  leftProjPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_a : (instanceOf tuple).evalGraph.graph.A)
      (_ξ : (instanceOf tuple).evalGraph.graph.Omega),
      (instanceOf tuple).SigmaA.Point
  /-- The encode identifying a left-alphabet field value with a target decoded message. -/
  leftProjEncode :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (instanceOf tuple).SigmaA.Value → targetDomain.Decoded
  /-- Def. 7.5(5) per-point projection law. -/
  proj_leftProjValue :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (ξ : (instanceOf tuple).evalGraph.graph.Omega),
      (instanceOf tuple).evalGraph.graph.proj a σ ξ =
        leftProjEncode tuple (σ.1 (leftProjPoints tuple a ξ))
  /-- Tuple-independent right-degree profile on the uniform right carrier. -/
  rightDegreeProfile : leftUniform.B → ℕ
  /-- `params.degRight` is a max right-degree bound for the profile. -/
  rightDegreeProfile_le : ∀ b : leftUniform.B, rightDegreeProfile b ≤ params.degRight
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      LeftTargetReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A),
        (instanceOf tuple).evalGraph.graph.leftDegreeAt a = params.degLeft
  output_rightDegree_profile :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.graph.B),
        (instanceOf tuple).evalGraph.graph.rightDegreeAt b =
          rightDegreeProfile (leftUniform.bEquiv tuple b)
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant

/--
A max-degree `(D,k,N)` RM left-reader construction algorithm reducing `D ↦ D₁`.

This is the non-right-regular form needed for the balanced-curve
Construction 2 in Lemma 8.2.  The graph carriers remain tuple-uniform, but the
right-degree profile may depend on the concrete tuple table.  The structural
parameter `params.degRight` is only a uniform maximum degree bound.
-/
structure MaxDegreeRMLeftReaderConstructionAlgorithm where
  sourceDomain : FunctionDomain
  targetDomain : FunctionDomain
  source : ReedMullerDomainProfile
  target : ReedMullerDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : EdgeReaderStructuralParameters
  quality : LDRCQuality
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is positive. -/
  soundnessConstant_pos : 0 < soundnessConstant
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      LeftTargetReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple
  /-- The same tuple-uniform left-reader geometry carried by exact RM-LR algorithms. -/
  leftUniform :
    RMLeftReaderUniformStructure sourceDomain targetDomain tupleArity tupleCount instanceOf
  /-- Def. 7.1 fixes the left alphabet `Σ_A` uniformly across tuple inputs. -/
  sigmaAFixed : FunctionDomain
  /-- The concrete left alphabet of every output is the fixed construction alphabet. -/
  output_sigmaA_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).SigmaA = sigmaAFixed
  /-- Def. 7.1(1): RM-LR left-side satisfaction is trivial. -/
  output_sat_trivial :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded),
        (instanceOf tuple).evalGraph.graph.sat a σ
  /-- Def. 7.5(4) left tuple-evaluation points. -/
  leftEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_a : (instanceOf tuple).evalGraph.graph.A)
      (_j : Fin tupleArity),
      (instanceOf tuple).SigmaA.Point
  /-- The left-alphabet/source value identification for tuple evaluation. -/
  leftEvalValueEquiv :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (instanceOf tuple).SigmaA.Value ≃ sourceDomain.Value
  /-- Def. 7.5(4) tuple evaluation in left-reader form. -/
  eval_leftEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (j : Fin tupleArity),
      (instanceOf tuple).evalGraph.eval a σ j =
        leftEvalValueEquiv tuple (σ.1 (leftEvalPoints tuple a j))
  /-- §14 op.6 ancestor points for the per-label projection law. -/
  leftProjPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_a : (instanceOf tuple).evalGraph.graph.A)
      (_ξ : (instanceOf tuple).evalGraph.graph.Omega),
      (instanceOf tuple).SigmaA.Point
  /-- The encode identifying a left-alphabet field value with a target decoded message. -/
  leftProjEncode :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (instanceOf tuple).SigmaA.Value → targetDomain.Decoded
  /-- Def. 7.5(5) per-point projection law. -/
  proj_leftProjValue :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (ξ : (instanceOf tuple).evalGraph.graph.Omega),
      (instanceOf tuple).evalGraph.graph.proj a σ ξ =
        leftProjEncode tuple (σ.1 (leftProjPoints tuple a ξ))
  /-- Tuple-dependent right-degree profile on the uniform right carrier. -/
  rightDegreeProfile :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      leftUniform.B → ℕ
  /-- `params.degRight` is a max right-degree bound for every tuple profile. -/
  rightDegreeProfile_le :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : leftUniform.B),
        rightDegreeProfile tuple b ≤ params.degRight
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      LeftTargetReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A),
        (instanceOf tuple).evalGraph.graph.leftDegreeAt a = params.degLeft
  output_rightDegree_profile :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.graph.B),
        (instanceOf tuple).evalGraph.graph.rightDegreeAt b =
          rightDegreeProfile tuple (leftUniform.bEquiv tuple b)
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant

namespace MaxDegreeRMLeftReaderConstructionAlgorithm

/-- The max-degree field bounds every concrete right degree. -/
theorem output_rightDegree_le (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
    (b : (A.instanceOf tuple).evalGraph.graph.B) :
    (A.instanceOf tuple).evalGraph.graph.rightDegreeAt b ≤ A.params.degRight := by
  rw [A.output_rightDegree_profile tuple b]
  exact A.rightDegreeProfile_le tuple (A.leftUniform.bEquiv tuple b)

/-- Data witnessing that a max-degree RM-LR has a tuple-independent right-degree profile. -/
structure TupleIndependentRightDegreeProfile
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm) where
  profile : A.leftUniform.B → ℕ
  profile_le : ∀ b : A.leftUniform.B, profile b ≤ A.params.degRight
  profile_eq :
    ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
      (b : A.leftUniform.B),
        A.rightDegreeProfile tuple b = profile b

/--
Data witnessing that a max-degree RM-LR has a tuple-uniform edge carrier.

This is the additional structure needed by Section 13 when right degrees are
tuple-dependent: the reduced right cloud `Σ b, [deg(b)]` is canonically
equivalent to the original edge carrier, so a uniform edge carrier gives a
uniform reduced right side without padding or false tuple-independence.
-/
structure UniformEdgeStructure
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm) where
  Edge : Type
  fintypeEdge : Fintype Edge
  decEqEdge : DecidableEq Edge
  edgeEquiv :
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) →
      (A.instanceOf tuple).evalGraph.graph.Edge ≃ Edge

/--
Convert a max-degree RM-LR to the tuple-independent profiled form
when tuple-independence of the profile is available.
-/
def toProfiledOfTupleIndependent (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (h : TupleIndependentRightDegreeProfile A) :
    ProfiledRMLeftReaderConstructionAlgorithm where
  sourceDomain := A.sourceDomain
  targetDomain := A.targetDomain
  source := A.source
  target := A.target
  tupleArity := A.tupleArity
  tupleCount := A.tupleCount
  params := A.params
  quality := A.quality
  soundnessConstant := A.soundnessConstant
  soundnessConstant_pos := A.soundnessConstant_pos
  instanceOf := A.instanceOf
  leftUniform := A.leftUniform
  sigmaAFixed := A.sigmaAFixed
  output_sigmaA_eq := A.output_sigmaA_eq
  output_sat_trivial := A.output_sat_trivial
  leftEvalPoints := A.leftEvalPoints
  leftEvalValueEquiv := A.leftEvalValueEquiv
  eval_leftEvalPoints := A.eval_leftEvalPoints
  leftProjPoints := A.leftProjPoints
  leftProjEncode := A.leftProjEncode
  proj_leftProjValue := A.proj_leftProjValue
  rightDegreeProfile := h.profile
  rightDegreeProfile_le := h.profile_le
  output_quality_eq := A.output_quality_eq
  output_size_le := A.output_size_le
  output_leftDegree_eq := A.output_leftDegree_eq
  output_rightDegree_profile := by
    intro tuple b
    rw [A.output_rightDegree_profile tuple b]
    exact h.profile_eq tuple (A.leftUniform.bEquiv tuple b)
  output_soundnessConstant_le := A.output_soundnessConstant_le

end MaxDegreeRMLeftReaderConstructionAlgorithm

namespace RMLeftReaderConstructionAlgorithm

/-- View an exact right-regular RM-LR construction as a profiled RM-LR construction. -/
def toProfiled (A : RMLeftReaderConstructionAlgorithm) :
    ProfiledRMLeftReaderConstructionAlgorithm where
  sourceDomain := A.sourceDomain
  targetDomain := A.targetDomain
  source := A.source
  target := A.target
  tupleArity := A.tupleArity
  tupleCount := A.tupleCount
  params := A.params
  quality := A.quality
  soundnessConstant := A.soundnessConstant
  soundnessConstant_pos := A.soundnessConstant_pos
  instanceOf := A.instanceOf
  leftUniform := A.leftUniform
  sigmaAFixed := A.sigmaAFixed
  output_sigmaA_eq := A.output_sigmaA_eq
  output_sat_trivial := A.output_sat_trivial
  leftEvalPoints := A.leftEvalPoints
  leftEvalValueEquiv := A.leftEvalValueEquiv
  eval_leftEvalPoints := A.eval_leftEvalPoints
  leftProjPoints := A.leftProjPoints
  leftProjEncode := A.leftProjEncode
  proj_leftProjValue := A.proj_leftProjValue
  rightDegreeProfile := fun _ => A.params.degRight
  rightDegreeProfile_le := fun _ => le_rfl
  output_quality_eq := A.output_quality_eq
  output_size_le := A.output_size_le
  output_leftDegree_eq := A.output_leftDegree_eq
  output_rightDegree_profile := by
    intro tuple b
    exact A.output_rightDegree_eq tuple b
  output_soundnessConstant_le := A.output_soundnessConstant_le

/-- View an exact right-regular RM-LR construction as a max-degree construction. -/
def toMaxDegree (A : RMLeftReaderConstructionAlgorithm) :
    MaxDegreeRMLeftReaderConstructionAlgorithm where
  sourceDomain := A.sourceDomain
  targetDomain := A.targetDomain
  source := A.source
  target := A.target
  tupleArity := A.tupleArity
  tupleCount := A.tupleCount
  params := A.params
  quality := A.quality
  soundnessConstant := A.soundnessConstant
  soundnessConstant_pos := A.soundnessConstant_pos
  instanceOf := A.instanceOf
  leftUniform := A.leftUniform
  sigmaAFixed := A.sigmaAFixed
  output_sigmaA_eq := A.output_sigmaA_eq
  output_sat_trivial := A.output_sat_trivial
  leftEvalPoints := A.leftEvalPoints
  leftEvalValueEquiv := A.leftEvalValueEquiv
  eval_leftEvalPoints := A.eval_leftEvalPoints
  leftProjPoints := A.leftProjPoints
  leftProjEncode := A.leftProjEncode
  proj_leftProjValue := A.proj_leftProjValue
  rightDegreeProfile := fun _ _ => A.params.degRight
  rightDegreeProfile_le := fun _ _ => le_rfl
  output_quality_eq := A.output_quality_eq
  output_size_le := A.output_size_le
  output_leftDegree_eq := A.output_leftDegree_eq
  output_rightDegree_profile := by
    intro tuple b
    exact A.output_rightDegree_eq tuple b
  output_soundnessConstant_le := A.output_soundnessConstant_le

end RMLeftReaderConstructionAlgorithm

namespace ProfiledRMLeftReaderConstructionAlgorithm

/--
View a tuple-independent profiled RM-LR construction as a max-degree construction.
-/
def toMaxDegree (A : ProfiledRMLeftReaderConstructionAlgorithm) :
    MaxDegreeRMLeftReaderConstructionAlgorithm where
  sourceDomain := A.sourceDomain
  targetDomain := A.targetDomain
  source := A.source
  target := A.target
  tupleArity := A.tupleArity
  tupleCount := A.tupleCount
  params := A.params
  quality := A.quality
  soundnessConstant := A.soundnessConstant
  soundnessConstant_pos := A.soundnessConstant_pos
  instanceOf := A.instanceOf
  leftUniform := A.leftUniform
  sigmaAFixed := A.sigmaAFixed
  output_sigmaA_eq := A.output_sigmaA_eq
  output_sat_trivial := A.output_sat_trivial
  leftEvalPoints := A.leftEvalPoints
  leftEvalValueEquiv := A.leftEvalValueEquiv
  eval_leftEvalPoints := A.eval_leftEvalPoints
  leftProjPoints := A.leftProjPoints
  leftProjEncode := A.leftProjEncode
  proj_leftProjValue := A.proj_leftProjValue
  rightDegreeProfile := fun _ => A.rightDegreeProfile
  rightDegreeProfile_le := fun _ => A.rightDegreeProfile_le
  output_quality_eq := A.output_quality_eq
  output_size_le := A.output_size_le
  output_leftDegree_eq := A.output_leftDegree_eq
  output_rightDegree_profile := A.output_rightDegree_profile
  output_soundnessConstant_le := A.output_soundnessConstant_le

end ProfiledRMLeftReaderConstructionAlgorithm

/--
The paper's uniform-structure data for an RM-LPR construction algorithm.

For the point variant, points live on the right/evaluating side `B`.  The paper's
"uniform in point association" condition includes more than the finite fiber
count: it fixes the structural carriers and the point associator across all
input tuples.  This record does not require a tuple-independent satisfaction
predicate; concrete RM-LPR satisfaction is handled by the output instances.
-/
structure RMLeftPointReaderUniformStructure
    (sourceDomain targetDomain : FunctionDomain) (tupleArity tupleCount : ℕ)
    (instanceOf :
      ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
        LeftPointReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple) where
  /-- The fixed left alphabet `Σ_A`. -/
  sigmaA : FunctionDomain
  /-- The fixed left vertex set. -/
  A : Type
  /-- The fixed right/evaluating vertex set. -/
  B : Type
  /-- The fixed label set. -/
  Omega : Type
  /-- The fixed left vertex set is finite. -/
  fintypeA : Fintype A
  /-- The fixed right/evaluating vertex set is finite. -/
  fintypeB : Fintype B
  /-- The fixed label set is finite. -/
  fintypeOmega : Fintype Omega
  /-- The fixed left vertex set has decidable equality. -/
  decEqA : DecidableEq A
  /-- The fixed right/evaluating vertex set has decidable equality. -/
  decEqB : DecidableEq B
  /-- The fixed label set has decidable equality. -/
  decEqOmega : DecidableEq Omega
  /-- Per-tuple identification of concrete left vertices with the fixed carrier. -/
  aEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.base.graph.A ≃ A
  /-- Per-tuple identification of concrete right vertices with the fixed carrier. -/
  bEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.base.graph.B ≃ B
  /-- Per-tuple identification of concrete left alphabets with the fixed alphabet. -/
  sigmaAEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).SigmaA.Decoded ≃ sigmaA.Decoded
  /-- Per-tuple identification of concrete encoded left alphabets with the fixed
  encoded alphabet. -/
  sigmaAEncodedEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).SigmaA.Encoded ≃ sigmaA.Encoded
  /-- Encoded alphabet transport commutes with decoding. -/
  sigmaAEncodedEquiv_decoded :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (σ : (instanceOf tuple).SigmaA.Encoded),
      FunctionDomain.encodedToDecoded sigmaA (sigmaAEncodedEquiv tuple σ) =
        sigmaAEquiv tuple (FunctionDomain.encodedToDecoded (instanceOf tuple).SigmaA σ)
  /-- Per-tuple identification of concrete label sets with the fixed label set. -/
  labelEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.base.graph.Omega ≃ Omega
  /-- The fixed point associator on the right/evaluating side. -/
  pointAssoc : B → sourceDomain.Point
  /-- Concrete point maps agree with the fixed point associator. -/
  pointAssoc_uniform :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.base.graph.B),
      (instanceOf tuple).evalGraph.point b = pointAssoc (bEquiv tuple b)
  /-- The fixed projection map. -/
  proj : A → sigmaA.Decoded → Omega → targetDomain.Decoded
  /-- Concrete projections agree with the fixed projection. -/
  proj_uniform :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (ξ : (instanceOf tuple).evalGraph.base.graph.Omega),
      (instanceOf tuple).evalGraph.base.graph.proj a σ ξ =
        proj (aEquiv tuple a) (sigmaAEquiv tuple σ) (labelEquiv tuple ξ)

namespace RMLeftPointReaderUniformStructure

variable {sourceDomain targetDomain : FunctionDomain} {tupleArity tupleCount : ℕ}
variable {instanceOf :
  ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
    LeftPointReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple}

/-- The fixed point associator has the same constant fibers as the concrete RM-LPR instances. -/
theorem pointAssoc_regular
    (uniform :
      RMLeftPointReaderUniformStructure sourceDomain targetDomain tupleArity tupleCount instanceOf)
    (pointAssociationMultiplicity : ℕ)
    (hregular :
      ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) (p : sourceDomain.Point),
        Fintype.card {b : (instanceOf tuple).evalGraph.base.graph.B //
          (instanceOf tuple).evalGraph.point b = p} = pointAssociationMultiplicity)
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) (p : sourceDomain.Point) :
    letI := uniform.fintypeB
    Fintype.card {b : uniform.B // uniform.pointAssoc b = p} =
      pointAssociationMultiplicity := by
  classical
  let := uniform.fintypeB
  rw [← hregular tuple p]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun x =>
        ⟨(uniform.bEquiv tuple).symm x.1, by
          calc
            (instanceOf tuple).evalGraph.point ((uniform.bEquiv tuple).symm x.1)
                = uniform.pointAssoc
                    (uniform.bEquiv tuple ((uniform.bEquiv tuple).symm x.1)) :=
                  uniform.pointAssoc_uniform tuple ((uniform.bEquiv tuple).symm x.1)
            _ = uniform.pointAssoc x.1 := by rw [Equiv.apply_symm_apply]
            _ = p := x.2⟩
      invFun := fun y =>
        ⟨uniform.bEquiv tuple y.1, by
          rw [← uniform.pointAssoc_uniform tuple y.1]
          exact y.2⟩
      left_inv := by
        intro x
        ext
        exact Equiv.apply_symm_apply (uniform.bEquiv tuple) x.1
      right_inv := by
        intro y
        ext
        exact Equiv.symm_apply_apply (uniform.bEquiv tuple) y.1 }

end RMLeftPointReaderUniformStructure

/--
A `(D,k,N)` RM left+point-reader construction algorithm reducing `D ↦ D₁`,
carrying the paper's uniform point-reader structure from Lemma 8.1.
-/
structure RMLeftPointReaderConstructionAlgorithm where
  sourceDomain : FunctionDomain
  targetDomain : FunctionDomain
  source : ReedMullerDomainProfile
  target : ReedMullerDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : EdgeReaderStructuralParameters
  quality : LDRCQuality
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      LeftPointReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple
  uniform :
    RMLeftPointReaderUniformStructure sourceDomain targetDomain tupleArity tupleCount instanceOf
  /-- Def. 7.2 fixes the underlying RM-LPR left alphabet uniformly across tuple inputs. -/
  output_sigmaA_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).SigmaA = uniform.sigmaA
  /-- The equality-based alphabet transport agrees with the uniform-structure equivalence. -/
  output_sigmaA_transport_uniform :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (σ : (instanceOf tuple).SigmaA.Decoded),
      FunctionDomain.decodedEquivOfEq (output_sigmaA_eq tuple) σ =
        uniform.sigmaAEquiv tuple σ
  /-- Def. 7.2 inherits Def. 7.1(1): RM-LPR left-side satisfaction is trivial. -/
  output_sat_trivial :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded),
        (instanceOf tuple).evalGraph.base.graph.sat a σ
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is nonnegative. -/
  soundnessConstant_nonneg : 0 ≤ soundnessConstant
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant
  /-- The source point space is nonempty. -/
  sourcePointNonempty : Nonempty sourceDomain.Point
  /-- The source decoded-message space is nonempty. -/
  sourceDecodedNonempty : Nonempty sourceDomain.Decoded
  /-- The uniform left/query carrier is nonempty. -/
  uniformANonempty : Nonempty uniform.A
  /-- A relative-agreement bound for the decoded source code. -/
  sourceCodeRelativeDistance : ℝ
  /-- The decoded source-code agreement bound is nonnegative. -/
  sourceCodeRelativeDistance_nonneg : 0 ≤ sourceCodeRelativeDistance
  /-- The stored decoded source-code agreement bound is at most `d'/|F|`. -/
  sourceCodeRelativeDistance_le :
    sourceCodeRelativeDistance ≤ (source.decodingDegree : ℝ) / (source.fieldCard : ℝ)
  /-- Distinct decoded source messages agree on at most `sourceCodeRelativeDistance`
  fraction of source points. -/
  source_code_relative_distance :
    ∀ f g : sourceDomain.Decoded, f ≠ g →
      Probability.eventProb (fun p : sourceDomain.Point => f.1 p = g.1 p)
        ≤ sourceCodeRelativeDistance
  pointAssociationMultiplicity : ℕ
  pointAssociationMultiplicity_pos : 0 < pointAssociationMultiplicity
  output_pointAssociation_regular :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (p : sourceDomain.Point),
        Fintype.card {b : (instanceOf tuple).evalGraph.base.graph.B //
          (instanceOf tuple).evalGraph.point b = p} = pointAssociationMultiplicity
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      LeftPointReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A),
        (instanceOf tuple).evalGraph.base.graph.leftDegreeAt a = params.degLeft
  output_rightDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.base.graph.B),
        (instanceOf tuple).evalGraph.base.graph.rightDegreeAt b = params.degRight
  /-- **Def 7.5(4) left tuple-evaluation points.**  Each left/query vertex `a`
  reads its decoded left-alphabet message `σ : Σ_A` at `k` fixed points of the
  left-alphabet point space `Σ_A.Point`.  After §8.6 switching sides the left
  alphabet becomes the swapped RM-RPR's *target* domain, so these are exactly the
  per-vertex target query points used by the composed §16 reader (`p_1,…,p_k`,
  Def 7.5(4)). -/
  leftEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_a : (instanceOf tuple).evalGraph.base.graph.A)
      (_j : Fin tupleArity),
      (instanceOf tuple).SigmaA.Point
  /-- The left-alphabet and source value carriers are the paper's common field
  `𝔽`; this per-tuple equivalence records the identification used by the tuple
  evaluation law. -/
  leftEvalValueEquiv :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (instanceOf tuple).SigmaA.Value ≃ sourceDomain.Value
  /-- **Def 7.5(4) Tuple Evaluation (left form).**  The left tuple evaluator reads
  the decoded left-alphabet message at the fixed `leftEvalPoints`, transported
  through `leftEvalValueEquiv`.  For the §10 construction this is `rfl`
  (`section10Eval a σ j = σ.1 (section10TupleNodePoint scalars j)`); it passes
  unchanged through §8.4/§8.5 and is the LPR-side source of the §8.6 swapped
  RM-RPR's Def 7.5(4) law. -/
  eval_leftEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (j : Fin tupleArity),
      (instanceOf tuple).evalGraph.base.eval a σ j =
        leftEvalValueEquiv tuple (σ.1 (leftEvalPoints tuple a j))
  /-- **`a`-independence of the LPR evaluation points.**  The left
  evaluator's `k` query points do not depend on the query vertex `a`: at the §10 base
  `leftEvalPoints := fun _ _ j => section10TupleNodePoint scalars j` (ignoring the vertex), and
  every reshape passes the vertex through `leftEvalPoints tuple (transport a) j`.  After §8.6
  switching sides this becomes the inner `targetEvalPoints` b-independence
  (`targetEvalPoints_bIndep`), which the §16 `innerEvalAtSlot` needs. -/
  leftEvalPoints_aIndep :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a a' : (instanceOf tuple).evalGraph.base.graph.A)
      (j : Fin tupleArity),
      leftEvalPoints tuple a j = leftEvalPoints tuple a' j
  /-- **Uniform value transport of the LPR.**  The
  fixed (tuple-independent) field-value transport from the uniform left alphabet `Σ_A =
  uniform.sigmaA` back to the source value field `𝔽`.  At the §10 base this is `Equiv.refl F`;
  it is preserved (up to the `output_sigmaA_eq` cast) by every reshape.  Inner mirror of the
  outer `lemma91Step3ValueEquiv`. -/
  leftEvalValueEquiv_uniform : uniform.sigmaA.Value ≃ sourceDomain.Value
  /-- **Uniform value-transport law of the LPR.**  The per-tuple `leftEvalValueEquiv tuple`,
  composed with the `output_sigmaA_eq` value cast back to the uniform alphabet, equals the fixed
  `leftEvalValueEquiv_uniform`.  This is the inner mirror of the outer
  `lemma91_step3_targetEvalValueEquiv_eq`; after §8.6 switching sides it discharges the inner
  `targetEvalValueEquiv_tupleIndep` that the §16 `targetValueEquiv` needs. -/
  leftEvalValueEquiv_uniform_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (FunctionDomain.valueEquivOfEq (output_sigmaA_eq tuple)).symm.trans
          (leftEvalValueEquiv tuple) =
        leftEvalValueEquiv_uniform
  /-- **§14 op.6 ancestor points (Def 7.5(5)).**  Each query vertex `a` and
  reader label `ξ` reads its decoded left message `σ` at a fixed point of the left-alphabet
  point space; this is the point `P` such that `proj a σ ξ` is the encode of `σ` evaluated
  at `P`.  Discharged `rfl` at the §10 base via `section10Proj_apply`. -/
  leftProjPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_a : (instanceOf tuple).evalGraph.base.graph.A)
      (_ξ : (instanceOf tuple).evalGraph.base.graph.Omega),
      (instanceOf tuple).SigmaA.Point
  /-- The encode `Σ_A.Value → Target.Decoded` identifying a projected field value with its
  B-side decoded message (the §10 `fieldValueDecoded`). -/
  leftProjEncode :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      (instanceOf tuple).SigmaA.Value → targetDomain.Decoded
  /-- **Def 7.5(5) per-point projection law.**  The graph projection equals the
  encode of `σ` read at the fixed `leftProjPoints`.  For §10 this is `rfl`. -/
  proj_leftProjValue :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (ξ : (instanceOf tuple).evalGraph.base.graph.Omega),
      (instanceOf tuple).evalGraph.base.graph.proj a σ ξ =
        leftProjEncode tuple (σ.1 (leftProjPoints tuple a ξ))
  /-- **Def 7.6(2) point-evaluation field-value extractor.**  The `Σ_A.Value`-level field value
  the evaluating-side message takes at the root point, read off the `targetDomain.Decoded`
  message presented to the RM-LPR point evaluator.  For §10 this is `fun _ X => fieldValueOfDecoded
  X` (the one-point field value).  It is the point-side analogue of `leftProjEncode`. -/
  pointEvalValueExtract :
    ∀ (_tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      targetDomain.Decoded → (instanceOf _tuple).SigmaA.Value
  /-- **Def 7.6(2) point-evaluation law.**  The RM-LPR base point evaluator
  (`evalGraph.evalPoint`, on the `B` side per `LeftTuplePointEvaluationGraph.evalPoint`) reads the
  field value of the evaluating message at the root point, transported through `leftEvalValueEquiv`.
  For §10 this is `rfl` (`evalPoint b X = fieldValueOfDecoded X`, `leftEvalValueEquiv = Equiv.refl
  F`).  Point-side analogue of `proj_leftProjValue`. -/
  evalPoint_pointEvalValue :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.base.graph.B)
      (X : targetDomain.Decoded),
      (instanceOf tuple).evalGraph.evalPoint b X =
        leftEvalValueEquiv tuple (pointEvalValueExtract tuple X)
  /-- The point-evaluation extractor is injective per tuple (the §10 `fieldValueOfDecoded` is
  injective on the one-point field domain).  Carried as data so the §8.6 switch can build the
  injective `valueAt` that `swapSat_iff_allLeavesAgree_valueIn` needs, without a separate
  agreement hypothesis. -/
  pointEvalValueExtract_inj :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (X X' : targetDomain.Decoded),
      pointEvalValueExtract tuple X = pointEvalValueExtract tuple X' → X = X'
  /-- **Def 7.6(2)/7.5(5) point-extractor ∘ proj-encode coherence.**  The point-evaluation
  field-value extractor `pointEvalValueExtract` left-inverts the Def-7.5(5) projection encode
  `leftProjEncode`: the field value the point evaluator reads off `leftProjEncode v` is `v` itself.
  For §10 this is `rfl` (`pointEvalValueExtract X = fieldValueOfDecoded X`, `leftProjEncode v =
  fieldValueDecoded v`, and `fieldValueOfDecoded_fieldValueDecoded`).  This is the concrete §10
  field-value fact connecting the point side (`pointEvalValueExtract`, used by the §8.6
  `switchBundleLPRValueAt` value table) to the target-projection side (`leftProjEncode`,
  used by `proj_leftProjValue`), so the inner reader's Def-7.5(1) graph-label law
  `RMRPRTreeReaderGraphLabelEvalLaw` (the §16 final-level building block) reads the swap
  projection `fnRestrict σ ξ` at the ancestor point and matches the `leafEvalOf` table.
  Carried as data; the value identity holds for the §10 one-point field. -/
  pointEvalValueExtract_leftProjEncode :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (v : (instanceOf tuple).SigmaA.Value),
      pointEvalValueExtract tuple (leftProjEncode tuple v) = v

namespace RMLeftPointReaderConstructionAlgorithm

/--
**Forgetful map RM-LPR algorithm ⟹ RM-LR algorithm.**  An RM left+point reader
construction algorithm is, in particular, an RM left target reader construction
algorithm once each per-tuple `LeftPointReaderLDRC` is forgotten down to its
`LeftTargetReaderLDRC` (`LeftPointReaderLDRC.toTargetReader`).  The underlying
composable graph `evalGraph.base`, the structural parameters, the quality, and the
graph size are all defeq-preserved, so every structural law transfers `rfl`-style
from the point algorithm.  The construction-level soundness constant is positive by
the supplied hypothesis (the §10 algorithm always carries a positive constant). -/
def toLeftReader (A : RMLeftPointReaderConstructionAlgorithm)
    (hpos : 0 < A.soundnessConstant)
    (Q : LDRCQuality) (hlist : Q.listMax = A.quality.listMax)
    (hdom : A.quality.deltaMin ≤ Q.deltaMin) :
    RMLeftReaderConstructionAlgorithm where
  sourceDomain := A.sourceDomain
  targetDomain := A.targetDomain
  source := A.source
  target := A.target
  tupleArity := A.tupleArity
  tupleCount := A.tupleCount
  params := A.params
  quality := Q
  soundnessConstant := A.soundnessConstant
  soundnessConstant_pos := hpos
  instanceOf := fun tuple =>
    (A.instanceOf tuple).toTargetReaderWithQuality Q
      (by rw [hlist, A.output_quality_eq tuple]) (by rw [A.output_quality_eq tuple]; exact hdom)
  leftUniform :=
    { A := A.uniform.A
      B := A.uniform.B
      Omega := A.uniform.Omega
      fintypeA := A.uniform.fintypeA
      fintypeB := A.uniform.fintypeB
      fintypeOmega := A.uniform.fintypeOmega
      decEqA := A.uniform.decEqA
      decEqB := A.uniform.decEqB
      decEqOmega := A.uniform.decEqOmega
      aEquiv := fun tuple => A.uniform.aEquiv tuple
      bEquiv := fun tuple => A.uniform.bEquiv tuple
      labelEquiv := fun tuple => A.uniform.labelEquiv tuple
      proj := fun tuple a σ ξ => A.uniform.proj a (A.uniform.sigmaAEquiv tuple σ) ξ
      proj_uniform := fun tuple a σ ξ => A.uniform.proj_uniform tuple a σ ξ }
  sigmaAFixed := A.uniform.sigmaA
  output_sigmaA_eq := fun tuple => A.output_sigmaA_eq tuple
  output_sat_trivial := fun tuple a σ => A.output_sat_trivial tuple a σ
  -- Def 7.5(4) left tuple-evaluation: inherited definitionally from the RM-LPR base
  -- (`toTargetReaderWithQuality` forgets the point side but keeps `evalGraph.base`'s eval,
  -- vertices and SigmaA), so the points/equiv/law are the base's.
  leftEvalPoints := fun tuple a j => A.leftEvalPoints tuple a j
  leftEvalValueEquiv := fun tuple => A.leftEvalValueEquiv tuple
  eval_leftEvalPoints := fun tuple a σ j => A.eval_leftEvalPoints tuple a σ j
  leftProjPoints := fun tuple a ξ => A.leftProjPoints tuple a ξ
  leftProjEncode := fun tuple => A.leftProjEncode tuple
  proj_leftProjValue := fun tuple a σ ξ => A.proj_leftProjValue tuple a σ ξ
  output_quality_eq := fun _ => rfl
  output_size_le := fun tuple => A.output_size_le tuple
  output_leftDegree_eq := fun tuple a => A.output_leftDegree_eq tuple a
  output_rightDegree_eq := fun tuple b => A.output_rightDegree_eq tuple b
  output_soundnessConstant_le := fun tuple => A.output_soundnessConstant_le tuple

end RMLeftPointReaderConstructionAlgorithm

/-- A `(D,k,N)` Hadamard left-reader construction algorithm. -/
structure HadLRConstructionAlgorithm where
  sourceDomain : FunctionDomain
  source : HadamardDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : EdgeReaderStructuralParameters
  quality : LDRCQuality
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is positive. -/
  soundnessConstant_pos : 0 < soundnessConstant
  uniformStructure : UniformLeftReaderStructure sourceDomain tupleArity tupleCount
  uniformMaps :
    UniformLeftReaderMaps sourceDomain tupleArity tupleCount uniformStructure
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      UniformLeftReaderLDRC sourceDomain tupleArity tupleCount uniformStructure tuple
  output_sat_trivial :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : uniformStructure.A) (sigmaA : uniformStructure.SigmaA.Decoded),
        (instanceOf tuple).sat a sigmaA
  output_uniformEncoding :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (f : sourceDomain.Encoded) (e : (instanceOf tuple).Edge),
        ((instanceOf tuple).sat ((instanceOf tuple).left e)
            (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
              (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e))) ∧
          (instanceOf tuple).proj ((instanceOf tuple).left e)
              (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
                (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e)))
              ((instanceOf tuple).label e) =
            FunctionDomain.encodedToDecoded uniformStructure.SigmaB
              (uniformMaps.rightEncoder f ((instanceOf tuple).right e))) ∧
          (∀ j : Fin tupleArity,
            (instanceOf tuple).eval ((instanceOf tuple).left e)
                (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
                  (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e))) j =
              (FunctionDomain.encodedToDecoded sourceDomain f).1
                (tuple (uniformStructure.tupleIndex ((instanceOf tuple).left e)) j))
  output_uniformListDecoding :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (CB : uniformStructure.B → uniformStructure.SigmaB.Decoded) {δ : ℝ},
        quality.deltaMin ≤ δ → δ < 1 →
          ((uniformMaps.listDecoder CB δ).length : ℝ) ≤
              quality.listMax.bound δ ∧
            ∀ CA : uniformStructure.A → uniformStructure.SigmaA.Decoded,
              @Probability.eventProb (instanceOf tuple).Edge (instanceOf tuple).fintypeEdge
                (fun e : (instanceOf tuple).Edge =>
                  ((instanceOf tuple).sat ((instanceOf tuple).left e)
                      (CA ((instanceOf tuple).left e)) ∧
                    (instanceOf tuple).proj ((instanceOf tuple).left e)
                        (CA ((instanceOf tuple).left e))
                        ((instanceOf tuple).label e) =
                      CB ((instanceOf tuple).right e)) ∧
                    ∀ f, f ∈ uniformMaps.listDecoder CB δ →
                      ¬ ∀ j : Fin tupleArity,
                        (instanceOf tuple).eval ((instanceOf tuple).left e)
                            (CA ((instanceOf tuple).left e)) j =
                          f.1
                            (tuple
                              (uniformStructure.tupleIndex ((instanceOf tuple).left e)) j))
                ≤ (instanceOf tuple).soundnessConstant * δ
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant
  rightDegreeProfile : uniformStructure.B → ℕ
  rightDegreeProfile_le : ∀ b : uniformStructure.B, rightDegreeProfile b ≤ params.degRight
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      UniformLeftReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : uniformStructure.A),
        UniformLeftReaderLDRC.leftDegreeAt (instanceOf tuple) a = params.degLeft
  output_rightDegree_profile :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : uniformStructure.B),
        UniformLeftReaderLDRC.rightDegreeAt (instanceOf tuple) b = rightDegreeProfile b

namespace HadLRConstructionAlgorithm

/-- The ordinary left-reader output induced by a Had-LR algorithm. -/
def output (A : HadLRConstructionAlgorithm)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    LeftReaderLDRC A.sourceDomain A.tupleArity A.tupleCount tuple :=
  (A.instanceOf tuple).toLeftReader

end HadLRConstructionAlgorithm

/--
A Hadamard LR construction algorithm with its source domain fixed as an explicit
parameter.

This is the source-parametric form needed by the Lemma 8.7
construction.  `HadLRConstructionAlgorithm` stores `sourceDomain` as a
projection; rewriting a theorem over a general stored projection into the
associated Hadamard domain forces large dependent casts through
`uniformStructure`, `uniformMaps`, and `instanceOf`.  This record contains the
same construction fields, but over a definitionally fixed source domain, so a
construction can require the exact associated Hadamard carrier
directly instead of proving through projection-equality transport.
-/
structure HadLRConstructionAlgorithmOn (sourceDomain : FunctionDomain) where
  source : HadamardDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : EdgeReaderStructuralParameters
  quality : LDRCQuality
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is positive. -/
  soundnessConstant_pos : 0 < soundnessConstant
  uniformStructure : UniformLeftReaderStructure sourceDomain tupleArity tupleCount
  uniformMaps :
    UniformLeftReaderMaps sourceDomain tupleArity tupleCount uniformStructure
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      UniformLeftReaderLDRC sourceDomain tupleArity tupleCount uniformStructure tuple
  output_sat_trivial :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : uniformStructure.A) (sigmaA : uniformStructure.SigmaA.Decoded),
        (instanceOf tuple).sat a sigmaA
  output_uniformEncoding :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (f : sourceDomain.Encoded) (e : (instanceOf tuple).Edge),
        ((instanceOf tuple).sat ((instanceOf tuple).left e)
            (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
              (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e))) ∧
          (instanceOf tuple).proj ((instanceOf tuple).left e)
              (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
                (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e)))
              ((instanceOf tuple).label e) =
            FunctionDomain.encodedToDecoded uniformStructure.SigmaB
              (uniformMaps.rightEncoder f ((instanceOf tuple).right e))) ∧
          (∀ j : Fin tupleArity,
            (instanceOf tuple).eval ((instanceOf tuple).left e)
                (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
                  (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e))) j =
              (FunctionDomain.encodedToDecoded sourceDomain f).1
                (tuple (uniformStructure.tupleIndex ((instanceOf tuple).left e)) j))
  output_uniformListDecoding :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (CB : uniformStructure.B → uniformStructure.SigmaB.Decoded) {δ : ℝ},
        quality.deltaMin ≤ δ → δ < 1 →
          ((uniformMaps.listDecoder CB δ).length : ℝ) ≤
              quality.listMax.bound δ ∧
            ∀ CA : uniformStructure.A → uniformStructure.SigmaA.Decoded,
              @Probability.eventProb (instanceOf tuple).Edge (instanceOf tuple).fintypeEdge
                (fun e : (instanceOf tuple).Edge =>
                  ((instanceOf tuple).sat ((instanceOf tuple).left e)
                      (CA ((instanceOf tuple).left e)) ∧
                    (instanceOf tuple).proj ((instanceOf tuple).left e)
                        (CA ((instanceOf tuple).left e))
                        ((instanceOf tuple).label e) =
                      CB ((instanceOf tuple).right e)) ∧
                    ∀ f, f ∈ uniformMaps.listDecoder CB δ →
                      ¬ ∀ j : Fin tupleArity,
                        (instanceOf tuple).eval ((instanceOf tuple).left e)
                            (CA ((instanceOf tuple).left e)) j =
                          f.1
                            (tuple
                              (uniformStructure.tupleIndex ((instanceOf tuple).left e)) j))
                ≤ (instanceOf tuple).soundnessConstant * δ
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant
  rightDegreeProfile : uniformStructure.B → ℕ
  rightDegreeProfile_le : ∀ b : uniformStructure.B, rightDegreeProfile b ≤ params.degRight
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      UniformLeftReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : uniformStructure.A),
        UniformLeftReaderLDRC.leftDegreeAt (instanceOf tuple) a = params.degLeft
  output_rightDegree_profile :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : uniformStructure.B),
        UniformLeftReaderLDRC.rightDegreeAt (instanceOf tuple) b = rightDegreeProfile b

namespace HadLRConstructionAlgorithmOn

/-- The ordinary left-reader output induced by a source-parametric Had-LR algorithm. -/
def output {sourceDomain : FunctionDomain} (A : HadLRConstructionAlgorithmOn sourceDomain)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → sourceDomain.Point) :
    LeftReaderLDRC sourceDomain A.tupleArity A.tupleCount tuple :=
  (A.instanceOf tuple).toLeftReader

/-- Forget the source-parametric presentation, giving a `HadLRConstructionAlgorithm`. -/
def toConstructionAlgorithm {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithmOn sourceDomain) : HadLRConstructionAlgorithm where
  sourceDomain := sourceDomain
  source := A.source
  tupleArity := A.tupleArity
  tupleCount := A.tupleCount
  params := A.params
  quality := A.quality
  soundnessConstant := A.soundnessConstant
  soundnessConstant_pos := A.soundnessConstant_pos
  uniformStructure := A.uniformStructure
  uniformMaps := A.uniformMaps
  instanceOf := A.instanceOf
  output_sat_trivial := A.output_sat_trivial
  output_uniformEncoding := A.output_uniformEncoding
  output_uniformListDecoding := A.output_uniformListDecoding
  output_soundnessConstant_le := A.output_soundnessConstant_le
  rightDegreeProfile := A.rightDegreeProfile
  rightDegreeProfile_le := A.rightDegreeProfile_le
  output_quality_eq := A.output_quality_eq
  output_size_le := A.output_size_le
  output_leftDegree_eq := A.output_leftDegree_eq
  output_rightDegree_profile := A.output_rightDegree_profile

/-- Convert a stored-source Had-LR algorithm to the source-parametric presentation
when its stored source domain has already been identified with the desired source.  This is
used for constructions stated with `HadLRConstructionAlgorithm`, such as Lemma 8.3; others use
`HadLRConstructionAlgorithmOn` directly. -/
def ofConstructionAlgorithmEq {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    HadLRConstructionAlgorithmOn sourceDomain := by
  cases A with
  | mk sourceDomain' source tupleArity tupleCount params quality soundnessConstant
      soundnessConstant_pos uniformStructure uniformMaps instanceOf output_sat_trivial
      output_uniformEncoding output_uniformListDecoding output_soundnessConstant_le
      rightDegreeProfile rightDegreeProfile_le output_quality_eq output_size_le
      output_leftDegree_eq output_rightDegree_profile =>
      cases hsource
      exact
        { source := source
          tupleArity := tupleArity
          tupleCount := tupleCount
          params := params
          quality := quality
          soundnessConstant := soundnessConstant
          soundnessConstant_pos := soundnessConstant_pos
          uniformStructure := uniformStructure
          uniformMaps := uniformMaps
          instanceOf := instanceOf
          output_sat_trivial := output_sat_trivial
          output_uniformEncoding := output_uniformEncoding
          output_uniformListDecoding := output_uniformListDecoding
          output_soundnessConstant_le := output_soundnessConstant_le
          rightDegreeProfile := rightDegreeProfile
          rightDegreeProfile_le := rightDegreeProfile_le
          output_quality_eq := output_quality_eq
          output_size_le := output_size_le
          output_leftDegree_eq := output_leftDegree_eq
          output_rightDegree_profile := output_rightDegree_profile }

@[simp]
theorem ofConstructionAlgorithmEq_source {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    (ofConstructionAlgorithmEq A hsource).source = A.source := by
  cases A
  cases hsource
  rfl

@[simp]
theorem ofConstructionAlgorithmEq_tupleArity {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    (ofConstructionAlgorithmEq A hsource).tupleArity = A.tupleArity := by
  cases A
  cases hsource
  rfl

@[simp]
theorem ofConstructionAlgorithmEq_tupleCount {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    (ofConstructionAlgorithmEq A hsource).tupleCount = A.tupleCount := by
  cases A
  cases hsource
  rfl

@[simp]
theorem ofConstructionAlgorithmEq_params {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    (ofConstructionAlgorithmEq A hsource).params = A.params := by
  cases A
  cases hsource
  rfl

@[simp]
theorem ofConstructionAlgorithmEq_quality {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    (ofConstructionAlgorithmEq A hsource).quality = A.quality := by
  cases A
  cases hsource
  rfl

theorem ofConstructionAlgorithmEq_rightAlphabet_card {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    @Fintype.card (ofConstructionAlgorithmEq A hsource).uniformStructure.SigmaB.Decoded inferInstance =
      @Fintype.card A.uniformStructure.SigmaB.Decoded inferInstance := by
  cases A
  cases hsource
  rfl

@[simp]
theorem ofConstructionAlgorithmEq_uniformSigmaA {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    (ofConstructionAlgorithmEq A hsource).uniformStructure.SigmaA =
      A.uniformStructure.SigmaA := by
  cases A
  cases hsource
  rfl

@[simp]
theorem ofConstructionAlgorithmEq_soundnessConstant {sourceDomain : FunctionDomain}
    (A : HadLRConstructionAlgorithm) (hsource : A.sourceDomain = sourceDomain) :
    (ofConstructionAlgorithmEq A hsource).soundnessConstant = A.soundnessConstant := by
  cases A
  cases hsource
  rfl

end HadLRConstructionAlgorithmOn

/--
The paper's tuple-uniform structural data for an RM-RR construction algorithm —
the **outer mirror** of `RMRPRUniformStructure`.

The bare `RMRRConstructionAlgorithm` record carries only numeric output laws; its
per-tuple constraint graph `(instanceOf tuple).evalGraph.graph` exposes a
tuple-dependent `Omega`/`A`/`B`/`sat`/`label`/`proj` with no tuple-uniform presentation.
This structure records exactly the tuple-uniform structural data that the §9.1 construction
carries through the five reshapes from the §10 RM-LPR base: fixed graph carriers `A`/`B`
with their `Fintype`/`DecidableEq`, a fixed reader-label set `Omega`, per-tuple
identifying equivalences (`aEquiv`/`bEquiv`/`labelEquiv`), and the uniform projection
(`proj`/`proj_uniform`).

It carries no point associator (the right evaluator has no `point` side) and no per-label
edge-fiber multiplicity.  The fiber multiplicity is not a tuple-uniform constant for
every `RMRRConstructionAlgorithm` (for the §16 composition it reduces to the §13 expander
`section16InnerLabelFiberCard`, whose tuple-independence is exactly what §13 establishes); it is
therefore reconstructed at §9.1 from the §13 reduced per-label fiber card, not stored here.

It does carry the **Def-7.5(4) tuple-evaluation law** (`targetEvalValueEquiv`/
`targetEvalPoints`/`eval_targetEvalPoints`).  Unlike the fiber multiplicity and the depth-1 sat
law (the §16 sat is a tree-SAT, not a single-root agreement, so those stay §9.1
`RMRROuterUniformData` witnesses), the Def-7.5(4) evaluation datum is tuple-uniform at every
reshape and provable for the §16 composition (`section16ComposedEval_targetEvalPoints`).  It is
proved through §13-RR (the reduced evaluator reads the underlying right vertex), the §16
composition, and the §18 concrete instances; the §8.6 switching-sides reshape inherits it from the
left side's `eval_leftEvalPoints` in `RMLeftReaderConstructionAlgorithm`.

The tree/codeword data that the inner keeps on `RMRPRTreeReaderData` lives instead at
§9.1 (`RMRROuterUniformData`, built on top of this LDRC-level carrier).  This structure is
the LDRC-level carrier of that construction geometry and does not depend on the §9.1 modules.
-/
structure RMRROuterUniformStructure
    (sourceDomain targetDomain : FunctionDomain) (tupleArity tupleCount : ℕ)
    (instanceOf :
      ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
        RightReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple) where
  /-- The fixed left/query vertex set. -/
  A : Type
  /-- The fixed right/evaluating vertex set. -/
  B : Type
  /-- The fixed reader label set `Ω_out`. -/
  Omega : Type
  /-- The fixed left/query vertex set is finite. -/
  fintypeA : Fintype A
  /-- The fixed right/evaluating vertex set is finite. -/
  fintypeB : Fintype B
  /-- The fixed reader label set is finite. -/
  fintypeOmega : Fintype Omega
  /-- The fixed left/query vertex set has decidable equality. -/
  decEqA : DecidableEq A
  /-- The fixed right/evaluating vertex set has decidable equality. -/
  decEqB : DecidableEq B
  /-- The fixed reader label set has decidable equality. -/
  decEqOmega : DecidableEq Omega
  /-- Per-tuple identification of concrete left/query vertices with the fixed carrier. -/
  aEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.graph.A ≃ A
  /-- Per-tuple identification of concrete right/evaluating vertices with the fixed carrier. -/
  bEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.graph.B ≃ B
  /-- Per-tuple identification of concrete reader labels with the fixed label set. -/
  labelEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.graph.Omega ≃ Omega
  /-- The fixed projection map. -/
  proj :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      A → (instanceOf tuple).SigmaA.Decoded → Omega → targetDomain.Decoded
  /-- Concrete projections agree with the fixed projection. -/
  proj_uniform :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (ξ : (instanceOf tuple).evalGraph.graph.Omega),
      (instanceOf tuple).evalGraph.graph.proj a σ ξ =
        proj tuple (aEquiv tuple a) σ (labelEquiv tuple ξ)
  /-- **Def 7.5(4) value identification.**  The target and source value carriers are
  the paper's common field `𝔽`; this per-tuple equivalence records the identification used by
  the Def 7.5(4) tuple-evaluation law (target-side read transported to a source value).  Unlike
  the per-label fiber multiplicity (non-uniform for the §16 composition, hence kept
  off this carrier) and the depth-1 sat law (the §16 sat is a tree-SAT, not a single-root
  agreement), this Def-7.5(4) evaluation datum is tuple-uniform at every reshape and for the §16
  composition (`section16ComposedEval_targetEvalPoints`). -/
  targetEvalValueEquiv :
    ∀ _tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      targetDomain.Value ≃ sourceDomain.Value
  /-- **Def 7.5(4) target tuple-evaluation points.**  Each right/evaluating vertex `b`
  reads its decoded target message `σ : targetDomain` at `k` fixed points of the target point
  space (`p_1,…,p_k`, paper Def 7.5(4)).  Originates from the §8.6 switched left-eval points
  (the §10 base `section10TupleNodePoint`) and passes through §13 by inheritance (the evaluator
  reads only the underlying right vertex); the §16 composition supplies it via
  `section16ComposedTargetEvalPoints`. -/
  targetEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_b : (instanceOf tuple).evalGraph.graph.B)
      (_j : Fin tupleArity),
      targetDomain.Point
  /-- **Def 7.5(4) Tuple Evaluation.**  The right evaluator reads a decoded target
  message at the fixed `targetEvalPoints`, transported through `targetEvalValueEquiv`.  This is
  the §10 base point evaluator `section10Eval` carried through the reshapes (each copies `eval`
  definitionally, `swapEvalGraph.eval := G.eval` — a `rfl`-chain) and proven for the §16
  composition by `section16ComposedEval_targetEvalPoints`.  The §9.1 `RMRROuterUniformData`
  reads its Def-7.5(4) law `eval_targetEvalPoints` off this carrier field. -/
  eval_targetEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.graph.B)
      (σ : targetDomain.Decoded)
      (j : Fin tupleArity),
      (instanceOf tuple).evalGraph.eval b σ j =
        targetEvalValueEquiv tuple (σ.1 (targetEvalPoints tuple b j))

/-- A `(D,k,N)` RM right-reader construction algorithm reducing `D ↦ D₁`. -/
structure RMRRConstructionAlgorithm where
  sourceDomain : FunctionDomain
  targetDomain : FunctionDomain
  source : ReedMullerDomainProfile
  target : ReedMullerDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : RMReaderStructuralParameters
  quality : LDRCQuality
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is positive. -/
  soundnessConstant_pos : 0 < soundnessConstant
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      RightReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple
  /-- The paper's tuple-uniform outer geometry (the outer mirror of the inner
  RM-RPR's `uniform`).  Carries the fixed graph carriers, reader-label set, uniform
  projection, and per-label edge-fiber multiplicity carried from the §10 RM-LPR base
  through the five §9.1 reshapes.  This is the LDRC-level carrier on which §9.1 builds
  the depth-1 tree geometry `RMRROuterUniformData`. -/
  outerUniform :
    RMRROuterUniformStructure sourceDomain targetDomain tupleArity tupleCount instanceOf
  /-- **Def 7.5 B-vertex alphabet coherence.**  The materialized B-vertex
  alphabet `targetDomain` (the function domain the `RightReaderLDRC` B vertices read)
  must be the Reed-Muller domain `𝒟̃` described by the numeric `target` profile: its
  point space has cardinality `|𝔽|^{m̃}`.  This invariant rules out a mismatch between
  `target` power-reduced to dim `4b` and `targetDomain` left as the dim-4 `Σ_A`
  (`|𝔽|^4 ≠ |𝔽|^{4b}`).  Stated
  point-cardinality-wise because `ReedMullerDomainProfile` is field-free; the value-side
  identification `𝔽` is supplied separately by the §16 geometry's `innerValueEquiv`. -/
  targetDomain_card_coherent :
    Fintype.card targetDomain.Point = target.fieldCard ^ target.dimension
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      RightReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.graph.A),
        (instanceOf tuple).evalGraph.graph.leftDegreeAt a = params.degLeft
  output_rightDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.graph.B),
        (instanceOf tuple).evalGraph.graph.rightDegreeAt b = params.degRight
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant

/--
The paper's uniform-structure data for an RM-RPR construction algorithm.

For the right+point variant, points live on the left/query side `A`.  This is
the structural reading of the paper's "uniform in point association": fixed
graph carriers, fixed label/alphabet data, and a fixed point associator,
compatible with each concrete tuple instance.  It deliberately does not require
a tuple-independent satisfaction predicate; §16 uses each concrete inner
reader's `sat`, as in the paper's construction of `G_in^{b_out}`.
-/
structure RMRPRUniformStructure
    (sourceDomain targetDomain : FunctionDomain) (tupleArity tupleCount : ℕ)
    (instanceOf :
      ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
        RightPointReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple) where
  /-- The fixed left alphabet `Σ_A`. -/
  sigmaA : FunctionDomain
  /-- The fixed left/query vertex set. -/
  A : Type
  /-- The fixed right/evaluating vertex set. -/
  B : Type
  /-- The fixed label set. -/
  Omega : Type
  /-- The fixed left/query vertex set is finite. -/
  fintypeA : Fintype A
  /-- The fixed right/evaluating vertex set is finite. -/
  fintypeB : Fintype B
  /-- The fixed label set is finite. -/
  fintypeOmega : Fintype Omega
  /-- The fixed left/query vertex set has decidable equality. -/
  decEqA : DecidableEq A
  /-- The fixed right/evaluating vertex set has decidable equality. -/
  decEqB : DecidableEq B
  /-- The fixed label set has decidable equality. -/
  decEqOmega : DecidableEq Omega
  /-- Per-tuple identification of concrete left/query vertices with the fixed carrier. -/
  aEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.base.graph.A ≃ A
  /-- Per-tuple identification of concrete right/evaluating vertices with the fixed carrier. -/
  bEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.base.graph.B ≃ B
  /-- Per-tuple identification of concrete left alphabets with the fixed alphabet. -/
  sigmaAEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).SigmaA.Decoded ≃ sigmaA.Decoded
  /-- Per-tuple identification of concrete encoded left alphabets with the fixed
  encoded alphabet. -/
  sigmaAEncodedEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).SigmaA.Encoded ≃ sigmaA.Encoded
  /-- Encoded alphabet transport commutes with decoding. -/
  sigmaAEncodedEquiv_decoded :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (σ : (instanceOf tuple).SigmaA.Encoded),
      FunctionDomain.encodedToDecoded sigmaA (sigmaAEncodedEquiv tuple σ) =
        sigmaAEquiv tuple (FunctionDomain.encodedToDecoded (instanceOf tuple).SigmaA σ)
  /-- Per-tuple identification of concrete label sets with the fixed label set. -/
  labelEquiv :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.base.graph.Omega ≃ Omega
  /-- For every concrete left/query vertex and fixed uniform label, select an
  outgoing edge with that label.  This is the Def. 7.6 structural incidence used
  in §16's completeness proof when it chooses an edge
  `(a_in,b_in)` with label `ξ_in`. -/
  outEdgeOfLabel :
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) →
      (instanceOf tuple).evalGraph.base.graph.A → Omega →
        (instanceOf tuple).evalGraph.base.graph.Edge
  /-- The selected edge leaves the requested concrete left/query vertex. -/
  outEdgeOfLabel_left :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A) (ξ : Omega),
      (instanceOf tuple).evalGraph.base.graph.left (outEdgeOfLabel tuple a ξ) = a
  /-- The selected edge has the requested uniform label. -/
  outEdgeOfLabel_label :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A) (ξ : Omega),
      labelEquiv tuple ((instanceOf tuple).evalGraph.base.graph.label
        (outEdgeOfLabel tuple a ξ)) = ξ
  /-- The fixed point associator on the left/query side. -/
  pointAssoc : A → sourceDomain.Point
  /-- Concrete point maps agree with the fixed point associator. -/
  pointAssoc_uniform :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A),
      (instanceOf tuple).evalGraph.point a = pointAssoc (aEquiv tuple a)
  /-- The fixed projection map. -/
  proj : A → sigmaA.Decoded → Omega → targetDomain.Decoded
  /-- Concrete projections agree with the fixed projection. -/
  proj_uniform :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A)
      (σ : (instanceOf tuple).SigmaA.Decoded)
      (ξ : (instanceOf tuple).evalGraph.base.graph.Omega),
      (instanceOf tuple).evalGraph.base.graph.proj a σ ξ =
        proj (aEquiv tuple a) (sigmaAEquiv tuple σ) (labelEquiv tuple ξ)

namespace RMRPRUniformStructure

variable {sourceDomain targetDomain : FunctionDomain} {tupleArity tupleCount : ℕ}
variable {instanceOf :
  ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
    RightPointReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple}

/-- The fixed point associator has the same constant fibers as the concrete RM-RPR instances. -/
theorem pointAssoc_regular
    (uniform : RMRPRUniformStructure sourceDomain targetDomain tupleArity tupleCount instanceOf)
    (pointAssociationMultiplicity : ℕ)
    (hregular :
      ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) (p : sourceDomain.Point),
        Fintype.card {a : (instanceOf tuple).evalGraph.base.graph.A //
          (instanceOf tuple).evalGraph.point a = p} = pointAssociationMultiplicity)
    (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point) (p : sourceDomain.Point) :
    letI := uniform.fintypeA
    Fintype.card {a : uniform.A // uniform.pointAssoc a = p} =
      pointAssociationMultiplicity := by
  classical
  let := uniform.fintypeA
  rw [← hregular tuple p]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun x =>
        ⟨(uniform.aEquiv tuple).symm x.1, by
          calc
            (instanceOf tuple).evalGraph.point ((uniform.aEquiv tuple).symm x.1)
                = uniform.pointAssoc
                    (uniform.aEquiv tuple ((uniform.aEquiv tuple).symm x.1)) :=
                  uniform.pointAssoc_uniform tuple ((uniform.aEquiv tuple).symm x.1)
            _ = uniform.pointAssoc x.1 := by rw [Equiv.apply_symm_apply]
            _ = p := x.2⟩
      invFun := fun y =>
        ⟨uniform.aEquiv tuple y.1, by
          rw [← uniform.pointAssoc_uniform tuple y.1]
          exact y.2⟩
      left_inv := by
        intro x
        ext
        exact Equiv.apply_symm_apply (uniform.aEquiv tuple) x.1
      right_inv := by
        intro y
        ext
        exact Equiv.symm_apply_apply (uniform.aEquiv tuple) y.1 }

end RMRPRUniformStructure

/--
A `(D,k,N)` RM right+point-reader construction algorithm reducing `D ↦ D₁`,
carrying the paper's uniform point-reader structure from Lemma 8.8.
-/
structure RMRPRConstructionAlgorithm where
  sourceDomain : FunctionDomain
  targetDomain : FunctionDomain
  source : ReedMullerDomainProfile
  target : ReedMullerDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : RMReaderStructuralParameters
  depth_eq_one : params.depth = 1
  quality : LDRCQuality
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      RightPointReaderLDRC sourceDomain targetDomain tupleArity tupleCount tuple
  uniform : RMRPRUniformStructure sourceDomain targetDomain tupleArity tupleCount instanceOf
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is nonnegative. -/
  soundnessConstant_nonneg : 0 ≤ soundnessConstant
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant
  /-- The source point space is nonempty. -/
  sourcePointNonempty : Nonempty sourceDomain.Point
  /-- The source decoded-message space is nonempty. -/
  sourceDecodedNonempty : Nonempty sourceDomain.Decoded
  /-- The uniform right/evaluating carrier is nonempty. -/
  uniformBNonempty : Nonempty uniform.B
  /-- A relative-agreement bound for the decoded source code. -/
  sourceCodeRelativeDistance : ℝ
  /-- The decoded source-code agreement bound is nonnegative. -/
  sourceCodeRelativeDistance_nonneg : 0 ≤ sourceCodeRelativeDistance
  /-- The stored decoded source-code agreement bound is at most `d'/|F|`. -/
  sourceCodeRelativeDistance_le :
    sourceCodeRelativeDistance ≤ (source.decodingDegree : ℝ) / (source.fieldCard : ℝ)
  /-- Distinct decoded source messages agree on at most `sourceCodeRelativeDistance`
  fraction of source points. -/
  source_code_relative_distance :
    ∀ f g : sourceDomain.Decoded, f ≠ g →
      Probability.eventProb (fun p : sourceDomain.Point => f.1 p = g.1 p)
        ≤ sourceCodeRelativeDistance
  pointAssociationMultiplicity : ℕ
  pointAssociationMultiplicity_pos : 0 < pointAssociationMultiplicity
  output_pointAssociation_regular :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (p : sourceDomain.Point),
        Fintype.card {a : (instanceOf tuple).evalGraph.base.graph.A //
          (instanceOf tuple).evalGraph.point a = p} = pointAssociationMultiplicity
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      RightPointReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A),
        (instanceOf tuple).evalGraph.base.graph.leftDegreeAt a = params.degLeft
  output_rightDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.base.graph.B),
        (instanceOf tuple).evalGraph.base.graph.rightDegreeAt b = params.degRight
  /-- The common number of edges leaving a fixed left vertex and carrying a fixed
  reader label.  After §8.6 switching-sides this fiber is the singleton selected by
  `SwapEdgeEnum.enum_roundtrip` (so the base value is `1`); §8.5(5) right-degree
  reduction multiplies it by the expander degree `T(Δ)`. -/
  labelFiberMultiplicity : ℕ
  /-- The per-label edge-fiber multiplicity is positive. -/
  labelFiberMultiplicity_pos : 0 < labelFiberMultiplicity
  /-- The per-label edge fiber over every left vertex `a` and reader label `ξ`
  has the same cardinality `labelFiberMultiplicity`, uniformly over all tuples. -/
  output_labelFiberCard_regular :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).evalGraph.base.graph.A)
      (ξ : (instanceOf tuple).evalGraph.base.graph.Omega),
        @Fintype.card {e : (instanceOf tuple).evalGraph.base.graph.Edge //
          (instanceOf tuple).evalGraph.base.graph.left e = a ∧
          (instanceOf tuple).evalGraph.base.graph.label e = ξ}
          (Fintype.ofFinite _) = labelFiberMultiplicity
  /-- **Def 7.5 B-vertex alphabet coherence (§9.2 inner mirror of
  `RMRRConstructionAlgorithm.targetDomain_card_coherent`).**  The materialized B-vertex alphabet
  `targetDomain` (the function domain the right/evaluating vertices of this RM-RPR read) is the
  reduced Reed-Muller domain `𝒟̃` described by the numeric `target` profile, so its point space has
  cardinality `|𝔽|^{m̃}`. This rules out a mismatch between `target` power-reduced to dim `m̃` and
  `targetDomain` left as the dim-4 `Σ_A`. Discharged at the §9.2 site from the dim-m̃
  alphabet-materialization lift (`substSigmaA_rmLeftPointReader`), mirroring the §9.1
  `lemma91Step3_targetDomain_card_coherent`. -/
  targetDomain_card_coherent :
    Fintype.card targetDomain.Point = target.fieldCard ^ target.dimension
  /-- The target and source value carriers are the paper's common field `𝔽`; this
  per-tuple equivalence records the identification used by the Def 7.5(4) tuple
  evaluation law (target-side read transported to a source value). -/
  targetEvalValueEquiv :
    ∀ _tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      targetDomain.Value ≃ sourceDomain.Value
  /-- **Def 7.5(4) target tuple-evaluation points.**  Each right/evaluating vertex
  `b` reads its decoded target message `σ : targetDomain` at `k` fixed points of
  the target point space `targetDomain.Point` (`p_1,…,p_k ∈ 𝔽^{w'}`, paper Def
  7.5(4)).  Originates from the §8.6 switched left-eval points and passes through
  §8.5(5) by inheritance (the evaluator reads only the underlying right vertex). -/
  targetEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (_b : (instanceOf tuple).evalGraph.base.graph.B)
      (_j : Fin tupleArity),
      targetDomain.Point
  /-- **Def 7.5(4) Tuple Evaluation.**  The right evaluator reads a decoded target
  message at the fixed `targetEvalPoints`, transported through
  `targetEvalValueEquiv`.  The §16 composition uses this inner RM-RPR law to prove
  `section16ComposedEval_targetEvalPoints`. -/
  eval_targetEvalPoints :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).evalGraph.base.graph.B)
      (σ : targetDomain.Decoded)
      (j : Fin tupleArity),
      (instanceOf tuple).evalGraph.base.eval b σ j =
        targetEvalValueEquiv tuple (σ.1 (targetEvalPoints tuple b j))
  /-- **`targetEvalPoints` is independent of `b`.**  The right
  evaluator's `k` fixed query points do not depend on which evaluating vertex `b` is reading:
  they descend from the §10 base `leftEvalPoints := fun _ _ j => section10TupleNodePoint scalars j`
  (in `PCP.MRTwoQuery.Section10.RMLPRConstruction`, ignoring tuple and vertex), carried through
  every reshape by inheritance.  This is the inner mirror of the outer-bundle fact used to define
  the §16 `innerEvalAtSlot` (b-free inner eval slot).  Discharged at the §8.6 switch from the LPR
  `leftEvalPoints` a-independence carrier `leftEvalPoints_aIndep`. -/
  targetEvalPoints_bIndep :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b b' : (instanceOf tuple).evalGraph.base.graph.B)
      (j : Fin tupleArity),
      targetEvalPoints tuple b j = targetEvalPoints tuple b' j
  /-- **`targetEvalValueEquiv` is independent of the tuple.**  The
  target↔source field-value transport is the same equivalence for every tuple input.  This is
  the inner mirror of the outer `lemma91_step3_targetEvalValueEquiv_eq`:
  the §8.6 switch defines `targetEvalValueEquiv tuple = (valueEquivOfEq (dat.sigmaA_uniform
  tuple)).symm.trans (A.leftEvalValueEquiv tuple)`, and both factors are tuple-independent
  field-casts (the §10 base `leftEvalValueEquiv = Equiv.refl F`, preserved by HEq through the
  reshapes).  Needed to define the §16 `targetValueEquiv` (a single equiv) from the tuple-indexed
  `inner.targetEvalValueEquiv`, closing `targetValueEquiv_factors`. -/
  targetEvalValueEquiv_tupleIndep :
    ∀ (tuple tuple' : Fin tupleCount → Fin tupleArity → sourceDomain.Point),
      targetEvalValueEquiv tuple = targetEvalValueEquiv tuple'

/--
The uniform inner label set of an RM-RPR has at most the advertised left degree.

Pick a concrete left/query vertex from point-association regularity, then send
each uniform label to the selected outgoing edge carrying that label.  The
label-selection law makes this map injective, and left-regularity identifies the
outgoing-edge count with `degLeft`.
-/
theorem RMRPRConstructionAlgorithm.uniformOmega_card_le_degLeft
    (inner : RMRPRConstructionAlgorithm) :
    @Fintype.card inner.uniform.Omega inner.uniform.fintypeOmega ≤ inner.params.degLeft := by
  classical
  let p : inner.sourceDomain.Point := Classical.choice inner.sourcePointNonempty
  let tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point :=
    fun _ _ => p
  have hfiber := inner.output_pointAssociation_regular tuple p
  have hfiber_pos :
      0 <
        Fintype.card {a : (inner.instanceOf tuple).evalGraph.base.graph.A //
          (inner.instanceOf tuple).evalGraph.point a = p} := by
    rw [hfiber]
    exact inner.pointAssociationMultiplicity_pos
  obtain ⟨ap⟩ := Fintype.card_pos_iff.mp hfiber_pos
  let a : (inner.instanceOf tuple).evalGraph.base.graph.A := ap.1
  let : Fintype inner.uniform.Omega := inner.uniform.fintypeOmega
  let outgoing :=
    {e : (inner.instanceOf tuple).evalGraph.base.graph.Edge //
      (inner.instanceOf tuple).evalGraph.base.graph.left e = a}
  let edgeOfLabel : inner.uniform.Omega → outgoing := fun ξ =>
    ⟨inner.uniform.outEdgeOfLabel tuple a ξ,
      inner.uniform.outEdgeOfLabel_left tuple a ξ⟩
  have hinj : Function.Injective edgeOfLabel := by
    intro ξ η h
    have hval :
        inner.uniform.outEdgeOfLabel tuple a ξ =
          inner.uniform.outEdgeOfLabel tuple a η :=
      congrArg Subtype.val h
    have hlabel :
        inner.uniform.labelEquiv tuple
            ((inner.instanceOf tuple).evalGraph.base.graph.label
              (inner.uniform.outEdgeOfLabel tuple a ξ)) =
          inner.uniform.labelEquiv tuple
            ((inner.instanceOf tuple).evalGraph.base.graph.label
              (inner.uniform.outEdgeOfLabel tuple a η)) := by
      rw [hval]
    rw [inner.uniform.outEdgeOfLabel_label tuple a ξ,
      inner.uniform.outEdgeOfLabel_label tuple a η] at hlabel
    exact hlabel
  calc
    @Fintype.card inner.uniform.Omega inner.uniform.fintypeOmega
        ≤ Fintype.card outgoing :=
          Fintype.card_le_of_injective edgeOfLabel hinj
    _ = inner.params.degLeft := inner.output_leftDegree_eq tuple a

/--
An `RM ⋄ Had` left-reader construction algorithm, with the uniformity and
tuple-independent right-degree profile needed by Lemmas 8.5 and 8.7.
-/
structure RMHadLRConstructionAlgorithm where
  sourceDomain : FunctionDomain
  source : RMHadamardDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : EdgeReaderStructuralParameters
  quality : LDRCQuality
  /-- A construction-level soundness constant, uniform over all tuple inputs. -/
  soundnessConstant : ℝ
  /-- The construction-level soundness constant is positive. -/
  soundnessConstant_pos : 0 < soundnessConstant
  uniformStructure : UniformLeftReaderStructure sourceDomain tupleArity tupleCount
  uniformMaps :
    UniformLeftReaderMaps sourceDomain tupleArity tupleCount uniformStructure
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      UniformLeftReaderLDRC sourceDomain tupleArity tupleCount uniformStructure tuple
  output_sat_trivial :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : uniformStructure.A) (sigmaA : uniformStructure.SigmaA.Decoded),
        (instanceOf tuple).sat a sigmaA
  output_uniformEncoding :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (f : sourceDomain.Encoded) (e : (instanceOf tuple).Edge),
        ((instanceOf tuple).sat ((instanceOf tuple).left e)
            (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
              (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e))) ∧
          (instanceOf tuple).proj ((instanceOf tuple).left e)
              (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
                (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e)))
              ((instanceOf tuple).label e) =
            FunctionDomain.encodedToDecoded uniformStructure.SigmaB
              (uniformMaps.rightEncoder f ((instanceOf tuple).right e))) ∧
          (∀ j : Fin tupleArity,
            (instanceOf tuple).eval ((instanceOf tuple).left e)
                (FunctionDomain.encodedToDecoded uniformStructure.SigmaA
                  (uniformMaps.leftEncoder tuple f ((instanceOf tuple).left e))) j =
              (FunctionDomain.encodedToDecoded sourceDomain f).1
                (tuple (uniformStructure.tupleIndex ((instanceOf tuple).left e)) j))
  output_uniformListDecoding :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (CB : uniformStructure.B → uniformStructure.SigmaB.Decoded) {δ : ℝ},
        quality.deltaMin ≤ δ → δ < 1 →
          ((uniformMaps.listDecoder CB δ).length : ℝ) ≤
              quality.listMax.bound δ ∧
            ∀ CA : uniformStructure.A → uniformStructure.SigmaA.Decoded,
              @Probability.eventProb (instanceOf tuple).Edge (instanceOf tuple).fintypeEdge
                (fun e : (instanceOf tuple).Edge =>
                  ((instanceOf tuple).sat ((instanceOf tuple).left e)
                      (CA ((instanceOf tuple).left e)) ∧
                    (instanceOf tuple).proj ((instanceOf tuple).left e)
                        (CA ((instanceOf tuple).left e))
                        ((instanceOf tuple).label e) =
                      CB ((instanceOf tuple).right e)) ∧
                    ∀ f, f ∈ uniformMaps.listDecoder CB δ →
                      ¬ ∀ j : Fin tupleArity,
                        (instanceOf tuple).eval ((instanceOf tuple).left e)
                            (CA ((instanceOf tuple).left e)) j =
                          f.1
                            (tuple
                              (uniformStructure.tupleIndex ((instanceOf tuple).left e)) j))
                ≤ (instanceOf tuple).soundnessConstant * δ
  /-- Every concrete output's soundness constant is bounded by the uniform constant. -/
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant
  rightDegreeProfile : uniformStructure.B → ℕ
  rightDegreeProfile_le : ∀ b : uniformStructure.B, rightDegreeProfile b ≤ params.degRight
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      UniformLeftReaderLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : uniformStructure.A),
        UniformLeftReaderLDRC.leftDegreeAt (instanceOf tuple) a = params.degLeft
  output_rightDegree_profile :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : uniformStructure.B),
        UniformLeftReaderLDRC.rightDegreeAt (instanceOf tuple) b = rightDegreeProfile b

namespace RMHadLRConstructionAlgorithm

/-- The ordinary left-reader output induced by an RM-Hadamard LR algorithm. -/
def output (A : RMHadLRConstructionAlgorithm)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    LeftReaderLDRC A.sourceDomain A.tupleArity A.tupleCount tuple :=
  (A.instanceOf tuple).toLeftReader

end RMHadLRConstructionAlgorithm

/--
An RM-Hadamard left-reader construction algorithm whose outputs are right
regular.  This is the extra hypothesis produced by Lemma 8.5 and required by
Lemma 8.9 / 18.1.
-/
structure RightRegularRMHadLRConstructionAlgorithm
    extends RMHadLRConstructionAlgorithm where
  output_rightDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : uniformStructure.B),
        UniformLeftReaderLDRC.rightDegreeAt (instanceOf tuple) b = params.degRight

namespace RightRegularRMHadLRConstructionAlgorithm

/-- The ordinary left-reader output induced by a right-regular RM-Hadamard LR algorithm. -/
def output (A : RightRegularRMHadLRConstructionAlgorithm)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    LeftReaderLDRC A.sourceDomain A.tupleArity A.tupleCount tuple :=
  (A.instanceOf tuple).toLeftReader

end RightRegularRMHadLRConstructionAlgorithm

/-- An edge-reading bipartite LDRC construction algorithm for an `RM ⋄ Had` domain. -/
structure EdgeReadingLDRCConstructionAlgorithm where
  sourceDomain : FunctionDomain
  source : RMHadamardDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  params : EdgeReaderStructuralParameters
  quality : LDRCQuality
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  instanceOf :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      EdgeReadingLDRC sourceDomain tupleArity tupleCount tuple
  output_quality_eq :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).quality = quality
  output_size_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      EdgeReadingLDRC.graphSize (instanceOf tuple) ≤ params.size
  output_leftDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (a : (instanceOf tuple).graph.A),
        (instanceOf tuple).graph.leftDegreeAt a = params.degLeft
  output_rightDegree_eq :
    ∀ (tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point)
      (b : (instanceOf tuple).graph.B),
        (instanceOf tuple).graph.rightDegreeAt b = params.degRight
  output_soundnessConstant_le :
    ∀ tuple : Fin tupleCount → Fin tupleArity → sourceDomain.Point,
      (instanceOf tuple).soundnessConstant ≤ soundnessConstant

/-- Maximum of three real quantities, used for the displayed `δ_min` formulas. -/
def max3 (a b c : ℝ) : ℝ :=
  max a (max b c)

/-- The displayed list bound `l_max(δ) = 2 / δ` from Lemmas 8.1 and 8.2. -/
def twoOverDeltaListMax (δ : ℝ) : ℝ :=
  2 / δ

/-- The displayed list bound `l_max(δ) = 2 / δ^3` from Lemma 8.3. -/
def twoOverDeltaCubedListMax (δ : ℝ) : ℝ :=
  2 / δ ^ (3 : ℕ)

/-- The Lemma 8.3 list bound is polynomial in `1 / δ`. -/
def twoOverDeltaCubed_polynomialListBoundWitness :
    PolynomialListBoundWitness twoOverDeltaCubedListMax where
  constant := 2
  exponent := 3
  constant_pos := by norm_num
  exponent_nonneg := by norm_num
  bound := by
    intro δ hδ _hδ_lt
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    have hrpow :
        Real.rpow (PCP.inverseErrorScale δ) (3 : ℝ) =
          (PCP.inverseErrorScale δ) ^ (3 : ℕ) :=
      Real.rpow_natCast _ 3
    rw [twoOverDeltaCubedListMax, hrpow]
    unfold PCP.inverseErrorScale
    field_simp [hδ_ne]
    norm_num

/-- Lemma 8.3 displayed lower-error threshold for the Had-LR construction. -/
def hadLRDeltaMin (source : HadamardDomainProfile) : ℝ :=
  2 * Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 6)

/-- The Lemma 8.3 lower-error threshold is positive. -/
theorem hadLRDeltaMin_pos (source : HadamardDomainProfile) :
    0 < hadLRDeltaMin source := by
  have hcard : (0 : ℝ) < source.fieldCard := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one source.one_lt_fieldCard
  have hbase : (0 : ℝ) < (1 : ℝ) / (source.fieldCard : ℝ) :=
    div_pos zero_lt_one hcard
  have hpow :
      0 < Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 6 : ℝ) :=
    Real.rpow_pos_of_pos hbase _
  unfold hadLRDeltaMin
  nlinarith

/-- `(1/64)^{1/6} = 1/2`: the boundary case `|L| = 64 = 2^6` of the Lemma 8.3 threshold. -/
theorem rpow_one_div_64_eq_half : Real.rpow ((1:ℝ)/64) (1/6) = (1:ℝ)/2 := by
  rw [show ((1:ℝ)/64) = ((1:ℝ)/2)^(6:ℕ) by norm_num,
      show (1/6 : ℝ) = ((6:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

/-- For a Hadamard field with `|F| > 64`, the Lemma 8.3 threshold
`δ_min = 2·(1/|F|)^{1/6} < 1`: `|F| > 64 = 2^6` gives
`(1/|F|)^{1/6} < (1/64)^{1/6} = 1/2`, so `2·(1/|F|)^{1/6} < 1`. -/
theorem hadLRDeltaMin_lt_one_of_64_lt (source : HadamardDomainProfile)
    (h : 64 < source.fieldCard) : hadLRDeltaMin source < 1 := by
  have hcard : (64:ℝ) < (source.fieldCard : ℝ) := by exact_mod_cast h
  have hlt : ((1:ℝ) / (source.fieldCard : ℝ)) < ((1:ℝ)/64) := by
    apply div_lt_div_of_pos_left (by norm_num) (by norm_num) hcard
  have hbase_pos : (0:ℝ) ≤ (1:ℝ) / (source.fieldCard : ℝ) := by positivity
  have hmono : Real.rpow ((1:ℝ) / (source.fieldCard : ℝ)) (1/6) <
      Real.rpow ((1:ℝ)/64) (1/6) := Real.rpow_lt_rpow hbase_pos hlt (by norm_num)
  rw [rpow_one_div_64_eq_half] at hmono
  unfold hadLRDeltaMin
  nlinarith [hmono]

/-- `(1/2^30)^{1/6} = 1/32`: the boundary case `|L| = 2^30 = 32^6` of the §9.6 Corollary-17
inner-`δ_min` quarter threshold. -/
theorem rpow_one_div_two_pow_30_eq_inv_32 :
    Real.rpow ((1:ℝ)/(2^30)) (1/6) = (1:ℝ)/32 := by
  rw [show ((1:ℝ)/(2^30)) = ((1:ℝ)/32)^(6:ℕ) by norm_num,
      show (1/6 : ℝ) = ((6:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

/-- **§9.6 Corollary-17 inner-`δ_min` 16th threshold.**  For a Hadamard field with `|F| > 2^30`, the
Lemma 8.3 threshold `δ_min = 2·(1/|F|)^{1/6}` is `< 1/16`, so the right-degree-reduced
`coreExternals` product `√δ_min < 1/4` (the first branch of `inner_deltaMin_small`'s
`4·δ_min,reduced < 1`).  `|F| > 2^30 = 32^6` gives `(1/|F|)^{1/6} < (1/2^30)^{1/6} = 1/32`, so
`2·(1/|F|)^{1/6} < 1/16`.  This applies to the inner-`δ_min` absorption whenever the subfield
satisfies `2^30 < |K_in|`, as the grid bound `(4·4096²·m)^8 ≫ 2^30` provides. -/
theorem hadLRDeltaMin_lt_sixteenth_of_two_pow_30_lt (source : HadamardDomainProfile)
    (h : 2 ^ 30 < source.fieldCard) : hadLRDeltaMin source < (1 : ℝ) / 16 := by
  have hcard : ((2:ℝ)^30) < (source.fieldCard : ℝ) := by exact_mod_cast h
  have hlt : ((1:ℝ) / (source.fieldCard : ℝ)) < ((1:ℝ)/(2^30)) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity) hcard
  have hbase_pos : (0:ℝ) ≤ (1:ℝ) / (source.fieldCard : ℝ) := by positivity
  have hmono : Real.rpow ((1:ℝ) / (source.fieldCard : ℝ)) (1/6) <
      Real.rpow ((1:ℝ)/(2^30)) (1/6) := Real.rpow_lt_rpow hbase_pos hlt (by norm_num)
  rw [rpow_one_div_two_pow_30_eq_inv_32] at hmono
  unfold hadLRDeltaMin
  nlinarith [hmono]

/-- For a Hadamard field with `|F| > 64`, `√(δ_min) < 1` (the first branch of the
Lemma 8.5 right-degree-reduced threshold). -/
theorem sqrt_hadLRDeltaMin_lt_one_of_64_lt (source : HadamardDomainProfile)
    (h : 64 < source.fieldCard) : Real.sqrt (hadLRDeltaMin source) < 1 := by
  calc Real.sqrt (hadLRDeltaMin source) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (le_of_lt (hadLRDeltaMin_pos source))
          (hadLRDeltaMin_lt_one_of_64_lt source h)
    _ = 1 := Real.sqrt_one

/-- The number `M = binom(m + d, m)` of degree-`≤ d` monomials. -/
def rmHadMonomialCount (source : RMHadamardDomainProfile) : ℕ :=
  Nat.choose (source.rm.dimension + source.rm.encodingDegree) source.rm.dimension

/-- The Hadamard dimension `M * τ` associated with an `RM ⋄ Had` domain. -/
def rmHadAssociatedHadamardDimension (source : RMHadamardDomainProfile) : ℕ :=
  rmHadMonomialCount source * source.extensionDegree

/-- The associated Hadamard dimension has at least the `τ` coordinate directions coming from
the field-extension factor. -/
theorem extensionDegree_le_rmHadAssociatedHadamardDimension
    (source : RMHadamardDomainProfile) :
    source.extensionDegree ≤ rmHadAssociatedHadamardDimension source := by
  unfold rmHadAssociatedHadamardDimension rmHadMonomialCount
  exact Nat.le_mul_of_pos_left source.extensionDegree
    (Nat.choose_pos (by omega))

/-- The monomial count `M = binom(dim + encDeg, dim)` is at least `encDeg + 1`, provided
`dim ≥ 1`.  This is the paper's Hadamard dimension (the encoding of the RM coefficient vector):
since `binom(dim+encDeg, dim) = binom(encDeg+dim, encDeg) ≥ binom(encDeg+1, encDeg) = encDeg+1`. -/
theorem encodingDegree_succ_le_rmHadMonomialCount
    (source : RMHadamardDomainProfile) (hdim : 1 ≤ source.rm.dimension) :
    source.rm.encodingDegree + 1 ≤ rmHadMonomialCount source := by
  unfold rmHadMonomialCount
  -- `binom(dim+encDeg, dim) = binom(encDeg+dim, encDeg)`
  have hsymm :
      Nat.choose (source.rm.dimension + source.rm.encodingDegree) source.rm.dimension =
        Nat.choose (source.rm.encodingDegree + source.rm.dimension) source.rm.encodingDegree := by
    rw [Nat.add_comm source.rm.dimension source.rm.encodingDegree]
    exact (Nat.choose_symm_add).symm
  rw [hsymm]
  -- `binom(encDeg+1, encDeg) = binom(encDeg+1, 1) = encDeg+1`
  have hbase :
      Nat.choose (source.rm.encodingDegree + 1) source.rm.encodingDegree =
        source.rm.encodingDegree + 1 := by
    rw [Nat.choose_symm_add (a := source.rm.encodingDegree) (b := 1)]
    exact Nat.choose_one_right _
  calc source.rm.encodingDegree + 1
      = Nat.choose (source.rm.encodingDegree + 1) source.rm.encodingDegree := hbase.symm
    _ ≤ Nat.choose (source.rm.encodingDegree + source.rm.dimension)
          source.rm.encodingDegree :=
        Nat.choose_le_choose _ (by omega)

/-- The associated Hadamard dimension `M·τ` is at least `encDeg + 1` (since `τ ≥ 1`), provided
`dim ≥ 1`.  This is the paper's budget: the Hadamard dimension is the monomial count `M`,
which is large because the encoding degree `d = (h-1)m` is large. -/
theorem encodingDegree_succ_le_rmHadAssociatedHadamardDimension
    (source : RMHadamardDomainProfile) (hdim : 1 ≤ source.rm.dimension) :
    source.rm.encodingDegree + 1 ≤ rmHadAssociatedHadamardDimension source := by
  unfold rmHadAssociatedHadamardDimension
  calc source.rm.encodingDegree + 1
      ≤ rmHadMonomialCount source :=
        encodingDegree_succ_le_rmHadMonomialCount source hdim
    _ ≤ rmHadMonomialCount source * source.extensionDegree :=
        Nat.le_mul_of_pos_right _ source.extensionDegree_pos

/-- **Exponential lower bound on the central binomial coefficient: `2^n ≤ binom(2n, n)`.**

Proved by induction via mathlib's `Nat.succ_mul_centralBinom_succ`
(`(n+1)·C(2(n+1),n+1) = 2·(2n+1)·C(2n,n)`): from `2^n ≤ C(2n,n)` we get
`(n+1)·C(2(n+1),n+1) = 2·(2n+1)·C(2n,n) ≥ 2·(n+1)·2^n = (n+1)·2^(n+1)`, so dividing by
`n+1` yields `2^(n+1) ≤ C(2(n+1),n+1)`.  This is the central-binomial bound the §9.4 Hadamard
arity budget needs (`binom(2w, w) ≥ 2^w`, exponential in the §9.3-output dimension `w`). -/
theorem two_pow_le_centralBinom (n : ℕ) : 2 ^ n ≤ Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := Nat.succ_mul_centralBinom_succ n
    -- `(n+1)·C(2(n+1),n+1) = 2·(2n+1)·C(2n,n) ≥ (n+1)·2^(n+1)`
    have hge : (n + 1) * (2 ^ (n + 1)) ≤ (n + 1) * Nat.centralBinom (n + 1) := by
      rw [hstep]
      calc (n + 1) * 2 ^ (n + 1)
          = 2 * (n + 1) * 2 ^ n := by ring
        _ ≤ 2 * (2 * n + 1) * 2 ^ n := by
            have : 2 * (n + 1) ≤ 2 * (2 * n + 1) := by omega
            exact Nat.mul_le_mul_right _ this
        _ ≤ 2 * (2 * n + 1) * Nat.centralBinom n := Nat.mul_le_mul_left _ ih
    exact Nat.le_of_mul_le_mul_left hge (Nat.succ_pos n)

/-- **The monomial count `M = binom(dim + encDeg, dim)` is at least `2^dim`, provided
`dim ≤ encDeg`.**

Since `dim ≤ encDeg`, `binom(dim + encDeg, dim) ≥ binom(dim + dim, dim) = binom(2·dim, dim)
= centralBinom dim ≥ 2^dim` (the latter by `two_pow_le_centralBinom`).  This is the
exponential (in the §9.3-output dimension) Hadamard budget: when `dim = encDeg = w`
(the §9.3 output's `target_dimension_eq_encodingDegree`), `M = binom(2w, w) ≥ 2^w`. -/
theorem two_pow_dimension_le_rmHadMonomialCount
    (source : RMHadamardDomainProfile)
    (hle : source.rm.dimension ≤ source.rm.encodingDegree) :
    2 ^ source.rm.dimension ≤ rmHadMonomialCount source := by
  unfold rmHadMonomialCount
  calc 2 ^ source.rm.dimension
      ≤ Nat.centralBinom source.rm.dimension := two_pow_le_centralBinom _
    _ = Nat.choose (2 * source.rm.dimension) source.rm.dimension :=
        Nat.centralBinom_eq_two_mul_choose _
    _ ≤ Nat.choose (source.rm.dimension + source.rm.encodingDegree) source.rm.dimension := by
        apply Nat.choose_le_choose
        omega

/-- **The associated Hadamard dimension `M·τ` is at least `2^dim`, provided `dim ≤ encDeg`.**

`M·τ ≥ M ≥ 2^dim` (the first step by `τ ≥ 1`, the second by
`two_pow_dimension_le_rmHadMonomialCount`).  This is the paper's §9.6 arity budget: the
Hadamard dimension is the monomial count `M`, which is exponentially large in the §9.3-output RM
dimension. -/
theorem two_pow_dimension_le_rmHadAssociatedHadamardDimension
    (source : RMHadamardDomainProfile)
    (hle : source.rm.dimension ≤ source.rm.encodingDegree) :
    2 ^ source.rm.dimension ≤ rmHadAssociatedHadamardDimension source := by
  unfold rmHadAssociatedHadamardDimension
  calc 2 ^ source.rm.dimension
      ≤ rmHadMonomialCount source := two_pow_dimension_le_rmHadMonomialCount source hle
    _ ≤ rmHadMonomialCount source * source.extensionDegree :=
        Nat.le_mul_of_pos_right _ source.extensionDegree_pos

/-- Lemma 8.1 displayed lower-error threshold for the RM-LPR construction,
conservative `(8,4)` coefficients matching `PCP.MRLowDegree.mrTheorem21DeltaLowerBound`
(the formalized Theorem 21 constants). -/
def rmLeftPointReaderDeltaMin
    (source : ReedMullerDomainProfile) (k : ℕ) : ℝ :=
  max
    (Real.sqrt
      (((source.decodingDegree * (k + 1) : ℕ) : ℝ) /
        ((source.fieldCard - k : ℕ) : ℝ)))
    ((source.dimension : ℝ) *
      (8 * Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 8) +
        4 * Real.rpow
          (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
            (source.fieldCard : ℝ)) (1 / 4)))

/-- The Lemma 8.1 RM-LPR threshold is strictly positive whenever the source
dimension is positive: the second `max` branch
`dimension·((1/|F|)^{1/8} + …)` is `> 0` (both `rpow` summands are positive and
the dimension factor is positive), and the threshold dominates that branch. -/
theorem rmLeftPointReaderDeltaMin_pos
    (source : ReedMullerDomainProfile) (k : ℕ) (hdim : 0 < source.dimension) :
    0 < rmLeftPointReaderDeltaMin source k := by
  unfold rmLeftPointReaderDeltaMin
  have hFpos : (0 : ℝ) < (source.fieldCard : ℝ) := by
    have : 1 < source.fieldCard := source.one_lt_fieldCard
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt this)
  have hrpow1 : (0 : ℝ) <
      Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 8) := by
    apply Real.rpow_pos_of_pos
    positivity
  have hrpow2 : (0 : ℝ) ≤
      Real.rpow
        (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
          (source.fieldCard : ℝ)) (1 / 4) := Real.rpow_nonneg (by positivity) _
  have hdimR : (0 : ℝ) < (source.dimension : ℝ) := by exact_mod_cast hdim
  have hsecond : (0 : ℝ) <
      (source.dimension : ℝ) *
        (8 * Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 8) +
          4 * Real.rpow
            (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
              (source.fieldCard : ℝ)) (1 / 4)) := by
    apply mul_pos hdimR
    linarith
  exact lt_of_lt_of_le hsecond (le_max_right _ _)

/-- Lemma 8.2 displayed lower-error threshold for the RM-LR construction,
conservative `(8,4)` coefficients matching `PCP.MRLowDegree.mrTheorem21DeltaLowerBound`
(the formalized Theorem 21 constants). -/
def rmLeftReaderDeltaMin
    (source : ReedMullerDomainProfile) (subfieldCard k : ℕ) : ℝ :=
  max
    (Real.sqrt
      (((source.decodingDegree * (k + 1) : ℕ) : ℝ) /
        ((source.fieldCard - k : ℕ) : ℝ)))
    ((source.dimension : ℝ) *
      (8 * Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) (1 / 8) +
        4 * Real.rpow
          (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
            (source.fieldCard : ℝ)) (1 / 4)))

/-- `(1 / a^n)^{1/n} = 1 / a` for `a > 0`, `n > 0`: the `n`-th root of the inverse
`n`-th power.  Used to evaluate the `rmLeftReaderDeltaMin` `rpow` pieces at concrete
perfect-power bases. -/
theorem rpow_one_div_pow (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    Real.rpow ((1 : ℝ) / a ^ n) ((1 : ℝ) / (n : ℝ)) = (1 : ℝ) / a := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
  rw [one_div (a ^ n), ← Real.rpow_natCast a n,
      ← Real.rpow_neg (le_of_lt ha), ← Real.rpow_mul (le_of_lt ha),
      show -(n : ℝ) * ((1 : ℝ) / (n : ℝ)) = -1 by
        rw [neg_mul, mul_one_div, div_self hn'],
      Real.rpow_neg_one, one_div]

/-- `x^{1/n} ≤ 1/b` from `0 ≤ x`, `0 < b`, `n > 0` and `x ≤ 1/b^n`: monotonicity of the
`n`-th root, evaluated at the perfect-power upper bound `1/b^n` via `rpow_one_div_pow`. -/
theorem rpow_one_div_le_of_le (x : ℝ) (hx : 0 ≤ x) (b : ℝ) (hb : 0 < b) (n : ℕ) (hn : 0 < n)
    (hxle : x ≤ (1 : ℝ) / b ^ n) :
    Real.rpow x ((1 : ℝ) / (n : ℝ)) ≤ (1 : ℝ) / b := by
  have hexp : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
  calc Real.rpow x ((1 : ℝ) / (n : ℝ))
      ≤ Real.rpow ((1 : ℝ) / b ^ n) ((1 : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow hx hxle hexp
    _ = (1 : ℝ) / b := rpow_one_div_pow b hb n hn

/-- Smallness criterion for the Lemma 8.2 RM-LR threshold:
if the first branch `d'(k+1) < |F|-k` and the second branch
`m·(8·(1/|K|)^{1/8} + 4·(m d'/|F|)^{1/4}) < 1`, then `rmLeftReaderDeltaMin < 1`. -/
theorem rmLeftReaderDeltaMin_lt_one
    (source : ReedMullerDomainProfile) (subfieldCard k : ℕ)
    (hfirst :
      ((source.decodingDegree * (k + 1) : ℕ) : ℝ) <
        ((source.fieldCard - k : ℕ) : ℝ))
    (hsecond :
      (source.dimension : ℝ) *
        (8 * Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) (1 / 8) +
          4 * Real.rpow
            (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
              (source.fieldCard : ℝ)) (1 / 4)) < 1) :
    rmLeftReaderDeltaMin source subfieldCard k < 1 := by
  unfold rmLeftReaderDeltaMin
  apply max_lt _ hsecond
  rcases le_or_gt ((source.fieldCard - k : ℕ) : ℝ) 0 with hden | hden
  · -- denominator ≤ 0 ⇒ the ratio is ≤ 0 (Lean division by ≤0), so √ratio = 0 < 1
    have hnum : (0 : ℝ) ≤ ((source.decodingDegree * (k + 1) : ℕ) : ℝ) := by positivity
    have hle : ((source.decodingDegree * (k + 1) : ℕ) : ℝ) /
        ((source.fieldCard - k : ℕ) : ℝ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnum hden
    calc Real.sqrt _ ≤ Real.sqrt 0 := Real.sqrt_le_sqrt hle
      _ = 0 := Real.sqrt_zero
      _ < 1 := by norm_num
  · have hratio : ((source.decodingDegree * (k + 1) : ℕ) : ℝ) /
        ((source.fieldCard - k : ℕ) : ℝ) < 1 := (div_lt_one hden).mpr hfirst
    calc Real.sqrt _ < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by positivity) hratio
      _ = 1 := Real.sqrt_one

/-- Coefficient-sum absorber for the conservative `(8,4)` branch: if both roots are
`≤ B/(16m)` then `8·r₁ + 4·r₂ ≤ B/m`. -/
theorem coeff_sum_le_div_dim {r1 r2 B m : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (h1 : r1 ≤ B / (16 * m)) (h2 : r2 ≤ B / (16 * m)) :
    8 * r1 + 4 * r2 ≤ B / m := by
  have h16 : B / (16 * m) = (B / m) / 16 := by
    rw [div_div]
    ring_nf
  rw [h16] at h1 h2
  have hBm : 0 ≤ B / m := div_nonneg hB hm.le
  linarith

/-- **Absorption-strength smallness criterion for the Lemma 8.2 RM-LR threshold
(Corollary-17 "large enough so the term `≤ ε`").**

Given a positive target bound `B`, if
* (first branch) `d'(k+1) < B²·(|F|-k)`, and
* (second branch, subfield term) `1/|K| ≤ (B/(16m))^8`, i.e. `|K| ≥ (16m/B)^8`, and
* (second branch, degree term) `m·d'/|F| ≤ (B/(16m))^4`, i.e. `|F| ≥ m·d'·(16m/B)^4`,

then `rmLeftReaderDeltaMin source |K| k ≤ B` (with the conservative `(8,4)` coefficients:
`8·(B/(16m)) + 4·(B/(16m)) = (3/4)·B/m ≤ B/m`).  This is the strengthened form of
`rmLeftReaderDeltaMin_lt_one`; the Corollary-17 selector instantiates it at
`B = 1/4096 = (1/8)^4` so the §16 outer absorption `8·δ_min,out < 1` closes (the
`rdr_T(√(rdr_T(·)))` chain only shrinks an input `≤ 1/4096`). -/
theorem rmLeftReaderDeltaMin_le_bound
    (source : ReedMullerDomainProfile) (subfieldCard k : ℕ)
    (B : ℝ) (hB : 0 < B)
    (hdimpos : 0 < source.dimension)
    (hfirst :
      ((source.decodingDegree * (k + 1) : ℕ) : ℝ) ≤
        B ^ 2 * ((source.fieldCard - k : ℕ) : ℝ))
    (hKpos : 0 < subfieldCard)
    (hsecond_sub :
      (1 : ℝ) / (subfieldCard : ℝ) ≤
        (B / (16 * (source.dimension : ℝ))) ^ 8)
    (hsecond_deg :
      (((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard : ℝ)) ≤
        (B / (16 * (source.dimension : ℝ))) ^ 4) :
    rmLeftReaderDeltaMin source subfieldCard k ≤ B := by
  have hdimR : (0 : ℝ) < (source.dimension : ℝ) := by exact_mod_cast hdimpos
  have hBhalf : (0 : ℝ) < B / (16 * (source.dimension : ℝ)) := by positivity
  unfold rmLeftReaderDeltaMin
  apply max_le
  · -- first branch: √(d'(k+1)/(|F|-k)) ≤ B
    rcases le_or_gt ((source.fieldCard - k : ℕ) : ℝ) 0 with hden | hden
    · -- denominator ≤ 0 ⇒ ratio ≤ 0 ⇒ √ = 0 ≤ B
      have hnum : (0 : ℝ) ≤ ((source.decodingDegree * (k + 1) : ℕ) : ℝ) := by positivity
      have hle : ((source.decodingDegree * (k + 1) : ℕ) : ℝ) /
          ((source.fieldCard - k : ℕ) : ℝ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnum hden
      calc Real.sqrt _ ≤ Real.sqrt 0 := Real.sqrt_le_sqrt hle
        _ = 0 := Real.sqrt_zero
        _ ≤ B := hB.le
    · have hratio : ((source.decodingDegree * (k + 1) : ℕ) : ℝ) /
          ((source.fieldCard - k : ℕ) : ℝ) ≤ B ^ 2 := (div_le_iff₀ hden).mpr (by linarith)
      have hBsq : Real.sqrt (B ^ 2) = B := by
        rw [show B ^ 2 = B * B by ring, Real.sqrt_mul_self hB.le]
      calc Real.sqrt _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hratio
        _ = B := hBsq
  · -- second branch: m·(8·(1/|K|)^{1/8} + 4·(m·d'/|F|)^{1/4}) ≤ B
    have hsub_le : Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) (1 / 8) ≤
        B / (16 * (source.dimension : ℝ)) := by
      have := rpow_one_div_le_of_le ((1 : ℝ) / (subfieldCard : ℝ)) (by positivity)
        (1 / (B / (16 * (source.dimension : ℝ)))) (by positivity) 8 (by norm_num) ?_
      · rw [one_div_one_div] at this
        convert this using 2
      · rw [one_div_pow, one_div_one_div]; exact hsecond_sub
    have hdeg_le : Real.rpow
        (((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard : ℝ)) (1 / 4) ≤
          B / (16 * (source.dimension : ℝ)) := by
      have := rpow_one_div_le_of_le
        (((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard : ℝ))
        (by positivity) (1 / (B / (16 * (source.dimension : ℝ)))) (by positivity) 4 (by norm_num) ?_
      · rw [one_div_one_div] at this
        convert this using 2
      · rw [one_div_pow, one_div_one_div]; exact hsecond_deg
    have hsum : 8 * Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) (1 / 8) +
        4 * Real.rpow
          (((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard : ℝ)) (1 / 4)
        ≤ B / (source.dimension : ℝ) :=
      coeff_sum_le_div_dim hdimR hB.le hsub_le hdeg_le
    calc (source.dimension : ℝ) *
          (8 * Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) (1 / 8) +
            4 * Real.rpow
              (((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard : ℝ)) (1 / 4))
        ≤ (source.dimension : ℝ) * (B / (source.dimension : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hdimR.le
      _ = B := by field_simp

/-- The Lemma 8.2 subfield threshold `rmLeftReaderDeltaMin` dominates the Lemma 8.1
RM-LPR threshold `rmLeftPointReaderDeltaMin` whenever `subfieldCard ≤ source.fieldCard`
(a subfield is smaller, so `1/|K| ≥ 1/|F|`).  The two thresholds share the first
`max` branch verbatim and differ only in the second branch's first `rpow` summand
(`(1/|F|)^{1/8}` vs `(1/|K|)^{1/8}`); subfield smallness makes the RM-LR summand
larger, hence the whole second branch larger, hence the max larger. -/
theorem rmLeftPointReaderDeltaMin_le_rmLeftReaderDeltaMin
    (source : ReedMullerDomainProfile) (subfieldCard k : ℕ)
    (hsub_pos : 0 < subfieldCard) (hcard : subfieldCard ≤ source.fieldCard) :
    rmLeftPointReaderDeltaMin source k ≤
      rmLeftReaderDeltaMin source subfieldCard k := by
  unfold rmLeftPointReaderDeltaMin rmLeftReaderDeltaMin
  apply max_le_max (le_refl _)
  -- The dimension factor is nonneg; compare the bracketed sums termwise.
  have hdimR : (0 : ℝ) ≤ (source.dimension : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_left _ hdimR
  -- The second `rpow` summand is identical; bound the first.
  have hKpos : (0 : ℝ) < (subfieldCard : ℝ) := by exact_mod_cast hsub_pos
  have hfirst :
      Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 8) ≤
        Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) (1 / 8) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply div_le_div_of_nonneg_left (by norm_num) hKpos
    exact_mod_cast hcard
  linarith

/--
Input side conditions for Lemma 8.1.

The final field is the formal well-formedness condition needed because
`LDRCQuality` records the paper's standing `δ_min < 1` requirement.
-/
structure Lemma81RMLPRConstructionInput where
  sourceDomain : FunctionDomain
  source : ReedMullerDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  dimension_gt_four : 4 < source.dimension
  tupleArity_lt_fieldCard : tupleArity < source.fieldCard
  decodingDegree_condition :
    (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree
  deltaMin_lt_one : rmLeftPointReaderDeltaMin source tupleArity < 1

/-- The output promised by Lemma 8.1. -/
structure Lemma81RMLPRConstructionOutput
    (input : Lemma81RMLPRConstructionInput) where
  algorithm : RMLeftPointReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  target_fieldCard_eq : algorithm.target.fieldCard = input.source.fieldCard
  target_dimension_eq : algorithm.target.dimension = 4
  target_encodingDegree_eq :
    algorithm.target.encodingDegree =
      (input.tupleArity + 1) * input.source.encodingDegree
  target_decodingDegree_eq :
    algorithm.target.decodingDegree = input.source.decodingDegree
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rmLeftPointReaderDeltaMin input.source input.tupleArity
  listMax_eq :
    ∀ δ : ℝ, algorithm.quality.listMax.bound δ = twoOverDeltaListMax δ
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ))
  /-- **Size witness with exponent cap `c ≤ 6`.**  The §10 RM-LPR base returns the exact
  per-`m` field exponent `c = 3` (the `|F|^{3m}` left-vertex factor), so the cap `c ≤ 6` is
  comfortable.  Carrying it here lets the §9.2 size bound (`lemma92_size_bridge_capped`) carry the
  inner composition exponent `c₂ ≤ 6` up the construction chain to the `b1` budget of the
  Theorem 14 size bound; the cap is attached to the same `c` the bound uses. -/
  size_bound_cap :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧
      C ≤ 4 * (input.source.fieldCard : ℝ) ^ 4 ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ))
  block_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            (((input.tupleArity + input.source.encodingDegree + 2 : ℕ) : ℝ)) p *
          PCP.logNatSize input.source.fieldCard
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * Real.rpow (input.source.fieldCard : ℝ) c
  degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degRight : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ))

/--
Input side conditions for Lemma 8.2.

The subfield is represented by its cardinality, which is the only subfield
parameter used by the structural bounds in this layer.
-/
structure Lemma82RMLRConstructionInput where
  sourceDomain : FunctionDomain
  source : ReedMullerDomainProfile
  subfieldCard : ℕ
  one_lt_subfieldCard : 1 < subfieldCard
  tupleArity : ℕ
  tupleCount : ℕ
  dimension_gt_four : 4 < source.dimension
  tupleArity_lt_fieldCard : tupleArity < source.fieldCard
  decodingDegree_condition :
    (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree
  deltaMin_lt_one : rmLeftReaderDeltaMin source subfieldCard tupleArity < 1

/-- The output promised by Lemma 8.2. -/
structure Lemma82RMLRConstructionOutput
    (input : Lemma82RMLRConstructionInput) where
  algorithm : RMLeftReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  target_fieldCard_eq : algorithm.target.fieldCard = input.source.fieldCard
  target_dimension_eq : algorithm.target.dimension = 4
  target_encodingDegree_eq :
    algorithm.target.encodingDegree =
      (input.tupleArity + 1) * input.source.encodingDegree
  target_decodingDegree_eq :
    algorithm.target.decodingDegree = input.source.decodingDegree
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity
  listMax_eq :
    ∀ δ : ℝ, algorithm.quality.listMax.bound δ = twoOverDeltaListMax δ
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))
  block_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            (((input.tupleArity + input.source.encodingDegree + 2 : ℕ) : ℝ)) p *
          PCP.logNatSize input.source.fieldCard
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * Real.rpow (input.source.fieldCard : ℝ) c
  degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degRight : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))

/--
Tuple-independent profiled variant of the Lemma 8.2 output.

This is useful for exact/right-regular specializations and for any RM-LR whose
non-right-regular degree profile is fixed on the uniform right carrier.  The raw
balanced-curve Construction 2 output may have tuple-dependent right degrees and
is represented by `Lemma82MaxDegreeRMLRConstructionOutput` instead.
-/
structure Lemma82ProfiledRMLRConstructionOutput
    (input : Lemma82RMLRConstructionInput) where
  algorithm : ProfiledRMLeftReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  target_fieldCard_eq : algorithm.target.fieldCard = input.source.fieldCard
  target_dimension_eq : algorithm.target.dimension = 4
  target_encodingDegree_eq :
    algorithm.target.encodingDegree =
      (input.tupleArity + 1) * input.source.encodingDegree
  target_decodingDegree_eq :
    algorithm.target.decodingDegree = input.source.decodingDegree
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity
  listMax_eq :
    ∀ δ : ℝ, algorithm.quality.listMax.bound δ = twoOverDeltaListMax δ
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))
  block_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            (((input.tupleArity + input.source.encodingDegree + 2 : ℕ) : ℝ)) p *
          PCP.logNatSize input.source.fieldCard
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * Real.rpow (input.source.fieldCard : ℝ) c
  degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degRight : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))

/--
Max-degree variant of the Lemma 8.2 output.

This is the form used by the balanced-curve Construction 2: the
right carrier is tuple-uniform, but the right-degree profile may vary with the
input tuple table.  The displayed `degRight` bound is therefore a maximum
degree bound, not an exact right-regularity claim.
-/
structure Lemma82MaxDegreeRMLRConstructionOutput
    (input : Lemma82RMLRConstructionInput) where
  algorithm : MaxDegreeRMLeftReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  target_fieldCard_eq : algorithm.target.fieldCard = input.source.fieldCard
  target_dimension_eq : algorithm.target.dimension = 4
  target_encodingDegree_eq :
    algorithm.target.encodingDegree =
      (input.tupleArity + 1) * input.source.encodingDegree
  target_decodingDegree_eq :
    algorithm.target.decodingDegree = input.source.decodingDegree
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity
  listMax_eq :
    ∀ δ : ℝ, algorithm.quality.listMax.bound δ = twoOverDeltaListMax δ
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))
  /-- **Size witness with exponent cap `c ≤ 6`.**  The §10 balanced construction returns the
  exact field exponent `c = 6` (the `|F|^6` constrained-label / left-vertex factor), so the
  cap is sharp.  Carrying it here lets the §9.1/§9.2 size bounds carry `cOuter ≤ 12` up the
  construction chain to the `b1` budget of the Theorem 14 size bound; the cap is attached to the
  same `c` the bound uses. -/
  size_bound_cap :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧
      C ≤ 3 ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))
  block_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            (((input.tupleArity + input.source.encodingDegree + 2 : ℕ) : ℝ)) p *
          PCP.logNatSize input.source.fieldCard
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * Real.rpow (input.source.fieldCard : ℝ) c
  /-- The Lemma 8.2 displayed right-degree estimate is a maximum-degree bound. -/
  degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degRight : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))

namespace Lemma82RMLRConstructionOutput

/-- Exact right-regular Lemma 8.2 outputs are profiled outputs with a constant profile. -/
def toProfiled {input : Lemma82RMLRConstructionInput}
    (out : Lemma82RMLRConstructionOutput input) :
    Lemma82ProfiledRMLRConstructionOutput input where
  algorithm := out.algorithm.toProfiled
  sourceDomain_eq := out.sourceDomain_eq
  source_eq := out.source_eq
  tupleArity_eq := out.tupleArity_eq
  tupleCount_eq := out.tupleCount_eq
  target_fieldCard_eq := out.target_fieldCard_eq
  target_dimension_eq := out.target_dimension_eq
  target_encodingDegree_eq := out.target_encodingDegree_eq
  target_decodingDegree_eq := out.target_decodingDegree_eq
  deltaMin_eq := out.deltaMin_eq
  listMax_eq := out.listMax_eq
  size_bound := out.size_bound
  block_bound := out.block_bound
  degLeft_bound := out.degLeft_bound
  degRight_bound := out.degRight_bound

/-- Exact right-regular Lemma 8.2 outputs are max-degree outputs.

The §8.2 max-degree output carries a capped size witness `size_bound_cap` (`c ≤ 6`),
which the exact RM-LPR forgetful path does not establish (its `c·m` exponent is unbounded in
general).  This conversion is therefore only available when the exact output also carries a
`c ≤ 6` cap (`hcap`); the §10 balanced construction (used by Theorem 14) builds the max-degree
output directly via `section10_lemma82BalancedMaxDegreeOutput`, not through this conversion. -/
def toMaxDegree {input : Lemma82RMLRConstructionInput}
    (out : Lemma82RMLRConstructionOutput input)
    (hcap : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧ C ≤ 3 ∧
      ((out.algorithm.params.size : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))) :
    Lemma82MaxDegreeRMLRConstructionOutput input where
  algorithm := out.algorithm.toMaxDegree
  sourceDomain_eq := out.sourceDomain_eq
  source_eq := out.source_eq
  tupleArity_eq := out.tupleArity_eq
  tupleCount_eq := out.tupleCount_eq
  target_fieldCard_eq := out.target_fieldCard_eq
  target_dimension_eq := out.target_dimension_eq
  target_encodingDegree_eq := out.target_encodingDegree_eq
  target_decodingDegree_eq := out.target_decodingDegree_eq
  deltaMin_eq := out.deltaMin_eq
  listMax_eq := out.listMax_eq
  size_bound := out.size_bound
  size_bound_cap := hcap
  block_bound := out.block_bound
  degLeft_bound := out.degLeft_bound
  degRight_bound := out.degRight_bound

end Lemma82RMLRConstructionOutput

namespace Lemma82ProfiledRMLRConstructionOutput

/-- Tuple-independent profiled Lemma 8.2 outputs are max-degree outputs.

As with `Lemma82RMLRConstructionOutput.toMaxDegree`, the canonical capped size witness must be
supplied (`hcap`); the profiled forgetful path does not establish the `c ≤ 6` cap on its own. -/
def toMaxDegree {input : Lemma82RMLRConstructionInput}
    (out : Lemma82ProfiledRMLRConstructionOutput input)
    (hcap : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧ C ≤ 3 ∧
      ((out.algorithm.params.size : ℕ) : ℝ) ≤
        C *
          ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ))) :
    Lemma82MaxDegreeRMLRConstructionOutput input where
  algorithm := out.algorithm.toMaxDegree
  sourceDomain_eq := out.sourceDomain_eq
  source_eq := out.source_eq
  tupleArity_eq := out.tupleArity_eq
  tupleCount_eq := out.tupleCount_eq
  target_fieldCard_eq := out.target_fieldCard_eq
  target_dimension_eq := out.target_dimension_eq
  target_encodingDegree_eq := out.target_encodingDegree_eq
  target_decodingDegree_eq := out.target_decodingDegree_eq
  deltaMin_eq := out.deltaMin_eq
  listMax_eq := out.listMax_eq
  size_bound := out.size_bound
  size_bound_cap := hcap
  block_bound := out.block_bound
  degLeft_bound := out.degLeft_bound
  degRight_bound := out.degRight_bound

end Lemma82ProfiledRMLRConstructionOutput

/--
Input side conditions for Lemma 8.3.

The final field is the formal well-formedness condition needed because
`LDRCQuality` records the paper's standing `δ_min < 1` requirement.
-/
structure Lemma83HadLRConstructionInput where
  sourceDomain : FunctionDomain
  source : HadamardDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  tupleArity_add_two_le_dimension : tupleArity + 2 ≤ source.dimension
  /-- The §11 random-filler budget needs at least four coordinate directions. -/
  four_le_dimension : 4 ≤ source.dimension
  /-- A reader needs at least one tuple. -/
  tupleCount_pos : 0 < tupleCount
  deltaMin_lt_one : hadLRDeltaMin source < 1

/-- The output promised by Lemma 8.3. -/
structure Lemma83HadLRConstructionOutput
    (input : Lemma83HadLRConstructionInput) where
  algorithm : HadLRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  deltaMin_eq : algorithm.quality.deltaMin = hadLRDeltaMin input.source
  listMax_eq :
    ∀ δ : ℝ, algorithm.quality.listMax.bound δ = twoOverDeltaCubedListMax δ
  rightAlphabet_card_eq :
    @Fintype.card algorithm.uniformStructure.SigmaB.Decoded inferInstance =
      input.source.fieldCard
  leftAlphabet_logNatSize_le :
    PCP.logNatSize
        (@Fintype.card algorithm.uniformStructure.SigmaA.Decoded inferInstance) ≤
      (algorithm.params.block : ℝ) * (2 * PCP.logNatSize input.source.fieldCard)
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ))
  /-- **§8.3 Hadamard size witness with exponent cap `c ≤ 2`.**  The Section-11 Had-LR reader's
  per-`m` field exponent is exactly `2` (`section11HadLRAlgorithm_size_bound_capped`).  Carrying
  the sharp cap `c ≤ 2` lets the §9.4 inner construction carry `cInner ≤ 2` up to the `b5` budget
  of the Theorem 14 size bound instead of re-quantifying the exponent. -/
  size_bound_cap :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 2 ∧
      C ≤ 4 * (input.source.fieldCard : ℝ) ^ (input.tupleArity + 2) ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ))
  block_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C * ((input.tupleArity + 1 : ℕ) : ℝ) *
          PCP.logNatSize input.source.fieldCard
  /-- Section 11's Hadamard left-reader block is exactly `k+1`. -/
  block_eq : algorithm.params.block = input.tupleArity + 1
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * Real.rpow (input.source.fieldCard : ℝ) (c * (input.tupleArity : ℝ))
  /-- Section 11's exact Hadamard left-degree count, in exponent form. -/
  degLeft_le_field_pow_add_two :
    ((algorithm.params.degLeft : ℕ) : ℝ) ≤
      Real.rpow (input.source.fieldCard : ℝ) ((input.tupleArity : ℝ) + 2)
  degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degRight : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ))
  /-- Section 11's soundness constant is the explicit Proposition 11.0.3 constant. -/
  soundnessConstant_eq : algorithm.soundnessConstant = 10
  rightDegree_tupleIndependent :
    ∀ (tuple₁ tuple₂ :
        Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point)
      (b : algorithm.uniformStructure.B),
        UniformLeftReaderLDRC.rightDegreeAt (algorithm.instanceOf tuple₁) b =
          UniformLeftReaderLDRC.rightDegreeAt (algorithm.instanceOf tuple₂) b

/-- Input data for Lemma 8.7. -/
structure Lemma87HadToRMHadInput where
  sourceDomain : FunctionDomain
  source : RMHadamardDomainProfile
  hadAlgorithm : HadLRConstructionAlgorithm
  had_fieldCard_eq : hadAlgorithm.source.fieldCard = source.subfieldCard
  had_dimension_eq :
    hadAlgorithm.source.dimension = rmHadAssociatedHadamardDimension source
  /-- The §15 **natural bijection** ("a natural bijection between
  the encoded domain of `D` and the encoded (and decoded) domain of `H`"; the `vec_e`
  coefficient↔linear identification): the `RM ⋄ Had` source carrier is the
  Hadamard reader's source carrier.  The §15 construction reuses the same
  graph/alphabets/sat/proj/eval as the Had-LR — only the source *profile* is relabeled,
  exactly the Lemma 8.4 pattern — so this carrier identification is the data the relabeling
  needs. -/
  had_sourceDomain_eq : hadAlgorithm.sourceDomain = sourceDomain

/-- The output promised by Lemma 8.7. -/
structure Lemma87HadToRMHadOutput
    (input : Lemma87HadToRMHadInput) where
  algorithm : RMHadLRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.hadAlgorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.hadAlgorithm.tupleCount
  rightAlphabet_card_eq :
    @Fintype.card algorithm.uniformStructure.SigmaB.Decoded inferInstance =
      @Fintype.card input.hadAlgorithm.uniformStructure.SigmaB.Decoded inferInstance
  uniformSigmaA_eq :
    algorithm.uniformStructure.SigmaA = input.hadAlgorithm.uniformStructure.SigmaA
  params_eq : algorithm.params = input.hadAlgorithm.params
  quality_eq : algorithm.quality = input.hadAlgorithm.quality
  soundnessConstant_eq :
    algorithm.soundnessConstant = input.hadAlgorithm.soundnessConstant

/-- **Lemma 8.7 construction** (§15): the `RM ⋄ Had`-LR algorithm
is the Had-LR algorithm with the source *profile* relabeled to the `RM ⋄ Had` profile, with the
same uniform structure/maps/instanceOf/graph/encoders, the same size/block/degrees and the same
`(δ_min, l_max)`; the carrier is identified by the §15 natural bijection
`had_sourceDomain_eq`.  This is a pure relabeling, as in Lemma 8.4. -/
def lemma87Algorithm (input : Lemma87HadToRMHadInput) : RMHadLRConstructionAlgorithm where
  sourceDomain := input.hadAlgorithm.sourceDomain
  source := input.source
  tupleArity := input.hadAlgorithm.tupleArity
  tupleCount := input.hadAlgorithm.tupleCount
  params := input.hadAlgorithm.params
  quality := input.hadAlgorithm.quality
  soundnessConstant := input.hadAlgorithm.soundnessConstant
  soundnessConstant_pos := input.hadAlgorithm.soundnessConstant_pos
  uniformStructure := input.hadAlgorithm.uniformStructure
  uniformMaps := input.hadAlgorithm.uniformMaps
  instanceOf := input.hadAlgorithm.instanceOf
  output_sat_trivial := input.hadAlgorithm.output_sat_trivial
  output_uniformEncoding := input.hadAlgorithm.output_uniformEncoding
  output_uniformListDecoding := input.hadAlgorithm.output_uniformListDecoding
  output_soundnessConstant_le := input.hadAlgorithm.output_soundnessConstant_le
  rightDegreeProfile := input.hadAlgorithm.rightDegreeProfile
  rightDegreeProfile_le := input.hadAlgorithm.rightDegreeProfile_le
  output_quality_eq := input.hadAlgorithm.output_quality_eq
  output_size_le := input.hadAlgorithm.output_size_le
  output_leftDegree_eq := input.hadAlgorithm.output_leftDegree_eq
  output_rightDegree_profile := input.hadAlgorithm.output_rightDegree_profile

/--
The expander profile from Lemma 8.5 / Lemma 5.3:
`α < 1` and `T(Δ) = Θ(Δ)` with positive values.
-/
structure RightDegreeReductionProfile where
  alpha : ℝ
  alpha_lt_one : alpha < 1
  T : ℕ → ℕ
  T_pos : ∀ Δ : ℕ, 0 < T Δ
  T_theta_linear :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        c * (Δ : ℝ) ≤ (T Δ : ℝ) ∧ (T Δ : ℝ) ≤ C * (Δ : ℝ)

/-- The family-uniform (field-card-independent) leading size constant emitted by the
Section-13 right-degree reduction: `C + 1`, where `C` is the upper Θ-linear coefficient of
the profile's `T` map (`profile.T_theta_linear`).  It depends only on the profile, never on
the per-instance field card, arity or dimension. -/
noncomputable def rightDegreeReductionSizeConst (profile : RightDegreeReductionProfile) : ℝ :=
  profile.T_theta_linear.choose_spec.choose + 1

/-- The family-uniform reshape size constant is positive (`C > 0` ⇒ `C + 1 > 0`). -/
theorem rightDegreeReductionSizeConst_pos (profile : RightDegreeReductionProfile) :
    0 < rightDegreeReductionSizeConst profile := by
  have hC : 0 < profile.T_theta_linear.choose_spec.choose :=
    profile.T_theta_linear.choose_spec.choose_spec.2.1
  unfold rightDegreeReductionSizeConst; linarith

/-- Lemma 8.5 displayed right-degree-reduction lower-error threshold. -/
def rightDegreeReductionDeltaMin
    (profile : RightDegreeReductionProfile) (Delta : ℕ) (deltaMin : ℝ) : ℝ :=
  max (Real.sqrt deltaMin)
    ((1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha))

/-- The right-degree-reduced threshold `max(√δ, 1/T(Δ)^{1-α})` is non-negative. -/
theorem rightDegreeReductionDeltaMin_nonneg
    (profile : RightDegreeReductionProfile) (Delta : ℕ) (deltaMin : ℝ) :
    0 ≤ rightDegreeReductionDeltaMin profile Delta deltaMin :=
  le_trans (Real.sqrt_nonneg _) (le_max_left _ _)

/-- The `1/T(Δ)^{1-α}` branch of the right-degree-reduced threshold is bounded by the whole
threshold; hence if the threshold is `< 1`, so is this branch. -/
theorem rightDegreeReduction_invT_lt_one
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin : ℝ}
    (h : rightDegreeReductionDeltaMin profile Delta deltaMin < 1) :
    (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) < 1 :=
  lt_of_le_of_lt (le_max_right _ _) h

/-- If the right-degree-reduced threshold `max(√δ, τ)` is `< 1`, then so is the threshold
applied to its own square root: `max(√(√(max(√δ,τ))), τ) < 1`.  Used to discharge the
Lemma 8.5(4) input `δ_min < 1` from the Lemma 8.5(1) input `δ_min < 1` along the §9.1
chain. -/
theorem rightDegreeReductionDeltaMin_lt_one_of_lt_one
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin : ℝ}
    (h : rightDegreeReductionDeltaMin profile Delta deltaMin < 1) :
    rightDegreeReductionDeltaMin profile Delta
      (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin)) < 1 := by
  unfold rightDegreeReductionDeltaMin
  apply max_lt
  · -- √(√(max(√δ,τ))) < 1
    have hnn : 0 ≤ rightDegreeReductionDeltaMin profile Delta deltaMin :=
      rightDegreeReductionDeltaMin_nonneg _ _ _
    have h1 : Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin) < 1 := by
      calc Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin)
          < Real.sqrt 1 := Real.sqrt_lt_sqrt hnn h
        _ = 1 := Real.sqrt_one
    calc Real.sqrt (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h1
      _ = 1 := Real.sqrt_one
  · exact rightDegreeReduction_invT_lt_one h

/-- **τ-absorption threshold.**  If `T(Δ) ≥ M^{1/(1-α)}` (a profile-dependent fixed constant for
fixed `α = profile.alpha < 1` and target `M`), then `M ≤ T(Δ)^{1-α}`, hence `1/T(Δ)^{1-α} ≤ 1/M`.
Used by the §9.6 selector to pick `Δ` large enough so the `τ = 1/T(Δ)^{1-α}` term reaches the
Corollary-17 absorption floor `< 1/4096` ("`Δ` large enough so the `(1/Δ)^{Ω(1)}` term `≤ ε`"). -/
theorem rightDegreeReduction_invT_le_of_T_large
    (profile : RightDegreeReductionProfile) (Delta : ℕ) (M : ℝ)
    (hM : 1 ≤ M) (hTpos : 0 < profile.T Delta)
    (hT : Real.rpow M (1 / (1 - profile.alpha)) ≤ (profile.T Delta : ℝ)) :
    (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) ≤ (1 : ℝ) / M := by
  have hαpos : (0 : ℝ) < 1 - profile.alpha := by linarith [profile.alpha_lt_one]
  have hMpos : (0 : ℝ) < M := by linarith
  have hTposR : (0 : ℝ) < (profile.T Delta : ℝ) := by exact_mod_cast hTpos
  -- M ≤ T^{1-α}
  have hbase : M ≤ Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) := by
    have hMrw : Real.rpow (Real.rpow M (1 / (1 - profile.alpha))) (1 - profile.alpha) = M := by
      rw [show Real.rpow (Real.rpow M (1 / (1 - profile.alpha))) (1 - profile.alpha)
            = M ^ ((1 / (1 - profile.alpha)) * (1 - profile.alpha)) from
          (Real.rpow_mul hMpos.le _ _).symm,
        one_div_mul_cancel (ne_of_gt hαpos), Real.rpow_one]
    calc M = Real.rpow (Real.rpow M (1 / (1 - profile.alpha))) (1 - profile.alpha) := hMrw.symm
      _ ≤ Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hMpos.le _) hT hαpos.le
  exact one_div_le_one_div_of_le hMpos hbase

/-- `rdr_T(x) ≤ B` from `√x ≤ B` and `τ = 1/T(Δ)^{1-α} ≤ B`. -/
theorem rightDegreeReductionDeltaMin_le_of
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin B : ℝ}
    (hsqrt : Real.sqrt deltaMin ≤ B)
    (hτ : (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) ≤ B) :
    rightDegreeReductionDeltaMin profile Delta deltaMin ≤ B :=
  max_le hsqrt hτ

/-- **§16 outer-absorption chain (`b₁ = 2`).**

The balanced §9.1 outer construction's `δ_min,out = rdr_T(√(rdr_T(δ₀)))` with
`δ₀ = rmLeftReaderDeltaMin` and `τ = 1/T(Δ)^{1-α}`.  If the Corollary-17 selector achieves the
absorption-strength field bounds `δ₀ ≤ 1/4096²` and `τ < 1/4096` ("`|𝕂|,|𝔽|,Δ` large enough so the
term `≤ ε`"), then `δ_min,out < 1/8`, i.e. `8·δ_min,out < 1` — exactly the §16 threshold
`(2·b₁²·δ_min,out)^{1/(2b₂+3)} < 1` with `b₁ = 2`.

The arithmetic: `√δ₀ ≤ 1/4096`, so `rdr_T(δ₀) = max(√δ₀,τ) ≤ 1/4096`; hence
`√(rdr_T(δ₀)) ≤ 1/64`, so `√(√(rdr_T(δ₀))) ≤ 1/8`; and `τ < 1/4096 < 1/8` gives the strict
final `max(√(√(rdr_T(δ₀))), τ) < 1/8` after the τ-branch tightens the bound. -/
theorem rightDegreeReductionDeltaMin_chain_lt_eighth
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin : ℝ}
    (hδ₀nn : 0 ≤ deltaMin)
    (hδ₀ : deltaMin < (1 : ℝ) / 4096 ^ 2)
    (hτ : (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) < (1 : ℝ) / 4096) :
    rightDegreeReductionDeltaMin profile Delta
      (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin)) < (1 : ℝ) / 8 := by
  -- inner rdr_T(δ₀) < 1/4096 (both branches strict)
  have hsqrtδ₀ : Real.sqrt deltaMin < (1 : ℝ) / 4096 := by
    calc Real.sqrt deltaMin < Real.sqrt ((1 : ℝ) / 4096 ^ 2) := Real.sqrt_lt_sqrt hδ₀nn hδ₀
      _ = (1 : ℝ) / 4096 := by
          rw [show (1 : ℝ) / 4096 ^ 2 = ((1 : ℝ) / 4096) ^ 2 by ring]
          exact Real.sqrt_sq (by norm_num)
  have hinner : rightDegreeReductionDeltaMin profile Delta deltaMin < (1 : ℝ) / 4096 := by
    unfold rightDegreeReductionDeltaMin; exact max_lt hsqrtδ₀ hτ
  have hinner_nn : 0 ≤ rightDegreeReductionDeltaMin profile Delta deltaMin :=
    rightDegreeReductionDeltaMin_nonneg _ _ _
  -- √(rdr_T(δ₀)) < 1/64
  have hsqrt1 : Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin) < (1 : ℝ) / 64 := by
    calc Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin)
        < Real.sqrt ((1 : ℝ) / 4096) := Real.sqrt_lt_sqrt hinner_nn hinner
      _ = (1 : ℝ) / 64 := by
          rw [show (1 : ℝ) / 4096 = ((1 : ℝ) / 64) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
  -- √(√(rdr_T(δ₀))) < 1/8
  have hsqrt2 : Real.sqrt (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin))
      < (1 : ℝ) / 8 := by
    calc Real.sqrt (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin))
        < Real.sqrt ((1 : ℝ) / 64) := Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) hsqrt1
      _ = (1 : ℝ) / 8 := by
          rw [show (1 : ℝ) / 64 = ((1 : ℝ) / 8) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
  unfold rightDegreeReductionDeltaMin
  exact max_lt hsqrt2 (lt_trans hτ (by norm_num))

/-- **Parametric §9.6 absorption chain.**  Generalizes
`rightDegreeReductionDeltaMin_chain_lt_eighth` to an arbitrary absorption scale `S`: if the
selector achieves `δ₀ < (1/B)²` and `τ < 1/B` with the field/subfield bound large enough that
`S⁴ ≤ B` (and `1 ≤ S`), then the composed outer error `δ_min,out = rdr_T(√(rdr_T(δ₀)))` satisfies
`S · δ_min,out < 1`.  Taking `B = 4096²` and `S = 8` recovers the `8·δ_min,out < 1` budget; the
§9.6 Corollary-17 `coreExternals` products need the exponentially larger `S ≈ 2^27`, achieved by
choosing `B ≥ S⁴` in the grid bounds (still an `O(1)` constant, so `|𝕂| ≤ poly(loglog)` and
`|F| ≤ h^{1+o(1)}` are preserved). -/
theorem rightDegreeReductionDeltaMin_chain_scale_lt_one
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin S B : ℝ}
    (hS : 1 ≤ S) (hB : (1 : ℝ) ≤ B) (hSB : S ^ (4 : ℕ) ≤ B)
    (hδ₀nn : 0 ≤ deltaMin)
    (hδ₀ : deltaMin < ((1 : ℝ) / B) ^ 2)
    (hτ : (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) < (1 : ℝ) / B) :
    S * rightDegreeReductionDeltaMin profile Delta
      (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin)) < 1 := by
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB
  have hSpos : (0 : ℝ) < S := lt_of_lt_of_le one_pos hS
  -- `√δ₀ < 1/B`.
  have hsqrtδ₀ : Real.sqrt deltaMin < (1 : ℝ) / B := by
    calc Real.sqrt deltaMin < Real.sqrt (((1 : ℝ) / B) ^ 2) := Real.sqrt_lt_sqrt hδ₀nn hδ₀
      _ = (1 : ℝ) / B := Real.sqrt_sq (by positivity)
  -- `rdr_T(δ₀) < 1/B`.
  have hinner : rightDegreeReductionDeltaMin profile Delta deltaMin < (1 : ℝ) / B := by
    unfold rightDegreeReductionDeltaMin; exact max_lt hsqrtδ₀ hτ
  have hinner_nn : 0 ≤ rightDegreeReductionDeltaMin profile Delta deltaMin :=
    rightDegreeReductionDeltaMin_nonneg _ _ _
  -- `√(rdr_T(δ₀)) < 1/√B`.
  have hsqrt1 : Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin)
      < (1 : ℝ) / Real.sqrt B := by
    calc Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin)
        < Real.sqrt ((1 : ℝ) / B) := Real.sqrt_lt_sqrt hinner_nn hinner
      _ = (1 : ℝ) / Real.sqrt B := by rw [one_div, one_div, Real.sqrt_inv]
  -- `√(√(rdr_T(δ₀))) < 1/√√B ≤ 1/S`.
  have hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
  have hsqrtsqrtB_pos : 0 < Real.sqrt (Real.sqrt B) := Real.sqrt_pos.mpr hsqrtB_pos
  have hSle : S ≤ Real.sqrt (Real.sqrt B) := by
    -- `S^4 ≤ B` ⟹ `S ≤ B^{1/4} = √√B`.
    have h2 : S ^ 2 ≤ Real.sqrt B := by
      rw [show B = (S ^ 2) ^ 2 + (B - (S ^ 2) ^ 2) by ring] at hSB ⊢
      have : (S ^ 2) ^ 2 ≤ B := by nlinarith [hSB]
      calc S ^ 2 = Real.sqrt ((S ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt (by linarith [this])
    calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hSpos.le).symm
      _ ≤ Real.sqrt (Real.sqrt B) := Real.sqrt_le_sqrt h2
  have hsqrt2 : Real.sqrt (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin))
      < (1 : ℝ) / S := by
    calc Real.sqrt (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin))
        < Real.sqrt ((1 : ℝ) / Real.sqrt B) := Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) hsqrt1
      _ = (1 : ℝ) / Real.sqrt (Real.sqrt B) := by
            rw [one_div, one_div, Real.sqrt_inv]
      _ ≤ (1 : ℝ) / S := by
            apply one_div_le_one_div_of_le hSpos hSle
  -- `τ < 1/B ≤ 1/S` (since `S ≤ S^4 ≤ B`).
  have hτS : (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) < (1 : ℝ) / S := by
    refine lt_of_lt_of_le hτ ?_
    apply one_div_le_one_div_of_le hSpos
    calc S ≤ S ^ (4 : ℕ) := by nlinarith [hS, sq_nonneg S, sq_nonneg (S - 1)]
      _ ≤ B := hSB
  -- Combine: chain < 1/S, hence S·chain < 1.
  have hchain : rightDegreeReductionDeltaMin profile Delta
      (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin)) < (1 : ℝ) / S := by
    unfold rightDegreeReductionDeltaMin; exact max_lt hsqrt2 hτS
  calc S * rightDegreeReductionDeltaMin profile Delta
        (Real.sqrt (rightDegreeReductionDeltaMin profile Delta deltaMin))
      < S * (1 / S) := by apply mul_lt_mul_of_pos_left hchain hSpos
    _ = 1 := by field_simp

/-- Lemma 8.5 displayed right-degree-reduction list-size function. -/
def rightDegreeReductionListMax (lMax : ℝ → ℝ) (δ : ℝ) : ℝ :=
  (1 / δ) * lMax (δ ^ (2 : ℕ))

/-- Input data for the RM-Hadamard case of Lemma 8.5. -/
structure Lemma85RMHadRightDegreeReductionInput where
  profile : RightDegreeReductionProfile
  Delta : ℕ
  /-- The degree-reduction parameter `Δ` is positive (Section 13).
  The output size bound is `O(Δ · size)`, so the theorem is false at `Δ = 0`. -/
  Delta_pos : 1 ≤ Delta
  algorithm : RMHadLRConstructionAlgorithm
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta algorithm.quality.deltaMin < 1

/-- The RM-Hadamard output promised by Lemma 8.5(2). -/
structure Lemma85RMHadRightDegreeReductionOutput
    (input : Lemma85RMHadRightDegreeReductionInput) where
  algorithm : RightRegularRMHadLRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  source_eq : algorithm.source = input.algorithm.source
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  rightAlphabet_card_eq :
    @Fintype.card algorithm.uniformStructure.SigmaB.Decoded inferInstance =
      @Fintype.card input.algorithm.uniformStructure.SigmaB.Decoded inferInstance
  uniformSigmaA_eq :
    algorithm.uniformStructure.SigmaA = input.algorithm.uniformStructure.SigmaA
  block_eq : algorithm.params.block = input.algorithm.params.block
  size_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) * (input.algorithm.params.size : ℝ) ∧
      C ≤ rightDegreeReductionSizeConst input.profile
  degLeft_eq :
    algorithm.params.degLeft =
      input.profile.T input.Delta * input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.profile.T input.Delta
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin input.profile input.Delta
        input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ
  /-- The §13 list-decoding proof adds the Proposition 13.1 `2δ` term to the
  original reader soundness contribution. -/
  soundnessConstant_bound :
    algorithm.soundnessConstant ≤ input.algorithm.soundnessConstant + 2

/-! ### §14 switching-sides graph-structural construction.

These graph-structural defs build the swapped RM-RR evaluation graph `Ḡ` from an
input RM-LR's evaluation graph `G` by transposing the two sides (`Ā := B`, `B̄ := A`),
making the new left alphabet the function-space `Ω̄ → Σ_A` and the new tree-satisfaction
predicate the depth-1 leaf-consistency law `∃ r, ∀ i, proj(...) = r`.  They do not use the
§14 list-decoding argument, so they live here next to the `Input`/`Output` records; the
reader assembly that does is in `PCP.MRTwoQuery.SwitchingSides`. -/

section SwitchingSidesStructural

variable {D Target SigmaA : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- Restrict a function-space decoded assignment `σ : (Ω̄ → inner).Decoded` to the
inner decoded assignment at the leaf `w : Ω̄`. -/
def fnRestrict {Omega : Type} [Fintype Omega] [DecidableEq Omega] {inner : FunctionDomain}
    (σ : (FunctionDomain.functionSpace Omega inner).Decoded) (w : Omega) : inner.Decoded :=
  ⟨fun p => σ.1 (w, p), σ.2 w⟩

/-- Restricting a transported function-space decoded message is the same as transporting
the corresponding restricted decoded message. -/
theorem fnRestrict_functionSpaceDecodedEquiv {Omega Omega' : Type}
    [Fintype Omega] [DecidableEq Omega] [Fintype Omega'] [DecidableEq Omega']
    {inner inner' : FunctionDomain} (eOmega : Omega ≃ Omega') (hinner : inner = inner')
    (σ : (FunctionDomain.functionSpace Omega inner).Decoded) (w : Omega) :
    fnRestrict ((FunctionDomain.functionSpaceDecodedEquiv eOmega hinner) σ) (eOmega w) =
      FunctionDomain.decodedEquivOfEq hinner (fnRestrict σ w) := by
  subst hinner
  apply Subtype.ext
  funext p
  simp [FunctionDomain.decodedEquivOfEq, FunctionDomain.functionSpaceDecodedEquiv, fnRestrict]
  rfl

/-- The per-tuple §14 edge enumeration of the input RM-LR's evaluation graph: the leaf
index set `Ω̄ = [degright]` with the incoming-edge bijection `b ↦ {e | right e = b}`. -/
structure SwapEdgeEnum (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple) where
  OmegaBar : Type
  omegaFintype : Fintype OmegaBar
  omegaDecEq : DecidableEq OmegaBar
  omegaNonempty : Nonempty OmegaBar
  labelBar : G.graph.Edge → OmegaBar
  incomingEdge : G.graph.B → OmegaBar → G.graph.Edge
  right_incomingEdge : ∀ b i, G.graph.right (incomingEdge b i) = b
  label_incomingEdge : ∀ b i, labelBar (incomingEdge b i) = i
  enum_roundtrip : ∀ e, incomingEdge (G.graph.right e) (labelBar e) = e

attribute [instance] SwapEdgeEnum.omegaFintype SwapEdgeEnum.omegaDecEq SwapEdgeEnum.omegaNonempty

/-- The swapped left alphabet `Σ̄_Ā = Ω̄ → Σ_A`. -/
def swapSigmaA (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) : FunctionDomain :=
  FunctionDomain.functionSpace enum.OmegaBar SigmaA

/-- The swapped depth-1 tree-satisfaction predicate: every leaf projects to a common root. -/
def swapSatPred (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) (b : G.graph.B) (σ : (swapSigmaA G enum).Decoded) : Prop :=
  ∃ r : Target.Decoded, ∀ i : enum.OmegaBar,
    G.graph.proj (G.graph.left (enum.incomingEdge b i)) (fnRestrict σ i)
        (G.graph.label (enum.incomingEdge b i)) = r

/-- The swapped projection: read off the leaf indexed by `i`. -/
def swapProj (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) (_b : G.graph.B) (σ : (swapSigmaA G enum).Decoded)
    (i : enum.OmegaBar) : SigmaA.Decoded :=
  fnRestrict σ i

/-- **The swapped depth-1 tree-satisfaction predicate is leaf-consistency.**  `swapSatPred`
(`∃ r, ∀ i, proj(...) = r`) holds iff all leaves project to a *common* value — equivalently,
any two leaves agree.  Forward is immediate (both equal the witnessed root `r`); backward picks
the root as the value at an arbitrary leaf, using `Ω̄` nonempty (`enum.omegaNonempty`).

This is the content of the §9.1 outer's Def-7.5(1) `sat_iff_allLeavesAgree` law:
the abstract RM-RR `sat` created at the §14 switch is exactly the depth-1 "all leaves agree on the
root" condition (the leaves are the labels `Ω̄`, each projecting via the input graph's `proj`). -/
theorem swapSatPred_iff_allLeavesAgree
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) (b : G.graph.B) (σ : (swapSigmaA G enum).Decoded) :
    swapSatPred G enum b σ ↔
      ∀ i i' : enum.OmegaBar,
        G.graph.proj (G.graph.left (enum.incomingEdge b i)) (fnRestrict σ i)
            (G.graph.label (enum.incomingEdge b i))
          = G.graph.proj (G.graph.left (enum.incomingEdge b i')) (fnRestrict σ i')
            (G.graph.label (enum.incomingEdge b i')) := by
  constructor
  · rintro ⟨r, hr⟩ i i'
    rw [hr i, hr i']
  · intro hagree
    refine ⟨G.graph.proj (G.graph.left (enum.incomingEdge b (Classical.arbitrary enum.OmegaBar)))
        (fnRestrict σ (Classical.arbitrary enum.OmegaBar))
        (G.graph.label (enum.incomingEdge b (Classical.arbitrary enum.OmegaBar))), fun i => ?_⟩
    exact hagree i (Classical.arbitrary enum.OmegaBar)

/-- The swapped constraint graph `Ḡ` (`Ā := B`, `B̄ := A`, edges/labels transposed). -/
def swapGraph (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) :
    ComposableConstraintGraph (swapSigmaA G enum) SigmaA where
  A := G.graph.B; B := G.graph.A; Edge := G.graph.Edge; Omega := enum.OmegaBar
  fintypeA := G.graph.fintypeB; fintypeB := G.graph.fintypeA
  fintypeEdge := G.graph.fintypeEdge; fintypeOmega := enum.omegaFintype
  decEqA := G.graph.decEqB; decEqB := G.graph.decEqA
  left := fun e => G.graph.right e; right := fun e => G.graph.left e
  sat := swapSatPred G enum; label := enum.labelBar; proj := swapProj G enum

/-- The swapped right-evaluating composable evaluation graph (the eval data is inherited). -/
def swapEvalGraph (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) :
    RightComposableEvaluationGraph D (swapSigmaA G enum) SigmaA k N tuple where
  graph := swapGraph G enum
  tupleIndex := fun b => G.tupleIndex b
  eval := fun b σ j => G.eval b σ j
  evaluatorDegree := G.evaluatorDegree
  tupleMultiplicity := G.tupleMultiplicity
  tupleMultiplicity_pos := G.tupleMultiplicity_pos
  evaluatorDegree_eq := fun b => G.evaluatorDegree_eq b
  tupleIndex_regular := fun i => G.tupleIndex_regular i

/-- The Target-side root extraction implicit in the swapped tree-satisfaction predicate. -/
def projectAssign (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G)
    (CAbar : G.graph.B → (swapSigmaA G enum).Decoded) (b : G.graph.B) : Target.Decoded := by
  classical
  exact if h : swapSatPred G enum b (CAbar b) then h.choose
    else G.graph.proj (G.graph.left (enum.incomingEdge b (Classical.arbitrary enum.OmegaBar)))
            (fnRestrict (CAbar b) (Classical.arbitrary enum.OmegaBar))
            (G.graph.label (enum.incomingEdge b (Classical.arbitrary enum.OmegaBar)))

/-- **Prop-14.1 satisfaction correspondence**: a satisfied swapped edge transports to a
satisfied input edge under the extracted Target root assignment. -/
theorem swap_sat_corr
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple) (enum : SwapEdgeEnum G)
    (sat_trivial : ∀ a σ, G.graph.sat a σ)
    (CAbar : G.graph.B → (swapSigmaA G enum).Decoded) (CBbar : G.graph.A → SigmaA.Decoded)
    (e : G.graph.Edge) (hsat : (swapGraph G enum).SatisfiesEdgeUnder CAbar CBbar e) :
    G.graph.SatisfiesEdgeUnder CBbar (projectAssign G enum CAbar) e := by
  classical
  obtain ⟨hsatTree, hproj⟩ := hsat
  refine ⟨sat_trivial (G.graph.left e) (CBbar (G.graph.left e)), ?_⟩
  have hsplit : swapSatPred G enum (G.graph.right e) (CAbar (G.graph.right e)) := hsatTree
  rw [projectAssign]
  simp only [hsplit, dite_eq_left]
  have hspec := hsplit.choose_spec (enum.labelBar e)
  rw [enum.enum_roundtrip e] at hspec
  rw [← hspec]; congr 1; exact hproj.symm

/-- The minimal extra data §14 needs from the input RM-LR construction algorithm:
the fixed A-side alphabet 𝒟̃ (uniform across tuples), the per-tuple edge enumeration
(Ω̄=[degright]), and the Def-7.1(1) `sat=true` law.  None of these fields carry the swapped
reader or assert its quality, size or degree. -/
structure SwitchingSidesData (A : RMLeftReaderConstructionAlgorithm) where
  /-- The fixed reduction-target alphabet 𝒟̃ (= the A-side alphabet of every output LR). -/
  sigmaAFixed : FunctionDomain
  /-- Def 7.1: 𝒟̃ is the same for every tuple. -/
  sigmaA_uniform : ∀ tuple, (A.instanceOf tuple).SigmaA = sigmaAFixed
  /-- The edge enumeration Ω̄ = [degright] of each output LR (finite-multigraph data). -/
  enum : ∀ tuple, SwapEdgeEnum (A.instanceOf tuple).evalGraph
  /-- The fixed swapped reader-label set `Ω̄` (= `[degright]`), uniform across tuples.
  This is the carrier the §8.6 swapped RM-RR's `outerUniform.Omega` uses; each per-tuple
  `(enum tuple).OmegaBar` is identified with it via `omegaBarEquiv`. -/
  omegaBar : Type
  /-- `Ω̄` is finite. -/
  omegaBarFintype : Fintype omegaBar
  /-- `Ω̄` has decidable equality. -/
  omegaBarDecEq : DecidableEq omegaBar
  /-- The fixed switched label set has exactly the old right degree many labels. -/
  omegaBar_card_eq : @Fintype.card omegaBar omegaBarFintype = A.params.degRight
  /-- Per-tuple identification of the concrete incoming-edge label set with the fixed `Ω̄`. -/
  omegaBarEquiv : ∀ tuple, (enum tuple).OmegaBar ≃ omegaBar
  /-- Def 7.1(1): RM-LR satisfaction is trivially true. -/
  sat_trivial : ∀ tuple a σ, (A.instanceOf tuple).evalGraph.graph.sat a σ
  /-- **Def 7.5 B-vertex alphabet coherence.**  The switched RM-RR's B-vertex
  alphabet is `sigmaAFixed` (= the input RM-LR's reduced A-side alphabet `𝒟̃`), and the
  switched `target` profile is `A.target`.  Per Def 7.5 + Lemma 8.6 these are the same
  Reed-Muller domain `𝒟̃`, so its point space has cardinality `|𝔽|^{m̃}`.  This is the
  structural fact that closes `RMRRConstructionAlgorithm.targetDomain_card_coherent` for the
  switched output; it holds at the §9.1 site since the alphabet-materialization lift produces
  `sigmaAFixed = RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` matching `A.target` (dim-4b). -/
  targetDomain_card_coherent :
    Fintype.card sigmaAFixed.Point = A.target.fieldCard ^ A.target.dimension

/-- The switched RM-RR structural parameters `(size, degright·block, degright, degleft, 1)`. -/
def switchedParams (P : EdgeReaderStructuralParameters) : RMReaderStructuralParameters where
  size := P.size
  block := P.degRight * P.block
  degLeft := P.degRight
  degRight := P.degLeft
  depth := 1
  size_pos := P.size_pos
  degLeft_pos := P.degRight_pos
  degRight_pos := P.degLeft_pos

/-! ### Non-vacuity of `SwitchingSidesData`.

`SwitchingSidesData` constrains an `RMLeftReaderConstructionAlgorithm` to have a uniform
A-side alphabet `𝒟̃`, a per-tuple incoming-edge enumeration, and the Def-7.1(1) trivial
`sat`.  These constraints are *not* contradictory: they are exactly the structural facts a
right-regular RM-LR carries.  We exhibit a concrete inhabitant: a degenerate but valid
RM-LR over a one-point domain whose `instanceOf` is the same single-vertex/single-edge graph
for every tuple, with `sat ≡ true` (Def 7.1(1)).  `SwitchingSidesData` is an auxiliary
structure of the §14 construction; the Lemma 8.6 statement does not take it as a hypothesis.

This parallels the non-vacuity witnesses `lemma91Input_inhabited` and `lemma94Input_inhabited`. -/

/-- A one-point function domain `⟨Unit, Unit, univ, univ⟩`: a single (degenerate) message,
used to build the non-vacuity witness for `SwitchingSidesData`. -/
def trivialFunctionDomain : FunctionDomain where
  Point := Unit
  Value := Unit
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := Set.univ
  decoded := Set.univ
  encoded_subset_decoded := fun _ _ => trivial

/-- A degenerate Reed-Muller domain profile `⟨|F| = 2, m = 0, d = 1, d' = 1⟩`, used only to
populate the `source`/`target` profile fields of the witness algorithm. -/
def trivialReedMullerProfile : ReedMullerDomainProfile where
  fieldCard := 2
  -- Dimension 0 so the one-point alphabet `trivialFunctionDomain` (card `1 = 2^0`) is coherent
  -- with this profile (`SwitchingSidesData.targetDomain_card_coherent`).
  dimension := 0
  encodingDegree := 1
  decodingDegree := 1
  one_lt_fieldCard := by norm_num
  encodingDegree_pos := by norm_num
  encodingDegree_le_decodingDegree := le_refl _
  decodingDegree_lt_fieldCard := by norm_num

/-- The constant list-size profile `l_max ≡ 1`, valid (positive and weakly decreasing). -/
def trivialListBoundProfile : ListBoundProfile where
  bound := fun _ => 1
  positive := fun _ _ _ => by norm_num
  decreasing := fun _ _ _ => le_refl _

/-- The quality `(δ_min = 1/2, l_max ≡ 1)` of the witness algorithm. -/
def trivialQuality : LDRCQuality where
  deltaMin := 1 / 2
  listMax := trivialListBoundProfile
  deltaMin_pos := by norm_num
  deltaMin_lt_one := by norm_num

/-- The decoded one-point message `⟨fun _ => (), trivial⟩ : trivialFunctionDomain.Decoded`. -/
def trivialDecodedMsg : trivialFunctionDomain.Decoded := ⟨fun _ => (), trivial⟩

/-- Any two decoded messages of the one-point domain are equal. -/
theorem trivialFunctionDomain_decoded_eq (x y : trivialFunctionDomain.Decoded) : x = y :=
  Subtype.ext (funext fun _ => rfl)

/-- The single-vertex/single-edge composable constraint graph over the trivial domain
(`A = B = Edge = Ω = Unit`, `sat ≡ true`, projection into the one-point alphabet). -/
def trivialConstraintGraph :
    ComposableConstraintGraph trivialFunctionDomain trivialFunctionDomain where
  A := Unit; B := Unit; Edge := Unit; Omega := Unit
  fintypeA := inferInstance; fintypeB := inferInstance
  fintypeEdge := inferInstance; fintypeOmega := inferInstance
  decEqA := inferInstance; decEqB := inferInstance
  left := fun _ => (); right := fun _ => ()
  sat := fun _ _ => True
  label := fun _ => ()
  proj := fun _ _ _ => trivialDecodedMsg

/-- Every Unit-indexed left degree of the trivial graph is `1`. -/
theorem trivialConstraintGraph_leftDegree (a : trivialConstraintGraph.A) :
    trivialConstraintGraph.leftDegreeAt a = 1 := by
  classical
  unfold ComposableConstraintGraph.leftDegreeAt
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext rfl⟩, ⟨⟨(), rfl⟩⟩⟩

/-- Every Unit-indexed right degree of the trivial graph is `1`. -/
theorem trivialConstraintGraph_rightDegree (b : trivialConstraintGraph.B) :
    trivialConstraintGraph.rightDegreeAt b = 1 := by
  classical
  unfold ComposableConstraintGraph.rightDegreeAt
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext rfl⟩, ⟨⟨(), rfl⟩⟩⟩

/-- The single-vertex/single-edge composable evaluation graph over the trivial domain at
`k = N = 1` (`Fin 1` is the unique tuple index). -/
def trivialEvalGraph (tuple : Fin 1 → Fin 1 → trivialFunctionDomain.Point) :
    LeftComposableEvaluationGraph trivialFunctionDomain trivialFunctionDomain
      trivialFunctionDomain 1 1 tuple where
  graph := trivialConstraintGraph
  tupleIndex := fun _ => 0
  eval := fun _ _ _ => ()
  evaluatorDegree := 1
  tupleMultiplicity := 1
  tupleMultiplicity_pos := by norm_num
  evaluatorDegree_eq := trivialConstraintGraph_leftDegree
  tupleIndex_regular := fun i => by
    classical
    show Fintype.card {a : Unit // (fun _ => (0 : Fin 1)) a = i} = 1
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨(), Subsingleton.elim _ _⟩, fun ⟨a, _⟩ => Subtype.ext (Subsingleton.elim a ())⟩

/-- The degenerate left-target reader over the trivial domain: the single-edge graph with
`sat ≡ true`, the constant quality, and trivially-discharged encoding/list-decoding laws. -/
def trivialLeftTargetReader (tuple : Fin 1 → Fin 1 → trivialFunctionDomain.Point) :
    LeftTargetReaderLDRC trivialFunctionDomain trivialFunctionDomain 1 1 tuple where
  SigmaA := trivialFunctionDomain
  evalGraph := trivialEvalGraph tuple
  quality := trivialQuality
  soundnessConstant := 1
  soundnessConstant_pos := by norm_num
  encoding := fun _ =>
    ⟨fun _ => ⟨fun _ => (), trivial⟩, fun _ => ⟨fun _ => (), trivial⟩, fun _ =>
      ⟨⟨trivial, trivialFunctionDomain_decoded_eq _ _⟩, fun _ => rfl⟩⟩
  listDecoding := by
    intro CB δ hδ _
    classical
    refine ⟨[trivialDecodedMsg], by simp [trivialQuality, trivialListBoundProfile], ?_⟩
    intro CA
    have hzero :
        (fun e : (trivialEvalGraph tuple).graph.Edge =>
          (trivialEvalGraph tuple).graph.SatisfiesEdgeUnder CA CB e ∧
            ∀ f, f ∈ [trivialDecodedMsg] →
              ¬ (trivialEvalGraph tuple).EdgeReadsUnder CA CB e f) =
          (fun _ => False) := by
      funext e
      simp only [eq_iff_iff, iff_false, not_and]
      intro _ hread
      exact hread _ (List.mem_singleton.mpr rfl) (fun _ => rfl)
    rw [hzero, Probability.eventProb_false]
    have : (0 : ℝ) ≤ _ := le_trans (by norm_num [trivialQuality]) hδ
    linarith [this]

/-- A concrete `RMLeftReaderConstructionAlgorithm` whose `instanceOf` is the same degenerate
single-edge reader for every tuple: it has a uniform A-side alphabet, a trivial `sat`, and a
constructible incoming-edge enumeration — i.e. it carries valid `SwitchingSidesData`. -/
def trivialRMLeftReaderAlgorithm : RMLeftReaderConstructionAlgorithm where
  sourceDomain := trivialFunctionDomain
  targetDomain := trivialFunctionDomain
  source := trivialReedMullerProfile
  target := trivialReedMullerProfile
  tupleArity := 1
  tupleCount := 1
  params :=
    { size := 3, block := 1, degLeft := 1, degRight := 1
      size_pos := by norm_num, degLeft_pos := by norm_num, degRight_pos := by norm_num }
  quality := trivialQuality
  soundnessConstant := 1
  soundnessConstant_pos := by norm_num
  instanceOf := fun tuple => trivialLeftTargetReader tuple
  leftUniform :=
    { A := Unit
      B := Unit
      Omega := Unit
      fintypeA := inferInstance
      fintypeB := inferInstance
      fintypeOmega := inferInstance
      decEqA := inferInstance
      decEqB := inferInstance
      decEqOmega := inferInstance
      aEquiv := fun _ => Equiv.refl Unit
      bEquiv := fun _ => Equiv.refl Unit
      labelEquiv := fun _ => Equiv.refl Unit
      proj := fun _ _ _ _ => trivialDecodedMsg
      proj_uniform := fun _ _ _ _ => rfl }
  sigmaAFixed := trivialFunctionDomain
  output_sigmaA_eq := fun _ => rfl
  output_sat_trivial := fun _ _ _ => trivial
  leftEvalPoints := fun _ _ _ => ()
  leftEvalValueEquiv := fun _ => Equiv.refl _
  eval_leftEvalPoints := fun _ _ _ _ => rfl
  leftProjPoints := fun _ _ _ => ()
  leftProjEncode := fun _ _ => trivialDecodedMsg
  proj_leftProjValue := fun _ _ _ _ => rfl
  output_quality_eq := fun _ => rfl
  output_size_le := fun tuple => by
    show LeftTargetReaderLDRC.graphSize (trivialLeftTargetReader tuple) ≤ 3
    show @Fintype.card Unit _ + @Fintype.card Unit _ + @Fintype.card Unit _ ≤ 3
    decide
  output_leftDegree_eq := fun tuple a =>
    trivialConstraintGraph_leftDegree (a : trivialConstraintGraph.A)
  output_rightDegree_eq := fun tuple b =>
    trivialConstraintGraph_rightDegree (b : trivialConstraintGraph.B)
  output_soundnessConstant_le := fun _ => le_refl _

/-- The `SwitchingSidesData` carried by `trivialRMLeftReaderAlgorithm`: the uniform A-side
alphabet `𝒟̃` (constant across tuples), the single-leaf incoming-edge enumeration `Ω̄ = Unit`,
and the Def-7.1(1) trivial `sat`. -/
def trivialSwitchingSidesData : SwitchingSidesData trivialRMLeftReaderAlgorithm where
  sigmaAFixed := trivialFunctionDomain
  sigmaA_uniform := fun _ => rfl
  enum := fun _ =>
    { OmegaBar := Unit
      omegaFintype := inferInstance
      omegaDecEq := inferInstance
      omegaNonempty := inferInstance
      labelBar := fun _ => ()
      incomingEdge := fun (_ : Unit) (_ : Unit) => (() : Unit)
      right_incomingEdge := fun _ _ => rfl
      label_incomingEdge := fun _ _ => rfl
      enum_roundtrip := fun (_ : Unit) => rfl }
  omegaBar := Unit
  omegaBarFintype := inferInstance
  omegaBarDecEq := inferInstance
  omegaBar_card_eq := by rfl
  omegaBarEquiv := fun _ => Equiv.refl Unit
  sat_trivial := fun _ _ _ => trivial
  -- `card Unit = 1 = 2^0 = trivialReedMullerProfile.fieldCard ^ .dimension`.
  targetDomain_card_coherent := by
    show Fintype.card Unit = trivialReedMullerProfile.fieldCard ^ trivialReedMullerProfile.dimension
    simp [trivialReedMullerProfile]

/-- **Non-vacuity of `SwitchingSidesData` (Def 7.1).** There is an
`RMLeftReaderConstructionAlgorithm` carrying valid `SwitchingSidesData`: the degenerate one-point
RM-LR is a valid Def-7.1 inhabitant (Def 7.1(1) permits trivial `sat`). `SwitchingSidesData` is an
auxiliary structure of the §14 construction; the Lemma 8.6 statement does not take it as a
hypothesis. -/
theorem switchingSidesData_inhabited :
    ∃ A : RMLeftReaderConstructionAlgorithm, Nonempty (SwitchingSidesData A) :=
  ⟨trivialRMLeftReaderAlgorithm, ⟨trivialSwitchingSidesData⟩⟩

/-! ### §14.2 point variant: the swapped RM-RPR point evaluator (Def 7.6).

For an input RM-LPR `G` (point on `B`), the swap puts the point on `Ā = B`.  Following
Definition 7.6, the swapped point evaluator `evalp_Ḡ(a, σ)` is "the opinion of an arbitrary
leaf `ξ₀`": project the leaf-`ξ₀` part of the function-space assignment `σ` through the input
tree, landing in `Target` (= `\widetilde{\mathbb F}`), and feed it to the input point
evaluator `evalp_G`.  When `σ` is satisfying, all leaves agree, so this is `evalp_G(a, root)`. -/

/-- The leaf-`ξ₀` `Target`-valued projection of a swapped function-space assignment. -/
def swapRootProj (G : LeftTuplePointEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G.base) (a : G.base.graph.B)
    (σ : (swapSigmaA G.base enum).Decoded) : Target.Decoded :=
  G.base.graph.proj (G.base.graph.left (enum.incomingEdge a (Classical.arbitrary enum.OmegaBar)))
    (fnRestrict σ (Classical.arbitrary enum.OmegaBar))
    (G.base.graph.label (enum.incomingEdge a (Classical.arbitrary enum.OmegaBar)))

/-- The swapped RM-RPR point evaluator (Def 7.6): the input point evaluator applied to the
arbitrary-leaf root projection. -/
def swapEvalPoint (G : LeftTuplePointEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G.base) (a : G.base.graph.B)
    (σ : (swapSigmaA G.base enum).Decoded) : D.Value :=
  G.evalPoint a (swapRootProj G enum a σ)

/-- The swapped right tuple-point evaluation graph: the swapped base graph plus the
transported point (`pnt_Ḡ ≐ pnt_G`) and the Def-7.6 point evaluator. -/
def swapPointEvalGraph (G : LeftTuplePointEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G.base) :
    RightTuplePointEvaluationGraph D (swapSigmaA G.base enum) SigmaA k N tuple where
  base := swapEvalGraph G.base enum
  point := fun a => G.point a
  evalPoint := fun a σ => swapEvalPoint G enum a σ
  pointDegree := G.pointDegree
  pointMultiplicity := G.pointMultiplicity
  pointMultiplicity_pos := G.pointMultiplicity_pos
  pointDegree_eq := fun a => G.pointDegree_eq a
  point_regular := fun p => G.point_regular p

/-- **Point-read correspondence (Def 7.6 leaf agreement)**: when a swapped function-space
assignment `σ` satisfies the depth-1 tree predicate at `a`, the Def-7.6 point evaluator equals
the input point evaluator at the extracted root, so the swapped point read transfers to the
input point read. -/
theorem swapEvalPoint_of_sat (G : LeftTuplePointEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G.base) (a : G.base.graph.B)
    (σ : (swapSigmaA G.base enum).Decoded)
    (root : Target.Decoded)
    (hroot : ∀ i : enum.OmegaBar,
      G.base.graph.proj (G.base.graph.left (enum.incomingEdge a i)) (fnRestrict σ i)
          (G.base.graph.label (enum.incomingEdge a i)) = root) :
    swapEvalPoint G enum a σ = G.evalPoint a root := by
  unfold swapEvalPoint swapRootProj
  rw [hroot (Classical.arbitrary enum.OmegaBar)]

/-- When the swapped function-space assignment `CAbar a` satisfies the depth-1 tree predicate
at `a`, the Def-7.6 point evaluator coincides with the input point evaluator at the
`projectAssign`-extracted root. -/
theorem swapEvalPoint_eq_projectAssign
    (G : LeftTuplePointEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G.base) (a : G.base.graph.B)
    (CAbar : G.base.graph.B → (swapSigmaA G.base enum).Decoded)
    (hsplit : swapSatPred G.base enum a (CAbar a)) :
    swapEvalPoint G enum a (CAbar a)
      = G.evalPoint a (projectAssign G.base enum CAbar a) := by
  classical
  refine swapEvalPoint_of_sat G enum a (CAbar a) (projectAssign G.base enum CAbar a) ?_
  intro i
  have hspec := hsplit.choose_spec i
  rw [projectAssign]
  simp only [hsplit, dite_eq_left]
  exact hspec

end SwitchingSidesStructural
/-- Input data for the RM-LR case of Lemma 8.5(1).  Used in §9.1 step 3 ("Invoke
Lemma 8.5 (1) on `A₂`"). -/
structure Lemma85RMLRRightDegreeReductionInput where
  profile : RightDegreeReductionProfile
  Delta : ℕ
  /-- The degree-reduction parameter `Δ` is positive (Section 13).
  The output size bound is `O(Δ · size)`, so the theorem is false at `Δ = 0`. -/
  Delta_pos : 1 ≤ Delta
  algorithm : RMLeftReaderConstructionAlgorithm
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta algorithm.quality.deltaMin < 1

/-- The RM-LR output promised by Lemma 8.5(1):
structural parameters `(O(Δ·size), block, T(Δ)·degleft, T(Δ))` reducing `D ↦ D̃`, with the
output `(δ*_min, l*_max)`-RM-LRs and "always right regular" (the latter holds by definition
of `RMLeftReaderConstructionAlgorithm`, whose `output_rightDegree_eq` pins every `B`-vertex
degree to `params.degRight`). -/
structure Lemma85RMLRRightDegreeReductionOutput
    (input : Lemma85RMLRRightDegreeReductionInput) where
  algorithm : RMLeftReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  targetDomain_eq : algorithm.targetDomain = input.algorithm.targetDomain
  /-- The §13-LR right-degree reduction keeps the A-side fixed alphabet `sigmaAFixed`
  (`reducedAlgorithm.sigmaAFixed := algorithm.sigmaAFixed`); exposed for the §9.1 construction. -/
  sigmaAFixed_eq : algorithm.sigmaAFixed = input.algorithm.sigmaAFixed
  /-- The §13-LR right-degree reduction copies `leftEvalValueEquiv := fun tuple =>
  algorithm.leftEvalValueEquiv tuple` (`PCP.MRTwoQuery.RightDegreeReduction`) and keeps
  `sourceDomain`/`tupleArity`/`tupleCount`, so the Def-7.5(4) left value-identification is
  preserved as a whole-function HEq.  Exposed for the §9.1 construction's `heval`. -/
  leftEvalValueEquiv_heq :
    HEq (fun tuple => algorithm.leftEvalValueEquiv tuple)
        (fun tuple => input.algorithm.leftEvalValueEquiv tuple)
  /-- The §13-LR right-degree reduction copies the per-label projection encoder
  `leftProjEncode`.  This is the Def-7.5(5) value-to-target-message encoder
  (`fieldValueDecoded` on the §10 base) used by the §9.1 leaf-evaluation law. -/
  leftProjEncode_heq :
    HEq (fun tuple => algorithm.leftProjEncode tuple)
        (fun tuple => input.algorithm.leftProjEncode tuple)
  source_eq : algorithm.source = input.algorithm.source
  target_eq : algorithm.target = input.algorithm.target
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  block_eq : algorithm.params.block = input.algorithm.params.block
  size_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) * (input.algorithm.params.size : ℝ)
  degLeft_eq :
    algorithm.params.degLeft =
      input.profile.T input.Delta * input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.profile.T input.Delta
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin input.profile input.Delta
        input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ
  /-- The §13 list-decoding proof adds the Proposition 13.1 `2δ` term to the
  original reader soundness contribution. -/
  soundnessConstant_bound :
    algorithm.soundnessConstant ≤ input.algorithm.soundnessConstant + 2
  /- Lemma 8.5 does not carry switching-specific data.  The §14 switching-side
  theorem derives the canonical incoming-edge enumeration from right regularity. -/

/--
Profiled input data for the RM-LR case of Lemma 8.5(1).

This is the form needed by the balanced-curve Lemma 8.2 output: the input reader
has a tuple-independent right-degree profile bounded by `params.degRight`, and
Section 13 regularizes it into an exact right-regular RM-LR.
-/
structure Lemma85ProfiledRMLRRightDegreeReductionInput where
  profile : RightDegreeReductionProfile
  Delta : ℕ
  /-- The degree-reduction parameter `Δ` is positive (Section 13). -/
  Delta_pos : 1 ≤ Delta
  algorithm : ProfiledRMLeftReaderConstructionAlgorithm
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta algorithm.quality.deltaMin < 1

/--
Output of the profiled RM-LR right-degree reduction.  The result is an
exact right-regular RM-LR algorithm, the form used by switching sides and the
composition.
-/
structure Lemma85ProfiledRMLRRightDegreeReductionOutput
    (input : Lemma85ProfiledRMLRRightDegreeReductionInput) where
  algorithm : RMLeftReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  targetDomain_eq : algorithm.targetDomain = input.algorithm.targetDomain
  sigmaAFixed_eq : algorithm.sigmaAFixed = input.algorithm.sigmaAFixed
  leftEvalValueEquiv_heq :
    HEq (fun tuple => algorithm.leftEvalValueEquiv tuple)
        (fun tuple => input.algorithm.leftEvalValueEquiv tuple)
  /-- The profiled §13-LR reduction copies the Def-7.5(5) projection encoder. -/
  leftProjEncode_heq :
    HEq (fun tuple => algorithm.leftProjEncode tuple)
        (fun tuple => input.algorithm.leftProjEncode tuple)
  source_eq : algorithm.source = input.algorithm.source
  target_eq : algorithm.target = input.algorithm.target
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  block_eq : algorithm.params.block = input.algorithm.params.block
  size_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) * (input.algorithm.params.size : ℝ)
  degLeft_eq :
    algorithm.params.degLeft =
      input.profile.T input.Delta * input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.profile.T input.Delta
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin input.profile input.Delta
        input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ
  soundnessConstant_bound :
    algorithm.soundnessConstant ≤ input.algorithm.soundnessConstant + 2

/--
Input data for the max-degree RM-LR case of Lemma 8.5(1).

This is the form needed for the raw balanced-curve output of Lemma 8.2: the
input graph has a tuple-dependent right-degree profile, uniformly bounded by
`params.degRight`, rather than a tuple-independent profile.
-/
structure Lemma85MaxDegreeRMLRRightDegreeReductionInput where
  profile : RightDegreeReductionProfile
  Delta : ℕ
  /-- The degree-reduction parameter `Δ` is positive (Section 13). -/
  Delta_pos : 1 ≤ Delta
  algorithm : MaxDegreeRMLeftReaderConstructionAlgorithm
  /-- Uniform edge carrier used to make the Section-13 actual-degree cloud tuple-uniform. -/
  edgeUniform :
    MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure algorithm
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta algorithm.quality.deltaMin < 1

/--
Output of the max-degree RM-LR right-degree reduction.

The output is an exact right-regular RM-LR.  The tuple-uniform right carrier is
the input's uniform edge carrier, using the canonical equivalence
`Σ b, [deg(b)] ≃ Edge` for each concrete graph.
-/
structure Lemma85MaxDegreeRMLRRightDegreeReductionOutput
    (input : Lemma85MaxDegreeRMLRRightDegreeReductionInput) where
  algorithm : RMLeftReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  targetDomain_eq : algorithm.targetDomain = input.algorithm.targetDomain
  sigmaAFixed_eq : algorithm.sigmaAFixed = input.algorithm.sigmaAFixed
  leftEvalValueEquiv_heq :
    HEq (fun tuple => algorithm.leftEvalValueEquiv tuple)
        (fun tuple => input.algorithm.leftEvalValueEquiv tuple)
  /-- The max-degree §13-LR reduction copies the Def-7.5(5) projection encoder. -/
  leftProjEncode_heq :
    HEq (fun tuple => algorithm.leftProjEncode tuple)
        (fun tuple => input.algorithm.leftProjEncode tuple)
  source_eq : algorithm.source = input.algorithm.source
  target_eq : algorithm.target = input.algorithm.target
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  block_eq : algorithm.params.block = input.algorithm.params.block
  size_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) * (input.algorithm.params.size : ℝ) ∧
      C ≤ rightDegreeReductionSizeConst input.profile
  degLeft_eq :
    algorithm.params.degLeft =
      input.profile.T input.Delta * input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.profile.T input.Delta
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin input.profile input.Delta
        input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ
  soundnessConstant_bound :
    algorithm.soundnessConstant ≤ input.algorithm.soundnessConstant + 2

/-- Input data for the RM-LPR case of Lemma 8.5(3).  Used in §9.2 step 3 ("Invoke
Lemma 8.5 (3) on `A₂`").  The algorithm record carries the full uniform
point-reader structure needed by the point-association condition. -/
structure Lemma85RMLPRRightDegreeReductionInput where
  profile : RightDegreeReductionProfile
  Delta : ℕ
  /-- The degree-reduction parameter `Δ` is positive (Section 13).
  The output size bound is `O(Δ · size)`, so the theorem is false at `Δ = 0`. -/
  Delta_pos : 1 ≤ Delta
  algorithm : RMLeftPointReaderConstructionAlgorithm
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta algorithm.quality.deltaMin < 1

/-- The §14.2 extra data for switching an input RM-LPR construction
algorithm: the fixed A-side alphabet `𝒟̃`, the fixed incoming-edge label set
`Ω̄ = [degright]`, the per-tuple incoming-edge enumeration into `Ω̄`, and the
Def-7.1(1) `sat=true` law over the underlying LR `G⁻` of the LPR `G`.

This deliberately does not ask for a tuple-uniform incoming-edge incidence map.
Definition 6.6/6.7 and Lemma 8.6(2) only require preserving
uniformity in point association; they do not assume a joint tuple/point distribution
or fixed incoming labels.  The switched RM-RPR output therefore keeps concrete
per-instance satisfaction instead of advertising a fixed tuple-independent
`sat` predicate. -/
structure SwitchingSidesLPRData (A : RMLeftPointReaderConstructionAlgorithm) where
  /-- The fixed reduction-target alphabet 𝒟̃ (= the A-side alphabet of every output LPR). -/
  sigmaAFixed : FunctionDomain
  /-- Def 7.1: 𝒟̃ is the same for every tuple. -/
  sigmaA_uniform : ∀ tuple, (A.instanceOf tuple).SigmaA = sigmaAFixed
  /-- The fixed A-side alphabet agrees with the algorithm's uniform left alphabet. -/
  sigmaAFixed_eq_uniform : sigmaAFixed = A.uniform.sigmaA
  /-- The equality-based fixed alphabet transport agrees with the algorithm's uniform
  alphabet equivalence. -/
  sigmaA_transport_uniform :
    ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
      (σ : (A.instanceOf tuple).SigmaA.Decoded),
      FunctionDomain.decodedEquivOfEq sigmaAFixed_eq_uniform
          (FunctionDomain.decodedEquivOfEq (sigmaA_uniform tuple) σ) =
        A.uniform.sigmaAEquiv tuple σ
  /-- The fixed switched label set `Ω̄ = [degright]`. -/
  omegaBar : Type
  /-- `Ω̄` is finite. -/
  omegaBarFintype : Fintype omegaBar
  /-- `Ω̄` has decidable equality. -/
  omegaBarDecEq : DecidableEq omegaBar
  /-- `Ω̄` is nonempty. -/
  omegaBarNonempty : Nonempty omegaBar
  /-- The edge enumeration `Ω̄ = [degright]` of each output LPR's underlying LR `G⁻`. -/
  enum : ∀ tuple, SwapEdgeEnum (A.instanceOf tuple).evalGraph.base
  /-- The per-tuple enumeration label carrier is the fixed `Ω̄`. -/
  enumOmegaEquiv : ∀ tuple, (enum tuple).OmegaBar ≃ omegaBar
  /-- Def 7.1(1): the underlying RM-LR satisfaction is trivially true. -/
  sat_trivial : ∀ tuple a σ, (A.instanceOf tuple).evalGraph.base.graph.sat a σ
  /-- **Def 7.5 B-vertex alphabet coherence (§9.2 inner mirror of
  `SwitchingSidesData.targetDomain_card_coherent`).**  The switched RM-RPR's B-vertex alphabet is
  `sigmaAFixed` (= the input RM-LPR's reduced A-side alphabet `𝒟̃`), and the switched `target`
  profile is `A.target`. Per Def 7.5 + Lemma 8.6 these are the same Reed-Muller domain `𝒟̃`, so its
  point space has cardinality `|𝔽|^{m̃}`. This closes the switched output RM-RPR's
  `targetDomain_card_coherent`; it holds at the §9.2 site since the alphabet-materialization lift
  produces `sigmaAFixed = RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)` matching `A.target` (dim-m̃). -/
  targetDomain_card_coherent :
    Fintype.card sigmaAFixed.Point = A.target.fieldCard ^ A.target.dimension

/-- The RM-LPR output promised by Lemma 8.5(3):
structural parameters `(O(Δ·size), block, T(Δ)·degleft, T(Δ))` reducing `D ↦ D̃`, uniform in
the point association, with output `(δ*_min, l*_max)`-RM-LPRs. -/
structure Lemma85RMLPRRightDegreeReductionOutput
    (input : Lemma85RMLPRRightDegreeReductionInput) where
  algorithm : RMLeftPointReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  targetDomain_eq : algorithm.targetDomain = input.algorithm.targetDomain
  /-- The §13(3) right-degree reduction keeps the A-side fixed alphabet `uniform.sigmaA`
  (`section13ReducedLeftPointUniform.sigmaA := algorithm.uniform.sigmaA`); exposed for the
  §9.2 inner concrete-construction target-domain trace (the inner RM-RPR target is this
  preserved `Σ_A`). -/
  uniformSigmaA_eq : algorithm.uniform.sigmaA = input.algorithm.uniform.sigmaA
  /-- The §13(3) RM-LPR right-degree reduction copies
  `leftEvalValueEquiv := fun tuple => algorithm.leftEvalValueEquiv tuple`
  (`PCP.MRTwoQuery.RightDegreeReduction`) and keeps
  `sourceDomain`/`targetDomain`/`tupleArity`/`tupleCount`, so the Def-7.5(4) left
  value-identification is preserved as a whole-function HEq. Mirror of the RM-LR
  `Lemma85RMLRRightDegreeReductionOutput.leftEvalValueEquiv_heq`; exposed so the §9.2 inner
  construction's `targetEvalValueEquiv` (§8.6 switch
  `(valueEquivOfEq …).symm ≫ A.leftEvalValueEquiv`) can be reduced to the §10 base `Equiv.refl F`.
  Discharged by `HEq.rfl` in the concrete construction (both sides are
  `fun tuple => algorithm.leftEvalValueEquiv tuple`). -/
  leftEvalValueEquiv_heq :
    HEq (fun tuple => algorithm.leftEvalValueEquiv tuple)
        (fun tuple => input.algorithm.leftEvalValueEquiv tuple)
  source_eq : algorithm.source = input.algorithm.source
  target_eq : algorithm.target = input.algorithm.target
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  /-- The §13(3) right-degree reduction keeps the whole left/query side verbatim: the per-instance
  evaluation graph (`section13ReducedLeftEvalGraph` reduces only the right (`B`) cloud, copying
  `A`/`Omega`/`left`/`label` and the `SigmaA` alphabet), and the Def 7.5(4) `leftEvalPoints` (the
  reduced reader sets `leftEvalPoints := fun tuple a j => algorithm.leftEvalPoints tuple a j`).
  Rather than relate the two (different generic) algorithms' point families across dependent casts
  on the vertex `a`, this states, for each output tuple, a `HEq` of the whole per-tuple point family
  (`∀ a j, … .Point`), the input side fed the output tuple `cast` along
  `tupleCount_eq`/`tupleArity_eq`/`sourceDomain_eq`. It is used in the §9.5 proof of
  coordinate-`0` distinctness for the §10→§12 lift at the concrete `out85_3` (both sides are
  definitionally equal, so the concrete construction discharges it by `HEq.rfl`). -/
  leftEvalPoints_heq :
    ∀ (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point),
      HEq (algorithm.leftEvalPoints tuple)
        (input.algorithm.leftEvalPoints
          (cast (by rw [tupleCount_eq, tupleArity_eq, sourceDomain_eq]) tuple))
  /-- The §13(3) right-degree reduction keeps the Def 7.5(5) ancestor-projection point family
  `leftProjPoints` verbatim (same reasoning as `leftEvalPoints_heq`). -/
  leftProjPoints_heq :
    ∀ (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point),
      HEq (algorithm.leftProjPoints tuple)
        (input.algorithm.leftProjPoints
          (cast (by rw [tupleCount_eq, tupleArity_eq, sourceDomain_eq]) tuple))
  /-- **§8.5(3) per-tuple left/query-vertex (`A`) type identity.**  The §13(3) right-degree reducer
  reduces only the right (`B`) cloud, copying the entire left/query side
  (`section13ReducedLeftEvalGraph` sets `A := G.graph.A`), so the reduced algorithm's per-tuple
  query-vertex type is the input's (mod the tuple `cast`). Discharged by `rfl` in the concrete
  construction. Used to transport a chosen query vertex `a` between the reduced algorithm and the
  input (which the opaque `Classical.choice` `.some` output otherwise hides). -/
  instanceOf_A_eq :
    ∀ (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point),
      ((algorithm.instanceOf tuple).evalGraph.base.graph.A) =
        ((input.algorithm.instanceOf
          (cast (by rw [tupleCount_eq, tupleArity_eq, sourceDomain_eq]) tuple)).evalGraph.base.graph.A)
  /-- **§8.5(3) per-tuple reader-label (`Ω`) type identity.**  Mirror of `instanceOf_A_eq` for the
  Def-7.5(5) ancestor-projection's `Ω` index (`section13ReducedLeftEvalGraph` copies `Omega`);
  `rfl` in the concrete construction. -/
  instanceOf_Omega_eq :
    ∀ (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point),
      ((algorithm.instanceOf tuple).evalGraph.base.graph.Omega) =
        ((input.algorithm.instanceOf
          (cast (by rw [tupleCount_eq, tupleArity_eq, sourceDomain_eq]) tuple)).evalGraph.base.graph.Omega)
  /-- **§8.5(3) pointwise Def-7.5(4) eval-point identity.**  The §13(3) reducer sets
  `leftEvalPoints := fun tuple a j => algorithm.leftEvalPoints tuple a j` verbatim, so for each
  output tuple, query vertex `a`, and slot `j` the reduced eval point is the input's at the
  `instanceOf_A_eq`-transported vertex (`HEq`, since the `.SigmaA.Point` carriers are
  propositionally identical for the opaque `.some` output). Discharged by `HEq.rfl` in the concrete
  construction. This pointwise form is what the §9.5 coordinate-`0` distinctness argument for the
  §10→§12 lift uses. -/
  leftEvalPoints_pt_heq :
    ∀ (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point)
      (a : (algorithm.instanceOf tuple).evalGraph.base.graph.A)
      (j : Fin algorithm.tupleArity),
      HEq (algorithm.leftEvalPoints tuple a j)
        (input.algorithm.leftEvalPoints
          (cast (by rw [tupleCount_eq, tupleArity_eq, sourceDomain_eq]) tuple)
          (cast (instanceOf_A_eq tuple) a)
          (Fin.cast tupleArity_eq j))
  /-- **§8.5(3) pointwise Def-7.5(5) ancestor-projection-point identity.**  Mirror of
  `leftEvalPoints_pt_heq` for `leftProjPoints` (`section13ReducedLeftEvalGraph` copies the
  `Ω`-indexed projection points verbatim); `HEq.rfl` in the concrete construction. -/
  leftProjPoints_pt_heq :
    ∀ (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point)
      (a : (algorithm.instanceOf tuple).evalGraph.base.graph.A)
      (ξ : (algorithm.instanceOf tuple).evalGraph.base.graph.Omega),
      HEq (algorithm.leftProjPoints tuple a ξ)
        (input.algorithm.leftProjPoints
          (cast (by rw [tupleCount_eq, tupleArity_eq, sourceDomain_eq]) tuple)
          (cast (instanceOf_A_eq tuple) a)
          (cast (instanceOf_Omega_eq tuple) ξ))
  /-- **§8.5(3) per-tuple reduced-edge → input-edge projection.**  The §13(3) right-degree reducer
  sets the reduced graph's `Edge := section13ReducedEdge family Δ G.graph` (a `Σ`-bundle over the
  multiplied right cloud), and copies the left/label structure from the projected original edge
  `e.2.1.1 : G.graph.Edge` (`section13ReducedComposableGraph.left/label := fun e => G.… e.2.1.1`).
  This states, for each output tuple, the per-tuple projection of a reduced edge to the input
  algorithm's edge (`fun tuple e => e.2.1.1` in the concrete construction, mod the tuple `cast`). It
  lets the §9.5 distinctness argument for the §10→§12 lift pass from a chosen output edge `e` (e.g.
  an `incomingEdge` of the §8.6 swap enumeration) to the underlying input (§12-lift) constrained
  edge, whose A1 curve-scalar `t∉{q_j}` is what coordinate-`0` distinctness needs. -/
  edgeProj :
    ∀ (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point),
      (algorithm.instanceOf tuple).evalGraph.base.graph.Edge →
        (input.algorithm.instanceOf
          (cast (by rw [tupleCount_eq, tupleArity_eq, sourceDomain_eq]) tuple)).evalGraph.base.graph.Edge
  /-- **§8.5(3) per-tuple reduced-label = input-label-at-projected-edge identity.**  The §13(3)
  reducer copies the label structure verbatim
  (`section13ReducedComposableGraph.label e := G.graph.label e.2.1.1`), and the reader-label index
  `Ω` is preserved (`instanceOf_Omega_eq`), so the reduced graph's `label e` equals (mod the
  `instanceOf_Omega_eq` cast) the input graph's label of the projected edge `edgeProj tuple e`.
  Discharged by `rfl` in the concrete construction. The §9.5 distinctness argument uses this
  edge/label commutation to rewrite the output `label (incomingEdge …)` into an input constrained
  `label e'`, where A1's distinctness applies. -/
  label_edgeProj_eq :
    ∀ (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity → algorithm.sourceDomain.Point)
      (e : (algorithm.instanceOf tuple).evalGraph.base.graph.Edge),
      cast (instanceOf_Omega_eq tuple)
          ((algorithm.instanceOf tuple).evalGraph.base.graph.label e) =
        (input.algorithm.instanceOf
          (cast (by rw [tupleCount_eq, tupleArity_eq, sourceDomain_eq]) tuple)).evalGraph.base.graph.label
          (edgeProj tuple e)
  block_eq : algorithm.params.block = input.algorithm.params.block
  size_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) * (input.algorithm.params.size : ℝ) ∧
      C ≤ rightDegreeReductionSizeConst input.profile
  degLeft_eq :
    algorithm.params.degLeft =
      input.profile.T input.Delta * input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.profile.T input.Delta
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin input.profile input.Delta
        input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ
  /-- The §13 list-decoding proof adds the Proposition 13.1 `2δ` term to the
  original reader soundness contribution. -/
  soundnessConstant_bound :
    algorithm.soundnessConstant ≤ input.algorithm.soundnessConstant + 2
  /- Lemma 8.5(3) does not carry switching-specific data.  The §14.2 switching-side
  theorem derives the needed structure from the right-regular RM-LPR and its uniform
  point association. -/

/-! ### Trivial RM-LPR (point variant) for §9.2 `SwitchingSidesLPRData` non-vacuity.

The degenerate one-point RM-LPR adds, on top of `trivialEvalGraph`, a one-point point
association `point ≡ ()`, a constant point evaluator, and the Def-7.6 point regularity facts
(`pointMultiplicity = pointDegree = 1`).  It is a valid Def 7.2 inhabitant whose underlying
LR `G⁻` (`= trivialEvalGraph`) carries the same `SwapEdgeEnum` and trivial `sat` as
`trivialRMLeftReaderAlgorithm`, so the §14.2 `SwitchingSidesLPRData` transfers verbatim. -/

/-- The single-vertex/single-edge left+point evaluation graph over the trivial domain:
its `base` is `trivialEvalGraph`, the point map is constant `()`, and the point
degree/multiplicity are `1` (single `B`-vertex). -/
def trivialPointEvalGraph (tuple : Fin 1 → Fin 1 → trivialFunctionDomain.Point) :
    LeftTuplePointEvaluationGraph trivialFunctionDomain trivialFunctionDomain
      trivialFunctionDomain 1 1 tuple where
  base := trivialEvalGraph tuple
  point := fun _ => ()
  evalPoint := fun _ _ => ()
  pointDegree := 1
  pointMultiplicity := 1
  pointMultiplicity_pos := by norm_num
  pointDegree_eq := fun b => trivialConstraintGraph_rightDegree (b : trivialConstraintGraph.B)
  point_regular := fun p => by
    rfl

/-- The degenerate left+point reader over the trivial domain: the single-edge point graph with
`sat ≡ true`, the constant quality, and trivially-discharged encoding/list-decoding laws.
Mirrors `trivialLeftTargetReader` with the added point evaluator. -/
def trivialLeftPointReader (tuple : Fin 1 → Fin 1 → trivialFunctionDomain.Point) :
    LeftPointReaderLDRC trivialFunctionDomain trivialFunctionDomain 1 1 tuple where
  SigmaA := trivialFunctionDomain
  evalGraph := trivialPointEvalGraph tuple
  quality := trivialQuality
  soundnessConstant := 1
  soundnessConstant_pos := by norm_num
  encoding := fun _ =>
    ⟨fun _ => ⟨fun _ => (), trivial⟩, fun _ => ⟨fun _ => (), trivial⟩, fun _ =>
      ⟨⟨trivial, trivialFunctionDomain_decoded_eq _ _⟩,
        ⟨fun _ => rfl, rfl⟩⟩⟩
  listDecoding := by
    intro CB δ hδ _
    classical
    refine ⟨[trivialDecodedMsg], by simp [trivialQuality, trivialListBoundProfile], ?_⟩
    intro CA
    have hzero :
        (fun e : (trivialPointEvalGraph tuple).base.graph.Edge =>
          (trivialPointEvalGraph tuple).base.graph.SatisfiesEdgeUnder CA CB e ∧
            ∀ f, f ∈ [trivialDecodedMsg] →
              ¬ (trivialPointEvalGraph tuple).EdgeReadsUnder CA CB e f) =
          (fun _ => False) := by
      funext e
      simp only [eq_iff_iff, iff_false, not_and]
      intro _ hread
      exact hread _ (List.mem_singleton.mpr rfl) ⟨fun _ => rfl, rfl⟩
    rw [hzero, Probability.eventProb_false]
    have : (0 : ℝ) ≤ _ := le_trans (by norm_num [trivialQuality]) hδ
    linarith [this]

/-- The full uniform-structure data carried by the trivial RM-LPR witness. -/
def trivialRMLeftPointReaderUniform :
    RMLeftPointReaderUniformStructure trivialFunctionDomain trivialFunctionDomain 1 1
      (fun tuple => trivialLeftPointReader tuple) where
  sigmaA := trivialFunctionDomain
  A := Unit
  B := Unit
  Omega := Unit
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeOmega := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  decEqOmega := inferInstance
  aEquiv := fun _ => Equiv.refl Unit
  bEquiv := fun _ => Equiv.refl Unit
  sigmaAEquiv := fun _ => Equiv.refl trivialFunctionDomain.Decoded
  sigmaAEncodedEquiv := fun _ => Equiv.refl trivialFunctionDomain.Encoded
  sigmaAEncodedEquiv_decoded := fun _ _ => rfl
  labelEquiv := fun _ => Equiv.refl Unit
  pointAssoc := fun _ => ()
  pointAssoc_uniform := fun _ _ => rfl
  proj := fun _ _ _ => trivialDecodedMsg
  proj_uniform := fun _ _ _ _ => rfl

/-- A concrete `RMLeftPointReaderConstructionAlgorithm` whose `instanceOf` is the same
degenerate single-edge point reader for every tuple: uniform A-side alphabet, trivial `sat`,
a one-point point association (`pointAssociationMultiplicity = 1`), and a constructible
incoming-edge enumeration on the underlying LR `G⁻` — i.e. it carries valid
`SwitchingSidesLPRData`. -/
def trivialRMLeftPointReaderAlgorithm : RMLeftPointReaderConstructionAlgorithm where
  sourceDomain := trivialFunctionDomain
  targetDomain := trivialFunctionDomain
  source := trivialReedMullerProfile
  target := trivialReedMullerProfile
  tupleArity := 1
  tupleCount := 1
  params :=
    { size := 3, block := 1, degLeft := 1, degRight := 1
      size_pos := by norm_num, degLeft_pos := by norm_num, degRight_pos := by norm_num }
  quality := trivialQuality
  instanceOf := fun tuple => trivialLeftPointReader tuple
  uniform := trivialRMLeftPointReaderUniform
  output_sigmaA_eq := fun _ => rfl
  output_sigmaA_transport_uniform := by
    intro tuple σ
    rfl
  output_sat_trivial := fun _ _ _ => trivial
  soundnessConstant := 1
  soundnessConstant_nonneg := by norm_num
  output_soundnessConstant_le := fun _ => le_refl _
  sourcePointNonempty := ⟨()⟩
  sourceDecodedNonempty := ⟨trivialDecodedMsg⟩
  uniformANonempty := ⟨()⟩
  sourceCodeRelativeDistance := 0
  sourceCodeRelativeDistance_nonneg := by norm_num
  sourceCodeRelativeDistance_le := by norm_num [trivialReedMullerProfile]
  source_code_relative_distance := by
    intro f g hfg
    exact False.elim (hfg (trivialFunctionDomain_decoded_eq f g))
  pointAssociationMultiplicity := 1
  pointAssociationMultiplicity_pos := by norm_num
  output_pointAssociation_regular := fun tuple p => by
    rfl
  output_quality_eq := fun _ => rfl
  output_size_le := fun tuple => by
    show LeftPointReaderLDRC.graphSize (trivialLeftPointReader tuple) ≤ 3
    show @Fintype.card Unit _ + @Fintype.card Unit _ + @Fintype.card Unit _ ≤ 3
    decide
  output_leftDegree_eq := fun tuple a =>
    trivialConstraintGraph_leftDegree (a : trivialConstraintGraph.A)
  output_rightDegree_eq := fun tuple b =>
    trivialConstraintGraph_rightDegree (b : trivialConstraintGraph.B)
  leftEvalPoints := fun _ _ _ => ()
  leftEvalValueEquiv := fun _ => Equiv.refl _
  eval_leftEvalPoints := fun _ _ _ _ => rfl
  leftEvalPoints_aIndep := fun _ _ _ _ => rfl
  leftEvalValueEquiv_uniform := Equiv.refl _
  leftEvalValueEquiv_uniform_eq := fun _ => rfl
  leftProjPoints := fun _ _ _ => ()
  leftProjEncode := fun _ _ => trivialDecodedMsg
  proj_leftProjValue := fun _ _ _ _ => rfl
  pointEvalValueExtract := fun _ _ => ()
  evalPoint_pointEvalValue := fun _ _ _ => rfl
  pointEvalValueExtract_inj := fun _ X X' _ => trivialFunctionDomain_decoded_eq X X'
  -- Both sides are the trivial `Unit` value carrier (a `Subsingleton`).
  pointEvalValueExtract_leftProjEncode := fun _ v => @Subsingleton.elim Unit _ _ v

/-- The `SwitchingSidesLPRData` carried by `trivialRMLeftPointReaderAlgorithm`: the uniform
A-side alphabet `𝒟̃`, the single-leaf incoming-edge enumeration `Ω̄ = Unit` of the underlying
LR `G⁻` (`= trivialEvalGraph`), and the Def-7.1(1) trivial `sat`. -/
def trivialSwitchingSidesLPRData :
    SwitchingSidesLPRData trivialRMLeftPointReaderAlgorithm where
  sigmaAFixed := trivialFunctionDomain
  sigmaA_uniform := fun _ => rfl
  sigmaAFixed_eq_uniform := rfl
  sigmaA_transport_uniform := fun _ _ => rfl
  omegaBar := Unit
  omegaBarFintype := inferInstance
  omegaBarDecEq := inferInstance
  omegaBarNonempty := inferInstance
  enum := fun _ =>
    { OmegaBar := Unit
      omegaFintype := inferInstance
      omegaDecEq := inferInstance
      omegaNonempty := inferInstance
      labelBar := fun _ => ()
      incomingEdge := fun (_ : Unit) (_ : Unit) => (() : Unit)
      right_incomingEdge := fun _ _ => rfl
      label_incomingEdge := fun _ _ => rfl
      enum_roundtrip := fun (_ : Unit) => rfl }
  enumOmegaEquiv := fun _ => Equiv.refl Unit
  sat_trivial := fun _ _ _ => trivial
  targetDomain_card_coherent := by
    -- `card trivialFunctionDomain.Point = card Unit = 1 = 2 ^ 0`.
    show Fintype.card Unit = trivialReedMullerProfile.fieldCard ^ trivialReedMullerProfile.dimension
    simp [trivialReedMullerProfile]

/-- **Non-vacuity of `SwitchingSidesLPRData` (Def 7.2 / §14.2 point variant).** There is an
`RMLeftPointReaderConstructionAlgorithm` carrying valid `SwitchingSidesLPRData`: the degenerate
one-point RM-LPR is a valid Def-7.2 inhabitant (Def 7.1(1) permits trivial `sat`).
`SwitchingSidesLPRData` is an auxiliary structure of the §14.2 construction; the Lemma 8.6(2)
statement does not take it as a hypothesis. -/
theorem switchingSidesLPRData_inhabited :
    ∃ A : RMLeftPointReaderConstructionAlgorithm, Nonempty (SwitchingSidesLPRData A) :=
  ⟨trivialRMLeftPointReaderAlgorithm, ⟨trivialSwitchingSidesLPRData⟩⟩

/-! ### Trivial RM-RR / RM-RPR readers at arbitrary arity (Lemma 8.8 / 16.1 non-vacuity).

The §16 composition input `Lemma161CompositionInput` constrains an outer RM-RR and an inner
RM-RPR whose tuple arities are linked by `inner.tupleArity = outer.tupleArity +
outer.degRight·outer.depth`.  We build the degenerate one-vertex readers over the
`trivialFunctionDomain` at *arbitrary* arity `k` (the evaluation lands in the single value
`()` regardless of `k`), so the arity-stacking premise is satisfied by a concrete pair of
readers. -/

/-- The single-vertex/single-edge right composable evaluation graph over the trivial domain at
arbitrary arity `k` and tuple count `1` (`B = Unit`, `tupleIndex ≡ 0`, constant evaluator). -/
def trivialRightEvalGraph (k : ℕ) (tuple : Fin 1 → Fin k → trivialFunctionDomain.Point) :
    RightComposableEvaluationGraph trivialFunctionDomain trivialFunctionDomain
      trivialFunctionDomain k 1 tuple where
  graph := trivialConstraintGraph
  tupleIndex := fun _ => 0
  eval := fun _ _ _ => ()
  evaluatorDegree := 1
  tupleMultiplicity := 1
  tupleMultiplicity_pos := by norm_num
  evaluatorDegree_eq := trivialConstraintGraph_rightDegree
  tupleIndex_regular := fun i => by
    classical
    show Fintype.card {b : Unit // (fun _ => (0 : Fin 1)) b = i} = 1
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨(), Subsingleton.elim _ _⟩, fun ⟨b, _⟩ => Subtype.ext (Subsingleton.elim b ())⟩

/-- A constant-`l_max ≡ 1` quality with a *chosen* lower-error threshold `δ_min = d`
(`0 < d < 1`).  Generalises `trivialQuality` (which fixes `d = 1/2`) so that the §16
non-vacuity witness can pick the small outer threshold `δ_min,out < 1/2` the composed
`δ_min < 1` requires. -/
def trivialQualityAt (d : ℝ) (hpos : 0 < d) (hlt : d < 1) : LDRCQuality where
  deltaMin := d
  listMax := trivialListBoundProfile
  deltaMin_pos := hpos
  deltaMin_lt_one := hlt

/-- The degenerate right reader over the trivial domain at arbitrary arity: single-edge graph,
`sat ≡ true`, the `trivialQualityAt d` quality (constant `l_max ≡ 1`), and trivially-discharged
encoding / list-decoding laws.  This is the right-side sibling of `trivialLeftTargetReader`. -/
def trivialRightReader (d : ℝ) (hpos : 0 < d) (hlt : d < 1) (k : ℕ)
    (tuple : Fin 1 → Fin k → trivialFunctionDomain.Point) :
    RightReaderLDRC trivialFunctionDomain trivialFunctionDomain k 1 tuple where
  SigmaA := trivialFunctionDomain
  evalGraph := trivialRightEvalGraph k tuple
  quality := trivialQualityAt d hpos hlt
  soundnessConstant := 1
  soundnessConstant_pos := by norm_num
  encoding := fun _ =>
    ⟨fun _ => ⟨fun _ => (), trivial⟩, fun _ => ⟨fun _ => (), trivial⟩, fun _ =>
      ⟨⟨trivial, trivialFunctionDomain_decoded_eq _ _⟩, fun _ => rfl⟩⟩
  listDecoding := by
    intro CB δ hδ _
    classical
    refine ⟨[trivialDecodedMsg], by simp [trivialQualityAt, trivialListBoundProfile], ?_⟩
    intro CA
    have hzero :
        (fun e : (trivialRightEvalGraph k tuple).graph.Edge =>
          (trivialRightEvalGraph k tuple).graph.SatisfiesEdgeUnder CA CB e ∧
            ∀ f, f ∈ [trivialDecodedMsg] →
              ¬ (trivialRightEvalGraph k tuple).EdgeReadsUnder CA CB e f) =
          (fun _ => False) := by
      funext e
      simp only [eq_iff_iff, iff_false, not_and]
      intro _ hread
      exact hread _ (List.mem_singleton.mpr rfl) (fun _ => rfl)
    rw [hzero, Probability.eventProb_false]
    have : (0 : ℝ) ≤ _ := le_trans (by norm_num [trivialQualityAt]; exact le_of_lt hpos) hδ
    linarith [this]

/-- A Reed-Muller domain profile `⟨|F| = 8, m = 0, d = 1, d' = 1⟩` with `|F| > 4·d'`, so the
inner-code-distance term `(2·b₁·√(d'/|F|))^(1/(b₂+1))` of `lemma161DeltaMin` stays `< 1`. -/
def lemma161WitnessProfile : ReedMullerDomainProfile where
  fieldCard := 8
  -- Dimension `0` so the degenerate `trivialFunctionDomain` (point card `1`)
  -- satisfies the `RMRRConstructionAlgorithm.targetDomain_card_coherent` invariant
  -- `card Point = fieldCard ^ dimension = 8 ^ 0 = 1`.  This is a non-vacuity witness, so a
  -- zero-dimensional RM profile is acceptable; only `decodingDegree`/`fieldCard` feed the
  -- witness distance bound.
  dimension := 0
  encodingDegree := 1
  decodingDegree := 1
  one_lt_fieldCard := by norm_num
  encodingDegree_pos := by norm_num
  encodingDegree_le_decodingDegree := le_refl _
  decodingDegree_lt_fieldCard := by norm_num

/-- The single-vertex/single-edge right+point evaluation graph over the trivial domain at
arbitrary arity `k`: its `base` is `trivialRightEvalGraph`, the point map is constant `()`, and
the point degree/multiplicity are `1` (single `A`-vertex). -/
def trivialRightPointEvalGraph (k : ℕ)
    (tuple : Fin 1 → Fin k → trivialFunctionDomain.Point) :
    RightTuplePointEvaluationGraph trivialFunctionDomain trivialFunctionDomain
      trivialFunctionDomain k 1 tuple where
  base := trivialRightEvalGraph k tuple
  point := fun _ => ()
  evalPoint := fun _ _ => ()
  pointDegree := 1
  pointMultiplicity := 1
  pointMultiplicity_pos := by norm_num
  pointDegree_eq := fun a => trivialConstraintGraph_leftDegree (a : trivialConstraintGraph.A)
  point_regular := fun p => by
    rfl

/-- The degenerate right+point reader over the trivial domain at arbitrary arity: the single-edge
point graph with `sat ≡ true`, the `trivialQualityAt d` quality, and trivially-discharged
encoding / list-decoding laws.  This is the right-point sibling of `trivialLeftPointReader`. -/
def trivialRightPointReader (d : ℝ) (hpos : 0 < d) (hlt : d < 1) (k : ℕ)
    (tuple : Fin 1 → Fin k → trivialFunctionDomain.Point) :
    RightPointReaderLDRC trivialFunctionDomain trivialFunctionDomain k 1 tuple where
  SigmaA := trivialFunctionDomain
  evalGraph := trivialRightPointEvalGraph k tuple
  quality := trivialQualityAt d hpos hlt
  soundnessConstant := 1
  soundnessConstant_pos := by norm_num
  encoding := fun _ =>
    ⟨fun _ => ⟨fun _ => (), trivial⟩, fun _ => ⟨fun _ => (), trivial⟩, fun _ =>
      ⟨⟨trivial, trivialFunctionDomain_decoded_eq _ _⟩,
        ⟨fun _ => rfl, rfl⟩⟩⟩
  listDecoding := by
    intro CB δ hδ _
    classical
    refine ⟨[trivialDecodedMsg], by simp [trivialQualityAt, trivialListBoundProfile], ?_⟩
    intro CA
    have hzero :
        (fun e : (trivialRightPointEvalGraph k tuple).base.graph.Edge =>
          (trivialRightPointEvalGraph k tuple).base.graph.SatisfiesEdgeUnder CA CB e ∧
            ∀ f, f ∈ [trivialDecodedMsg] →
              ¬ (trivialRightPointEvalGraph k tuple).EdgeReadsUnder CA CB e f) =
          (fun _ => False) := by
      funext e
      simp only [eq_iff_iff, iff_false, not_and]
      intro _ hread
      exact hread _ (List.mem_singleton.mpr rfl) ⟨fun _ => rfl, rfl⟩
    rw [hzero, Probability.eventProb_false]
    have : (0 : ℝ) ≤ _ := le_trans (by norm_num [trivialQualityAt]; exact le_of_lt hpos) hδ
    linarith [this]

/-- The full uniform-structure data carried by the arbitrary-arity trivial RM-RPR witness. -/
def trivialRMRPRUniform (d : ℝ) (hpos : 0 < d) (hlt : d < 1) (k : ℕ) :
    RMRPRUniformStructure trivialFunctionDomain trivialFunctionDomain k 1
      (fun tuple => trivialRightPointReader d hpos hlt k tuple) where
  sigmaA := trivialFunctionDomain
  A := Unit
  B := Unit
  Omega := Unit
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeOmega := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  decEqOmega := inferInstance
  aEquiv := fun _ => Equiv.refl Unit
  bEquiv := fun _ => Equiv.refl Unit
  sigmaAEquiv := fun _ => Equiv.refl trivialFunctionDomain.Decoded
  sigmaAEncodedEquiv := fun _ => Equiv.refl trivialFunctionDomain.Encoded
  sigmaAEncodedEquiv_decoded := fun _ _ => rfl
  labelEquiv := fun _ => Equiv.refl Unit
  outEdgeOfLabel := fun _ _ _ => ()
  outEdgeOfLabel_left := fun _ _ _ => rfl
  outEdgeOfLabel_label := fun _ _ _ => rfl
  pointAssoc := fun _ => ()
  pointAssoc_uniform := fun _ _ => rfl
  proj := fun _ _ _ => trivialDecodedMsg
  proj_uniform := fun _ _ _ _ => rfl

/-- The tuple-uniform outer-structure data carried by the arbitrary-arity trivial
RM-RR witness.  The outer mirror of `trivialRMRPRUniform`: all carriers are `Unit`, the
identifying equivalences are `Equiv.refl`, and the projection is the constant trivial
decoded message. -/
def trivialRMRROuterUniform (d : ℝ) (hpos : 0 < d) (hlt : d < 1) (k : ℕ) :
    RMRROuterUniformStructure trivialFunctionDomain trivialFunctionDomain k 1
      (fun tuple => trivialRightReader d hpos hlt k tuple) where
  A := Unit
  B := Unit
  Omega := Unit
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeOmega := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  decEqOmega := inferInstance
  aEquiv := fun _ => Equiv.refl Unit
  bEquiv := fun _ => Equiv.refl Unit
  labelEquiv := fun _ => Equiv.refl Unit
  proj := fun _ _ _ _ => trivialDecodedMsg
  proj_uniform := fun _ _ _ _ => rfl
  targetEvalValueEquiv := fun _ => Equiv.refl _
  targetEvalPoints := fun _ _ _ => ()
  eval_targetEvalPoints := fun _ _ _ _ => rfl

/-- A concrete outer `RMRRConstructionAlgorithm` over the trivial domain at arity `k`, target
profile `lemma161WitnessProfile` (`|F| = 8 > 4·d' = 4`), `δ_min = d`, `depth = 1`, `degRight = 1`.
Its `instanceOf` is `trivialRightReader` (not a `Classical.arbitrary` placeholder). -/
def trivialOuterRMRR (d : ℝ) (hpos : 0 < d) (hlt : d < 1) (k : ℕ) :
    RMRRConstructionAlgorithm where
  sourceDomain := trivialFunctionDomain
  targetDomain := trivialFunctionDomain
  source := lemma161WitnessProfile
  target := lemma161WitnessProfile
  tupleArity := k
  tupleCount := 1
  params :=
    { size := 3, block := 1, degLeft := 1, degRight := 1, depth := 1
      size_pos := by norm_num, degLeft_pos := by norm_num, degRight_pos := by norm_num }
  quality := trivialQualityAt d hpos hlt
  soundnessConstant := 1
  soundnessConstant_pos := by norm_num
  instanceOf := fun tuple => trivialRightReader d hpos hlt k tuple
  outerUniform := trivialRMRROuterUniform d hpos hlt k
  targetDomain_card_coherent := by
    show Fintype.card Unit = 8 ^ 0
    decide
  output_quality_eq := fun _ => rfl
  output_size_le := fun tuple => by
    show RightReaderLDRC.graphSize (trivialRightReader d hpos hlt k tuple) ≤ 3
    show @Fintype.card Unit _ + @Fintype.card Unit _ + @Fintype.card Unit _ ≤ 3
    decide
  output_leftDegree_eq := fun tuple a =>
    trivialConstraintGraph_leftDegree (a : trivialConstraintGraph.A)
  output_rightDegree_eq := fun tuple b =>
    trivialConstraintGraph_rightDegree (b : trivialConstraintGraph.B)
  output_soundnessConstant_le := fun _ => le_refl _

/-- A concrete inner `RMRPRConstructionAlgorithm` over the trivial domain at arity `k`, target
profile `lemma161WitnessProfile`, `δ_min = d`, `depth = 1`, point multiplicity `1`.  Its
`instanceOf` is `trivialRightPointReader`. -/
def trivialInnerRMRPR (d : ℝ) (hpos : 0 < d) (hlt : d < 1) (k : ℕ) :
    RMRPRConstructionAlgorithm where
  sourceDomain := trivialFunctionDomain
  targetDomain := trivialFunctionDomain
  source := lemma161WitnessProfile
  target := lemma161WitnessProfile
  tupleArity := k
  tupleCount := 1
  params :=
    { size := 3, block := 1, degLeft := 1, degRight := 1, depth := 1
      size_pos := by norm_num, degLeft_pos := by norm_num, degRight_pos := by norm_num }
  depth_eq_one := rfl
  quality := trivialQualityAt d hpos hlt
  instanceOf := fun tuple => trivialRightPointReader d hpos hlt k tuple
  uniform := trivialRMRPRUniform d hpos hlt k
  targetDomain_card_coherent := by
    -- `card trivialFunctionDomain.Point = card Unit = 1 = 8 ^ 0`.
    show Fintype.card Unit = lemma161WitnessProfile.fieldCard ^ lemma161WitnessProfile.dimension
    simp [lemma161WitnessProfile]
  soundnessConstant := 1
  soundnessConstant_nonneg := by norm_num
  output_soundnessConstant_le := fun _ => le_refl _
  sourcePointNonempty := ⟨()⟩
  sourceDecodedNonempty := ⟨trivialDecodedMsg⟩
  uniformBNonempty := ⟨()⟩
  sourceCodeRelativeDistance := 0
  sourceCodeRelativeDistance_nonneg := by norm_num
  sourceCodeRelativeDistance_le := by norm_num [lemma161WitnessProfile]
  source_code_relative_distance := by
    intro f g hfg
    exact False.elim (hfg (trivialFunctionDomain_decoded_eq f g))
  pointAssociationMultiplicity := 1
  pointAssociationMultiplicity_pos := by norm_num
  output_pointAssociation_regular := fun tuple p => by
    rfl
  output_quality_eq := fun _ => rfl
  output_size_le := fun tuple => by
    show RightPointReaderLDRC.graphSize (trivialRightPointReader d hpos hlt k tuple) ≤ 3
    show @Fintype.card Unit _ + @Fintype.card Unit _ + @Fintype.card Unit _ ≤ 3
    decide
  output_leftDegree_eq := fun tuple a =>
    trivialConstraintGraph_leftDegree (a : trivialConstraintGraph.A)
  output_rightDegree_eq := fun tuple b =>
    trivialConstraintGraph_rightDegree (b : trivialConstraintGraph.B)
  labelFiberMultiplicity := 1
  labelFiberMultiplicity_pos := by norm_num
  output_labelFiberCard_regular := fun tuple a ξ => by
    classical
    show @Fintype.card {e : Unit // (fun _ => ()) e = a ∧ (fun _ => ()) e = ξ}
      (Fintype.ofFinite _) = 1
    rw [Subsingleton.elim (Fintype.ofFinite _)
          (id (Subtype.fintype _) :
            Fintype {e : Unit // (fun _ => ()) e = a ∧ (fun _ => ()) e = ξ})]
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨(), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
      fun ⟨a, _⟩ => Subtype.ext (Subsingleton.elim a ())⟩
  targetEvalValueEquiv := fun _ => Equiv.refl _
  targetEvalPoints := fun _ _ _ => ()
  eval_targetEvalPoints := fun _ _ _ _ => rfl
  targetEvalPoints_bIndep := fun _ _ _ _ => rfl
  targetEvalValueEquiv_tupleIndep := fun _ _ => rfl

/-- Input data for the RM-RR case of Lemma 8.5(4).  Used in §9.1 step 5 ("Invoke
Lemma 8.5 (4) on `A₄`", giving `degleft₅ = T(Δ)²`, `degright₅ = T(Δ)`, `depth₅ = 1`). -/
structure Lemma85RMRRRightDegreeReductionInput where
  profile : RightDegreeReductionProfile
  Delta : ℕ
  /-- The degree-reduction parameter `Δ` is positive (Section 13).
  The output size bound is `O(Δ · size)`, so the theorem is false at `Δ = 0`. -/
  Delta_pos : 1 ≤ Delta
  algorithm : RMRRConstructionAlgorithm
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta algorithm.quality.deltaMin < 1

/-- The RM-RR output promised by Lemma 8.5(4):
structural parameters `(O(Δ·size), block, T(Δ)·degleft, T(Δ), depth)` reducing `D ↦ D̃`, with
output `(δ*_min, l*_max)`-RM-RRs.  The `depth` parameter is preserved unchanged
(`depth_eq`). -/
structure Lemma85RMRRRightDegreeReductionOutput
    (input : Lemma85RMRRRightDegreeReductionInput) where
  algorithm : RMRRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  targetDomain_eq : algorithm.targetDomain = input.algorithm.targetDomain
  source_eq : algorithm.source = input.algorithm.source
  target_eq : algorithm.target = input.algorithm.target
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  block_eq : algorithm.params.block = input.algorithm.params.block
  depth_eq : algorithm.params.depth = input.algorithm.params.depth
  size_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) * (input.algorithm.params.size : ℝ) ∧
      C ≤ rightDegreeReductionSizeConst input.profile
  degLeft_eq :
    algorithm.params.degLeft =
      input.profile.T input.Delta * input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.profile.T input.Delta
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin input.profile input.Delta
        input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ
  /-- The §13 list-decoding proof adds the Proposition 13.1 `2δ` term to the
  original reader soundness contribution. -/
  soundnessConstant_bound :
    algorithm.soundnessConstant ≤ input.algorithm.soundnessConstant + 2

/-- Input data for the RM-RPR case of Lemma 8.5(5).  Used in §9.2 step 5 ("Invoke
Lemma 8.5 (5) on `A₄`", giving `degleft₅ = T(Δ)²`, `degright₅ = T(Δ)`, `depth₅ = 1`).
The algorithm record carries the full uniform point-reader structure needed by
the point-association condition. -/
structure Lemma85RMRPRRightDegreeReductionInput where
  profile : RightDegreeReductionProfile
  Delta : ℕ
  /-- The degree-reduction parameter `Δ` is positive (Section 13).
  The output size bound is `O(Δ · size)`, so the theorem is false at `Δ = 0`. -/
  Delta_pos : 1 ≤ Delta
  algorithm : RMRPRConstructionAlgorithm
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta algorithm.quality.deltaMin < 1

/-- The RM-RPR output promised by Lemma 8.5(5):
structural parameters `(O(Δ·size), block, T(Δ)·degleft, T(Δ), depth)` reducing `D ↦ D̃`,
with the uniform point-reader data carried by `RMRPRConstructionAlgorithm`, and with
output `(δ*_min, l*_max)`-RM-RPRs.  The `depth` parameter is preserved unchanged (`depth_eq`);
both input and output are pinned to `depth = 1` by `RMRPRConstructionAlgorithm.depth_eq_one`. -/
structure Lemma85RMRPRRightDegreeReductionOutput
    (input : Lemma85RMRPRRightDegreeReductionInput) where
  algorithm : RMRPRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  targetDomain_eq : algorithm.targetDomain = input.algorithm.targetDomain
  source_eq : algorithm.source = input.algorithm.source
  target_eq : algorithm.target = input.algorithm.target
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  block_eq : algorithm.params.block = input.algorithm.params.block
  depth_eq : algorithm.params.depth = input.algorithm.params.depth
  size_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) * (input.algorithm.params.size : ℝ) ∧
      C ≤ rightDegreeReductionSizeConst input.profile
  degLeft_eq :
    algorithm.params.degLeft =
      input.profile.T input.Delta * input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.profile.T input.Delta
  deltaMin_eq :
    algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin input.profile input.Delta
        input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ
  /-- The §13 list-decoding proof adds the Proposition 13.1 `2δ` term to the
  original reader soundness contribution. -/
  soundnessConstant_bound :
    algorithm.soundnessConstant ≤ input.algorithm.soundnessConstant + 2

/--
The reduced target dimension `m₂ = d₂ = m₁ · ⌈log(d₁+1)⌉` produced by power
reduction (Lemma 8.4), for a source RM target profile `D₁`.
-/
def powerReductionTargetDimension (target : ReedMullerDomainProfile) : ℕ :=
  target.dimension * Nat.clog 2 (target.encodingDegree + 1)

/-- The reduced §12 target RM profile `D₂` (Lemma 8.4): dimension and
encoding degree both `m₂ = m₁·⌈log(d₁+1)⌉`, decoding degree `⌊d₁'/d₁⌋`, same field.  All
four `ReedMullerDomainProfile` constraints discharge from the gap `m₂·d₁ ≤ d₁'` and
`0 < m₁`. -/
noncomputable def powerReductionTarget (D₁ : ReedMullerDomainProfile)
    (hgap : powerReductionTargetDimension D₁ * D₁.encodingDegree ≤ D₁.decodingDegree)
    (hdim : 0 < D₁.dimension) : ReedMullerDomainProfile where
  fieldCard := D₁.fieldCard
  dimension := powerReductionTargetDimension D₁
  encodingDegree := powerReductionTargetDimension D₁
  decodingDegree := D₁.decodingDegree / D₁.encodingDegree
  one_lt_fieldCard := D₁.one_lt_fieldCard
  encodingDegree_pos := by
    unfold powerReductionTargetDimension
    exact Nat.mul_pos hdim (Nat.clog_pos (by norm_num) (by have := D₁.encodingDegree_pos; omega))
  encodingDegree_le_decodingDegree := (Nat.le_div_iff_mul_le D₁.encodingDegree_pos).2 hgap
  decodingDegree_lt_fieldCard :=
    lt_of_le_of_lt (Nat.div_le_self _ _) D₁.decodingDegree_lt_fieldCard

/-- `logNatSize N > 0` (it is `log (max N 2) ≥ log 2 > 0`). -/
theorem logNatSize_pos (N : ℕ) : 0 < PCP.logNatSize N := by
  unfold PCP.logNatSize
  apply Real.log_pos
  have h : (2 : ℝ) ≤ ((Nat.max N 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 2
  linarith

/-- Logarithmic size of a positive power. -/
theorem logNatSize_pow_le_mul (a b : ℕ) (hb : 0 < b) :
    PCP.logNatSize (a ^ b) ≤ (b : ℝ) * PCP.logNatSize a := by
  unfold PCP.logNatSize
  have hb1 : 1 ≤ b := Nat.succ_le_of_lt hb
  have hbase_ge_two : 2 ≤ Nat.max a 2 := Nat.le_max_right a 2
  have hbase_ge_one : 1 ≤ Nat.max a 2 :=
    Nat.le_trans (by norm_num : 1 ≤ 2) hbase_ge_two
  have hbase_le_pow : Nat.max a 2 ≤ (Nat.max a 2) ^ b := by
    simpa using Nat.pow_le_pow_right hbase_ge_one hb1
  have hpow_le : a ^ b ≤ (Nat.max a 2) ^ b :=
    Nat.pow_le_pow_left (Nat.le_max_left a 2) b
  have hmax_le : Nat.max (a ^ b) 2 ≤ (Nat.max a 2) ^ b :=
    Nat.max_le.2 ⟨hpow_le, Nat.le_trans hbase_ge_two hbase_le_pow⟩
  have hlog_le :
      Real.log (((Nat.max (a ^ b) 2 : ℕ) : ℝ)) ≤
        Real.log ((((Nat.max a 2) ^ b : ℕ) : ℝ)) := by
    exact Real.log_le_log (by positivity) (by exact_mod_cast hmax_le)
  calc
    Real.log (((Nat.max (a ^ b) 2 : ℕ) : ℝ)) ≤
        Real.log ((((Nat.max a 2) ^ b : ℕ) : ℝ)) := hlog_le
    _ = (b : ℝ) * Real.log (((Nat.max a 2 : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, Real.log_pow]

/--
Logarithmic size of a function-space power, with a stable zero-exponent case.

The `max b 1` factor is needed because `logNatSize 1 = log 2`; it is harmless in
reader applications where the degree bound is positive.
-/
theorem logNatSize_pow_le_max_mul (a b : ℕ) :
    PCP.logNatSize (a ^ b) ≤
      ((Nat.max b 1 : ℕ) : ℝ) * PCP.logNatSize a := by
  by_cases hb : b = 0
  · subst hb
    have hlog : PCP.logNatSize 1 ≤ PCP.logNatSize a := by
      unfold PCP.logNatSize
      exact Real.log_le_log (by norm_num)
        (by exact_mod_cast (Nat.le_max_right a 2 : 2 ≤ Nat.max a 2))
    simpa using hlog
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
    have hb1 : 1 ≤ b := Nat.succ_le_of_lt hbpos
    have hmax : Nat.max b 1 = b := Nat.max_eq_left hb1
    rw [hmax]
    exact logNatSize_pow_le_mul a b hbpos

/-- The reduced block `block' = d₁^{O(m₁)}·log|F|` (Lemma 8.4) admits the
`∃ C c` polynomial-in-`d₁` upper bound the output record demands.  Since the block is
unchanged by power reduction, any valid upper bound matches the paper; here `c = 0`,
`C = b/log|F| + 1`. -/
theorem block_bound_witness (b encDeg dim fieldCard : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((b : ℕ) : ℝ) ≤
        C * Real.rpow (encDeg : ℝ) (c * (dim : ℝ)) * PCP.logNatSize fieldCard := by
  have hpos := logNatSize_pos fieldCard
  refine ⟨(b : ℝ) / PCP.logNatSize fieldCard + 1, 0, by positivity, le_refl 0, ?_⟩
  have hr : Real.rpow (encDeg : ℝ) ((0 : ℝ) * (dim : ℝ)) = 1 := by simp
  rw [hr, mul_one, div_add' _ _ _ (ne_of_gt hpos), div_mul_cancel₀ _ (ne_of_gt hpos)]
  nlinarith [hpos, (by positivity : (0 : ℝ) ≤ (b : ℝ))]

/-- Input for Lemma 8.4(1): power reduction on RM-LRs.

The only assumption is the gap `d₁' ≥ m₁ · b₁ · d₁` with `b₁ = ⌈log(d₁+1)⌉`. -/
structure Lemma84PowerReductionInput where
  algorithm : RMLeftReaderConstructionAlgorithm
  gap_condition :
    powerReductionTargetDimension algorithm.target * algorithm.target.encodingDegree ≤
      algorithm.target.decodingDegree
  /-- The source RM target has a positive dimension `m₁ ≥ 1` (`D₁ = ⟨F^{m₁},…⟩` over `F^{m₁}` "a
  dimension `m₁`").  Needed so the reduced target's `encodingDegree_pos` (`= 0 < m₁·⌈log(d₁+1)⌉`) is
  discharged; `ReedMullerDomainProfile` carries no `dimension_pos`. -/
  target_dimension_pos : 0 < algorithm.target.dimension

/-- Output for Lemma 8.4(1): a new RM-LR algorithm reducing
`D ↦ D₂` with `D₂` dimension/encoding degree `m₁·b₁`, decoding degree `⌊d₁'/d₁⌋`,
unchanged size/degrees and quality, and `block' = d₁^{O(m₁)}·log|F|`. -/
structure Lemma84PowerReductionOutput (input : Lemma84PowerReductionInput) where
  algorithm : RMLeftReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  source_eq : algorithm.source = input.algorithm.source
  /-- The power reduction is a `target`-only record update, so the B-side target *domain*
  (`targetDomain`, the field-value alphabet of the §10 base) is preserved.  Exposed so the
  §9.1 construction can recover `targetDomain = fieldValueFunctionDomain F`. -/
  targetDomain_eq : algorithm.targetDomain = input.algorithm.targetDomain
  /-- Likewise the A-side fixed alphabet `sigmaAFixed` is preserved by the `target`-only update;
  exposed for the §9.1 field-value data. -/
  sigmaAFixed_eq : algorithm.sigmaAFixed = input.algorithm.sigmaAFixed
  /-- The §8.4 power reduction is a `target`-only record update, so the Def-7.5(4) left
  value-identification `leftEvalValueEquiv` (the §10-base identity 𝔽-transport) is preserved.
  Whole-function HEq (its two domain types differ by the carried `tupleArity`/`tupleCount`/
  `sourceDomain` eqs, which HEq absorbs).  Exposed for the §9.1 construction's `heval`. -/
  leftEvalValueEquiv_heq :
    HEq (fun tuple => algorithm.leftEvalValueEquiv tuple)
        (fun tuple => input.algorithm.leftEvalValueEquiv tuple)
  /-- The §8.4 power reduction is target-profile-only, so the Def-7.5(5)
  projection encoder is preserved as a whole-function HEq. -/
  leftProjEncode_heq :
    HEq (fun tuple => algorithm.leftProjEncode tuple)
        (fun tuple => input.algorithm.leftProjEncode tuple)
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  target_fieldCard_eq : algorithm.target.fieldCard = input.algorithm.target.fieldCard
  target_dimension_eq :
    algorithm.target.dimension = powerReductionTargetDimension input.algorithm.target
  target_encodingDegree_eq :
    algorithm.target.encodingDegree = powerReductionTargetDimension input.algorithm.target
  target_decodingDegree_eq :
    algorithm.target.decodingDegree =
      input.algorithm.target.decodingDegree / input.algorithm.target.encodingDegree
  size_eq : algorithm.params.size = input.algorithm.params.size
  degLeft_eq : algorithm.params.degLeft = input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.algorithm.params.degRight
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C * Real.rpow (input.algorithm.target.encodingDegree : ℝ)
              (c * (input.algorithm.target.dimension : ℝ)) *
          PCP.logNatSize input.algorithm.target.fieldCard
  quality_eq : algorithm.quality = input.algorithm.quality

/--
Input for the max-degree variant of Lemma 8.4(1).

This is the power-reduction input for a balanced-curve RM-LR: the target
RM profile changes exactly as in Lemma 8.4, while the tuple-dependent right
degree profile and tuple-uniform edge carrier are preserved.
-/
structure Lemma84MaxDegreePowerReductionInput where
  algorithm : MaxDegreeRMLeftReaderConstructionAlgorithm
  /-- Tuple-uniform edge carrier to preserve for the later Section-13 regularization. -/
  edgeUniform :
    MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure algorithm
  gap_condition :
    powerReductionTargetDimension algorithm.target * algorithm.target.encodingDegree ≤
      algorithm.target.decodingDegree
  /-- The source RM target has positive dimension, needed by `powerReductionTarget`. -/
  target_dimension_pos : 0 < algorithm.target.dimension

/--
Output for the max-degree variant of Lemma 8.4(1).

The algorithm remains max-degree, with the same size/degrees/quality and the same
tuple-dependent right-degree profile.  The edge-uniform witness is preserved for
the max-degree Section-13 right-degree reduction.
-/
structure Lemma84MaxDegreePowerReductionOutput
    (input : Lemma84MaxDegreePowerReductionInput) where
  algorithm : MaxDegreeRMLeftReaderConstructionAlgorithm
  edgeUniform :
    MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure algorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  source_eq : algorithm.source = input.algorithm.source
  targetDomain_eq : algorithm.targetDomain = input.algorithm.targetDomain
  sigmaAFixed_eq : algorithm.sigmaAFixed = input.algorithm.sigmaAFixed
  leftEvalValueEquiv_heq :
    HEq (fun tuple => algorithm.leftEvalValueEquiv tuple)
        (fun tuple => input.algorithm.leftEvalValueEquiv tuple)
  /-- The max-degree §8.4 power reduction preserves the Def-7.5(5)
  projection encoder. -/
  leftProjEncode_heq :
    HEq (fun tuple => algorithm.leftProjEncode tuple)
        (fun tuple => input.algorithm.leftProjEncode tuple)
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  target_fieldCard_eq : algorithm.target.fieldCard = input.algorithm.target.fieldCard
  target_dimension_eq :
    algorithm.target.dimension = powerReductionTargetDimension input.algorithm.target
  target_encodingDegree_eq :
    algorithm.target.encodingDegree = powerReductionTargetDimension input.algorithm.target
  target_decodingDegree_eq :
    algorithm.target.decodingDegree =
      input.algorithm.target.decodingDegree / input.algorithm.target.encodingDegree
  size_eq : algorithm.params.size = input.algorithm.params.size
  degLeft_eq : algorithm.params.degLeft = input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.algorithm.params.degRight
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C * Real.rpow (input.algorithm.target.encodingDegree : ℝ)
              (c * (input.algorithm.target.dimension : ℝ)) *
          PCP.logNatSize input.algorithm.target.fieldCard
  quality_eq : algorithm.quality = input.algorithm.quality

/-- Input for Lemma 8.4(2): power reduction on RM-LPRs, preserving
the uniform point-reader data in the current construction record. -/
structure Lemma84PowerReductionLPRInput where
  algorithm : RMLeftPointReaderConstructionAlgorithm
  gap_condition :
    powerReductionTargetDimension algorithm.target * algorithm.target.encodingDegree ≤
      algorithm.target.decodingDegree
  /-- The source RM target has a positive dimension `m₁ ≥ 1`. -/
  target_dimension_pos : 0 < algorithm.target.dimension

/-- Output for Lemma 8.4(2): the analogous RM-LPR algorithm. -/
structure Lemma84PowerReductionLPROutput (input : Lemma84PowerReductionLPRInput) where
  algorithm : RMLeftPointReaderConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  /-- The §8.4(2) power reduction only updates the `target` Reed-Muller profile; it keeps the
  A-side fixed alphabet `uniform.sigmaA`.  Exposed so the §9.2 inner construction can identify
  its target domain. -/
  uniformSigmaA_eq : algorithm.uniform.sigmaA = input.algorithm.uniform.sigmaA
  source_eq : algorithm.source = input.algorithm.source
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  target_fieldCard_eq : algorithm.target.fieldCard = input.algorithm.target.fieldCard
  target_dimension_eq :
    algorithm.target.dimension = powerReductionTargetDimension input.algorithm.target
  target_encodingDegree_eq :
    algorithm.target.encodingDegree = powerReductionTargetDimension input.algorithm.target
  target_decodingDegree_eq :
    algorithm.target.decodingDegree =
      input.algorithm.target.decodingDegree / input.algorithm.target.encodingDegree
  size_eq : algorithm.params.size = input.algorithm.params.size
  degLeft_eq : algorithm.params.degLeft = input.algorithm.params.degLeft
  degRight_eq : algorithm.params.degRight = input.algorithm.params.degRight
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C * Real.rpow (input.algorithm.target.encodingDegree : ℝ)
              (c * (input.algorithm.target.dimension : ℝ)) *
          PCP.logNatSize input.algorithm.target.fieldCard
  quality_eq : algorithm.quality = input.algorithm.quality

/-- Lemma 8.6 displayed switching-sides lower-error threshold `δ_min* = √δ_min`. -/
def switchingSidesDeltaMin (deltaMin : ℝ) : ℝ := Real.sqrt deltaMin


/-- Input for Lemma 8.6(1): switching sides on a (right regular)
RM-LR algorithm. -/
structure Lemma86SwitchingSidesInput where
  algorithm : RMLeftReaderConstructionAlgorithm
  switched_deltaMin_lt_one : switchingSidesDeltaMin algorithm.quality.deltaMin < 1
  /-- **Def 7.5 B-vertex alphabet coherence.**  The input RM-LR's reduced A-side
  alphabet `𝒟̃ = sigmaAFixed` (which becomes the switched RM-RR's B-vertex `targetDomain`)
  has the cardinality `|𝔽|^{m̃}` of its `target` profile.  Passed to the §14 switch data
  to close the output's `targetDomain_card_coherent`.  Discharged at the §9.1 site from the
  dim-4b alphabet-materialization lift. -/
  targetDomain_card_coherent :
    Fintype.card algorithm.sigmaAFixed.Point = algorithm.target.fieldCard ^ algorithm.target.dimension

/-- Output for Lemma 8.6(1): an RM-RR algorithm with the left and
right degrees swapped, `block* = degright·block`, depth `1`, and quality
`δ_min* = √δ_min`, `l_max*(δ) = (1/δ)·l_max(δ²)`. -/
structure Lemma86SwitchingSidesOutput (input : Lemma86SwitchingSidesInput) where
  algorithm : RMRRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  source_eq : algorithm.source = input.algorithm.source
  target_eq : algorithm.target = input.algorithm.target
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  size_eq : algorithm.params.size = input.algorithm.params.size
  block_eq :
    algorithm.params.block = input.algorithm.params.degRight * input.algorithm.params.block
  degLeft_eq : algorithm.params.degLeft = input.algorithm.params.degRight
  degRight_eq : algorithm.params.degRight = input.algorithm.params.degLeft
  depth_eq : algorithm.params.depth = 1
  deltaMin_eq :
    algorithm.quality.deltaMin = switchingSidesDeltaMin input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ

/-- Input for Lemma 8.6(2): switching sides on an RM-LPR algorithm,
preserving the uniform point-reader data in the current construction record. -/
structure Lemma86SwitchingSidesLPRInput where
  algorithm : RMLeftPointReaderConstructionAlgorithm
  switched_deltaMin_lt_one : switchingSidesDeltaMin algorithm.quality.deltaMin < 1
  /-- **Def 7.5 B-vertex alphabet coherence (§9.2 inner mirror of
  `Lemma86SwitchingSidesInput.targetDomain_card_coherent`).**  The input RM-LPR's reduced
  A-side alphabet `𝒟̃ = uniform.sigmaA` (which becomes the switched RM-RPR's B-vertex
  `targetDomain`) has the cardinality `|𝔽|^{m̃}` of its `target` profile.  Passed to the
  §14.2 switch to close the output RM-RPR's `targetDomain_card_coherent`; discharged at the
  §9.2 site from the dim-m̃ alphabet-materialization lift. -/
  targetDomain_card_coherent :
    Fintype.card algorithm.uniform.sigmaA.Point
      = algorithm.target.fieldCard ^ algorithm.target.dimension

/-- Output for Lemma 8.6(2): the analogous RM-RPR algorithm. -/
structure Lemma86SwitchingSidesLPROutput (input : Lemma86SwitchingSidesLPRInput) where
  algorithm : RMRPRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.algorithm.sourceDomain
  source_eq : algorithm.source = input.algorithm.source
  target_eq : algorithm.target = input.algorithm.target
  tupleArity_eq : algorithm.tupleArity = input.algorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.algorithm.tupleCount
  size_eq : algorithm.params.size = input.algorithm.params.size
  block_eq :
    algorithm.params.block = input.algorithm.params.degRight * input.algorithm.params.block
  degLeft_eq : algorithm.params.degLeft = input.algorithm.params.degRight
  degRight_eq : algorithm.params.degRight = input.algorithm.params.degLeft
  deltaMin_eq :
    algorithm.quality.deltaMin = switchingSidesDeltaMin input.algorithm.quality.deltaMin
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        rightDegreeReductionListMax input.algorithm.quality.listMax.bound δ

/--
Witness form for the Lemma 9.1 / Lemma 9.2 displayed `δ_min` bound
`max {(d'·k / |F|)^{Ω(1)}, m^{O(1)}·((1/|K|)^{Ω(1)} + (d'/|F|)^{Ω(1)}), (1/Δ)^{Ω(1)}}`.

For the outer RM-RR of Lemma 9.1, `subfieldCard` is `|K|`; for the inner RM-RPR of
Lemma 9.2, take `subfieldCard = |F|` so the subfield term collapses into the field term.
-/
structure OuterRMRRDeltaBoundWitness
    (deltaMin : ℝ)
    (decodingDegree tupleArity fieldCard subfieldCard dimension Delta : ℕ) where
  constant : ℝ
  fieldExponent : ℝ
  subfieldExponent : ℝ
  decodingExponent : ℝ
  degreeExponent : ℝ
  dimensionExponent : ℝ
  constant_pos : 0 < constant
  fieldExponent_pos : 0 < fieldExponent
  subfieldExponent_pos : 0 < subfieldExponent
  decodingExponent_pos : 0 < decodingExponent
  degreeExponent_pos : 0 < degreeExponent
  dimensionExponent_nonneg : 0 ≤ dimensionExponent
  bound :
    deltaMin ≤
      max3
        (constant *
          Real.rpow (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ)) fieldExponent)
        (constant * Real.rpow (dimension : ℝ) dimensionExponent *
          (Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) subfieldExponent +
            Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) decodingExponent))
        (constant * Real.rpow ((1 : ℝ) / (Delta : ℝ)) degreeExponent)

/-- Direct branch combiner for the Lemma 9.1 / Lemma 9.2 displayed `δ_min` bound.

Once each of the three `OuterRMRRDeltaBoundWitness` max3 branches is small after applying a
common positive exponent, the underlying `δ_min` is small after the same exponent. -/
theorem outerRMRRDeltaBound_rpow_le_of_terms
    {deltaMin c ε : ℝ} {decodingDegree tupleArity fieldCard subfieldCard dimension Delta : ℕ}
    (w : OuterRMRRDeltaBoundWitness deltaMin decodingDegree tupleArity fieldCard subfieldCard
      dimension Delta)
    (hdelta : 0 ≤ deltaMin) (hc : 0 < c)
    (hField :
      Real.rpow
        (w.constant *
          Real.rpow (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ))
            w.fieldExponent) c ≤ ε)
    (hDimension :
      Real.rpow
        (w.constant * Real.rpow (dimension : ℝ) w.dimensionExponent *
          (Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) w.subfieldExponent +
            Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) w.decodingExponent)) c ≤ ε)
    (hDelta :
      Real.rpow
        (w.constant * Real.rpow ((1 : ℝ) / (Delta : ℝ)) w.degreeExponent) c ≤ ε) :
    Real.rpow deltaMin c ≤ ε := by
  let branchField :=
    w.constant *
      Real.rpow (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ))
        w.fieldExponent
  let branchDimension :=
    w.constant * Real.rpow (dimension : ℝ) w.dimensionExponent *
      (Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) w.subfieldExponent +
        Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) w.decodingExponent)
  let branchDelta :=
    w.constant * Real.rpow ((1 : ℝ) / (Delta : ℝ)) w.degreeExponent
  have hbound :
      deltaMin ≤ max3 branchField branchDimension branchDelta := by
    exact w.bound
  have hmax :
      Real.rpow (max3 branchField branchDimension branchDelta) c ≤ ε := by
    unfold max3
    by_cases hFirst : branchField ≤ max branchDimension branchDelta
    · rw [max_eq_right hFirst]
      by_cases hSecond : branchDimension ≤ branchDelta
      · rw [max_eq_right hSecond]
        exact hDelta
      · rw [max_eq_left (le_of_lt (not_le.mp hSecond))]
        exact hDimension
    · rw [max_eq_left (le_of_lt (not_le.mp hFirst))]
      exact hField
  exact (Real.rpow_le_rpow hdelta hbound (le_of_lt hc)).trans hmax

/--
Input side conditions for Lemma 9.1 (outer RM-RR construction
algorithm).  The global constant `c₀` and the expander profile `T(Δ) = Θ(Δ)` are
shared across all inputs and are bound existentially by the lemma.

`source` is the Reed-Muller domain `D = ⟨F, m, d, d'⟩`, `subfieldCard = |K|` for a
subfield `K ⊆ F`, `tupleArity = k`, `tupleCount = N`, and `Delta = Δ`.

The fields are *source-domain well-formedness conditions* (no output bounds); they are
exactly what the five-step §9.1 chain reads from its input:

* the two standing `δ_min < 1` requirements (`deltaMin_lt_one` for the Lemma 8.2 input;
  the right-degree-reduced `reduced_deltaMin_lt_one` for the Lemma 8.5(1) input, from
  which the Lemma 8.6(1) and Lemma 8.5(4) `δ_min < 1` side-conditions are derived);
* the `(k+1)·d ≤ d'` decoding-degree gap (the Lemma 8.2 input);
* the power-reduction gap `m̃·(k+1)d ≤ d'` ("By assumption,
  `d' ≥ 4b(k+1)d`", the Lemma 8.4(1) input);
* the defining property of `c₀` ("Let `c₀ ≥ 1` be such that
  `m̃ ≤ c₀ log((k+1)d)`", feeding the output `target_dimension_le` bound).

Non-vacuity is witnessed by `PCP.MRTwoQuery.lemma91Input_inhabited`
(`PCP.MRTwoQuery.Statements.Lemma87`).
-/
structure Lemma91OuterRMRRConstructionInput
    (c₀ : ℕ) (profile : RightDegreeReductionProfile) where
  sourceDomain : FunctionDomain
  source : ReedMullerDomainProfile
  subfieldCard : ℕ
  tupleArity : ℕ
  tupleCount : ℕ
  Delta : ℕ
  one_lt_subfieldCard : 1 < subfieldCard
  subfieldCard_le_fieldCard : subfieldCard ≤ source.fieldCard
  dimension_gt_four : 4 < source.dimension
  one_le_tupleArity : 1 ≤ tupleArity
  Delta_pos : 0 < Delta
  tupleArity_le_half_fieldCard : tupleArity ≤ source.fieldCard / 2
  decoding_condition :
    (source.decodingDegree : ℝ) ≥
      (c₀ : ℝ) * (((tupleArity + 1) * source.encodingDegree : ℕ) : ℝ) *
        PCP.logNatSize ((tupleArity + 1) * source.encodingDegree)
  /-- The Lemma 8.2 RM-LR `D₁ = ⟨F, 4, (k+1)d, d'⟩` needs the
  decoding-degree gap `(k+1)·d ≤ d'`. -/
  encodingDegree_gap :
    (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree
  /-- The power-reduction gap `m̃·(k+1)d ≤ d'` with
  `m̃ = 4·⌈log((k+1)d+1)⌉` (the Lemma 8.4(1) input). -/
  powerReduction_gap :
    powerReductionTargetDimension
        { fieldCard := source.fieldCard, dimension := 4
          encodingDegree := (tupleArity + 1) * source.encodingDegree
          decodingDegree := source.decodingDegree
          one_lt_fieldCard := source.one_lt_fieldCard
          encodingDegree_pos :=
            Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
          encodingDegree_le_decodingDegree := encodingDegree_gap
          decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
      ((tupleArity + 1) * source.encodingDegree) ≤
        source.decodingDegree
  /-- The defining property of `c₀ ≥ 1`,
  `m̃ = 4·⌈log((k+1)d+1)⌉ ≤ c₀·log((k+1)d)`, feeding the output `target_dimension_le`. -/
  c0_dimension_bound :
    ((4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) : ℕ) : ℝ) ≤
      (c₀ : ℝ) *
        PCP.logNatSize ((tupleArity + 1) * source.encodingDegree)
  /-- Standing `δ_min < 1`: the Lemma 8.2 RM-LR threshold on the
  *original* source `D = ⟨F, m, d, d'⟩` (the domain reduced *from*; the δ_min formula uses
  `m`, `d'`, `|F|`, `|K|`, `k`, not the reduced `D₁`). -/
  deltaMin_lt_one :
    rmLeftReaderDeltaMin source subfieldCard tupleArity < 1
  /-- Standing `δ_min < 1`: the right-degree-reduced threshold
  fed to the Lemma 8.5(1) input. -/
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta
      (rmLeftReaderDeltaMin source subfieldCard tupleArity) < 1

/--
The output promised by Lemma 9.1: a `(D,k,N)`-RM-RR construction
algorithm reducing `D ↦ D̃`, where `D̃` has dimension and encoding degree
`4 ≤ m̃ ≤ c₀·log((k+1)d)` and decoding degree `⌊d'/((k+1)d)⌋`, with the displayed
size/block/degree bounds, `δ_min` bound, and `l_max(δ) = 2/δ^15`.
-/
structure Lemma91OuterRMRRConstructionOutput
    (c₀ : ℕ) (profile : RightDegreeReductionProfile)
    (input : Lemma91OuterRMRRConstructionInput c₀ profile) where
  algorithm : RMRRConstructionAlgorithm
  source_eq : algorithm.source = input.source
  target_fieldCard_eq : algorithm.target.fieldCard = input.source.fieldCard
  target_dimension_eq_encodingDegree :
    algorithm.target.dimension = algorithm.target.encodingDegree
  target_dimension_ge_four : 4 ≤ algorithm.target.dimension
  target_dimension_le :
    (algorithm.target.dimension : ℝ) ≤
      (c₀ : ℝ) *
        PCP.logNatSize ((input.tupleArity + 1) * input.source.encodingDegree)
  /-- The §9.1 construction's *target* RM profile is the dim-`4b` power-reduced domain `𝒟₁`
  (§9.3); its dimension is pinned to
  `4b = 4·⌈log₂((k+1)d+1)⌉` (the `powerReductionTargetDimension` of the dim-4 §8.2 target).
  This exposes the §16 outer-target profile shape so the §9.3 `inner.source = outer.target`
  profile equality is derivable (`section96OuterTargetProfile`). -/
  target_dimension_eq_powerReduction :
    algorithm.target.dimension =
      4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)
  target_decodingDegree_eq :
    algorithm.target.decodingDegree =
      input.source.decodingDegree / ((input.tupleArity + 1) * input.source.encodingDegree)
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  depth_eq : algorithm.params.depth = 1
  degLeft_eq : algorithm.params.degLeft = profile.T input.Delta ^ (2 : ℕ)
  degRight_eq : algorithm.params.degRight = profile.T input.Delta
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (2 : ℕ)
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.tupleArity + input.source.encodingDegree + input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.source.fieldCard
  deltaMin_bound :
    OuterRMRRDeltaBoundWitness algorithm.quality.deltaMin
      input.source.decodingDegree input.tupleArity input.source.fieldCard
      input.subfieldCard input.source.dimension input.Delta
  listMax_eq :
    ∀ δ : ℝ, algorithm.quality.listMax.bound δ = 2 / δ ^ (15 : ℕ)

/--
Input side conditions for Lemma 9.2 (inner RM-RPR construction
algorithm).  Uses the same global constant `c₀` and expander profile `T(Δ) = Θ(Δ)`
as Lemma 9.1.  There is no separate subfield here; the displayed `δ_min` uses the
field `|F|` in place of `|K|`.
-/
structure Lemma92InnerRMRPRConstructionInput
    (c₀ : ℕ) (profile : RightDegreeReductionProfile) where
  sourceDomain : FunctionDomain
  source : ReedMullerDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  Delta : ℕ
  dimension_gt_four : 4 < source.dimension
  one_le_tupleArity : 1 ≤ tupleArity
  Delta_pos : 0 < Delta
  tupleArity_le_half_fieldCard : tupleArity ≤ source.fieldCard / 2
  decoding_condition :
    (source.decodingDegree : ℝ) ≥
      (c₀ : ℝ) * (((tupleArity + 1) * source.encodingDegree : ℕ) : ℝ) *
        PCP.logNatSize ((tupleArity + 1) * source.encodingDegree)
  /-- The Lemma 8.1 RM-LPR `D₁ = ⟨F, 4, (k+1)d, d'⟩` needs the
  decoding-degree gap `(k+1)·d ≤ d'`. -/
  encodingDegree_gap :
    (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree
  /-- The power-reduction gap `m̃·(k+1)d ≤ d'` with
  `m̃ = 4·⌈log((k+1)d+1)⌉` (the Lemma 8.4(2) input). -/
  powerReduction_gap :
    powerReductionTargetDimension
        { fieldCard := source.fieldCard, dimension := 4
          encodingDegree := (tupleArity + 1) * source.encodingDegree
          decodingDegree := source.decodingDegree
          one_lt_fieldCard := source.one_lt_fieldCard
          encodingDegree_pos :=
            Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
          encodingDegree_le_decodingDegree := encodingDegree_gap
          decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
      ((tupleArity + 1) * source.encodingDegree) ≤
        source.decodingDegree
  /-- The defining property of `c₀ ≥ 1`,
  `m̃ = 4·⌈log((k+1)d+1)⌉ ≤ c₀·log((k+1)d)`, feeding the output `target_dimension_le`. -/
  c0_dimension_bound :
    ((4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) : ℕ) : ℝ) ≤
      (c₀ : ℝ) *
        PCP.logNatSize ((tupleArity + 1) * source.encodingDegree)
  /-- Standing `δ_min < 1`: the Lemma 8.1 RM-LPR threshold on the
  *original* source `D = ⟨F, m, d, d'⟩`.  No subfield: the second branch uses `|F|`. -/
  deltaMin_lt_one :
    rmLeftPointReaderDeltaMin source tupleArity < 1
  /-- Standing `δ_min < 1`: the right-degree-reduced threshold
  fed to the Lemma 8.5(3) input. -/
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta
      (rmLeftPointReaderDeltaMin source tupleArity) < 1

/--
The output promised by Lemma 9.2: a `(D,k,N)`-RM-RPR construction
algorithm carrying the uniform point-reader data, reducing `D ↦ D̃` with target
dimension/encoding degree `4 ≤ m̃ ≤ c₀·log((k+1)d)`, decoding degree
`⌊d'/((k+1)d)⌋`, size `≤ N·|F|^{O(m)}·Δ²`, the displayed `δ_min` bound (with
`subfieldCard = |F|`), and `l_max(δ) = 2/δ^15`.
-/
structure Lemma92InnerRMRPRConstructionOutput
    (c₀ : ℕ) (profile : RightDegreeReductionProfile)
    (input : Lemma92InnerRMRPRConstructionInput c₀ profile) where
  algorithm : RMRPRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  target_fieldCard_eq : algorithm.target.fieldCard = input.source.fieldCard
  target_dimension_eq_encodingDegree :
    algorithm.target.dimension = algorithm.target.encodingDegree
  target_dimension_ge_four : 4 ≤ algorithm.target.dimension
  target_dimension_le :
    (algorithm.target.dimension : ℝ) ≤
      (c₀ : ℝ) *
        PCP.logNatSize ((input.tupleArity + 1) * input.source.encodingDegree)
  /-- The §9.2 inner construction's *target* RM profile is the dim-`4b` power-reduced domain `𝒟₁`
  (§9.3); its dimension is pinned to `4b = 4·⌈log₂((k+1)d+1)⌉`
  (the `powerReductionTargetDimension` of the dim-4 §8.1 target).  This exposes the §9.3-output
  dimension's exact value so the lower bound `w ≥ 4·⌈log₂((k+1)d+1)⌉` is derivable
  (the §9.4 Hadamard-arity budget needs `2^w ≥ k′+2`). -/
  target_dimension_eq_powerReduction :
    algorithm.target.dimension =
      4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)
  target_decodingDegree_eq :
    algorithm.target.decodingDegree =
      input.source.decodingDegree / ((input.tupleArity + 1) * input.source.encodingDegree)
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  degLeft_eq : algorithm.params.degLeft = profile.T input.Delta ^ (2 : ℕ)
  degRight_eq : algorithm.params.degRight = profile.T input.Delta
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (2 : ℕ)
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.tupleArity + input.source.encodingDegree + input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.source.fieldCard
  deltaMin_bound :
    OuterRMRRDeltaBoundWitness algorithm.quality.deltaMin
      input.source.decodingDegree input.tupleArity input.source.fieldCard
      input.source.fieldCard input.source.dimension input.Delta
  listMax_eq :
    ∀ δ : ℝ, algorithm.quality.listMax.bound δ = 2 / δ ^ (15 : ℕ)

/--
Witness form for Lemma 9.4's shorthand
`δ_min ≤ max {(1 / |L|)^{Ω(1)}, (1 / Δ)^{Ω(1)}}`.
-/
structure RMHadInnerDeltaBoundWitness
    (deltaMin : ℝ) (subfieldCard Delta : ℕ) where
  constant : ℝ
  subfieldExponent : ℝ
  degreeExponent : ℝ
  constant_pos : 0 < constant
  subfieldExponent_pos : 0 < subfieldExponent
  degreeExponent_pos : 0 < degreeExponent
  bound :
    deltaMin ≤
      constant *
        max
          (Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) subfieldExponent)
          (Real.rpow ((1 : ℝ) / (Delta : ℝ)) degreeExponent)

/-- Input side conditions for Lemma 9.4. -/
structure Lemma94InnerRMHadLRConstructionInput where
  sourceDomain : FunctionDomain
  source : RMHadamardDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  Delta : ℕ
  one_le_tupleArity : 1 ≤ tupleArity
  tupleArity_add_two_le_hadamardDimension :
    tupleArity + 2 ≤ rmHadAssociatedHadamardDimension source
  Delta_pos : 0 < Delta

/-- The output promised by Lemma 9.4. -/
structure Lemma94InnerRMHadLRConstructionOutput
    (input : Lemma94InnerRMHadLRConstructionInput) where
  algorithm : RightRegularRMHadLRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  rightAlphabet_card_eq :
    @Fintype.card algorithm.uniformStructure.SigmaB.Decoded inferInstance =
      input.source.subfieldCard
  leftAlphabet_logNatSize_le :
    PCP.logNatSize
        (@Fintype.card algorithm.uniformStructure.SigmaA.Decoded inferInstance) ≤
      (algorithm.params.block : ℝ) * (2 * PCP.logNatSize input.source.subfieldCard)
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.rm.fieldCard : ℝ)
            (c * (rmHadMonomialCount input.source : ℝ)) *
          (input.Delta : ℝ)
  block_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C * (input.tupleArity : ℝ) *
          PCP.logNatSize input.source.subfieldCard
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) *
          Real.rpow (input.source.subfieldCard : ℝ)
            (c * (input.tupleArity : ℝ))
  degRight_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.degRight : ℕ) : ℝ) ≤ C * (input.Delta : ℝ)
  deltaMin_bound :
    RMHadInnerDeltaBoundWitness algorithm.quality.deltaMin
      input.source.subfieldCard input.Delta
  listMax_polynomial : PolynomialListBoundWitness algorithm.quality.listMax.bound

/-!
### §9.4 profile-parameterized input/output records

The `Lemma94InputProfiled` record below is the profile-parameterized form of
`Lemma94InnerRMHadLRConstructionInput`: it fixes the right-degree-reduction profile `T(Δ) = Θ(Δ)`
(the §9.4 step-3 invocation of Lemma 8.5(2)) and exposes the four well-formedness side conditions
used by the three-step §9.4 chain: the subfield is a prime `L` (Lemma 8.3 needs the Hadamard
field prime), `|F| = |L|^τ` (the extension-degree identity used to rewrite the `|F|^{O(M)}` size
bound into the paper's `|L|`-based exponent), and the two standing `δ_min < 1` requirements
(`hadLRDeltaMin < 1` for the Lemma 8.3 input; the right-degree-reduced `δ_min < 1` for the Lemma
8.5(2) input).

Non-vacuity of this record is witnessed by
`PCP.MRTwoQuery.lemma94Input_inhabited` (`PCP.MRTwoQuery.Statements.Lemma87`), which builds a
concrete profile with a prime subfield `> 64` and discharges all four side conditions.
-/
/-- Input side conditions for Lemma 9.4 at a fixed right-degree-reduction profile `T(Δ)`: the
`RM ⋄ Had` source profile, arity, tuple count and `Δ`, together with the Hadamard-dimension and
arity bounds, a prime subfield with `|F| = |L|^τ`, and the two standing `δ_min < 1` conditions
(for the Lemma 8.3 Hadamard reader and for its right-degree reduction). -/
structure Lemma94InputProfiled (profile : RightDegreeReductionProfile) where
  sourceDomain : FunctionDomain
  source : RMHadamardDomainProfile
  tupleArity : ℕ
  tupleCount : ℕ
  Delta : ℕ
  one_le_tupleArity : 1 ≤ tupleArity
  tupleArity_add_two_le_hadamardDimension :
    tupleArity + 2 ≤ rmHadAssociatedHadamardDimension source
  /-- The §11 random-filler budget needs at least four coordinate directions. -/
  four_le_hadamardDimension : 4 ≤ rmHadAssociatedHadamardDimension source
  /-- A reader needs at least one tuple. -/
  tupleCount_pos : 0 < tupleCount
  Delta_pos : 0 < Delta
  subfieldCard_prime : Nat.Prime source.subfieldCard
  fieldCard_eq_subfield_pow :
    (source.rm.fieldCard : ℝ) = (source.subfieldCard : ℝ) ^ source.extensionDegree
  hadLRDeltaMin_lt_one :
    hadLRDeltaMin
      { fieldCard := source.subfieldCard
        dimension := rmHadAssociatedHadamardDimension source
        one_lt_fieldCard := source.one_lt_subfieldCard
        fieldCard_prime := subfieldCard_prime } < 1
  reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta
      (hadLRDeltaMin
        { fieldCard := source.subfieldCard
          dimension := rmHadAssociatedHadamardDimension source
          one_lt_fieldCard := source.one_lt_subfieldCard
          fieldCard_prime := subfieldCard_prime }) < 1

/-- The §9.4 output, profile-parameterized form.  Every bound
is the displayed §9.4 output bound; in `lemma94_profiled` each one is *derived* from the
chained Lemma 8.3 / 8.7 / 8.5(2) outputs, never carried as input data. -/
structure Lemma94OutputProfiled (profile : RightDegreeReductionProfile)
    (input : Lemma94InputProfiled profile) where
  algorithm : RightRegularRMHadLRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  rightAlphabet_card_eq :
    @Fintype.card algorithm.uniformStructure.SigmaB.Decoded inferInstance =
      input.source.subfieldCard
  leftAlphabet_logNatSize_le :
    PCP.logNatSize
        (@Fintype.card algorithm.uniformStructure.SigmaA.Decoded inferInstance) ≤
      (algorithm.params.block : ℝ) * (2 * PCP.logNatSize input.source.subfieldCard)
  /-- The §9.4 inner size constant, exposed as data (not re-quantified) so the per-monomial
  field exponent `size_exponent` travels alongside it; the concrete balanced construction can then
  discharge the §9.4 Hadamard-base cap `size_exponent ≤ cap` per-instance. -/
  size_C : ℝ
  /-- The §9.4 inner per-monomial field exponent (the `c` of the paper's `|F|^{c·M}` size factor).
  This structure imposes no numeric cap on it; the cap is proved at the concrete balanced
  construction. -/
  size_exponent : ℝ
  size_C_pos : 0 < size_C
  /-- The family-uniform (field-card-independent) coefficient bounding `size_C`.  It absorbs the
  §8.5 reshape constant `Buniform = rightDegreeReductionSizeConst profile` and the §8.3 absorbed
  Hadamard constant `4`, leaving the per-instance `|F|`-dependence entirely in the `|F|^{k+2}`
  factor of `size_C_le_fieldpow`. -/
  size_uniformC : ℝ
  size_uniformC_pos : 0 < size_uniformC
  /-- The §9.4 inner size constant `size_C` is at most a family-uniform constant times a fixed
  power of the field card: `size_C ≤ size_uniformC · |F|^{k+2}` (`k = tupleArity`).  This exposes
  the `|F|`-dependence of `size_C` as a single explicit power, for the uniform theorem14 size
  bound (`size_uniformC` is `4 · rightDegreeReductionSizeConst profile`, `|F|`-independent). -/
  size_C_le_fieldpow :
    size_C ≤ size_uniformC * (input.source.rm.fieldCard : ℝ) ^ (input.tupleArity + 2)
  size_exponent_nonneg : 0 ≤ size_exponent
  /-- **Exponent cap `size_exponent ≤ 2`.**  The §9.4 inner per-monomial field exponent is
  inherited verbatim from the §8.3 Hadamard base (`size_bridge_data` chooses `c' := c`, no
  inflation), whose exponent is exactly `2` (`section11HadLRAlgorithm_size_bound_capped`).  Both
  §9.4 constructors (balanced and exact RM-LPR) build the inner from the same §8.3 base, so the
  cap holds for both; it carries `cInner ≤ 2` to the `b5` budget of the Theorem 14 size bound. -/
  size_exponent_le_two : size_exponent ≤ 2
  size_bound_canonical :
    ((algorithm.params.size : ℕ) : ℝ) ≤
      size_C * (input.tupleCount : ℝ) *
        Real.rpow (input.source.rm.fieldCard : ℝ)
          (size_exponent * (rmHadMonomialCount input.source : ℝ)) * (input.Delta : ℝ)
  block_bound :
    ∃ C : ℝ, 0 < C ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C * (input.tupleArity : ℝ) * PCP.logNatSize input.source.subfieldCard
  /-- The exact Section 11 block `k+1`, transported through §8.7 and §8.5(2), is linear
  in the §9.4 input arity.  This is the block estimate used by the final theorem14
  left-alphabet calculation, where the existential displayed bound above is too weak
  to provide a global theorem14 constant. -/
  block_le_two_tupleArity : algorithm.params.block ≤ 2 * input.tupleArity
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * (input.Delta : ℝ) *
          Real.rpow (input.source.subfieldCard : ℝ) (c * (input.tupleArity : ℝ))
  /--
  Exact transported Lemma 8.3 left-degree count after Lemma 8.5(2):
  right-degree reduction multiplies the Hadamard left degree by `T(Delta)`.
  -/
  degLeft_le_T_mul_subfield_pow_add_two :
    ((algorithm.params.degLeft : ℕ) : ℝ) ≤
      ((profile.T input.Delta : ℕ) : ℝ) *
        Real.rpow (input.source.subfieldCard : ℝ) ((input.tupleArity : ℝ) + 2)
  degRight_bound :
    ∃ C : ℝ, 0 < C ∧ ((algorithm.params.degRight : ℕ) : ℝ) ≤ C * (input.Delta : ℝ)
  /-- The right-degree reduction step makes the right degree exactly `T(Δ)`. -/
  degRight_eq_T : algorithm.params.degRight = profile.T input.Delta
  deltaMin_bound :
    RMHadInnerDeltaBoundWitness algorithm.quality.deltaMin
      input.source.subfieldCard input.Delta
  listMax_polynomial : PolynomialListBoundWitness algorithm.quality.listMax.bound

/-- **Derived `∃ C c` projection of the §9.4 inner size bound.**  Recovers the existential
`size_bound` shape from the canonical `size_C`/`size_exponent`/`size_bound_canonical` data, as used
for example by `sizeProductRawBound`. -/
theorem Lemma94OutputProfiled.size_bound
    {profile : RightDegreeReductionProfile} {input : Lemma94InputProfiled profile}
    (out : Lemma94OutputProfiled profile input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((out.algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.rm.fieldCard : ℝ)
            (c * (rmHadMonomialCount input.source : ℝ)) * (input.Delta : ℝ) :=
  ⟨out.size_C, out.size_exponent, out.size_C_pos, out.size_exponent_nonneg,
    out.size_bound_canonical⟩

/-! ### §9.3 and §9.5 final statement records -/

/-- Pointwise witness form for the paper hypothesis
`log(k d) ≤ m^{o(1)}` used in Lemmas 9.3 and 9.5.  The asymptotic family-level
parameter selection in §9.6 proves such witnesses uniformly; the final construction
lemmas take the explicit bound rather than an informal `o(1)` statement. -/
structure SubpowerLogProductWitness (m k d : ℕ) where
  exponent : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_one : exponent < 1
  bound :
    PCP.logNatSize (Nat.max 2 (k * d)) ≤
      Real.rpow (Nat.max 2 m : ℝ) exponent

/-- Witness form for Lemma 9.3's displayed
`δ_min ≤ max {(d'k/|F|)^Ω(1), (d'Δ/|F|)^Ω(1),
  m^O(1)(1/|K|)^Ω(1), m^O(1)(d'/|F|)^Ω(1), (1/Δ)^Ω(1)}`. -/
structure FinalRMRRDeltaBoundWitness
    (deltaMin : ℝ) (decodingDegree tupleArity fieldCard subfieldCard dimension Delta : ℕ) where
  constant : ℝ
  fieldExponent : ℝ
  deltaExponent : ℝ
  subfieldExponent : ℝ
  degreeExponent : ℝ
  finalDeltaExponent : ℝ
  dimensionExponentK : ℝ
  dimensionExponentF : ℝ
  constant_pos : 0 < constant
  fieldExponent_pos : 0 < fieldExponent
  deltaExponent_pos : 0 < deltaExponent
  subfieldExponent_pos : 0 < subfieldExponent
  degreeExponent_pos : 0 < degreeExponent
  finalDeltaExponent_pos : 0 < finalDeltaExponent
  dimensionExponentK_nonneg : 0 ≤ dimensionExponentK
  dimensionExponentF_nonneg : 0 ≤ dimensionExponentF
  bound :
    deltaMin ≤ constant *
      max
        (Real.rpow
          (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ)) fieldExponent)
        (max
          (Real.rpow
            (((decodingDegree * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) deltaExponent)
          (max
            (Real.rpow (dimension : ℝ) dimensionExponentK *
              Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) subfieldExponent)
            (max
              (Real.rpow (dimension : ℝ) dimensionExponentF *
                Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) degreeExponent)
              (Real.rpow ((1 : ℝ) / (Delta : ℝ)) finalDeltaExponent))))

/-- Input side conditions for Lemma 9.3.  The polynomial `q` is the
paper's degree lower-bound polynomial, with arguments `(k, ceil_log d, Δ)`. -/
structure Lemma93FinalRMRRConstructionInput
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ) where
  sourceDomain : FunctionDomain
  source : ReedMullerDomainProfile
  subfieldCard : ℕ
  tupleArity : ℕ
  tupleCount : ℕ
  Delta : ℕ
  one_lt_subfieldCard : 1 < subfieldCard
  subfieldCard_le_fieldCard : subfieldCard ≤ source.fieldCard
  dimension_gt_four : 4 < source.dimension
  one_le_tupleArity : 1 ≤ tupleArity
  Delta_pos : 0 < Delta
  tupleArity_add_T_le_half_fieldCard :
    tupleArity + profile.T Delta ≤ source.fieldCard / 2
  decoding_condition :
    source.encodingDegree *
        q tupleArity (Nat.clog 2 (source.encodingDegree + 2)) Delta ≤
      source.decodingDegree
  log_kd_subpower :
    SubpowerLogProductWitness source.dimension tupleArity source.encodingDegree

/-- Output promised by Lemma 9.3: the final composed RM-RR
construction algorithm with depth `2`, degrees `T(Δ)^4` and `T(Δ)^2`, polynomial
list bound, and the displayed final RM-RR error witness. -/
structure Lemma93FinalRMRRConstructionOutput
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ)
    (input : Lemma93FinalRMRRConstructionInput profile q) where
  algorithm : RMRRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  target_fieldCard_eq : algorithm.target.fieldCard = input.source.fieldCard
  target_dimension_eq_encodingDegree :
    algorithm.target.dimension = algorithm.target.encodingDegree
  target_decodingDegree_le :
    algorithm.target.decodingDegree ≤ input.source.decodingDegree
  /-- **The §9.3-output target dimension `w` is at least `4` (paper: `w > 2`).**
  This is the lower bound on the §9.3-output RM dimension (the §9.2 power-reduced
  inner target dimension `w = 4·⌈log₂((k_in+1)·4b+1)⌉ ≥ 4`), exposing the dimension's
  positivity floor so the §9.4 Hadamard-arity budget can reason about `2^w` (via the
  central-binomial bound `binom(2w,w) ≥ 2^w`).  Note: the §9.3 output also carries the
  matching upper bound `target_dimension_bound`. -/
  target_dimension_ge_four : 4 ≤ algorithm.target.dimension
  /-- **Exact power-reduction lower bound on the §9.3-output target dimension `w`.**  The §9.3
  output is the §16 composition whose target is the §9.2 inner construction's target, whose
  dimension is pinned to the dim-`4b` power-reduction value `4·⌈log₂((k_in+1)·d_in+1)⌉` with
  `k_in = k + T(Δ)` (the §16 one-tuple inner arity) and `d_in = 4·⌈log₂((k+1)d+1)⌉` (the §9.1
  outer-target encoding degree, `d = input.source.encodingDegree`). This lower bound (the
  construction's `target_dimension_eq_powerReduction` as a `≤`, stated purely in `input` data) is
  what lets the §9.4 Hadamard-arity budget close `T(Δ)^4·k + 5 ≤ 2^w` via `Nat.le_pow_clog`
  (`2^w ≥ ((k_in+1)·d_in+1)^4`): see `theorem14`'s `hHadArity`. -/
  target_dimension_ge_powerReduction :
    4 * Nat.clog 2
        ((input.tupleArity + profile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1) ≤
      algorithm.target.dimension
  /-- **Exact power-reduction value of the §9.3-output target dimension `w`, as a family-uniform
  equality.**  The §9.2 inner construction's target dimension is pinned to the dim-`4b`
  power-reduction value `4·⌈log₂((k_in+1)·d_in+1)⌉` (`k_in = k + T(Δ)`,
  `d_in = 4·⌈log₂((k+1)d+1)⌉`); since the §16 composition's target is the inner target
  (`Lemma161CompositionOutput.target_eq`), the §9.3 output's `w` equals this value exactly (not just
  `≥`). The Theorem 14 size bound needs this family-uniform form to prove `w ≤ Kw·loglog n`;
  the per-instance `target_dimension_bound` carries a `.choose` constant `C` that is not
  family-uniform. -/
  target_dimension_eq_powerReduction :
    algorithm.target.dimension =
      4 * Nat.clog 2
        ((input.tupleArity + profile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1)
  target_dimension_bound :
    ∃ C : ℝ, 0 < C ∧
      (algorithm.target.dimension : ℝ) ≤
        C *
          (PCP.logNatSize (input.tupleArity + input.Delta + 2) +
            PCP.logNatSize
              (Nat.clog 2 (input.source.encodingDegree + 2) + 2))
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  depth_eq : algorithm.params.depth = 2
  degLeft_eq : algorithm.params.degLeft = profile.T input.Delta ^ (4 : ℕ)
  degRight_eq : algorithm.params.degRight = profile.T input.Delta ^ (2 : ℕ)
  size_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) η *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (4 : ℕ)
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.tupleArity + Nat.clog 2 (input.source.encodingDegree + 2) +
              input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.source.fieldCard
  deltaMin_bound :
    FinalRMRRDeltaBoundWitness algorithm.quality.deltaMin
      input.source.decodingDegree input.tupleArity input.source.fieldCard
      input.subfieldCard input.source.dimension input.Delta
  listMax_polynomial : PolynomialListBoundWitness algorithm.quality.listMax.bound

/-- Witness form for Lemma 9.5's displayed
`δ_min ≤ max {(1/|L|)^Ω(1), m^O(1)(d' k Δ/|F|)^Ω(1),
  m^O(1)(1/|K|)^Ω(1), (1/Δ)^Ω(1)}`. -/
structure FinalRMHadDeltaBoundWitness
    (deltaMin : ℝ) (subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ)
    where
  constant : ℝ
  subfieldLExponent : ℝ
  fieldExponent : ℝ
  subfieldKExponent : ℝ
  deltaExponent : ℝ
  dimensionExponentF : ℝ
  dimensionExponentK : ℝ
  constant_pos : 0 < constant
  subfieldLExponent_pos : 0 < subfieldLExponent
  fieldExponent_pos : 0 < fieldExponent
  subfieldKExponent_pos : 0 < subfieldKExponent
  deltaExponent_pos : 0 < deltaExponent
  dimensionExponentF_nonneg : 0 ≤ dimensionExponentF
  dimensionExponentK_nonneg : 0 ≤ dimensionExponentK
  bound :
    deltaMin ≤ constant *
      max
        (Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) subfieldLExponent)
        (max
          (Real.rpow (dimension : ℝ) dimensionExponentF *
            Real.rpow
              (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
              fieldExponent)
          (max
            (Real.rpow (dimension : ℝ) dimensionExponentK *
              Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) subfieldKExponent)
            (Real.rpow ((1 : ℝ) / (Delta : ℝ)) deltaExponent)))

/-- Input side conditions for Lemma 9.5.  The polynomial `q` is the
one produced by Lemma 9.3. -/
structure Lemma95FinalRMHadLRConstructionInput
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ) where
  sourceDomain : FunctionDomain
  source : RMHadamardDomainProfile
  subfieldKCard : ℕ
  tupleArity : ℕ
  tupleCount : ℕ
  Delta : ℕ
  subfieldL_prime : Nat.Prime source.subfieldCard
  one_lt_subfieldKCard : 1 < subfieldKCard
  subfieldK_le_fieldCard : subfieldKCard ≤ source.rm.fieldCard
  dimension_gt_four : 4 < source.rm.dimension
  one_le_tupleArity : 1 ≤ tupleArity
  Delta_pos : 0 < Delta
  tupleArity_add_T_le_half_fieldCard :
    tupleArity + profile.T Delta ≤ source.rm.fieldCard / 2
  decoding_condition :
    source.rm.encodingDegree *
        q tupleArity (Nat.clog 2 (source.rm.encodingDegree + 2)) Delta ≤
      source.rm.decodingDegree
  log_kd_subpower :
    SubpowerLogProductWitness source.rm.dimension tupleArity source.rm.encodingDegree

/-- Output promised by Lemma 9.5: an edge-reading bipartite
LDRC construction algorithm for the RM ⋄ Had domain, with left/right regular degrees,
the displayed size/block/alphabet-scale bounds, and polynomial list decoding. -/
structure Lemma95FinalRMHadLRConstructionOutput
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ)
    (input : Lemma95FinalRMHadLRConstructionInput profile q) where
  algorithm : EdgeReadingLDRCConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.tupleCount
  rightAlphabet_card_eq :
    ∀ tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
        algorithm.sourceDomain.Point,
      @Fintype.card (algorithm.instanceOf tuple).SigmaB.Decoded inferInstance =
        input.source.subfieldCard
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount +
            input.source.rm.fieldCard ^ input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.rm.fieldCard : ℝ)
            (c * ((input.source.rm.dimension + input.tupleArity + input.Delta +
              Nat.clog 2 (input.source.rm.encodingDegree + 2) : ℕ) : ℝ)) *
          Real.rpow (input.subfieldKCard : ℝ)
            (2 * (input.source.rm.dimension : ℝ))
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.block : ℕ) : ℝ) ≤
        C * Real.rpow (input.Delta : ℝ) c * (input.tupleArity : ℝ) *
          PCP.logNatSize input.source.subfieldCard
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degLeft : ℕ) : ℝ) ≤
        Real.rpow (input.source.subfieldCard : ℝ)
          (C * (input.tupleArity : ℝ) * Real.rpow (input.Delta : ℝ) c)
  degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((algorithm.params.degRight : ℕ) : ℝ) ≤
        C * Real.rpow (input.Delta : ℝ) c
  deltaMin_bound :
    FinalRMHadDeltaBoundWitness algorithm.quality.deltaMin
      input.source.subfieldCard input.source.rm.decodingDegree input.tupleArity
      input.Delta input.source.rm.fieldCard input.subfieldKCard input.source.rm.dimension
  listMax_polynomial : PolynomialListBoundWitness algorithm.quality.listMax.bound

/-! ### §9.4 analytic helper lemmas

These eight helpers carry the analytic content of the §9.4 absorption: converting the
`2·(1/|L|)^{1/6}` Had-LR threshold and the `1 / T(Δ)^{1-α}` degree term into the displayed
`max {(1/|L|)^{Ω(1)}, (1/Δ)^{Ω(1)}}` witness, the `l_max(δ) = (1/δ)·l_max(δ²) ≤ δ^{-O(1)}`
absorption, and the `|F|^{O(M)} = |L|^{O(M·τ)}` and `T(Δ) = Θ(Δ)` rewritings of the size and
degree bounds. -/

theorem sqrt_rpow_sixth (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.rpow x (1/6)) = Real.rpow x (1/12) := by
  rw [Real.sqrt_eq_rpow]
  rw [show Real.rpow x (1/6) = x ^ (1/6 : ℝ) from rfl, ← Real.rpow_mul hx]
  norm_num

theorem inv_T_pow_le (profile : RightDegreeReductionProfile) (Delta : ℕ)
    (hDelta : 1 ≤ Delta) (c : ℝ) (hc : 0 < c)
    (hcle : c * (Delta : ℝ) ≤ (profile.T Delta : ℝ)) :
    (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) ≤
      Real.rpow (1/c) (1 - profile.alpha) * Real.rpow ((1:ℝ)/(Delta:ℝ)) (1 - profile.alpha) := by
  have hαle : (0:ℝ) ≤ 1 - profile.alpha := by linarith [profile.alpha_lt_one]
  have hDpos : (0:ℝ) < (Delta:ℝ) := by exact_mod_cast (by omega : 0 < Delta)
  have hcD : (0:ℝ) < c * (Delta:ℝ) := by positivity
  have hTpos : (0:ℝ) < (profile.T Delta : ℝ) := lt_of_lt_of_le hcD hcle
  simp only [show ∀ (a b : ℝ), Real.rpow a b = a ^ b from fun _ _ => rfl]
  set β : ℝ := 1 - profile.alpha with hβ
  rw [← Real.mul_rpow (by positivity) (by positivity),
      show (1/c) * ((1:ℝ)/(Delta:ℝ)) = 1/(c*(Delta:ℝ)) by rw [div_mul_div_comm]; norm_num]
  rw [show (1:ℝ) / (profile.T Delta : ℝ) ^ β = (1 / (profile.T Delta : ℝ)) ^ β by
        rw [Real.div_rpow (by norm_num) (le_of_lt hTpos), Real.one_rpow]]
  apply Real.rpow_le_rpow (by positivity) _ hαle
  apply one_div_le_one_div_of_le hcD hcle

/-- The §9.4 `δ_min` witness: the right-degree-reduced
`max {√(2(1/|L|)^{1/6}), 1/T(Δ)^{1-α}}` admits the displayed
`max {(1/|L|)^{Ω(1)}, (1/Δ)^{Ω(1)}}` witness, with the explicit positive exponents
`1/12` and `1-α`. -/
def rmHadInnerDeltaWitness (profile : RightDegreeReductionProfile) (L Delta : ℕ)
    (hL : 1 < L) (hDelta : 1 ≤ Delta)
    (deltaMin : ℝ)
    (hdm : deltaMin =
      rightDegreeReductionDeltaMin profile Delta (2 * Real.rpow ((1:ℝ)/(L:ℝ)) (1/6))) :
    RMHadInnerDeltaBoundWitness deltaMin L Delta := by
  classical
  set c : ℝ := profile.T_theta_linear.choose with hcdef
  set Cval : ℝ := max (Real.sqrt 2) (Real.rpow (1/c) (1 - profile.alpha)) with hCval
  have hCval_pos : 0 < Cval := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hLpos : (0:ℝ) < (L:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hL)
  have hLbase : (0:ℝ) ≤ (1:ℝ)/(L:ℝ) := by positivity
  have hDpos : (0:ℝ) < (Delta:ℝ) := by exact_mod_cast (by omega : 0 < Delta)
  have hαpos : (0:ℝ) < 1 - profile.alpha := by linarith [profile.alpha_lt_one]
  refine
    { constant := Cval
      subfieldExponent := 1/12
      degreeExponent := 1 - profile.alpha
      constant_pos := hCval_pos
      subfieldExponent_pos := by norm_num
      degreeExponent_pos := hαpos
      bound := ?_ }
  obtain ⟨hc, _hC, hbound⟩ := profile.T_theta_linear.choose_spec.choose_spec
  have hcle := (hbound Delta hDelta).1
  rw [hdm, rightDegreeReductionDeltaMin]
  have hA : Real.sqrt (2 * Real.rpow ((1:ℝ)/(L:ℝ)) (1/6))
      = Real.sqrt 2 * Real.rpow ((1:ℝ)/(L:ℝ)) (1/12) := by
    rw [Real.sqrt_mul (by norm_num), sqrt_rpow_sixth _ hLbase]
  rw [hA]
  have hB := inv_T_pow_le profile Delta hDelta c hc hcle
  have hsubpow : (0:ℝ) ≤ Real.rpow ((1:ℝ)/(L:ℝ)) (1/12) := le_of_lt (Real.rpow_pos_of_pos (by positivity) _)
  have hdegpow : (0:ℝ) ≤ Real.rpow ((1:ℝ)/(Delta:ℝ)) (1 - profile.alpha) :=
    le_of_lt (Real.rpow_pos_of_pos (by positivity) _)
  have hmaxL : Real.rpow ((1:ℝ)/(L:ℝ)) (1/12) ≤
      max (Real.rpow ((1:ℝ)/(L:ℝ)) (1/12)) (Real.rpow ((1:ℝ)/(Delta:ℝ)) (1 - profile.alpha)) :=
    le_max_left _ _
  have hmaxD : Real.rpow ((1:ℝ)/(Delta:ℝ)) (1 - profile.alpha) ≤
      max (Real.rpow ((1:ℝ)/(L:ℝ)) (1/12)) (Real.rpow ((1:ℝ)/(Delta:ℝ)) (1 - profile.alpha)) :=
    le_max_right _ _
  apply max_le
  · calc Real.sqrt 2 * Real.rpow ((1:ℝ)/(L:ℝ)) (1/12)
        ≤ Cval * Real.rpow ((1:ℝ)/(L:ℝ)) (1/12) := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _) hsubpow
      _ ≤ Cval * max _ _ := by apply mul_le_mul_of_nonneg_left hmaxL (le_of_lt hCval_pos)
  · calc (1:ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha)
        ≤ Real.rpow (1/c) (1 - profile.alpha) * Real.rpow ((1:ℝ)/(Delta:ℝ)) (1 - profile.alpha) := hB
      _ ≤ Cval * Real.rpow ((1:ℝ)/(Delta:ℝ)) (1 - profile.alpha) := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) hdegpow
      _ ≤ Cval * max _ _ := by apply mul_le_mul_of_nonneg_left hmaxD (le_of_lt hCval_pos)

/-- Accessor: the §9.4 inner `δ_min` witness exposes subfield exponent `1/12`. -/
@[simp] theorem rmHadInnerDeltaWitness_subfieldExponent_eq
    (profile : RightDegreeReductionProfile) (L Delta : ℕ)
    (hL : 1 < L) (hDelta : 1 ≤ Delta) (deltaMin : ℝ)
    (hdm : deltaMin =
      rightDegreeReductionDeltaMin profile Delta (2 * Real.rpow ((1:ℝ)/(L:ℝ)) (1/6))) :
    (rmHadInnerDeltaWitness profile L Delta hL hDelta deltaMin hdm).subfieldExponent = 1/12 := rfl

/-- Accessor: the §9.4 inner `δ_min` witness exposes degree exponent `1 - α`. -/
@[simp] theorem rmHadInnerDeltaWitness_degreeExponent_eq
    (profile : RightDegreeReductionProfile) (L Delta : ℕ)
    (hL : 1 < L) (hDelta : 1 ≤ Delta) (deltaMin : ℝ)
    (hdm : deltaMin =
      rightDegreeReductionDeltaMin profile Delta (2 * Real.rpow ((1:ℝ)/(L:ℝ)) (1/6))) :
    (rmHadInnerDeltaWitness profile L Delta hL hDelta deltaMin hdm).degreeExponent
      = 1 - profile.alpha := rfl

/-- The §9.4 `l_max` absorption: the right-degree-reduced
`(1/δ)·l_max(δ²)` of the `2/δ³` Had-LR list size is the polynomial `2·(1/δ)^7`. -/
def listMax_helper (lMaxOut : ℝ → ℝ)
    (heq : ∀ δ : ℝ, lMaxOut δ = rightDegreeReductionListMax twoOverDeltaCubedListMax δ) :
    PolynomialListBoundWitness lMaxOut where
  constant := 2
  exponent := 7
  constant_pos := by norm_num
  exponent_nonneg := by norm_num
  bound := by
    intro δ hδ _hδ_lt
    rw [heq δ]
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    rw [rightDegreeReductionListMax, twoOverDeltaCubedListMax]
    have hrpow : Real.rpow (PCP.inverseErrorScale δ) (7 : ℝ)
        = (PCP.inverseErrorScale δ) ^ (7 : ℕ) := Real.rpow_natCast _ 7
    rw [hrpow]
    unfold PCP.inverseErrorScale
    rw [div_pow]; field_simp; norm_num

/-- The §9.4 `block` bound: `O(k+1)·log|L|` absorbs into
`O(k)·log|L|` using `k ≥ 1`. -/
theorem block_helper (block k : ℕ) (fieldCard : ℕ) (C : ℝ)
    (hC : 0 < C) (hk : 1 ≤ k)
    (hbound : ((block : ℕ) : ℝ) ≤ C * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize fieldCard) :
    ∃ C' : ℝ, 0 < C' ∧
      ((block : ℕ) : ℝ) ≤ C' * (k : ℝ) * PCP.logNatSize fieldCard := by
  refine ⟨2 * C, by positivity, ?_⟩
  have hlog : 0 ≤ PCP.logNatSize fieldCard := le_of_lt (logNatSize_pos fieldCard)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
  calc ((block : ℕ) : ℝ) ≤ C * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize fieldCard := hbound
    _ ≤ C * (2 * (k : ℝ)) * PCP.logNatSize fieldCard := by
        apply mul_le_mul_of_nonneg_right _ hlog
        apply mul_le_mul_of_nonneg_left hk1 (le_of_lt hC)
    _ = 2 * C * (k : ℝ) * PCP.logNatSize fieldCard := by ring

/-- The §9.4 `degRight = O(Δ)` bound: `T(Δ) ≤ C·Δ` from
`T(Δ) = Θ(Δ)`. -/
theorem degRight_helper (profile : RightDegreeReductionProfile) (Delta : ℕ)
    (hDelta : 0 < Delta) :
    ∃ C : ℝ, 0 < C ∧ ((profile.T Delta : ℕ) : ℝ) ≤ C * (Delta : ℝ) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := profile.T_theta_linear
  exact ⟨C, hC, (hbound Delta (by omega)).2⟩

/-- The §9.4 `size` bridge: chaining `size₃ ≤ C₅·Δ·size₂` with
`size₂ ≤ C₃·N·|L|^{c₃·M·τ}` and `|F| = |L|^τ` rewrites into `N·|F|^{O(M)}·Δ`. -/
theorem size_bridge (sizeOut sizeBase N L F M τ : ℕ)
    (C5 c3 C3 : ℝ) (hC5 : 0 < C5) (hC3 : 0 < C3) (hc3 : 0 ≤ c3)
    (hL : 1 < L) (Delta : ℕ)
    (hFpow : (F : ℝ) = (L : ℝ) ^ τ)
    (h85 : ((sizeOut : ℕ) : ℝ) ≤ C5 * (Delta : ℝ) * ((sizeBase : ℕ) : ℝ))
    (h83 : ((sizeBase : ℕ) : ℝ) ≤ C3 * (N : ℝ) * Real.rpow (L : ℝ) (c3 * ((M * τ : ℕ) : ℝ))) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((sizeOut : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (F : ℝ) (c * (M : ℝ)) * (Delta : ℝ) := by
  have hLpos : (0:ℝ) < (L:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hL)
  have hpow : Real.rpow (L : ℝ) (c3 * ((M * τ : ℕ) : ℝ)) = Real.rpow (F : ℝ) (c3 * (M : ℝ)) := by
    simp only [show ∀ (a b : ℝ), Real.rpow a b = a ^ b from fun _ _ => rfl]
    rw [hFpow, ← Real.rpow_natCast (L:ℝ) τ, ← Real.rpow_mul (le_of_lt hLpos)]
    congr 1; push_cast; ring
  refine ⟨C5 * C3, c3, by positivity, hc3, ?_⟩
  calc ((sizeOut : ℕ) : ℝ)
      ≤ C5 * (Delta : ℝ) * ((sizeBase : ℕ) : ℝ) := h85
    _ ≤ C5 * (Delta : ℝ) * (C3 * (N : ℝ) * Real.rpow (L : ℝ) (c3 * ((M * τ : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left h83; positivity
    _ = C5 * C3 * (N : ℝ) * Real.rpow (F : ℝ) (c3 * (M : ℝ)) * (Delta : ℝ) := by
        rw [hpow]; ring

/-- **Data form of `size_bridge`.**  Returns the canonical `size_C = C5·C3`, `size_exponent = c3`
witnesses and the size bound separately (not `∃`-packed), so the §9.4 output's canonical
`size_C`/`size_exponent`/`size_bound_canonical` fields can be populated while keeping the chosen
exponent `c3` accessible for the downstream balanced cap. -/
theorem size_bridge_data (sizeOut sizeBase N L F M τ : ℕ)
    (C5 c3 C3 : ℝ) (hC5 : 0 < C5) (hC3 : 0 < C3) (hc3 : 0 ≤ c3)
    (hL : 1 < L) (Delta : ℕ)
    (hFpow : (F : ℝ) = (L : ℝ) ^ τ)
    (h85 : ((sizeOut : ℕ) : ℝ) ≤ C5 * (Delta : ℝ) * ((sizeBase : ℕ) : ℝ))
    (h83 : ((sizeBase : ℕ) : ℝ) ≤ C3 * (N : ℝ) * Real.rpow (L : ℝ) (c3 * ((M * τ : ℕ) : ℝ))) :
    0 < C5 * C3 ∧ 0 ≤ c3 ∧
      ((sizeOut : ℕ) : ℝ) ≤
        (C5 * C3) * (N : ℝ) * Real.rpow (F : ℝ) (c3 * (M : ℝ)) * (Delta : ℝ) := by
  have hLpos : (0:ℝ) < (L:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hL)
  have hpow : Real.rpow (L : ℝ) (c3 * ((M * τ : ℕ) : ℝ)) = Real.rpow (F : ℝ) (c3 * (M : ℝ)) := by
    simp only [show ∀ (a b : ℝ), Real.rpow a b = a ^ b from fun _ _ => rfl]
    rw [hFpow, ← Real.rpow_natCast (L:ℝ) τ, ← Real.rpow_mul (le_of_lt hLpos)]
    congr 1; push_cast; ring
  refine ⟨by positivity, hc3, ?_⟩
  calc ((sizeOut : ℕ) : ℝ)
      ≤ C5 * (Delta : ℝ) * ((sizeBase : ℕ) : ℝ) := h85
    _ ≤ C5 * (Delta : ℝ) * (C3 * (N : ℝ) * Real.rpow (L : ℝ) (c3 * ((M * τ : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left h83; positivity
    _ = C5 * C3 * (N : ℝ) * Real.rpow (F : ℝ) (c3 * (M : ℝ)) * (Delta : ℝ) := by
        rw [hpow]; ring

/-- The §9.4 `degLeft` bridge: `T(Δ)·degleft₂` with
`degleft₂ ≤ C₃·|L|^{c₃·k}` and `T(Δ) ≤ CT·Δ` rewrites into `Δ·|L|^{O(k)}`. -/
theorem degLeft_bridge (dlOut dlBase L T k : ℕ) (Delta : ℕ) (CT C3 c3 : ℝ)
    (hCT : 0 < CT) (hC3 : 0 < C3) (hc3 : 0 ≤ c3) (hL : 1 < L)
    (hdlOut : ((dlOut:ℕ):ℝ) = (T:ℝ) * ((dlBase:ℕ):ℝ))
    (hTle : ((T:ℕ):ℝ) ≤ CT * (Delta:ℝ))
    (h83 : ((dlBase:ℕ):ℝ) ≤ C3 * Real.rpow (L:ℝ) (c3 * (k:ℝ))) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((dlOut:ℕ):ℝ) ≤ C * (Delta:ℝ) * Real.rpow (L:ℝ) (c * (k:ℝ)) := by
  have hLpos : (0:ℝ) < (L:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hL)
  have hpowpos : (0:ℝ) < Real.rpow (L:ℝ) (c3 * (k:ℝ)) := Real.rpow_pos_of_pos hLpos _
  have hTnn : (0:ℝ) ≤ (T:ℝ) := by positivity
  have hDnn : (0:ℝ) ≤ (Delta:ℝ) := by positivity
  refine ⟨CT * C3, c3, by positivity, hc3, ?_⟩
  rw [hdlOut]
  calc (T:ℝ) * ((dlBase:ℕ):ℝ)
      ≤ (CT * (Delta:ℝ)) * (C3 * Real.rpow (L:ℝ) (c3 * (k:ℝ))) := by
        apply mul_le_mul hTle h83 (by positivity) (by positivity)
    _ = CT * C3 * (Delta:ℝ) * Real.rpow (L:ℝ) (c3 * (k:ℝ)) := by ring

/-! ### §9.1 outer RM-RR assembly helper lemmas

Each helper carries the analytic content of one §9.1 output bound, *derived* from the
chained §8 outputs (never carried as input data). -/

/-- The §9.1 `l_max` composition: the three right-degree/switch
list-size foldings `l_{i+1}(δ) = (1/δ)·l_i(δ²)` applied to the `2/δ` RM-LR list size of
Lemma 8.2 land on `l_max,5(δ) = 2/δ^15`. -/
theorem lemma91_listMax_eq (l₅ l₄ l₃ l₂ : ℝ → ℝ)
    (h5 : ∀ δ : ℝ, l₅ δ = rightDegreeReductionListMax l₄ δ)
    (h4 : ∀ δ : ℝ, l₄ δ = rightDegreeReductionListMax l₃ δ)
    (h3 : ∀ δ : ℝ, l₃ δ = rightDegreeReductionListMax l₂ δ)
    (h2 : ∀ δ : ℝ, l₂ δ = twoOverDeltaListMax δ) :
    ∀ δ : ℝ, l₅ δ = 2 / δ ^ (15 : ℕ) := by
  intro δ
  rw [h5 δ, rightDegreeReductionListMax, h4 _, rightDegreeReductionListMax, h3 _,
      rightDegreeReductionListMax, h2 _, twoOverDeltaListMax]
  rcases eq_or_ne δ 0 with hδ | hδ
  · simp [hδ]
  · field_simp

/-- `√(max u v) = max (√u) (√v)`. -/
theorem sqrt_max (u v : ℝ) :
    Real.sqrt (max u v) = max (Real.sqrt u) (Real.sqrt v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt h)]
  · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt h)]

/-- Four nested square roots equal the `1/16`-th power. -/
theorem sqrt_iterate_four (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt r))) = Real.rpow r (1 / 16) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hr, ← Real.rpow_mul hr, ← Real.rpow_mul hr]
  norm_num

/-- Three nested square roots equal the `1/8`-th power. -/
theorem sqrt_iterate_three (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt (Real.sqrt (Real.sqrt r)) = Real.rpow r (1 / 8) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hr, ← Real.rpow_mul hr]
  norm_num

/-- Two nested square roots equal the `1/4`-th power. -/
theorem sqrt_iterate_two (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt (Real.sqrt r) = Real.rpow r (1 / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hr]
  norm_num

/-- The §9.1 ratio bound: for `1 ≤ k ≤ |F|/2`, the Lemma 8.2
first-branch ratio `d'(k+1)/(|F|-k)` is within a factor `4` of `d'k/|F|`. -/
theorem ratio_bound_91 (d' k F : ℕ) (hk : 1 ≤ k) (hkF : k ≤ F / 2) (hF : 2 ≤ F) :
    (((d' * (k + 1) : ℕ) : ℝ) / ((F - k : ℕ) : ℝ)) ≤ 4 * (((d' * k : ℕ) : ℝ) / (F : ℝ)) := by
  have hFkpos : 0 < F - k := by omega
  have hFpos : 0 < F := by omega
  rw [div_le_iff₀ (by exact_mod_cast hFkpos), mul_comm (4 : ℝ), mul_assoc, div_mul_eq_mul_div,
      le_div_iff₀ (by exact_mod_cast hFpos)]
  have hFk2 : 2 * (F - k) ≥ F := by omega
  have hstep1 : (k + 1) * F ≤ 2 * k * F := by nlinarith [hk, hFpos]
  have hstep2 : 2 * k * F ≤ k * 4 * (F - k) := by nlinarith [hFk2, Nat.zero_le k]
  have h1 : (d' * (k + 1) : ℕ) * F ≤ d' * k * 4 * (F - k) := by
    calc (d' * (k + 1)) * F = d' * ((k + 1) * F) := by ring
      _ ≤ d' * (2 * k * F) := Nat.mul_le_mul_left d' hstep1
      _ ≤ d' * (k * 4 * (F - k)) := Nat.mul_le_mul_left d' hstep2
      _ = d' * k * 4 * (F - k) := by ring
  calc (((d' * (k + 1) : ℕ) : ℝ)) * (F : ℝ) = (((d' * (k + 1)) * F : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (((d' * k * 4 * (F - k)) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((d' * k : ℕ) : ℝ) * (4 * ((F - k : ℕ) : ℝ)) := by push_cast; ring

/-- §9.1 `δ_min` **A-term** bound: the iterated-`√` first branch
`√√√(√ratio)` = `ratio^{1/16}` is at most `4^{1/16}·(d'k/|F|)^{1/16}`, given the ratio bound
`ratio ≤ 4·(d'k/|F|)` (`ratio_bound_91`). -/
theorem A_term_bound (ratio X : ℝ) (hr : 0 ≤ ratio) (hX : 0 ≤ X) (hle : ratio ≤ 4 * X) :
    Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ratio)))
      ≤ Real.rpow 4 (1 / 16) * Real.rpow X (1 / 16) := by
  rw [sqrt_iterate_four ratio hr]
  calc Real.rpow ratio (1 / 16) ≤ Real.rpow (4 * X) (1 / 16) :=
        Real.rpow_le_rpow hr hle (by norm_num)
    _ = Real.rpow 4 (1 / 16) * Real.rpow X (1 / 16) := Real.mul_rpow (by norm_num) hX


/-- `(S^2)^e = S^(2e)` for `S > 0` (rpow form). -/
theorem rpow_sq_mul (S : ℝ) (hS : 0 < S) (e : ℝ) :
    Real.rpow (S ^ (2 : ℕ)) e = Real.rpow S (2 * e) := by
  simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
  rw [← Real.rpow_natCast S 2, ← Real.rpow_mul (le_of_lt hS)]
  norm_num

/-- `S · S^e = S^(e+1)` for `S > 0` (rpow form). -/
theorem rpow_mul_one (S : ℝ) (hS : 0 < S) (e : ℝ) :
    S * Real.rpow S e = Real.rpow S (e + 1) := by
  simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
  rw [Real.rpow_add hS, Real.rpow_one]; ring

/-- The §9.1 target dimension lower bound `m̃ = 4·⌈log((k+1)d+1)⌉ ≥ 4`: `⌈log_2((k+1)d+1)⌉ ≥ 1`
since `(k+1)d ≥ 1`. -/
theorem powerReductionTargetDimension_ge_four
    (D₁ : ReedMullerDomainProfile) (hdim : 4 ≤ D₁.dimension)
    (hpos : 1 ≤ D₁.encodingDegree) :
    4 ≤ powerReductionTargetDimension D₁ := by
  unfold powerReductionTargetDimension
  have hclog : 1 ≤ Nat.clog 2 (D₁.encodingDegree + 1) :=
    Nat.clog_pos (by norm_num) (by omega)
  calc 4 = 4 * 1 := by ring
    _ ≤ D₁.dimension * Nat.clog 2 (D₁.encodingDegree + 1) :=
        Nat.mul_le_mul hdim hclog

/-- The §9.1 `size` bridge: chaining the two right-degree
size foldings `size₅ ≤ C₅·Δ·size₄`, `size₃ ≤ C₃·Δ·size₂` (with `size₄ = size₃`,
`size₂ = size₁`) against the Lemma 8.2 base `size₁ ≤ C₂·(N+|F|^m)·|F|^{c}·|K|^{2m}` yields
`size₅ ≤ C·(N+|F|^m)·|F|^c·|K|^{2m}·Δ²`. -/
theorem lemma91_size_bridge
    (size₅ size₄ size₃ size₂ size₁ N Fcard subCard dim : ℕ) (Delta : ℕ)
    (C₅ C₃ C₂ c : ℝ) (hC₅ : 0 < C₅) (hC₃ : 0 < C₃) (hC₂ : 0 < C₂) (hc : 0 ≤ c)
    (h₅ : ((size₅ : ℕ) : ℝ) ≤ C₅ * (Delta : ℝ) * (size₄ : ℝ))
    (h₄ : size₄ = size₃)
    (h₃ : ((size₃ : ℕ) : ℝ) ≤ C₃ * (Delta : ℝ) * (size₂ : ℝ))
    (h₂ : size₂ = size₁)
    (h₁ : ((size₁ : ℕ) : ℝ) ≤
      C₂ * (((N + Fcard ^ dim : ℕ) : ℝ)) * Real.rpow (Fcard : ℝ) c *
        Real.rpow (subCard : ℝ) (2 * (dim : ℝ))) :
    ∃ C c' : ℝ, 0 < C ∧ 0 ≤ c' ∧
      ((size₅ : ℕ) : ℝ) ≤
        C * (((N + Fcard ^ dim : ℕ) : ℝ)) * Real.rpow (Fcard : ℝ) c' *
          Real.rpow (subCard : ℝ) (2 * (dim : ℝ)) * (Delta : ℝ) ^ (2 : ℕ) := by
  refine ⟨C₅ * C₃ * C₂, c, by positivity, hc, ?_⟩
  have hrFc : (0:ℝ) ≤ Real.rpow (Fcard : ℝ) c := Real.rpow_nonneg (by positivity) _
  have hrSub : (0:ℝ) ≤ Real.rpow (subCard : ℝ) (2 * (dim : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  have hDnn : (0:ℝ) ≤ (Delta : ℝ) := by positivity
  calc ((size₅ : ℕ) : ℝ)
      ≤ C₅ * (Delta : ℝ) * (size₄ : ℝ) := h₅
    _ = C₅ * (Delta : ℝ) * (size₃ : ℝ) := by rw [h₄]
    _ ≤ C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) * (size₂ : ℝ)) := by
        gcongr
    _ = C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) * (size₁ : ℝ)) := by rw [h₂]
    _ ≤ C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) *
          (C₂ * (((N + Fcard ^ dim : ℕ) : ℝ)) * Real.rpow (Fcard : ℝ) c *
            Real.rpow (subCard : ℝ) (2 * (dim : ℝ)))) := by
        gcongr
    _ = C₅ * C₃ * C₂ * (((N + Fcard ^ dim : ℕ) : ℝ)) * Real.rpow (Fcard : ℝ) c *
          Real.rpow (subCard : ℝ) (2 * (dim : ℝ)) * (Delta : ℝ) ^ (2 : ℕ) := by ring

/-- Monotonicity of a triple product of nonnegatives: `a·b·c ≤ A·B·C` from termwise
`a ≤ A`, `b ≤ B`, `c ≤ C` (used to fold the three size-bridge constants `C₅·C₃·C₂` into their
family-uniform upper bounds `B₅·B₃·B₂base`). -/
theorem sizeBridge_mul_three_le {a b c A B C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) :
    a * b * c ≤ A * B * C := by
  have hAB : a * b ≤ A * B := mul_le_mul hA hB hb (le_trans ha hA)
  exact mul_le_mul hAB hC hc (le_trans (mul_nonneg ha hb) hAB)

/-- The §9.1 `size` bridge — capped form: same as `lemma91_size_bridge` but carries
the §10-base field-exponent cap `c ≤ 6` onto the produced witness `c' = c`.  Because the bound
chooses `c' := c` (no inflation), the cap is preserved verbatim; this is the form that feeds
`cOuter ≤ 12` into the `b1` budget of the Theorem 14 size bound.  The three input constants are
additionally folded into family-uniform upper bounds (`C₅ ≤ B₅`, `C₃ ≤ B₃`, `C₂ ≤ B₂base`),
producing the output bound `C ≤ B₅·B₃·B₂base`. -/
theorem lemma91_size_bridge_capped
    (size₅ size₄ size₃ size₂ size₁ N Fcard subCard dim : ℕ) (Delta : ℕ)
    (C₅ C₃ C₂ c : ℝ) (hC₅ : 0 < C₅) (hC₃ : 0 < C₃) (hC₂ : 0 < C₂) (hc : 0 ≤ c)
    (hccap : c ≤ 6)
    (B₅ B₃ B₂base : ℝ) (hC₅bd : C₅ ≤ B₅) (hC₃bd : C₃ ≤ B₃) (hC₂bd : C₂ ≤ B₂base)
    (h₅ : ((size₅ : ℕ) : ℝ) ≤ C₅ * (Delta : ℝ) * (size₄ : ℝ))
    (h₄ : size₄ = size₃)
    (h₃ : ((size₃ : ℕ) : ℝ) ≤ C₃ * (Delta : ℝ) * (size₂ : ℝ))
    (h₂ : size₂ = size₁)
    (h₁ : ((size₁ : ℕ) : ℝ) ≤
      C₂ * (((N + Fcard ^ dim : ℕ) : ℝ)) * Real.rpow (Fcard : ℝ) c *
        Real.rpow (subCard : ℝ) (2 * (dim : ℝ))) :
    ∃ C c' : ℝ, 0 < C ∧ 0 ≤ c' ∧ c' ≤ 6 ∧
      C ≤ B₅ * B₃ * B₂base ∧
      ((size₅ : ℕ) : ℝ) ≤
        C * (((N + Fcard ^ dim : ℕ) : ℝ)) * Real.rpow (Fcard : ℝ) c' *
          Real.rpow (subCard : ℝ) (2 * (dim : ℝ)) * (Delta : ℝ) ^ (2 : ℕ) := by
  -- `lemma91_size_bridge` returns `c' = c` literally; reconstruct the witness directly (same
  -- `C₅·C₃·C₂`, `c`) so the cap `c ≤ 6` survives.
  refine ⟨C₅ * C₃ * C₂, c, by positivity, hc, hccap,
    sizeBridge_mul_three_le hC₅.le hC₃.le hC₂.le hC₅bd hC₃bd hC₂bd, ?_⟩
  have hrFc : (0:ℝ) ≤ Real.rpow (Fcard : ℝ) c := Real.rpow_nonneg (by positivity) _
  have hrSub : (0:ℝ) ≤ Real.rpow (subCard : ℝ) (2 * (dim : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  have hDnn : (0:ℝ) ≤ (Delta : ℝ) := by positivity
  calc ((size₅ : ℕ) : ℝ)
      ≤ C₅ * (Delta : ℝ) * (size₄ : ℝ) := h₅
    _ = C₅ * (Delta : ℝ) * (size₃ : ℝ) := by rw [h₄]
    _ ≤ C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) * (size₂ : ℝ)) := by gcongr
    _ = C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) * (size₁ : ℝ)) := by rw [h₂]
    _ ≤ C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) *
          (C₂ * (((N + Fcard ^ dim : ℕ) : ℝ)) * Real.rpow (Fcard : ℝ) c *
            Real.rpow (subCard : ℝ) (2 * (dim : ℝ)))) := by gcongr
    _ = C₅ * C₃ * C₂ * (((N + Fcard ^ dim : ℕ) : ℝ)) * Real.rpow (Fcard : ℝ) c *
          Real.rpow (subCard : ℝ) (2 * (dim : ℝ)) * (Delta : ℝ) ^ (2 : ℕ) := by ring

/-- The §9.2 `size` bridge: chaining the two right-degree
size foldings `size₅ ≤ C₅·Δ·size₄`, `size₃ ≤ C₃·Δ·size₂` (with `size₄ = size₃`,
`size₂ = size₁`) against the *leaner* Lemma 8.1 base `size₁ ≤ C₂·N·|F|^{c·m}` (no subfield
factor, no `|F|^m` sum term) yields `size₅ ≤ C·N·|F|^{c·m}·Δ²`. -/
theorem lemma92_size_bridge
    (size₅ size₄ size₃ size₂ size₁ N Fcard dim : ℕ) (Delta : ℕ)
    (C₅ C₃ C₂ c : ℝ) (hC₅ : 0 < C₅) (hC₃ : 0 < C₃) (hC₂ : 0 < C₂) (hc : 0 ≤ c)
    (h₅ : ((size₅ : ℕ) : ℝ) ≤ C₅ * (Delta : ℝ) * (size₄ : ℝ))
    (h₄ : size₄ = size₃)
    (h₃ : ((size₃ : ℕ) : ℝ) ≤ C₃ * (Delta : ℝ) * (size₂ : ℝ))
    (h₂ : size₂ = size₁)
    (h₁ : ((size₁ : ℕ) : ℝ) ≤
      C₂ * (N : ℝ) * Real.rpow (Fcard : ℝ) (c * (dim : ℝ))) :
    ∃ C c' : ℝ, 0 < C ∧ 0 ≤ c' ∧
      ((size₅ : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (Fcard : ℝ) (c' * (dim : ℝ)) * (Delta : ℝ) ^ (2 : ℕ) := by
  refine ⟨C₅ * C₃ * C₂, c, by positivity, hc, ?_⟩
  have hrFc : (0:ℝ) ≤ Real.rpow (Fcard : ℝ) (c * (dim : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hNnn : (0:ℝ) ≤ (N : ℝ) := by positivity
  have hDnn : (0:ℝ) ≤ (Delta : ℝ) := by positivity
  calc ((size₅ : ℕ) : ℝ)
      ≤ C₅ * (Delta : ℝ) * (size₄ : ℝ) := h₅
    _ = C₅ * (Delta : ℝ) * (size₃ : ℝ) := by rw [h₄]
    _ ≤ C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) * (size₂ : ℝ)) := by gcongr
    _ = C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) * (size₁ : ℝ)) := by rw [h₂]
    _ ≤ C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) *
          (C₂ * (N : ℝ) * Real.rpow (Fcard : ℝ) (c * (dim : ℝ)))) := by gcongr
    _ = C₅ * C₃ * C₂ * (N : ℝ) * Real.rpow (Fcard : ℝ) (c * (dim : ℝ)) *
          (Delta : ℝ) ^ (2 : ℕ) := by ring

/-- The §9.2 `size` bridge — capped form: same as `lemma92_size_bridge` but carries a
field-exponent cap `c ≤ cap` (the Hadamard-base size exponent) onto the produced witness `c' = c`.
Because the bound chooses `c' := c` (no inflation), the cap is preserved verbatim; this is the
form that feeds `cInner ≤ cap` into the `b5` budget of the Theorem 14 size bound. -/
theorem lemma92_size_bridge_capped
    (size₅ size₄ size₃ size₂ size₁ N Fcard dim : ℕ) (Delta : ℕ)
    (C₅ C₃ C₂ c cap : ℝ) (hC₅ : 0 < C₅) (hC₃ : 0 < C₃) (hC₂ : 0 < C₂) (hc : 0 ≤ c)
    (hccap : c ≤ cap)
    (B₅ B₃ B₂base : ℝ) (hC₅bd : C₅ ≤ B₅) (hC₃bd : C₃ ≤ B₃) (hC₂bd : C₂ ≤ B₂base)
    (h₅ : ((size₅ : ℕ) : ℝ) ≤ C₅ * (Delta : ℝ) * (size₄ : ℝ))
    (h₄ : size₄ = size₃)
    (h₃ : ((size₃ : ℕ) : ℝ) ≤ C₃ * (Delta : ℝ) * (size₂ : ℝ))
    (h₂ : size₂ = size₁)
    (h₁ : ((size₁ : ℕ) : ℝ) ≤
      C₂ * (N : ℝ) * Real.rpow (Fcard : ℝ) (c * (dim : ℝ))) :
    ∃ C c' : ℝ, 0 < C ∧ 0 ≤ c' ∧ c' ≤ cap ∧
      C ≤ B₅ * B₃ * B₂base ∧
      ((size₅ : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (Fcard : ℝ) (c' * (dim : ℝ)) * (Delta : ℝ) ^ (2 : ℕ) := by
  refine ⟨C₅ * C₃ * C₂, c, by positivity, hc, hccap,
    sizeBridge_mul_three_le hC₅.le hC₃.le hC₂.le hC₅bd hC₃bd hC₂bd, ?_⟩
  have hrFc : (0:ℝ) ≤ Real.rpow (Fcard : ℝ) (c * (dim : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hNnn : (0:ℝ) ≤ (N : ℝ) := by positivity
  have hDnn : (0:ℝ) ≤ (Delta : ℝ) := by positivity
  calc ((size₅ : ℕ) : ℝ)
      ≤ C₅ * (Delta : ℝ) * (size₄ : ℝ) := h₅
    _ = C₅ * (Delta : ℝ) * (size₃ : ℝ) := by rw [h₄]
    _ ≤ C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) * (size₂ : ℝ)) := by gcongr
    _ = C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) * (size₁ : ℝ)) := by rw [h₂]
    _ ≤ C₅ * (Delta : ℝ) * (C₃ * (Delta : ℝ) *
          (C₂ * (N : ℝ) * Real.rpow (Fcard : ℝ) (c * (dim : ℝ)))) := by gcongr
    _ = C₅ * C₃ * C₂ * (N : ℝ) * Real.rpow (Fcard : ℝ) (c * (dim : ℝ)) *
          (Delta : ℝ) ^ (2 : ℕ) := by ring

/-- The §9.1 `block` bridge: the final block
`block₅ = T(Δ)·block₂` with `block₂ ≤ C₂·((k+1)d)^{c₂·m̃}·log|F|` (Lemma 8.4 power-reduction
block) and `T(Δ) ≤ CT·Δ` absorbs into `poly(k,d,Δ)·log|F|`, using
`(k+1)d ≤ (1+k+d+Δ)²` and `Δ ≤ 1+k+d+Δ`. -/
theorem lemma91_block_bridge (block₅ T block₂ k d dim Delta Fcard : ℕ) (C₂ CT c₂ : ℝ)
    (hC₂ : 0 < C₂) (hCT : 0 < CT) (hc₂ : 0 ≤ c₂)
    (hb5 : ((block₅ : ℕ) : ℝ) = (T : ℝ) * (block₂ : ℝ))
    (hTle : ((T : ℕ) : ℝ) ≤ CT * (Delta : ℝ))
    (hb2 : ((block₂ : ℕ) : ℝ) ≤ C₂ * Real.rpow (((k + 1) * d : ℕ) : ℝ) (c₂ * (dim : ℝ)) *
      PCP.logNatSize Fcard) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((block₅ : ℕ) : ℝ) ≤ C *
        Real.rpow ((1 + k + d + Delta : ℕ) : ℝ) c * PCP.logNatSize Fcard := by
  have hlog : 0 ≤ PCP.logNatSize Fcard := le_of_lt (logNatSize_pos Fcard)
  have hSpos : (0 : ℝ) < ((1 + k + d + Delta : ℕ) : ℝ) := by positivity
  set S : ℝ := ((1 + k + d + Delta : ℕ) : ℝ) with hS
  have hbasele : (((k + 1) * d : ℕ) : ℝ) ≤ S ^ (2 : ℕ) := by
    have h : ((k + 1) * d : ℕ) ≤ (1 + k + d + Delta) ^ 2 := by
      nlinarith [Nat.zero_le k, Nat.zero_le d, Nat.zero_le Delta]
    rw [hS]
    calc (((k + 1) * d : ℕ) : ℝ) ≤ (((1 + k + d + Delta) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
      _ = ((1 + k + d + Delta : ℕ) : ℝ) ^ (2 : ℕ) := by push_cast; ring
  have hrpowle : Real.rpow (((k + 1) * d : ℕ) : ℝ) (c₂ * (dim : ℝ)) ≤
      Real.rpow S (2 * c₂ * (dim : ℝ)) := by
    calc Real.rpow (((k + 1) * d : ℕ) : ℝ) (c₂ * (dim : ℝ))
        ≤ Real.rpow (S ^ (2 : ℕ)) (c₂ * (dim : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbasele (by positivity)
      _ = Real.rpow S (2 * (c₂ * (dim : ℝ))) := rpow_sq_mul S hSpos _
      _ = Real.rpow S (2 * c₂ * (dim : ℝ)) := by ring_nf
  have hDle : (Delta : ℝ) ≤ S := by
    rw [hS]; exact_mod_cast (by omega : Delta ≤ 1 + k + d + Delta)
  refine ⟨CT * C₂, 2 * c₂ * (dim : ℝ) + 1, by positivity, by positivity, ?_⟩
  rw [hb5]
  have hb2' : ((block₂ : ℕ) : ℝ) ≤
      C₂ * Real.rpow S (2 * c₂ * (dim : ℝ)) * PCP.logNatSize Fcard := by
    calc ((block₂ : ℕ) : ℝ)
        ≤ C₂ * Real.rpow (((k + 1) * d : ℕ) : ℝ) (c₂ * (dim : ℝ)) *
            PCP.logNatSize Fcard := hb2
      _ ≤ C₂ * Real.rpow S (2 * c₂ * (dim : ℝ)) * PCP.logNatSize Fcard := by gcongr
  calc (T : ℝ) * (block₂ : ℝ)
      ≤ (CT * (Delta : ℝ)) *
          (C₂ * Real.rpow S (2 * c₂ * (dim : ℝ)) * PCP.logNatSize Fcard) := by
        apply mul_le_mul hTle hb2' (by positivity) (by positivity)
    _ ≤ (CT * S) *
          (C₂ * Real.rpow S (2 * c₂ * (dim : ℝ)) * PCP.logNatSize Fcard) := by
        have hXnn : (0:ℝ) ≤ C₂ * Real.rpow S (2 * c₂ * (dim : ℝ)) * PCP.logNatSize Fcard := by
          have hr : (0:ℝ) ≤ Real.rpow S (2 * c₂ * (dim : ℝ)) := Real.rpow_nonneg (le_of_lt hSpos) _
          have : (0:ℝ) ≤ C₂ * Real.rpow S (2 * c₂ * (dim : ℝ)) := mul_nonneg (le_of_lt hC₂) hr
          exact mul_nonneg this hlog
        apply mul_le_mul_of_nonneg_right _ hXnn
        exact mul_le_mul_of_nonneg_left hDle (le_of_lt hCT)
    _ = CT * C₂ * (S * Real.rpow S (2 * c₂ * (dim : ℝ))) * PCP.logNatSize Fcard := by ring
    _ = CT * C₂ * Real.rpow S (2 * c₂ * (dim : ℝ) + 1) * PCP.logNatSize Fcard := by
        rw [rpow_mul_one S hSpos]

/-- Lemma 8.8 / 16.1 displayed lower-error threshold. -/
def lemma161DeltaMin
    (b₁ b₂ δMinOut δMinIn : ℝ) (d₁' fieldCard : ℕ) : ℝ :=
  max3 δMinIn
    (Real.rpow (2 * b₁ ^ (2 : ℕ) * δMinOut) (1 / (2 * b₂ + 3)))
    (Real.rpow
      (2 * b₁ * Real.sqrt ((d₁' : ℝ) / (fieldCard : ℝ)))
      (1 / (b₂ + 1)))

/-- Bound the §16 `lemma161DeltaMin` max after applying a common outer exponent.  This is the
direct hmin combiner: once the inner, outer-absorption, and distance branches have each been
bounded after the §18 exponent, the max has the same bound. -/
theorem lemma161DeltaMin_rpow_le_of_terms
    {b₁ b₂ δMinOut δMinIn c ε : ℝ} {d₁' fieldCard : ℕ}
    (hInner : Real.rpow δMinIn c ≤ ε)
    (hOuter :
      Real.rpow
        (Real.rpow (2 * b₁ ^ (2 : ℕ) * δMinOut) (1 / (2 * b₂ + 3))) c ≤ ε)
    (hDistance :
      Real.rpow
        (Real.rpow
          (2 * b₁ * Real.sqrt ((d₁' : ℝ) / (fieldCard : ℝ)))
          (1 / (b₂ + 1))) c ≤ ε) :
    Real.rpow (lemma161DeltaMin b₁ b₂ δMinOut δMinIn d₁' fieldCard) c ≤ ε := by
  unfold lemma161DeltaMin max3
  by_cases hFirst :
      δMinIn ≤
        max (Real.rpow (2 * b₁ ^ (2 : ℕ) * δMinOut) (1 / (2 * b₂ + 3)))
          (Real.rpow
            (2 * b₁ * Real.sqrt ((d₁' : ℝ) / (fieldCard : ℝ)))
            (1 / (b₂ + 1)))
  · rw [max_eq_right hFirst]
    by_cases hSecond :
        Real.rpow (2 * b₁ ^ (2 : ℕ) * δMinOut) (1 / (2 * b₂ + 3)) ≤
          Real.rpow
            (2 * b₁ * Real.sqrt ((d₁' : ℝ) / (fieldCard : ℝ)))
            (1 / (b₂ + 1))
    · rw [max_eq_right hSecond]
      exact hDistance
    · rw [max_eq_left (le_of_lt (not_le.mp hSecond))]
      exact hOuter
  · rw [max_eq_left (le_of_lt (not_le.mp hFirst))]
    exact hInner

/-- Lemma 8.8 / 16.1 displayed list-size function. -/
def lemma161ListMax
    (b₁ b₂ : ℝ) (lMaxOut : ℝ → ℝ) (δ : ℝ) : ℝ :=
  (b₁ / Real.rpow δ b₂) *
    lMaxOut ((1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ (2 * b₂ + 3))

/-- A base `0 ≤ x < 1` raised to a positive exponent stays `< 1`. -/
theorem rpow_lt_one_of_base_lt_one {x e : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (he : 0 < e) :
    Real.rpow x e < 1 :=
  Real.rpow_lt_one hx0 hx1 he

/-- The third `lemma161DeltaMin` term at `b₁ = 1`, `b₂ = 1`, `d₁' = 1`, `|F| = 8` is `< 1`:
`2·√(1/8) = √(1/2) < 1`, and raising to the positive exponent `1/2` keeps it `< 1`. -/
theorem lemma161Witness_term3_lt_one :
    Real.rpow (2 * (1 : ℝ) * Real.sqrt (((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ))) (1 / ((1 : ℝ) + 1)) < 1 := by
  apply rpow_lt_one_of_base_lt_one
  · positivity
  · -- 2·√(1/8) < 1 ⟺ √(1/8) < 1/2 ⟺ 1/8 < 1/4
    have hs : Real.sqrt (((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) < 1 / 2 := by
      rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
            rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_lt_sqrt (by positivity)
      norm_num
    nlinarith [hs, Real.sqrt_nonneg (((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ))]
  · norm_num

/-- The composed `δ_min` of the §16 non-vacuity witness — outer `δ_min,out = 1/4`, inner
`δ_min,in = 1/2`, `b₁ = b₂ = 1`, `d₁' = 1`, `|F| = 8` — is `< 1`.  This is the substantive
analytic obligation `composed_deltaMin_lt_one` requires (the `max3` of three `rpow` terms). -/
theorem lemma161Witness_deltaMin_lt_one :
    lemma161DeltaMin 1 1 (1 / 4) (1 / 2) 1 8 < 1 := by
  unfold lemma161DeltaMin max3
  refine max_lt (by norm_num) (max_lt ?_ ?_)
  · -- term2 = (2·1²·(1/4))^(1/5) = (1/2)^(1/5) < 1
    have : (2 * (1 : ℝ) ^ (2 : ℕ) * (1 / 4)) = 1 / 2 := by norm_num
    rw [this]
    apply rpow_lt_one_of_base_lt_one (by norm_num) (by norm_num)
    norm_num
  · -- term3 < 1 by the dedicated lemma
    exact lemma161Witness_term3_lt_one

/--
The complete input data and paper assumptions for Lemma 8.9 / Lemma 18.1:
an outer RM-RR, an inner `RM ⋄ Had` LR, the associated diamond domains,
matching arity/count parameters, and polynomial list-size assumptions.
-/
structure Lemma181CompositionInput where
  outerDiamond : RMHadamardDomainProfile
  outer : RMRRConstructionAlgorithm
  inner : RightRegularRMHadLRConstructionAlgorithm
  outerDiamond_rm_eq : outerDiamond.rm = outer.source
  inner_source_rm_eq : inner.source.rm = outer.target
  inner_subfield_eq : inner.source.subfieldCard = outerDiamond.subfieldCard
  inner_extensionDegree_eq : inner.source.extensionDegree = outerDiamond.extensionDegree
  outer_same_field : outer.source.fieldCard = outer.target.fieldCard
  inner_tupleArity_eq :
    inner.tupleArity = outer.params.degLeft * outer.tupleArity + outer.params.depth + 1
  inner_tupleCount_eq :
    inner.tupleCount = outer.target.fieldCard ^ (outer.target.dimension + 1)
  outer_depth_lt_decoding : outer.params.depth < outer.target.decodingDegree
  outer_list_polynomial : PolynomialListBoundWitness outer.quality.listMax.bound
  inner_list_polynomial : PolynomialListBoundWitness inner.quality.listMax.bound
  /-- Section 18 of the paper: `δ_min,in` is set small enough that the inner error δ_in is
  admissible.  Concretely, `δ_min,in · (c_in + 2) < 1` where `c_in` is the inner
  list-size polynomial constant.  This smallness lets the §18 inner-threshold
  admissibility `inner.deltaMin ≤ δ_in'` be proved from the composed `δ_min`. -/
  inner_deltaMin_small :
    inner.quality.deltaMin * (inner_list_polynomial.constant + 2) < 1
  /-- Section 18 of the paper: `δ_min` (via the field/subfield cardinalities) is set small
  enough that the §18 inner-code distance reabsorption `l'_in·l_in·ρ ≤ δ` holds.  Concretely,
  `U · K < 1` where `U := d'/|𝔽| + 1/|𝕃|` is the `RM ⋄ Had` inner-code relative agreement
  bound (`d' = inner.source.rm.decodingDegree`, `|𝔽| = inner.source.rm.fieldCard`,
  `|𝕃| = inner.source.subfieldCard`) and `K := (c_in+2)·c_in·(c_in+2)^{e_in}` is the
  product reabsorption constant (`l'_in·l_in ≤ K·X^{1+4e_in+2e_in²}`).  This smallness lets
  the §18 absorption bundle `habs1` be proved from the composed `δ_min`; the exponent is
  `2 + 4e_in + 2e_in²` (see `lemma181ExplicitExponentDenominator_habs1`). -/
  inner_code_small :
    ((inner.source.rm.decodingDegree : ℝ) / (inner.source.rm.fieldCard : ℝ)
        + 1 / (inner.source.subfieldCard : ℝ))
      * ((inner_list_polynomial.constant + 2)
          * (inner_list_polynomial.constant
              * Real.rpow (inner_list_polynomial.constant + 2) inner_list_polynomial.exponent))
      < 1

/-- The polynomial scale for the paper's target-factor outer threshold
`δ/(l_in·l_in^*+1)`. -/
def lemma181TargetThresholdScale (input : Lemma181CompositionInput) : ℝ :=
  (((input.inner_list_polynomial.constant
        * Real.rpow (input.inner_list_polynomial.constant + 2)
            input.inner_list_polynomial.exponent + 2)
      * (2 * (input.inner_list_polynomial.constant + 2)
          * Real.rpow (input.inner_list_polynomial.constant + 2)
              ((2 ^ input.outer.params.depth : ℕ) : ℝ) + 2)) + 1)

theorem lemma181TargetThresholdScale_pos (input : Lemma181CompositionInput) :
    0 < lemma181TargetThresholdScale input := by
  unfold lemma181TargetThresholdScale
  have hCb : 0 < input.inner_list_polynomial.constant
      * Real.rpow (input.inner_list_polynomial.constant + 2)
          input.inner_list_polynomial.exponent :=
    mul_pos input.inner_list_polynomial.constant_pos
      (Real.rpow_pos_of_pos (by linarith [input.inner_list_polynomial.constant_pos]) _)
  have hJ : 0 < 2 * (input.inner_list_polynomial.constant + 2)
      * Real.rpow (input.inner_list_polynomial.constant + 2)
          ((2 ^ input.outer.params.depth : ℕ) : ℝ) + 2 := by
    have hpow : 0 < Real.rpow (input.inner_list_polynomial.constant + 2)
        ((2 ^ input.outer.params.depth : ℕ) : ℝ) :=
      Real.rpow_pos_of_pos (by linarith [input.inner_list_polynomial.constant_pos]) _
    nlinarith [input.inner_list_polynomial.constant_pos, hpow]
  nlinarith [hCb, hJ]

/-- The exponent needed to reabsorb `l_in·l_in^*+1`.  The final `+1` is the
outer `δ` in `outer.deltaMin · (l_in·l_in^*+1) ≤ δ`. -/
def lemma181TargetThresholdExponent (input : Lemma181CompositionInput) : ℝ :=
  (2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent
    + (1 + 2 * input.inner_list_polynomial.exponent
        + (2 * input.inner_list_polynomial.exponent + 2)
          * ((2 ^ input.outer.params.depth : ℕ) : ℝ))
    + 1

/--
A concrete small exponent for Lemma 18.1.

The paper states only "for a sufficiently small constant `c > 0`"; the proof
derives the needed smallness from polynomial list-size exponents and the
constant outer depth.  This definition records a conservative formal choice
from those explicit witnesses.
-/
def lemma181ExplicitExponentDenominator (input : Lemma181CompositionInput) : ℝ :=
  16 + input.outer_list_polynomial.exponent + input.inner_list_polynomial.exponent +
    ((2 ^ input.outer.params.depth : ℕ) : ℝ) *
      (16 + input.inner_list_polynomial.exponent)
    + ((2 ^ input.outer.params.depth : ℕ) : ℝ) *
      (input.inner_list_polynomial.exponent + 2)
    + 2 * input.inner_list_polynomial.exponent ^ 2
    + 4 * input.inner_list_polynomial.exponent

/-- Explicit replacement for the informal "sufficiently small `c`" in Lemma 18.1. -/
def lemma181ExplicitExponent (input : Lemma181CompositionInput) : ℝ :=
  1 / lemma181ExplicitExponentDenominator input

/-- The denominator in the explicit Lemma 18.1 exponent is strictly positive. -/
theorem lemma181ExplicitExponentDenominator_pos
    (input : Lemma181CompositionInput) :
    0 < lemma181ExplicitExponentDenominator input := by
  have hOuter : 0 ≤ input.outer_list_polynomial.exponent :=
    input.outer_list_polynomial.exponent_nonneg
  have hInner : 0 ≤ input.inner_list_polynomial.exponent :=
    input.inner_list_polynomial.exponent_nonneg
  have hpow : 0 ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
  have htail : 0 ≤
      ((2 ^ input.outer.params.depth : ℕ) : ℝ) *
        (16 + input.inner_list_polynomial.exponent) := by
    positivity
  have htail' : 0 ≤
      ((2 ^ input.outer.params.depth : ℕ) : ℝ) *
        (input.inner_list_polynomial.exponent + 2) := by
    positivity
  have hquad : 0 ≤ 2 * input.inner_list_polynomial.exponent ^ 2 := by positivity
  have hlin4 : 0 ≤ 4 * input.inner_list_polynomial.exponent := by positivity
  unfold lemma181ExplicitExponentDenominator
  nlinarith

/-- The explicit conservative exponent used for Lemma 18.1 is positive. -/
theorem lemma181ExplicitExponent_pos
    (input : Lemma181CompositionInput) :
    0 < lemma181ExplicitExponent input := by
  unfold lemma181ExplicitExponent
  exact one_div_pos.mpr (lemma181ExplicitExponentDenominator_pos input)

/-- The denominator dominates the quadratic outer-threshold exponent
`1 + 2·e_in + 2·e_in²` (in §18 the outer threshold `δ_out`
uses `δ_in`'s exponent quadratically, since `δ_in' = δ/(l'_in+1)` with
`1/δ_in' ≤ (c_in+2)·(1/δ)^(2e_in+2)`).  The `+ 2·e_in²` summand in
`lemma181ExplicitExponentDenominator` is exactly what makes this hold, so the
explicit exponent `c = 1/denom ≤ 1/(1 + 2e_in + 2e_in²)`. -/
theorem lemma181ExplicitExponentDenominator_quadratic
    (input : Lemma181CompositionInput) :
    (1 + 2 * input.inner_list_polynomial.exponent
       + 2 * input.inner_list_polynomial.exponent ^ 2 : ℝ)
      ≤ lemma181ExplicitExponentDenominator input := by
  have hOuter : 0 ≤ input.outer_list_polynomial.exponent :=
    input.outer_list_polynomial.exponent_nonneg
  have hInner : 0 ≤ input.inner_list_polynomial.exponent :=
    input.inner_list_polynomial.exponent_nonneg
  have hpow1 : (1 : ℝ) ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ 2 ^ input.outer.params.depth := Nat.one_le_two_pow
    exact_mod_cast this
  have htail : (16 + input.inner_list_polynomial.exponent) ≤
      ((2 ^ input.outer.params.depth : ℕ) : ℝ) * (16 + input.inner_list_polynomial.exponent) := by
    nlinarith [hInner]
  have htail' : 0 ≤
      ((2 ^ input.outer.params.depth : ℕ) : ℝ) *
        (input.inner_list_polynomial.exponent + 2) := by
    positivity
  have hlin4 : 0 ≤ 4 * input.inner_list_polynomial.exponent := by positivity
  unfold lemma181ExplicitExponentDenominator
  nlinarith

/-- The denominator dominates the §9 absorption (inner-code distance) exponent
`2 + 4·e_in + 2·e_in²` (§18: the inner-code distance setting
`l'_in·l_in·ρ ≤ δ`, where `l'_in ≤ (c_in+2)·X^(1+2e_in)`,
`l_in(δ_in') ≤ K_in·X^(2e_in+2e_in²)`, so the product needs the inner-code
relative distance `ρ ≤ U` to satisfy `U·K ≤ δ^(2+4e_in+2e_in²)`).  The
`+ 4·e_in` summand in `lemma181ExplicitExponentDenominator` is what gives the
`e_in` coefficient ≥ 4 here, so the explicit exponent
`c = 1/denom ≤ 1/(2 + 4e_in + 2e_in²)`. -/
theorem lemma181ExplicitExponentDenominator_habs1
    (input : Lemma181CompositionInput) :
    (2 + 4 * input.inner_list_polynomial.exponent
       + 2 * input.inner_list_polynomial.exponent ^ 2 : ℝ)
      ≤ lemma181ExplicitExponentDenominator input := by
  have hOuter : 0 ≤ input.outer_list_polynomial.exponent :=
    input.outer_list_polynomial.exponent_nonneg
  have hInner : 0 ≤ input.inner_list_polynomial.exponent :=
    input.inner_list_polynomial.exponent_nonneg
  have hpow : 0 ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
  have htail : 0 ≤
      ((2 ^ input.outer.params.depth : ℕ) : ℝ) * (16 + input.inner_list_polynomial.exponent) := by
    positivity
  have htail' : 0 ≤
      ((2 ^ input.outer.params.depth : ℕ) : ℝ) *
        (input.inner_list_polynomial.exponent + 2) := by
    positivity
  unfold lemma181ExplicitExponentDenominator
  nlinarith

/-- The denominator dominates the target-factor outer-threshold exponent. -/
theorem lemma181ExplicitExponentDenominator_targetThreshold
    (input : Lemma181CompositionInput) :
    lemma181TargetThresholdExponent input ≤ lemma181ExplicitExponentDenominator input := by
  have hOuter : 0 ≤ input.outer_list_polynomial.exponent :=
    input.outer_list_polynomial.exponent_nonneg
  have hInner : 0 ≤ input.inner_list_polynomial.exponent :=
    input.inner_list_polynomial.exponent_nonneg
  have hpow1 : (1 : ℝ) ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ 2 ^ input.outer.params.depth := Nat.one_le_two_pow
    exact_mod_cast this
  unfold lemma181TargetThresholdExponent lemma181ExplicitExponentDenominator
  nlinarith

/-- Lemma 18.1 displayed lower-error threshold for a chosen small exponent `c`: the maximum of
the six components
`(U·K)^c`, `(δ_min,in · (c_in + 2))^c`, `δ_min,in^c`, `δ_min,out^c`, `(d'_out/|F_out|)^c` and
`(1/|K_out|)^c`, where `U·K` is the inner-code smallness product of
`Lemma181CompositionInput.inner_code_small`.

The second component `(δ_min,in · (c_in + 2))^c` is the inner-threshold smallness
component: it forces the composed `δ` to dominate `(inner.deltaMin · (c_in + 2))^c`, which is
what proves the §18 inner threshold admissibility
`inner.deltaMin ≤ section18InnerThreshold' input δ`. -/
def lemma181CompositionDeltaMin (input : Lemma181CompositionInput) (c : ℝ) : ℝ :=
  max
    (Real.rpow
      (((input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
          + 1 / (input.inner.source.subfieldCard : ℝ))
        * ((input.inner_list_polynomial.constant + 2)
            * (input.inner_list_polynomial.constant
                * Real.rpow (input.inner_list_polynomial.constant + 2)
                    input.inner_list_polynomial.exponent))) c)
  (max
    (Real.rpow (input.inner.quality.deltaMin * (input.inner_list_polynomial.constant + 2)) c)
    (max (Real.rpow input.inner.quality.deltaMin c)
      (max (Real.rpow input.outer.quality.deltaMin c)
        (max
          (Real.rpow
            ((input.outer.source.decodingDegree : ℝ) /
              (input.outer.source.fieldCard : ℝ)) c)
          (Real.rpow ((1 : ℝ) / (input.outerDiamond.subfieldCard : ℝ)) c)))))

/-- The Lemma 18.1 displayed lower-error threshold is positive for any exponent. -/
theorem lemma181CompositionDeltaMin_pos
    (input : Lemma181CompositionInput) (c : ℝ) :
    0 < lemma181CompositionDeltaMin input c := by
  unfold lemma181CompositionDeltaMin
  -- Witness via the outer component `outer.deltaMin^c` (the fourth `max` component).
  have h6 : 0 < Real.rpow input.outer.quality.deltaMin c :=
    Real.rpow_pos_of_pos input.outer.quality.deltaMin_pos c
  exact lt_of_lt_of_le h6
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))))

/-- The Lemma 18.1 displayed lower-error threshold is below one for any positive exponent. -/
theorem lemma181CompositionDeltaMin_lt_one
    (input : Lemma181CompositionInput) {c : ℝ} (hc : 0 < c) :
    lemma181CompositionDeltaMin input c < 1 := by
  have hNew :
      Real.rpow (input.inner.quality.deltaMin * (input.inner_list_polynomial.constant + 2)) c
        < 1 :=
    Real.rpow_lt_one
      (le_of_lt (mul_pos input.inner.quality.deltaMin_pos
        (by linarith [input.inner_list_polynomial.constant_pos])))
      input.inner_deltaMin_small hc
  have hInner :
      Real.rpow input.inner.quality.deltaMin c < 1 :=
    Real.rpow_lt_one (le_of_lt input.inner.quality.deltaMin_pos)
      input.inner.quality.deltaMin_lt_one hc
  have hOuter :
      Real.rpow input.outer.quality.deltaMin c < 1 :=
    Real.rpow_lt_one (le_of_lt input.outer.quality.deltaMin_pos)
      input.outer.quality.deltaMin_lt_one hc
  have hFieldCard : (0 : ℝ) < input.outer.source.fieldCard := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one input.outer.source.one_lt_fieldCard
  have hDegreeBase :
      ((input.outer.source.decodingDegree : ℝ) /
          (input.outer.source.fieldCard : ℝ)) < 1 := by
    rw [div_lt_iff₀ hFieldCard]
    norm_num
    exact_mod_cast input.outer.source.decodingDegree_lt_fieldCard
  have hDegree :
      Real.rpow
          ((input.outer.source.decodingDegree : ℝ) /
            (input.outer.source.fieldCard : ℝ)) c < 1 :=
    Real.rpow_lt_one (div_nonneg (by positivity) (le_of_lt hFieldCard)) hDegreeBase hc
  have hSubfieldCard : (0 : ℝ) < input.outerDiamond.subfieldCard := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one input.outerDiamond.one_lt_subfieldCard
  have hSubfieldBase : ((1 : ℝ) / (input.outerDiamond.subfieldCard : ℝ)) < 1 := by
    rw [div_lt_iff₀ hSubfieldCard]
    norm_num
    exact_mod_cast input.outerDiamond.one_lt_subfieldCard
  have hSubfield :
      Real.rpow ((1 : ℝ) / (input.outerDiamond.subfieldCard : ℝ)) c < 1 :=
    Real.rpow_lt_one (div_nonneg zero_le_one (le_of_lt hSubfieldCard)) hSubfieldBase hc
  have hNewCode :
      Real.rpow
          (((input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
              + 1 / (input.inner.source.subfieldCard : ℝ))
            * ((input.inner_list_polynomial.constant + 2)
                * (input.inner_list_polynomial.constant
                    * Real.rpow (input.inner_list_polynomial.constant + 2)
                        input.inner_list_polynomial.exponent))) c < 1 := by
    have hUcode0 : 0 ≤ (input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
        + 1 / (input.inner.source.subfieldCard : ℝ) := by positivity
    have hKcode0 : 0 ≤ (input.inner_list_polynomial.constant + 2)
        * (input.inner_list_polynomial.constant
            * Real.rpow (input.inner_list_polynomial.constant + 2)
                input.inner_list_polynomial.exponent) := by
      have hCb : 0 < input.inner_list_polynomial.constant
          * Real.rpow (input.inner_list_polynomial.constant + 2)
              input.inner_list_polynomial.exponent :=
        mul_pos input.inner_list_polynomial.constant_pos
          (Real.rpow_pos_of_pos (by linarith [input.inner_list_polynomial.constant_pos]) _)
      have : 0 < input.inner_list_polynomial.constant + 2 := by
        linarith [input.inner_list_polynomial.constant_pos]
      positivity
    exact Real.rpow_lt_one (mul_nonneg hUcode0 hKcode0) input.inner_code_small hc
  unfold lemma181CompositionDeltaMin
  exact max_lt hNewCode
    (max_lt hNew (max_lt hInner (max_lt hOuter (max_lt hDegree hSubfield))))

/-- The explicit Lemma 18.1 lower-error threshold is positive. -/
theorem lemma181CompositionDeltaMin_explicit_pos
    (input : Lemma181CompositionInput) :
    0 < lemma181CompositionDeltaMin input (lemma181ExplicitExponent input) :=
  lemma181CompositionDeltaMin_pos input (lemma181ExplicitExponent input)

/-- The explicit Lemma 18.1 lower-error threshold is below one. -/
theorem lemma181CompositionDeltaMin_explicit_lt_one
    (input : Lemma181CompositionInput) :
    lemma181CompositionDeltaMin input (lemma181ExplicitExponent input) < 1 :=
  lemma181CompositionDeltaMin_lt_one input (lemma181ExplicitExponent_pos input)

/-- The leading (inner-code distance smallness) component `(U · K)^c` of the composed
`δ_min` is `≤ δ` whenever the composed `δ_min ≤ δ`.  This is the navigation step
`le_max_left` into the outermost `max` component (§18). -/
theorem lemma181CompositionDeltaMin_codeSmall_le
    (input : Lemma181CompositionInput) {c δ : ℝ}
    (h : lemma181CompositionDeltaMin input c ≤ δ) :
    Real.rpow
        (((input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
            + 1 / (input.inner.source.subfieldCard : ℝ))
          * ((input.inner_list_polynomial.constant + 2)
              * (input.inner_list_polynomial.constant
                  * Real.rpow (input.inner_list_polynomial.constant + 2)
                      input.inner_list_polynomial.exponent))) c ≤ δ := by
  refine le_trans ?_ h
  unfold lemma181CompositionDeltaMin
  exact le_max_left _ _

/-- The inner-threshold smallness component `(δ_min,in · (c_in + 2))^c` of
the composed `δ_min` is `≤ δ` whenever the composed `δ_min ≤ δ`; it is the second `max`
component of `lemma181CompositionDeltaMin`. -/
theorem lemma181CompositionDeltaMin_innerSmall_le
    (input : Lemma181CompositionInput) {c δ : ℝ}
    (h : lemma181CompositionDeltaMin input c ≤ δ) :
    Real.rpow
        (input.inner.quality.deltaMin * (input.inner_list_polynomial.constant + 2)) c ≤ δ := by
  refine le_trans ?_ h
  unfold lemma181CompositionDeltaMin
  -- The second `max` component.
  exact le_max_of_le_right (le_max_of_le_left le_rfl)

/-- **The outer component `δ_min,out^c`** (paper Lemma 18.1 `δ_min,out^c`) is `≤ δ` whenever the
composed `δ_min ≤ δ`. This is the list-scale-free outer component (the fourth `max` component),
used by the exponent-form threshold admissibility (`section18OuterThresholdExp`): it needs only this
component, not the `Kout`-dependent `outer_deltaMin_small` bound, so the §18 absorption does not
force `δ_min,out < 1/Kout` (hence no `Kout` floor on `|𝔽|`). -/
theorem lemma181CompositionDeltaMin_outerClean_le
    (input : Lemma181CompositionInput) {c δ : ℝ}
    (h : lemma181CompositionDeltaMin input c ≤ δ) :
    Real.rpow input.outer.quality.deltaMin c ≤ δ := by
  refine le_trans ?_ h
  unfold lemma181CompositionDeltaMin
  -- The fourth `max` component.
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl)))

/-- Bound the §18 composed `δ_min` by bounding each branch of its displayed max.

This is the forward direction used by the theorem14 §9.6 absorption step.  It deliberately targets
`lemma181CompositionDeltaMin` itself, not the looser four-term §9.5 witness. -/
theorem lemma181CompositionDeltaMin_le_of_terms
    (input : Lemma181CompositionInput) {c ε : ℝ}
    (hCode :
      Real.rpow
          (((input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
              + 1 / (input.inner.source.subfieldCard : ℝ))
            * ((input.inner_list_polynomial.constant + 2)
                * (input.inner_list_polynomial.constant
                    * Real.rpow (input.inner_list_polynomial.constant + 2)
                        input.inner_list_polynomial.exponent))) c ≤ ε)
    (hInnerSmall :
      Real.rpow
          (input.inner.quality.deltaMin * (input.inner_list_polynomial.constant + 2)) c ≤ ε)
    (hInner : Real.rpow input.inner.quality.deltaMin c ≤ ε)
    (hOuter : Real.rpow input.outer.quality.deltaMin c ≤ ε)
    (hField :
      Real.rpow
          ((input.outer.source.decodingDegree : ℝ) /
            (input.outer.source.fieldCard : ℝ)) c ≤ ε)
    (hSubfield :
      Real.rpow ((1 : ℝ) / (input.outerDiamond.subfieldCard : ℝ)) c ≤ ε) :
    lemma181CompositionDeltaMin input c ≤ ε := by
  unfold lemma181CompositionDeltaMin
  exact max_le hCode
    (max_le hInnerSmall
      (max_le hInner
        (max_le hOuter
          (max_le hField hSubfield))))

/-- Endpoint inequality for absorbing a bounded scale into an `rpow` branch. -/
theorem rpow_scaledBranch_le_of_raw
    {ε δ S T c : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hS : 0 ≤ S) (hT : 0 < T)
    (hc : 0 < c) (hST : S ≤ T)
    (hraw : Real.rpow δ c ≤ ε / Real.rpow T c) :
    Real.rpow (δ * S) c ≤ ε := by
  have hTc_pos : 0 < Real.rpow T c := Real.rpow_pos_of_pos hT c
  have hSc_nonneg : 0 ≤ Real.rpow S c := Real.rpow_nonneg hS c
  have hSTc : Real.rpow S c ≤ Real.rpow T c :=
    Real.rpow_le_rpow hS hST (le_of_lt hc)
  calc
    Real.rpow (δ * S) c =
        Real.rpow δ c * Real.rpow S c := Real.mul_rpow hδ hS
    _ ≤ (ε / Real.rpow T c) * Real.rpow S c :=
        mul_le_mul_of_nonneg_right hraw hSc_nonneg
    _ ≤ (ε / Real.rpow T c) * Real.rpow T c := by
        exact mul_le_mul_of_nonneg_left hSTc (by positivity)
    _ = ε := by
        rw [div_mul_cancel₀]
        exact ne_of_gt hTc_pos

/-- If the raw outer branch is bounded at a scale `T` which dominates the two
§18 outer-threshold scales, then the two scaled outer branches and the unscaled
outer branch are all bounded by `ε`.

This is the form used when `T` is the concrete target
threshold scale from Lemma 18.1. -/
theorem lemma181CompositionDeltaMin_le_of_terms_outerScaled
    (input : Lemma181CompositionInput) {c ε T : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hOneLeT : 1 ≤ T)
    (hCode :
      Real.rpow
          (((input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
              + 1 / (input.inner.source.subfieldCard : ℝ))
            * ((input.inner_list_polynomial.constant + 2)
                * (input.inner_list_polynomial.constant
                    * Real.rpow (input.inner_list_polynomial.constant + 2)
                        input.inner_list_polynomial.exponent))) c ≤ ε)
    (hInnerSmall :
      Real.rpow
          (input.inner.quality.deltaMin * (input.inner_list_polynomial.constant + 2)) c ≤ ε)
    (hInner : Real.rpow input.inner.quality.deltaMin c ≤ ε)
    (hOuterScaled :
      Real.rpow input.outer.quality.deltaMin c ≤ ε / Real.rpow T c)
    (hField :
      Real.rpow
          ((input.outer.source.decodingDegree : ℝ) /
            (input.outer.source.fieldCard : ℝ)) c ≤ ε)
    (hSubfield :
      Real.rpow ((1 : ℝ) / (input.outerDiamond.subfieldCard : ℝ)) c ≤ ε) :
    lemma181CompositionDeltaMin input c ≤ ε := by
  -- Lemma 18.1 of the paper has no list-scaled `δ_min` component (the list scale enters the
  -- soundness constant instead), so only the outer bound `outer.deltaMin^c ≤ ε` is needed; it
  -- follows from the stronger scaled bound `outer.deltaMin^c ≤ ε / T^c` since `T^c ≥ 1`.
  have hdelta_nonneg : 0 ≤ input.outer.quality.deltaMin :=
    le_of_lt input.outer.quality.deltaMin_pos
  have hOuter :
      Real.rpow input.outer.quality.deltaMin c ≤ ε := by
    refine le_trans hOuterScaled ?_
    exact div_le_self hε.le (Real.one_le_rpow hOneLeT hc.le)
  exact lemma181CompositionDeltaMin_le_of_terms input hCode
    hInnerSmall hInner hOuter hField hSubfield

/-- **Inner-threshold smallness core.**  From the leading-component bound
`(B)^c ≤ δ` (with `B := δ_min,in · (c_in + 2)`), `0 < c`, `c ≤ 1/(2·e_in + 2)`,
the smallness `B < 1`, and `0 < δ < 1`, derive `B ≤ δ^(2·e_in + 2)` (§18).

Abstract in the base `B`, exponent witness `e`, and small exponent `c`; the chain is
`B = B^1 ≤ B^(c·(2e+2))` (base `< 1`, smaller exponent) `= (B^c)^(2e+2) ≤ δ^(2e+2)`. -/
theorem rpow_le_of_rpow_le_of_small
    {B e c δ : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (he : 0 ≤ e)
    (hcle : c ≤ 1 / (2 * e + 2))
    (hcomp : Real.rpow B c ≤ δ) :
    B ≤ Real.rpow δ (2 * e + 2) := by
  have hd : (0 : ℝ) < 2 * e + 2 := by linarith
  have hBc0 : 0 ≤ Real.rpow B c := le_of_lt (Real.rpow_pos_of_pos hB0 c)
  have hstep1 : Real.rpow (Real.rpow B c) (2 * e + 2) ≤ Real.rpow δ (2 * e + 2) :=
    Real.rpow_le_rpow hBc0 hcomp (le_of_lt hd)
  have hmul : Real.rpow (Real.rpow B c) (2 * e + 2) = Real.rpow B (c * (2 * e + 2)) :=
    (Real.rpow_mul (le_of_lt hB0) c (2 * e + 2)).symm
  have hexp_le : c * (2 * e + 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hcle (le_of_lt hd)
    rwa [one_div, inv_mul_cancel₀ (ne_of_gt hd)] at this
  have hBself : B ≤ Real.rpow B (c * (2 * e + 2)) := by
    calc B = Real.rpow B 1 := (Real.rpow_one B).symm
      _ ≤ Real.rpow B (c * (2 * e + 2)) :=
        Real.rpow_le_rpow_of_exponent_ge hB0 (le_of_lt hB1) hexp_le
  calc B ≤ Real.rpow B (c * (2 * e + 2)) := hBself
    _ = Real.rpow (Real.rpow B c) (2 * e + 2) := hmul.symm
    _ ≤ Real.rpow δ (2 * e + 2) := hstep1

/-- **Generalized smallness core** (exponent `p` instead of the fixed `2e+2`).
From the leading-component bound `B^c ≤ δ`, `0 < p`, `c ≤ 1/p`, the smallness
`B < 1`, derive `B ≤ δ^p`.  Used by the §18 outer-threshold admissibility at the
quadratic exponent `p = 1 + 2e_in + 2e_in²` (§18).  The chain is
`B = B^1 ≤ B^(c·p)` (base `< 1`, smaller exponent) `= (B^c)^p ≤ δ^p`. -/
theorem rpow_le_of_rpow_le_of_small' {B p c δ : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hp : 0 < p)
    (hcle : c ≤ 1 / p)
    (hcomp : Real.rpow B c ≤ δ) :
    B ≤ Real.rpow δ p := by
  have hBc0 : 0 ≤ Real.rpow B c := le_of_lt (Real.rpow_pos_of_pos hB0 c)
  have hstep1 : Real.rpow (Real.rpow B c) p ≤ Real.rpow δ p :=
    Real.rpow_le_rpow hBc0 hcomp (le_of_lt hp)
  have hmul : Real.rpow (Real.rpow B c) p = Real.rpow B (c * p) :=
    (Real.rpow_mul (le_of_lt hB0) c p).symm
  have hexp_le : c * p ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hcle (le_of_lt hp)
    rwa [one_div, inv_mul_cancel₀ (ne_of_gt hp)] at this
  have hBself : B ≤ Real.rpow B (c * p) := by
    calc B = Real.rpow B 1 := (Real.rpow_one B).symm
      _ ≤ Real.rpow B (c * p) :=
        Real.rpow_le_rpow_of_exponent_ge hB0 (le_of_lt hB1) hexp_le
  calc B ≤ Real.rpow B (c * p) := hBself
    _ = Real.rpow (Real.rpow B c) p := hmul.symm
    _ ≤ Real.rpow δ p := hstep1

/-- The output promised by Lemma 8.9 / Lemma 18.1. -/
structure Lemma181CompositionOutput (input : Lemma181CompositionInput) (c : ℝ) where
  algorithm : EdgeReadingLDRCConstructionAlgorithm
  exponent_pos : 0 < c
  source_eq : algorithm.source = input.outerDiamond
  tupleArity_eq : algorithm.tupleArity = input.outer.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.outer.tupleCount
  size_le : algorithm.params.size ≤ input.outer.params.size * input.inner.params.size
  block_le : algorithm.params.block ≤ input.outer.params.degLeft * input.inner.params.block
  degLeft_le : algorithm.params.degLeft ≤ input.outer.params.degLeft * input.inner.params.degLeft
  degRight_le :
    algorithm.params.degRight ≤ input.outer.params.degRight * input.inner.params.degRight
  deltaMin_eq : algorithm.quality.deltaMin = lemma181CompositionDeltaMin input c
  listMax_polynomial : PolynomialListBoundWitness algorithm.quality.listMax.bound

end

end
end PCP.MRTwoQuery
