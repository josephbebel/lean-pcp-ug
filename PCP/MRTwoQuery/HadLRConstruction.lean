import PCP.MRTwoQuery.HadLRBridge
import PCP.LinearAlgebra.DualCounting
import Probability.Events.ProductConditioning
import PCP.DHK.Filler.Basic
import PCP.DHK.HadLR.FromHadLintest
import PCP.DHK.HadLR.Uniformity
import PCP.DHK.HadLintest.CoordinateFolded
import PCP.DHK.Filler.Orbit

/-!
# Section 11 Had-LR construction facts

This module formalizes Construction 3 and §11.2.1 of Moshkovitz–Raz, "Two Query PCP with
Sub-Constant Error" (the Had-LR left-reader construction), in terms of the Had-LR analysis of
Dinur–Harsha–Kindler (DHK, namespace `PCP.DHK`), and assembles the concrete
`UniformLeftReaderLDRC` (a uniform left-reader locally decode/reject code) for Section 11
(`section11UniformLeftReader`).

The first part concerns the left side and the outgoing-edge sampler before the queried point
is replaced by its folded representative:

* `A = [N] × F^m × F^m`;
* outgoing edge parameters are `F^k × Fˣ × F`;
* every tuple index has the same number of left vertices; and
* sampling a random outgoing edge from a fixed `a` is exactly sampling a
  uniform nonzero Had-LR edge parameter.

The later sections treat the folded-representative right side `B`, the zero-representative
loss, the probabilistic oracle of Proposition 11.0.3, right-degree counting after folding, and
the list-decoding bound `section11_eventProb_noMessageBadEvent_le_ten_delta`.
-/

namespace PCP.MRTwoQuery
open PCP.DHK.HadLintest
section

open Probability Codes Probability Codes

noncomputable section

/-- Construction 3 left vertices: tuple index plus the two line-test vectors. -/
abbrev Section11HadLRLeft (F : Type) [Zero F] (m N : ℕ) :=
  HadLRIndexedLeft F m (Fin N)

/--
Construction 3 outgoing-edge samples before quotienting the queried point to
its folded representative.

The paper labels an edge by `t ∈ F^(k+2)` with coordinate `k+1` nonzero.  This
is represented as `HadLREdgeParam F k = F^k × Fˣ × F`.
-/
abbrev Section11HadLREdge (F : Type) [Zero F] (m k N : ℕ) :=
  Section11HadLRLeft F m N × HadLREdgeParam F k

/-- The uniform tuple associator `tupi(a)=i` from Construction 3. -/
def section11TupleIndex {F : Type} [Zero F] {m N : ℕ}
    (a : Section11HadLRLeft F m N) : Fin N :=
  a.1

/-- The linear map `l_a : F^(k+2) → F^m` attached to a Section 11 left vertex. -/
def section11LeftSubspaceMap
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (a : Section11HadLRLeft F m N) :
    HadLRLinTestParam F k →ₗ[F] HadAmbient F m :=
  hadLRLeftSubspaceLinearMap (F := F) (m := m) (k := k) tuple a

@[simp]
theorem section11LeftSubspaceMap_apply
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (a : Section11HadLRLeft F m N) (q : HadLRLinTestParam F k) :
    section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple a q =
      (∑ j : Fin k, q.coeff j • tuple a.1 j) +
        q.alpha • a.2.1 + q.beta • a.2.2 :=
  rfl

/--
The canonical tuple-evaluation coordinates `p_j` from Construction 3 read the
original tuple point `x_{i,j}`.
-/
@[simp]
theorem section11_tupleEval
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (a : Section11HadLRLeft F m N) (j : Fin k) :
    section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple a
        (hadLRTupleEvalParam (F := F) j) = tuple a.1 j :=
  hadLRLeftSubspaceLinearMap_tupleEvalParam (F := F) (m := m) (k := k) tuple a j

/-- The ambient point queried by an outgoing Section 11 edge sample. -/
def section11EdgeQuery
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (e : Section11HadLREdge F m k N) : HadAmbient F m :=
  hadLREdgeQuery (tuple e.1.1) e.1.2.1 e.1.2.2 e.2

/--
The edge label/parameter evaluates `l_a` at exactly the ambient point queried by
the Had-LR edge.
-/
@[simp]
theorem section11LeftSubspaceMap_edgeParam_eq_edgeQuery
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (e : Section11HadLREdge F m k N) :
    section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple e.1
        (hadLREdgeParamAsFullNonzero e.2).1 =
      section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e :=
  hadLRLeftSubspaceLinearMap_fullNonzero_eq_hadLREdgeQuery
    (F := F) (m := m) (k := k) tuple e.1 e.2

/-- The fiber of the tuple associator over a fixed tuple index. -/
def section11TupleFiberEquiv
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m N : ℕ} (i : Fin N) :
    {a : Section11HadLRLeft F m N // section11TupleIndex a = i} ≃
      HadAmbient F m × HadAmbient F m where
  toFun a := a.1.2
  invFun zy := ⟨(i, zy), rfl⟩
  left_inv a := by
    rcases a with ⟨a, ha⟩
    rcases a with ⟨j, zy⟩
    simp [section11TupleIndex] at ha ⊢
    subst ha
    rfl
  right_inv zy := rfl

/-- Uniform tuple association: each input tuple has the same number of left vertices. -/
@[simp]
theorem section11_tupleIndex_fiber_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m N : ℕ} (i : Fin N) :
    Fintype.card {a : Section11HadLRLeft F m N // section11TupleIndex a = i} =
      Fintype.card (HadAmbient F m × HadAmbient F m) :=
  Fintype.card_congr (section11TupleFiberEquiv (F := F) (m := m) (N := N) i)

/-- The left endpoint of a Section 11 outgoing-edge sample. -/
def section11EdgeLeft {F : Type} [Zero F] {m k N : ℕ}
    (e : Section11HadLREdge F m k N) : Section11HadLRLeft F m N :=
  e.1

/-- Outgoing edges from a fixed left vertex are exactly nonzero Had-LR edge parameters. -/
def section11EdgeFiberEquiv
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (a : Section11HadLRLeft F m N) :
    {e : Section11HadLREdge F m k N // section11EdgeLeft e = a} ≃
      HadLREdgeParam F k where
  toFun e := e.1.2
  invFun p := ⟨(a, p), rfl⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    rcases e with ⟨a', p⟩
    simp [section11EdgeLeft] at he ⊢
    subst he
    rfl
  right_inv p := rfl

/-- Construction 3 is left-regular, with degree `|F|^k · (|F|-1) · |F|`. -/
@[simp]
theorem section11_leftDegree_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (a : Section11HadLRLeft F m N) :
    Fintype.card {e : Section11HadLREdge F m k N // section11EdgeLeft e = a} =
      Fintype.card (HadLREdgeParam F k) :=
  Fintype.card_congr
    (section11EdgeFiberEquiv (F := F) (m := m) (k := k) (N := N) a)

/--
Proposition 11.0.4's sampling identity: a uniform outgoing edge from a fixed
left vertex is the same as a uniform Had-LR edge parameter.
-/
theorem section11_outgoingEventProb_eq_edgeParam
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (a : Section11HadLRLeft F m N)
    (P : Section11HadLREdge F m k N → Prop) :
    eventProb
        (fun e : {e : Section11HadLREdge F m k N // section11EdgeLeft e = a} =>
          P e.1) =
      eventProb (fun p : HadLREdgeParam F k => P (a, p)) :=
  eventProb_equiv
    (section11EdgeFiberEquiv (F := F) (m := m) (k := k) (N := N) a)
    (fun e : {e : Section11HadLREdge F m k N // section11EdgeLeft e = a} =>
      P e.1)
    (fun p : HadLREdgeParam F k => P (a, p))
    (by
      intro e
      rcases e with ⟨e, he⟩
      rcases e with ⟨a', p⟩
      simp [section11EdgeFiberEquiv, section11EdgeLeft] at he ⊢
      subst he
      rfl)

/-!
The next sampler associator puts the random base point `z` first.  This is the
paper's source of the exceptional zero-representative loss in Construction 3:
with the nonzero `α` edge coordinate fixed, the affine map in `z` is uniform.
-/

/-- Reassociate a Section 11 edge sample so the random base point `z` is first. -/
def section11EdgeBasePointFirstEquiv
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} :
    Section11HadLREdge F m k N ≃
      HadAmbient F m × ((Fin N × HadAmbient F m) × HadLREdgeParam F k) where
  toFun e := (e.1.2.1, ((e.1.1, e.1.2.2), e.2))
  invFun sample := ((sample.2.1.1, (sample.1, sample.2.1.2)), sample.2.2)
  left_inv e := by
    rcases e with ⟨⟨i, zy⟩, p⟩
    rcases zy with ⟨z, y⟩
    rfl
  right_inv sample := by
    rcases sample with ⟨z, rest⟩
    rcases rest with ⟨iy, p⟩
    rcases iy with ⟨i, y⟩
    rfl

@[simp]
theorem section11_hadAmbient_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} :
    Fintype.card (HadAmbient F m) = Fintype.card F ^ m := by
  simp [HadAmbient]

/-- The left-side size formula `|A| = N · |F|^m · |F|^m`. -/
@[simp]
theorem section11_left_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m N : ℕ} :
    Fintype.card (Section11HadLRLeft F m N) =
      N * Fintype.card (HadAmbient F m × HadAmbient F m) := by
  simp [Section11HadLRLeft, HadLRIndexedLeft]

/-- Explicit left-side size formula in terms of the field cardinality. -/
theorem section11_left_card_formula
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m N : ℕ} :
    Fintype.card (Section11HadLRLeft F m N) =
      N * (Fintype.card F ^ m * Fintype.card F ^ m) := by
  rw [section11_left_card]
  simp

/-- The nonzero scalar choices have cardinality `|F|-1`. -/
theorem section11_nonzeroScalar_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {α : F // α ≠ 0} = Fintype.card F - 1 := by
  classical
  have hzero : Fintype.card {α : F // α = 0} = 1 := by
    exact Fintype.card_subtype_eq (0 : F)
  rw [show Fintype.card {α : F // α ≠ 0} =
      Fintype.card F - Fintype.card {α : F // α = 0} from
    Fintype.card_subtype_compl (p := fun α : F => α = 0)]
  rw [hzero]

/-- Edge-parameter cardinality in the product form used by §11.2.1. -/
@[simp]
theorem section11_edgeParam_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} :
    Fintype.card (HadLREdgeParam F k) =
      Fintype.card (Fin k → F) *
        Fintype.card {α : F // α ≠ 0} * Fintype.card F := by
  simp [HadLREdgeParam, Nat.mul_assoc]

/-- Edge-parameter cardinality as `|F|^k · (|F|-1) · |F|`. -/
theorem section11_edgeParam_card_formula
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} :
    Fintype.card (HadLREdgeParam F k) =
      Fintype.card F ^ k * (Fintype.card F - 1) * Fintype.card F := by
  rw [section11_edgeParam_card]
  rw [Fintype.card_fun, Fintype.card_fin]
  rw [section11_nonzeroScalar_card]

/-- Total outgoing-edge sample cardinality before quotienting queried points to representatives. -/
@[simp]
theorem section11_edge_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} :
    Fintype.card (Section11HadLREdge F m k N) =
      Fintype.card (Section11HadLRLeft F m N) *
        Fintype.card (HadLREdgeParam F k) := by
  simp [Section11HadLREdge]

/--
Explicit outgoing-edge cardinality:
`N · |F|^m · |F|^m · |F|^k · (|F|-1) · |F|`.
-/
theorem section11_edge_card_formula
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} :
    Fintype.card (Section11HadLREdge F m k N) =
      (N * (Fintype.card F ^ m * Fintype.card F ^ m)) *
        (Fintype.card F ^ k * (Fintype.card F - 1) * Fintype.card F) := by
  rw [section11_edge_card]
  rw [section11_left_card]
  rw [section11_edgeParam_card_formula]
  simp

/-! ## Right-degree fiber counting -/

/-- The tuple-independent data left after isolating the random base point `z`. -/
abbrev Section11RightDegreeRest (F : Type) [Zero F] (m k N : ℕ) :=
  (Fin N × HadAmbient F m) × HadLREdgeParam F k

/--
For fixed tuple index, final vector `y`, and edge parameter, the queried point
is a nonzero scalar-affine image of the random base point `z`.
-/
theorem section11EdgeQuery_eq_smul_add_offset
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (i : Fin N) (z y : HadAmbient F m) (p : HadLREdgeParam F k) :
    section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
        tuple (((i, (z, y)), p)) =
      p.alpha • z +
        ((∑ j : Fin k, p.coeff j • tuple i j) + p.beta • y) := by
  ext r
  simp [section11EdgeQuery, hadLREdgeQuery, HadLREdgeParam.alpha,
    HadLREdgeParam.coeff, HadLREdgeParam.beta, Pi.add_apply, Pi.smul_apply]
  abel

/-! ## Proposition 11.0.3: comparison with the indexed Had-LR sampler -/

/--
Reassociate the Section 11 edge sampler as the indexed Had-LR sampler
`HadLRIndexedEdgeSample` of the DHK line-test-to-Had-LR analysis.
-/
def section11EdgeIndexedSampleEquiv
    {F : Type} [Zero F] {m k N : ℕ} :
    Section11HadLREdge F m k N ≃ HadLRIndexedEdgeSample F m k (Fin N) where
  toFun e := (e.1.1, (e.1.2, e.2))
  invFun sample := ((sample.1, sample.2.1), sample.2.2)
  left_inv e := by
    rcases e with ⟨a, p⟩
    rcases a with ⟨i, zy⟩
    rfl
  right_inv sample := by
    rcases sample with ⟨i, rest⟩
    rcases rest with ⟨zy, p⟩
    rfl

/--
The Section 11 edge event is exactly the indexed Had-LR outside-list event
after reassociating the finite sample space.
-/
theorem section11EdgeIndexedSampleEquiv_outsideListSatisfied
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (e : Section11HadLREdge F m k N) :
    hadLREdgeOutsideListSatisfied f Oracle candidates
        (tuple e.1.1) e.1.2.1 e.1.2.2 e.2 ↔
      hadLRIndexedEdgeOutsideListSatisfied
        (F := F) (m := m) (k := k) tuple f Oracle candidates
        (section11EdgeIndexedSampleEquiv
          (F := F) (m := m) (k := k) (N := N) e) := by
  rcases e with ⟨a, p⟩
  rcases a with ⟨i, zy⟩
  rcases zy with ⟨z, y⟩
  rfl

/--
Section 11 form of Proposition 11.0.3's distribution comparison: the
edge sampler has the same outside-list event probability as the indexed DHK
sampler, hence is bounded by the Had-lintest outside-list probability plus the
`1 / |F|` nonzero-scalar loss.
-/
theorem section11_eventProb_edgeOutsideListSatisfied_le_lintestOutside_add_inv_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    [Nonempty (Fin N)]
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F)) :
    eventProb (fun e : Section11HadLREdge F m k N =>
      hadLREdgeOutsideListSatisfied f Oracle candidates
        (tuple e.1.1) e.1.2.1 e.1.2.2 e.2) ≤
      linTestOutsideListAcceptProb f Oracle candidates +
        1 / (Fintype.card F : ℝ) := by
  have heq :
      eventProb (fun e : Section11HadLREdge F m k N =>
        hadLREdgeOutsideListSatisfied f Oracle candidates
          (tuple e.1.1) e.1.2.1 e.1.2.2 e.2) =
        eventProb
          (hadLRIndexedEdgeOutsideListSatisfied
            (F := F) (m := m) (k := k) tuple f Oracle candidates) := by
    refine eventProb_equiv
      (section11EdgeIndexedSampleEquiv
        (F := F) (m := m) (k := k) (N := N))
      (fun e : Section11HadLREdge F m k N =>
        hadLREdgeOutsideListSatisfied f Oracle candidates
          (tuple e.1.1) e.1.2.1 e.1.2.2 e.2)
      (hadLRIndexedEdgeOutsideListSatisfied
        (F := F) (m := m) (k := k) tuple f Oracle candidates) ?_
    intro e
    exact
      section11EdgeIndexedSampleEquiv_outsideListSatisfied
        (F := F) (m := m) (k := k) (N := N) tuple f Oracle candidates e
  rw [heq]
  exact
    eventProb_hadLRIndexedEdgeOutsideListSatisfied_le_lintestOutside_add_inv_card
      (F := F) (m := m) (k := k) tuple f Oracle candidates

/--
Concrete heavy-candidate Section 11 bound for Proposition 11.0.3: after
transporting from the indexed DHK sampler, the line-test outside-list theorem
and the `1 / |F|` conditioning loss give the paper's `O(δ)` bound.
-/
theorem section11_eventProb_edgeOutsideHeavyCandidates_le_three_delta
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    [Nonempty (Fin N)]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    eventProb (fun e : Section11HadLREdge F m k N =>
      hadLREdgeOutsideListSatisfied f Oracle
        (heavyLinearCandidates f (δ ^ (3 : ℕ)))
        (tuple e.1.1) e.1.2.1 e.1.2.2 e.2) ≤
      3 * δ := by
  have heq :
      eventProb (fun e : Section11HadLREdge F m k N =>
        hadLREdgeOutsideListSatisfied f Oracle
          (heavyLinearCandidates f (δ ^ (3 : ℕ)))
          (tuple e.1.1) e.1.2.1 e.1.2.2 e.2) =
        eventProb
          (hadLRIndexedEdgeOutsideListSatisfied
            (F := F) (m := m) (k := k) tuple f Oracle
            (heavyLinearCandidates f (δ ^ (3 : ℕ)))) := by
    refine eventProb_equiv
      (section11EdgeIndexedSampleEquiv
        (F := F) (m := m) (k := k) (N := N))
      (fun e : Section11HadLREdge F m k N =>
        hadLREdgeOutsideListSatisfied f Oracle
          (heavyLinearCandidates f (δ ^ (3 : ℕ)))
          (tuple e.1.1) e.1.2.1 e.1.2.2 e.2)
      (hadLRIndexedEdgeOutsideListSatisfied
        (F := F) (m := m) (k := k) tuple f Oracle
        (heavyLinearCandidates f (δ ^ (3 : ℕ)))) ?_
    intro e
    exact
      section11EdgeIndexedSampleEquiv_outsideListSatisfied
        (F := F) (m := m) (k := k) (N := N) tuple f Oracle
        (heavyLinearCandidates f (δ ^ (3 : ℕ))) e
  rw [heq]
  exact
    eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_three_delta_foldedConcrete
      (F := F) (m := m) (k := k) (ι := Fin N) tuple f Oracle
      hf hm hδ_pos hδ_le_one hcard_delta hsqrt_delta hDir

/-! ## Zero-representative probability loss -/

/--
For fixed tuple data, final line-test vector, and outgoing edge parameter,
randomizing the base point `z` makes the Had-LR query uniform.  Hence the
origin fiber has mass exactly `1 / |F^m|`.
-/
theorem section11_zeroQuery_randomBasePoint_eventProb_eq_inv_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ}
    (x : Fin k → HadAmbient F m) (y : HadAmbient F m)
    (p : HadLREdgeParam F k) :
    eventProb (fun z : HadAmbient F m => hadLREdgeQuery x z y p = 0) =
      1 / (Fintype.card (HadAmbient F m) : ℝ) := by
  have h := eventProb_hadLREdgeQuery_uniform_z (F := F) (m := m) (k := k)
    x y p (fun q : HadAmbient F m => q = 0)
  rw [h]
  exact eventProb_singleton_eq_inv_card (A := HadAmbient F m) 0

/--
Over the Section 11 edge sampler, the probability that the queried
ambient point is the origin is at most `1 / |F^m|`.  The proof uses the
base-point-first sampler associator above and averages the uniform fiber bound
over all remaining choices.
-/
theorem section11_zeroQuery_eventProb_le_inv_card_hadAmbient
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m) :
    eventProb (fun e : Section11HadLREdge F m k N =>
      section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e = 0) ≤
      1 / (Fintype.card (HadAmbient F m) : ℝ) := by
  classical
  let Rest := (Fin N × HadAmbient F m) × HadLREdgeParam F k
  let E : HadAmbient F m × Rest → Prop := fun sample =>
    hadLREdgeQuery (tuple sample.2.1.1) sample.1 sample.2.1.2 sample.2.2 = 0
  have heq :
      eventProb (fun e : Section11HadLREdge F m k N =>
        section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e = 0) =
        eventProb E := by
    refine eventProb_equiv
      (section11EdgeBasePointFirstEquiv (F := F) (m := m) (k := k) (N := N))
      (fun e : Section11HadLREdge F m k N =>
        section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e = 0)
      E ?_
    intro e
    rcases e with ⟨⟨i, zy⟩, p⟩
    rcases zy with ⟨z, y⟩
    rfl
  rw [heq]
  rw [eventProb_prod_eq_avg_left]
  unfold Probability.avg
  have hsum :
      (∑ rest : Rest,
          eventProb (fun z : HadAmbient F m => E (z, rest))) ≤
        ∑ _rest : Rest, 1 / (Fintype.card (HadAmbient F m) : ℝ) := by
    apply Finset.sum_le_sum
    intro rest _hrest
    rcases rest with ⟨iy, p⟩
    rcases iy with ⟨i, y⟩
    rw [section11_zeroQuery_randomBasePoint_eventProb_eq_inv_card
      (F := F) (m := m) (k := k) (x := tuple i) (y := y) (p := p)]
  by_cases hRest : Fintype.card Rest = 0
  · have _hEmpty : IsEmpty Rest := Fintype.card_eq_zero_iff.mp hRest
    simp
  · have hcard : (Fintype.card Rest : ℝ) ≠ 0 := by
      exact_mod_cast hRest
    calc
      (∑ rest : Rest, eventProb (fun z : HadAmbient F m => E (z, rest))) /
          (Fintype.card Rest : ℝ)
          ≤ (∑ _rest : Rest, 1 / (Fintype.card (HadAmbient F m) : ℝ)) /
              (Fintype.card Rest : ℝ) := by
            exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
      _ = 1 / (Fintype.card (HadAmbient F m) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-! ## Folded representative right side -/

/-- Construction 3 right vertices as folded representatives: zero plus projective directions. -/
abbrev Section11HadLRRight (Dir : Type) :=
  Option Dir

/-- The ambient representative attached to a folded right vertex. -/
def section11RightPoint
    {F Dir : Type} {m : ℕ} [Field F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir) :
    Section11HadLRRight Dir → HadAmbient F m
  | none => 0
  | some d => S.rep d

/-- The folded representative of an ambient point. -/
def section11RightOfPoint
    {F Dir : Type} {m : ℕ} [Field F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (x : HadAmbient F m) : Section11HadLRRight Dir :=
  match S.encode x with
  | none => none
  | some du => some du.1

/-- The scalar relating an ambient point to its folded representative. -/
def section11RightScalar
    {F Dir : Type} {m : ℕ} [Field F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (x : HadAmbient F m) : F :=
  match S.encode x with
  | none => 1
  | some du => du.2

/-- In the orbit-section model, only the zero vector encodes as the zero representative. -/
theorem section11_encode_eq_none_iff_zero
    {F Dir : Type} {m : ℕ} [Field F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    {x : HadAmbient F m} :
    S.encode x = none ↔ x = 0 := by
  constructor
  · intro hx
    apply S.encode.injective
    rw [hx, S.encode_zero]
  · intro hx
    rw [hx, S.encode_zero]

/-- A folded right endpoint is the zero representative exactly at the origin. -/
theorem section11_rightOfPoint_eq_none_iff_zero
    {F Dir : Type} {m : ℕ} [Field F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    {x : HadAmbient F m} :
    section11RightOfPoint S x = none ↔ x = 0 := by
  unfold section11RightOfPoint
  cases hx : S.encode x with
  | none =>
      constructor
      · intro _
        exact (section11_encode_eq_none_iff_zero S).mp hx
      · intro _
        rfl
  | some du =>
      constructor
      · intro hnone
        cases hnone
      · intro hx0
        have hnone : S.encode x = none := by
          rw [hx0, S.encode_zero]
        rw [hx] at hnone
        contradiction

/--
Over the Section 11 edge sampler, the folded zero representative is queried
with probability at most `1 / |F^m|`.
-/
theorem section11_zeroRepresentative_eventProb_le_inv_card_hadAmbient
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m) :
    eventProb (fun e : Section11HadLREdge F m k N =>
      section11RightOfPoint S
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) = none) ≤
      1 / (Fintype.card (HadAmbient F m) : ℝ) := by
  have hpred :
      (fun e : Section11HadLREdge F m k N =>
        section11RightOfPoint S
          (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) = none) =
        fun e : Section11HadLREdge F m k N =>
          section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e = 0 := by
    funext e
    exact propext (section11_rightOfPoint_eq_none_iff_zero S)
  rw [hpred]
  exact section11_zeroQuery_eventProb_le_inv_card_hadAmbient
    (F := F) (m := m) (k := k) (N := N) tuple

/--
In positive dimension, the Section 11 folded zero-representative loss is at
most `1 / |F|`, the exceptional term used in the Had-LR reader analysis.
-/
theorem section11_zeroRepresentative_eventProb_le_inv_card_field
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (hm : 0 < m) :
    eventProb (fun e : Section11HadLREdge F m k N =>
      section11RightOfPoint S
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) = none) ≤
      1 / (Fintype.card F : ℝ) :=
  (section11_zeroRepresentative_eventProb_le_inv_card_hadAmbient
    (F := F) (m := m) (k := k) (N := N) S tuple).trans
      (inv_card_hadAmbient_le_inv_card_field_of_pos (F := F) (m := m) hm)

/--
Every ambient point is its folded representative times the scalar selected by
the orbit-section decomposition.  For the zero representative we choose scalar
`1`, which is harmless because the representative is `0`.
-/
theorem section11_point_eq_scalar_smul_rightPoint
    {F Dir : Type} {m : ℕ} [Field F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (x : HadAmbient F m) :
    x = section11RightScalar S x • section11RightPoint S (section11RightOfPoint S x) := by
  unfold section11RightScalar section11RightPoint section11RightOfPoint
  cases hx : S.encode x with
  | none =>
      have hx0 : x = 0 := (section11_encode_eq_none_iff_zero S).mp hx
      simp [hx0]
  | some du =>
      rcases du with ⟨d, u⟩
      have hx_decode : x = S.encode.symm (some (d, u)) := by
        rw [← hx]
        simp
      rw [hx_decode, S.encode_symm_some]

/--
The homogeneous ambient word induced from a folded right-side assignment.

The zero representative's stored B-label is intentionally ignored: the folded
linearity theorem works with homogeneous extensions, so the ambient value at
zero is forced to be `0`.
-/
def section11FoldedRightValue
    {F Dir : Type} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (x : HadAmbient F m) : F :=
  S.extension (fun d => fieldValueOfDecoded (CB (some d))) x

/-- The folded right-side ambient word is zero at the origin. -/
@[simp]
theorem section11FoldedRightValue_zero
    {F Dir : Type} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded) :
    section11FoldedRightValue S CB 0 = 0 := by
  simp [section11FoldedRightValue]

/-- The folded right-side ambient word is homogeneous, as required by Theorem 19. -/
theorem section11FoldedRightValue_homogeneous
    {F Dir : Type} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded) :
    HomogeneousWord (section11FoldedRightValue S CB) := by
  unfold section11FoldedRightValue
  exact S.extension_homogeneous_hadAmbient
    (fun d => fieldValueOfDecoded (CB (some d)))

/--
Section 11 folded-word form of Proposition 11.0.3's outside-list bound.

This specializes the transported Had-LR/line-test comparison to the
homogeneous folded right-side word induced by a Section 11 B-assignment and
absorbs the field losses supplied by Lemma 8.3's `δ_min`.
-/
theorem section11_eventProb_edgeOutsideHeavyCandidates_le_soundness
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [Nonempty (Fin N)]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (Oracle : LinTestOracle F m)
    (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard)
    {δ soundnessConstant : ℝ}
    (hm : 0 < m)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hsound : 3 ≤ soundnessConstant)
    (hδ_min : hadLRDeltaMin source ≤ δ)
    (hδ_lt : δ < 1) :
    eventProb (fun e : Section11HadLREdge F m k N =>
      hadLREdgeOutsideListSatisfied (section11FoldedRightValue S CB) Oracle
        (heavyLinearCandidates
          (section11FoldedRightValue S CB) (δ ^ (3 : ℕ)))
        (tuple e.1.1) e.1.2.1 e.1.2.2 e.2) ≤
      soundnessConstant * δ := by
  classical
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ_min
  have hδ_le_one : δ ≤ 1 := le_of_lt hδ_lt
  calc
    eventProb (fun e : Section11HadLREdge F m k N =>
      hadLREdgeOutsideListSatisfied (section11FoldedRightValue S CB) Oracle
        (heavyLinearCandidates
          (section11FoldedRightValue S CB) (δ ^ (3 : ℕ)))
        (tuple e.1.1) e.1.2.1 e.1.2.2 e.2) ≤
        3 * δ := by
          exact
            section11_eventProb_edgeOutsideHeavyCandidates_le_three_delta
              (F := F) (m := m) (k := k) (N := N)
              tuple (section11FoldedRightValue S CB) Oracle
              (section11FoldedRightValue_homogeneous S CB)
              hm hδ_pos hδ_le_one
              (hadLR_inv_card_le_delta_cube_of_deltaMin_le
                (F := F) source hcard hδ_min hδ_le_one)
              (hadLR_inv_sqrt_card_le_delta_cube_of_deltaMin_le
                (F := F) source hcard hδ_min)
              hDir
    _ ≤ soundnessConstant * δ := by
        exact mul_le_mul_of_nonneg_right hsound hδ_pos.le

/-- Evaluation of the folded right-side ambient word on a nonzero orbit fiber. -/
theorem section11FoldedRightValue_of_encode_some
    {F Dir : Type} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    {x : HadAmbient F m} {d : Dir} {u : Fˣ}
    (hx : S.encode x = some (d, u)) :
    section11FoldedRightValue S CB x = (u : F) * fieldValueOfDecoded (CB (some d)) := by
  simp [section11FoldedRightValue, HomogeneousOrbitSection.extension, hx]

/-! ## Uniform structure, maps, and encoding -/

/--
The Section 11 A-side Hadamard alphabet in product coordinates.

The paper writes this alphabet as the Hadamard domain over `F^(k+2)`.  The
Had-LR analytic stack represents the same parameter space as
`HadLRLinTestParam F k = F × (F^k × F)`, with coordinates
`(t_{k+1}, (t_1,...,t_k), t_{k+2})`.
-/
abbrev section11LeftAlphabet
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    FunctionDomain where
  Point := HadLRLinTestParam F k
  Value := F
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := {g | ∃ L : HadLRLinTestParam F k →ₗ[F] F, g = fun q => L q}
  decoded := {g | ∃ L : HadLRLinTestParam F k →ₗ[F] F, g = fun q => L q}
  encoded_subset_decoded := Set.Subset.refl _

/-- Evaluation of a concrete Hadamard encoded message as a field value. -/
def section11HadamardEncodedValue
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f : (hadamardFunctionDomain F m).Encoded) (x : HadAmbient F m) : F :=
  f.1 x

/-- Evaluation of a concrete Hadamard decoded message as a field value. -/
def section11HadamardDecodedValue
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f : (hadamardFunctionDomain F m).Decoded) (x : HadAmbient F m) : F :=
  f.1 x

/-- Evaluation of a Section 11 A-side decoded label on a Had-LR parameter. -/
def section11LeftDecodedValue
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (sigmaA : (section11LeftAlphabet F k).Decoded) (q : HadLRLinTestParam F k) : F :=
  sigmaA.1 q

/--
The linear map carried by a decoded Section 11 A-side label.

Decoded A-labels are Hadamard words on `F^(k+2)`, so by definition each one is
represented by a linear functional on `HadLRLinTestParam F k`.
-/
def section11LeftDecodedLinear
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (sigmaA : (section11LeftAlphabet F k).Decoded) :
    HadLRLinTestParam F k →ₗ[F] F :=
  Classical.choose sigmaA.2

@[simp]
theorem section11LeftDecodedLinear_apply
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (sigmaA : (section11LeftAlphabet F k).Decoded) (q : HadLRLinTestParam F k) :
    section11LeftDecodedLinear sigmaA q = section11LeftDecodedValue sigmaA q := by
  unfold section11LeftDecodedLinear section11LeftDecodedValue
  exact (congrFun (Classical.choose_spec sigmaA.2) q).symm

/-- Coordinate index for the paper's `F^(k+2)` Had-LR parameter space. -/
abbrev section11LeftParamCoordIndex (k : ℕ) : Type :=
  PUnit ⊕ (Fin k ⊕ PUnit)

/--
The product-form Had-LR parameter `F × (F^k × F)` is linearly the paper's
coordinate space `F^(k+2)`.
-/
def section11LeftParamCoordLinearEquiv
    (F : Type) [Semiring F] (k : ℕ) :
    HadLRLinTestParam F k ≃ₗ[F] (section11LeftParamCoordIndex k → F) where
  toFun p
    | Sum.inl _ => p.alpha
    | Sum.inr (Sum.inl j) => p.coeff j
    | Sum.inr (Sum.inr _) => p.beta
  invFun f :=
    (f (Sum.inl PUnit.unit),
      (fun j => f (Sum.inr (Sum.inl j)), f (Sum.inr (Sum.inr PUnit.unit))))
  left_inv p := by
    rcases p with ⟨alpha, coeff, beta⟩
    rfl
  right_inv f := by
    ext i
    rcases i with _ | j
    · rfl
    · rcases j with j | _
      · rfl
      · rfl
  map_add' p q := by
    ext i
    rcases i with _ | j
    · rfl
    · rcases j with j | _
      · rfl
      · rfl
  map_smul' c p := by
    ext i
    rcases i with _ | j
    · rfl
    · rcases j with j | _
      · rfl
      · rfl

/-- Decoded Section 11 A-labels are exactly linear functionals on the `F^(k+2)` parameter space. -/
def section11LeftDecodedLinearEquiv
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    (section11LeftAlphabet F k).Decoded ≃ (HadLRLinTestParam F k →ₗ[F] F) where
  toFun := section11LeftDecodedLinear
  invFun L := ⟨fun q => L q, ⟨L, rfl⟩⟩
  left_inv sigmaA := by
    ext q
    exact section11LeftDecodedLinear_apply sigmaA q
  right_inv L := by
    apply LinearMap.ext
    intro q
    unfold section11LeftDecodedLinear
    exact (congrFun
      (Classical.choose_spec
        (show ∃ L' : HadLRLinTestParam F k →ₗ[F] F, (fun x => L x) = fun x => L' x from
          ⟨L, rfl⟩)) q).symm

/-- The Section 11 A-side decoded alphabet has exactly `|F|^(k+2)` labels. -/
theorem section11LeftAlphabet_decoded_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    @Fintype.card (section11LeftAlphabet F k).Decoded
        (FunctionDomain.decodedFintype (section11LeftAlphabet F k)) =
      Fintype.card F ^ (k + 2) := by
  classical
  let : Fintype (((section11LeftParamCoordIndex k) → F) →ₗ[F] F) :=
    Fintype.ofEquiv ((section11LeftParamCoordIndex k) → F)
      (PCP.FiniteLinearAlgebra.piDualEquiv (section11LeftParamCoordIndex k) F).toEquiv
  let : Fintype (HadLRLinTestParam F k →ₗ[F] F) :=
    Fintype.ofEquiv (((section11LeftParamCoordIndex k) → F) →ₗ[F] F)
      ((LinearEquiv.arrowCongr
        (section11LeftParamCoordLinearEquiv F k) (LinearEquiv.refl F F)).toEquiv.symm)
  let : Fintype (section11LeftAlphabet F k).Decoded :=
    FunctionDomain.decodedFintype (section11LeftAlphabet F k)
  calc
    @Fintype.card (section11LeftAlphabet F k).Decoded inferInstance =
        Fintype.card (HadLRLinTestParam F k →ₗ[F] F) :=
      Fintype.card_congr (section11LeftDecodedLinearEquiv (F := F) k)
    _ = Fintype.card (((section11LeftParamCoordIndex k) → F) →ₗ[F] F) :=
      Fintype.card_congr
        ((LinearEquiv.arrowCongr
          (section11LeftParamCoordLinearEquiv F k) (LinearEquiv.refl F F)).toEquiv)
    _ = Fintype.card ((section11LeftParamCoordIndex k) → F) :=
      (Fintype.card_congr
        (PCP.FiniteLinearAlgebra.piDualEquiv (section11LeftParamCoordIndex k) F).toEquiv).symm
    _ = Fintype.card F ^ (k + 2) := by
      simp [section11LeftParamCoordIndex]
      congr 1
      omega

/-- Logarithmic size of the Section 11 A-side decoded alphabet. -/
theorem section11LeftAlphabet_logNatSize_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    PCP.logNatSize
        (@Fintype.card (section11LeftAlphabet F k).Decoded
          (FunctionDomain.decodedFintype (section11LeftAlphabet F k))) ≤
      ((k + 2 : ℕ) : ℝ) * PCP.logNatSize (Fintype.card F) := by
  rw [section11LeftAlphabet_decoded_card (F := F) k]
  exact logNatSize_pow_le_mul (Fintype.card F) (k + 2) (by omega)

/--
Fixed-factor form of `section11LeftAlphabet_logNatSize_le`: since Lemma 8.3 uses block length
`k+1`, the log-size of the `F^(k+2)` left alphabet is at most `2·block·log |F|`.
-/
theorem section11LeftAlphabet_logNatSize_le_two_block
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    PCP.logNatSize
        (@Fintype.card (section11LeftAlphabet F k).Decoded
          (FunctionDomain.decodedFintype (section11LeftAlphabet F k))) ≤
      2 * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize (Fintype.card F) := by
  have hbase := section11LeftAlphabet_logNatSize_le (F := F) k
  have hdim : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
    have hdim_nat : k + 2 ≤ 2 * (k + 1) := by omega
    exact_mod_cast hdim_nat
  exact le_trans hbase
    (mul_le_mul_of_nonneg_right hdim (le_of_lt (logNatSize_pos (Fintype.card F))))

/-! ## Proposition 11.0.3 probabilistic-oracle layer -/

/--
Finite random-function marginal with an arbitrary sampled index map.

If `choice : X → Y` is uniform and `z : Z` is sampled independently, then
`choice (index z)` is uniform over `Y`, even though `index z` need not be
injective or uniform.  This is the finite probability lemma behind the paper's
probabilistic oracle in Proposition 11.0.3.
-/
theorem eventProb_randomFunction_evalAt_event_eq_product
    {X Y Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    (index : Z → X) (E : Z → Y → Prop) :
    eventProb (fun sample : (X → Y) × Z =>
      E sample.2 (sample.1 (index sample.2))) =
        eventProb (fun sample : Z × Y => E sample.1 sample.2) := by
  classical
  have hfiber :
      ∀ z : Z,
        eventProb (fun choice : X → Y => E z (choice (index z))) =
          eventProb (fun y : Y => E z y) := by
    intro z
    have : Nonempty ({x : X // x ≠ index z} → Y) := inferInstance
    refine (eventProb_equiv
      (functionEvalEquiv (V := X) (F := Y) (index z))
      (fun choice : X → Y => E z (choice (index z)))
      (fun sample : Y × ({x : X // x ≠ index z} → Y) => E z sample.1)
      ?_).trans ?_
    · intro choice
      rfl
    · rw [eventProb_prod_eq_avg_right]
      have hconst :
          Probability.avg (fun y : Y =>
            eventProb (fun _rest : {x : X // x ≠ index z} → Y => E z y)) =
            Probability.avg (fun y : Y => Agreement.propIndicator (E z y)) := by
        apply congrArg Probability.avg
        funext y
        exact PCP.DHK.HadLintest.eventProb_const (Ω := {x : X // x ≠ index z} → Y) (P := E z y)
      rw [hconst]
      rfl
  calc
    eventProb (fun sample : (X → Y) × Z =>
        E sample.2 (sample.1 (index sample.2)))
        = Probability.avg (fun z : Z =>
            eventProb (fun choice : X → Y => E z (choice (index z)))) := by
          rw [eventProb_prod_eq_avg_left]
    _ = Probability.avg (fun z : Z => eventProb (fun y : Y => E z y)) := by
          apply congrArg Probability.avg
          funext z
          exact hfiber z
    _ = eventProb (fun sample : Z × Y => E sample.1 sample.2) := by
          rw [eventProb_prod_eq_avg_right]

/--
The full Had-LR parameter used by the paper's probabilistic oracle:
`(α,t,β)` is sent to `(α,αt,β)`, matching
`C_A(a)(α t_1,\ldots,α t_k,α,β)`.
-/
def section11PaperFullParam
    {F : Type} [Mul F] {k : ℕ} (q : HadLRLinTestParam F k) :
    HadLRLinTestParam F k :=
  (q.alpha, (fun j => q.alpha * q.coeff j, q.beta))

@[simp]
theorem section11PaperFullParam_alpha
    {F : Type} [Mul F] {k : ℕ} (q : HadLRLinTestParam F k) :
    (section11PaperFullParam (F := F) (k := k) q).alpha = q.alpha := by
  rfl

@[simp]
theorem section11PaperFullParam_coeff
    {F : Type} [Mul F] {k : ℕ} (q : HadLRLinTestParam F k) (j : Fin k) :
    (section11PaperFullParam (F := F) (k := k) q).coeff j =
      q.alpha * q.coeff j := by
  rfl

@[simp]
theorem section11PaperFullParam_beta
    {F : Type} [Mul F] {k : ℕ} (q : HadLRLinTestParam F k) :
    (section11PaperFullParam (F := F) (k := k) q).beta = q.beta := by
  rfl

/-- Linear map from the two line-test plane parameters to the full Had-LR label. -/
def section11PlaneToFullParam
    {F : Type} [Field F] {k : ℕ} (t : Fin k → F) :
    HadPlaneParam F →ₗ[F] HadLRLinTestParam F k where
  toFun s := (s 0, (fun j => s 0 * t j, s 1))
  map_add' s r := by
    ext j <;>
      simp [Pi.add_apply, add_mul]
  map_smul' c s := by
    ext j <;>
      simp [Pi.smul_apply, mul_assoc]

@[simp]
theorem section11PlaneToFullParam_apply
    {F : Type} [Field F] {k : ℕ} (t : Fin k → F) (s : HadPlaneParam F) :
    section11PlaneToFullParam (F := F) (k := k) t s =
      (s 0, (fun j => s 0 * t j, s 1)) := by
  rfl

/--
The deterministic oracle obtained after fixing all random choices of the
paper's probabilistic oracle.  At a view `(u,y)` it chooses a tuple index `i`
and shift vector `t`, rewrites `u = z + Σ t_j x_{i,j}`, and returns the
linear plane answer induced by `C_A(i,z,y)`.
-/
def section11ProbabilisticOracle
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (choice : HadAmbient F m × HadAmbient F m → Fin N × (Fin k → F)) :
    LinTestOracle F m :=
  fun view =>
    let i := (choice view).1
    let t := (choice view).2
    let z := view.1 - ∑ j : Fin k, t j • tuple i j
    (section11LeftDecodedLinear (CA (i, (z, view.2)))).comp
      (section11PlaneToFullParam (F := F) (k := k) t)

/-- The value of the random choice function of the probabilistic oracle at one view: a tuple
index `i` and a shift vector `t ∈ F^k`. -/
abbrev Section11OracleChoiceValue (F : Type) (k N : ℕ) :=
  Fin N × (Fin k → F)

/--
The line-test sample together with the random oracle's value at its sampled
view is equivalent to the paper's inline sampler:
choose `a=(i,z,y) ∈ A`, choose `t ∈ F^k`, and choose the two line-test
coordinates `(α,β)`.
-/
def section11LinTestInlineSampleEquiv
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m) :
    LinTestSample F m × Section11OracleChoiceValue F k N ≃
      Section11HadLRLeft F m N × HadLRLinTestParam F k where
  toFun sample :=
    let R := sample.1
    let i := sample.2.1
    let t := sample.2.2
    ((i, (R.z - ∑ j : Fin k, t j • tuple i j, R.y)),
      (R.t 0, (t, R.t 1)))
  invFun sample :=
    (hadLRShiftedLinTestSample
      (F := F) (m := m) (k := k)
      (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2,
      (sample.1.1, sample.2.coeff))
  left_inv sample := by
    rcases sample with ⟨R, choice⟩
    rcases choice with ⟨i, t⟩
    cases R with
    | mk u y s =>
        simp [hadLRShiftedLinTestSample, HadLRLinTestParam.coeff]
        ext r
        fin_cases r
        · simp [hadLRPlaneParamOfLinTestParam, HadLRLinTestParam.alpha]
        · simp [hadLRPlaneParamOfLinTestParam, HadLRLinTestParam.beta]
  right_inv sample := by
    rcases sample with ⟨a, q⟩
    rcases a with ⟨i, zy⟩
    rcases zy with ⟨z, y⟩
    rcases q with ⟨alpha, tb⟩
    rcases tb with ⟨t, beta⟩
    simp [hadLRShiftedLinTestSample, HadLRLinTestParam.coeff,
      HadLRLinTestParam.alpha, HadLRLinTestParam.beta]

/-- Proposition 11.0.3's inline line-test read/outside-list event. -/
def section11InlineLinTestReadOutsideEvent
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (sample : Section11HadLRLeft F m N × HadLRLinTestParam F k) : Prop :=
  section11LeftDecodedLinear (CA sample.1)
      (section11PaperFullParam (F := F) (k := k) sample.2) =
    f (hadLRShiftedLinTestQuery
      (F := F) (m := m) (k := k)
      (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2) ∧
    outsideLinearValueList f candidates
      (hadLRShiftedLinTestQuery
        (F := F) (m := m) (k := k)
        (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2)

/--
The same event after replacing the random oracle by the sampled choice at the
line-test view.
-/
def section11RandomOracleEvalReadOutsideEvent
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (sample : LinTestSample F m × Section11OracleChoiceValue F k N) : Prop :=
  let R := sample.1
  let i := sample.2.1
  let t := sample.2.2
  let a : Section11HadLRLeft F m N :=
    (i, (R.z - ∑ j : Fin k, t j • tuple i j, R.y))
  let q : HadLRLinTestParam F k := (R.t 0, (t, R.t 1))
  section11LeftDecodedLinear (CA a)
      (section11PaperFullParam (F := F) (k := k) q) =
    f R.query ∧
    outsideLinearValueList f candidates R.query

/-- The inline sampler and random-oracle-evaluation sampler define the same event. -/
theorem section11LinTestInlineSampleEquiv_readOutsideEvent
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (sample : LinTestSample F m × Section11OracleChoiceValue F k N) :
    section11RandomOracleEvalReadOutsideEvent
        (F := F) (m := m) (k := k) (N := N) tuple f CA candidates sample ↔
      section11InlineLinTestReadOutsideEvent
        (F := F) (m := m) (k := k) (N := N) tuple f CA candidates
        (section11LinTestInlineSampleEquiv
          (F := F) (m := m) (k := k) (N := N) tuple sample) := by
  rcases sample with ⟨R, choice⟩
  rcases choice with ⟨i, t⟩
  cases R with
  | mk u y s =>
      have hquery :
          s 0 • u + s 1 • y =
            HadLRLinTestParam.alpha (s 0, t, s 1) • (u - ∑ x, t x • tuple i x) +
                HadLRLinTestParam.alpha (s 0, t, s 1) •
                  ∑ x, HadLRLinTestParam.coeff (s 0, t, s 1) x • tuple i x +
              HadLRLinTestParam.beta (s 0, t, s 1) • y := by
        ext r
        simp [HadLRLinTestParam.alpha, HadLRLinTestParam.coeff,
          HadLRLinTestParam.beta, Pi.smul_apply, Pi.sub_apply]
        ring
      simp [section11RandomOracleEvalReadOutsideEvent,
        section11InlineLinTestReadOutsideEvent,
        section11LinTestInlineSampleEquiv,
        hadLRShiftedLinTestQuery, LinTestSample.query,
        LinTestSample.planeLinearMap, hquery]

/--
For a fixed choice-function oracle, the ordinary line-test event at `R` only
uses the choice made at `R.view`, and is exactly the sampled-choice event.
-/
theorem section11ProbabilisticOracle_lineEvent_iff_evalEvent
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (choice : HadAmbient F m × HadAmbient F m → Section11OracleChoiceValue F k N)
    (R : LinTestSample F m) :
    linTestOutsideListAccepts f
        (section11ProbabilisticOracle
          (F := F) (m := m) (k := k) (N := N) tuple CA choice)
        candidates R ↔
      section11RandomOracleEvalReadOutsideEvent
        (F := F) (m := m) (k := k) (N := N) tuple f CA candidates
        (R, choice R.view) := by
  rcases R with ⟨u, y, s⟩
  rcases hchoice : choice (u, y) with ⟨i, t⟩
  simp [linTestOutsideListAccepts, linTestAccepts, LinTestSample.oracleValue,
    LinTestSample.view, section11ProbabilisticOracle,
    section11RandomOracleEvalReadOutsideEvent, section11PaperFullParam,
    HadLRLinTestParam.alpha, HadLRLinTestParam.coeff, HadLRLinTestParam.beta,
    hchoice]

/--
Proposition 11.0.3 line-test bound for the inline sampler, following the paper.

This is the formal version of the paragraph that “implicitly defines” a
probabilistic oracle: fix all oracle choices as a finite random function,
apply Theorem 19 to every fixed choice-function, then use the one-view
random-function marginal to recover the inline sampler.
-/
theorem section11_eventProb_inlineReadOutsideHeavyCandidates_le_two_delta
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    [Nonempty (Fin N)]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    eventProb
      (section11InlineLinTestReadOutsideEvent
        (F := F) (m := m) (k := k) (N := N)
        tuple f CA (heavyLinearCandidates f (δ ^ (3 : ℕ)))) ≤
      2 * δ := by
  classical
  have : Nonempty (LinTestSample F m) :=
    ⟨{ z := Classical.arbitrary (HadAmbient F m),
       y := Classical.arbitrary (HadAmbient F m),
       t := fun _ => 0 }⟩
  let View := HadAmbient F m × HadAmbient F m
  let ChoiceValue := Section11OracleChoiceValue F k N
  let Choice := View → ChoiceValue
  let candidates : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let randomEvent : Choice × LinTestSample F m → Prop := fun sample =>
    linTestOutsideListAccepts f
      (section11ProbabilisticOracle
        (F := F) (m := m) (k := k) (N := N) tuple CA sample.1)
      candidates sample.2
  let evalEvent : LinTestSample F m × ChoiceValue → Prop :=
    section11RandomOracleEvalReadOutsideEvent
      (F := F) (m := m) (k := k) (N := N) tuple f CA candidates
  let inlineEvent : Section11HadLRLeft F m N × HadLRLinTestParam F k → Prop :=
    section11InlineLinTestReadOutsideEvent
      (F := F) (m := m) (k := k) (N := N) tuple f CA candidates
  have hrandom_le : eventProb randomEvent ≤ 2 * δ := by
    refine eventProb_prod_le_of_right_fiber_bound
      (A := Choice) (B := LinTestSample F m) randomEvent ?_
    intro choice
    exact
      linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller
        (F := F) (m := m) f hf hm hδ_pos hcard_delta hsqrt_delta hDir
        (section11ProbabilisticOracle
          (F := F) (m := m) (k := k) (N := N) tuple CA choice)
  have hrandom_eq_eval : eventProb randomEvent = eventProb evalEvent := by
    have hpoint :
        randomEvent =
          fun sample : Choice × LinTestSample F m =>
            evalEvent (sample.2, sample.1 (LinTestSample.view sample.2)) := by
      funext sample
      exact propext
        (section11ProbabilisticOracle_lineEvent_iff_evalEvent
          (F := F) (m := m) (k := k) (N := N)
          tuple f CA candidates sample.1 sample.2)
    rw [hpoint]
    exact
      eventProb_randomFunction_evalAt_event_eq_product
        (X := View) (Y := ChoiceValue) (Z := LinTestSample F m)
        (fun R : LinTestSample F m => LinTestSample.view R)
        (fun R choiceValue => evalEvent (R, choiceValue))
  have heval_eq_inline : eventProb evalEvent = eventProb inlineEvent := by
    refine eventProb_equiv
      (section11LinTestInlineSampleEquiv
        (F := F) (m := m) (k := k) (N := N) tuple)
      evalEvent inlineEvent ?_
    intro sample
    exact
      section11LinTestInlineSampleEquiv_readOutsideEvent
        (F := F) (m := m) (k := k) (N := N)
        tuple f CA candidates sample
  rw [← heval_eq_inline, ← hrandom_eq_eval]
  exact hrandom_le

@[simp]
theorem section11PaperFullParam_nonzeroOfEdgeParam
    {F : Type} [Field F] {k : ℕ} (p : HadLREdgeParam F k) :
    section11PaperFullParam
        (F := F) (k := k) (hadLRLinTestNonzeroOfEdgeParam p).1 =
      (hadLREdgeParamAsFullNonzero p).1 := by
  rcases p with ⟨coeff, ab⟩
  rcases ab with ⟨alpha, beta⟩
  rcases alpha with ⟨alpha, halpha⟩
  ext j <;>
    simp [section11PaperFullParam, hadLRLinTestNonzeroOfEdgeParam,
      hadLREdgeParamAsFullNonzero, HadLRLinTestParam.alpha,
      HadLRLinTestParam.coeff, HadLRLinTestParam.beta,
      HadLREdgeParam.alpha, HadLREdgeParam.coeff, HadLREdgeParam.beta,
      halpha]

theorem section11ShiftedQuery_nonzeroOfEdgeParam_eq_edgeQuery
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ}
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLREdgeParam F k) :
    hadLRShiftedLinTestQuery
        (F := F) (m := m) (k := k)
        x z y (hadLRLinTestNonzeroOfEdgeParam p).1 =
      hadLREdgeQuery (F := F) (m := m) (k := k) x z y p := by
  have hquery :=
    hadLREdgeQuery_of_lintestNonzero_eq_shiftedLinTestQuery
      (F := F) (m := m) (k := k) x z y (hadLRLinTestNonzeroOfEdgeParam p)
  have hp :
      hadLREdgeParamOfLinTestNonzero (hadLRLinTestNonzeroOfEdgeParam p) = p :=
    (hadLRLinTestNonzeroEquivEdgeParam (F := F) (k := k)).right_inv p
  rw [hp] at hquery
  exact hquery.symm

/-- Section 11 edge event: the A-label reads the folded right word outside the heavy list. -/
def section11ReadOutsideHeavyCandidatesEvent
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (e : Section11HadLREdge F m k N) : Prop :=
  section11LeftDecodedLinear (CA e.1)
      (hadLREdgeParamAsFullNonzero e.2).1 =
    f (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) ∧
    outsideLinearValueList f candidates
      (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e)

/--
Proposition 11.0.3 for the Section 11 edge sampler, with the
probabilistic-oracle line-test bound transported through the nonzero-scalar
change of variables.
-/
theorem section11_eventProb_readOutsideHeavyCandidates_le_three_delta
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    [Nonempty (Fin N)]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    eventProb
      (section11ReadOutsideHeavyCandidatesEvent
        (F := F) (m := m) (k := k) (N := N)
        tuple f CA (heavyLinearCandidates f (δ ^ (3 : ℕ)))) ≤
      3 * δ := by
  classical
  let candidates : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let inlineEvent : Section11HadLRLeft F m N × HadLRLinTestParam F k → Prop :=
    section11InlineLinTestReadOutsideEvent
      (F := F) (m := m) (k := k) (N := N) tuple f CA candidates
  have hcond :=
    eventProb_hadLREdgeParamProduct_le_lintestParamProduct_add_inv_card
      (F := F) (k := k) (Z := Section11HadLRLeft F m N)
      (fun a q => inlineEvent (a, q))
  have hedge_eq :
      eventProb
        (section11ReadOutsideHeavyCandidatesEvent
          (F := F) (m := m) (k := k) (N := N) tuple f CA candidates) =
        eventProb (fun sample : Section11HadLRLeft F m N × HadLREdgeParam F k =>
          inlineEvent (sample.1, (hadLRLinTestNonzeroOfEdgeParam sample.2).1)) := by
    apply congrArg eventProb
    funext sample
    rcases sample with ⟨a, p⟩
    rcases a with ⟨i, zy⟩
    rcases zy with ⟨z, y⟩
    apply propext
    simp [inlineEvent, section11ReadOutsideHeavyCandidatesEvent,
      section11InlineLinTestReadOutsideEvent, section11EdgeQuery,
      section11ShiftedQuery_nonzeroOfEdgeParam_eq_edgeQuery]
  have hinline :
      eventProb inlineEvent ≤ 2 * δ :=
    section11_eventProb_inlineReadOutsideHeavyCandidates_le_two_delta
      (F := F) (m := m) (k := k) (N := N) tuple f CA
      hf hm hδ_pos hcard_delta hsqrt_delta hDir
  have hzero : 1 / (Fintype.card F : ℝ) ≤ δ := by
    have hδ_cube_le : δ ^ (3 : ℕ) ≤ δ := by
      have hδ_sq_le_one : δ ^ (2 : ℕ) ≤ 1 :=
        pow_le_one₀ hδ_pos.le hδ_le_one
      calc
        δ ^ (3 : ℕ) = δ * δ ^ (2 : ℕ) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_sq_le_one hδ_pos.le
        _ = δ := by ring
    exact hcard_delta.trans hδ_cube_le
  rw [hedge_eq]
  nlinarith

/-- A field value as an encoded one-point right label. -/
def section11FieldValueEncoded
    {F : Type} [Fintype F] [DecidableEq F] (x : F) :
    (fieldValueFunctionDomain F).Encoded :=
  ⟨fun _ : Unit => x, trivial⟩

/-- Decoding a one-point right label recovers its field value. -/
@[simp]
theorem section11_fieldValueOf_encoded
    {F : Type} [Fintype F] [DecidableEq F] (x : F) :
    fieldValueOfDecoded
      (FunctionDomain.encodedToDecoded (fieldValueFunctionDomain F)
        (section11FieldValueEncoded (F := F) x)) = x := by
  rfl

/--
The encoded restriction of a global Hadamard word to a Section 11 left
subspace `l_a : F^(k+2) -> F^m`.
-/
def section11LeftRestrictionEncoded
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : (hadamardFunctionDomain F m).Encoded)
    (a : Section11HadLRLeft F m N) :
    (section11LeftAlphabet F k).Encoded := by
  refine ⟨fun q : HadLRLinTestParam F k =>
    section11HadamardEncodedValue f
      (section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple a q), ?_⟩
  rcases f.2 with ⟨L, hL⟩
  refine ⟨L.comp (section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple a), ?_⟩
  funext q
  unfold section11HadamardEncodedValue
  rw [hL]
  rfl

@[simp]
theorem section11LeftRestrictionEncoded_apply
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : (hadamardFunctionDomain F m).Encoded)
    (a : Section11HadLRLeft F m N) (q : HadLRLinTestParam F k) :
    section11LeftDecodedValue
      (FunctionDomain.encodedToDecoded (section11LeftAlphabet F k)
        (section11LeftRestrictionEncoded (F := F) (m := m) (k := k) (N := N)
          tuple f a)) q =
      section11HadamardEncodedValue f
        (section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple a q) := by
  rfl

/-- The Section 11 right encoded assignment induced by a global Hadamard word. -/
def section11RightEncoded
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (f : (hadamardFunctionDomain F m).Encoded)
    (b : Section11HadLRRight Dir) :
    (fieldValueFunctionDomain F).Encoded :=
  section11FieldValueEncoded (F := F)
    (section11HadamardEncodedValue f (section11RightPoint S b))

/-- The scalar chosen by the folded representative section is always nonzero. -/
theorem section11RightScalar_ne_zero
    {F Dir : Type} {m : ℕ} [Field F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (x : HadAmbient F m) :
    section11RightScalar S x ≠ 0 := by
  unfold section11RightScalar
  cases hx : S.encode x with
  | none => simp
  | some du =>
      rcases du with ⟨d, u⟩
      exact u.ne_zero

/--
An encoded Hadamard word evaluates homogeneously with respect to the folded
representative decomposition.
-/
theorem section11_encoded_value_eq_scalar_mul_rightPoint
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (f : (hadamardFunctionDomain F m).Encoded)
    (x : HadAmbient F m) :
    section11HadamardEncodedValue f x =
      section11RightScalar S x *
        section11HadamardEncodedValue f (section11RightPoint S (section11RightOfPoint S x)) := by
  rcases f.2 with ⟨L, hL⟩
  unfold section11HadamardEncodedValue
  rw [hL]
  have hx := congrArg L (section11_point_eq_scalar_smul_rightPoint S x)
  simpa using hx

/-- The tuple-independent Section 11 uniform left-reader structure. -/
def section11UniformStructure
    (F Dir : Type) [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    (m k N : ℕ) :
    UniformLeftReaderStructure (hadamardFunctionDomain F m) k N where
  SigmaA := section11LeftAlphabet F k
  SigmaB := fieldValueFunctionDomain F
  A := Section11HadLRLeft F m N
  B := Section11HadLRRight Dir
  Omega := HadLRLinTestParam F k
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeOmega := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  tupleIndex := section11TupleIndex
  tupleMultiplicity := Fintype.card (HadAmbient F m × HadAmbient F m)
  tupleMultiplicity_pos := by
    exact Fintype.card_pos
  tupleIndex_regular := by
    intro i
    exact section11_tupleIndex_fiber_card (F := F) (m := m) (N := N) i

/--
The tuple-independent Section 11 uniform maps: right encoding and list decoding
depend only on the folded right assignment, while left encoding is restriction
to the input-specific subspace.
-/
def section11UniformMaps
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    {m k N : ℕ}
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir) :
    UniformLeftReaderMaps (hadamardFunctionDomain F m) k N
      (section11UniformStructure F Dir m k N) where
  rightEncoder := section11RightEncoded S
  leftEncoder := section11LeftRestrictionEncoded
  listDecoder := fun CB δ =>
    hadamardCandidateMessages
      (F := F) (m := m)
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈ heavyLinearCandidates (section11FoldedRightValue S CB) (δ ^ (3 : ℕ))}
      (fun candidate => candidate.1)

/-- The folded right endpoint of a Section 11 edge. -/
def section11EdgeRight
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (e : Section11HadLREdge F m k N) : Section11HadLRRight Dir :=
  section11RightOfPoint S
    (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e)

/-! ## Right-degree fiber counting after folding -/

/--
Incoming edges to a folded representative are counted by tuple-independent
rest data and an ambient point in that representative fiber.

This is the exact finite version of the §11.2.1 right-degree independence
argument: since `t_{k+1}` is nonzero, varying `z` is a bijective affine change
of variables, so all tuple dependence disappears from the incoming-edge fiber.
-/
def section11RightDegreeFiberEquiv
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (b : Section11HadLRRight Dir) :
    {e : Section11HadLREdge F m k N //
        section11EdgeRight (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple e = b} ≃
      Section11RightDegreeRest F m k N ×
        {x : HadAmbient F m // section11RightOfPoint S x = b} where
  toFun e :=
    (((e.1.1.1, e.1.1.2.2), e.1.2),
      ⟨section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e.1, e.2⟩)
  invFun sample :=
    let rest := sample.1
    let i := rest.1.1
    let y := rest.1.2
    let p := rest.2
    let x := sample.2.1
    let offset : HadAmbient F m :=
      (∑ j : Fin k, p.coeff j • tuple i j) + p.beta • y
    let z :=
      (smulAddEquiv (F := F) (V := HadAmbient F m)
        p.alpha p.alpha_ne_zero offset).symm x
    ⟨((i, (z, y)), p), by
      have hquery :
          section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
              tuple (((i, (z, y)), p)) = x := by
        rw [section11EdgeQuery_eq_smul_add_offset
          (F := F) (m := m) (k := k) (N := N) tuple i z y p]
        exact
          (smulAddEquiv (F := F) (V := HadAmbient F m)
            p.alpha p.alpha_ne_zero offset).right_inv x
      rw [section11EdgeRight, hquery]
      exact sample.2.2⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    rcases e with ⟨a, p⟩
    rcases a with ⟨i, zy⟩
    rcases zy with ⟨z, y⟩
    apply Subtype.ext
    dsimp
    let offset : HadAmbient F m :=
      (∑ j : Fin k, p.coeff j • tuple i j) + p.beta • y
    have hquery :
        section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
            tuple (((i, (z, y)), p)) =
          p.alpha • z + offset := by
      exact section11EdgeQuery_eq_smul_add_offset
        (F := F) (m := m) (k := k) (N := N) tuple i z y p
    have hz :
        (smulAddEquiv (F := F) (V := HadAmbient F m)
          p.alpha p.alpha_ne_zero offset).symm
            (section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
              tuple (((i, (z, y)), p))) = z := by
      rw [hquery]
      exact
        (smulAddEquiv (F := F) (V := HadAmbient F m)
          p.alpha p.alpha_ne_zero offset).left_inv z
    simp [offset] at hz ⊢
    exact hz
  right_inv sample := by
    rcases sample with ⟨rest, xfiber⟩
    rcases rest with ⟨iy, p⟩
    rcases iy with ⟨i, y⟩
    rcases xfiber with ⟨x, hx⟩
    dsimp
    let offset : HadAmbient F m :=
      (∑ j : Fin k, p.coeff j • tuple i j) + p.beta • y
    let z :=
      (smulAddEquiv (F := F) (V := HadAmbient F m)
        p.alpha p.alpha_ne_zero offset).symm x
    have hquery :
        section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
            tuple (((i, (z, y)), p)) = x := by
      rw [section11EdgeQuery_eq_smul_add_offset
        (F := F) (m := m) (k := k) (N := N) tuple i z y p]
      exact
        (smulAddEquiv (F := F) (V := HadAmbient F m)
          p.alpha p.alpha_ne_zero offset).right_inv x
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact hquery

/-- Formula for the incoming right degree of the concrete Section 11 reader. -/
theorem section11_rightDegree_card_eq_rest_mul_fiber
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Dir]
    {m k N : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (b : Section11HadLRRight Dir) :
    Fintype.card {e : Section11HadLREdge F m k N //
        section11EdgeRight (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple e = b} =
      Fintype.card (Section11RightDegreeRest F m k N) *
        Fintype.card {x : HadAmbient F m // section11RightOfPoint S x = b} := by
  classical
  simpa using
    (Fintype.card_congr
      (section11RightDegreeFiberEquiv
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S tuple b))

/-- The Section 11 incoming right degrees are independent of the input tuple collection. -/
theorem section11_rightDegree_tupleIndependent
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Dir]
    {m k N : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple₁ tuple₂ : Fin N → Fin k → HadAmbient F m)
    (b : Section11HadLRRight Dir) :
    Fintype.card {e : Section11HadLREdge F m k N //
        section11EdgeRight (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple₁ e = b} =
      Fintype.card {e : Section11HadLREdge F m k N //
        section11EdgeRight (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple₂ e = b} := by
  rw [section11_rightDegree_card_eq_rest_mul_fiber
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S tuple₁ b,
      section11_rightDegree_card_eq_rest_mul_fiber
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S tuple₂ b]

/-- The full `F^(k+2)` label attached to a nonzero outgoing edge parameter. -/
def section11EdgeLabel
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (e : Section11HadLREdge F m k N) : HadLRLinTestParam F k :=
  (hadLREdgeParamAsFullNonzero e.2).1

/-- Construction 3 projection map. -/
def section11Proj
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (a : Section11HadLRLeft F m N)
    (sigmaA : (section11LeftAlphabet F k).Decoded)
    (q : HadLRLinTestParam F k) : (fieldValueFunctionDomain F).Decoded :=
  let x := section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple a q
  fieldValueDecoded ((section11RightScalar S x)⁻¹ * section11LeftDecodedValue sigmaA q)

/-- Construction 3 tuple-evaluation map. -/
def section11Eval
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (_a : Section11HadLRLeft F m N)
    (sigmaA : (section11LeftAlphabet F k).Decoded)
    (j : Fin k) : F :=
  section11LeftDecodedValue sigmaA (hadLRTupleEvalParam (F := F) j)

/--
Uniform encoding for one Section 11 edge.

This is the content of the `encoding` field of `section11UniformLeftReader`: the A-side
assignment is the restriction of the global linear Hadamard word to `l_a`, the B-side
assignment evaluates the same word on folded representatives, and the scalar-normalized
projection agrees on every edge.
-/
theorem section11_uniformEncoding_edge
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    {m k N : ℕ}
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : (hadamardFunctionDomain F m).Encoded)
    (e : Section11HadLREdge F m k N) :
    (True ∧
      section11Proj (F := F) (m := m) (k := k) (N := N) S tuple e.1
          (FunctionDomain.encodedToDecoded (section11LeftAlphabet F k)
            (section11LeftRestrictionEncoded (F := F) (m := m) (k := k) (N := N)
              tuple f e.1))
          (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
        FunctionDomain.encodedToDecoded (fieldValueFunctionDomain F)
          ((section11UniformMaps (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).rightEncoder
            f (section11EdgeRight (F := F) (m := m) (k := k) (N := N) S tuple e))) ∧
      (∀ j : Fin k,
        section11Eval (F := F) (m := m) (N := N) e.1
          (FunctionDomain.encodedToDecoded (section11LeftAlphabet F k)
            (section11LeftRestrictionEncoded (F := F) (m := m) (k := k) (N := N)
              tuple f e.1)) j =
          section11HadamardDecodedValue
            (FunctionDomain.encodedToDecoded (hadamardFunctionDomain F m) f)
            (tuple (section11TupleIndex e.1) j)) := by
  constructor
  · constructor
    · trivial
    · rcases e with ⟨a, p⟩
      let q : HadLRLinTestParam F k := (hadLREdgeParamAsFullNonzero p).1
      let x : HadAmbient F m :=
        section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple a q
      have hxquery :
          x = section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple (a, p) := by
        exact section11LeftSubspaceMap_edgeParam_eq_edgeQuery
          (F := F) (m := m) (k := k) (N := N) tuple (a, p)
      ext u
      dsimp [section11Proj, section11EdgeRight, section11EdgeLabel, section11UniformMaps,
        section11RightEncoded, section11FieldValueEncoded, fieldValueDecoded, fieldValueOfDecoded]
      rw [section11LeftRestrictionEncoded_apply]
      change (section11RightScalar S x)⁻¹ * section11HadamardEncodedValue f x =
        section11HadamardEncodedValue f
          (section11RightPoint S (section11RightOfPoint S (section11EdgeQuery tuple (a, p))))
      rw [hxquery]
      have hvalue := section11_encoded_value_eq_scalar_mul_rightPoint S f
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple (a, p))
      rw [hvalue]
      rw [inv_mul_cancel_left₀ (section11RightScalar_ne_zero S
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple (a, p)))]
  · intro j
    rcases e with ⟨a, p⟩
    dsimp [section11Eval]
    rw [section11LeftRestrictionEncoded_apply]
    rw [section11_tupleEval]
    rfl

/--
Uniform encoding witness for the Section 11 construction: `section11_uniformEncoding_edge`
for every edge, in the form of the encoding field of `section11UniformLeftReader`.
-/
theorem section11_uniformEncoding
    {F Dir : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    {m k N : ℕ}
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (f : (hadamardFunctionDomain F m).Encoded) :
    ∃ (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Encoded)
      (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Encoded),
      ∀ e : Section11HadLREdge F m k N,
        (True ∧
          section11Proj (F := F) (m := m) (k := k) (N := N) S tuple e.1
              (FunctionDomain.encodedToDecoded (section11LeftAlphabet F k) (CA e.1))
              (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
            FunctionDomain.encodedToDecoded (fieldValueFunctionDomain F)
              (CB (section11EdgeRight (F := F) (m := m) (k := k) (N := N) S tuple e))) ∧
          (∀ j : Fin k,
            section11Eval (F := F) (m := m) (N := N) e.1
                (FunctionDomain.encodedToDecoded (section11LeftAlphabet F k) (CA e.1)) j =
              section11HadamardDecodedValue
                (FunctionDomain.encodedToDecoded (hadamardFunctionDomain F m) f)
                (tuple (section11TupleIndex e.1) j)) := by
  refine ⟨section11LeftRestrictionEncoded (F := F) (m := m) (k := k) (N := N) tuple f,
    section11RightEncoded (F := F) (m := m) S f, ?_⟩
  intro e
  exact section11_uniformEncoding_edge (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
    S tuple f e

/--
Projection/read identity on nonzero folded fibers.

This is the algebraic core of Construction 3's projection rule: if the B-side
label agrees with the scalar-normalized left value, then the left value equals
the homogeneous ambient extension of the folded right assignment at the queried
point.
-/
theorem section11_projection_eq_rightValue_implies_read_nonzero
    {F Dir : Type} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    {x : HadAmbient F m} {d : Dir} {u : Fˣ} {leftValue : F}
    (hx : S.encode x = some (d, u))
    (hproj : ((u : F)⁻¹ * leftValue) = fieldValueOfDecoded (CB (some d))) :
    leftValue = section11FoldedRightValue S CB x := by
  rw [section11FoldedRightValue_of_encode_some (S := S) (CB := CB) hx]
  calc
    leftValue = (u : F) * ((u : F)⁻¹ * leftValue) := by
      rw [mul_inv_cancel_left₀ u.ne_zero]
    _ = (u : F) * fieldValueOfDecoded (CB (some d)) := by
      rw [hproj]

/--
Edge-specialized projection/read identity for the Section 11 edge query.

This is the form needed when comparing the concrete graph satisfaction event to
`hadLRIndexedLeftReadMatchesRight`.
-/
theorem section11_edgeProjection_eq_rightValue_implies_read_nonzero
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (leftLinear : Section11HadLRLeft F m N → HadLRLinTestParam F k →ₗ[F] F)
    (e : Section11HadLREdge F m k N) {d : Dir} {u : Fˣ}
    (hx : S.encode (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) =
      some (d, u))
    (hproj : (u : F)⁻¹ * leftLinear e.1 (hadLREdgeParamAsFullNonzero e.2).1 =
      fieldValueOfDecoded (CB (some d))) :
    leftLinear e.1 (hadLREdgeParamAsFullNonzero e.2).1 =
      section11FoldedRightValue S CB
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) :=
  section11_projection_eq_rightValue_implies_read_nonzero
    (S := S) (CB := CB) hx hproj

/--
Projection/read identity in the exact Section 11 decoded-label vocabulary.

On a nonzero folded fiber, equality of the projection label with the B-side
decoded field label is exactly the statement that the A-side decoded linear
word reads the folded right word at the queried ambient point.
-/
theorem section11_projection_eq_rightValue_implies_leftDecoded_read_of_encode_some
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (e : Section11HadLREdge F m k N)
    (sigmaA : (section11LeftAlphabet F k).Decoded)
    {d : Dir} {u : Fˣ}
    (hx : S.encode
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) =
      some (d, u))
    (hproj :
      section11Proj (F := F) (m := m) (k := k) (N := N) S tuple e.1 sigmaA
          (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
        CB (section11EdgeRight (F := F) (m := m) (k := k) (N := N) S tuple e)) :
    section11LeftDecodedLinear sigmaA
        (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
      section11FoldedRightValue S CB
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) := by
  classical
  let q : HadLRLinTestParam F k :=
    section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e
  let x : HadAmbient F m :=
    section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e
  have hquery :
      section11LeftSubspaceMap (F := F) (m := m) (k := k) (N := N) tuple e.1 q =
        x := by
    dsimp [q, x, section11EdgeLabel]
    exact section11LeftSubspaceMap_edgeParam_eq_edgeQuery
      (F := F) (m := m) (k := k) (N := N) tuple e
  have hfield := congrArg fieldValueOfDecoded hproj
  have hprojValue :
      (u : F)⁻¹ * section11LeftDecodedLinear sigmaA q =
        fieldValueOfDecoded (CB (some d)) := by
    rw [section11LeftDecodedLinear_apply]
    simpa [section11Proj, section11EdgeRight, section11RightOfPoint,
      section11RightScalar, q, x, hquery, hx] using hfield
  change section11LeftDecodedLinear sigmaA q = section11FoldedRightValue S CB x
  exact
    section11_projection_eq_rightValue_implies_read_nonzero
      (S := S) (CB := CB) (x := x) hx hprojValue

/--
Nonzero Section 11 projection/read identity, phrased without naming the folded
representative scalar explicitly.
-/
theorem section11_projection_eq_rightValue_implies_leftDecoded_read_of_ne_zero
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (e : Section11HadLREdge F m k N)
    (sigmaA : (section11LeftAlphabet F k).Decoded)
    (hquery_ne :
      section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e ≠ 0)
    (hproj :
      section11Proj (F := F) (m := m) (k := k) (N := N) S tuple e.1 sigmaA
          (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
        CB (section11EdgeRight (F := F) (m := m) (k := k) (N := N) S tuple e)) :
    section11LeftDecodedLinear sigmaA
        (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
      section11FoldedRightValue S CB
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e) := by
  let x : HadAmbient F m :=
    section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e
  cases hx : S.encode x with
  | none =>
      have hxzero : x = 0 := (section11_encode_eq_none_iff_zero S).mp hx
      exact False.elim (hquery_ne hxzero)
  | some du =>
      rcases du with ⟨d, u⟩
      exact
        section11_projection_eq_rightValue_implies_leftDecoded_read_of_encode_some
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB e sigmaA hx hproj

/-- The tuple-read miss clause is unchanged by extracting the decoded A-label's linear map. -/
theorem section11_noMessage_to_leftDecodedLinear_noMessage
    {F : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (tuple : Fin N → Fin k → HadAmbient F m)
    (sigmaA : (section11LeftAlphabet F k).Decoded)
    (a : Section11HadLRLeft F m N)
    (messages : List (hadamardFunctionDomain F m).Decoded)
    (hmiss :
      ∀ message, message ∈ messages →
        ¬ ∀ j : Fin k,
          section11Eval (F := F) (m := m) (N := N) a sigmaA j =
            section11HadamardDecodedValue message (tuple (section11TupleIndex a) j)) :
    ∀ message, message ∈ messages →
      ¬ ∀ j : Fin k,
        section11LeftDecodedLinear sigmaA (hadLRTupleEvalParam (F := F) j) =
          message.1 (tuple a.1 j) := by
  intro message hmem hread
  exact hmiss message hmem (by
    intro j
    calc
      section11Eval (F := F) (m := m) (N := N) a sigmaA j =
          section11LeftDecodedLinear sigmaA (hadLRTupleEvalParam (F := F) j) := by
            rw [section11LeftDecodedLinear_apply]
            rfl
      _ = section11HadamardDecodedValue message (tuple (section11TupleIndex a) j) := by
            exact hread j)

/--
Deterministic core of the Section 11 list-decoding cover.

If a Section 11 edge is projection-satisfied but reads none of the listed
Hadamard messages, then either the queried ambient point is the folded zero
representative, or the corresponding nonzero edge satisfies the read equality
and still misses the same message list in the DHK Had-LR read vocabulary.
-/
theorem section11_badEvent_subset_zero_or_readCore
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (messages : List (hadamardFunctionDomain F m).Decoded)
    (e : Section11HadLREdge F m k N)
    (hbad :
      (True ∧
        section11Proj (F := F) (m := m) (k := k) (N := N) S tuple e.1
            (CA e.1)
            (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
          CB (section11EdgeRight (F := F) (m := m) (k := k) (N := N) S tuple e)) ∧
        ∀ message, message ∈ messages →
          ¬ ∀ j : Fin k,
            section11Eval (F := F) (m := m) (N := N) e.1 (CA e.1) j =
              section11HadamardDecodedValue message
                (tuple (section11TupleIndex e.1) j)) :
    section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e = 0 ∨
      hadLRIndexedLeftReadMatchesRight
          (F := F) (m := m) (k := k) tuple (section11FoldedRightValue S CB)
          (fun a => section11LeftDecodedLinear (CA a)) e ∧
        ∀ message, message ∈ messages →
          ¬ ∀ j : Fin k,
            section11LeftDecodedLinear (CA e.1) (hadLRTupleEvalParam (F := F) j) =
              message.1 (tuple e.1.1 j) := by
  rcases hbad with ⟨⟨_, hproj⟩, hmiss⟩
  by_cases hzero :
      section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e = 0
  · exact Or.inl hzero
  · refine Or.inr ⟨?_, ?_⟩
    · change section11LeftDecodedLinear (CA e.1)
          (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
        section11FoldedRightValue S CB
          (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e)
      exact
        section11_projection_eq_rightValue_implies_leftDecoded_read_of_ne_zero
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB e (CA e.1) hzero hproj
    · exact
        section11_noMessage_to_leftDecodedLinear_noMessage
          (F := F) (m := m) (k := k) (N := N)
          tuple (CA e.1) e.1 messages hmiss

/-! ## Section 11 no-message event cover -/

/-- The bad event of the `listDecoding` field of `UniformLeftReaderLDRC` for Section 11. -/
def section11NoMessageBadEvent
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (messages : List (hadamardFunctionDomain F m).Decoded)
    (e : Section11HadLREdge F m k N) : Prop :=
  (True ∧
    section11Proj (F := F) (m := m) (k := k) (N := N) S tuple e.1
        (CA e.1)
        (section11EdgeLabel (F := F) (m := m) (k := k) (N := N) e) =
      CB (section11EdgeRight (F := F) (m := m) (k := k) (N := N) S tuple e)) ∧
    ∀ message, message ∈ messages →
      ¬ ∀ j : Fin k,
        section11Eval (F := F) (m := m) (N := N) e.1 (CA e.1) j =
          section11HadamardDecodedValue message
            (tuple (section11TupleIndex e.1) j)

/-- The folded-zero exceptional event in the Section 11 edge sampler. -/
def section11ZeroQueryEvent
    {F : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (tuple : Fin N → Fin k → HadAmbient F m)
    (e : Section11HadLREdge F m k N) : Prop :=
  section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple e = 0

/--
The Section 11 bad event after the scalar-normalized projection has been
converted into the DHK read equality, but before adding the line-test acceptance
predicate from Proposition 11.0.3.
-/
def section11ReadCoreNoMessageEvent
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (messages : List (hadamardFunctionDomain F m).Decoded)
    (e : Section11HadLREdge F m k N) : Prop :=
  hadLRIndexedLeftReadMatchesRight
      (F := F) (m := m) (k := k) tuple (section11FoldedRightValue S CB)
      (fun a => section11LeftDecodedLinear (CA a)) e ∧
    ∀ message, message ∈ messages →
      ¬ ∀ j : Fin k,
        section11LeftDecodedLinear (CA e.1) (hadLRTupleEvalParam (F := F) j) =
          message.1 (tuple e.1.1 j)

/--
The Section 11 read-core event after inserting the Had-LR line-test acceptance
predicate.  This is the event controlled by Theorem 19 plus Proposition 11.0.4;
Proposition 11.0.3's coupling connects the projection-satisfied reader edge to this
accepted read-coherent event.
-/
def section11AcceptedReadCoreNoMessageEvent
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (Oracle : LinTestOracle F m)
    (messages : List (hadamardFunctionDomain F m).Decoded)
    (e : Section11HadLREdge F m k N) : Prop :=
  hadLRReadCoherentNoMessageReads
    (F := F) (m := m) (k := k) (ι := Fin N)
    tuple (section11FoldedRightValue S CB) Oracle
    (fun a => section11LeftDecodedLinear (CA a)) messages e

/-- Pointwise form of the Section 11 zero-or-read-core cover using the named events. -/
theorem section11_noMessageBadEvent_subset_zero_or_readCore
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (messages : List (hadamardFunctionDomain F m).Decoded)
    (e : Section11HadLREdge F m k N) :
    section11NoMessageBadEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA messages e →
      section11ZeroQueryEvent (F := F) (m := m) (k := k) (N := N) tuple e ∨
        section11ReadCoreNoMessageEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages e := by
  intro hbad
  exact
    section11_badEvent_subset_zero_or_readCore
      (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
      S tuple CB CA messages e hbad

/--
Finite union-bound form of the Section 11 zero-or-read-core cover.

This is the probability statement into which the folded-linearity estimate and the zero-query
bound `section11_zeroQuery_eventProb_le_inv_card_hadAmbient` are inserted.
-/
theorem section11_eventProb_noMessageBad_le_zero_add_readCore
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (messages : List (hadamardFunctionDomain F m).Decoded) :
    eventProb (section11NoMessageBadEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA messages) ≤
      eventProb (section11ZeroQueryEvent
        (F := F) (m := m) (k := k) (N := N) tuple) +
        eventProb (section11ReadCoreNoMessageEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages) := by
  exact
    (eventProb_mono
      (section11_noMessageBadEvent_subset_zero_or_readCore
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA messages)).trans
      (eventProb_or_le
        (section11ZeroQueryEvent (F := F) (m := m) (k := k) (N := N) tuple)
        (section11ReadCoreNoMessageEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages))

/--
The Section 11 LDRC bad event is bounded by the zero-query atom plus the
read-core no-message event.
-/
theorem section11_eventProb_noMessageBad_le_inv_card_hadAmbient_add_readCore
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (messages : List (hadamardFunctionDomain F m).Decoded) :
    eventProb (section11NoMessageBadEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA messages) ≤
      1 / (Fintype.card (HadAmbient F m) : ℝ) +
        eventProb (section11ReadCoreNoMessageEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages) := by
  calc
    eventProb (section11NoMessageBadEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA messages) ≤
      eventProb (section11ZeroQueryEvent
        (F := F) (m := m) (k := k) (N := N) tuple) +
        eventProb (section11ReadCoreNoMessageEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages) := by
        exact section11_eventProb_noMessageBad_le_zero_add_readCore
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages
    _ ≤ 1 / (Fintype.card (HadAmbient F m) : ℝ) +
        eventProb (section11ReadCoreNoMessageEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages) := by
        exact add_le_add
          (section11_zeroQuery_eventProb_le_inv_card_hadAmbient
            (F := F) (m := m) (k := k) (N := N) tuple)
          (le_refl _)

/--
The read-core no-message event is bounded by Proposition 11.0.3's
right-outside term plus Proposition 11.0.4's fixed-left collision term.
-/
theorem section11_eventProb_readCoreNoMessage_le_four_delta
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    [Nonempty (Fin N)]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard)
    {δ : ℝ}
    (hm : 0 < m)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hδ_min : hadLRDeltaMin source ≤ δ)
    (hδ_lt : δ < 1) :
    eventProb
      (section11ReadCoreNoMessageEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA
        ((section11UniformMaps
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder
            CB δ)) ≤
      4 * δ := by
  classical
  let f : HadAmbient F m → F := section11FoldedRightValue S CB
  let candidates : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let messages : List (hadamardFunctionDomain F m).Decoded :=
    (section11UniformMaps
      (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder CB δ
  let leftLinear : Section11HadLRLeft F m N → HadLRLinTestParam F k →ₗ[F] F :=
    fun a => section11LeftDecodedLinear (CA a)
  let Candidate := {candidate : HadAmbient F m →ₗ[F] F // candidate ∈ candidates}
  let Good : Section11HadLRLeft F m N → Finset Candidate :=
    hadLRLeftGoodRestrictions
      (F := F) (m := m) (k := k) tuple candidates leftLinear
  let candidateLinear :
      Section11HadLRLeft F m N → Candidate → HadLRLinTestParam F k →ₗ[F] F :=
    fun a candidate =>
      hadLRGlobalCandidateRestriction
        (F := F) (m := m) (k := k) tuple a candidate.1
  let Satisfied : Section11HadLRLeft F m N × HadLREdgeParam F k → Prop :=
    fun sample =>
      hadLRIndexedLeftReadMatchesRight
        (F := F) (m := m) (k := k) tuple f leftLinear sample
  let LeftOutside : Section11HadLRLeft F m N × HadLREdgeParam F k → Prop :=
    fun sample =>
      ∀ message, message ∈ messages →
        ¬ ∀ j : Fin k,
          leftLinear sample.1 (hadLRTupleEvalParam (F := F) j) =
            message.1 (tuple sample.1.1 j)
  let RightInside : Section11HadLRLeft F m N × HadLREdgeParam F k → Prop :=
    fun sample =>
      ¬ outsideLinearValueList f candidates
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple sample)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ_min
  have hδ_le_one : δ ≤ 1 := le_of_lt hδ_lt
  have hfield_delta :
      1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4 :=
    hadLR_inv_card_le_delta_six_div_four_of_deltaMin_le
      (F := F) source hcard hδ_min
  have htarget_eq :
      eventProb
        (section11ReadCoreNoMessageEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages) =
        eventProb (fun sample : Section11HadLRLeft F m N × HadLREdgeParam F k =>
          Satisfied sample ∧ LeftOutside sample) := by
    apply congrArg eventProb
    funext sample
    rfl
  have houtside :
      eventProb (fun sample : Section11HadLRLeft F m N × HadLREdgeParam F k =>
        Satisfied sample ∧ ¬ RightInside sample) ≤ 3 * δ := by
    refine (eventProb_mono ?_).trans
      (section11_eventProb_readOutsideHeavyCandidates_le_three_delta
        (F := F) (m := m) (k := k) (N := N)
        tuple f CA
        (section11FoldedRightValue_homogeneous S CB)
        hm hδ_pos hδ_le_one
        (hadLR_inv_card_le_delta_cube_of_deltaMin_le
          (F := F) source hcard hδ_min hδ_le_one)
        (hadLR_inv_sqrt_card_le_delta_cube_of_deltaMin_le
          (F := F) source hcard hδ_min)
        hDir)
    intro sample hsample
    rcases hsample with ⟨hread, hnotInside⟩
    have hout : outsideLinearValueList f candidates
        (section11EdgeQuery (F := F) (m := m) (k := k) (N := N) tuple sample) := by
      by_contra houtside
      exact hnotInside houtside
    exact ⟨hread, hout⟩
  have hcandidate_card :
      (Fintype.card Candidate : ℝ) ≤ 2 / δ ^ (3 : ℕ) := by
    have hheavy :
        ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤
          2 / δ ^ (3 : ℕ) :=
      heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
        (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta
    have hcard_eq :
        Fintype.card Candidate = (heavyLinearCandidates f (δ ^ (3 : ℕ))).card := by
      dsimp [Candidate, candidates]
      exact Fintype.card_coe (heavyLinearCandidates f (δ ^ (3 : ℕ)))
    simpa [hcard_eq] using hheavy
  have hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ 1 * δ :=
    by
      simpa using
        hadLR_restrictionBudget_le_delta_of_deltaMin_le
          (F := F) source hcard hδ_min hδ_le_one
  have hcore :
      eventProb (fun sample : Section11HadLRLeft F m N × HadLREdgeParam F k =>
        Satisfied sample ∧ LeftOutside sample) ≤
          3 * δ + 1 * δ := by
    refine
      eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_linearCandidateBudget
        (F := F) (Left := Section11HadLRLeft F m N) (Candidate := Candidate)
        (k := k) Good leftLinear candidateLinear
        Satisfied LeftOutside RightInside
        (L := 2 / δ ^ (3 : ℕ)) (C := 1) (δOutside := 3 * δ) (δInside := δ)
        houtside ?_ ?_ ?_ hbudget
    · intro a p hread hmiss hinside
      have hmatch :
          ∃ candidate : HadAmbient F m →ₗ[F] F,
            candidate ∈ candidates ∧
              f (section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
                tuple (a, p)) =
                candidate (section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
                  tuple (a, p)) := by
        by_contra hnone
        exact hinside (by
          intro candidate hcandidate hvalue
          exact hnone ⟨candidate, hcandidate, hvalue⟩)
      rcases hmatch with ⟨candidate, hcandidate, hvalue⟩
      refine ⟨⟨candidate, hcandidate⟩, ?_, ?_⟩
      · refine (mem_hadLRLeftGoodRestrictions
          (F := F) (m := m) (k := k) tuple candidates leftLinear a
          ⟨candidate, hcandidate⟩).mpr ?_
        intro heq
        have hmem :
            hadamardDecodedEval (F := F) (m := m) candidate ∈ messages := by
          dsimp [messages, section11UniformMaps, candidates]
          exact
            hadamardDecodedEval_mem_candidateMessages
              (F := F) (m := m)
              {candidate : HadAmbient F m →ₗ[F] F //
                candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
              (fun candidate => candidate.1)
              ⟨candidate, hcandidate⟩
        exact hmiss (hadamardDecodedEval (F := F) (m := m) candidate) hmem (by
          intro j
          have htuple :=
            hadLR_decodesTuple_of_globalCandidateRestriction_eq
              (F := F) (m := m) (k := k) tuple leftLinear a candidate heq
          exact congrFun htuple j)
      · calc
          leftLinear a (hadLREdgeParamAsFullNonzero p).1
              = f (section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
                    tuple (a, p)) := hread
          _ = candidate (section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
                    tuple (a, p)) := hvalue
          _ = candidateLinear a ⟨candidate, hcandidate⟩
                (hadLREdgeParamAsFullNonzero p).1 := by
              change candidate
                  (section11EdgeQuery (F := F) (m := m) (k := k) (N := N)
                    tuple (a, p)) =
                candidate
                  (hadLRLeftSubspaceLinearMap
                    (F := F) (m := m) (k := k) tuple a
                    (hadLREdgeParamAsFullNonzero p).1)
              rw [hadLRLeftSubspaceLinearMap_fullNonzero_eq_hadLREdgeQuery
                (F := F) (m := m) (k := k) tuple a p]
              rfl
    · intro a candidate hcandidate
      exact (mem_hadLRLeftGoodRestrictions
        (F := F) (m := m) (k := k) tuple candidates leftLinear a candidate).mp hcandidate
    · intro a
      calc
        ((Good a).card : ℝ) ≤ Fintype.card Candidate := by
          exact_mod_cast Finset.card_le_univ (Good a)
        _ ≤ 2 / δ ^ (3 : ℕ) := hcandidate_card
  rw [htarget_eq]
  have hfour : 3 * δ + 1 * δ = 4 * δ := by ring
  rwa [hfour] at hcore

/-! ## Section 11 accepted read-core list-decoding bound -/

/--
The concrete Section 11 decoder list has the displayed Lemma 8.3 size
`2 / δ^3`.
-/
theorem section11_uniformListDecoder_length_le_twoOverDeltaCubed
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard)
    {δ : ℝ}
    (hδ_min : hadLRDeltaMin source ≤ δ) :
    (((section11UniformMaps
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder
          CB δ).length : ℝ) ≤
      twoOverDeltaCubedListMax δ := by
  classical
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ_min
  have hfield :
      (1 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4 :=
    hadLR_inv_card_le_delta_six_div_four_of_deltaMin_le
      (F := F) source hcard hδ_min
  dsimp [section11UniformMaps, twoOverDeltaCubedListMax]
  rw [hadamardCandidateMessages_length]
  rw [Fintype.card_coe]
  exact
    heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
      (K := F) (V := HadAmbient F m)
      (section11FoldedRightValue S CB) hδ_pos hfield

/--
The Section 11 accepted read-core bad event is a DHK read-coherent
decode-miss event against the heavy-candidate decoder list.
-/
theorem section11_acceptedReadCoreNoMessageEvent_to_decodeMisses
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (Oracle : LinTestOracle F m)
    {δ : ℝ}
    (e : Section11HadLREdge F m k N)
    (hbad :
      section11AcceptedReadCoreNoMessageEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA Oracle
        ((section11UniformMaps
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder
            CB δ)
        e) :
    hadLRIndexedReadCoherentDecodeMisses
      (F := F) (m := m) (k := k) (ι := Fin N)
      tuple (section11FoldedRightValue S CB) Oracle
      (fun a => section11LeftDecodedLinear (CA a)) δ e := by
  classical
  unfold section11AcceptedReadCoreNoMessageEvent at hbad
  change
    hadLRReadCoherentNoMessageReads
      (F := F) (m := m) (k := k) (ι := Fin N)
      tuple (section11FoldedRightValue S CB) Oracle
      (fun a => section11LeftDecodedLinear (CA a))
      (hadamardCandidateMessages
        (F := F) (m := m)
        {candidate : HadAmbient F m →ₗ[F] F //
          candidate ∈
            heavyLinearCandidates
              (section11FoldedRightValue S CB) (δ ^ (3 : ℕ))}
        (fun candidate => candidate.1))
      e at hbad
  rcases hbad with ⟨⟨hsatisfied, hread⟩, hmissMessages⟩
  refine ⟨hsatisfied, hread, ?_⟩
  intro candidate hmatch
  have hmem :
      hadamardDecodedEval (F := F) (m := m) candidate.1 ∈
        hadamardCandidateMessages
          (F := F) (m := m)
          {candidate : HadAmbient F m →ₗ[F] F //
            candidate ∈
              heavyLinearCandidates
                (section11FoldedRightValue S CB) (δ ^ (3 : ℕ))}
          (fun candidate => candidate.1) :=
    hadamardDecodedEval_mem_candidateMessages
      (F := F) (m := m)
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈
          heavyLinearCandidates
            (section11FoldedRightValue S CB) (δ ^ (3 : ℕ))}
      (fun candidate => candidate.1) candidate
  exact hmissMessages
    (hadamardDecodedEval (F := F) (m := m) candidate.1) hmem
    (by
      intro j
      exact congrFun hmatch j)

/--
The accepted read-core no-message event for the Section 11 decoder list
has the Lemma 8.3 `O(δ)` bound.  This is the Theorem-19/Prop-11.0.4 bound, before applying
Proposition 11.0.3's statistical coupling to the reader's projection-satisfied edge event.
-/
theorem section11_eventProb_acceptedReadCoreNoMessage_le_soundness
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    [Nonempty (Fin N)]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (Oracle : LinTestOracle F m)
    (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard)
    {δ soundnessConstant : ℝ}
    (hm : 0 < m)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hsound : 4 ≤ soundnessConstant)
    (hδ_min : hadLRDeltaMin source ≤ δ)
    (hδ_lt : δ < 1) :
    eventProb
      (section11AcceptedReadCoreNoMessageEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA Oracle
        ((section11UniformMaps
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder
            CB δ)) ≤
      soundnessConstant * δ := by
  classical
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ_min
  have hδ_le_one : δ ≤ 1 := le_of_lt hδ_lt
  calc
    eventProb
        (section11AcceptedReadCoreNoMessageEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA Oracle
          ((section11UniformMaps
            (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder
              CB δ)) ≤
      eventProb
        (hadLRIndexedReadCoherentDecodeMisses
          (F := F) (m := m) (k := k) (ι := Fin N)
          tuple (section11FoldedRightValue S CB) Oracle
          (fun a => section11LeftDecodedLinear (CA a)) δ) := by
        exact eventProb_mono
          (section11_acceptedReadCoreNoMessageEvent_to_decodeMisses
            (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
            S tuple CB CA Oracle)
    _ ≤ 3 * δ + 1 * δ := by
        exact
          eventProb_hadLRIndexedReadCoherentDecodeMisses_heavyLinearCandidates_le_foldedConcrete
            (F := F) (m := m) (k := k) (ι := Fin N)
            tuple (section11FoldedRightValue S CB) Oracle
            (fun a => section11LeftDecodedLinear (CA a))
            (δ := δ) (C := 1) (δInside := δ)
            (section11FoldedRightValue_homogeneous S CB)
            hm hδ_pos hδ_le_one
            (hadLR_inv_card_le_delta_six_div_four_of_deltaMin_le
              (F := F) source hcard hδ_min)
            (hadLR_inv_card_le_delta_cube_of_deltaMin_le
              (F := F) source hcard hδ_min hδ_le_one)
            (hadLR_inv_sqrt_card_le_delta_cube_of_deltaMin_le
              (F := F) source hcard hδ_min)
            hDir
            (by
              simpa using
                hadLR_restrictionBudget_le_delta_of_deltaMin_le
                  (F := F) source hcard hδ_min hδ_le_one)
    _ ≤ soundnessConstant * δ := by
        have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
        have hfour : 3 * δ + 1 * δ = 4 * δ := by ring
        rw [hfour]
        exact mul_le_mul_of_nonneg_right hsound hδ_nonneg

/-! ## The concrete Section 11 uniform reader -/

/-- The Lemma 8.3 list-size profile `l_max(δ) = 2 / δ^3`. -/
noncomputable def section11TwoOverDeltaCubedListBoundProfile : ListBoundProfile where
  bound := twoOverDeltaCubedListMax
  positive := fun δ hδ _ => by
    unfold twoOverDeltaCubedListMax
    positivity
  decreasing := fun {δ₁ δ₂} hδ₁ hδ₁₂ hδ₂_lt_one => by
    unfold twoOverDeltaCubedListMax
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr

/-- The concrete Lemma 8.3 quality attached to the Section 11 Had-LR reader. -/
noncomputable def section11HadLRQuality
    (source : HadamardDomainProfile) (hdeltaMin_lt_one : hadLRDeltaMin source < 1) :
    LDRCQuality where
  deltaMin := hadLRDeltaMin source
  listMax := section11TwoOverDeltaCubedListBoundProfile
  deltaMin_pos := hadLRDeltaMin_pos source
  deltaMin_lt_one := hdeltaMin_lt_one

/--
Section 11's final list-decoding probability bound for the reader's bad
event.

This is the concrete Section 11 assembly: Proposition 11.0.3 is formalized via
the paper's probabilistic-oracle coupling and the nonzero-scalar change of
variables, Proposition 11.0.4 supplies the fixed-left inside-list collision
bound, and the folded-zero representative term is bounded separately.
-/
theorem section11_eventProb_noMessageBadEvent_le_ten_delta
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    [Nonempty (Fin N)]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (tuple : Fin N → Fin k → HadAmbient F m)
    (CB : Section11HadLRRight Dir → (fieldValueFunctionDomain F).Decoded)
    (CA : Section11HadLRLeft F m N → (section11LeftAlphabet F k).Decoded)
    (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard)
    {δ : ℝ}
    (hm : 0 < m)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hδ_min : hadLRDeltaMin source ≤ δ)
    (hδ_lt : δ < 1) :
    eventProb
      (section11NoMessageBadEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA
        ((section11UniformMaps
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder
            CB δ)) ≤
      10 * δ := by
  classical
  let messages : List (hadamardFunctionDomain F m).Decoded :=
    (section11UniformMaps
      (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder CB δ
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ_min
  have hδ_le_one : δ ≤ 1 := le_of_lt hδ_lt
  have hzero_field : 1 / (Fintype.card F : ℝ) ≤ δ := by
    have hcube :
        1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ) :=
      hadLR_inv_card_le_delta_cube_of_deltaMin_le
        (F := F) source hcard hδ_min hδ_le_one
    have hδ_cube_le : δ ^ (3 : ℕ) ≤ δ := by
      have hδ_sq_le_one : δ ^ (2 : ℕ) ≤ 1 :=
        pow_le_one₀ hδ_pos.le hδ_le_one
      calc
        δ ^ (3 : ℕ) = δ * δ ^ (2 : ℕ) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_sq_le_one hδ_pos.le
        _ = δ := by ring
    exact hcube.trans hδ_cube_le
  have hzero :
      1 / (Fintype.card (HadAmbient F m) : ℝ) ≤ δ :=
    (inv_card_hadAmbient_le_inv_card_field_of_pos (F := F) (m := m) hm).trans
      hzero_field
  have hcover :=
    section11_eventProb_noMessageBad_le_inv_card_hadAmbient_add_readCore
      (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
      S tuple CB CA messages
  have hcore :=
    section11_eventProb_readCoreNoMessage_le_four_delta
      (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
      S tuple CB CA source hcard hm hDir hδ_min hδ_lt
  change
    eventProb
      (section11NoMessageBadEvent
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
        S tuple CB CA messages) ≤
      10 * δ
  calc
    eventProb
        (section11NoMessageBadEvent
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA messages) ≤
        1 / (Fintype.card (HadAmbient F m) : ℝ) +
          eventProb
            (section11ReadCoreNoMessageEvent
              (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
              S tuple CB CA messages) := hcover
    _ ≤ δ + 4 * δ := add_le_add hzero hcore
    _ ≤ 10 * δ := by nlinarith [hδ_pos]

/--
The concrete Section 11 `UniformLeftReaderLDRC` for a fixed tuple collection.

The structural, encoding, and decoder-list-size fields are proved in this file.  The
list-decoding probability field is
`section11_eventProb_noMessageBadEvent_le_ten_delta`, which contains Proposition 11.0.3's
randomized-oracle coupling.
-/
noncomputable def section11UniformLeftReader
    {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] [DecidableEq Dir]
    [Nonempty (Fin N)]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard)
    (hm : 0 < m)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hdeltaMin_lt_one : hadLRDeltaMin source < 1)
    (tuple : Fin N → Fin k → HadAmbient F m) :
    UniformLeftReaderLDRC
      (hadamardFunctionDomain F m) k N
      (section11UniformStructure F Dir m k N) tuple where
  Edge := Section11HadLREdge F m k N
  fintypeEdge := inferInstance
  left := section11EdgeLeft
  right := section11EdgeRight S tuple
  sat := fun _ _ => True
  label := section11EdgeLabel
  proj := section11Proj S tuple
  eval := section11Eval
  evaluatorDegree := Fintype.card (HadLREdgeParam F k)
  evaluatorDegree_eq := by
    intro a
    exact section11_leftDegree_card (F := F) (m := m) (k := k) (N := N) a
  quality := section11HadLRQuality source hdeltaMin_lt_one
  soundnessConstant := 10
  soundnessConstant_pos := by norm_num
  encoding := by
    intro f
    exact section11_uniformEncoding
      (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S tuple f
  listDecoding := by
    intro CB δ hδ_min hδ_lt
    refine ⟨
      (section11UniformMaps
        (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder CB δ,
      ?_, ?_⟩
    · simpa [section11HadLRQuality, section11TwoOverDeltaCubedListBoundProfile]
        using
          section11_uniformListDecoder_length_le_twoOverDeltaCubed
            (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
            S CB source hcard hδ_min
    · intro CA
      change
        eventProb
          (section11NoMessageBadEvent
            (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
            S tuple CB CA
            ((section11UniformMaps
              (F := F) (Dir := Dir) (m := m) (k := k) (N := N) S).listDecoder
                CB δ)) ≤
          10 * δ
      exact
        section11_eventProb_noMessageBadEvent_le_ten_delta
          (F := F) (Dir := Dir) (m := m) (k := k) (N := N)
          S tuple CB CA source hcard hm hDir hδ_min hδ_lt

end

end
end PCP.MRTwoQuery
