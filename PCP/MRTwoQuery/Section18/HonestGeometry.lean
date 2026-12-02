import Probability.Events.FiniteField
import PCP.MRTwoQuery.Section18.OuterRMRR
import PCP.MRTwoQuery.Section18.InnerRMHad
import PCP.MRTwoQuery.Section15.EncodeMaps
import PCP.MRTwoQuery.Section18.RMHadDomain
import PCP.MRTwoQuery.Section15.Encoder
import PCP.MRTwoQuery.Section15.ReadBridge
import PCP.MRTwoQuery.Section18.SigmaReconstruction
import PCP.MRTwoQuery.Section18.SatReconstruction
import PCP.MRTwoQuery.Section18.ProjCoreReduction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # A concrete depth-1 `Section18Geometry` over `ZMod 29`

A concrete `Section18Geometry` over `ZMod 29` for the Section-18 composition of Moshkovitz–Raz
(*Two Query PCP with Sub-Constant Error*), showing that the hypotheses of
`lemma181_rmRight_hadamardLeft_composition_of_section9` can be met simultaneously, with:
- a depth-1 satisfiability tree (so `satisfaction_consistency`'s `h : Fin 1` ranges over `{0}`);
- code-restricted outer and inner source domains (the RM ⋄ Had codeword sets), so that
  `messageTransport`/`innerMsgToOuterTarget` can extract a polynomial witness;
- `innerLeftCodeword` equal to the inner RM ⋄ Had codeword of the message's polynomial
  (the encoding of `proj_{Gout}`), not a constant or `f` itself.

Completeness fields use the corresponding geometric constructions. The local
outer/inner `listDecoding` fields are discharged only in the toy parameter
regime where the stored `O(δ)` bound is at least one; they do not prove the
paper's Lemma 9.1 or Lemma 9.4. The paper's list-decoding guarantees (the outer RM-RR
guarantee from Theorem 18 after the Section 8/9 transformations, and the RM⋄Had-LR
list-decoding / uniform list-decoding guarantee from the Hadamard linearity theorem,
Theorem 19) are not used here.
-/

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK RegularTreeShape Real ConcreteInnerRMHad ReadingSoundnessConcrete RMHadEncoder EncodeMapsM2
open PCP (inverseErrorScale)

instance instFactPrime19 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Pin the canonical self-module before dependent tree-assignment types use it. -/
@[instance_reducible]
def zmod29SelfModule : Module (ZMod 29) (ZMod 29) := inferInstance

local instance instZmod29SelfModule : Module (ZMod 29) (ZMod 29) := zmod29SelfModule

/-- Endomorphisms using the pinned self-module instance above. -/
abbrev ZMod29End : Type :=
  @LinearMap (ZMod 29) (ZMod 29) (inferInstance : Semiring (ZMod 29))
    (inferInstance : Semiring (ZMod 29)) (RingHom.id (ZMod 29))
    (ZMod 29) (ZMod 29) (inferInstance : AddCommMonoid (ZMod 29))
    (inferInstance : AddCommMonoid (ZMod 29)) zmod29SelfModule zmod29SelfModule

/-- The list-decoding soundness constant `O(1) = 10⁶` of the §9 readers
(Def 6.5 soundness shape `c·δ`).  This is the value of `mrTheorem21ErrorConstant` (`= 10^6`),
the absolute constant the low-degree-test / Theorem 21 argument yields after the partition,
list-decoding, dimension-induction and degree-reduction losses (paper Lemma 9.1 / Lemma 9.4).
It is restated here rather than imported from `PCP.MRLowDegree.Theorem21.Surface`, so that the
§18 readers carry the `O(1)·δ` soundness shape without that module's import closure. -/
noncomputable def honestSoundnessConst : ℝ := 1000000

theorem honestSoundnessConst_pos : 0 < honestSoundnessConst := by
  norm_num [honestSoundnessConst]

/-- In the toy regime (`δ ≥ deltaMin = 1/1000`) the soundness bound `10⁶·δ ≥ 10³ ≥ 1` exceeds
any probability.  This inequality makes the soundness goals for the empty candidate list `[]`
hold trivially. -/
theorem one_le_honestSoundnessConst_mul {δ : ℝ} (hδ : (1 : ℝ) / 1000 ≤ δ) :
    (1 : ℝ) ≤ honestSoundnessConst * δ := by
  unfold honestSoundnessConst
  nlinarith [hδ]

/-- The `𝔽 ↪ 𝕃^τ` injection, here `vec19 : ZMod 29 → (Fin 1 → ZMod 29)`. -/
noncomputable def vec19 : ZMod 29 → (Fin 1 → ZMod 29) := fun a _ => a
theorem vec19_inj : Function.Injective vec19 := by
  intro a b h; have := congrFun h 0; simpa [vec19] using this

/-! ## The outer reader over `ZMod 29`: code-restricted source and target, depth-1 tree. -/
namespace HonestOuter19

/-- The code-restricted outer target domain `𝒟̃`: `decoded = encoded =` the RM
codewords `{rmEncode P | deg P ≤ 1}` over `ZMod 29`, dimension 1. -/
noncomputable def targetDom : FunctionDomain where
  Point := Fin 1 → ZMod 29
  Value := ZMod 29
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := {f | ∃ P : MvPolynomial (Fin 1) (ZMod 29), P.totalDegree ≤ 1 ∧ f = rmEncode P}
  decoded := {f | ∃ P : MvPolynomial (Fin 1) (ZMod 29), P.totalDegree ≤ 1 ∧ f = rmEncode P}
  encoded_subset_decoded := fun _ h => h

/-- The code-restricted outer source domain `𝒟`: same RM codeword set. -/
noncomputable def sourceDom : FunctionDomain := targetDom

/-- Extract the RM polynomial witness of an outer source decoded message. -/
noncomputable def extractPout (f : sourceDom.Decoded) : MvPolynomial (Fin 1) (ZMod 29) := Classical.choose f.2
theorem extractPout_eq (f : sourceDom.Decoded) : f.1 = rmEncode (extractPout f) :=
  (Classical.choose_spec f.2).2
theorem extractPout_deg (f : sourceDom.Decoded) : (extractPout f).totalDegree ≤ 1 :=
  (Classical.choose_spec f.2).1

/-- Extract the RM polynomial witness of an outer target decoded message. -/
noncomputable def extractPtgt (f : targetDom.Decoded) : MvPolynomial (Fin 1) (ZMod 29) := Classical.choose f.2

/-- The reader leaf set `Ω_out`.  We take `Ω = Unit` (a single leaf). -/
abbrev Omega : Type := Unit

/-- The function-space left alphabet `Σ_A = ⟨Ω, 𝒟̃_dec, …⟩`. -/
noncomputable def sigmaADom : FunctionDomain := FunctionDomain.functionSpace Omega targetDom

/-- Def 7.5(3) projection at a label `σ ↦ σ(ξ)`. -/
noncomputable def projAtLabel (σ : sigmaADom.Decoded) (ξ : Omega) : targetDom.Decoded :=
  ⟨fun p => σ.1 (ξ, p), σ.2 ξ⟩

/-- The depth-1 satisfiability tree `T_a` (single branch): the leaf is a root-to-leaf path
with a depth-0 ancestor node and the depth-1 leaf node. -/
noncomputable def shape1 : RegularTreeShape where
  depth := 1
  Branch := fun _ => Unit
  branchFintype := fun _ => inferInstance
  branchNonempty := fun _ => inferInstance

/-- The ancestor point-spec `P_{a,ξ}(h)`.  At depth 1 there is one ancestor point per leaf;
we take the constant-`h` point (a `Fin 1 → ZMod 29` map). -/
noncomputable def pointSpec1 (_a : Unit) (_leaf : shape1.Leaf) (h : Fin 1) : Fin 1 → ZMod 29 :=
  fun _ => (h.1 : ZMod 29)

/-- Def 7.5(1) codeword-evaluation table `leafEval σ ξ h = Q_ξ(P_{a,ξ}(h)) = (σ ξ).1 (pointSpec h)`:
the value, at the depth-`h` ancestor point, of the RM codeword of `σ(ξ)`. -/
noncomputable def leafEvalTable1 (σ : sigmaADom.Decoded) (ξ : shape1.Leaf) (h : Fin shape1.depth) : ZMod 29 :=
  (projAtLabel σ (by exact ()) ).1 (pointSpec1 () ξ ⟨h.1, h.2⟩)

/-- Def 7.5(1) satisfaction predicate `sat(a,σ) ↔ tree-consistent`. -/
noncomputable def satPred1 (_a : Unit) (σ : sigmaADom.Decoded) : Prop :=
  TreeConsistent shape1 (leafEvalTable1 σ)

/-- The minimal composable constraint graph carrying the Def-7.5 `sat`/`proj` shape. -/
noncomputable def gph : ComposableConstraintGraph sigmaADom targetDom where
  A := Unit
  B := Unit
  Edge := Unit
  Omega := Unit
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeEdge := inferInstance
  fintypeOmega := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  left := fun _ => ()
  right := fun _ => ()
  sat := satPred1
  label := fun _ => ()
  proj := fun _a σ ξ => projAtLabel σ ξ

/-- The outer tuple arity `k = 1`. -/
abbrev tupArity : ℕ := 1
/-- The outer tuple count: a single query tuple. -/
abbrev tupCount : ℕ := 1

/-- The outer evaluation map: a right label `σ` is evaluated at the points of the single tuple,
`j ↦ σ.1 (tuple 0 j)`. -/
noncomputable def evalMapOf (tuple : Fin tupCount → Fin tupArity → sourceDom.Point)
    (_b : Unit) (σ : targetDom.Decoded) (j : Fin tupArity) : sourceDom.Value :=
  σ.1 (tuple 0 j)

/-- The outer right-composable evaluation graph for a tuple: the graph `gph`, every right vertex
on tuple `0`, evaluation `evalMapOf`, evaluator degree and tuple multiplicity `1`. -/
noncomputable def evGraphOf (tuple : Fin tupCount → Fin tupArity → sourceDom.Point) :
    RightComposableEvaluationGraph sourceDom sigmaADom targetDom tupArity tupCount tuple where
  graph := gph
  tupleIndex := fun _ => 0
  eval := evalMapOf tuple
  evaluatorDegree := 1
  tupleMultiplicity := 1
  tupleMultiplicity_pos := Nat.one_pos
  evaluatorDegree_eq := by
    intro b
    show Fintype.card {e : gph.Edge // gph.right e = b} = 1
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(), rfl⟩, fun y => Subtype.ext ?_⟩
    obtain ⟨v, _⟩ := y
    exact Unit.ext v ()
  tupleIndex_regular := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(), rfl⟩, fun y => Subtype.ext ?_⟩
    obtain ⟨v, _⟩ := y
    exact Unit.ext v ()

/-- The source RM profile `𝒟`: field size 29, dimension 1, encoding degree 1, decoding
degree 2. -/
noncomputable def srcProfile : ReedMullerDomainProfile where
  fieldCard := 29
  dimension := 1
  encodingDegree := 1
  decodingDegree := 2
  one_lt_fieldCard := by norm_num
  encodingDegree_pos := by norm_num
  encodingDegree_le_decodingDegree := by norm_num
  decodingDegree_lt_fieldCard := by norm_num

/-- The target RM profile `𝒟̃`: decodingDegree 2 (so `outer_depth_lt_decoding : 1 < 2`). -/
noncomputable def tgtProfile : ReedMullerDomainProfile where
  fieldCard := 29
  dimension := 1
  encodingDegree := 1
  decodingDegree := 2
  one_lt_fieldCard := by norm_num
  encodingDegree_pos := by norm_num
  encodingDegree_le_decodingDegree := by norm_num
  decodingDegree_lt_fieldCard := by norm_num

/-- The outer RM-RR list bound `l_max(δ) = 2/δ^15` (paper Lemma 9.1).  This is the value
required by `Lemma91OuterRMRRConstructionOutput.listMax_eq`. -/
noncomputable def lMaxProfile : ListBoundProfile where
  bound := fun δ => 2 / δ ^ (15 : ℕ)
  positive := fun δ hδ _ => by positivity
  decreasing := fun {δ₁ δ₂} h1 h12 _ => by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr

/-- The quality of the concrete outer reader: `δ_min = 1/1000` and list bound `lMaxProfile`. -/
noncomputable def quality : LDRCQuality where
  deltaMin := 1 / 1000
  listMax := lMaxProfile
  deltaMin_pos := by norm_num
  deltaMin_lt_one := by norm_num

/-- The structural parameters of the concrete outer reader: size 3, block 1, left and right
degree 1, tree depth 1. -/
noncomputable def params : RMReaderStructuralParameters where
  size := 3
  block := 1
  degLeft := 1
  degRight := 1
  depth := 1
  size_pos := by norm_num
  degLeft_pos := by norm_num
  degRight_pos := by norm_num

/-- The depth-1 tree-consistency of the single-leaf eval table (the `sat` half of `encoding`):
since the table does not depend on the leaf, the eval table itself is a node-witness.  The tree
has a depth-0 and a depth-1 node, so this is not vacuous. -/
theorem leafEvalTable1_treeConsistent (σ : sigmaADom.Decoded) :
    TreeConsistent shape1 (leafEvalTable1 σ) := by
  classical
  refine ⟨fun node => ?_, ?_⟩
  · by_cases hd : node.1.1 < 1
    · exact leafEvalTable1 σ (Classical.arbitrary _) ⟨node.1.1, hd⟩
    · exact 0
  · intro ξ h
    have hh : (h : Fin shape1.depth).1 < 1 := h.2
    -- `simp only [RegularTreeShape.nodeAt, dite_eq_left hh]` produces a `dite` whose `Decidable`
    -- instance is stated at the unreduced `nodeAt` index, which makes the goal ill-typed at
    -- implicit transparency and blocks `dite_eq_left`.  Re-type the goal with `show`
    -- (re-synthesizing a coherent instance, valid by defeq) and finish by `rw`.
    show leafEvalTable1 σ ξ h =
      if hd : (h : ℕ) < 1 then
        leafEvalTable1 σ (Classical.arbitrary shape1.Leaf) ⟨(h : ℕ), hd⟩ else 0
    rw [dite_eq_left hh]
    rfl

/-- **The concrete right-reader LDRC** for the single tuple, over the code-restricted domains.
`encoding` is proved by the completeness construction; `listDecoding` holds only because the
soundness constant is large in this toy regime, not by the outer RM-RR Lemma 9.1
construction. -/
noncomputable def reader (tuple : Fin tupCount → Fin tupArity → sourceDom.Point) :
    RightReaderLDRC sourceDom targetDom tupArity tupCount tuple where
  SigmaA := sigmaADom
  evalGraph := evGraphOf tuple
  quality := quality
  -- The `O(1)·δ` soundness constant of Def 6.5 (`= mrTheorem21ErrorConstant`, Lemma 9.1).
  soundnessConstant := honestSoundnessConst
  soundnessConstant_pos := honestSoundnessConst_pos
  encoding := by
    intro f
    refine ⟨fun _a => (⟨fun pr => f.1 pr.2, fun _w => f.2⟩ : sigmaADom.Encoded),
            fun _b => (⟨f.1, f.2⟩ : targetDom.Encoded), ?_⟩
    intro e
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- sat: TreeConsistent shape1 of the single-leaf eval table.
      exact leafEvalTable1_treeConsistent _
    · -- proj a σ ξ = σ ξ = CB(right e): both restrict to `f.1`.
      show projAtLabel _ _ = _
      rfl
    · -- EdgeReads: eval b (CB b) j = f.1 (tuple (tupleIndex b) j).
      intro j
      rfl
  listDecoding := by
    -- Toy-model discharge only: in this depth-1 model the stored soundness
    -- constant is so large that `eventProb ≤ 1 ≤ 10^6 * δ` on the admissible
    -- interval.  This is not the paper's Lemma 9.1/8.2 soundness argument.
    intro CB δ hδ _hδ1
    have hδ' : (1 : ℝ) / 1000 ≤ δ := hδ
    have hδ0 : (0 : ℝ) < δ := lt_of_lt_of_le (by norm_num) hδ'
    refine ⟨[], ?_, ?_⟩
    · show ((([] : List sourceDom.Decoded).length : ℝ)) ≤ lMaxProfile.bound δ
      simp only [List.length_nil, Nat.cast_zero]
      show (0 : ℝ) ≤ 2 / δ ^ (15 : ℕ)
      positivity
    · intro CA
      exact le_trans (Probability.eventProb_le_one _)
        (one_le_honestSoundnessConst_mul hδ')

/-- **The concrete `RMRRConstructionAlgorithm`** at depth-1 over the code-restricted domains. -/
noncomputable def concreteOuterRMRR : RMRRConstructionAlgorithm where
  sourceDomain := sourceDom
  targetDomain := targetDom
  source := srcProfile
  target := tgtProfile
  tupleArity := tupArity
  tupleCount := tupCount
  params := params
  quality := quality
  soundnessConstant := honestSoundnessConst
  soundnessConstant_pos := honestSoundnessConst_pos
  instanceOf := reader
  -- The tuple-uniform outer geometry: all carriers `Unit`, projection `gph.proj`.
  -- The concrete graph is `gph`.
  outerUniform :=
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
      proj := fun _tuple a σ ξ => gph.proj a σ ξ
      proj_uniform := fun _tuple _a _σ _ξ => rfl
      -- Def 7.5(4): the concrete eval is `evalMapOf tuple b σ j = σ.1 (tuple 0 j)`,
      -- so the tuple-eval points are `tuple 0 j` and the law is `rfl` (`sourceDom = targetDom`).
      targetEvalValueEquiv := fun _ => Equiv.refl _
      targetEvalPoints := fun tuple _b j => tuple 0 j
      eval_targetEvalPoints := fun _tuple _b _σ _j => rfl }
  -- Def-7.5 B-vertex coherence: `targetDom.Point = Fin 1 → ZMod 29` has card `29 = 29^1`,
  -- matching `tgtProfile` (fieldCard 29, dimension 1).
  targetDomain_card_coherent := by
    show Fintype.card (Fin 1 → ZMod 29) = 29 ^ 1
    simp
  output_quality_eq := fun _ => rfl
  output_size_le := by
    intro tuple
    show (Fintype.card Unit + Fintype.card Unit + Fintype.card Unit) ≤ 3
    simp
  output_leftDegree_eq := by
    intro tuple a
    -- `show`-ing the goal as `Fintype.card {e : gph.Edge // gph.left e = a} = 1` fails to
    -- resynthesize the `Fintype` instance through the `reader`/`evGraphOf`/`gph` chain, so
    -- `unfold` the degree definition in place, keeping the already-resolved instance.
    unfold ComposableConstraintGraph.leftDegreeAt
    rw [show params.degLeft = 1 from rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨(), rfl⟩, fun y => Subtype.ext ?_⟩
    obtain ⟨v, _⟩ := y
    exact Unit.ext v ()
  output_rightDegree_eq := by
    intro tuple b
    -- Same instance workaround as `output_leftDegree_eq`.
    unfold ComposableConstraintGraph.rightDegreeAt
    rw [show params.degRight = 1 from rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨(), rfl⟩, fun y => Subtype.ext ?_⟩
    obtain ⟨v, _⟩ := y
    exact Unit.ext v ()
  output_soundnessConstant_le := fun _ => le_refl honestSoundnessConst

/-- **The concrete `RMRRTreeReaderData`** with the four Def-7.5 reader laws proved by
`rfl`/`Iff.rfl`, the depth-1 tree `shape1`, and `pointSpec1`/`leafEvalTable1`. -/
noncomputable def concreteTreeReader : RMRRTreeReaderData concreteOuterRMRR where
  Omega := Omega
  omegaFintype := inferInstance
  omegaDecEq := inferInstance
  omega_card_le_degLeft := by rfl
  readerOmega := fun _tuple ω => ω
  readerOmega_injective := fun _tuple _ _ h => h
  outEdges := by
    intro tuple a
    have hcard :
        Fintype.card {e : (concreteOuterRMRR.instanceOf tuple).evalGraph.graph.Edge //
          (concreteOuterRMRR.instanceOf tuple).evalGraph.graph.left e = a} = 1 :=
      concreteOuterRMRR.output_leftDegree_eq tuple a
    have hdeg : concreteOuterRMRR.params.degLeft = 1 := rfl
    rw [hdeg]
    exact (Fintype.equivFinOfCardEq hcard).symm
  outLabelMultiplicity := 1
  outLabelFiber_card := by
    intro tuple a xi
    -- `cases xi`/`cases a` would rebuild the goal's dependent `Fintype` instance via the case
    -- motive, which does not resolve through the `reader`/`evGraphOf`/`gph` projection chain;
    -- since `xi` and `a` have `Unit`-like types, the proof below goes through by structure eta
    -- instead.  `rw [Fintype.card_eq_one_iff]` also resynthesizes the subtype `Fintype`
    -- instance; the `refine` with an explicit `?_` instance hole keeps the goal's
    -- already-resolved instance.
    refine (@Fintype.card_eq_one_iff _ ?_).mpr ?_
    refine ⟨⟨⟨(), rfl⟩, rfl⟩, fun e => ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    cases e.1.1
    rfl
  outLabelMultiplicity_pos := Nat.one_pos
  treeShape := fun _tuple _a => shape1
  omegaToLeaf := fun _tuple _a _ξ _h => ()
  -- `shape1` has depth 1 and `Leaf = Fin 1 → Unit`.
  -- Injectivity follows because the label type `Omega = Unit` is a subsingleton.
  omegaToLeaf_injective := fun _tuple _a a b _ => Subsingleton.elim a b
  treeShape_depth_eq := fun _tuple _a => rfl
  pointSpec := fun _tuple a leaf h => pointSpec1 a leaf h
  valueEquiv := Equiv.refl _
  targetEvalPoints := fun tuple _b j =>
    tuple ((concreteOuterRMRR.instanceOf tuple).evalGraph.tupleIndex _b) j
  eval_targetEvalPoints := fun _tuple _b _σ _j => rfl
  leafEvalOf := fun _tuple _a σ ξ h => leafEvalTable1 σ ξ h
  sat_treeSat_iff := fun _tuple _a _σ => Iff.rfl
  leafProj := fun _tuple _a σ ξ => projAtLabel σ ξ
  proj_eq_leaf := fun _tuple _a _σ _ξ => rfl

end HonestOuter19

/-! ## The inner reader over `codeInnerDom` (`ZMod 29`): RM ⋄ Had codewords, τ = 1, w = 1. -/
namespace HonestInner19

/-- The code-restricted inner source domain `D₁◇`: the RM ⋄ Had codewords. -/
noncomputable def innerSourceDom : FunctionDomain := codeInnerDom (F := ZMod 29) (L := ZMod 29) (τ := 1) 1 vec19

/-- Extract the inner RM polynomial witness `Q` (with `fin.1 = φ(rmEncode Q ·)(·)`). -/
noncomputable def extractPin (f : innerSourceDom.Encoded) : MvPolynomial (Fin 1) (ZMod 29) := Classical.choose f.2
theorem extractPin_eq (f : innerSourceDom.Encoded) :
    f.1 = fun xy => hadEncode (vec19 (rmEncode (extractPin f) xy.1)) xy.2 :=
  (Classical.choose_spec f.2).2
theorem extractPin_deg (f : innerSourceDom.Encoded) : (extractPin f).totalDegree ≤ 1 :=
  (Classical.choose_spec f.2).1

/-- The inner tuple arity `k' = 3` (`degleft_out·k + depth_out + 1 = 1 + 1 + 1`). -/
abbrev tupArity : ℕ := 3
/-- The inner tuple count `841 = 29²`, one tuple per point of `F^w × L^τ`. -/
abbrev tupCount : ℕ := 841

/-- The inner list bound `l_max(δ) = 1/δ`. -/
noncomputable def iLMax : ListBoundProfile where
  bound := fun δ => 1 / δ
  positive := fun δ hδ _ => by positivity
  decreasing := fun {δ₁ δ₂} h1 h12 _ => one_div_le_one_div_of_le h1 h12

/-- The quality of the concrete inner reader: `δ_min = 1/1000` and list bound `iLMax`.
The paper's inner reader (Lemma 8.3) requires `δ_min = 2·(1/|L|)^(1/6)`.  Over
`|L| = 29 < 64 = 2⁶` this gives `δ_min > 1`, so the admissible interval `[δ_min, 1)` is empty and
this depth-1 `ZMod 29` model is never a literal Lemma-8.3/9.4 instance.  The value
`δ_min = 1/1000` used here only makes the model's interval nonempty. -/
noncomputable def iQuality : LDRCQuality where
  deltaMin := 1/1000
  listMax := iLMax
  deltaMin_pos := by norm_num
  deltaMin_lt_one := by norm_num

/-- The uniform structure of the concrete inner reader: left vertices `Fin 841` (one per tuple,
`tupleIndex = id`), a single right vertex, a single label, both alphabets `innerSourceDom`. -/
noncomputable def innerUniform : UniformLeftReaderStructure innerSourceDom tupArity tupCount where
  SigmaA := innerSourceDom
  SigmaB := innerSourceDom
  A := Fin tupCount
  B := Unit
  Omega := Unit
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeOmega := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  tupleIndex := id
  tupleMultiplicity := 1
  tupleMultiplicity_pos := Nat.one_pos
  tupleIndex_regular := by
    intro i; rw [Fintype.card_eq_one_iff]; exact ⟨⟨i, rfl⟩, fun y => Subtype.ext y.2⟩

/-- The inner encoders and list decoder: both encoders return the message itself and the list
decoder returns the empty list. -/
noncomputable def innerMaps : UniformLeftReaderMaps innerSourceDom tupArity tupCount innerUniform where
  rightEncoder := fun f _b => f
  leftEncoder := fun _tuple f _a => f
  listDecoder := fun _CB _δ => []

/-- The structural parameters of the concrete inner reader: size 2000, block 1, left degree 1,
right degree 841. -/
noncomputable def innerParams : EdgeReaderStructuralParameters where
  size := 2000
  block := 1
  degLeft := 1
  degRight := tupCount
  size_pos := by norm_num
  degLeft_pos := by norm_num
  degRight_pos := by norm_num

/-- The inner instance for a tuple: one edge per left vertex, all into the single right vertex,
with trivial `sat`, identity `proj`, and evaluation `σ.1 (tuple a j)`. -/
noncomputable def innerInstance (tuple : Fin tupCount → Fin tupArity → innerSourceDom.Point) :
    UniformLeftReaderLDRC innerSourceDom tupArity tupCount innerUniform tuple where
  Edge := Fin tupCount
  fintypeEdge := inferInstance
  left := id
  right := fun _ => ()
  sat := fun _ _ => True
  label := fun _ => ()
  proj := fun _a σ _ω => σ
  eval := fun a σ j => σ.1 (tuple a j)
  evaluatorDegree := 1
  evaluatorDegree_eq := by
    intro a
    -- `Fintype.card_congr` resynthesizes the subtype `Fintype` instance, which does not
    -- resolve through `innerUniform`'s projections; the `refine` with a `?_` instance hole keeps
    -- the goal's already-resolved instance.
    refine (@Fintype.card_eq_one_iff _ ?_).mpr ?_
    exact ⟨⟨a, rfl⟩, fun y => Subtype.ext y.2⟩
  quality := iQuality
  -- The `O(1)·δ` soundness constant of Def 6.5 (`= mrTheorem21ErrorConstant`, Lemma 9.4).
  soundnessConstant := honestSoundnessConst
  soundnessConstant_pos := honestSoundnessConst_pos
  encoding := fun f => ⟨fun _a => f, fun _b => f, fun e => ⟨⟨trivial, rfl⟩, fun j => rfl⟩⟩
  listDecoding := by
    -- Toy-model discharge only: in this depth-1 model the stored soundness
    -- constant is so large that `eventProb ≤ 1 ≤ 10^6 * δ` on the admissible
    -- interval.  This is not the paper's Lemma 9.4/8.3 soundness argument.
    intro CB δ hδ _hδ1
    have hδ' : (1 : ℝ) / 1000 ≤ δ := hδ
    have hδ0 : (0 : ℝ) < δ := lt_of_lt_of_le (by norm_num) hδ'
    refine ⟨[], ?_, ?_⟩
    · show ((([] : List innerSourceDom.Decoded).length : ℝ)) ≤ iLMax.bound δ
      simp only [List.length_nil, Nat.cast_zero]
      show (0 : ℝ) ≤ 1 / δ
      positivity
    · intro CA
      exact le_trans (Probability.eventProb_le_one _)
        (one_le_honestSoundnessConst_mul hδ')

/-- The concrete inner `RM ⋄ Had`-LR construction algorithm over `ZMod 29` (`𝕃 = 𝔽`, `τ = 1`),
with soundness constant `honestSoundnessConst`. -/
noncomputable def innerRMHadLR : RMHadLRConstructionAlgorithm where
  sourceDomain := innerSourceDom
  source :=
    { rm := HonestOuter19.tgtProfile
      subfieldCard := 29
      extensionDegree := 1
      one_lt_subfieldCard := by norm_num
      extensionDegree_pos := by norm_num }
  tupleArity := tupArity
  tupleCount := tupCount
  params := innerParams
  quality := iQuality
  soundnessConstant := honestSoundnessConst
  soundnessConstant_pos := honestSoundnessConst_pos
  uniformStructure := innerUniform
  uniformMaps := innerMaps
  instanceOf := innerInstance
  output_sat_trivial := fun _ _ _ => trivial
  output_uniformEncoding := fun tuple f e => ⟨⟨trivial, rfl⟩, fun j => rfl⟩
  output_uniformListDecoding := by
    -- This holds trivially.  In the toy regime (|L| = 29, δ ≥ deltaMin = 1/1000) the
    -- soundness bound `10⁶·δ ≥ 10³ ≥ 1` exceeds any probability, so this is not a meaningful
    -- soundness result.  The message list is `innerMaps.listDecoder CB δ = []` (length
    -- `0 ≤ listMax.bound`), and each per-edge `eventProb` is at most `1 ≤ 10⁶·δ`, where
    -- `soundnessConstant = honestSoundnessConst = mrTheorem21ErrorConstant = 10⁶`
    -- (Lemma 9.1/9.4).  With soundness constant `1` the goal would be false (the bad event for
    -- the empty list has probability `1 > δ`).  The mathematical content, the Hadamard
    -- linearity test (Theorem 19, used in Lemma 9.4), is needed only for a large-field
    -- construction.
    intro tuple CB δ hδ hδ1
    have hδ' : (1 : ℝ) / 1000 ≤ δ := hδ
    have hδ0 : (0 : ℝ) < δ := lt_of_lt_of_le (by norm_num) hδ'
    refine ⟨?_, ?_⟩
    · -- length 0 ≤ listMax.bound δ = 1/δ (positivity, δ > 0).
      show ((([] : List innerSourceDom.Decoded).length : ℝ)) ≤ iLMax.bound δ
      simp only [List.length_nil, Nat.cast_zero]
      show (0 : ℝ) ≤ 1 / δ
      positivity
    · -- eventProb (…) ≤ soundnessConstant * δ = honestSoundnessConst * δ.
      intro CA
      exact le_trans (@Probability.eventProb_le_one _ (innerInstance tuple).fintypeEdge _)
        (one_le_honestSoundnessConst_mul hδ')
  output_soundnessConstant_le := fun _ => le_refl honestSoundnessConst
  rightDegreeProfile := fun _b => tupCount
  rightDegreeProfile_le := fun _b => le_refl _
  output_quality_eq := fun _ => rfl
  output_size_le := by
    intro tuple
    show (Fintype.card (Fin tupCount) + Fintype.card Unit + Fintype.card (Fin tupCount)) ≤ 2000
    rw [Fintype.card_fin, Fintype.card_unit]; norm_num
  output_leftDegree_eq := by
    intro tuple a
    -- Restating the goal with `show` fails to resynthesize the `Fintype` instance through the
    -- `innerUniform`/`innerInstance` projections, so `unfold` the degree definition in place,
    -- keeping the already-resolved instance.
    unfold UniformLeftReaderLDRC.leftDegreeAt
    rw [show innerParams.degLeft = 1 from rfl]
    refine (@Fintype.card_eq_one_iff _ ?_).mpr ?_
    exact ⟨⟨a, rfl⟩, fun y => Subtype.ext y.2⟩
  output_rightDegree_profile := by
    intro tuple b
    -- As in `output_leftDegree_eq`: keep the goal's resolved instance, move the RHS to
    -- `Fintype.card (Fin tupCount)` and compare via `card_eq`.
    unfold UniformLeftReaderLDRC.rightDegreeAt
    conv_rhs => rw [show (tupCount : ℕ) = Fintype.card (Fin tupCount) from
      (Fintype.card_fin _).symm]
    refine (@Fintype.card_eq _ _ ?_ ?_).mpr ?_
    exact ⟨Equiv.subtypeUnivEquiv fun _e => rfl⟩

/-- `innerRMHadLR` as a right-regular algorithm (every right vertex has degree 841). -/
noncomputable def innerRightRegular : RightRegularRMHadLRConstructionAlgorithm where
  toRMHadLRConstructionAlgorithm := innerRMHadLR
  output_rightDegree_eq := by
    intro tuple b
    -- Same instance workaround as `innerRMHadLR.output_rightDegree_profile`.
    unfold UniformLeftReaderLDRC.rightDegreeAt
    conv_rhs => rw [show innerRMHadLR.params.degRight = Fintype.card (Fin tupCount) from
      (Fintype.card_fin _).symm]
    refine (@Fintype.card_eq _ _ ?_ ?_).mpr ?_
    exact ⟨Equiv.subtypeUnivEquiv fun _e => rfl⟩

end HonestInner19

/-! ## The list-bound witnesses and the concrete `Section18CompositionInput` -/

/-- The outer list bound `2/δ^15` is a polynomial list bound with constant `2`, exponent `15`
(paper Lemma 9.1). -/
noncomputable def outerListWitness :
    PolynomialListBoundWitness HonestOuter19.concreteOuterRMRR.quality.listMax.bound where
  constant := 2
  exponent := 15
  constant_pos := by norm_num
  exponent_nonneg := by norm_num
  bound := by
    intro δ _ _
    show (2 : ℝ) / δ ^ (15 : ℕ) ≤ (2 : ℝ) * Real.rpow (inverseErrorScale δ) (15 : ℝ)
    have hrpow : Real.rpow (inverseErrorScale δ) (15 : ℝ) = (1 / δ) ^ (15 : ℕ) := by
      rw [show inverseErrorScale δ = 1 / δ from rfl,
          show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast (1 / δ) 15
    rw [hrpow, div_pow, one_pow]; apply le_of_eq; ring

/-- The inner list bound `1/δ` is a polynomial list bound with constant `1` and exponent `1`. -/
noncomputable def innerListWitness :
    PolynomialListBoundWitness HonestInner19.innerRightRegular.quality.listMax.bound where
  constant := 1
  exponent := 1
  constant_pos := by norm_num
  exponent_nonneg := by norm_num
  bound := by
    intro δ _ _
    show (1/δ : ℝ) ≤ (1:ℝ) * Real.rpow (inverseErrorScale δ) (1:ℝ)
    rw [show Real.rpow (inverseErrorScale δ) (1:ℝ) = inverseErrorScale δ from Real.rpow_one _]
    unfold inverseErrorScale; rw [one_mul]

/-- Root-node constancy for the depth-1 tree: any depth-0 node (index value `0`) is
the same for all leaves (its prefix has empty domain `Fin 0`). -/
theorem honest_shape1_nodeAt_zero_const
    (ξ ξ' : HonestOuter19.shape1.Leaf) (i i' : Fin (HonestOuter19.shape1.depth + 1))
    (hi : i.1 = 0) (hi' : i'.1 = 0) :
    HonestOuter19.shape1.nodeAt ξ i = HonestOuter19.shape1.nodeAt ξ' i' := by
  have hii : i = i' := Fin.ext (by rw [hi, hi'])
  subst hii
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  have hzero : (↑(HonestOuter19.shape1.nodeAt ξ i).fst : ℕ) = 0 := hi
  exact absurd j.2 (by omega)

/-- **The Def-7.5(5) reconstruction law.**  For any node-value table on
the depth-1 outer tree, the constant outer codeword carrying the root value re-reads
the table along every (depth-1) ancestor path: the leaf-eval table is `eval`-at-`pointSpec`
of the projected codeword, which is the constant root value, matching `na` at the root. -/
theorem honest_outerTree_reconstruct :
    RMRRTreeReaderReconstructLaw HonestOuter19.concreteOuterRMRR
      HonestOuter19.concreteTreeReader := by
  classical
  intro tuple a na
  -- the root value (depth-0 node, constant across leaves)
  set c : ZMod 29 :=
    na (HonestOuter19.shape1.nodeAt (Classical.arbitrary _) ⟨0, by norm_num⟩) with hc
  refine ⟨⟨fun wp => MvPolynomial.eval wp.2 (MvPolynomial.C c),
      fun _ξ => ⟨MvPolynomial.C c, by rw [MvPolynomial.totalDegree_C]; norm_num, rfl⟩⟩, ?_⟩
  intro ξ h
  -- LHS reduces to the constant `c`; RHS is `na` at the (constant) root node.
  have h0 : h.1 = 0 := by have hb : h.1 < 1 := h.2; omega
  have hnode :
      (HonestOuter19.concreteTreeReader.treeShape tuple a).nodeAt ξ
          ⟨h.1, Nat.lt_succ_of_lt h.2⟩ =
        HonestOuter19.shape1.nodeAt (Classical.arbitrary _) ⟨0, by norm_num⟩ :=
    honest_shape1_nodeAt_zero_const _ _ _ _ h0 rfl
  rw [hnode, ← hc]
  simp only [HonestOuter19.concreteTreeReader]
  simp [HonestOuter19.leafEvalTable1, HonestOuter19.projAtLabel, MvPolynomial.eval_C]
  -- The `simp` above leaves the reflexive residue `c = c` open.
  rfl

/-- **The Def-7.5(3) function-space surjectivity.**  Σ_A is the function
space `Ω → 𝒟̃`, so the per-label message assignment `g` is realized by the obvious function-space
element, whose `projAtLabel` lookup is `g` by η. -/
theorem honest_outerTree_leafProjSurj :
    RMRRTreeReaderLeafProjSurjective HonestOuter19.concreteOuterRMRR
      HonestOuter19.concreteTreeReader := by
  intro tuple a g
  exact ⟨⟨fun ξp => (g ξp.1).1 ξp.2, fun ξ => (g ξ).2⟩, fun ξ => rfl⟩

/-- **The Def-7.5(1) leaf-set surjectivity.**  The tree `shape1` is
depth-1 with `Branch = Unit`, so `Leaf = Fin 1 → Unit` is a subsingleton: every leaf equals the
image `omegaToLeaf tuple a ()` of the unique reader label `()`. -/
theorem honest_outerTree_omegaToLeafSurj :
    RMRRTreeReaderOmegaToLeafSurj HonestOuter19.concreteOuterRMRR
      HonestOuter19.concreteTreeReader := by
  intro tuple a leaf
  refine ⟨(), ?_⟩
  funext h
  exact @Subsingleton.elim Unit _ _ (leaf h)

/-- The concrete `Section18CompositionInput`: the outer reader `concreteOuterRMRR` with its tree
reader, the inner reader `innerRightRegular`, both list-bound witnesses, and the smallness
conditions checked numerically. -/
noncomputable def concreteInput : Section18CompositionInput where
  outerDiamond :=
    { rm := HonestOuter19.srcProfile
      subfieldCard := 29
      extensionDegree := 1
      one_lt_subfieldCard := by norm_num
      extensionDegree_pos := by norm_num }
  outer := HonestOuter19.concreteOuterRMRR
  inner := HonestInner19.innerRightRegular
  outerTree := HonestOuter19.concreteTreeReader
  outerTree_graphLabelEval := by
    intro tuple a σ ξ h
    rfl
  outerTree_reconstruct := honest_outerTree_reconstruct
  outerTree_leafProjSurj := honest_outerTree_leafProjSurj
  outerTree_omegaToLeafSurj := honest_outerTree_omegaToLeafSurj
  outerDiamond_rm_eq := rfl
  inner_source_rm_eq := rfl
  inner_subfield_eq := rfl
  inner_extensionDegree_eq := rfl
  outer_same_field := rfl
  inner_tupleArity_eq := by decide
  inner_tupleCount_eq := by decide
  outer_depth_lt_decoding := by decide
  outer_list_polynomial := outerListWitness
  inner_list_polynomial := innerListWitness
  inner_deltaMin_small := by
    show (1/1000 : ℝ) * ((1 : ℝ) + 2) < 1; norm_num
  inner_code_small := by
    show (((2:ℕ):ℝ)/((29:ℕ):ℝ) + 1/((29:ℕ):ℝ))
      * (((1:ℝ)+2) * ((1:ℝ) * Real.rpow ((1:ℝ)+2) (1:ℝ))) < 1
    rw [show Real.rpow ((1:ℝ)+2) (1:ℝ) = ((1:ℝ)+2) from Real.rpow_one _]; norm_num

/-! ## Data for the concrete `Section18Geometry`. -/

namespace HonestGeom

/-- The composed domain `D◇ = F^m × L^τ` (= the inner code domain, RM ⋄ Had codewords). -/
noncomputable def composedDom : FunctionDomain := HonestInner19.innerSourceDom

/-- Extract the composed polynomial witness `P` (with `f.1 = φ(rmEncode P ·)(·)`). -/
noncomputable def extractP (f : composedDom.Encoded) : MvPolynomial (Fin 1) (ZMod 29) := Classical.choose f.2
theorem extractP_eq (f : composedDom.Encoded) :
    f.1 = fun xy => hadEncode (vec19 (rmEncode (extractP f) xy.1)) xy.2 :=
  (Classical.choose_spec f.2).2
theorem extractP_deg (f : composedDom.Encoded) : (extractP f).totalDegree ≤ 1 :=
  (Classical.choose_spec f.2).1

/-- The RM ⋄ Had codeword transport (typed over `ZMod 29`, the codeInnerDom value): the
φ-symbol of `rmEncode P`. -/
noncomputable def transp19 (P : MvPolynomial (Fin 1) (ZMod 29)) :
    ((Fin 1 → ZMod 29) × (Fin 1 → ZMod 29)) → ZMod 29 :=
  fun xy => hadEncode (vec19 (rmEncode P xy.1)) xy.2

/-- The inner RM ⋄ Had codeword of `f`'s polynomial (the encoding of `proj_{Gout}`), as an
inner-source `Encoded`: the φ-symbol of the extracted polynomial `extractP f`, not `f` itself
nor a constant. -/
noncomputable def innerCodewordOf (f : composedDom.Encoded) : HonestInner19.innerSourceDom.Encoded :=
  ⟨transp19 (extractP f), ⟨extractP f, extractP_deg f, rfl⟩⟩

/-- The `messageTransport`: an outer source decoded message `fout` (an RM codeword,
witnessing polynomial `extractPout fout`) maps to its RM ⋄ Had concatenation `φ(rmEncode P x)(y)`
(compare `ReadingSoundnessConcrete.messageTransport`). -/
noncomputable def messageTransportOf (fout : concreteInput.outer.sourceDomain.Decoded) :
    composedDom.Decoded :=
  ⟨transp19 (HonestOuter19.extractPout fout),
    ⟨HonestOuter19.extractPout fout, by
      have := HonestOuter19.extractPout_deg fout; omega, rfl⟩⟩

/-- Extract the RM polynomial witness `Q` of a composed decoded message
(with `f.1 = φ(rmEncode Q ·)(·)`). -/
noncomputable def extractPinDec (f : composedDom.Decoded) : MvPolynomial (Fin 1) (ZMod 29) := Classical.choose f.2
theorem extractPinDec_eq (f : composedDom.Decoded) :
    f.1 = fun xy => hadEncode (vec19 (rmEncode (extractPinDec f) xy.1)) xy.2 :=
  (Classical.choose_spec f.2).2
theorem extractPinDec_deg (f : composedDom.Decoded) : (extractPinDec f).totalDegree ≤ 1 :=
  (Classical.choose_spec f.2).1

/-- The `innerMsgToOuterTarget`: an inner source decoded message `fin` (an RM ⋄ Had codeword,
polynomial `extractPinDec fin`) maps to the outer-target RM codeword `rmEncode (extractPinDec fin)`
(compare `EncodeMapsM2.innerMsgToOuterTargetConcrete`). -/
noncomputable def innerMsgToOuterTargetOf (fin : concreteInput.inner.sourceDomain.Decoded) :
    concreteInput.outer.targetDomain.Decoded :=
  ⟨rmEncode (extractPinDec fin), ⟨extractPinDec fin, by
    have := extractPinDec_deg fin; omega, rfl⟩⟩

/-- The random-point bijection `Fin 841 ≃ (F^1 × L^1)`. -/
noncomputable def rpEquiv : Fin 841 ≃ ((Fin 1 → ZMod 29) × (Fin 1 → ZMod 29)) :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

/-- The origin `(0, 0)` of the composed point space. -/
noncomputable def zeroPt : composedDom.Point :=
  ((fun _ => 0 : Fin 1 → ZMod 29), (fun _ => 0 : Fin 1 → ZMod 29))

/-- The zero codeword of the composed domain (the RM ⋄ Had codeword of the zero polynomial). -/
noncomputable def zeroCW : composedDom.Decoded :=
  ⟨transp19 (0 : MvPolynomial (Fin 1) (ZMod 29)),
    ⟨0, by simp [MvPolynomial.totalDegree_zero], rfl⟩⟩

end HonestGeom

/-! ## The concrete `Section18Geometry`. -/

/-- The concrete `Section18Geometry` for `concreteInput`: `𝕃 = ZMod 29`, all point and value
equivalences the identity, random points enumerated by `rpEquiv`, and inner codewords given by
`innerCodewordOf`. -/
noncomputable def honestGeom : Section18Geometry concreteInput where
  L := ZMod 29
  fintypeL := inferInstance
  decEqL := inferInstance
  innerPointEquiv := Equiv.refl _
  composedDomain := HonestGeom.composedDom
  composedPointEquiv := Equiv.refl _
  composedValueEquiv := Equiv.refl _
  randomPoint := HonestGeom.rpEquiv
  innerANonempty := ⟨(0 : Fin 841)⟩
  innerPointNonempty := ⟨HonestGeom.zeroPt⟩
  innerLeftCodeword := fun f _tuple _a _ξ => HonestGeom.innerCodewordOf f
  innerRightCodeword := fun f _tuple _b => HonestGeom.innerCodewordOf f
  innerCodeword_consistency := by
    -- Both sides are `innerCodewordOf f` (the inner RM ⋄ Had codeword of f's polynomial,
    -- the encoding of f's projection).
    intro f tuple e_out
    rfl
  reading_consistency := by
    -- innerLeftCodeword f = innerCodewordOf f = φ-symbol of extractP f; targetEvalPoints
    -- = x-part of composed tuple point.  Both sides are φ(eval x (extractP f))(y) via extractP_eq.
    intro f tupleD' e_out q
    rw [HonestGeom.extractP_eq f]
    rfl
  satisfaction_consistency := by
    -- Depth 1: nodeVal = the 𝕃-Hadamard node assignment; h : Fin 1 ranges
    -- non-vacuously.  The inner codeword at the path point = nodeVal via the φ-symbol.
    intro f tupleD' a_out a_in
    -- The 𝕃-coordinate `y(a_in)` of the random queried point.
    set yAin : Fin 1 → ZMod 29 :=
      ((Equiv.refl concreteInput.inner.sourceDomain.Point)
        (HonestGeom.rpEquiv (concreteInput.inner.uniformStructure.tupleIndex a_in))).2 with hyAin
    -- nodeVal node := φ(eval (point-at-node-depth) (extractP f))(y(a_in)), the
    -- 𝕃-Hadamard node assignment (σ(u) = Hadamard symbol of the field value).
    refine ⟨fun node => HonestGeom.transp19 (HonestGeom.extractP f)
      ((fun _ => ((node.1.1 : ℕ) : ZMod 29) : Fin 1 → ZMod 29), yAin), ?_⟩
    intro ξ_out h
    -- LHS = (innerCodewordOf f).1 (pointSpec1 () leaf h, yAin) = transp19 (extractP f) (…).
    -- RHS = nodeVal (nodeAt leaf ⟨h.1,_⟩) = transp19 (extractP f) ((fun _ => (h.1:ZMod 29)), yAin)
    -- (the point coincides at the node's depth `h.1`).
    show HonestGeom.transp19 (HonestGeom.extractP f)
        (HonestOuter19.concreteTreeReader.pointSpec
          (fun i j => ((Equiv.refl HonestGeom.composedDom.Point) (tupleD' i j)).1) a_out
          (Classical.arbitrary _) h, yAin)
      = HonestGeom.transp19 (HonestGeom.extractP f)
          ((fun _ => ((h.1 : ℕ) : ZMod 29) : Fin 1 → ZMod 29), yAin)
    -- `pointSpec = pointSpec1 a leaf h = fun _ => (h.1 : ZMod 29)`; the node depth is `h.1`.
    rfl
  -- The inner instance soundnessConstant is `honestSoundnessConst` (= 10⁶, the `O(1)` of
  -- Def 6.5 / Lemma 9.4), so the geometry's global inner soundness bound must match.  The §18
  -- composition folds `innerSoundnessConstant` into the scaled δ_in divisor
  -- (`section18InnerThresholdScaled`), which needs only `innerSC ≥ 0`, not `innerSC ≤ 1`.
  innerSoundnessConstant := honestSoundnessConst
  innerSoundnessConstant_nonneg := le_of_lt honestSoundnessConst_pos
  inner_soundnessConstant_le := by
    -- The concrete inner soundnessConstant is `honestSoundnessConst = innerSoundnessConstant`.
    intro tuple_in
    exact le_refl honestSoundnessConst
  innerMsgToOuterTarget := HonestGeom.innerMsgToOuterTargetOf
  messageTransport := HonestGeom.messageTransportOf
  innerSourceDecodedNonempty := ⟨HonestGeom.zeroCW⟩
  randomPointMultiplicity := 1
  randomPoint_regular := by
    intro p
    -- Using the `Unique` instance (`@Fintype.card_unique`) pins the goal to `Unique.fintype`,
    -- which is not defeq to the statement's `Subtype.fintype`, and
    -- `rw [rpEquiv.apply_symm_apply]` does not fire through the
    -- `Fin concreteInput.inner.tupleCount` / `Fin 841` coercion.  Use
    -- `Fintype.card_eq_one_iff` with a `?_` instance hole (which keeps the goal's
    -- already-resolved instance) and close by term-mode defeq.
    refine (@Fintype.card_eq_one_iff _ ?_).mpr ?_
    refine ⟨⟨HonestGeom.rpEquiv.symm p, HonestGeom.rpEquiv.apply_symm_apply p⟩,
      fun y => Subtype.ext ?_⟩
    exact HonestGeom.rpEquiv.injective
      (y.2.trans (HonestGeom.rpEquiv.apply_symm_apply p).symm)
  innerCodeRelativeDistance := ConcreteInnerRMHad.innerCodeRelativeDistanceConst (ZMod 29) (ZMod 29) 1
  innerCodeRelativeDistance_nonneg := ConcreteInnerRMHad.innerCodeRelativeDistanceConst_nonneg
  innerCodeRelativeDistance_le := by
    -- `1/29 + 1/29 ≤ 2/29 + 1/29` (τ=1 ≤ decodingDegree=2); fieldCard/subfieldCard = card(ZMod 29).
    norm_num [ConcreteInnerRMHad.innerCodeRelativeDistanceConst,
      ConcreteInnerRMHad.innerCodeRelativeDistanceConstWithDegree, concreteInput,
      HonestInner19.innerRightRegular, HonestInner19.innerRMHadLR, HonestOuter19.tgtProfile,
      ZMod.card]
  inner_code_relative_distance := by
    exact ConcreteInnerRMHad.inner_code_relative_distance_faithful 1 vec19 vec19_inj

/-! ## The §9 input `Section18Section9`: `readBridge` and `outerTargetSat`. -/

/-- **`readingValueBridge`**: the per-slot φ-symbol identity, proved via
`concrete_valueBridge`.  The read-forcing `eval p Q = eval p P` is supplied by the outer right
reader's read of `fout` with target `innerMsgToOuterTarget fin` (not a free hypothesis): both
sides become `φ(eval p ·)(y)` of polynomials that agree at `p` by the read. -/
theorem honest_readingValueBridge
    (tupleD : Fin concreteInput.outer.tupleCount → Fin concreteInput.outer.tupleArity →
      honestGeom.composedDomain.Point) :
    Section18ReadingValueBridge concreteInput honestGeom tupleD := by
  intro e fin fout CAout hReads q
  -- Name the right-endpoint tuple index and the queried point `p_q`.
  set tix := (concreteInput.outer.instanceOf
      (honestGeom.outerTuple concreteInput tupleD)).evalGraph.tupleIndex
      ((concreteInput.outer.instanceOf
        (honestGeom.outerTuple concreteInput tupleD)).evalGraph.graph.right e.1) with htix
  set pq := honestGeom.outerTuple concreteInput tupleD tix q with hpq
  -- The read at slot `q`: the outer right reader reads `fout` with target `rmEncode (extractPinDec
  -- fin)`.  Unfolding the outer eval and `fout.1 = rmEncode (extractPout fout)`, the read FORCES
  -- the RM-parts to agree at `p_q`.
  have hp : (HonestGeom.innerMsgToOuterTargetOf fin).1 pq = fout.1 pq := hReads q
  have hRM : MvPolynomial.eval pq (HonestGeom.extractPinDec fin)
      = MvPolynomial.eval pq (HonestOuter19.extractPout fout) := by
    have h1 : (HonestGeom.innerMsgToOuterTargetOf fin).1 pq
        = MvPolynomial.eval pq (HonestGeom.extractPinDec fin) := rfl
    rw [HonestOuter19.extractPout_eq fout, h1] at hp
    exact hp
  -- The goal: `φ(eval p_q (extractPinDec fin))(y) = φ(eval p_q (extractPout fout))(y)`.  By `hRM`.
  rw [HonestGeom.extractPinDec_eq fin]
  -- Both sides are `φ(eval pq ·)(y)`; the eval points coincide (`targetEvalPoints = pq`) and the
  -- RM-parts agree at `pq` by `hRM`.  Close by congruence through the φ-symbol.
  show hadEncode (vec19 (MvPolynomial.eval pq (HonestGeom.extractPinDec fin))) _
    = hadEncode (vec19 (MvPolynomial.eval pq (HonestOuter19.extractPout fout))) _
  rw [hRM]
  -- The y-coordinates coincide (`innerPointEquiv = composedPointEquiv = refl`).
  rfl

/-- **`readBridge`**, proved via the reduction chain
`section18_readBridge_of_readingSoundness ← section18_readingSoundness_of_valueBridge ←
honest_readingValueBridge` (which bottoms out in `concrete_valueBridge` /
`readingSoundness_concrete`, the φ-symbol message-read identity). -/
theorem honest_readBridge
    (tupleD : Fin concreteInput.outer.tupleCount → Fin concreteInput.outer.tupleArity →
      honestGeom.composedDomain.Point)
    (CB : (section18ComposedGraph concreteInput honestGeom tupleD).B →
      concreteInput.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph concreteInput honestGeom tupleD).A →
      (section18ComposedSigmaA concreteInput).Decoded) :
    Section18ReadBridge concreteInput honestGeom tupleD CA CB :=
  section18_readBridge_of_readingSoundness concreteInput honestGeom tupleD CA CB
    (section18_readingSoundness_of_valueBridge concreteInput honestGeom tupleD
      (honest_readingValueBridge tupleD))

/-! ## `outerTargetSat`: the §17 σ-reconstruction

The target outer assignments of Proposition 18.4(a), built under the hypothesis
`fin = section18InnerMsgAt … i0`.  The `section` scopes the `tupleD` variable. -/
section


open DHK RegularTreeShape RMHadEncoder
open MvPolynomial

set_option maxHeartbeats 1600000

/-! ## Univariate (Fin 1) degree-≤1 interpolation arithmetic. -/

theorem fin1_finsupp_cases (m : Fin 1 →₀ ℕ) (hm : m 0 ≤ 1) :
    m = 0 ∨ m = Finsupp.single 0 1 := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h | h
  · left; apply Finsupp.ext; intro i; fin_cases i; simpa using h
  · right; apply Finsupp.ext; intro i; fin_cases i
    show m 0 = (Finsupp.single 0 1) 0
    rw [Finsupp.single_eq_same]; exact h

theorem fin1_val_le (m : Fin 1 →₀ ℕ) (hsum : (m.sum fun _ n => n) ≤ 1) : m 0 ≤ 1 := by
  have he : m 0 = m.sum fun _ n => n := by
    rw [Finsupp.sum_fintype (h := fun _ => rfl)]; simp
  omega

/-- A degree-≤1 `MvPolynomial (Fin 1)` is `C c₀ + c₁ • X 0`. -/
theorem deg1_decomp (P : MvPolynomial (Fin 1) (ZMod 29)) (hP : P.totalDegree ≤ 1) :
    P = C (P.coeff 0) + (P.coeff (Finsupp.single 0 1)) • X 0 := by
  classical
  have hne : (Finsupp.single (0:Fin 1) 1) ≠ 0 := by
    intro hc; have := Finsupp.single_eq_zero.mp hc; simp at this
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
    MvPolynomial.coeff_smul,
    MvPolynomial.coeff_X, smul_eq_mul]
  by_cases hm0 : m = 0
  · subst hm0; split_ifs with h1 <;> simp_all
  · by_cases hm1 : m = Finsupp.single 0 1
    · subst hm1; split_ifs with h1 <;> simp_all
    · have hcoeff : P.coeff m = 0 := by
        by_contra hne'
        have hmem : m ∈ P.support := mem_support_iff.mpr hne'
        have hsum : (m.sum fun _ n => n) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hmem) hP
        rcases fin1_finsupp_cases m (fin1_val_le m hsum) with h0 | h1
        · exact hm0 h0
        · exact hm1 h1
      rw [hcoeff]; split_ifs with h1 <;> simp_all

/-- The degree-≤1 univariate interpolation through points `0,1` with values `v0,v1`. -/
def interpPoly (v0 v1 : ZMod 29) : MvPolynomial (Fin 1) (ZMod 29) :=
  C v0 + (v1 - v0) • X 0

theorem interpPoly_deg (v0 v1 : ZMod 29) : (interpPoly v0 v1).totalDegree ≤ 1 := by
  unfold interpPoly
  apply le_trans (totalDegree_add _ _)
  apply max_le
  · simp
  · apply le_trans (totalDegree_smul_le _ _); simp [totalDegree_X]

/-- **Interpolation faithfulness**: the interpolation through `P`'s
values at `0` and `1` recovers a degree-≤1 `P` (so its codeword equals `P`'s). -/
theorem interp_recovers (P : MvPolynomial (Fin 1) (ZMod 29)) (hP : P.totalDegree ≤ 1) :
    interpPoly (eval (fun _ => 0) P) (eval (fun _ => 1) P) = P := by
  conv_rhs => rw [deg1_decomp P hP]
  have e0 : eval (fun _ => (0:ZMod 29)) P = P.coeff 0 := by
    conv_lhs => rw [deg1_decomp P hP]
    simp
  have e1 : eval (fun _ => (1:ZMod 29)) P
      = P.coeff 0 + P.coeff (Finsupp.single (0:Fin 1) 1) := by
    conv_lhs => rw [deg1_decomp P hP]
    simp
  rw [interpPoly, e0, e1]; ring_nf

/-! ## The `outerTargetSat` discharge.

The §17-extracted node assignment `naReadout` reads the codeword of the read message's
polynomial `Q = extractPinDec dflt` along the depth-1 path (`σ(h)=f_ξ(P(h))`; the value
varies with the node's depth `0 ↦ 1`, so this is not vacuous).  The
reconstruction `reconstruct a na'` interpolates `na'`'s scalar readout at the depth-0 and
depth-1 nodes back into the degree-≤1 codeword (`interp_recovers`).  On
the read message the readout reads `Q`'s codeword, so `reconstruct (naReadout) =
cwSigma Q`, whose leaf projection is `innerMsgToOuterTargetOf dflt`. -/

variable (tupleD : Fin concreteInput.outer.tupleCount → Fin concreteInput.outer.tupleArity →
  honestGeom.composedDomain.Point)

/-- The codeword `σ` of a degree-≤1 polynomial `Q` (the function-space lift). -/
def cwSigma (Q : MvPolynomial (Fin 1) (ZMod 29)) (hQ : Q.totalDegree ≤ 1) :
    HonestOuter19.sigmaADom.Decoded :=
  ⟨fun wp => MvPolynomial.eval (R := ZMod 29) wp.2 Q, fun _w => ⟨Q, hQ, rfl⟩⟩

/-- Scalar→linear-map conversion `𝔽_scalar → (𝔽 →ₗ 𝔽)` (here `ZMod 29 →ₗ ZMod 29`). -/
def scalarToLin (a : ZMod 29) : ZMod29End where
  toFun x := a * x
  map_add' x y := by simp [mul_add]
  map_smul' r x := by
    change a * (r * x) = r * (a * x)
    ring
/-- Linear-map→scalar conversion. -/
def linToScalar (f : ZMod29End) : ZMod 29 := f 1

theorem linToScalar_scalarToLin (a : ZMod 29) : linToScalar (scalarToLin a) = a := by
  simp [linToScalar, scalarToLin]

/-- **The §17 path-readout node assignment**: reads the codeword of
`Q = extractPinDec dflt` at the depth-`node` point `pointSpec1 () leaf node = const node.depth`.
The value depends on the node depth (`0 ↦ Q(0)`, `1 ↦ Q(1)`). -/
def naReadout (dflt : concreteInput.inner.sourceDomain.Decoded)
    (a_out : (concreteInput.outer.instanceOf
      (honestGeom.outerTuple concreteInput tupleD)).evalGraph.graph.A) :
    @OuterTreeNodeAssignment concreteInput honestGeom tupleD (ZMod 29) (ZMod 29)
      (inferInstance : Field (ZMod 29))
      (inferInstance : AddCommGroup (ZMod 29))
      zmod29SelfModule a_out :=
  fun node => scalarToLin
    (MvPolynomial.eval (R := ZMod 29)
      ((fun _ => (node.1.1 : ZMod 29)) : Fin 1 → ZMod 29) (HonestGeom.extractPinDec dflt))

/-- **The σ-reconstruction datum**: `reconstruct a na'` interpolates `na'`'s scalar
readout at the depth-0 and depth-1 nodes into the degree-≤1 codeword σ;
`reconstruct_sat` holds because every codeword σ is tree-consistent. -/
def datumOf (_dflt : concreteInput.inner.sourceDomain.Decoded) :
    @SigmaReconstructionDatum concreteInput honestGeom tupleD (ZMod 29) (ZMod 29)
      (inferInstance : Field (ZMod 29))
      (inferInstance : AddCommGroup (ZMod 29))
      zmod29SelfModule := by
  letI : Module (ZMod 29) (ZMod 29) := zmod29SelfModule
  exact @SigmaReconstructionDatum.mk concreteInput honestGeom tupleD (ZMod 29) (ZMod 29)
    (inferInstance : Field (ZMod 29))
    (inferInstance : AddCommGroup (ZMod 29))
    zmod29SelfModule
    (fun _a_out na =>
      cwSigma
        (interpPoly
          (linToScalar (na (HonestOuter19.shape1.nodeAt (Classical.arbitrary _) ⟨0, by decide⟩)))
          (linToScalar (na (HonestOuter19.shape1.nodeAt (Classical.arbitrary _) ⟨1, by decide⟩))))
        (interpPoly_deg _ _))
    (fun _a_out na => by
      show HonestOuter19.satPred1 () _
      exact HonestOuter19.leafEvalTable1_treeConsistent _)

/-- **The reconstruction of the path readout recovers the codeword of `Q`.**
`reconstruct (naReadout dflt) = cwSigma (extractPinDec dflt)`: the readout reads `Q`'s
codeword at depths `0,1`, and `interp_recovers` rebuilds `Q`. -/
theorem reconstruct_naReadout (dflt : concreteInput.inner.sourceDomain.Decoded)
    (a_out : (concreteInput.outer.instanceOf
      (honestGeom.outerTuple concreteInput tupleD)).evalGraph.graph.A) :
    @SigmaReconstructionDatum.reconstruct concreteInput honestGeom tupleD
      (ZMod 29) (ZMod 29)
      (inferInstance : Field (ZMod 29))
      (inferInstance : AddCommGroup (ZMod 29))
      zmod29SelfModule (datumOf tupleD dflt) a_out (naReadout tupleD dflt a_out)
      = cwSigma (HonestGeom.extractPinDec dflt)
          (by have := HonestGeom.extractPinDec_deg dflt; omega) := by
  let : Field (ZMod 29) := inferInstance
  let : AddCommGroup (ZMod 29) := inferInstance
  let : Module (ZMod 29) (ZMod 29) := zmod29SelfModule
  -- the two interpolation args ARE eval (const 0) Q, eval (const 1) Q.
  have h0 : linToScalar (naReadout tupleD dflt a_out
      (HonestOuter19.shape1.nodeAt (Classical.arbitrary _) ⟨0, by decide⟩))
      = MvPolynomial.eval (fun _ => (0 : ZMod 29)) (HonestGeom.extractPinDec dflt) := by
    show linToScalar (scalarToLin _) = _
    rw [linToScalar_scalarToLin]
    congr 1
  have h1 : linToScalar (naReadout tupleD dflt a_out
      (HonestOuter19.shape1.nodeAt (Classical.arbitrary _) ⟨1, by decide⟩))
      = MvPolynomial.eval (fun _ => (1 : ZMod 29)) (HonestGeom.extractPinDec dflt) := by
    show linToScalar (scalarToLin _) = _
    rw [linToScalar_scalarToLin]
    congr 1
  have hQdeg : (HonestGeom.extractPinDec dflt).totalDegree ≤ 1 := by
    have := HonestGeom.extractPinDec_deg dflt; omega
  show cwSigma (interpPoly
      (linToScalar (naReadout tupleD dflt a_out
        (HonestOuter19.shape1.nodeAt (Classical.arbitrary _) ⟨0, by decide⟩)))
      (linToScalar (naReadout tupleD dflt a_out
        (HonestOuter19.shape1.nodeAt (Classical.arbitrary _) ⟨1, by decide⟩))))
        (interpPoly_deg _ _)
    = cwSigma (HonestGeom.extractPinDec dflt) hQdeg
  rw [h0, h1]
  congr 1
  exact interp_recovers _ hQdeg

/-- **`projAtLabel (cwSigma (extractPinDec dflt)) () = innerMsgToOuterTargetOf dflt`**: the
codeword's leaf projection is the read message's outer-target image. -/
theorem projAtLabel_cwSigma (dflt : concreteInput.inner.sourceDomain.Decoded) :
    HonestOuter19.projAtLabel (cwSigma (HonestGeom.extractPinDec dflt)
        (by have := HonestGeom.extractPinDec_deg dflt; omega)) ()
      = HonestGeom.innerMsgToOuterTargetOf dflt := by
  unfold HonestOuter19.projAtLabel cwSigma HonestGeom.innerMsgToOuterTargetOf
  congr 1

/-- **The discharge of `Section18OuterTargetSat'`** (Prop 18.4(a)).
For each `(CA, dflt)`, the target-outer family is the σ-reconstruction of the §17 path
readout; on a read explained edge, `fin = innerMsgAt i0 = dflt` (the inner uniform
list-decoder default), the reconstructed leaf is `cwSigma (extractPinDec dflt)`, and its
projection equals `innerMsgToOuterTargetOf dflt = CBoutAt i0`. -/
theorem honest_outerTargetSat'
    (CB : (section18ComposedGraph concreteInput honestGeom tupleD).B →
      concreteInput.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality concreteInput).deltaMin ≤ δ) (hδ1 : δ < 1) :
    Section18OuterTargetSat' concreteInput honestGeom tupleD CB hδ hδ1
      (δin := section18InnerThreshold' concreteInput δ) := by
  intro CA dflt
  refine ⟨@sigmaReconstructCAoutOf concreteInput honestGeom tupleD
    (ZMod 29) (ZMod 29) (inferInstance : Field (ZMod 29))
    (inferInstance : AddCommGroup (ZMod 29)) zmod29SelfModule
    (datumOf tupleD dflt) (fun _i0 => naReadout tupleD dflt), ?_⟩
  intro e i0 fin hmem hReads hEq
  refine ⟨?_, ?_⟩
  · -- sat half (tree-consistency of the reconstructed codeword σ)
    show HonestOuter19.satPred1 () _
    exact HonestOuter19.leafEvalTable1_treeConsistent _
  · -- proj half: proj(reconstruct, label) = CBoutAt i0 = innerMsgToOuterTargetOf dflt
    show (concreteInput.outer.instanceOf
        (honestGeom.outerTuple concreteInput tupleD)).evalGraph.graph.proj _
        (@sigmaReconstructCAoutOf concreteInput honestGeom tupleD
          (ZMod 29) (ZMod 29) (inferInstance : Field (ZMod 29))
          (inferInstance : AddCommGroup (ZMod 29)) zmod29SelfModule
          (datumOf tupleD dflt) (fun _i0 => naReadout tupleD dflt) i0 _) _ = _
    rw [show section18InnerMsgAt concreteInput honestGeom tupleD dflt CB
          (δ := section18InnerThreshold' concreteInput δ)
          ((concreteInput.outer.instanceOf
            (honestGeom.outerTuple concreteInput tupleD)).evalGraph.graph.right e.1) i0 = dflt
        from rfl] at *
    show HonestOuter19.projAtLabel
        (@SigmaReconstructionDatum.reconstruct concreteInput honestGeom tupleD
          (ZMod 29) (ZMod 29) (inferInstance : Field (ZMod 29))
          (inferInstance : AddCommGroup (ZMod 29)) zmod29SelfModule
          (datumOf tupleD dflt) _ (naReadout tupleD dflt _)) ()
      = HonestGeom.innerMsgToOuterTargetOf dflt
    rw [reconstruct_naReadout tupleD dflt, projAtLabel_cwSigma dflt]

/-- The target-assignment list is nonempty on the admissible interval. -/
theorem honest_targetOuterListLen_pos
    {δ : ℝ} (hδ : (section18ComposedQuality concreteInput).deltaMin ≤ δ) (hδ1 : δ < 1) :
    0 < section18TargetOuterListLen concreteInput δ := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (section18ComposedQuality concreteInput).deltaMin_pos hδ
  unfold section18TargetOuterListLen
  apply Nat.ceil_pos.mpr
  apply mul_pos
  · have hsq0 : 0 < δ ^ (2 : ℕ) := pow_pos hδ0 2
    have hsq1 : δ ^ (2 : ℕ) < 1 := by
      have : δ ^ (2 : ℕ) ≤ δ := by
        calc δ ^ (2 : ℕ) = δ * δ := by ring
          _ ≤ 1 * δ := by nlinarith [hδ0, hδ1]
          _ = δ := one_mul δ
      linarith
    have harg : 0 < (1 / δ) * concreteInput.inner.quality.listMax.bound (δ ^ (2 : ℕ)) :=
      mul_pos (one_div_pos.mpr hδ0)
        (concreteInput.inner.quality.listMax.positive _ hsq0 hsq1)
    exact_mod_cast Nat.ceil_pos.mpr harg
  · have hin'0 : 0 < section18InnerThreshold' concreteInput δ :=
      section18InnerThreshold'_pos concreteInput hδ0
    positivity

/-- Two-index target-outer discharge.  The unexplained event is empty in the
toy model, and the reconstructed assignment is independent of the new target index. -/
theorem honest_outerTargetSatWithUnexplained
    (CB : (section18ComposedGraph concreteInput honestGeom tupleD).B →
      concreteInput.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality concreteInput).deltaMin ≤ δ) (hδ1 : δ < 1) :
    Section18OuterTargetSatWithUnexplained concreteInput honestGeom tupleD CB hδ hδ1
      (δin := section18InnerThreshold' concreteInput δ) := by
  intro CA dflt
  refine ⟨@sigmaReconstructCAoutOf concreteInput honestGeom tupleD
    (ZMod 29) (ZMod 29) (inferInstance : Field (ZMod 29))
    (inferInstance : AddCommGroup (ZMod 29)) zmod29SelfModule
    (datumOf tupleD dflt) (fun _j0 => naReadout tupleD dflt), fun _ => False, ?_, ?_⟩
  · have hfalse :
        @Probability.eventProb (section18ComposedGraph concreteInput honestGeom tupleD).Edge
            (section18ComposedGraph concreteInput honestGeom tupleD).fintypeEdge
            (fun _ => False) = 0 :=
      Probability.eventProb_false
    calc
      @Probability.eventProb (section18ComposedGraph concreteInput honestGeom tupleD).Edge
          (section18ComposedGraph concreteInput honestGeom tupleD).fintypeEdge
          (fun _ => False)
          ≤ 0 := le_of_eq hfalse
      _ ≤ δ := le_of_lt
        (lt_of_lt_of_le (section18ComposedQuality concreteInput).deltaMin_pos hδ)
  · intro e i0 fin _hSatComposed hmem hReads hEq _hInnerSat _hExplained
    refine ⟨0, List.mem_range.mpr (honest_targetOuterListLen_pos hδ hδ1), ?_⟩
    refine ⟨?_, ?_⟩
    · show HonestOuter19.satPred1 () _
      exact HonestOuter19.leafEvalTable1_treeConsistent _
    · show (concreteInput.outer.instanceOf
          (honestGeom.outerTuple concreteInput tupleD)).evalGraph.graph.proj _
          (@sigmaReconstructCAoutOf concreteInput honestGeom tupleD
            (ZMod 29) (ZMod 29) (inferInstance : Field (ZMod 29))
            (inferInstance : AddCommGroup (ZMod 29)) zmod29SelfModule
            (datumOf tupleD dflt) (fun _j0 => naReadout tupleD dflt) 0 _) _ = _
      rw [show section18InnerMsgAt concreteInput honestGeom tupleD dflt CB
            (δ := section18InnerThreshold' concreteInput δ)
            ((concreteInput.outer.instanceOf
              (honestGeom.outerTuple concreteInput tupleD)).evalGraph.graph.right e.1) i0 = dflt
          from rfl] at *
      show HonestOuter19.projAtLabel
          (@SigmaReconstructionDatum.reconstruct concreteInput honestGeom tupleD
            (ZMod 29) (ZMod 29) (inferInstance : Field (ZMod 29))
            (inferInstance : AddCommGroup (ZMod 29)) zmod29SelfModule
            (datumOf tupleD dflt) _ (naReadout tupleD dflt _)) ()
        = HonestGeom.innerMsgToOuterTargetOf dflt
      rw [reconstruct_naReadout tupleD dflt, projAtLabel_cwSigma dflt]


end

/-- The §9 input `Section18Section9` for the §18 composition at a fixed `tupleD`. -/
theorem honestSection9
    (tupleD : Fin concreteInput.outer.tupleCount → Fin concreteInput.outer.tupleArity →
      honestGeom.composedDomain.Point) :
    Section18Section9 concreteInput honestGeom tupleD where
  readBridge := fun CB CA => honest_readBridge tupleD CB CA
  -- Proved by the §17 σ-reconstruction via `honest_outerTargetSatWithUnexplained` (the same
  -- construction as `honest_outerTargetSat'`, with an empty unexplained event).  The
  -- read-forcing comes from the explained-edge hypothesis and the §17 path prover
  -- (`pathConsistent_value`), not from a list-decoding argument.  The reconstructed leaf value
  -- is the §17 path readout (Lagrange interpolation, `interp_recovers`), which is not vacuous
  -- on the depth-1 tree.
  outerTargetSat := fun CB => honest_outerTargetSatWithUnexplained tupleD CB

/-- **The §18 composition applied to the concrete input, geometry and §9 data.**  Plugs
`honestGeom` and `honestSection9` into `lemma181_rmRight_hadamardLeft_composition_of_section9`,
yielding a concrete `Section18CompositionOutput`.  The outer/inner list-decoding fields hold only
by the toy-regime argument above; `outerTargetSat` is proved via
`honest_outerTargetSatWithUnexplained`. -/
theorem honestCompositionOutput :
    Nonempty (Section18CompositionOutput concreteInput
      (lemma181ExplicitExponent concreteInput.toLemma181Input)) :=
  lemma181_rmRight_hadamardLeft_composition_of_section9 concreteInput honestGeom honestSection9

end

end
end PCP.MRTwoQuery
