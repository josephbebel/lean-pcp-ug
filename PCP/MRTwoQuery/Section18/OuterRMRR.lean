import Probability.Events.FiniteField
import PCP.MRTwoQuery.Section18
import PCP.MRTwoQuery.Section15.FnAlphabet

/-!
# A concrete outer `RMRRConstructionAlgorithm`

A small concrete Reed–Muller right-reader (RM-RR) construction, `concreteOuterRMRR`, over
`𝔽 = ZMod 2` in dimension `1`, whose four reader laws of Definition 7.5 of Moshkovitz–Raz
(satisfaction, projection, the codeword-evaluation table and tuple evaluation) hold by `rfl` /
`Iff.rfl`.

It models the outer RM-RR of §9.1 and §18.  Its `listDecoding` field holds only because
the parameters make the `O(δ)` bound larger than one; in the paper that guarantee is
Lemma 9.1, which rests on the RM-LR low-degree-test construction (Lemma 8.2 / Theorem 18)
after the transformations of §8 and §9.
-/

namespace PCP.MRTwoQuery
section

noncomputable section


open RegularTreeShape

namespace ConcreteOuterRMRR

/-! ## The concrete target Reed-Muller domain `𝒟̃` (Definition 7.5).

We take `𝔽 = ZMod 2`, dimension `w = 1`, value space `𝔽`, all functions decoded.
This is the simplest concrete `ReedMullerDomainProfile`-compatible `FunctionDomain`;
the reader laws are graph-independent, so this choice suffices for establishing them. -/

/-- The concrete target domain `𝒟̃ = ⟨𝔽^1, 𝔽, dec, dec⟩` over `𝔽 = ZMod 2`. -/
def targetDom : FunctionDomain where
  Point := Fin 1 → ZMod 2
  Value := ZMod 2
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := Set.univ
  decoded := Set.univ
  encoded_subset_decoded := fun _ _ => trivial

/-- The concrete source domain `𝒟 = ⟨𝔽^1, 𝔽, dec, dec⟩` (same shape). -/
def sourceDom : FunctionDomain where
  Point := Fin 1 → ZMod 2
  Value := ZMod 2
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := Set.univ
  decoded := Set.univ
  encoded_subset_decoded := fun _ _ => trivial

/-! ## The function-space left alphabet `Σ_A,dec = {f | Ω → 𝒟̃_dec}` (Definition 7.5). -/

/-- The reader leaf set `Ω_out`.  We take `Ω = Unit` (a single leaf). -/
abbrev Omega : Type := Unit

/-- The function-space left alphabet `Σ_A = ⟨Ω, 𝒟̃_dec, enc, dec⟩` (Definition 7.5),
built via the general `FunctionDomain.functionSpace` pointwise construction. -/
def sigmaADom : FunctionDomain := FunctionDomain.functionSpace Omega targetDom

/-- **Def 7.5(3) projection at a label** `σ ↦ σ(ξ)`: the
restriction of a function-space assignment `σ : Ω → 𝒟̃_dec` to a single label
`ξ`, landing in `𝒟̃_dec = targetDom.Decoded`. -/
def projAtLabel (σ : sigmaADom.Decoded) (ξ : Omega) : targetDom.Decoded :=
  ⟨fun p => σ.1 (ξ, p), σ.2 ξ⟩

/-! ## The fixed satisfiability tree `T_a` (Definition 7.5, §18) and codeword table. -/

/-- The fixed depth-0 satisfiability tree (a single leaf, no branches): the
minimal `RegularTreeShape`.  Reader law `sat_treeSat_iff` is graph/shape-independent. -/
def fixedShape : RegularTreeShape where
  depth := 0
  Branch := fun h => h.elim0
  branchFintype := fun h => h.elim0
  branchNonempty := fun h => h.elim0

/-- The unique leaf of the depth-0 tree corresponds to `Unit = Ω`. -/
def leafEquivOmega : fixedShape.Leaf ≃ Omega where
  toFun := fun _ => ()
  invFun := fun _ => fun j => j.elim0
  left_inv := fun _ => by funext j; exact j.elim0
  right_inv := fun _ => rfl

/-- **Def 7.5(1) codeword-evaluation table** `leafEval σ ξ h = Q_ξ(P_{a,ξ}(h))`
(Definition 7.5, Proposition 18.4): the value, at the depth-`h` ancestor point, of the RM
codeword of `σ(ξ)`.  Here `σ(ξ) ∈ 𝒟̃_dec` is itself an evaluation table (a function
`𝔽^1 → 𝔽`); the codeword readout is its value at the ancestor point.  Since the
tree has depth 0 there is no `h`, but we keep the general shape. -/
def leafEvalTable (_σ : sigmaADom.Decoded)
    (_ξ : fixedShape.Leaf) (h : Fin fixedShape.depth) : targetDom.Value :=
  h.elim0

/-- **Def 7.5(1) satisfaction predicate** `sat(a,σ) ↔ tree-consistent`:
the abstract reader's `sat` is tree-consistency of the codeword table.
Independent of the single left vertex `a`. -/
def satPred (_a : Unit) (σ : sigmaADom.Decoded) : Prop :=
  TreeConsistent fixedShape (leafEvalTable σ)

/-! ## The minimal concrete graph: `A = B = Edge = Unit`, `Ω_graph = Unit`. -/

/-- The minimal composable constraint graph (Def 6.5) carrying the Def-7.5(1)/(3)
`sat`/`proj` shape.  `A = B = Edge = Ω = Unit`; `proj a σ ξ := σ ξ` (Def 7.5(3))
and `sat a σ := TreeConsistent` (Def 7.5(1)). -/
def gph : ComposableConstraintGraph sigmaADom targetDom where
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
  sat := satPred
  label := fun _ => ()
  proj := fun _a σ ξ => projAtLabel σ ξ

/-! ## The right-evaluator structure (Def 6.5, right form). -/

/-- The tuple arity `k = 1`. -/
abbrev tupArity : ℕ := 1
/-- The tuple count `N = 1`. -/
abbrev tupCount : ℕ := 1

/-- The right tuple-evaluation map `eval b σ_b j = σ_b(p_j)` (Def 7.5(4)).
With `B = Unit` and `tupleIndex = const 0`, the queried point `p_j` of right vertex `b`
is the outer tuple point `tuple 0 j`, so `eval b σ j = σ_b.1 (tuple 0 j)`.  This makes the
tuple-evaluation read `σ_b` exactly at the points `⟨p_1,…,p_k⟩` of Def 7.5(4). -/
def evalMapOf (tuple : Fin tupCount → Fin tupArity → sourceDom.Point)
    (_b : Unit) (σ : targetDom.Decoded) (j : Fin tupArity) : sourceDom.Value :=
  σ.1 (tuple 0 j)

/-- The right-evaluator graph (Def 6.5, right form): the minimal graph `gph` with the
tuple-evaluation map.  `B = Unit`, every right vertex carries tuple index `0` and has
right degree `1`.  Parameterized by `tuple` so the tuple-evaluation map reads the
correct queried points. -/
def evGraphOf (tuple : Fin tupCount → Fin tupArity → sourceDom.Point) :
    RightComposableEvaluationGraph sourceDom sigmaADom targetDom tupArity tupCount tuple where
  graph := gph
  tupleIndex := fun _ => 0
  eval := evalMapOf tuple
  evaluatorDegree := 1
  tupleMultiplicity := 1
  tupleMultiplicity_pos := Nat.one_pos
  evaluatorDegree_eq := by
    intro b
    -- rightDegreeAt b = card {e // right e = b}; right = const (), so all of Unit.
    show Fintype.card {e : gph.Edge // gph.right e = b} = 1
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(), rfl⟩, fun y => Subtype.ext ?_⟩
    obtain ⟨v, hv⟩ := y
    exact Unit.ext v ()
  tupleIndex_regular := by
    intro i
    -- card {b : Unit // 0 = i} ; i : Fin 1 so i = 0, set is all of Unit, card 1.
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(), rfl⟩, fun y => Subtype.ext ?_⟩
    obtain ⟨v, hv⟩ := y
    exact Unit.ext v ()

/-! ## The Reed-Muller numeric profiles (Definition 7.5). -/

/-- The source RM profile `𝒟`: field `|𝔽| = 2`, dimension `1`, degrees `1 ≤ 1 < 2`. -/
def srcProfile : ReedMullerDomainProfile where
  fieldCard := 2
  dimension := 1
  encodingDegree := 1
  decodingDegree := 1
  one_lt_fieldCard := by norm_num
  encodingDegree_pos := by norm_num
  encodingDegree_le_decodingDegree := le_refl _
  decodingDegree_lt_fieldCard := by norm_num

/-- The target RM profile `𝒟̃`: same shape. -/
def tgtProfile : ReedMullerDomainProfile where
  fieldCard := 2
  dimension := 1
  encodingDegree := 1
  decodingDegree := 1
  one_lt_fieldCard := by norm_num
  encodingDegree_pos := by norm_num
  encodingDegree_le_decodingDegree := le_refl _
  decodingDegree_lt_fieldCard := by norm_num

/-! ## The quality profile `(δ_min, l_max)`. -/

/-- The list-decoding soundness constant `O(1) = 10⁶` of the shape `c·δ` in Definition 6.5
(Lemma 9.1).  It equals `PCP.MRLowDegree.mrTheorem21ErrorConstant`, restated here so that this
module does not import `PCP.MRLowDegree.Theorem21.Surface`. -/
noncomputable def honestSoundnessConst : ℝ := 1000000

theorem honestSoundnessConst_pos : 0 < honestSoundnessConst := by norm_num [honestSoundnessConst]

/-- For `δ ≥ deltaMin = 1/2` the stored soundness constant makes
`10^6 * δ ≥ 1`, so any probability is bounded by the right side.  This inequality is
specific to the model; it is not Lemma 9.1 or Lemma 8.2. -/
theorem one_le_honestSoundnessConst_mul {δ : ℝ} (hδ : (1 : ℝ) / 2 ≤ δ) :
    (1 : ℝ) ≤ honestSoundnessConst * δ := by
  unfold honestSoundnessConst
  nlinarith [hδ]

/-- The outer RM-RR list bound `l_max(δ) = 2/δ^15` of Lemma 9.1, the value required by
`Lemma91OuterRMRRConstructionOutput.listMax_eq`. -/
def lMaxProfile : ListBoundProfile where
  bound := fun δ => 2 / δ ^ (15 : ℕ)
  positive := fun δ hδ _ => by positivity
  decreasing := fun {δ₁ δ₂} h1 h12 _ => by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr

/-- The concrete quality `(δ_min = 1/2, l_max = 2/δ^15)`. -/
def quality : LDRCQuality where
  deltaMin := 1 / 2
  listMax := lMaxProfile
  deltaMin_pos := by norm_num
  deltaMin_lt_one := by norm_num

/-- The concrete structural parameters (all positive, depth = 0 matching `fixedShape`). -/
def params : RMReaderStructuralParameters where
  size := 3
  block := 1
  degLeft := 1
  degRight := 1
  depth := 0
  size_pos := by norm_num
  degLeft_pos := by norm_num
  degRight_pos := by norm_num

/-! ## The concrete `RightReaderLDRC` (one per tuple — here tuple-independent). -/

/-- **The concrete right-reader LDRC** for the single tuple.  `encoding` is the
completeness direction; `listDecoding` holds only because of the constant bound in this
model, not by the outer RM-RR construction of Lemma 9.1. -/
def reader (tuple : Fin tupCount → Fin tupArity → sourceDom.Point) :
    RightReaderLDRC sourceDom targetDom tupArity tupCount tuple where
  SigmaA := sigmaADom
  evalGraph := evGraphOf tuple
  quality := quality
  -- The `O(1)·δ` soundness constant of Definition 6.5 (`= mrTheorem21ErrorConstant`,
  -- Lemma 9.1).
  soundnessConstant := honestSoundnessConst
  soundnessConstant_pos := honestSoundnessConst_pos
  encoding := by
    intro f
    -- The codeword `g = f.1`; the left assignment is the constant
    -- function-space message `(ξ, p) ↦ g p`, the right is `g`.
    refine ⟨fun a => (⟨fun pr => f.1 pr.2, fun w => trivial⟩ : sigmaADom.Encoded),
            fun b => (⟨f.1, trivial⟩ : targetDom.Encoded), ?_⟩
    intro e
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- sat: TreeConsistent over the depth-0 tree is trivially satisfiable
      -- (depth 0 ⟹ `∀ h : Fin 0` is vacuous; any node assignment works).
      exact ⟨fun _ => (0 : ZMod 2), fun ξ h => h.elim0⟩
    · -- proj a σ ξ = σ ξ = CB(right e): both restrict to `g`.
      show projAtLabel _ _ = _
      rfl
    · -- EdgeReads: eval b (CB b) j = f.1 (tuple (tupleIndex b) j).
      intro j
      rfl
  listDecoding := by
    -- Holds only in this model: for this single-edge graph the stored
    -- soundness constant makes `eventProb ≤ 1 ≤ 10^6 * δ` throughout the
    -- admissible interval.  This is not Lemma 9.1 or Lemma 8.2.
    intro CB δ hδ _hδ1
    have hδ' : (1 : ℝ) / 2 ≤ δ := hδ
    have hδ0 : (0 : ℝ) < δ := lt_of_lt_of_le (by norm_num) hδ'
    refine ⟨[], ?_, ?_⟩
    · show ((([] : List sourceDom.Decoded).length : ℝ)) ≤ lMaxProfile.bound δ
      simp only [List.length_nil, Nat.cast_zero]
      show (0 : ℝ) ≤ 2 / δ ^ (15 : ℕ)
      positivity
    · intro CA
      exact le_trans (Probability.eventProb_le_one _)
        (one_le_honestSoundnessConst_mul hδ')

/-- **The concrete `RMRRConstructionAlgorithm`** `concreteOuterRMRR`.  The
reader-law and completeness fields have structural proofs; the `listDecoding` field is a
probability bound specific to the model and is not the paper's low-degree-test
argument. -/
def concreteOuterRMRR : RMRRConstructionAlgorithm where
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
      -- so the tuple-eval points are `tuple 0 j` and the law is `rfl` (same source/target dom).
      targetEvalValueEquiv := fun _ => Equiv.refl _
      targetEvalPoints := fun tuple _b j => tuple 0 j
      eval_targetEvalPoints := fun _tuple _b _σ _j => rfl }
  -- Def-7.5 B-vertex coherence: `targetDom.Point = Fin 1 → ZMod 2` has card `2 = 2^1`,
  -- matching `tgtProfile` (fieldCard 2, dimension 1).
  targetDomain_card_coherent := by
    show Fintype.card (Fin 1 → ZMod 2) = 2 ^ 1
    simp
  output_quality_eq := fun _ => rfl
  output_size_le := by
    intro tuple
    -- graphSize = |A|+|B|+|E| = 1+1+1 = 3 = params.size.
    show (Fintype.card Unit + Fintype.card Unit + Fintype.card Unit) ≤ 3
    simp
  output_leftDegree_eq := by
    intro tuple a
    -- leftDegreeAt a = card {e // left e = a} = 1 = params.degLeft.
    -- `show`-ing the goal directly as `Fintype.card {e : gph.Edge //
    -- gph.left e = a} = 1` does not type-check (the fresh `Fintype`/`DecidablePred`
    -- instances built from `gph`'s own fields are not *definitionally* the same term as
    -- the instance in the field's statement through the
    -- `reader`/`evGraphOf`/`gph` unfolding chain, so the two sides fail the `show`
    -- tactic's defeq check even though they are propositionally equal).  Instead,
    -- `unfold` the degree definition in place (this preserves whichever `Fintype`
    -- instance the original statement already carries) and finish by `rw`, which
    -- unifies `Fintype.card_eq_one_iff`'s instance metavariable against that
    -- already-resolved instance rather than resynthesizing it.
    unfold ComposableConstraintGraph.leftDegreeAt
    rw [show params.degLeft = 1 from rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨(), rfl⟩, fun y => Subtype.ext ?_⟩
    obtain ⟨v, hv⟩ := y
    exact Unit.ext v ()
  output_rightDegree_eq := by
    intro tuple b
    -- Same instance workaround as `output_leftDegree_eq`.
    unfold ComposableConstraintGraph.rightDegreeAt
    rw [show params.degRight = 1 from rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨(), rfl⟩, fun y => Subtype.ext ?_⟩
    obtain ⟨v, hv⟩ := y
    exact Unit.ext v ()
  output_soundnessConstant_le := fun _ => le_refl honestSoundnessConst

/-! ## The concrete `RMRRTreeReaderData` with the four Def-7.5 reader laws. -/

/-- **The concrete `RMRRTreeReaderData concreteOuterRMRR`** carrying the §15 geometry
view of the outer reader, with the four reader laws of Definition 7.5
proved by `rfl` / `Iff.rfl`.  The two non-trivial fields `treeShape`/`pointSpec` are free
abstract data (the §17 outer tree `T_a` and ancestor point-spec `P_{a,ξ}`);
every reader law holds independently of them. -/
noncomputable def concreteTreeReader : RMRRTreeReaderData concreteOuterRMRR where
  Omega := Omega
  omegaFintype := inferInstance
  omegaDecEq := inferInstance
  omega_card_le_degLeft := by rfl
  readerOmega := fun _tuple _ω => ()
  readerOmega_injective := by
    intro _tuple a b _h
    cases a
    cases b
    rfl
  outEdges := fun tuple a =>
    (Fintype.equivFinOfCardEq
      (concreteOuterRMRR.output_leftDegree_eq tuple a)).symm
  outLabelMultiplicity := 1
  outLabelFiber_card := by
    intro tuple a xi
    -- `cases xi`/`cases a` here would force Lean to
    -- rebuild the goal's dependent `Fintype` instance from scratch via the case motive,
    -- which does not resolve through the `reader`/`evGraphOf`/`gph` projection chain
    -- (the same underlying issue as `output_leftDegree_eq`/`output_rightDegree_eq`).
    -- Avoiding `cases` altogether keeps the already-resolved instance intact; `xi`/`a`'s
    -- `Unit`-like types still let `rfl`/`Subtype.ext`/`cases e.1.1` below go through by
    -- structure eta, without needing to eliminate `xi`/`a` themselves.
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨(), rfl⟩, rfl⟩, fun e => ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    cases e.1.1
    rfl
  outLabelMultiplicity_pos := Nat.one_pos
  -- The §17 satisfiability tree `T_a`: the fixed depth-0 tree (Definition 7.5, §18).
  treeShape := fun _tuple _a => fixedShape
  -- The unique reader leaf is the unique depth-0 tree leaf.
  omegaToLeaf := fun _tuple _a ξ => leafEquivOmega.symm ξ
  -- `omegaToLeaf = leafEquivOmega.symm` is the inverse of an equivalence, hence injective.
  omegaToLeaf_injective := fun _tuple _a => leafEquivOmega.symm.injective
  -- Every tree has the constant outer depth `depth_out = 0`.
  treeShape_depth_eq := fun _tuple _a => rfl
  -- The ancestor point-spec `P_{a,ξ}(h)` (§18); `Fin 0` empty ⟹ no `h`.
  pointSpec := fun _tuple _a _leaf h => by
    have hdepth : concreteOuterRMRR.params.depth = 0 := rfl
    rw [hdepth] at h
    exact h.elim0
  valueEquiv := Equiv.refl _
  -- The k target-domain vertex-queried eval points (Def. 7.5(4)).
  targetEvalPoints := fun tuple _b j =>
    (show targetDom.Point from
      tuple ((concreteOuterRMRR.instanceOf tuple).evalGraph.tupleIndex _b) j)
  eval_targetEvalPoints := fun _tuple _b _σ _j => rfl
  -- **Def 7.5(1) codeword-evaluation table** `Q_ξ(P_{a,ξ}(h))`.
  leafEvalOf := fun _tuple _a σ ξ h =>
    leafEvalTable (show sigmaADom.Decoded from σ) (show fixedShape.Leaf from ξ)
      (show Fin fixedShape.depth from h)
  -- **Def 7.5(1) Satisfaction**: `sat(a,σ) ↔ TreeConsistent (leafEvalOf)`.
  -- `Iff.rfl`: the graph's `sat` is `satPred = TreeConsistent fixedShape (leafEvalTable σ)`.
  sat_treeSat_iff := by
    intro _tuple a σ
    change satPred (show Unit from a) (show sigmaADom.Decoded from σ) ↔
      TreeConsistent fixedShape (leafEvalTable (show sigmaADom.Decoded from σ))
    exact Iff.rfl
  -- **Def 7.5(3) leaf-evaluation map** `leafProj σ ξ = σ(ξ)`.
  leafProj := fun _tuple _a σ ξ =>
    projAtLabel (show sigmaADom.Decoded from σ) (show Omega from ξ)
  -- **Def 7.5(3) Projection**: `proj a σ ξ = σ ξ = leafProj σ ξ`.
  -- `rfl`: the graph's `proj` is `fun a σ ξ => projAtLabel σ ξ`.
  proj_eq_leaf := by
    intro _tuple a σ ξ
    change gph.proj (show Unit from a) (show sigmaADom.Decoded from σ) (show Unit from ξ) =
      projAtLabel (show sigmaADom.Decoded from σ) (show Omega from ξ)
    rfl

/-! ## The reader laws as standalone theorems

These are stated over the concrete graph `gph` / `evGraphOf` (the graph data of
`concreteOuterRMRR` is definitionally `gph`), so they do not depend on the `listDecoding`
proof. -/

/-- **Def 7.5(1) reader law**: the outer reader's `sat(a,σ)` is
tree-consistency of the codeword-evaluation table.  By `Iff.rfl`.  Stated over the
graph `gph` (= `concreteOuterRMRR.instanceOf`'s graph by `rfl`). -/
theorem sat_treeSat_iff_law
    (a : gph.A) (σ : sigmaADom.Decoded) :
    gph.sat a σ ↔ TreeConsistent fixedShape (leafEvalTable σ) :=
  Iff.rfl

/-- **Def 7.5(3) reader law**: the outer reader's `proj(a,σ,ξ) = σ(ξ)`.
By `rfl`.  Stated over the graph `gph`. -/
theorem proj_eq_leaf_law
    (a : gph.A) (σ : sigmaADom.Decoded) (ξ : gph.Omega) :
    gph.proj a σ ξ = projAtLabel σ ξ :=
  rfl

/-- **The graph of `concreteOuterRMRR.instanceOf tuple` is `gph`** (`rfl`):
this is why the reader laws, stated over `gph`, transport to the abstract reader without
touching the `listDecoding` proof. -/
theorem instanceOf_graph_eq
    (tuple : Fin concreteOuterRMRR.tupleCount → Fin concreteOuterRMRR.tupleArity →
      concreteOuterRMRR.sourceDomain.Point) :
    (concreteOuterRMRR.instanceOf tuple).evalGraph.graph = gph :=
  rfl

end ConcreteOuterRMRR

end

end
end PCP.MRTwoQuery
