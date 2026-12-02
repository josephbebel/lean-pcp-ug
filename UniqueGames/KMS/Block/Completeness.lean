import UniqueGames.DKKMS.Completeness.Counting
import UniqueGames.KMS.Block.Assignment
import UniqueGames.KMS.Block.Game

/-!
# Khot–Minzer–Safra completeness: the global assignment on satisfied blocks

The completeness construction of Khot–Minzer–Safra assigns every block whose equation tuple
is satisfied by one global variable assignment `x`. Each assigned block vertex gets the
singleton containing the restriction of the same global linear functional. This file defines
that assignment at the block level (`satisfyingGlobalBlockSupport`, `satisfyingBlockColors`),
checks the three edge clauses of the paper directly, and packages the clauses as the predicate
`IsGlobalBlockListAssignment` (`satisfyingGlobalBlockListAssignment`).
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open scoped BigOperators


open DKKMS
open DKKMS.ThreeLin

open Classical Boolean Grassmann

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
variable {k : ℕ}

/-! ## The concrete supported assignment -/

/-- The paper's completeness support: all block vertices over tuples whose
equations are satisfied by `x`. -/
def satisfyingGlobalBlockSupport
    {inst : ThreeLin ι E} (ell k : ℕ) (x : Space ι) :
    Finset (GlobalBlockVertex inst ell k) :=
  (Finset.univ.filter (fun U : LegitTuple inst k =>
    U.1 ∈ satTuples inst x k)).sigma
    (fun _U => (Finset.univ : Finset (BlockVertex inst ell k _U.1)))

omit [Module.Finite F2 (Space ι)] in
theorem mem_satisfyingGlobalBlockSupport_iff
    {inst : ThreeLin ι E} {ell k : ℕ} {x : Space ι}
    {U : LegitTuple inst k} {v : BlockVertex inst ell k U.1} :
    (⟨U, v⟩ : GlobalBlockVertex inst ell k) ∈
        satisfyingGlobalBlockSupport ell k x ↔
      U.1 ∈ satTuples inst x k := by
  simp [satisfyingGlobalBlockSupport]

theorem satisfyingGlobalBlockSupport_card
    {inst : ThreeLin ι E} {ell k : ℕ} {x : Space ι} :
    (satisfyingGlobalBlockSupport (inst := inst) ell k x).card =
      (satTuples inst x k).card * Grassmann.grCard (2 * k) ell := by
  rw [satisfyingGlobalBlockSupport, Finset.card_sigma]
  simp only [Finset.card_univ]
  have hcard : ∀ U : LegitTuple inst k,
      Fintype.card (BlockVertex inst ell k U.1) = Grassmann.grCard (2 * k) ell :=
    fun U => blockVertex_card_eq_grCard U
  have hsum :
      Finset.sum
          ((Finset.univ : Finset (LegitTuple inst k)).filter
            (fun U => U.1 ∈ satTuples inst x k))
          (fun U => Fintype.card (BlockVertex inst ell k U.1)) =
        ((Finset.univ : Finset (LegitTuple inst k)).filter
          (fun U => U.1 ∈ satTuples inst x k)).card *
          Grassmann.grCard (2 * k) ell := by
    calc
      Finset.sum
          ((Finset.univ : Finset (LegitTuple inst k)).filter
            (fun U => U.1 ∈ satTuples inst x k))
          (fun U => Fintype.card (BlockVertex inst ell k U.1)) =
          Finset.sum
            ((Finset.univ : Finset (LegitTuple inst k)).filter
              (fun U => U.1 ∈ satTuples inst x k))
            (fun _U => Grassmann.grCard (2 * k) ell) := by
        apply Finset.sum_congr rfl
        intro U hU
        exact hcard U
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        norm_num
  rw [hsum]
  have hfilter :
      ((Finset.univ : Finset (LegitTuple inst k)).filter
          (fun U => U.1 ∈ satTuples inst x k)).card =
        (satTuples inst x k).card := by
    apply Finset.card_bij
      (fun U _ => U.1) ?_ ?_ ?_
    · intro U hU
      exact (Finset.mem_filter.1 hU).2
    · intro U hU V hV hUV
      exact Subtype.ext hUV
    · intro U hU
      have hlegit : U ∈ legitTuples inst k :=
        (mem_satTuples.1 hU).1
      refine ⟨⟨U, hlegit⟩, ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩
  rw [hfilter]

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The global functional respects a satisfied tuple's side condition. -/
theorem blockGlobalRespects_of_satTuple
    {inst : ThreeLin ι E} {k : ℕ} {x : Space ι} {U : Finset E}
    (hU : U ∈ satTuples inst x k) :
    blockGlobalRespects (inst := inst) U (dotFun x) := by
  have hlegit : inst.Legit U :=
    legit_of_mem_legitTuples (mem_satTuples.1 hU).1
  have hsat : ∀ e ∈ U, inst.Satisfies x e := (mem_satTuples.1 hU).2
  unfold blockGlobalRespects
  change resLE (le_top : (inst.sideCondition U).H ≤
      (⊤ : Submodule F2 (Space ι)))
      (globalRes (dotFun x) (⊤ : Submodule F2 (Space ι))) =
    inst.eqFun U
  rw [resLE_globalRes]
  exact globalRes_eq_eqFun inst hlegit (fun e he => by
    exact hsat e he)

/-- The singleton color assigned to a supported block vertex in the
completeness construction. -/
def satisfyingBlockColor
    {inst : ThreeLin ι E} {ell k : ℕ} (x : Space ι)
    {U : Finset E} (hU : U ∈ satTuples inst x k)
    (v : BlockVertex inst ell k U) : BlockColor inst ell k U v := by
  have hside :
      (inst.sideCondition U).Respects (blockVertex_side_le v)
        (globalRes (dotFun x) v.1) := by
    change resLE (blockVertex_side_le v)
        (globalRes (dotFun x) v.1) = inst.eqFun U
    change resLE (show inst.eqSpace U ≤ v.1 from blockVertex_side_le v)
        (globalRes (dotFun x) v.1) = inst.eqFun U
    rw [resLE_globalRes]
    have hlegit : inst.Legit U :=
      legit_of_mem_legitTuples (mem_satTuples.1 hU).1
    exact globalRes_eq_eqFun inst hlegit (fun e he =>
      (mem_satTuples.1 hU).2 e he)
  exact ⟨globalRes (dotFun x) v.1, hside⟩


omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The concrete global restriction is transported by the explicit folded
1-to-1 correspondence. -/
theorem aVertex_blockColorEquiv_globalRes
    {inst : ThreeLin ι E} {ell k : ℕ} (hthin : inst.PairwiseThin)
    {a b : AVertex inst k ell} (hrel : FoldRel a b) (x : Space ι)
    (hUa : a.U ∈ satTuples inst x k)
    (hUb : b.U ∈ satTuples inst x k) :
    aVertex_blockColorEquiv hthin a b hrel
        (satisfyingBlockColor x hUa (aVertexBlockVertex a)) =
      satisfyingBlockColor x hUb (aVertexBlockVertex b) := by
  classical
  let f : BlockColor inst ell k a.U (aVertexBlockVertex a) :=
    satisfyingBlockColor x hUa (aVertexBlockVertex a)
  let g : BlockColor inst ell k b.U (aVertexBlockVertex b) :=
    satisfyingBlockColor x hUb (aVertexBlockVertex b)
  have hsatA : ∀ e ∈ a.U, inst.Satisfies x e := (mem_satTuples.1 hUa).2
  have hsatB : ∀ e ∈ b.U, inst.Satisfies x e := (mem_satTuples.1 hUb).2
  let hColorA := blockColor_type_eq_of_witness
    (aVertexBlockVertex a) a rfl rfl
  let hColorB := blockColor_type_eq_of_witness
    (aVertexBlockVertex b) b rfl rfl
  let fA : aVertexSideColor a := Equiv.cast hColorA f
  let gB : aVertexSideColor b := Equiv.cast hColorB g
  have hcastA : fA.1 = f.1 := by
    dsimp [fA, hColorA]
    exact blockColor_witness_val_cast (aVertexBlockVertex a) a rfl rfl f
  have hcastB : gB.1 = g.1 := by
    dsimp [gB, hColorB]
    exact blockColor_witness_val_cast (aVertexBlockVertex b) b rfl rfl g
  have hfA : fA.1 = globalRes (dotFun x) a.span := by
    rw [hcastA]
    dsimp [f, satisfyingBlockColor, aVertexBlockVertex]
  have hgB : gB.1 = globalRes (dotFun x) b.span := by
    rw [hcastB]
    dsimp [g, satisfyingBlockColor, aVertexBlockVertex]
  have hfL : (aVertex_sideFunEquiv a).symm fA =
      globalRes (dotFun x) a.L := by
    change resLE (le_sup_left : a.L ≤ a.span) fA.1 = _
    rw [hfA, resLE_globalRes]
  have hgL : (aVertex_sideFunEquiv b).symm gB =
      globalRes (dotFun x) b.L := by
    change resLE (le_sup_left : b.L ≤ b.span) gB.1 = _
    rw [hgB, resLE_globalRes]
  let c : FoldedVertex (inst := inst) hthin k ell := FoldedVertex.mk a
  have hbc : (FoldedVertex.mk b : FoldedVertex (inst := inst) hthin k ell) = c := by
    dsimp [c]
    exact FoldedVertex.mk_eq_mk_iff.2 (FoldRel.symm hrel)
  let ea : LocalFun c.repSpace ≃ LocalFun a.L :=
    Equiv.ofBijective
      (fun σ => FoldedVertex.unfold σ (a := a) (by rfl))
      (FoldedEdge.unfold_bijective (h := (by rfl)))
  let eb : LocalFun c.repSpace ≃ LocalFun b.L :=
    Equiv.ofBijective
      (fun σ => FoldedVertex.unfold σ (a := b) hbc)
      (FoldedEdge.unfold_bijective hbc)
  let σ : LocalFun c.repSpace := ea.symm ((aVertex_sideFunEquiv a).symm fA)
  let σglobal : LocalFun c.repSpace := globalRes (dotFun x) c.repSpace
  have hea : ea σglobal = globalRes (dotFun x) a.L := by
    dsimp [ea, σglobal, c]
    exact DKKMS.ThreeLin.unfold_globalRes (by rfl) hsatA
  have heb : eb σglobal = globalRes (dotFun x) b.L := by
    dsimp [eb, σglobal]
    exact DKKMS.ThreeLin.unfold_globalRes hbc hsatB
  have hσ : σ = σglobal := by
    apply ea.injective
    dsimp [σ]
    calc
      ea (ea.symm ((aVertex_sideFunEquiv a).symm fA)) =
          (aVertex_sideFunEquiv a).symm fA := ea.apply_symm_apply _
      _ = globalRes (dotFun x) a.L := hfL
      _ = ea σglobal := hea.symm
  have hebσ : eb σ = globalRes (dotFun x) b.L := by
    rw [hσ]
    exact heb
  have hsideB :
      aVertex_sideFunEquiv b (globalRes (dotFun x) b.L) = gB := by
    apply Subtype.ext
    change extend b.L_inf (globalRes (dotFun x) b.L) (inst.eqFun b.U) = gB.1
    rw [hgB]
    simpa [unfoldFull, AVertex.span] using
      (unfoldFull_globalRes b.legit b.L_inf hsatB)
  have hsideColor' :
      aVertex_sideColorEquiv hthin a b hrel fA =
        aVertex_sideFunEquiv b (globalRes (dotFun x) b.L) := by
    apply Subtype.ext
    change aVertex_sideFunEquiv b
        (eb (ea.symm ((aVertex_sideFunEquiv a).symm fA))) =
      (aVertex_sideFunEquiv b (globalRes (dotFun x) b.L)).1
    rw [show ea.symm ((aVertex_sideFunEquiv a).symm fA) = σ by rfl,
      hebσ]
  have hsideColor :
      aVertex_sideColorEquiv hthin a b hrel fA = gB :=
    hsideColor'.trans hsideB
  change aVertex_blockColorEquiv hthin a b hrel f = g
  calc
    aVertex_blockColorEquiv hthin a b hrel f =
        Equiv.cast hColorB.symm
          (aVertex_sideColorEquiv hthin a b hrel fA) := by rfl
    _ = Equiv.cast hColorB.symm gB := by rw [hsideColor]
    _ = g := (Equiv.cast hColorB).left_inv g

/-- The total list map for the completeness assignment. It is empty outside
the supported satisfied tuples and a singleton on their block vertices. -/
def satisfyingBlockColors
    {inst : ThreeLin ι E} {ell k : ℕ} (x : Space ι) (U : Finset E)
    (v : BlockVertex inst ell k U) : Finset (BlockColor inst ell k U v) := by
  classical
  by_cases hU : U ∈ satTuples inst x k
  · exact {satisfyingBlockColor x hU v}
  · exact ∅

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The singleton list on a supported block vertex. -/
theorem satisfyingBlockColors_eq_singleton
    {inst : ThreeLin ι E} {ell k : ℕ} {x : Space ι} {U : Finset E}
    (hU : U ∈ satTuples inst x k) (v : BlockVertex inst ell k U) :
    satisfyingBlockColors (k := k) x U v = {satisfyingBlockColor x hU v} := by
  simp [satisfyingBlockColors, hU]

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The singleton global restrictions satisfy the paper's 1-to-1 list clause
whenever both endpoint tuples are supported. -/
theorem satisfyingBlockColors_mem_foldRel_iff
    {inst : ThreeLin ι E} {ell k : ℕ} (hthin : inst.PairwiseThin)
    {x : Space ι} {a b : AVertex inst k ell} (hrel : FoldRel a b)
    (hUa : a.U ∈ satTuples inst x k) (hUb : b.U ∈ satTuples inst x k)
    (f : BlockColor inst ell k a.U (aVertexBlockVertex a)) :
    f ∈ satisfyingBlockColors (k := k) x a.U (aVertexBlockVertex a) ↔
      aVertex_blockColorEquiv hthin a b hrel f ∈
        satisfyingBlockColors (k := k) x b.U (aVertexBlockVertex b) := by
  rw [satisfyingBlockColors_eq_singleton hUa,
    satisfyingBlockColors_eq_singleton hUb]
  constructor
  · intro hf
    have hf_eq : f = satisfyingBlockColor x hUa (aVertexBlockVertex a) :=
      Finset.mem_singleton.mp hf
    rw [hf_eq, aVertex_blockColorEquiv_globalRes hthin hrel x hUa hUb]
    exact Finset.mem_singleton_self _
  · intro hg
    have hg_eq : aVertex_blockColorEquiv hthin a b hrel f =
        satisfyingBlockColor x hUb (aVertexBlockVertex b) :=
      Finset.mem_singleton.mp hg
    have hf_eq : f = satisfyingBlockColor x hUa (aVertexBlockVertex a) := by
      apply (aVertex_blockColorEquiv hthin a b hrel).injective
      rw [aVertex_blockColorEquiv_globalRes hthin hrel x hUa hUb]
      exact hg_eq
    exact Finset.mem_singleton.2 hf_eq

omit [Module.Finite F2 (Space ι)] in
/-- On the satisfying support, the completeness lists satisfy the 1-to-1 clause for every
`FoldRel` pair: `f` lies in the list of `a` exactly when its image under
`aVertex_blockColorEquiv` lies in the list of `b`. -/
theorem satisfyingGlobalBlockColors_oneToOne
    {inst : ThreeLin ι E} {ell k : ℕ} (hthin : inst.PairwiseThin)
    (x : Space ι) {a b : AVertex inst k ell} (hrel : FoldRel a b)
    (ha : aVertexBlockVertex a ∈
      globalBlockFiber
        (satisfyingGlobalBlockSupport (inst := inst) ell k x) a.U)
    (hb : aVertexBlockVertex b ∈
      globalBlockFiber
        (satisfyingGlobalBlockSupport (inst := inst) ell k x) b.U) :
    ∀ f, f ∈ satisfyingBlockColors (k := k) x a.U (aVertexBlockVertex a) ↔
      aVertex_blockColorEquiv hthin a b hrel f ∈
        satisfyingBlockColors (k := k) x b.U (aVertexBlockVertex b) := by
  classical
  by_cases hlegitA : a.U ∈ legitTuples inst k
  · by_cases hlegitB : b.U ∈ legitTuples inst k
    · have hAassigned :
          (⟨⟨a.U, hlegitA⟩, aVertexBlockVertex a⟩ :
            GlobalBlockVertex inst ell k) ∈
            satisfyingGlobalBlockSupport (inst := inst) ell k x :=
        (mem_globalBlockFiber_iff
          (Assigned := satisfyingGlobalBlockSupport (inst := inst) ell k x)
          (U := a.U) (v := aVertexBlockVertex a) hlegitA).1 ha
      have hBassigned :
          (⟨⟨b.U, hlegitB⟩, aVertexBlockVertex b⟩ :
            GlobalBlockVertex inst ell k) ∈
            satisfyingGlobalBlockSupport (inst := inst) ell k x :=
        (mem_globalBlockFiber_iff
          (Assigned := satisfyingGlobalBlockSupport (inst := inst) ell k x)
          (U := b.U) (v := aVertexBlockVertex b) hlegitB).1 hb
      have hUa : a.U ∈ satTuples inst x k :=
        (mem_satisfyingGlobalBlockSupport_iff
          (inst := inst) (ell := ell) (k := k) (x := x)
          (U := ⟨a.U, hlegitA⟩) (v := aVertexBlockVertex a)).1 hAassigned
      have hUb : b.U ∈ satTuples inst x k :=
        (mem_satisfyingGlobalBlockSupport_iff
          (inst := inst) (ell := ell) (k := k) (x := x)
          (U := ⟨b.U, hlegitB⟩) (v := aVertexBlockVertex b)).1 hBassigned
      intro f
      exact satisfyingBlockColors_mem_foldRel_iff hthin hrel hUa hUb f
    · simp [globalBlockFiber, hlegitB] at hb
  · simp [globalBlockFiber, hlegitA] at ha

/-! ## The global assignment predicate -/

/-- The clauses of a global `(j, δ)` block list assignment, with the 1-to-1 clause stated through
`FoldRel` and the 2-to-2 clause at the block level: the assigned vertices have density at least
`δ`; each assigned vertex has a list of exactly `j` colors and every list has at most `j`;
adjacent assigned vertices of one block, `FoldRel` pairs, and `blockTwoToTwo` pairs satisfy the
corresponding agreement clauses. The total bound on list sizes makes `F` usable at unassigned
vertices, where the paper's coloring is understood as empty. -/
def IsGlobalBlockListAssignment
    {inst : ThreeLin ι E} {ell k j : ℕ} (hthin : inst.PairwiseThin)
    (δ : ℝ) (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) : Prop :=
  (δ * (Fintype.card (GlobalBlockVertex inst ell k) : ℝ) ≤
      (Assigned.card : ℝ)) ∧
    (∀ U : LegitTuple inst k, ∀ v : BlockVertex inst ell k U.1,
      (⟨U, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
        (F U.1 v).card = j) ∧
    (∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (F U v).card ≤ j) ∧
    (∀ U : LegitTuple inst k, ∀ v w : BlockVertex inst ell k U.1,
      (⟨U, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
      (⟨U, w⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
      blockAdjacent v w →
        ∃ f ∈ F U.1 v, ∃ g ∈ F U.1 w, blockAgrees f g) ∧
    (∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ globalBlockFiber Assigned a.U →
      aVertexBlockVertex b ∈ globalBlockFiber Assigned b.U →
      ∀ f,
        f ∈ F a.U (aVertexBlockVertex a) ↔
          aVertex_blockColorEquiv hthin a b hrel f ∈
            F b.U (aVertexBlockVertex b)) ∧
    (∀ {a b : AVertex inst k ell},
      aVertexBlockVertex a ∈ globalBlockFiber Assigned a.U →
      aVertexBlockVertex b ∈ globalBlockFiber Assigned b.U →
      blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b) →
        ∃ f ∈ F a.U (aVertexBlockVertex a),
          ∃ g ∈ F b.U (aVertexBlockVertex b), blockTwoToTwoAgrees f g)

/-- From a global block list assignment of density `δ > 0`, a `δ / 2` fraction of the
legitimate tuples are good: on each good tuple the assignment restricts to a side block list
assignment of density `δ / 2`. The 1-to-1 clause and the list-size bound are carried along;
these are the data used by the prover strategies in `UniqueGames.KMS.Soundness.BlockStrategy`. -/
theorem exists_good_globalBlockListAssignment
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : ell ≤ 2 * k) (hδ : 0 < δ)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hAssignment : IsGlobalBlockListAssignment (inst := inst) (j := j)
      hthin δ Assigned F) :
    ∃ Good : Finset (Finset E),
      Good ⊆ legitTuples inst k ∧
      δ / 2 * ((legitTuples inst k).card : ℝ) ≤ (Good.card : ℝ) ∧
      (∀ U ∈ Good,
        IsSideBlockListAssignment U j (δ / 2)
          (globalBlockFiber Assigned U) (F U)) ∧
      (∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
        aVertexBlockVertex a ∈ globalBlockFiber Assigned a.U →
        aVertexBlockVertex b ∈ globalBlockFiber Assigned b.U →
        ∀ f,
          f ∈ F a.U (aVertexBlockVertex a) ↔
            aVertex_blockColorEquiv hthin a b hrel f ∈
              F b.U (aVertexBlockVertex b)) ∧
      (∀ U : Finset E, ∀ v : BlockVertex inst ell k U, (F U v).card ≤ j) := by
  obtain ⟨Good, hGood, hGoodDensity, hLocal⟩ :=
    exists_good_globalBlockFibers (inst := inst) (ell := ell) (k := k) (j := j)
      (δ := δ) hell hδ.le Assigned F hAssignment.1 hAssignment.2.1
      hAssignment.2.2.2.1
  refine ⟨Good, hGood, hGoodDensity, hLocal, ?_, ?_⟩
  · exact hAssignment.2.2.2.2.1
  · exact hAssignment.2.2.1

/-- A satisfying variable assignment produces the paper's global block
assignment whenever the satisfied legitimate tuples have density at least
`δ`. -/
theorem satisfyingGlobalBlockListAssignment
    {inst : ThreeLin ι E} {ell k : ℕ} (hthin : inst.PairwiseThin)
    (x : Space ι) {δ : ℝ}
    (hδ : δ * ((legitTuples inst k).card : ℝ) ≤
      (satTuples inst x k).card) :
    IsGlobalBlockListAssignment (j := 1) hthin δ
      (satisfyingGlobalBlockSupport ell k x)
      (satisfyingBlockColors (ell := ell) (k := k) x) := by
  classical
  let Assigned := satisfyingGlobalBlockSupport (inst := inst) ell k x
  let F := satisfyingBlockColors (inst := inst) (ell := ell) (k := k) x
  have hAssignedCard :
      Assigned.card = (satTuples inst x k).card * Grassmann.grCard (2 * k) ell := by
    exact satisfyingGlobalBlockSupport_card (inst := inst)
  have hGlobalCard := globalBlockVertex_card_eq (inst := inst) (ell := ell) (k := k)
  have hDensity :
      δ * (Fintype.card (GlobalBlockVertex inst ell k) : ℝ) ≤
        (Assigned.card : ℝ) := by
    calc
      δ * (Fintype.card (GlobalBlockVertex inst ell k) : ℝ) =
          (δ * ((legitTuples inst k).card : ℝ)) *
            (Grassmann.grCard (2 * k) ell : ℝ) := by
        rw [hGlobalCard]
        push_cast
        ring
      _ ≤ (satTuples inst x k).card *
            (Grassmann.grCard (2 * k) ell : ℝ) := by
        exact mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = (Assigned.card : ℝ) := by
        rw [hAssignedCard]
        norm_num
  have hSat_of_mem :
      ∀ {a : AVertex inst k ell},
        aVertexBlockVertex a ∈ globalBlockFiber Assigned a.U →
          a.U ∈ satTuples inst x k := by
    intro a ha
    by_cases hlegit : a.U ∈ legitTuples inst k
    · have hAssigned :
          (⟨⟨a.U, hlegit⟩, aVertexBlockVertex a⟩ :
            GlobalBlockVertex inst ell k) ∈ Assigned :=
        (mem_globalBlockFiber_iff (Assigned := Assigned) (U := a.U)
          (v := aVertexBlockVertex a) hlegit).1 ha
      exact (mem_satisfyingGlobalBlockSupport_iff
        (inst := inst) (ell := ell) (k := k) (x := x)
        (U := ⟨a.U, hlegit⟩) (v := aVertexBlockVertex a)).1 hAssigned
    · simp [globalBlockFiber, hlegit] at ha
  refine ⟨hDensity, ?_, ?_, ?_, ?_, ?_⟩
  · intro U v hv
    have hU : U.1 ∈ satTuples inst x k :=
      (mem_satisfyingGlobalBlockSupport_iff (inst := inst) (ell := ell)
        (k := k) (x := x) (U := U) (v := v)).1 hv
    simp [satisfyingBlockColors, hU]
  · intro U v
    by_cases hU : U ∈ satTuples inst x k
    · simp [satisfyingBlockColors, hU]
    · simp [satisfyingBlockColors, hU]
  · intro U v w hv hw hAdj
    have hU : U.1 ∈ satTuples inst x k :=
      (mem_satisfyingGlobalBlockSupport_iff (inst := inst) (ell := ell)
        (k := k) (x := x) (U := U) (v := v)).1 hv
    let f := satisfyingBlockColor x hU v
    let g := satisfyingBlockColor x hU w
    refine ⟨f, ?_, g, ?_, ?_⟩
    · simp [satisfyingBlockColors, hU, f]
    · simp [satisfyingBlockColors, hU, g]
    · unfold blockAgrees
      dsimp [f, g, satisfyingBlockColor]
      rw [resLE_globalRes, resLE_globalRes]
  · intro a b hrel ha hb f
    exact satisfyingGlobalBlockColors_oneToOne hthin x hrel ha hb f
  · intro a b ha hb _
    have hU : a.U ∈ satTuples inst x k := hSat_of_mem ha
    have hU' : b.U ∈ satTuples inst x k := hSat_of_mem hb
    refine ⟨satisfyingBlockColor x hU (aVertexBlockVertex a), ?_,
      satisfyingBlockColor x hU' (aVertexBlockVertex b), ?_, ?_⟩
    · simp [satisfyingBlockColors, hU]
    · simp [satisfyingBlockColors, hU']
    · exact blockTwoToTwoAgrees_of_globalRes (dotFun x)
        (blockGlobalRespects_of_satTuple hU)
        (blockGlobalRespects_of_satTuple hU') rfl rfl

end OuterPoints
end UniqueGames.KMS
