import UniqueGames.KMS.Soundness.RestrictedLists
import UniqueGames.KMS.Block.Coloring
import UniqueGames.KMS.Soundness.FixedQuestion
import UniqueGames.KMS.Soundness.Parameters

/-!
# KMS: from a `(j, δ)` coloring to prover strategies

A `JDeltaColoring` of the global block game is a coloring with a fixed alphabet, while the
soundness analysis of the Khot–Minzer–Safra (KMS) reduction works with lists of block colors that
depend on the block vertex. This file connects the two as the paper does. The one-to-one clause
of the coloring gives the covariance of the block lists under the block-color bijections
(`blockRestrictedListCovariance`), which is what the restricted lists `ambientRestrictedList`
need; the 2-to-2 clause gives the local agreement used to find a dense set of good tuples. The
main results, `exists_points_strategy_of_fixed_parameters_at` and
`exists_points_strategy_of_jDeltaColoring_of_GrassmannMain2_numeric`, turn a coloring into
strategies for the outer points game with a positive lower bound on their value.
-/

namespace UniqueGames.KMS
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Grassmann.Pseudorandom
open GlobalColoring
open UniqueGames.KMS.TransitiveGame Boolean Grassmann

noncomputable section

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Module.Finite F2 (Space ι)]
variable {k : ℕ}

/-- The block lists `F` restricted to the assigned support: `F U v` on assigned vertices of
legitimate tuples, and `∅` everywhere else. Every list then has at most `j` elements, as the
points strategy requires. -/
noncomputable def supportTrimmedBlockLists
    {inst : ThreeLin ι E} {ell k : ℕ}
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) :
    ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v) := by
  classical
  intro U v
  by_cases hU : U ∈ legitTuples inst k
  · by_cases hAssigned :
        (⟨⟨U, hU⟩, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned
    · exact F U v
    · exact ∅
  · exact ∅

omit [Module.Finite F2 (Space ι)] in
theorem supportTrimmedBlockLists_eq_of_mem
    {inst : ThreeLin ι E} {ell k : ℕ}
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    {x : GlobalBlockVertex inst ell k} (hx : x ∈ Assigned) :
    supportTrimmedBlockLists Assigned F x.1.1 x.2 = F x.1.1 x.2 := by
  classical
  simp [supportTrimmedBlockLists, x.1.2, hx]

theorem supportTrimmedBlockLists_card_le
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ) :
    ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (supportTrimmedBlockLists Assigned F U v).card ≤ j := by
  classical
  intro U v
  by_cases hU : U ∈ legitTuples inst k
  · let x : GlobalBlockVertex inst ell k := ⟨⟨U, hU⟩, v⟩
    by_cases hx : x ∈ Assigned
    · have hfixed : (globalBlockFixedList F x).card = j :=
        hColor.2.1 x hx
      have hFcard : (F U v).card = j := by
        calc
          (F U v).card = (F x.1.1 x.2).card := by rfl
          _ = (globalBlockFixedList F x).card :=
            (globalBlockFixedList_card F x).symm
          _ = j := hfixed
      simpa [supportTrimmedBlockLists, hU, hx, x] using hFcard.le
    · simp [supportTrimmedBlockLists, hU, hx, x]
  · simp [supportTrimmedBlockLists, hU]

/-- The block lists of a `(j, δ)` coloring of the global block game satisfy
`blockRestrictedListCovariance` on the fibers of the assigned set: two assigned parents with the
same `L` give the same restricted list on every `D ≤ L`. -/
theorem blockRestrictedListCovariance_of_jDeltaColoring
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring
        (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ) :
    blockRestrictedListCovariance
      (fun U => globalBlockFiber Assigned U) F := by
  refine blockRestrictedListCovariance_of_blockOneToOneCovariance
    hthin (fun U => globalBlockFiber Assigned U) F ?_
  intro a b hL ha hb f
  exact blockOneToOneColorCovariance_of_jDeltaColoring
    hthin hell Assigned F hColor hL ha hb f

/-- For a `(j, δ)` coloring, the ambient restricted list `ambientRestrictedList` at `L` equals the
restricted list of any assigned parent `a` with `a.L = L` whose variable space contains
`coordSpace V`. -/
theorem ambientRestrictedList_eq_of_jDeltaColoring
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (V : Finset ι)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring
        (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    {L : GrVertex ell (Space ι)} {a : AVertex inst k ell}
    (hLa : a.L = (L : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ globalBlockFiber Assigned a.U) :
    ambientRestrictedList
        (fun U => globalBlockFiber Assigned U) V F L =
      aVertex_restrictedList a
        (by rw [hLa])
        (F a.U (aVertexBlockVertex a)) := by
  have hCov : blockRestrictedListCovariance
      (fun U => globalBlockFiber Assigned U) F :=
    blockRestrictedListCovariance_of_jDeltaColoring
      hthin hell Assigned F hColor
  exact ambientRestrictedList_eq_of_parent_of_restrictedListCovariance
    V (fun U => globalBlockFiber Assigned U) F hCov hLa hVa hSa

omit [DecidableEq E] [Fintype E] in
/-- Two adjacent block vertices over the same tuple form a 2-to-2 pair of the global block
game (the rank condition `blockTwoToTwo`). -/
theorem blockTwoToTwo_of_blockAdjacent
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {v w : BlockVertex inst ell k U} (hAdjacent : blockAdjacent v w) :
    blockTwoToTwo v w := by
  have hsup : Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι)) =
      ell + U.card + 1 := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq v.1 w.1
    unfold blockAdjacent at hAdjacent
    rw [blockVertex_finrank v, blockVertex_finrank w] at hdim
    omega
  change
    Module.finrank F2 (v.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) =
        Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (v.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) + 1 =
        Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι))
  have hvside : inst.eqSpace U ≤ v.1 := by
    change (inst.sideCondition U).H ≤ v.1
    exact blockVertex_side_le v
  have hwside : inst.eqSpace U ≤ w.1 := by
    change (inst.sideCondition U).H ≤ w.1
    exact blockVertex_side_le w
  rw [sup_eq_left.mpr hvside, sup_eq_left.mpr hwside,
    blockVertex_finrank v, blockVertex_finrank w]
  exact ⟨rfl, hsup.symm⟩

omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
theorem blockAgrees_of_blockTwoToTwoAgrees_same
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {v w : BlockVertex inst ell k U}
    {f : BlockColor inst ell k U v} {g : BlockColor inst ell k U w}
    (h : blockTwoToTwoAgrees f g) : blockAgrees f g := by
  have hvside : inst.eqSpace U ≤ v.1 := by
    change (inst.sideCondition U).H ≤ v.1
    exact blockVertex_side_le v
  have hwside : inst.eqSpace U ≤ w.1 := by
    change (inst.sideCondition U).H ≤ w.1
    exact blockVertex_side_le w
  rcases h with ⟨φ, hφside, hφres, ψ, hψside, hψres, hcommon⟩
  let φ' : LocalFun v.1 :=
    resLE (le_sup_left : v.1 ≤ v.1 ⊔ inst.eqSpace U) φ
  let ψ' : LocalFun w.1 :=
    resLE (le_sup_left : w.1 ≤ w.1 ⊔ inst.eqSpace U) ψ
  have hφside' : (inst.sideCondition U).Respects
      hvside φ' := by
    change resLE hvside φ' = (inst.sideCondition U).h
    dsimp [φ']
    rw [resLE_trans]
    exact hφside
  have hψside' : (inst.sideCondition U).Respects
      hwside ψ' := by
    change resLE hwside ψ' = (inst.sideCondition U).h
    dsimp [ψ']
    rw [resLE_trans]
    exact hψside
  have hφres' : φ' = f.1 := by
    exact hφres
  have hψres' : ψ' = g.1 := by
    exact hψres
  have hcommon' :
      resLE (inf_le_left : (v.1 ⊓ w.1) ≤ v.1) φ' =
        resLE (inf_le_right : (v.1 ⊓ w.1) ≤ w.1) ψ' := by
    ext x
    let x' : ↥((v.1 ⊔ inst.eqSpace U) ⊓
        (w.1 ⊔ inst.eqSpace U)) :=
      ⟨x.1, ⟨(le_sup_left : v.1 ≤ v.1 ⊔ inst.eqSpace U) x.2.1,
        (le_sup_left : w.1 ≤ w.1 ⊔ inst.eqSpace U) x.2.2⟩⟩
    have hvalue := congrArg
      (fun z : LocalFun ((v.1 ⊔ inst.eqSpace U) ⊓
        (w.1 ⊔ inst.eqSpace U)) => z x') hcommon
    simpa [φ', ψ', resLE_apply, x'] using hvalue
  have hsimple :
      ∃ φ : LocalFun v.1,
        (inst.sideCondition U).Respects (blockVertex_side_le v) φ ∧
          φ = f.1 ∧
          ∃ ψ : LocalFun w.1,
            (inst.sideCondition U).Respects (blockVertex_side_le w) ψ ∧
              ψ = g.1 ∧
                resLE (inf_le_left : (v.1 ⊓ w.1) ≤ v.1) φ =
                  resLE (inf_le_right : (v.1 ⊓ w.1) ≤ w.1) ψ := by
    exact ⟨φ', hφside', hφres', ψ', hψside', hψres', hcommon'⟩
  unfold blockAgrees
  change resLE (inf_le_left : (v.1 ⊓ w.1) ≤ v.1) f.1 =
    resLE (inf_le_right : (v.1 ⊓ w.1) ≤ w.1) g.1
  simpa [hφres', hψres'] using hcommon'

/-- An edge of the global block game between two assigned vertices that form a 2-to-2 pair is
satisfied by the coloring: some colors `f ∈ F x` and `g ∈ F y` agree in the 2-to-2 sense. -/
theorem exists_blockTwoToTwoAgrees_of_jDeltaColoring
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    {x y : GlobalBlockVertex inst ell k}
    (hx : x ∈ Assigned) (hy : y ∈ Assigned) (hne : x ≠ y)
    (hTwo : blockTwoToTwo x.2 y.2) :
    ∃ f ∈ F x.1.1 x.2, ∃ g ∈ F y.1.1 y.2,
      blockTwoToTwoAgrees f g := by
  classical
  have hedge :
      (globalBlockGame hthin hell).edge x y =
        some (.twoToTwo
          (globalBlockTwoToTwoProjectionLeft hthin hell hTwo)
          (globalBlockTwoToTwoProjectionRight hthin hell hTwo)) := by
    change globalBlockGameConstraint hthin hell x y = _
    rw [globalBlockGameConstraint_of_ne hthin hell hne]
    simpa [globalBlockTwoToTwoConstraint] using
      (globalBlockEdgeConstraint_of_twoToTwo hthin hell hne hTwo)
  rcases hColor.2.2.1 x hx y hy
      (globalBlockTwoToTwoProjectionLeft hthin hell hTwo)
      (globalBlockTwoToTwoProjectionRight hthin hell hTwo) hedge with
    ⟨a, ha, b, hb, hab⟩
  let f : BlockColor inst ell k x.1.1 x.2 :=
    (globalBlockColorEquivFin x).symm a
  let g : BlockColor inst ell k y.1.1 y.2 :=
    (globalBlockColorEquivFin y).symm b
  have hf : f ∈ F x.1.1 x.2 := by
    exact (globalBlockFixedList_mem_iff F).1 ha
  have hg : g ∈ F y.1.1 y.2 := by
    exact (globalBlockFixedList_mem_iff F).1 hb
  refine ⟨f, hf, g, hg, ?_⟩
  apply (accepts_globalBlockTwoToTwoConstraint_iff hthin hell hTwo a b).1
  simpa [globalBlockTwoToTwoConstraint, accepts] using hab

/-- Two assigned adjacent block vertices over the same tuple carry colors that agree
(`blockAgrees`). This is the local agreement used to find the good tuples. -/
theorem exists_blockAgrees_of_jDeltaColoring
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    {U : LegitTuple inst k} {v w : BlockVertex inst ell k U.1}
    (hv : (⟨U, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned)
    (hw : (⟨U, w⟩ : GlobalBlockVertex inst ell k) ∈ Assigned)
    (hAdjacent : blockAdjacent v w) :
    ∃ f ∈ F U.1 v, ∃ g ∈ F U.1 w, blockAgrees f g := by
  classical
  let x : GlobalBlockVertex inst ell k := ⟨U, v⟩
  let y : GlobalBlockVertex inst ell k := ⟨U, w⟩
  have hne : x ≠ y := by
    intro hxy
    have hvw : v = w := by
      dsimp [x, y] at hxy
      injection hxy
    subst w
    have hAdjacent' := hAdjacent
    simp [blockAdjacent] at hAdjacent'
    rw [inf_idem, blockVertex_finrank v] at hAdjacent'
    have hcardU := card_of_mem_legitTuples U.2
    omega
  have hTwo : blockTwoToTwo v w :=
    blockTwoToTwo_of_blockAdjacent hAdjacent
  obtain ⟨f, hf, g, hg, hfg⟩ :=
    exists_blockTwoToTwoAgrees_of_jDeltaColoring hthin hell Assigned F hColor
      hv hw hne hTwo
  exact ⟨f, hf, g, hg, blockAgrees_of_blockTwoToTwoAgrees_same hfg⟩

/-- The good tuples of a `(j, δ)` coloring: at least a `δ / 2` fraction of the legitimate tuples
`U` are such that the fibers of the assigned set over `U`, with the support-restricted lists
`supportTrimmedBlockLists`, form a `(j, δ / 2)` side-block list assignment. -/
theorem exists_good_globalBlockFibers_of_jDeltaColoring
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hellColor : 1 ≤ ell)
    (hellBlock : ell ≤ 2 * k) (hδ : 0 < δ)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring (globalBlockGame hthin hellColor) Assigned
        (globalBlockFixedList F) j δ) :
    ∃ Good : Finset (Finset E),
      Good ⊆ legitTuples inst k ∧
      δ / 2 * ((legitTuples inst k).card : ℝ) ≤ (Good.card : ℝ) ∧
      ∀ U ∈ Good,
        IsSideBlockListAssignment U j (δ / 2)
          (globalBlockFiber Assigned U)
          (supportTrimmedBlockLists Assigned F U) := by
  classical
  let F' := supportTrimmedBlockLists Assigned F
  have hcard : ∀ (U : LegitTuple inst k) (v : BlockVertex inst ell k U.1),
      (⟨U, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
        (F' U.1 v).card = j := by
    intro U v hv
    have hfixed :
        (globalBlockFixedList F (⟨U, v⟩ : GlobalBlockVertex inst ell k)).card = j :=
      hColor.2.1 _ hv
    calc
      (F' U.1 v).card = (F U.1 v).card := by
        apply congrArg Finset.card
        exact supportTrimmedBlockLists_eq_of_mem Assigned F hv
      _ = (globalBlockFixedList F
          (⟨U, v⟩ : GlobalBlockVertex inst ell k)).card := by
        symm
        exact globalBlockFixedList_card F ⟨U, v⟩
      _ = j := hfixed
  have hagreement :
      ∀ (U : LegitTuple inst k) (v w : BlockVertex inst ell k U.1),
        (⟨U, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
        (⟨U, w⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
        blockAdjacent v w →
          ∃ f ∈ F' U.1 v, ∃ g ∈ F' U.1 w, blockAgrees f g := by
    intro U v w hv hw hAdjacent
    obtain ⟨f, hf, g, hg, hfg⟩ :=
      exists_blockAgrees_of_jDeltaColoring hthin hellColor Assigned F hColor
        hv hw hAdjacent
    refine ⟨f, ?_, g, ?_, hfg⟩
    · rw [show F' U.1 v = F U.1 v by
        exact supportTrimmedBlockLists_eq_of_mem Assigned F hv]
      exact hf
    · rw [show F' U.1 w = F U.1 w by
        exact supportTrimmedBlockLists_eq_of_mem Assigned F hw]
      exact hg
  exact exists_good_globalBlockFibers
    (inst := inst) (ell := ell) (k := k) (j := j) (δ := δ)
    hellBlock hδ.le Assigned F' hColor.1 hcard hagreement

/-- `blockRestrictedListCovariance_of_jDeltaColoring` for the support-restricted lists
`supportTrimmedBlockLists`: they agree with `F` on every assigned parent, which are the only
parents the covariance condition involves. -/
theorem blockRestrictedListCovariance_of_jDeltaColoring_supportTrimmed
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ) :
    blockRestrictedListCovariance
      (fun U => globalBlockFiber Assigned U)
      (supportTrimmedBlockLists Assigned F) := by
  have hCov : blockRestrictedListCovariance
      (fun U => globalBlockFiber Assigned U) F :=
    blockRestrictedListCovariance_of_jDeltaColoring
      hthin hell Assigned F hColor
  intro a b hL D hDa ha hb
  have hUa : a.U ∈ legitTuples inst k := by
    by_contra hUa
    simp [globalBlockFiber, hUa] at ha
  have hUb : b.U ∈ legitTuples inst k := by
    by_contra hUb
    simp [globalBlockFiber, hUb] at hb
  have hAssignedA :
      (⟨⟨a.U, hUa⟩, aVertexBlockVertex a⟩ :
        GlobalBlockVertex inst ell k) ∈ Assigned :=
    (mem_globalBlockFiber_iff hUa).1 ha
  have hAssignedB :
      (⟨⟨b.U, hUb⟩, aVertexBlockVertex b⟩ :
        GlobalBlockVertex inst ell k) ∈ Assigned :=
    (mem_globalBlockFiber_iff hUb).1 hb
  have hFa :
      supportTrimmedBlockLists Assigned F a.U (aVertexBlockVertex a) =
        F a.U (aVertexBlockVertex a) :=
    supportTrimmedBlockLists_eq_of_mem Assigned F hAssignedA
  have hFb :
      supportTrimmedBlockLists Assigned F b.U (aVertexBlockVertex b) =
        F b.U (aVertexBlockVertex b) :=
    supportTrimmedBlockLists_eq_of_mem Assigned F hAssignedB
  rw [hFa, hFb]
  exact hCov hL hDa ha hb

open Classical in
/-- The soundness extraction for a fixed `(j, δ)` coloring, assuming `GrassmannMain2`: there is a
set of good tuples of density at least `δ / 2`, and parameters `q`, `C`, `α`, `ell₀` such that,
under the numerical side conditions, some second-prover index gives strategies with `pointsValue`
at least `(δ/2) · a · (C/4) · (1 - 2^q / 2^k) · C / (8j)`. -/
theorem exists_luckySmooth_points_strategy_of_jDeltaColoring
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {β : ℝ} {j ell k : ℕ} {δ : ℝ} (a : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) (hellBlock : ell ≤ 2 * k)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    (hj : 0 < j) (hδ : 0 < δ)
    (hlegit : (legitTuples inst k).Nonempty) :
    ∃ Good : Finset (Finset E),
      Good ⊆ legitTuples inst k ∧
      δ / 2 * ((legitTuples inst k).card : ℝ) ≤ (Good.card : ℝ) ∧
      ∃ q : ℕ, ∃ C : ℝ, ∃ α : ℕ → ℝ, ∃ ell₀ : ℕ,
        0 < C ∧ C < 1 ∧ (∀ ell', 0 < α ell' ∧ α ell' ≤ 1) ∧
        (ell₀ ≤ ell →
          ∃ n₀ : ℕ, n₀ ≤ 2 * k →
            (1 ≤ q) →
            (q < ell) →
            (1 ≤ ell) →
            (ell ≤ k) →
            ((2 : ℝ) ^ ell * β ≤ 1 / 8) →
            ((j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) →
            (∀ U ∈ Good,
              (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
                2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                  2 ^ (ell + 5)) ≤ C / 2) →
            (0 ≤ a) →
            (∀ U ∈ Good,
              a ≤
                (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
                (((1 - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1)) →
            ∃ i : Fin (decodedAnswerCount j C),
              (δ / 2) *
                  (a * (C / 4) *
                    (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                  (C / (8 * (j : ℝ))) ≤
                pointsValue inst β q k
                  (spanAdviceStrategyFirst
                    (fun U Q => blockLuckyStrategyFirst
                      (fun U v => blockSupportFilter
                        (globalBlockFiber Assigned U)
                        (supportTrimmedBlockLists Assigned F U) v) C U Q))
                  (spanAdviceStrategySecond
                    (coordinateDecodedAnswerStrategySecond
                      (decodedAnswerCount j C)
                      (fun U => globalBlockFiber Assigned U)
                      (supportTrimmedBlockLists Assigned F) (C / 4) i))) := by
  obtain ⟨Good, hGoodSubset, hGoodDensity, hAssign⟩ :=
    exists_good_globalBlockFibers_of_jDeltaColoring
      hthin hell hellBlock hδ Assigned F hColor
  have hGood : ∀ U ∈ Good, U ∈ legitTuples inst k := by
    intro U hU
    exact hGoodSubset hU
  refine ⟨Good, hGoodSubset, hGoodDensity, ?_⟩
  have hF : blockRestrictedListCovariance
      (fun U => globalBlockFiber Assigned U)
      (supportTrimmedBlockLists Assigned F) :=
    blockRestrictedListCovariance_of_jDeltaColoring_supportTrimmed
      hthin hell Assigned F hColor
  have hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (supportTrimmedBlockLists Assigned F U v).card ≤ j :=
    supportTrimmedBlockLists_card_le hthin hell Assigned F hColor
  have hδhalf : 0 < δ / 2 := by linarith
  have hresult := exists_luckySmooth_points_strategy_of_GrassmannMain2
    (hMain2 := hMain2) (inst := inst) (β := β) (j := j) (ell := ell)
    (k := k) (δ := δ / 2) (d := δ / 2) (a := a)
    hβ0 hβ1 (fun U => globalBlockFiber Assigned U)
    (supportTrimmedBlockLists Assigned F) hF hcard hj hδhalf
    (le_of_lt hδhalf) Good hGood hGoodDensity hAssign hlegit
  exact hresult

open Boolean Grassmann
open Classical in
/-- The points-game lower bound for a fixed `(j, δ)` coloring, given the Grassmann parameters
`q`, `C`, `α` and the block-lucky estimate `hMainN`: there are thresholds `ell₀`, `θ`, `k₀`, `n₀`
such that, whenever `ell ≥ ell₀`, `k ≥ k₀`, `n₀ ≤ 2k` and `√β · k^{1/4} ≤ θ`, some pair of
strategies has `pointsValue` at least the positive quantity
`(δ/2) · (α ell / 2) · (C/4) · (1 - 2^q / 2^k) · C / (8j)`.

The statement uses the assigned set and the dependent lists of the coloring directly; a coloring
of the block game need not satisfy the stronger `FoldRel` condition of
`IsGlobalBlockListAssignment`. -/
theorem exists_points_strategy_of_fixedGrassmann_parameters
    {inst : ThreeLin ι E} {β : ℝ} {j ell k : ℕ} {δ : ℝ}
    {q : ℕ} {C : ℝ} {α : ℕ → ℝ} {ellMain : ℕ}
    (hC0 : 0 < C) (hC1 : C < 1)
    (hα : ∀ ell', 0 < α ell' ∧ α ell' ≤ 1)
    (hMainN :
      ∀ ell' ≥ ellMain, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ U : Finset E, U ∈ legitTuples inst k →
        ∀ W : Submodule F2 (Space ι),
          W ⊔ (inst.sideCondition U).H = inst.varSpace U →
          W ⊓ (inst.sideCondition U).H = ⊥ →
          ∀ (S : Finset (BlockVertex inst ell' k U))
            (F : ∀ v : BlockVertex inst ell' k U,
              Finset (BlockColor inst ell' k U v)),
            IsSideBlockListAssignment U j (δ / 2) S F →
            Module.finrank F2 W = n →
            q ≤ k →
            q ≤ n →
            α ell' - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
              Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
                (inst.varSpace U))
                (fun Q => if blockLucky U (blockSupportFilter S F) C Q
                  then (1 : ℝ) else 0))
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hell : 1 ≤ ell)
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    (hj : 1 ≤ j) (hδ : 0 < δ)
    (hlegit : (legitTuples inst k).Nonempty) :
    ∃ ell₀ : ℕ, ∃ θ : ℝ, ∃ k₀ : ℕ, ∃ n₀ : ℕ,
      0 < θ ∧
      (ell₀ ≤ ell →
        k₀ ≤ k →
        n₀ ≤ 2 * k →
        Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
        ∃ s₁ : Finset E → Advice ι q → Space ι,
          ∃ s₂ : Finset ι → Advice ι q → Space ι,
            0 < (δ / 2) *
                ((α ell / 2) * (C / 4) *
                  (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                (C / (8 * (j : ℝ))) ∧
              (δ / 2) *
                  ((α ell / 2) * (C / 4) *
                    (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                (C / (8 * (j : ℝ))) ≤
                pointsValue inst β q k s₁ s₂) := by
  have hjpos : 0 < j := by omega
  have hαell : 0 < α ell := (hα ell).1
  obtain ⟨ellNum, hellNum⟩ :=
    exists_kms_soundness_parameter_regime
      (α := α ell) (C := C) hαell hC0 hC1 j q
  obtain ⟨kPow, hkPow⟩ :=
    exists_pow_div_le q (ε := α ell / 24) (by positivity)
  let ell₀ : ℕ := max ellMain ellNum
  by_cases hEll : ell₀ ≤ ell
  · have hEllMain : ellMain ≤ ell :=
      le_trans (le_max_left _ _) hEll
    have hEllNum : ellNum ≤ ell :=
      le_trans (le_max_right _ _) hEll
    obtain ⟨nMain, hMainN'⟩ := hMainN ell hEllMain
    obtain ⟨θRaw, hθRaw, kNum, hNum⟩ := hellNum ell hEllNum
    let θ : ℝ := min θRaw (1 / 2)
    have hθ : 0 < θ := by
      dsimp [θ]
      exact lt_min hθRaw (by norm_num)
    let k₀ : ℕ := max kNum (max ell (max nMain kPow))
    refine ⟨ell₀, θ, k₀, nMain, hθ, ?_⟩
    intro hEll0 hk₀ hn₀ hscale
    have hkNum : kNum ≤ k := by
      exact le_trans (le_max_left _ _) hk₀
    have hellk : ell ≤ k := by
      exact le_trans
        (le_trans (le_max_left _ _)
          (le_max_right kNum (max ell (max nMain kPow)))) hk₀
    have hkPowBound : kPow ≤ k := by
      exact le_trans
        (le_trans
          (le_trans (le_max_right nMain kPow)
            (le_max_right ell (max nMain kPow)))
          (le_max_right kNum (max ell (max nMain kPow)))) hk₀
    have hscaleRaw :
        Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θRaw := by
      exact le_trans (by simpa [θ] using hscale) (min_le_left _ _)
    have hscaleHalf :
        Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
      exact le_trans (by simpa [θ] using hscale) (min_le_right _ _)
    have hNum' := hNum k hkNum β hβ0 hβ1 hscaleRaw
    have hell1 : 1 ≤ ell := hNum'.1.1
    have hqell : q < ell := hNum'.1.2.1
    have hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 :=
      hNum'.1.2.2
    have hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8 := hNum'.2.1
    have herror := hNum'.2.2.1
    have hformula := hNum'.2.2.2
    have hell2k : ell ≤ 2 * k := by omega
    obtain ⟨Good, hGoodSubset, hGoodDensity, hAssign⟩ :=
      exists_good_globalBlockFibers_of_jDeltaColoring
        (hthin := hthin) hell hell2k hδ Assigned F hColor
    have hGood : ∀ U ∈ Good, U ∈ legitTuples inst k := by
      intro U hU
      exact hGoodSubset hU
    let S : BlockSupport (inst := inst) ell k :=
      fun U => globalBlockFiber Assigned U
    let F' : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
        Finset (BlockColor inst ell k U v) :=
      supportTrimmedBlockLists Assigned F
    have hAssign' : ∀ U ∈ Good,
        IsSideBlockListAssignment U j (δ / 2) (S U) (F' U) := by
      intro U hU
      simpa [S, F'] using hAssign U hU
    have hF : blockRestrictedListCovariance S F' := by
      change blockRestrictedListCovariance
        (fun U => globalBlockFiber Assigned U)
        (supportTrimmedBlockLists Assigned F)
      exact blockRestrictedListCovariance_of_jDeltaColoring_supportTrimmed
        hthin hell Assigned F hColor
    have hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
        (F' U v).card ≤ j := by
      intro U v
      simpa [F'] using
        (supportTrimmedBlockLists_card_le hthin hell Assigned F hColor U v)
    have herrorGood : ∀ U ∈ Good,
        (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
            2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
              2 ^ (ell + 5)) ≤ C / 2 := by
      intro U hU
      have hcardU : U.card = k := card_of_mem_legitTuples (hGood U hU)
      simpa [hcardU] using herror
    let W : Finset E → Submodule F2 (Space ι) := fun U =>
      Classical.choose (exists_block_complement (inst := inst) U)
    have hWH : ∀ U,
        W U ⊔ (inst.sideCondition U).H = inst.varSpace U := by
      intro U
      dsimp [W]
      exact (Classical.choose_spec
        (exists_block_complement (inst := inst) U)).2.1
    have hWbot : ∀ U,
        W U ⊓ (inst.sideCondition U).H = ⊥ := by
      intro U
      dsimp [W]
      exact (Classical.choose_spec
        (exists_block_complement (inst := inst) U)).2.2
    have hWrank : ∀ U ∈ Good,
        Module.finrank F2 (W U) = 2 * k := by
      intro U hU
      have hlegitU : inst.Legit U :=
        legit_of_mem_legitTuples (hGood U hU)
      have hcardU : U.card = k :=
        card_of_mem_legitTuples (hGood U hU)
      have hSrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
        rw [finrank_varSpace hlegitU, hcardU]
      have hHrank : Module.finrank F2 (inst.sideCondition U).H = U.card := by
        change Module.finrank F2 (inst.eqSpace U) = U.card
        exact finrank_eqSpace hlegitU
      have hWHrank := Submodule.finrank_sup_add_finrank_inf_eq
        (W U) (inst.sideCondition U).H
      rw [hWH U, hWbot U, finrank_bot] at hWHrank
      omega
    have hqk : q ≤ k := by omega
    have hq2k : q ≤ 2 * k := by omega
    have hwindow : ∀ U ∈ Good,
        α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
            (inst.varSpace U))
            (fun Q => if blockLucky U (blockSupportFilter (S U) (F' U)) C Q
              then (1 : ℝ) else 0) := by
      intro U hU
      have hMainWindow := hMainN' (2 * k) hn₀ U (hGood U hU) (W U)
        (hWH U) (hWbot U) (S U) (F' U) (hAssign' U hU)
        (hWrank U hU) hqk hq2k
      have hcardU : U.card = k := card_of_mem_legitTuples (hGood U hU)
      rw [hcardU] at hMainWindow
      simpa [hcardU] using hMainWindow
    have haEvent : ∀ U ∈ Good, α ell / 2 ≤
        adviceEventExp inst β q U
          (fun Q =>
            (blockLucky U (blockSupportFilter (S U) (F' U)) C Q ∧
              Smooth inst β ell k U Q) ∧
              (Q : Submodule F2 (Space ι)) ⊓
                (inst.sideCondition U).H = ⊥) := by
      by_cases hq0 : q = 0
      · subst q
        have hsmall : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24 := by
          have hpow := hkPow k hkPowBound
          have hdenpow : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc
            (2 : ℝ) ^ k / 2 ^ (3 * k) = 1 / 2 ^ (2 * k) := by
              rw [show 3 * k = k + 2 * k by omega, pow_add]
              field_simp
            _ ≤ 1 / 2 ^ k := by
              apply (div_le_div_iff₀ (by positivity) (by positivity)).2
              simpa using hdenpow
            _ = (2 : ℝ) ^ 0 / 2 ^ k := by norm_num
            _ ≤ α ell / 24 := hpow
        exact adviceEventExp_ge_of_uniformLucky_numeric_zero
          (inst := inst) (β := β) (ell := ell) (k := k)
          (C := C) (a := α ell) hβ0 hβ1 S F' Good hGood
          hαell (hα ell).2 hell1 hellk hβell hscaleHalf hsmall hwindow
      · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
        have hformula' : α ell / 2 ≤
            kmsAdviceEventFormula (α ell) β q k k := by
          simpa [kmsAdviceEventFormula] using hformula
        have hqell' : q ≤ ell - 1 := by omega
        exact adviceEventExp_ge_of_uniformLucky_numeric
          (inst := inst) (β := β) (ell := ell) (q := q) (k := k)
          (C := C) (a := α ell) hβ0 hβ1 S F' Good hGood
          hq1 hqell' hell1 hellk hβell hwindow hformula'
    have ha0 : 0 ≤ α ell / 2 := by positivity
    have hqk' : q < k := by omega
    have hpow_lt : (2 : ℝ) ^ q < 2 ^ k := by
      exact pow_lt_pow_right₀ (by norm_num) hqk'
    have hratio : (2 : ℝ) ^ q / 2 ^ k < 1 := by
      apply (div_lt_iff₀ (by positivity)).2
      simpa using hpow_lt
    have hfactor : 0 < 1 - (2 : ℝ) ^ q / 2 ^ k := by
      linarith
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    have hpositive :
        0 < (δ / 2) *
          ((α ell / 2) * (C / 4) *
            (1 - (2 : ℝ) ^ q / 2 ^ k)) *
          (C / (8 * (j : ℝ))) := by
      positivity
    obtain ⟨i, hi⟩ := exists_luckySmooth_points_strategy
      (inst := inst) (β := β) (j := j) (ell := ell) (q := q) (k := k)
      (d := δ / 2) (C := C) (a := α ell / 2)
      hβ0 hβ1 S F' hF hcard hjpos hC0 hC1 hqell hellk hden Good hGood
      (by positivity) hGoodDensity herrorGood ha0 haEvent hlegit
    refine ⟨spanAdviceStrategyFirst
        (fun U Q => blockLuckyStrategyFirst
          (fun U v => blockSupportFilter (S U) (F' U) v) C U Q),
      spanAdviceStrategySecond
        (coordinateDecodedAnswerStrategySecond
          (decodedAnswerCount j C) S F' (C / 4) i), hpositive, ?_⟩
    exact hi
  · refine ⟨ell₀, 1, 0, 0, by norm_num, ?_⟩
    intro hEll0
    omega

open Boolean Grassmann
open Classical in
/-- The points-game lower bound for a fixed `(j, δ)` coloring at one choice of parameters: given
the numerical conditions `hNum`, `hPow`, `hscaleHalf` and the block-lucky estimate `hMainAt` at
dimension `2k`, some pair of strategies has `pointsValue` at least the positive quantity
`(δ/2) · (α ell / 2) · (C/4) · (1 - 2^q / 2^k) · C / (8j)`.

Unlike `exists_points_strategy_of_fixedGrassmann_parameters`, it takes the parameter conditions as
hypotheses instead of producing thresholds, so its strategies exist before the number of source
copies is chosen. -/
theorem exists_points_strategy_of_fixed_parameters_at
    {inst : ThreeLin ι E} {β : ℝ} {j ell k : ℕ} {δ : ℝ}
    {q : ℕ} {C : ℝ} {α : ℕ → ℝ}
    (hC0 : 0 < C) (hC1 : C < 1)
    (hα : ∀ ell', 0 < α ell' ∧ α ell' ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hell : 1 ≤ ell)
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    (hj : 1 ≤ j) (hδ : 0 < δ)
    (hlegit : (legitTuples inst k).Nonempty)
    (hellk : ell ≤ k)
    (hscaleHalf :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24)
    (hNum :
      (1 ≤ ell ∧ q < ell ∧
          (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) ∧
        ((2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
          (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
              2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                2 ^ (ell + 5)) ≤ C / 2 ∧
          α ell / 2 ≤
            (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1))))
    (hMainAt :
      ∀ U : Finset E, U ∈ legitTuples inst k →
      ∀ W : Submodule F2 (Space ι),
        W ⊔ (inst.sideCondition U).H = inst.varSpace U →
        W ⊓ (inst.sideCondition U).H = ⊥ →
        ∀ (S : Finset (BlockVertex inst ell k U))
          (F : ∀ v : BlockVertex inst ell k U,
            Finset (BlockColor inst ell k U v)),
          IsSideBlockListAssignment U j (δ / 2) S F →
          Module.finrank F2 W = 2 * k →
          q ≤ k →
          q ≤ 2 * k →
          α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
            Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (inst.varSpace U))
              (fun Q => if blockLucky U (blockSupportFilter S F) C Q
                then (1 : ℝ) else 0)) :
    ∃ s₁ : Finset E → Advice ι q → Space ι,
      ∃ s₂ : Finset ι → Advice ι q → Space ι,
        0 < (δ / 2) *
            ((α ell / 2) * (C / 4) *
              (1 - (2 : ℝ) ^ q / 2 ^ k)) *
            (C / (8 * (j : ℝ))) ∧
          (δ / 2) *
              ((α ell / 2) * (C / 4) *
                (1 - (2 : ℝ) ^ q / 2 ^ k)) *
              (C / (8 * (j : ℝ))) ≤
            pointsValue inst β q k s₁ s₂ := by
  have hjpos : 0 < j := by omega
  have hαell : 0 < α ell := (hα ell).1
  have hell1 : 1 ≤ ell := hNum.1.1
  have hqell : q < ell := hNum.1.2.1
  have hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 :=
    hNum.1.2.2
  have hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8 := hNum.2.1
  have herror := hNum.2.2.1
  have hformula := hNum.2.2.2
  have hell2k : ell ≤ 2 * k := by omega
  obtain ⟨Good, hGoodSubset, hGoodDensity, hAssign⟩ :=
    exists_good_globalBlockFibers_of_jDeltaColoring
      (hthin := hthin) hell hell2k hδ Assigned F hColor
  have hGood : ∀ U ∈ Good, U ∈ legitTuples inst k := by
    intro U hU
    exact hGoodSubset hU
  let S : BlockSupport (inst := inst) ell k :=
    fun U => globalBlockFiber Assigned U
  let F' : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v) :=
    supportTrimmedBlockLists Assigned F
  have hAssign' : ∀ U ∈ Good,
      IsSideBlockListAssignment U j (δ / 2) (S U) (F' U) := by
    intro U hU
    simpa [S, F'] using hAssign U hU
  have hF : blockRestrictedListCovariance S F' := by
    change blockRestrictedListCovariance
      (fun U => globalBlockFiber Assigned U)
      (supportTrimmedBlockLists Assigned F)
    exact blockRestrictedListCovariance_of_jDeltaColoring_supportTrimmed
      hthin hell Assigned F hColor
  have hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (F' U v).card ≤ j := by
    intro U v
    simpa [F'] using
      (supportTrimmedBlockLists_card_le hthin hell Assigned F hColor U v)
  have herrorGood : ∀ U ∈ Good,
      (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
          2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
            2 ^ (ell + 5)) ≤ C / 2 := by
    intro U hU
    have hcardU : U.card = k := card_of_mem_legitTuples (hGood U hU)
    simpa [hcardU] using herror
  let W : Finset E → Submodule F2 (Space ι) := fun U =>
    Classical.choose (exists_block_complement (inst := inst) U)
  have hWH : ∀ U,
      W U ⊔ (inst.sideCondition U).H = inst.varSpace U := by
    intro U
    dsimp [W]
    exact (Classical.choose_spec
      (exists_block_complement (inst := inst) U)).2.1
  have hWbot : ∀ U,
      W U ⊓ (inst.sideCondition U).H = ⊥ := by
    intro U
    dsimp [W]
    exact (Classical.choose_spec
      (exists_block_complement (inst := inst) U)).2.2
  have hWrank : ∀ U ∈ Good,
      Module.finrank F2 (W U) = 2 * k := by
    intro U hU
    have hlegitU : inst.Legit U :=
      legit_of_mem_legitTuples (hGood U hU)
    have hcardU : U.card = k :=
      card_of_mem_legitTuples (hGood U hU)
    have hSrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
      rw [finrank_varSpace hlegitU, hcardU]
    have hHrank : Module.finrank F2 (inst.sideCondition U).H = U.card := by
      change Module.finrank F2 (inst.eqSpace U) = U.card
      exact finrank_eqSpace hlegitU
    have hWHrank := Submodule.finrank_sup_add_finrank_inf_eq
      (W U) (inst.sideCondition U).H
    rw [hWH U, hWbot U, finrank_bot] at hWHrank
    omega
  have hqk : q ≤ k := by omega
  have hq2k : q ≤ 2 * k := by omega
  have hwindow : ∀ U ∈ Good,
      α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (inst.varSpace U))
          (fun Q => if blockLucky U (blockSupportFilter (S U) (F' U)) C Q
            then (1 : ℝ) else 0) := by
    intro U hU
    have hMainWindow := hMainAt U (hGood U hU) (W U) (hWH U) (hWbot U)
      (S U) (F' U) (hAssign' U hU) (hWrank U hU) hqk hq2k
    have hcardU : U.card = k := card_of_mem_legitTuples (hGood U hU)
    rw [hcardU] at hMainWindow
    simpa [hcardU] using hMainWindow
  have haEvent : ∀ U ∈ Good, α ell / 2 ≤
      adviceEventExp inst β q U
        (fun Q =>
          (blockLucky U (blockSupportFilter (S U) (F' U)) C Q ∧
            Smooth inst β ell k U Q) ∧
            (Q : Submodule F2 (Space ι)) ⊓
              (inst.sideCondition U).H = ⊥) := by
    by_cases hq0 : q = 0
    · subst q
      exact adviceEventExp_ge_of_uniformLucky_numeric_zero
        (inst := inst) (β := β) (ell := ell) (k := k)
        (C := C) (a := α ell) hβ0 hβ1 S F' Good hGood
        hαell (hα ell).2 hell1 hellk hβell hscaleHalf hPow hwindow
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
      have hformula' : α ell / 2 ≤
          kmsAdviceEventFormula (α ell) β q k k := by
        simpa [kmsAdviceEventFormula] using hformula
      have hqell' : q ≤ ell - 1 := by omega
      exact adviceEventExp_ge_of_uniformLucky_numeric
        (inst := inst) (β := β) (ell := ell) (q := q) (k := k)
        (C := C) (a := α ell) hβ0 hβ1 S F' Good hGood
        hq1 hqell' hell1 hellk hβell hwindow hformula'
  have ha0 : 0 ≤ α ell / 2 := by positivity
  have hqk' : q < k := by omega
  have hpow_lt : (2 : ℝ) ^ q < 2 ^ k := by
    exact pow_lt_pow_right₀ (by norm_num) hqk'
  have hratio : (2 : ℝ) ^ q / 2 ^ k < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    simpa using hpow_lt
  have hfactor : 0 < 1 - (2 : ℝ) ^ q / 2 ^ k := by linarith
  have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
  have hpositive :
      0 < (δ / 2) *
        ((α ell / 2) * (C / 4) *
          (1 - (2 : ℝ) ^ q / 2 ^ k)) *
        (C / (8 * (j : ℝ))) := by
    positivity
  obtain ⟨i, hi⟩ := exists_luckySmooth_points_strategy
    (inst := inst) (β := β) (j := j) (ell := ell) (q := q) (k := k)
    (d := δ / 2) (C := C) (a := α ell / 2)
    hβ0 hβ1 S F' hF hcard hjpos hC0 hC1 hqell hellk hden Good hGood
    (by positivity) hGoodDensity herrorGood ha0 haEvent hlegit
  refine ⟨spanAdviceStrategyFirst
      (fun U Q => blockLuckyStrategyFirst
        (fun U v => blockSupportFilter (S U) (F' U) v) C U Q),
    spanAdviceStrategySecond
      (coordinateDecodedAnswerStrategySecond
        (decodedAnswerCount j C) S F' (C / 4) i), hpositive, ?_⟩
  exact hi

open Classical in
/-- The points-game lower bound for a fixed `(j, δ)` coloring, assuming `GrassmannMain2`: there
are parameters `q`, `C`, `α` and thresholds `ell₀`, `θ`, `k₀`, `n₀` such that, whenever
`ell ≥ ell₀`, `k ≥ k₀`, `n₀ ≤ 2k` and `√β · k^{1/4} ≤ θ`, some pair of strategies has
`pointsValue` at least `(δ/2) · (α ell / 2) · (C/4) · (1 - 2^q / 2^k) · C / (8j) > 0`.

The source-family theorems use `exists_points_strategy_of_fixed_parameters_at` instead, so that
the source size can be chosen before the coloring is given. -/
theorem exists_points_strategy_of_jDeltaColoring_of_GrassmannMain2_numeric
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {β : ℝ} {j ell k : ℕ} {δ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hell : 1 ≤ ell)
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    (hj : 1 ≤ j) (hδ : 0 < δ)
    (hlegit : (legitTuples inst k).Nonempty) :
    ∃ q : ℕ, ∃ C : ℝ, ∃ α : ℕ → ℝ, ∃ ell₀ : ℕ,
      ∃ θ : ℝ, ∃ k₀ : ℕ, ∃ n₀ : ℕ,
        0 < C ∧ C < 1 ∧ (∀ ell', 0 < α ell' ∧ α ell' ≤ 1) ∧
        0 < θ ∧
        (ell₀ ≤ ell →
          k₀ ≤ k →
          n₀ ≤ 2 * k →
          Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
          ∃ s₁ : Finset E → Advice ι q → Space ι,
            ∃ s₂ : Finset ι → Advice ι q → Space ι,
              0 < (δ / 2) *
                  ((α ell / 2) * (C / 4) *
                    (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                  (C / (8 * (j : ℝ))) ∧
                (δ / 2) *
                    ((α ell / 2) * (C / 4) *
                      (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                  (C / (8 * (j : ℝ))) ≤
                  pointsValue inst β q k s₁ s₂) := by
  have hδhalf : 0 < δ / 2 := by linarith
  obtain ⟨q, C, hC0, hC1, α, hα, ellMain, hMainN⟩ :=
    exists_commonGrassmann_blockLuckyWindow
      (hMain2 := hMain2) (inst := inst) (j := j) (k := k)
      (δ := δ / 2) hj hδhalf
  obtain ⟨ell₀, θ, k₀, n₀, hθ, hstrategy⟩ :=
    exists_points_strategy_of_fixedGrassmann_parameters
      (q := q) (C := C) (α := α) (ellMain := ellMain)
      hC0 hC1 hα hMainN hβ0 hβ1 hthin Assigned F hell hColor hj hδ hlegit
  exact ⟨q, C, α, ell₀, θ, k₀, n₀, hC0, hC1, hα, hθ, hstrategy⟩

end
end OuterPoints
end UniqueGames.KMS
