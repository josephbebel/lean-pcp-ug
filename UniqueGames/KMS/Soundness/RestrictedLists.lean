import UniqueGames.KMS.Outer.Points
import UniqueGames.KMS.Block.Game
import Mathlib.Tactic

/-!
# KMS: restricted lists and their transport to coordinate spaces

In the soundness analysis of the Khot–Minzer–Safra (KMS) reduction the second prover reads the
lists of the first prover restricted to an `ell`-space `L`. This file defines the restricted list
`ambientRestrictedList S V F L`, read off one assigned parent `a` with `a.L = L` (an *eligible*
parent: assigned, with `a.L = L` and `coordSpace V` inside its variable space), and its transport
`coordinateRestrictedListAssignment` to the coordinate space `coordSpace V`. It shows that the
restricted list does not depend on the parent chosen, given the covariance condition
`blockRestrictedListCovariance`, and that restriction and transport preserve list sizes.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open DKKMS
open DKKMS.ThreeLin

open Grassmann Boolean

universe u v

variable {ι : Type u} [DecidableEq ι] [Fintype ι]
variable {E : Type v} [DecidableEq E] [Fintype E]
variable {k : ℕ}

/-- The canonical linear equivalence from a coordinate-space subspace to its
ambient image. -/
def coordSpaceAmbientEquiv {ell : ℕ} {V : Finset ι}
    (K : GrVertex ell (coordSpace V)) :
    (K : Submodule F2 (coordSpace V)) ≃ₗ[F2]
      ((blockAmbientVertex K : GrVertex ell (Space ι)) :
        Submodule F2 (Space ι)) := by
  change (K : Submodule F2 (coordSpace V)) ≃ₗ[F2]
    (K : Submodule F2 (coordSpace V)).map (coordSpace V).subtype
  let hMle :
      (K : Submodule F2 (coordSpace V)).map (coordSpace V).subtype ≤
        coordSpace V :=
    Submodule.map_subtype_le _ _
  have hcomap :
      Submodule.comap (coordSpace V).subtype
          ((K : Submodule F2 (coordSpace V)).map (coordSpace V).subtype) =
        (K : Submodule F2 (coordSpace V)) :=
    Submodule.comap_map_eq_of_injective
      (coordSpace V).injective_subtype _
  exact (LinearEquiv.ofEq _ _ hcomap.symm).trans
    (Submodule.comapSubtypeEquivOfLe hMle)

/-- Push an ambient local-function list back to a list on a coordinate-space
Grassmann vertex. -/
noncomputable def ambientListToCoordSpace {ell : ℕ} {V : Finset ι}
    (A : ∀ L : GrVertex ell (Space ι),
      Finset (LocalFun (L : Submodule F2 (Space ι)))) :
    ListAssignment ell (coordSpace V) :=
  fun K => by
    classical
    exact (A (blockAmbientVertex K)).image (fun f =>
      f.comp (coordSpaceAmbientEquiv K).toLinearMap)

omit [DecidableEq ι] [Fintype ι] in
/-- Membership in the transported coordinate-space list is exactly
membership of the corresponding ambient restriction. -/
theorem ambientListToCoordSpace_mem_globalRes_iff
    {ell : ℕ} {V : Finset ι}
    (A : ∀ L : GrVertex ell (Space ι),
      Finset (LocalFun (L : Submodule F2 (Space ι))))
    (K : GrVertex ell (coordSpace V))
    (G : Space ι →ₗ[F2] F2) :
    globalRes G (blockAmbientVertex K) ∈ A (blockAmbientVertex K) ↔
      globalRes (globalRes G (coordSpace V))
          (K : Submodule F2 (coordSpace V)) ∈
        ambientListToCoordSpace (V := V) A K := by
  classical
  unfold ambientListToCoordSpace
  constructor
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨globalRes G (blockAmbientVertex K), h, ?_⟩
    apply LinearMap.ext
    intro x
    rfl
  · intro h
    obtain ⟨f, hf, hEq⟩ := Finset.mem_image.mp h
    have hfEq : f = globalRes G (blockAmbientVertex K) := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := (coordSpaceAmbientEquiv K).surjective y
      have hx := congrArg
        (fun z : LocalFun (K : Submodule F2 (coordSpace V)) => z x) hEq
      have hxeq : ((coordSpaceAmbientEquiv K) x : Space ι) = (x : Space ι) := rfl
      simpa [hxeq] using hx
    simpa [hfEq] using hf

omit [DecidableEq E] [Fintype E] in
/-- Restricting a side-respecting color to its complementary `L` is injective,
so the paper's restricted list keeps the original list cardinality. -/
theorem aVertex_restrictedList_card
    {inst : ThreeLin ι E} {ell : ℕ} {a : AVertex inst k ell}
    (F : Finset (BlockColor inst ell k a.U (aVertexBlockVertex a))) :
    (aVertex_restrictedList a (le_refl a.L) F).card = F.card := by
  classical
  unfold aVertex_restrictedList
  apply Finset.card_image_of_injective
  intro f g h
  apply Subtype.ext
  have hf :
      aVertex_sideFunEquiv a
          (resLE (le_sup_left : a.L ≤ a.span) f.1) = f := by
    exact (aVertex_sideFunEquiv a).apply_symm_apply f
  have hg :
      aVertex_sideFunEquiv a
          (resLE (le_sup_left : a.L ≤ a.span) g.1) = g := by
    exact (aVertex_sideFunEquiv a).apply_symm_apply g
  rw [← hf, ← hg]
  congr

omit [DecidableEq E] [Fintype E] in
/-- The same cardinality statement with an explicitly equal ambient domain. -/
theorem aVertex_restrictedList_card_of_eq
    {inst : ThreeLin ι E} {ell : ℕ}
    {a : AVertex inst k ell} {D : Submodule F2 (Space ι)}
    (hDa : D ≤ a.L) (hD : D = a.L)
    (F : Finset (BlockColor inst ell k a.U (aVertexBlockVertex a))) :
    (aVertex_restrictedList a hDa F).card = F.card := by
  subst D
  exact aVertex_restrictedList_card F

/-- A support for block lists: for each equation tuple `U`, the finite set of block vertices over
`U` that are assigned. It separates the assigned vertices from the total list map. -/
abbrev BlockSupport
    {inst : ThreeLin ι E} (ell k : ℕ) : Type _ :=
  ∀ U : Finset E, Finset (BlockVertex inst ell k U)

/-- Covariance of the block lists `F` under the block-color bijections between parents with a
common `L`: for assigned `a`, `b` with `a.L = b.L`, a color lies in the list of `a` if and only if
its image under `blockOneToOneColorEquiv` lies in the list of `b`. This is the local form of the
one-to-one clause of a coloring of the block game. -/
def blockOneToOneCovariance
    {inst : ThreeLin ι E} {ell : ℕ}
    (hthin : inst.PairwiseThin)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) : Prop :=
  ∀ {a b : AVertex inst k ell} (hL : a.L = b.L),
    aVertexBlockVertex a ∈ S a.U →
    aVertexBlockVertex b ∈ S b.U → ∀ f,
    f ∈ F a.U (aVertexBlockVertex a) ↔
      blockOneToOneColorEquiv hthin (blockOneToOne_of_common_L hL) f ∈
        F b.U (aVertexBlockVertex b)

/-- Equality of restricted lists at a common `L`: for assigned `a`, `b` with `a.L = b.L` and every
`D ≤ a.L`, the lists of `a` and `b` restricted to `D` coincide. This is the list-level fact used by
the soundness averages; unlike `blockOneToOneCovariance` it does not mention the color
bijection. -/
def blockRestrictedListCovariance
    {inst : ThreeLin ι E} {ell : ℕ}
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) : Prop :=
  ∀ {a b : AVertex inst k ell} (hL : a.L = b.L)
    {D : Submodule F2 (Space ι)} (hDa : D ≤ a.L),
    aVertexBlockVertex a ∈ S a.U →
    aVertexBlockVertex b ∈ S b.U →
    aVertex_restrictedList a hDa (F a.U (aVertexBlockVertex a)) =
      aVertex_restrictedList b
        (by rw [← hL]; exact hDa)
        (F b.U (aVertexBlockVertex b))

/-- The ambient restricted list `F_V[L]`: the list of an eligible parent `a` (assigned, with
`a.L = L` and `coordSpace V ≤ varSpace a.U`), restricted to `L`; empty when there is no eligible
parent. The parent is chosen with `Classical.choose`. -/
noncomputable def ambientRestrictedList
    {inst : ThreeLin ι E} {ell : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (L : GrVertex ell (Space ι)) :
    Finset (LocalFun (L : Submodule F2 (Space ι))) := by
  classical
  by_cases h : ∃ a : AVertex inst k ell,
      a.L = (L : Submodule F2 (Space ι)) ∧
        coordSpace V ≤ inst.varSpace a.U ∧
        aVertexBlockVertex a ∈ S a.U
  · let a : AVertex inst k ell := Classical.choose h
    let ha := Classical.choose_spec h
    let hDa : (L : Submodule F2 (Space ι)) ≤ a.L := by
      rw [ha.1]
    exact aVertex_restrictedList a hDa
      (F a.U (aVertexBlockVertex a))
  · exact ∅

omit [Fintype E] in
/-- Two lists over parents `a`, `b` with a common `L` that correspond under the block-color
bijection `blockOneToOneColorEquiv` have the same restriction to every `D ≤ L`. -/
theorem aVertex_restrictedList_eq_of_blockOneToOne_common_L
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    {a b : AVertex inst k ell} (hL : a.L = b.L)
    {D : Submodule F2 (Space ι)} (hDa : D ≤ a.L) (hDb : D ≤ b.L)
    (F_a : Finset (BlockColor inst ell k a.U (aVertexBlockVertex a)))
    (F_b : Finset (BlockColor inst ell k b.U (aVertexBlockVertex b)))
    (hF : ∀ f, f ∈ F_a ↔
      blockOneToOneColorEquiv hthin (blockOneToOne_of_common_L hL) f ∈ F_b) :
    aVertex_restrictedList a hDa F_a =
      aVertex_restrictedList b hDb F_b := by
  classical
  let hAB : a.L ≤ b.L := by rw [hL]
  let e := blockOneToOneColorEquiv hthin (blockOneToOne_of_common_L hL)
  have hF' : ∀ f, f ∈ F_a ↔ e f ∈ F_b := by
    simpa [e] using hF
  have hcommon (f : BlockColor inst ell k a.U (aVertexBlockVertex a)) :
      resLE (le_sup_left : a.L ≤ a.span) f.1 =
        resLE (hAB.trans (le_sup_left : b.L ≤ b.span)) (e f).1 := by
    simpa [aVertexBlockVertex, e] using
      (blockOneToOneColorEquiv_resLE_eq_of_common_L hthin hL f)
  have hrestriction (f : BlockColor inst ell k a.U (aVertexBlockVertex a)) :
      resLE (hDa.trans (le_sup_left : a.L ≤ a.span)) f.1 =
        resLE (hDb.trans (le_sup_left : b.L ≤ b.span)) (e f).1 := by
    calc
      resLE (hDa.trans (le_sup_left : a.L ≤ a.span)) f.1 =
          resLE hDa
            (resLE (le_sup_left : a.L ≤ a.span) f.1) := by
        simpa [aVertexBlockVertex] using
          (resLE_trans hDa (le_sup_left : a.L ≤ a.span) f.1).symm
      _ = resLE hDa
          (resLE (hAB.trans (le_sup_left : b.L ≤ b.span)) (e f).1) := by
        rw [hcommon]
      _ = resLE (hDa.trans (hAB.trans
          (le_sup_left : b.L ≤ b.span))) (e f).1 := by
        simpa [aVertexBlockVertex] using
          (resLE_trans hDa (hAB.trans (le_sup_left : b.L ≤ b.span)) (e f).1)
      _ = resLE (hDb.trans (le_sup_left : b.L ≤ b.span)) (e f).1 := by
        congr 1
  unfold aVertex_restrictedList
  ext g
  constructor
  · intro hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, hfg⟩
    refine Finset.mem_image.mpr ⟨e f, (hF' f).1 hf, ?_⟩
    calc
      resLE (hDb.trans
          (le_sup_left : b.L ≤ (aVertexBlockVertex b).1)) (e f).1 =
          resLE (hDa.trans
            (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) f.1 :=
        (by simpa [aVertexBlockVertex] using (hrestriction f).symm)
      _ = g := hfg
  · intro hg
    rcases Finset.mem_image.mp hg with ⟨g', hg', hgg'⟩
    obtain ⟨f, hfe⟩ := e.surjective g'
    have hf : f ∈ F_a := (hF' f).2 (by rw [hfe]; exact hg')
    refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
    calc
      resLE (hDa.trans
          (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) f.1 =
          resLE (hDb.trans
            (le_sup_left : b.L ≤ (aVertexBlockVertex b).1)) (e f).1 :=
        (by simpa [aVertexBlockVertex] using hrestriction f)
      _ = resLE (hDb.trans
          (le_sup_left : b.L ≤ (aVertexBlockVertex b).1)) g'.1 := by
        rw [hfe]
      _ = g := hgg'

omit [Fintype E] in
/-- The `FoldRel` matching condition implies `blockRestrictedListCovariance`: the lists of two
assigned parents with a common `L` have the same restriction to every `D ≤ L`. -/
theorem blockRestrictedListCovariance_of_foldRel
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ S a.U →
      aVertexBlockVertex b ∈ S b.U → ∀ f,
      f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b)) :
    blockRestrictedListCovariance S F := by
  intro a b hL D hDa ha hb
  have hDb : D ≤ b.L := by
    rw [← hL]
    exact hDa
  have hrel : FoldRel a b := by
    unfold FoldRel
    rw [hL]
  exact aVertex_restrictedList_eq_of_oneToOne hthin hrel hDa hDb
    (F a.U (aVertexBlockVertex a))
    (F b.U (aVertexBlockVertex b)) (hF hrel ha hb)

omit [Fintype E] in
/-- `blockOneToOneCovariance` implies `blockRestrictedListCovariance`, without choosing a
`FoldRel` witness. -/
theorem blockRestrictedListCovariance_of_blockOneToOneCovariance
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hCov : blockOneToOneCovariance hthin S F) :
    blockRestrictedListCovariance S F := by
  intro a b hL D hDa ha hb
  have hDb : D ≤ b.L := by
    rw [← hL]
    exact hDa
  exact aVertex_restrictedList_eq_of_blockOneToOne_common_L hthin hL hDa hDb
    (F a.U (aVertexBlockVertex a))
    (F b.U (aVertexBlockVertex b)) (hCov hL ha hb)

omit [DecidableEq E] [Fintype E] in
/-- Under `blockRestrictedListCovariance`, the ambient restricted list at `L` equals the restricted
list of every eligible parent. -/
theorem ambientRestrictedList_eq_of_parent_of_restrictedListCovariance
    {inst : ThreeLin ι E} {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hCov : blockRestrictedListCovariance S F)
    {L : GrVertex ell (Space ι)} {a : AVertex inst k ell}
    (hLa : a.L = (L : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U) :
    ambientRestrictedList S V F L =
      aVertex_restrictedList a
        (by rw [hLa])
        (F a.U (aVertexBlockVertex a)) := by
  classical
  let hExists : ∃ a : AVertex inst k ell,
      a.L = (L : Submodule F2 (Space ι)) ∧
        coordSpace V ≤ inst.varSpace a.U ∧
        aVertexBlockVertex a ∈ S a.U :=
    ⟨a, hLa, hVa, hSa⟩
  let b : AVertex inst k ell := Classical.choose hExists
  have hb := Classical.choose_spec hExists
  have hLb : b.L = (L : Submodule F2 (Space ι)) := hb.1
  have hDb : (L : Submodule F2 (Space ι)) ≤ b.L := by
    rw [hLb]
  have hDa : (L : Submodule F2 (Space ι)) ≤ a.L := by
    rw [hLa]
  have hLba : b.L = a.L := hLb.trans hLa.symm
  have hlist := hCov hLba hDb hb.2.2 hSa
  simpa [ambientRestrictedList, hExists] using hlist

omit [Fintype E] in
/-- Under `blockOneToOneCovariance`, the ambient restricted list at `L` equals the restricted list
of every eligible parent. -/
theorem ambientRestrictedList_eq_of_parent_of_blockOneToOne_common_L
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hCov : blockOneToOneCovariance hthin S F)
    {L : GrVertex ell (Space ι)} {a : AVertex inst k ell}
    (hLa : a.L = (L : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U) :
    ambientRestrictedList S V F L =
      aVertex_restrictedList a
        (by rw [hLa])
        (F a.U (aVertexBlockVertex a)) := by
  have hList : blockRestrictedListCovariance S F :=
    blockRestrictedListCovariance_of_blockOneToOneCovariance
      hthin S F hCov
  exact ambientRestrictedList_eq_of_parent_of_restrictedListCovariance
    V S F hList hLa hVa hSa

omit [Fintype E] in
/-- Under the `FoldRel` matching condition `hF`, the ambient restricted list at `L` equals the
restricted list of every eligible parent. -/
theorem ambientRestrictedList_eq_of_parent
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ S a.U →
      aVertexBlockVertex b ∈ S b.U →
      ∀ f, f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    {L : GrVertex ell (Space ι)} {a : AVertex inst k ell}
    (hLa : a.L = (L : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U) :
    ambientRestrictedList S V F L =
      aVertex_restrictedList a
        (by rw [hLa])
        (F a.U (aVertexBlockVertex a)) := by
  classical
  let hExists : ∃ a : AVertex inst k ell,
      a.L = (L : Submodule F2 (Space ι)) ∧
        coordSpace V ≤ inst.varSpace a.U ∧
        aVertexBlockVertex a ∈ S a.U :=
    ⟨a, hLa, hVa, hSa⟩
  let b : AVertex inst k ell := Classical.choose hExists
  have hb := Classical.choose_spec hExists
  have hLb : b.L = (L : Submodule F2 (Space ι)) := hb.1
  have hDb : (L : Submodule F2 (Space ι)) ≤ b.L := by
    rw [hLb]
  have hDa : (L : Submodule F2 (Space ι)) ≤ a.L := by
    rw [hLa]
  have hrel : FoldRel b a := by
    unfold FoldRel
    rw [hLb, hLa]
  have hlist := aVertex_restrictedList_eq_of_oneToOne
    hthin hrel hDb hDa
      (F b.U (aVertexBlockVertex b))
      (F a.U (aVertexBlockVertex a))
      (hF hrel hb.2.2 hSa)
  simpa [ambientRestrictedList, hExists] using hlist

omit [Fintype E] in
/-- Every eligible parent gives the chosen list its original prescribed size. -/
theorem ambientRestrictedList_card_of_parent
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ S a.U →
      aVertexBlockVertex b ∈ S b.U →
      ∀ f, f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    {L : GrVertex ell (Space ι)} {a : AVertex inst k ell}
    (hLa : a.L = (L : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U) :
    (ambientRestrictedList S V F L).card =
      (F a.U (aVertexBlockVertex a)).card := by
  rw [ambientRestrictedList_eq_of_parent hthin V S F hF hLa hVa hSa]
  exact aVertex_restrictedList_card_of_eq
    (by rw [hLa]) hLa.symm (F a.U (aVertexBlockVertex a))

omit [DecidableEq ι] [Fintype ι] in
/-- The coordinate-space transport preserves the cardinality of every local
list. -/
theorem ambientListToCoordSpace_card {ell : ℕ} {V : Finset ι}
    (A : ∀ L : GrVertex ell (Space ι),
      Finset (LocalFun (L : Submodule F2 (Space ι))))
    (K : GrVertex ell (coordSpace V)) :
    (ambientListToCoordSpace (V := V) A K).card =
      (A (blockAmbientVertex K)).card := by
  classical
  unfold ambientListToCoordSpace
  apply Finset.card_image_of_injective
  intro f g h
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (coordSpaceAmbientEquiv K).surjective x
  exact congrArg (fun z : LocalFun (K : Submodule F2 (coordSpace V)) => z y) h

/-- The paper's list assignment `F_V` on the Grassmann graph of `coordSpace V`: the ambient
restricted lists `ambientRestrictedList S V F`, transported to `coordSpace V`. -/
noncomputable def coordinateRestrictedListAssignment
    {inst : ThreeLin ι E} {ell : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) :
    ListAssignment ell (coordSpace V) :=
  ambientListToCoordSpace (V := V) (fun L => ambientRestrictedList S V F L)

omit [Fintype E] in
/-- An eligible parent gives the coordinate-space list exactly the parent
list cardinality. -/
theorem coordinateRestrictedListAssignment_card_of_parent
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ S a.U →
      aVertexBlockVertex b ∈ S b.U →
      ∀ f, f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    {K : GrVertex ell (coordSpace V)} {a : AVertex inst k ell}
    (hLa : a.L = (blockAmbientVertex K : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U) :
    (coordinateRestrictedListAssignment S V F K).card =
      (F a.U (aVertexBlockVertex a)).card := by
  unfold coordinateRestrictedListAssignment
  rw [ambientListToCoordSpace_card]
  exact ambientRestrictedList_card_of_parent hthin V S F hF hLa hVa hSa

omit [Fintype E] in
theorem coordinateRestrictedListAssignment_card_le_of_parent
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ S a.U →
      aVertexBlockVertex b ∈ S b.U →
      ∀ f, f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    {K : GrVertex ell (coordSpace V)} {a : AVertex inst k ell}
    (hLa : a.L = (blockAmbientVertex K : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U)
    {j : ℕ} (hcard : (F a.U (aVertexBlockVertex a)).card ≤ j) :
    (coordinateRestrictedListAssignment S V F K).card ≤ j := by
  rw [coordinateRestrictedListAssignment_card_of_parent hthin V S F hF hLa hVa hSa]
  exact hcard

omit [Fintype E] in
/-- Membership in the coordinate-space list is exactly membership in the
parent image after restricting the same ambient functional. -/
theorem coordinateRestrictedListAssignment_mem_globalRes_iff_of_parent
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ S a.U →
      aVertexBlockVertex b ∈ S b.U →
      ∀ f, f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    {K : GrVertex ell (coordSpace V)} {a : AVertex inst k ell}
    (hLa : a.L = (blockAmbientVertex K : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U)
    (G : Space ι →ₗ[F2] F2) :
    globalRes (globalRes G (coordSpace V)) (K : Submodule F2 (coordSpace V)) ∈
        coordinateRestrictedListAssignment S V F K ↔
      globalRes G (blockAmbientVertex K) ∈
        aVertex_restrictedList a (by rw [hLa])
          (F a.U (aVertexBlockVertex a)) := by
  have hparent := ambientRestrictedList_eq_of_parent
    hthin V S F hF hLa hVa hSa
  have htransport := ambientListToCoordSpace_mem_globalRes_iff
    (A := fun L => ambientRestrictedList S V F L) K G
  constructor
  · intro h
    have hAmbient :
      globalRes G (blockAmbientVertex K) ∈
        ambientRestrictedList S V F (blockAmbientVertex K) := by
      apply htransport.mpr
      simpa [coordinateRestrictedListAssignment] using h
    rw [hparent] at hAmbient
    exact hAmbient
  · intro h
    apply htransport.mp
    rw [hparent]
    exact h

omit [Fintype E] in
/-- An eligible parent and an ambient block-list witness produce a coordinate
space list witness for the same global functional. -/
theorem coordinateRestrictedListAssignment_mem_globalRes_of_parent
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ S a.U →
      aVertexBlockVertex b ∈ S b.U →
      ∀ f, f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    {K : GrVertex ell (coordSpace V)} {a : AVertex inst k ell}
    (hLa : a.L = (blockAmbientVertex K : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U)
    (G : Space ι →ₗ[F2] F2)
    (f : BlockColor inst ell k a.U (aVertexBlockVertex a))
    (hf : f ∈ F a.U (aVertexBlockVertex a))
    (hf_eq : f.1 = globalRes G (aVertexBlockVertex a).1) :
    globalRes (globalRes G (coordSpace V))
        (K : Submodule F2 (coordSpace V)) ∈
      coordinateRestrictedListAssignment S V F K := by
  classical
  apply (coordinateRestrictedListAssignment_mem_globalRes_iff_of_parent
    hthin V S F hF hLa hVa hSa G).2
  unfold aVertex_restrictedList
  refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
  rw [hf_eq]
  have hDa : (blockAmbientVertex K : Submodule F2 (Space ι)) ≤ a.L := by
    rw [hLa]
  exact resLE_globalRes
    (hDa.trans (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) G

omit [Fintype E] in
/-- If the restriction of a global functional `G` to an eligible parent lies in the parent's list,
then its restriction to `L` lies in the ambient restricted list (under the `FoldRel` matching
condition). -/
theorem ambientRestrictedList_mem_globalRes_of_parent
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ S a.U →
      aVertexBlockVertex b ∈ S b.U →
      ∀ f, f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    {L : GrVertex ell (Space ι)} {a : AVertex inst k ell}
    (hLa : a.L = (L : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U)
    (G : Space ι →ₗ[F2] F2)
    (f : BlockColor inst ell k a.U (aVertexBlockVertex a))
    (hf : f ∈ F a.U (aVertexBlockVertex a))
    (hf_eq : f.1 = globalRes G (aVertexBlockVertex a).1) :
    globalRes G (L : Submodule F2 (Space ι)) ∈ ambientRestrictedList S V F L := by
  classical
  rw [ambientRestrictedList_eq_of_parent hthin V S F hF hLa hVa hSa]
  unfold aVertex_restrictedList
  refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
  rw [hf_eq]
  have hDa : (L : Submodule F2 (Space ι)) ≤ a.L := by
    rw [hLa]
  exact resLE_globalRes
    (hDa.trans (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) G

omit [Fintype E] in
/-- `ambientRestrictedList_mem_globalRes_of_parent` under `blockOneToOneCovariance` instead of the
`FoldRel` matching condition. -/
theorem ambientRestrictedList_mem_globalRes_of_parent_of_blockOneToOne_common_L
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hCov : blockOneToOneCovariance hthin S F)
    {L : GrVertex ell (Space ι)} {a : AVertex inst k ell}
    (hLa : a.L = (L : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U)
    (G : Space ι →ₗ[F2] F2)
    (f : BlockColor inst ell k a.U (aVertexBlockVertex a))
    (hf : f ∈ F a.U (aVertexBlockVertex a))
    (hf_eq : f.1 = globalRes G (aVertexBlockVertex a).1) :
    globalRes G (L : Submodule F2 (Space ι)) ∈
      ambientRestrictedList S V F L := by
  classical
  rw [ambientRestrictedList_eq_of_parent_of_blockOneToOne_common_L
    hthin V S F hCov hLa hVa hSa]
  unfold aVertex_restrictedList
  refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
  rw [hf_eq]
  have hDa : (L : Submodule F2 (Space ι)) ≤ a.L := by
    rw [hLa]
  exact resLE_globalRes
    (hDa.trans (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) G

omit [DecidableEq E] [Fintype E] in
/-- `ambientRestrictedList_mem_globalRes_of_parent` under `blockRestrictedListCovariance`. -/
theorem ambientRestrictedList_mem_globalRes_of_parent_of_restrictedListCovariance
    {inst : ThreeLin ι E} {ell : ℕ}
    (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hCov : blockRestrictedListCovariance S F)
    {L : GrVertex ell (Space ι)} {a : AVertex inst k ell}
    (hLa : a.L = (L : Submodule F2 (Space ι)))
    (hVa : coordSpace V ≤ inst.varSpace a.U)
    (hSa : aVertexBlockVertex a ∈ S a.U)
    (G : Space ι →ₗ[F2] F2)
    (f : BlockColor inst ell k a.U (aVertexBlockVertex a))
    (hf : f ∈ F a.U (aVertexBlockVertex a))
    (hf_eq : f.1 = globalRes G (aVertexBlockVertex a).1) :
    globalRes G (L : Submodule F2 (Space ι)) ∈
      ambientRestrictedList S V F L := by
  classical
  rw [ambientRestrictedList_eq_of_parent_of_restrictedListCovariance
    V S F hCov hLa hVa hSa]
  unfold aVertex_restrictedList
  refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
  rw [hf_eq]
  have hDa : (L : Submodule F2 (Space ι)) ≤ a.L := by
    rw [hLa]
  exact resLE_globalRes
    (hDa.trans (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) G

omit [DecidableEq E] [Fintype E] in
/-- Every ambient restricted list obeys the prescribed block-list size bound.
The list is empty when no eligible parent exists; otherwise its restriction
map is injective and the chosen parent's list supplies the bound. -/
theorem ambientRestrictedList_card_le
    {inst : ThreeLin ι E} {ell : ℕ} (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    {j : ℕ}
    (hcard : ∀ (U : Finset E) (v : BlockVertex inst ell k U),
      v ∈ S U → (F U v).card ≤ j)
    {L : GrVertex ell (Space ι)} :
    (ambientRestrictedList S V F L).card ≤ j := by
  classical
  unfold ambientRestrictedList
  split
  · next h =>
    let a : AVertex inst k ell := Classical.choose h
    let ha := Classical.choose_spec h
    have hDa : (L : Submodule F2 (Space ι)) ≤ a.L := by
      rw [ha.1]
    have himage := aVertex_restrictedList_card_of_eq hDa ha.1.symm
      (F a.U (aVertexBlockVertex a))
    have hcard' :
      (aVertex_restrictedList a hDa
          (F a.U (aVertexBlockVertex a))).card ≤ j := by
      rw [himage]
      exact hcard a.U (aVertexBlockVertex a) ha.2.2
    simpa [a, ha] using hcard'
  · next h =>
    simp

omit [DecidableEq E] [Fintype E] in
/-- The coordinate-space restricted list assignment inherits the uniform
`j` bound from every assigned ambient block list. -/
theorem coordinateRestrictedListAssignment_card_le
    {inst : ThreeLin ι E} {ell : ℕ} (V : Finset ι)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    {j : ℕ}
    (hcard : ∀ (U : Finset E) (v : BlockVertex inst ell k U),
      v ∈ S U → (F U v).card ≤ j)
    (K : GrVertex ell (coordSpace V)) :
    (coordinateRestrictedListAssignment S V F K).card ≤ j := by
  unfold coordinateRestrictedListAssignment
  rw [ambientListToCoordSpace_card]
  exact ambientRestrictedList_card_le V S F hcard

end OuterPoints
end UniqueGames.KMS
