import UniqueGames.KMS.Block.Realization
import UniqueGames.DKKMS.Soundness.FoldedBridge

/-!
# Fixed-alphabet constraints of the global block game

This file attaches constraints over the common alphabet `Fin (2 ^ ell)` to the edges between
global block vertices in the Khot–Minzer–Safra construction. Each global block vertex carries a
chosen explicit witness (`globalBlockWitness`); on a 1-to-1 edge the color correspondence is the
change of coordinates within the common folded class of the two witnesses, which makes it
canonical (`globalBlockOneToOneColorEquivCanonical`) and closed under inverses and composition.
On a 2-to-2 edge the constraint is given by the two projections of the witnesses to
`Fin (2 ^ (ell - 1))`.

## Main results

* `globalBlockOneToOneConstraint`, `globalBlockTwoToTwoConstraint`: the constraints, both valid.
* `accepts_globalBlockOneToOneConstraint_iff`, `accepts_globalBlockTwoToTwoConstraint_iff`: a
  pair of labels is accepted exactly when the corresponding dependent block colors agree.
-/

namespace UniqueGames.KMS
namespace OuterPoints

noncomputable section

open scoped BigOperators
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Grassmann.Pseudorandom
open UniqueGames.KMS.TransitiveGame Boolean Grassmann

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
variable {k : ℕ}

/-- The side-color coordinates of an explicit vertex in its folded class. -/
noncomputable def aVertexFoldedColorEquiv
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (a : AVertex inst k ell) (c : FoldedVertex hthin k ell)
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) :
    aVertexSideColor a ≃ LocalFun c.repSpace := by
  let eUnfold : LocalFun c.repSpace ≃ LocalFun a.L :=
    Equiv.ofBijective (fun σ => FoldedVertex.unfold σ ha)
      (FoldedEdge.unfold_bijective ha)
  exact (aVertex_sideFunEquiv a).symm.trans eUnfold.symm

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem aVertexFoldedColorEquiv_transport
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    {a : AVertex inst k ell} {c d : FoldedVertex hthin k ell}
    (hc : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c)
    (hd : (FoldedVertex.mk a : FoldedVertex hthin k ell) = d)
    (hcd : c = d) :
    (aVertexFoldedColorEquiv hthin a c hc).trans
        (Equiv.cast (congrArg
    (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) hcd)) =
      aVertexFoldedColorEquiv hthin a d hd := by
  classical
  let eC : LocalFun c.repSpace ≃ LocalFun a.L :=
    Equiv.ofBijective (fun σ => FoldedVertex.unfold σ hc)
      (FoldedEdge.unfold_bijective hc)
  let eD : LocalFun d.repSpace ≃ LocalFun a.L :=
    Equiv.ofBijective (fun σ => FoldedVertex.unfold σ hd)
      (FoldedEdge.unfold_bijective hd)
  have hC : aVertexFoldedColorEquiv hthin a c hc =
      (aVertex_sideFunEquiv a).symm.trans eC.symm := by
    rfl
  have hD : aVertexFoldedColorEquiv hthin a d hd =
      (aVertex_sideFunEquiv a).symm.trans eD.symm := by
    rfl
  have hUnfold (σ : LocalFun c.repSpace) :
      FoldedVertex.unfold σ hc =
        FoldedVertex.unfold
          (Equiv.cast (congrArg
            (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) hcd) σ) hd := by
    let σfun : ∀ q : FoldedVertex hthin k ell, LocalFun q.repSpace :=
      fun q => if hq : q = c then
        Equiv.cast (congrArg
          (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) hq.symm) σ
      else 0
    have h := unfold_congr_class hcd σfun hc hd
    simpa [σfun, hcd] using h
  rw [hC, hD]
  apply Equiv.ext
  intro f
  change Equiv.cast (congrArg
      (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) hcd)
      (eC.symm ((aVertex_sideFunEquiv a).symm f)) =
    eD.symm ((aVertex_sideFunEquiv a).symm f)
  apply eD.injective
  calc
    eD (Equiv.cast (congrArg
        (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) hcd)
        (eC.symm ((aVertex_sideFunEquiv a).symm f))) =
        FoldedVertex.unfold
          (Equiv.cast (congrArg
            (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) hcd)
            (eC.symm ((aVertex_sideFunEquiv a).symm f))) hd := rfl
    _ = FoldedVertex.unfold
          (eC.symm ((aVertex_sideFunEquiv a).symm f)) hc :=
      (hUnfold (eC.symm ((aVertex_sideFunEquiv a).symm f))).symm
    _ = eC (eC.symm ((aVertex_sideFunEquiv a).symm f)) := rfl
    _ = (aVertex_sideFunEquiv a).symm f := eC.apply_symm_apply _
    _ = eD (eD.symm ((aVertex_sideFunEquiv a).symm f)) :=
      (eD.apply_symm_apply _).symm

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The explicit 1-to-1 map is the change of folded coordinates. -/
theorem aVertex_sideColorEquiv_eq_folded
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (a b : AVertex inst k ell) (hrel : FoldRel a b) :
    aVertex_sideColorEquiv hthin a b hrel =
      let c : FoldedVertex hthin k ell := FoldedVertex.mk a
      (aVertexFoldedColorEquiv hthin a c rfl).trans
        (aVertexFoldedColorEquiv hthin b c
          (FoldedVertex.mk_eq_mk_iff.2 (FoldRel.symm hrel))).symm := by
  rfl

/-- The fixed witness carried by a global block vertex. -/
noncomputable def globalBlockWitness
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) : AVertex inst k ell :=
  Classical.choose x.2.property

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem globalBlockWitness_spec
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) :
    (globalBlockWitness x).U = x.1.1 ∧
      (globalBlockWitness x).span = x.2.1 :=
  Classical.choose_spec x.2.property

/-- The folded coordinates of a dependent global block color. -/
noncomputable def globalBlockFoldedColorEquiv
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) :
    GlobalBlockColor x ≃
      LocalFun
        (FoldedVertex.repSpace
          (FoldedVertex.mk (hthin := hthin) (globalBlockWitness x))) := by
  let a := globalBlockWitness x
  let ha := globalBlockWitness_spec x
  let eColor : GlobalBlockColor x ≃ aVertexSideColor a :=
    Equiv.cast (blockColor_type_eq_of_witness x.2 a ha.1 ha.2)
  exact eColor.trans
    (aVertexFoldedColorEquiv hthin a (FoldedVertex.mk (hthin := hthin) a) rfl)

/-- Transport two folded-coordinate alphabets across an equality of folded
classes. -/
noncomputable def foldedColorTransport
    {inst : ThreeLin ι E} {ell : ℕ} {A B : Type*}
    {hthin : inst.PairwiseThin}
    {c d : FoldedVertex hthin k ell}
    (eA : A ≃ LocalFun c.repSpace) (eB : B ≃ LocalFun d.repSpace)
    (h : c = d) : A ≃ B :=
  eA.trans
    ((Equiv.cast
        (congrArg (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) h)).trans eB.symm)

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem foldedColorTransport_symm
    {inst : ThreeLin ι E} {ell : ℕ} {A B : Type*}
    {hthin : inst.PairwiseThin}
    {c d : FoldedVertex hthin k ell}
    (eA : A ≃ LocalFun c.repSpace) (eB : B ≃ LocalFun d.repSpace)
    (h : c = d) :
    foldedColorTransport eB eA h.symm =
      (foldedColorTransport eA eB h).symm := by
  cases h
  simp [foldedColorTransport]

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem foldedColorTransport_comp
    {inst : ThreeLin ι E} {ell : ℕ} {A B C : Type*}
    {hthin : inst.PairwiseThin}
    {c d e : FoldedVertex hthin k ell}
    (eA : A ≃ LocalFun c.repSpace) (eB : B ≃ LocalFun d.repSpace)
    (eC : C ≃ LocalFun e.repSpace)
    {hcd : c = d} {hde : d = e} :
    (foldedColorTransport eA eB hcd).trans
        (foldedColorTransport eB eC hde) =
      foldedColorTransport eA eC (hcd.trans hde) := by
  cases hcd
  cases hde
  ext a
  simp [foldedColorTransport]

omit [DecidableEq E] [Fintype (Space ι)] in
/-- A global 1-to-1 rank edge identifies the folded classes of its witnesses. -/
theorem globalBlockWitness_foldRel
    {inst : ThreeLin ι E} {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    FoldRel (globalBlockWitness x) (globalBlockWitness y) := by
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  have hOne' :
      blockOneToOne (aVertexBlockVertex a) (aVertexBlockVertex b) := by
    change
      Module.finrank F2 (a.span ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) =
          Module.finrank F2 (b.span ⊔ inst.eqSpace a.U : Submodule F2 (Space ι)) ∧
        Module.finrank F2 (a.span ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) =
          Module.finrank F2 (a.span ⊔ b.span : Submodule F2 (Space ι))
    change
      Module.finrank F2 (x.2.1 ⊔ inst.eqSpace y.1.1 : Submodule F2 (Space ι)) =
          Module.finrank F2 (y.2.1 ⊔ inst.eqSpace x.1.1 : Submodule F2 (Space ι)) ∧
        Module.finrank F2 (x.2.1 ⊔ inst.eqSpace y.1.1 : Submodule F2 (Space ι)) =
          Module.finrank F2 (x.2.1 ⊔ y.2.1 : Submodule F2 (Space ι)) at hOne
    rw [← ha.2, ← hb.2, ← ha.1, ← hb.1] at hOne
    exact hOne
  exact foldRel_of_blockOneToOne hOne'

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- A global 2-to-2 rank edge transports to the chosen explicit witnesses. -/
theorem globalBlockWitness_twoToTwo
    {inst : ThreeLin ι E} {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    blockTwoToTwo
      (aVertexBlockVertex (globalBlockWitness x))
      (aVertexBlockVertex (globalBlockWitness y)) := by
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  change
    Module.finrank F2 (a.span ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) =
        Module.finrank F2 (b.span ⊔ inst.eqSpace a.U : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (a.span ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) + 1 =
        Module.finrank F2 (a.span ⊔ b.span : Submodule F2 (Space ι))
  change
    Module.finrank F2 (x.2.1 ⊔ inst.eqSpace y.1.1 : Submodule F2 (Space ι)) =
        Module.finrank F2 (y.2.1 ⊔ inst.eqSpace x.1.1 : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (x.2.1 ⊔ inst.eqSpace y.1.1 : Submodule F2 (Space ι)) + 1 =
        Module.finrank F2 (x.2.1 ⊔ y.2.1 : Submodule F2 (Space ι)) at hTwo
  rw [← ha.2, ← hb.2, ← ha.1, ← hb.1] at hTwo
  exact hTwo

/-- The canonical correspondence of dependent colors on a global 1-to-1 edge: the change of
folded coordinates between the witnesses of `x` and `y`, which lie in the same folded class. -/
noncomputable def globalBlockOneToOneColorEquivCanonical
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    GlobalBlockColor x ≃ GlobalBlockColor y := by
  let cx : FoldedVertex hthin k ell :=
    FoldedVertex.mk (hthin := hthin) (globalBlockWitness x)
  let cy : FoldedVertex hthin k ell :=
    FoldedVertex.mk (hthin := hthin) (globalBlockWitness y)
  have hxy : cx = cy := by
    exact FoldedVertex.mk_eq_mk_iff.2 (globalBlockWitness_foldRel hOne)
  exact foldedColorTransport
    (globalBlockFoldedColorEquiv hthin x)
    (globalBlockFoldedColorEquiv hthin y) hxy

omit [Fintype (Space ι)] in
theorem globalBlockOneToOneColorEquivCanonical_symm
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    globalBlockOneToOneColorEquivCanonical hthin
        (blockOneToOne_symm hOne) =
      (globalBlockOneToOneColorEquivCanonical hthin hOne).symm := by
  unfold globalBlockOneToOneColorEquivCanonical
  apply foldedColorTransport_symm

omit [Fintype (Space ι)] in
theorem globalBlockOneToOneColorEquivCanonical_comp
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y z : GlobalBlockVertex inst ell k}
    (hxy : blockOneToOne x.2 y.2) (hyz : blockOneToOne y.2 z.2)
    (hxz : blockOneToOne x.2 z.2) :
    (globalBlockOneToOneColorEquivCanonical hthin hxy).trans
        (globalBlockOneToOneColorEquivCanonical hthin hyz) =
      globalBlockOneToOneColorEquivCanonical hthin hxz := by
  unfold globalBlockOneToOneColorEquivCanonical
  apply foldedColorTransport_comp

omit [Fintype (Space ι)] in
theorem globalBlockOneToOneColorEquivCanonical_eq_blockOneToOneColorEquiv
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    globalBlockOneToOneColorEquivCanonical hthin hOne =
      blockOneToOneColorEquiv hthin hOne := by
  classical
  let a : AVertex inst k ell := globalBlockWitness x
  let b : AVertex inst k ell := globalBlockWitness y
  let hxa : GlobalBlockColor x = aVertexSideColor a :=
    blockColor_type_eq_of_witness x.2 a
      (globalBlockWitness_spec x).1 (globalBlockWitness_spec x).2
  let hya : GlobalBlockColor y = aVertexSideColor b :=
    blockColor_type_eq_of_witness y.2 b
      (globalBlockWitness_spec y).1 (globalBlockWitness_spec y).2
  have hrel : FoldRel a b := globalBlockWitness_foldRel hOne
  have hcd :
      (FoldedVertex.mk (hthin := hthin) a : FoldedVertex hthin k ell) =
        FoldedVertex.mk (hthin := hthin) b :=
    FoldedVertex.mk_eq_mk_iff.2 hrel
  have hfoldX :
      globalBlockFoldedColorEquiv hthin x =
        (Equiv.cast hxa).trans
          (aVertexFoldedColorEquiv hthin a
            (FoldedVertex.mk (hthin := hthin) a) rfl) := by
    rfl
  have hfoldY :
      globalBlockFoldedColorEquiv hthin y =
        (Equiv.cast hya).trans
          (aVertexFoldedColorEquiv hthin b
            (FoldedVertex.mk (hthin := hthin) b) rfl) := by
    rfl
  have hactual :
      blockOneToOneColorEquiv hthin hOne =
        (Equiv.cast hxa).trans
          ((aVertex_sideColorEquiv hthin a b hrel).trans
            (Equiv.cast hya.symm)) := by
    unfold blockOneToOneColorEquiv
    apply Equiv.ext
    intro f
    rfl
  have hB :
      (Equiv.cast (congrArg
        (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) hcd)).trans
          (aVertexFoldedColorEquiv hthin b
            (FoldedVertex.mk (hthin := hthin) b) rfl).symm =
        (aVertexFoldedColorEquiv hthin b
          (FoldedVertex.mk (hthin := hthin) a)
          (FoldedVertex.mk_eq_mk_iff.2 (FoldRel.symm hrel))).symm := by
    have ht := aVertexFoldedColorEquiv_transport hthin
      (a := b) (c := FoldedVertex.mk (hthin := hthin) a)
      (d := FoldedVertex.mk (hthin := hthin) b)
      (FoldedVertex.mk_eq_mk_iff.2 (FoldRel.symm hrel)) rfl hcd
    rw [← ht, Equiv.symm_trans, ← Equiv.trans_assoc]
    simp
  rw [hactual]
  unfold globalBlockOneToOneColorEquivCanonical
  unfold foldedColorTransport
  dsimp
  rw [hfoldX, hfoldY]
  rw [Equiv.symm_trans]
  rw [aVertex_sideColorEquiv_eq_folded hthin a b hrel]
  simp only [Equiv.trans_assoc]
  let ecd :
      LocalFun (FoldedVertex.mk (hthin := hthin) a).repSpace ≃
        LocalFun (FoldedVertex.mk (hthin := hthin) b).repSpace :=
    Equiv.cast (congrArg
      (fun z : FoldedVertex hthin k ell => LocalFun z.repSpace) hcd)
  let fA := aVertexFoldedColorEquiv hthin a
    (FoldedVertex.mk (hthin := hthin) a) rfl
  let fBc := aVertexFoldedColorEquiv hthin b
    (FoldedVertex.mk (hthin := hthin) a)
    (FoldedVertex.mk_eq_mk_iff.2 (FoldRel.symm hrel))
  let fBd := aVertexFoldedColorEquiv hthin b
    (FoldedVertex.mk (hthin := hthin) b) rfl
  let eys : aVertexSideColor b ≃ GlobalBlockColor y :=
    Equiv.cast hya.symm
  change (Equiv.cast hxa).trans
      (fA.trans (ecd.trans (fBd.symm.trans eys))) =
    (Equiv.cast hxa).trans ((fA.trans fBc.symm).trans eys)
  rw [← Equiv.trans_assoc ecd fBd.symm eys, hB]
  simp only [fBc, Equiv.trans_assoc]

/-- The identification of the dependent colors of `x` with the side colors of its chosen
witness. -/
noncomputable def globalBlockWitnessColorEquiv
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) :
    GlobalBlockColor x ≃ aVertexSideColor (globalBlockWitness x) :=
  Equiv.cast (blockColor_type_eq_of_witness x.2 (globalBlockWitness x)
    (globalBlockWitness_spec x).1 (globalBlockWitness_spec x).2)

/-- A label in `Fin (2 ^ ell)`, re-expressed in the side-color coordinates of the chosen
witness of `x` (also indexed by `Fin (2 ^ ell)`). -/
noncomputable def globalBlockWitnessFinEquiv
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) :
    Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
  (globalBlockColorEquivFin x).symm.trans
    ((globalBlockWitnessColorEquiv x).trans
      (aVertexSideColorEquivFin (globalBlockWitness x)))

/-- The permutation of `Fin (2 ^ ell)` induced by the canonical color correspondence on a
global 1-to-1 edge. -/
noncomputable def globalBlockOneToOnePermCanonical
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) : Equiv.Perm (Fin (2 ^ ell)) :=
  (globalBlockColorEquivFin x).symm.trans
    ((globalBlockOneToOneColorEquivCanonical hthin hOne).trans
      (globalBlockColorEquivFin y))

omit [Fintype (Space ι)] in
theorem globalBlockOneToOnePermCanonical_symm
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    globalBlockOneToOnePermCanonical hthin (blockOneToOne_symm hOne) =
      (globalBlockOneToOnePermCanonical hthin hOne).symm := by
  unfold globalBlockOneToOnePermCanonical
  rw [globalBlockOneToOneColorEquivCanonical_symm
    (hthin := hthin) (hOne := hOne)]
  ext a
  simp [Equiv.trans_apply]

omit [Fintype (Space ι)] in
theorem globalBlockOneToOnePermCanonical_comp
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y z : GlobalBlockVertex inst ell k}
    (hxy : blockOneToOne x.2 y.2) (hyz : blockOneToOne y.2 z.2)
    (hxz : blockOneToOne x.2 z.2) :
    (globalBlockOneToOnePermCanonical hthin hxy).trans
        (globalBlockOneToOnePermCanonical hthin hyz) =
      globalBlockOneToOnePermCanonical hthin hxz := by
  unfold globalBlockOneToOnePermCanonical
  apply Equiv.ext
  intro a
  have hC := congrArg
    (fun e : GlobalBlockColor x ≃ GlobalBlockColor z =>
      e ((globalBlockColorEquivFin x).symm a))
    (globalBlockOneToOneColorEquivCanonical_comp hthin hxy hyz hxz)
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using congrArg
    (fun f : GlobalBlockColor z => (globalBlockColorEquivFin z) f) hC

/-- The left projection `Fin (2 ^ ell) → Fin (2 ^ (ell - 1))` of a global 2-to-2 edge: the
projection of the explicit witness pair, read in the witness coordinates of `x`. -/
noncomputable def globalBlockTwoToTwoProjectionLeft
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
  aVertexTwoToTwoProjectionLeft hthin (globalBlockWitness x)
    (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo) ∘
      globalBlockWitnessFinEquiv x

/-- The right projection `Fin (2 ^ ell) → Fin (2 ^ (ell - 1))` of a global 2-to-2 edge, read in
the witness coordinates of `y`. -/
noncomputable def globalBlockTwoToTwoProjectionRight
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
  aVertexTwoToTwoProjectionRight hthin (globalBlockWitness x)
    (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo) ∘
      globalBlockWitnessFinEquiv y

omit [Fintype (Space ι)] in
theorem globalBlockTwoToTwoProjectionLeft_isTwoToOne
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    isTwoToOne (globalBlockTwoToTwoProjectionLeft hthin hell hTwo) := by
  apply isTwoToOne_comp_perm
  exact aVertexTwoToTwoProjectionLeft_isTwoToOne hthin
    (globalBlockWitness x) (globalBlockWitness y) hell
    (globalBlockWitness_twoToTwo hTwo)

theorem globalBlockTwoToTwoProjectionRight_isTwoToOne
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    isTwoToOne (globalBlockTwoToTwoProjectionRight hthin hell hTwo) := by
  apply isTwoToOne_comp_perm
  exact aVertexTwoToTwoProjectionRight_isTwoToOne hthin
    (globalBlockWitness x) (globalBlockWitness y) hell
    (globalBlockWitness_twoToTwo hTwo)

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem blockTwoToTwoAgrees_iff_of_sigma_eq
    {inst : ThreeLin ι E} {ell : ℕ}
    {p p' q q' : Sigma (fun U : Finset E => BlockVertex inst ell k U)}
    (hp : p = p') (hq : q = q')
    (f : BlockColor inst ell k p.1 p.2)
    (g : BlockColor inst ell k q.1 q.2) :
    blockTwoToTwoAgrees f g ↔
      blockTwoToTwoAgrees
        (cast (congrArg
          (fun r : Sigma (fun U : Finset E => BlockVertex inst ell k U) =>
            BlockColor inst ell k r.1 r.2) hp) f)
        (cast (congrArg
          (fun r : Sigma (fun U : Finset E => BlockVertex inst ell k U) =>
            BlockColor inst ell k r.1 r.2) hq) g) := by
  cases hp
  cases hq
  rfl

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem globalBlockTwoToTwoAgrees_iff_witness
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (f : GlobalBlockColor x) (g : GlobalBlockColor y) :
    blockTwoToTwoAgrees f g ↔
      aVertexTwoToTwoAgrees hthin (globalBlockWitness x) (globalBlockWitness y)
        (globalBlockWitnessColorEquiv x f)
        (globalBlockWitnessColorEquiv y g) := by
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  let v : BlockVertex inst ell k a.U :=
    cast (congrArg (fun U : Finset E => BlockVertex inst ell k U) ha.1.symm) x.2
  let w : BlockVertex inst ell k b.U :=
    cast (congrArg (fun U : Finset E => BlockVertex inst ell k U) hb.1.symm) y.2
  let xBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨x.1.1, x.2⟩
  let yBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨y.1.1, y.2⟩
  let aBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨a.U, v⟩
  let bBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨b.U, w⟩
  have hxa : xBlock = aBlock := by
    apply Sigma.ext ha.1.symm
    change HEq x.2
      (cast (congrArg (fun U : Finset E => BlockVertex inst ell k U) ha.1.symm) x.2)
    exact (cast_heq
      (congrArg (fun U : Finset E => BlockVertex inst ell k U) ha.1.symm)
      x.2).symm
  have hyb : yBlock = bBlock := by
    apply Sigma.ext hb.1.symm
    change HEq y.2
      (cast (congrArg (fun U : Finset E => BlockVertex inst ell k U) hb.1.symm) y.2)
    exact (cast_heq
      (congrArg (fun U : Finset E => BlockVertex inst ell k U) hb.1.symm)
      y.2).symm
  have hvVal : x.2.1 = v.1 := by
    simpa [xBlock, aBlock] using
      congrArg (fun p : Sigma (fun U : Finset E => BlockVertex inst ell k U) => p.2.1)
        hxa
  have hwVal : y.2.1 = w.1 := by
    simpa [yBlock, bBlock] using
      congrArg (fun p : Sigma (fun U : Finset E => BlockVertex inst ell k U) => p.2.1)
        hyb
  have hv : a.span = v.1 := ha.2.trans hvVal
  have hw : b.span = w.1 := hb.2.trans hwVal
  let hColorA : GlobalBlockColor x = BlockColor inst ell k a.U v :=
    congrArg (fun p : Sigma (fun U : Finset E => BlockVertex inst ell k U) =>
      BlockColor inst ell k p.1 p.2) hxa
  let hColorB : GlobalBlockColor y = BlockColor inst ell k b.U w :=
    congrArg (fun p : Sigma (fun U : Finset E => BlockVertex inst ell k U) =>
      BlockColor inst ell k p.1 p.2) hyb
  let f' : BlockColor inst ell k a.U v := cast hColorA f
  let g' : BlockColor inst ell k b.U w := cast hColorB g
  have hrel' : blockTwoToTwoAgrees f g ↔ blockTwoToTwoAgrees f' g' := by
    dsimp [f', g', hColorA, hColorB]
    exact blockTwoToTwoAgrees_iff_of_sigma_eq hxa hyb f g
  have hsideA :
      Equiv.cast (blockColor_type_eq_of_witness v a rfl hv) f' =
        globalBlockWitnessColorEquiv x f := by
    let hX := blockColor_type_eq_of_witness x.2 a ha.1 ha.2
    let hV := blockColor_type_eq_of_witness v a rfl hv
    have hpath : hColorA.trans hV = hX := Subsingleton.elim _ _
    change ((Equiv.cast hColorA).trans (Equiv.cast hV)) f =
      Equiv.cast hX f
    rw [← Equiv.cast_trans, hpath]
  have hsideB :
      Equiv.cast (blockColor_type_eq_of_witness w b rfl hw) g' =
        globalBlockWitnessColorEquiv y g := by
    let hY := blockColor_type_eq_of_witness y.2 b hb.1 hb.2
    let hW := blockColor_type_eq_of_witness w b rfl hw
    have hpath : hColorB.trans hW = hY := Subsingleton.elim _ _
    change ((Equiv.cast hColorB).trans (Equiv.cast hW)) g =
      Equiv.cast hY g
    rw [← Equiv.cast_trans, hpath]
  have hlocal := aVertex_blockTwoToTwoAgrees_iff hthin a b v w hv hw f' g'
  rw [hrel']
  rw [hsideA, hsideB] at hlocal
  simpa [a, b] using hlocal

omit [Fintype (Space ι)] in
theorem globalBlockTwoToTwoAgrees_iff_projection_eq
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) (i j : Fin (2 ^ ell)) :
    blockTwoToTwoAgrees
        ((globalBlockColorEquivFin x).symm i)
        ((globalBlockColorEquivFin y).symm j) ↔
      globalBlockTwoToTwoProjectionLeft hthin hell hTwo i =
        globalBlockTwoToTwoProjectionRight hthin hell hTwo j := by
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  let hTwo' := globalBlockWitness_twoToTwo hTwo
  have hix :
      globalBlockWitnessColorEquiv x ((globalBlockColorEquivFin x).symm i) =
        (aVertexSideColorEquivFin a).symm
          (globalBlockWitnessFinEquiv x i) := by
    simp [a, globalBlockWitnessFinEquiv]
  have hiy :
      globalBlockWitnessColorEquiv y ((globalBlockColorEquivFin y).symm j) =
        (aVertexSideColorEquivFin b).symm
          (globalBlockWitnessFinEquiv y j) := by
    simp [b, globalBlockWitnessFinEquiv]
  rw [globalBlockTwoToTwoAgrees_iff_witness hthin, hix, hiy]
  simpa [globalBlockTwoToTwoProjectionLeft,
    globalBlockTwoToTwoProjectionRight, Function.comp_def, a, b, hTwo'] using
    (aVertexTwoToTwoAgrees_iff_projection_eq hthin a b hell hTwo'
      (globalBlockWitnessFinEquiv x i) (globalBlockWitnessFinEquiv y j))

/-- The 1-to-1 constraint of a global 1-to-1 edge, given by
`globalBlockOneToOnePermCanonical`. -/
noncomputable def globalBlockOneToOneConstraint
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    Constraint (2 ^ ell) (2 ^ (ell - 1)) :=
  .oneToOne (globalBlockOneToOnePermCanonical hthin hOne)

/-- The 2-to-2 constraint of a global 2-to-2 edge, given by the left and right projections. -/
noncomputable def globalBlockTwoToTwoConstraint
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    Constraint (2 ^ ell) (2 ^ (ell - 1)) :=
  .twoToTwo (globalBlockTwoToTwoProjectionLeft hthin hell hTwo)
    (globalBlockTwoToTwoProjectionRight hthin hell hTwo)

omit [Fintype (Space ι)] in
theorem globalBlockOneToOneConstraint_valid
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    validConstraint (globalBlockOneToOneConstraint hthin hOne) := by
  trivial

theorem globalBlockTwoToTwoConstraint_valid
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    validConstraint (globalBlockTwoToTwoConstraint hthin hell hTwo) := by
  exact ⟨globalBlockTwoToTwoProjectionLeft_isTwoToOne hthin hell hTwo,
    globalBlockTwoToTwoProjectionRight_isTwoToOne hthin hell hTwo⟩

omit [Fintype (Space ι)] in
/-- The 1-to-1 constraint accepts `(i, j)` exactly when the canonical color correspondence maps
the color labelled `i` at `x` to the color labelled `j` at `y`. -/
theorem accepts_globalBlockOneToOneConstraint_iff
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) (i j : Fin (2 ^ ell)) :
    accepts (globalBlockOneToOneConstraint hthin hOne) i j ↔
      globalBlockOneToOneColorEquivCanonical hthin hOne
          ((globalBlockColorEquivFin x).symm i) =
        (globalBlockColorEquivFin y).symm j := by
  change (globalBlockColorEquivFin y)
      (globalBlockOneToOneColorEquivCanonical hthin hOne
        ((globalBlockColorEquivFin x).symm i)) = j ↔ _
  constructor
  · intro h
    simpa using congrArg (globalBlockColorEquivFin y).symm h
  · intro h
    simpa using congrArg (globalBlockColorEquivFin y) h

omit [Fintype (Space ι)] in
/-- The 2-to-2 constraint accepts `(i, j)` exactly when the dependent colors labelled `i` at `x`
and `j` at `y` satisfy `blockTwoToTwoAgrees`. -/
theorem accepts_globalBlockTwoToTwoConstraint_iff
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) (i j : Fin (2 ^ ell)) :
    accepts (globalBlockTwoToTwoConstraint hthin hell hTwo) i j ↔
      blockTwoToTwoAgrees
        ((globalBlockColorEquivFin x).symm i)
        ((globalBlockColorEquivFin y).symm j) := by
  simpa [globalBlockTwoToTwoConstraint, accepts] using
    (globalBlockTwoToTwoAgrees_iff_projection_eq hthin hell hTwo i j).symm

end
end OuterPoints
end UniqueGames.KMS
