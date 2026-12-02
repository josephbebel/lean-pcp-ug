import Grassmann.HGraph.FullRowRank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The `β_{i,r}` matrix counts

Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), write `M[i,r]` for the set of full-row-rank `i × r` binary matrices
and `β_{i,r}` for its cardinality.  Here `M[i,r]` is `FullRowRankMap (Fin i) (Fin r)` and
`β_{i,r}` is `beta i r`.

The file proves the factorization count behind Lemma 3.13, equation (7): summing over
factorizations `Q A` with `A ∈ M[r,l]`, `Q ∈ M[i,r]` is a constant multiple of the direct sum
over `M[i,l]`, because the number of `A` whose row space contains a given row space depends only
on dimensions (`FullRowRankMap.scaled_sum_sum_tupleLinearMapAction_comp_eq_beta_weight_fin`).
It also proves the product formula `β_{i,r} = ∏_{j<i} (2^r - 2^j)` for `i ≤ r` (`beta_eq_prod`),
the bounds `2^{ir}/2 ≤ β_{i,r}` for `i < r`, `β_{i,i} ≤ 2^{i²}/2` for `0 < i` and
`β_{i,r} ≤ 2^{ir}`, and the ratio estimate used in Lemma 4.3
(`real_beta_self_div_beta_le_pow_ratio`).
-/

noncomputable section

namespace Grassmann


open scoped BigOperators
open Boolean

universe u v

/-- There are finitely many binary linear maps between finite coordinate spaces. -/
instance fintypeLinearMapPiF2 {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :
    Fintype ((κ → F2) →ₗ[F2] (ι → F2)) := by
  classical
  refine Fintype.ofInjective
    (fun A : (κ → F2) →ₗ[F2] (ι → F2) => (A : (κ → F2) → (ι → F2))) ?_
  intro A B h
  apply LinearMap.ext
  intro c
  exact congr_fun h c

/-- The full-row-rank binary coefficient maps form a finite type. -/
instance fintypeFullRowRankMap {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :
    Fintype (FullRowRankMap κ ι) := by
  classical
  unfold FullRowRankMap
  exact Fintype.ofFinite _

namespace FullRowRankMap

/-- The identity map, as a full-row-rank map. -/
def id (ι : Type u) : FullRowRankMap ι ι :=
  ⟨LinearMap.id, fun _ _ h => h⟩

/-- A full-row-rank map is determined by its ordered rows. -/
theorem rows_injective {κ : Type u} {ι : Type v} [Fintype κ] [DecidableEq κ] :
    Function.Injective (fun A : FullRowRankMap κ ι => A.rows) := by
  intro A B hrows
  apply Subtype.ext
  change (A : (κ → F2) →ₗ[F2] (ι → F2)) =
    (B : (κ → F2) →ₗ[F2] (ι → F2))
  rw [linearMap_eq_frequencyCombination_rows (A : (κ → F2) →ₗ[F2] (ι → F2))]
  rw [linearMap_eq_frequencyCombination_rows (B : (κ → F2) →ₗ[F2] (ι → F2))]
  change frequencyCombination A.rows = frequencyCombination B.rows
  exact congrArg frequencyCombination hrows

/-- The number of full-row-rank maps is at most the number of possible row tuples. -/
theorem card_le_rowTuples {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :
    Fintype.card (FullRowRankMap κ ι) ≤ Fintype.card (κ → (ι → F2)) :=
  Fintype.card_le_of_injective (fun A : FullRowRankMap κ ι => A.rows) rows_injective

/--
Full-row-rank coefficient maps are equivalent to ordered linearly independent row
tuples.
-/
noncomputable def equivLinearIndependentRows {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] :
    FullRowRankMap κ ι ≃ {s : κ → (ι → F2) // LinearIndependent F2 s} where
  toFun A := ⟨A.rows, by
    rw [linearIndependent_iff_injective_fintypeLinearCombination]
    change Function.Injective ⇑(frequencyCombination A.rows)
    have hmap : frequencyCombination A.rows = (A : (κ → F2) →ₗ[F2] (ι → F2)) := by
      exact (linearMap_eq_frequencyCombination_rows (A : (κ → F2) →ₗ[F2] (ι → F2))).symm
    rw [hmap]
    exact A.2⟩
  invFun s := ⟨frequencyCombination s.1,
    linearIndependent_iff_injective_fintypeLinearCombination.mp s.2⟩
  left_inv A := by
    apply Subtype.ext
    exact (linearMap_eq_frequencyCombination_rows (A : (κ → F2) →ₗ[F2] (ι → F2))).symm
  right_inv s := by
    apply Subtype.ext
    ext k i
    simp [rows, coefficientRows, frequencyCombination]

instance fintypeMapsIntoRowSpace {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (A : FullRowRankMap κ ι) :
    Fintype {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace} := by
  classical
  exact Fintype.ofFinite _

instance fintypeRowSpaceExtensions {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (B : FullRowRankMap τ ι) :
    Fintype {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} := by
  classical
  exact Fintype.ofFinite _

/--
Given complements of two subspaces and linear equivalences on the two summands,
assemble the induced ambient coordinate equivalence.
-/
def ambientLinearEquivOfIsCompl {ι : Type v}
    (P Q P' Q' : Submodule F2 (ι → F2)) (hP : IsCompl P P') (hQ : IsCompl Q Q')
    (eP : P ≃ₗ[F2] Q) (eC : P' ≃ₗ[F2] Q') :
    (ι → F2) ≃ₗ[F2] (ι → F2) :=
  (Submodule.prodEquivOfIsCompl P P' hP).symm.trans
    ((LinearEquiv.prodCongr eP eC).trans (Submodule.prodEquivOfIsCompl Q Q' hQ))

/-- The ambient equivalence assembled from complements maps the first summand to the first
summand. -/
theorem map_ambientLinearEquivOfIsCompl_left {ι : Type v} [Fintype ι]
    (P Q P' Q' : Submodule F2 (ι → F2)) (hP : IsCompl P P') (hQ : IsCompl Q Q')
    (eP : P ≃ₗ[F2] Q) (eC : P' ≃ₗ[F2] Q') :
    P.map (ambientLinearEquivOfIsCompl P Q P' Q' hP hQ eP eC).toLinearMap = Q := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hdecomp :
        (Submodule.prodEquivOfIsCompl P P' hP).symm x = ((⟨x, hx⟩ : P), 0) := by
      exact Submodule.prodEquivOfIsCompl_symm_apply_left P P' hP (⟨x, hx⟩ : P)
    change
      (Submodule.prodEquivOfIsCompl Q Q' hQ)
          ((LinearEquiv.prodCongr eP eC)
            ((Submodule.prodEquivOfIsCompl P P' hP).symm x)) ∈ Q
    rw [hdecomp]
    simp
  · calc
      Module.finrank F2
          ↥(P.map (ambientLinearEquivOfIsCompl P Q P' Q' hP hQ eP eC).toLinearMap)
          = Module.finrank F2 P := by
            exact LinearEquiv.finrank_map_eq
              (ambientLinearEquivOfIsCompl P Q P' Q' hP hQ eP eC) P
      _ = Module.finrank F2 Q := eP.finrank_eq

/-- Complements of equal-finrank subspaces have equal finrank inside the same finite ambient
space. -/
theorem isCompl_right_finrank_eq_of_left_finrank_eq {ι : Type v} [Fintype ι]
    (P Q P' Q' : Submodule F2 (ι → F2)) (hP : IsCompl P P') (hQ : IsCompl Q Q')
    (hPQ : Module.finrank F2 P = Module.finrank F2 Q) :
    Module.finrank F2 P' = Module.finrank F2 Q' := by
  have hPsum : Module.finrank F2 P + Module.finrank F2 P' =
      Module.finrank F2 (ι → F2) := by
    have h := (Submodule.prodEquivOfIsCompl P P' hP).finrank_eq
    simpa [Module.finrank_prod] using h
  have hQsum : Module.finrank F2 Q + Module.finrank F2 Q' =
      Module.finrank F2 (ι → F2) := by
    have h := (Submodule.prodEquivOfIsCompl Q Q' hQ).finrank_eq
    simpa [Module.finrank_prod] using h
  omega

/-- A linear automorphism of `ι → F₂` sending `P` onto `Q`, for subspaces of equal dimension
(`map_ambientLinearEquivOfSubmoduleFinrankEq`); it is assembled from chosen complements. -/
def ambientLinearEquivOfSubmoduleFinrankEq {ι : Type v} [Fintype ι]
    (P Q : Submodule F2 (ι → F2)) (hPQ : Module.finrank F2 P = Module.finrank F2 Q) :
    (ι → F2) ≃ₗ[F2] (ι → F2) :=
  let P' := Classical.choose (Submodule.exists_isCompl P)
  let hP : IsCompl P P' := Classical.choose_spec (Submodule.exists_isCompl P)
  let Q' := Classical.choose (Submodule.exists_isCompl Q)
  let hQ : IsCompl Q Q' := Classical.choose_spec (Submodule.exists_isCompl Q)
  ambientLinearEquivOfIsCompl P Q P' Q' hP hQ
    (LinearEquiv.ofFinrankEq P Q hPQ)
    (LinearEquiv.ofFinrankEq P' Q' (isCompl_right_finrank_eq_of_left_finrank_eq
      P Q P' Q' hP hQ hPQ))

/-- `ambientLinearEquivOfSubmoduleFinrankEq P Q` maps `P` onto `Q`. -/
theorem map_ambientLinearEquivOfSubmoduleFinrankEq {ι : Type v} [Fintype ι]
    (P Q : Submodule F2 (ι → F2)) (hPQ : Module.finrank F2 P = Module.finrank F2 Q) :
    P.map (ambientLinearEquivOfSubmoduleFinrankEq P Q hPQ).toLinearMap = Q := by
  let P' : Submodule F2 (ι → F2) := Classical.choose (Submodule.exists_isCompl P)
  let hP : IsCompl P P' := Classical.choose_spec (Submodule.exists_isCompl P)
  let Q' : Submodule F2 (ι → F2) := Classical.choose (Submodule.exists_isCompl Q)
  let hQ : IsCompl Q Q' := Classical.choose_spec (Submodule.exists_isCompl Q)
  let hcomp : Module.finrank F2 P' = Module.finrank F2 Q' :=
    isCompl_right_finrank_eq_of_left_finrank_eq P Q P' Q' hP hQ hPQ
  unfold ambientLinearEquivOfSubmoduleFinrankEq
  change P.map (ambientLinearEquivOfIsCompl P Q P' Q' hP hQ
    (LinearEquiv.ofFinrankEq P Q hPQ) (LinearEquiv.ofFinrankEq P' Q' hcomp)).toLinearMap = Q
  exact map_ambientLinearEquivOfIsCompl_left P Q P' Q' hP hQ
    (LinearEquiv.ofFinrankEq P Q hPQ) (LinearEquiv.ofFinrankEq P' Q' hcomp)

/-- Row spaces of two maps with the same row-index type are related by an ambient equivalence. -/
theorem exists_ambientLinearEquiv_rowSpace_eq {τ : Type*} {ι : Type v} [Fintype τ]
    [Fintype ι] (B C : FullRowRankMap τ ι) :
    ∃ E : (ι → F2) ≃ₗ[F2] (ι → F2), B.rowSpace.map E.toLinearMap = C.rowSpace := by
  refine ⟨ambientLinearEquivOfSubmoduleFinrankEq B.rowSpace C.rowSpace ?_, ?_⟩
  · rw [finrank_rowSpace B, finrank_rowSpace C]
  · exact map_ambientLinearEquivOfSubmoduleFinrankEq B.rowSpace C.rowSpace
      (by rw [finrank_rowSpace B, finrank_rowSpace C])

/-- When `B` and `C` have the same row space, the full-row-rank maps whose row space contains
that of `B` are the same as those whose row space contains that of `C`. -/
def rowSpaceExtensionsEquivOfEq {τ : Type*} {κ : Type u} {ι : Type v}
    (B C : FullRowRankMap τ ι) (hBC : B.rowSpace = C.rowSpace) :
    {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} ≃
      {A : FullRowRankMap κ ι // C.rowSpace ≤ A.rowSpace} where
  toFun A := ⟨A.1, by
    rw [← hBC]
    exact A.2⟩
  invFun A := ⟨A.1, by
    rw [hBC]
    exact A.2⟩
  left_inv A := by
    cases A
    rfl
  right_inv A := by
    cases A
    rfl

/-- The number of extensions is independent of the ordered basis for the smaller row space. -/
theorem card_rowSpaceExtensions_eq_of_rowSpace_eq {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (B C : FullRowRankMap τ ι) (hBC : B.rowSpace = C.rowSpace) :
    Fintype.card {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} =
      Fintype.card {A : FullRowRankMap κ ι // C.rowSpace ≤ A.rowSpace} :=
  Fintype.card_congr (rowSpaceExtensionsEquivOfEq B C hBC)

/--
Ambient coordinate equivalences identify extension fibers.  This is the
coordinate-free form of changing the ambient basis in the `M[i,l]` row space.
-/
def rowSpaceExtensionsEquivOfAmbientEquiv {τ : Type*} {κ : Type u} {ι : Type v}
    (E : (ι → F2) ≃ₗ[F2] (ι → F2)) (B : FullRowRankMap τ ι) :
    {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} ≃
      {A : FullRowRankMap κ ι //
        (FullRowRankMap.codomainLinearEquivAction E B).rowSpace ≤ A.rowSpace} where
  toFun A := ⟨FullRowRankMap.codomainLinearEquivAction E A.1, by
    rw [FullRowRankMap.rowSpace_codomainLinearEquivAction,
      FullRowRankMap.rowSpace_codomainLinearEquivAction]
    exact Submodule.map_mono A.2⟩
  invFun A := ⟨FullRowRankMap.codomainLinearEquivAction E.symm A.1, by
    have hmono :
        (FullRowRankMap.codomainLinearEquivAction E B).rowSpace.map E.symm.toLinearMap ≤
          A.1.rowSpace.map E.symm.toLinearMap :=
      Submodule.map_mono A.2
    have hleft :
        (FullRowRankMap.codomainLinearEquivAction E B).rowSpace.map E.symm.toLinearMap =
          B.rowSpace := by
      rw [← FullRowRankMap.rowSpace_codomainLinearEquivAction E.symm
        (FullRowRankMap.codomainLinearEquivAction E B)]
      exact congrArg FullRowRankMap.rowSpace
        ((FullRowRankMap.codomainLinearEquivActionEquiv E).left_inv B)
    have hright :
        A.1.rowSpace.map E.symm.toLinearMap =
          (FullRowRankMap.codomainLinearEquivAction E.symm A.1).rowSpace := by
      exact (FullRowRankMap.rowSpace_codomainLinearEquivAction E.symm A.1).symm
    rw [hleft, hright] at hmono
    exact hmono⟩
  left_inv A := by
    apply Subtype.ext
    exact (FullRowRankMap.codomainLinearEquivActionEquiv E).left_inv A.1
  right_inv A := by
    apply Subtype.ext
    exact (FullRowRankMap.codomainLinearEquivActionEquiv E).right_inv A.1

/-- Extension-fiber cardinalities are invariant under ambient coordinate changes. -/
theorem card_rowSpaceExtensions_eq_of_ambientEquiv
    {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (E : (ι → F2) ≃ₗ[F2] (ι → F2)) (B : FullRowRankMap τ ι) :
    Fintype.card {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} =
      Fintype.card {A : FullRowRankMap κ ι //
        (FullRowRankMap.codomainLinearEquivAction E B).rowSpace ≤ A.rowSpace} :=
  Fintype.card_congr (rowSpaceExtensionsEquivOfAmbientEquiv E B)

/--
If an ambient equivalence carries the row space of `B` to the row space of `C`,
then `B` and `C` have the same number of full-row-rank extensions.
-/
theorem card_rowSpaceExtensions_eq_of_rowSpace_map_eq
    {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (E : (ι → F2) ≃ₗ[F2] (ι → F2)) (B C : FullRowRankMap τ ι)
    (hBC : (FullRowRankMap.codomainLinearEquivAction E B).rowSpace = C.rowSpace) :
    Fintype.card {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} =
      Fintype.card {A : FullRowRankMap κ ι // C.rowSpace ≤ A.rowSpace} := by
  rw [card_rowSpaceExtensions_eq_of_ambientEquiv E B]
  exact card_rowSpaceExtensions_eq_of_rowSpace_eq
    (FullRowRankMap.codomainLinearEquivAction E B) C hBC

/--
The number of full-row-rank extensions of a smaller row space depends only on
the row dimension, not on the particular row space.
-/
theorem card_rowSpaceExtensions_eq {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (B C : FullRowRankMap τ ι) :
    Fintype.card {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} =
      Fintype.card {A : FullRowRankMap κ ι // C.rowSpace ≤ A.rowSpace} := by
  obtain ⟨E, hE⟩ := exists_ambientLinearEquiv_rowSpace_eq B C
  exact card_rowSpaceExtensions_eq_of_rowSpace_map_eq E B C (by
    rw [FullRowRankMap.rowSpace_codomainLinearEquivAction]
    exact hE)

/-- Swap the two sides of the row-space-containment incidence relation. -/
def rowSpaceContainmentSwapEquiv {τ : Type*} {κ : Type u} {ι : Type v} :
    (Σ A : FullRowRankMap κ ι, {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace}) ≃
      (Σ B : FullRowRankMap τ ι, {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace}) where
  toFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
  invFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
  left_inv p := by
    cases p with
    | mk A B =>
        cases B
        rfl
  right_inv p := by
    cases p with
    | mk B A =>
        cases A
        rfl

/--
For fixed `A : M[r,l]`, exactly `#M[i,r]` full-row-rank maps into `l` factor
through `A`.
-/
theorem card_mapsIntoRowSpace {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (A : FullRowRankMap κ ι) :
    Fintype.card {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace} =
      Fintype.card (FullRowRankMap τ κ) :=
  Fintype.card_congr (factorThroughRowSpaceEquiv A).symm

/--
Summing over maps that factor through a fixed `A` is the same as summing over the
maps into `A.rowSpace`.
-/
theorem sum_comp_eq_sum_mapsIntoRowSpace {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (A : FullRowRankMap κ ι) (f : FullRowRankMap τ ι → ℝ) :
    ∑ Q : FullRowRankMap τ κ, f (A.comp Q) =
      ∑ B : {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace}, f B.1 :=
  Equiv.sum_comp (factorThroughRowSpaceEquiv A)
    (fun B : {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace} => f B.1)

/--
Swap the nested sum over row-space containments.  After this identity, the
multiplicity in Lemma 3.13 is the number of `A : M[r,l]` whose row space contains that of a
fixed `B : M[i,l]`.
-/
theorem sum_sum_mapsIntoRowSpace_eq_sum_sum_rowSpaceExtensions
    {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (g : FullRowRankMap τ ι → ℝ) :
    ∑ A : FullRowRankMap κ ι,
        ∑ B : {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace}, g B.1 =
      ∑ B : FullRowRankMap τ ι,
        ∑ _A : {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace}, g B := by
  classical
  let e : (Σ A : FullRowRankMap κ ι,
      {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace}) ≃
        (Σ B : FullRowRankMap τ ι,
          {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace}) :=
    rowSpaceContainmentSwapEquiv
  calc
    ∑ A : FullRowRankMap κ ι,
        ∑ B : {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace}, g B.1
        = ∑ p : (Σ A : FullRowRankMap κ ι,
            {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace}), g p.2.1 := by
          rw [Fintype.sum_sigma]
    _ = ∑ q : (Σ B : FullRowRankMap τ ι,
          {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace}), g q.1 := by
          simpa [e, rowSpaceContainmentSwapEquiv] using
            (Equiv.sum_comp e
              (fun q : (Σ B : FullRowRankMap τ ι,
                {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace}) => g q.1))
    _ = ∑ B : FullRowRankMap τ ι,
        ∑ _A : {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace}, g B := by
          rw [Fintype.sum_sigma]

/-- Collapse an extension-indexed constant inner sum to its cardinality factor. -/
theorem sum_sum_rowSpaceExtensions_const
    {τ : Type*} {κ : Type u} {ι : Type v}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (g : FullRowRankMap τ ι → ℝ) :
    ∑ B : FullRowRankMap τ ι,
        ∑ _A : {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace}, g B =
      ∑ B : FullRowRankMap τ ι,
        (Fintype.card {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} : ℝ) *
          g B := by
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/--
Tuple-action form of `sum_comp_eq_sum_mapsIntoRowSpace`: after fixing
`A : M[r,l]`, summing `f(Q(Ax))` over `Q : M[i,r]` is the same as summing over
the full-row-rank `i × l` maps whose row space is contained in `A.rowSpace`.
-/
theorem sum_tupleLinearMapAction_comp_eq_sum_mapsIntoRowSpace
    {τ : Type*} {κ : Type u} {ι : Type v} {V : Type*}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] [AddCommMonoid V] [Module F2 V]
    (A : FullRowRankMap κ ι) (f : HVertex τ V → ℝ) (x : HVertex ι V) :
    ∑ Q : FullRowRankMap τ κ,
        f (tupleLinearMapAction (Q : (τ → F2) →ₗ[F2] (κ → F2))
          (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
      ∑ B : {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace},
        f (tupleLinearMapAction (B.1 : (τ → F2) →ₗ[F2] (ι → F2)) x) := by
  calc
    ∑ Q : FullRowRankMap τ κ,
        f (tupleLinearMapAction (Q : (τ → F2) →ₗ[F2] (κ → F2))
          (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x))
        = ∑ Q : FullRowRankMap τ κ,
            f (tupleLinearMapAction (A.comp Q : (τ → F2) →ₗ[F2] (ι → F2)) x) := by
          apply Finset.sum_congr rfl
          intro Q _
          rw [tupleLinearMapAction_comp]
          rfl
    _ = ∑ B : {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace},
        f (tupleLinearMapAction (B.1 : (τ → F2) →ₗ[F2] (ι → F2)) x) :=
          sum_comp_eq_sum_mapsIntoRowSpace A
            (fun B : FullRowRankMap τ ι =>
              f (tupleLinearMapAction (B : (τ → F2) →ₗ[F2] (ι → F2)) x))

/--
Double-sum form used in the TR18-006 Lemma 3.13 rearrangement.
-/
theorem sum_sum_tupleLinearMapAction_comp_eq_sum_sum_mapsIntoRowSpace
    {τ : Type*} {κ : Type u} {ι : Type v} {V : Type*}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] [AddCommMonoid V] [Module F2 V]
    (f : HVertex τ V → ℝ) (x : HVertex ι V) :
    ∑ A : FullRowRankMap κ ι, ∑ Q : FullRowRankMap τ κ,
        f (tupleLinearMapAction (Q : (τ → F2) →ₗ[F2] (κ → F2))
          (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
      ∑ A : FullRowRankMap κ ι,
        ∑ B : {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace},
          f (tupleLinearMapAction (B.1 : (τ → F2) →ₗ[F2] (ι → F2)) x) := by
  apply Finset.sum_congr rfl
  intro A _
  exact sum_tupleLinearMapAction_comp_eq_sum_mapsIntoRowSpace A f x

/--
TR18-006 Lemma 3.13 double-sum rearrangement, with the multiplicity
written as the number of larger row spaces extending each smaller row
space.
-/
theorem sum_sum_tupleLinearMapAction_comp_eq_sum_sum_rowSpaceExtensions
    {τ : Type*} {κ : Type u} {ι : Type v} {V : Type*}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] [AddCommMonoid V] [Module F2 V]
    (f : HVertex τ V → ℝ) (x : HVertex ι V) :
    ∑ A : FullRowRankMap κ ι, ∑ Q : FullRowRankMap τ κ,
        f (tupleLinearMapAction (Q : (τ → F2) →ₗ[F2] (κ → F2))
          (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
      ∑ B : FullRowRankMap τ ι,
        ∑ _A : {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace},
          f (tupleLinearMapAction (B : (τ → F2) →ₗ[F2] (ι → F2)) x) := by
  calc
    ∑ A : FullRowRankMap κ ι, ∑ Q : FullRowRankMap τ κ,
        f (tupleLinearMapAction (Q : (τ → F2) →ₗ[F2] (κ → F2))
          (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x))
        = ∑ A : FullRowRankMap κ ι,
            ∑ B : {B : FullRowRankMap τ ι // B.rowSpace ≤ A.rowSpace},
              f (tupleLinearMapAction (B.1 : (τ → F2) →ₗ[F2] (ι → F2)) x) :=
          sum_sum_tupleLinearMapAction_comp_eq_sum_sum_mapsIntoRowSpace f x
    _ = ∑ B : FullRowRankMap τ ι,
        ∑ _A : {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace},
          f (tupleLinearMapAction (B : (τ → F2) →ₗ[F2] (ι → F2)) x) :=
          sum_sum_mapsIntoRowSpace_eq_sum_sum_rowSpaceExtensions
            (fun B : FullRowRankMap τ ι =>
              f (tupleLinearMapAction (B : (τ → F2) →ₗ[F2] (ι → F2)) x))

/--
Weighted form of the TR18-006 Lemma 3.13 double-sum rearrangement: the double sum over `A` and
`Q` equals the sum over `B` weighted by the number of `A` whose row space contains that of `B`.
That number does not depend on `B` (`card_rowSpaceExtensions_eq`), and
`FullRowRankMap.beta_mul_card_rowSpaceExtensions_fin` evaluates it.
-/
theorem sum_sum_tupleLinearMapAction_comp_eq_weighted_sum_rowSpaceExtensions
    {τ : Type*} {κ : Type u} {ι : Type v} {V : Type*}
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] [AddCommMonoid V] [Module F2 V]
    (f : HVertex τ V → ℝ) (x : HVertex ι V) :
    ∑ A : FullRowRankMap κ ι, ∑ Q : FullRowRankMap τ κ,
        f (tupleLinearMapAction (Q : (τ → F2) →ₗ[F2] (κ → F2))
          (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
      ∑ B : FullRowRankMap τ ι,
        (Fintype.card {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} : ℝ) *
          f (tupleLinearMapAction (B : (τ → F2) →ₗ[F2] (ι → F2)) x) := by
  calc
    ∑ A : FullRowRankMap κ ι, ∑ Q : FullRowRankMap τ κ,
        f (tupleLinearMapAction (Q : (τ → F2) →ₗ[F2] (κ → F2))
          (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x))
        = ∑ B : FullRowRankMap τ ι,
            ∑ _A : {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace},
              f (tupleLinearMapAction (B : (τ → F2) →ₗ[F2] (ι → F2)) x) :=
          sum_sum_tupleLinearMapAction_comp_eq_sum_sum_rowSpaceExtensions f x
    _ = ∑ B : FullRowRankMap τ ι,
        (Fintype.card {A : FullRowRankMap κ ι // B.rowSpace ≤ A.rowSpace} : ℝ) *
          f (tupleLinearMapAction (B : (τ → F2) →ₗ[F2] (ι → F2)) x) :=
          sum_sum_rowSpaceExtensions_const
            (fun B : FullRowRankMap τ ι =>
              f (tupleLinearMapAction (B : (τ → F2) →ₗ[F2] (ι → F2)) x))

end FullRowRankMap

/-- The paper's `β_{i,r}`: the number of full-row-rank `i × r` binary matrices. -/
def beta (i r : ℕ) : ℕ :=
  Fintype.card (FullRowRankMap (Fin i) (Fin r))

/-- Fin-indexed paper notation for `FullRowRankMap.card_mapsIntoRowSpace`. -/
theorem FullRowRankMap.card_mapsIntoRowSpace_fin
    (i r l : ℕ) (A : FullRowRankMap (Fin r) (Fin l)) :
    Fintype.card {B : FullRowRankMap (Fin i) (Fin l) // B.rowSpace ≤ A.rowSpace} =
      beta i r := by
  rw [FullRowRankMap.card_mapsIntoRowSpace]
  rfl

/--
Total incidence count for row-space containments:
`A : M[r,l]` together with `B : M[i,l]` and `rowspace(B) ≤ rowspace(A)`.
-/
theorem FullRowRankMap.card_rowSpaceContainmentPairs_fin (i r l : ℕ) :
    Fintype.card
      (Σ A : FullRowRankMap (Fin r) (Fin l),
        {B : FullRowRankMap (Fin i) (Fin l) // B.rowSpace ≤ A.rowSpace}) =
      beta r l * beta i r := by
  rw [Fintype.card_sigma]
  calc
    ∑ A : FullRowRankMap (Fin r) (Fin l),
        Fintype.card {B : FullRowRankMap (Fin i) (Fin l) // B.rowSpace ≤ A.rowSpace}
        = ∑ _A : FullRowRankMap (Fin r) (Fin l), beta i r := by
          apply Finset.sum_congr rfl
          intro A _
          rw [FullRowRankMap.card_mapsIntoRowSpace_fin i r l A]
    _ = beta r l * beta i r := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          rfl

/-- The same total incidence count, grouped by the smaller row space. -/
theorem FullRowRankMap.card_rowSpaceExtensionPairs_fin (i r l : ℕ) :
    Fintype.card
      (Σ B : FullRowRankMap (Fin i) (Fin l),
        {A : FullRowRankMap (Fin r) (Fin l) // B.rowSpace ≤ A.rowSpace}) =
      beta r l * beta i r := by
  calc
    Fintype.card
      (Σ B : FullRowRankMap (Fin i) (Fin l),
        {A : FullRowRankMap (Fin r) (Fin l) // B.rowSpace ≤ A.rowSpace})
        = Fintype.card
            (Σ A : FullRowRankMap (Fin r) (Fin l),
              {B : FullRowRankMap (Fin i) (Fin l) // B.rowSpace ≤ A.rowSpace}) := by
          exact (Fintype.card_congr
            (FullRowRankMap.rowSpaceContainmentSwapEquiv
              (τ := Fin i) (κ := Fin r) (ι := Fin l))).symm
    _ = beta r l * beta i r :=
          FullRowRankMap.card_rowSpaceContainmentPairs_fin i r l

/--
Finite-indexed uniform extension count in multiplicative form:
for any fixed `B : M[i,l]`, `β_{i,l}` times its number of `M[r,l]` extensions
equals the total row-space-containment incidence count.
-/
theorem FullRowRankMap.beta_mul_card_rowSpaceExtensions_fin (i r l : ℕ)
    (B₀ : FullRowRankMap (Fin i) (Fin l)) :
    beta i l *
      Fintype.card {A : FullRowRankMap (Fin r) (Fin l) // B₀.rowSpace ≤ A.rowSpace} =
      beta r l * beta i r := by
  classical
  let K :=
    Fintype.card {A : FullRowRankMap (Fin r) (Fin l) // B₀.rowSpace ≤ A.rowSpace}
  have htotal := FullRowRankMap.card_rowSpaceExtensionPairs_fin i r l
  rw [Fintype.card_sigma] at htotal
  calc
    beta i l * K = ∑ _B : FullRowRankMap (Fin i) (Fin l), K := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          rfl
    _ = ∑ B : FullRowRankMap (Fin i) (Fin l),
        Fintype.card {A : FullRowRankMap (Fin r) (Fin l) // B.rowSpace ≤ A.rowSpace} := by
          apply Finset.sum_congr rfl
          intro B _
          exact (FullRowRankMap.card_rowSpaceExtensions_eq B B₀).symm
    _ = beta r l * beta i r := htotal

/--
Denominator-free form of the uniform factorization count used in TR18-006
Lemma 3.13, equation (7).
-/
theorem FullRowRankMap.beta_mul_sum_sum_tupleLinearMapAction_comp_fin
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (i r l : ℕ) (f : HVertex (Fin i) V → ℝ) (x : HVertex (Fin l) V) :
    (beta i l : ℝ) *
      (∑ A : FullRowRankMap (Fin r) (Fin l), ∑ Q : FullRowRankMap (Fin i) (Fin r),
        f (tupleLinearMapAction (Q : (Fin i → F2) →ₗ[F2] (Fin r → F2))
          (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin l → F2)) x))) =
      ((beta r l : ℝ) * (beta i r : ℝ)) *
        ∑ B : FullRowRankMap (Fin i) (Fin l),
          f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) := by
  classical
  have hweighted :=
    FullRowRankMap.sum_sum_tupleLinearMapAction_comp_eq_weighted_sum_rowSpaceExtensions
      (τ := Fin i) (κ := Fin r) (ι := Fin l) f x
  rw [hweighted]
  calc
    (beta i l : ℝ) *
        (∑ B : FullRowRankMap (Fin i) (Fin l),
          (Fintype.card
            {A : FullRowRankMap (Fin r) (Fin l) // B.rowSpace ≤ A.rowSpace} : ℝ) *
            f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))
        = ∑ B : FullRowRankMap (Fin i) (Fin l),
            ((beta i l : ℝ) *
              (Fintype.card
                {A : FullRowRankMap (Fin r) (Fin l) // B.rowSpace ≤ A.rowSpace} : ℝ)) *
              f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B _
          ring
    _ = ∑ B : FullRowRankMap (Fin i) (Fin l),
        ((beta r l : ℝ) * (beta i r : ℝ)) *
          f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) := by
          apply Finset.sum_congr rfl
          intro B _
          have hcard :
              (beta i l : ℝ) *
                (Fintype.card
                  {A : FullRowRankMap (Fin r) (Fin l) // B.rowSpace ≤ A.rowSpace} : ℝ) =
                (beta r l : ℝ) * (beta i r : ℝ) := by
            exact_mod_cast FullRowRankMap.beta_mul_card_rowSpaceExtensions_fin i r l B
          rw [hcard]
    _ = ((beta r l : ℝ) * (beta i r : ℝ)) *
        ∑ B : FullRowRankMap (Fin i) (Fin l),
          f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) := by
          rw [Finset.mul_sum]

/-- Product formula for the paper's `β_{i,r}` in the full-row-rank range `i ≤ r`. -/
theorem beta_eq_prod (i r : ℕ) (h : i ≤ r) :
    beta i r = ∏ j : Fin i, (2 ^ r - 2 ^ (j : ℕ)) := by
  classical
  unfold beta
  let : Fintype {s : Fin i → (Fin r → F2) // LinearIndependent F2 s} := Fintype.ofFinite _
  rw [Fintype.card_congr
    (FullRowRankMap.equivLinearIndependentRows (κ := Fin i) (ι := Fin r))]
  rw [← Nat.card_eq_fintype_card]
  have hli := card_linearIndependent (K := F2) (V := Fin r → F2) (k := i) ?_
  · simpa [F2, Module.finrank_pi, Fintype.card_fin] using hli
  · simpa [Module.finrank_pi, Fintype.card_fin] using h

/--
For finite products of factors in `[0,1]`, the product is bounded below by
`1` minus the sum of the deficits.
-/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  rw [Finset.prod_one_sub_ordered]
  have hweighted :
      ∑ i ∈ s, f i * ∏ j ∈ s with j < i, (1 - f j) ≤ ∑ i ∈ s, f i := by
    apply Finset.sum_le_sum
    intro i hi
    have hprod_nonneg : 0 ≤ ∏ j ∈ s with j < i, (1 - f j) := by
      apply Finset.prod_nonneg
      intro j hj
      have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
      linarith [h1 j hjs]
    have hprod_le_one : ∏ j ∈ s with j < i, (1 - f j) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro j hj
        have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
        linarith [h1 j hjs]
      · intro j hj
        have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
        linarith [h0 j hjs]
    have hfi : 0 ≤ f i := h0 i hi
    nlinarith [mul_le_mul_of_nonneg_left hprod_le_one hfi]
  linarith

/-- Real-valued product formula for `β`, avoiding natural subtraction under casts. -/
theorem real_beta_eq_prod (i r : ℕ) (h : i < r) :
    (beta i r : ℝ) =
      ∏ j : Fin i, ((2 : ℝ) ^ r - (2 : ℝ) ^ (j : ℕ)) := by
  rw [beta_eq_prod i r h.le]
  norm_num
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.cast_sub]
  · simp
  · exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (lt_trans j.isLt h))

/-- The geometric tail appearing in the separated `β_{i,r}` estimate has mass at most `1/2`. -/
theorem sum_fin_two_pow_div_le_half {i r : ℕ} (h : i < r) :
    ∑ j : Fin i, (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ r ≤ 1 / 2 := by
  have hden_pos : 0 < (2 : ℝ) ^ r := by positivity
  have hpow : 2 * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ r := by
    rw [mul_comm 2 ((2 : ℝ) ^ i), ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt h)
  calc
    ∑ j : Fin i, (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ r
        = (∑ j ∈ Finset.range i, (2 : ℝ) ^ j) / (2 : ℝ) ^ r := by
          rw [Fin.sum_univ_eq_sum_range
            (fun j => (2 : ℝ) ^ j / (2 : ℝ) ^ r)]
          rw [Finset.sum_div]
    _ = (((2 : ℝ) ^ i - 1) / (2 - 1)) / (2 : ℝ) ^ r := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    _ = ((2 : ℝ) ^ i - 1) / (2 : ℝ) ^ r := by norm_num
    _ ≤ (2 : ℝ) ^ i / (2 : ℝ) ^ r := by
          apply div_le_div_of_nonneg_right
          · linarith
          · exact hden_pos.le
    _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hden_pos]
          nlinarith

/-- Separated rectangular full-row-rank matrices satisfy the paper's denominator estimate. -/
theorem half_mul_two_pow_mul_le_real_beta {i r : ℕ} (h : i < r) :
    (2 : ℝ) ^ (i * r) / 2 ≤ (beta i r : ℝ) := by
  let f : Fin i → ℝ := fun j => (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ r
  have hf0 : ∀ j ∈ (Finset.univ : Finset (Fin i)), 0 ≤ f j := by
    intro j _
    positivity
  have hf1 : ∀ j ∈ (Finset.univ : Finset (Fin i)), f j ≤ 1 := by
    intro j _
    have hpow : (2 : ℝ) ^ (j : ℕ) ≤ (2 : ℝ) ^ r := by
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_of_lt (lt_trans j.isLt h))
    have hden_pos : 0 < (2 : ℝ) ^ r := by positivity
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hprodLower :
      1 - ∑ j : Fin i, f j ≤ ∏ j : Fin i, (1 - f j) := by
    simpa using one_sub_sum_le_prod_one_sub (Finset.univ : Finset (Fin i)) f hf0 hf1
  have hsumHalf : ∑ j : Fin i, f j ≤ 1 / 2 := by
    dsimp [f]
    exact sum_fin_two_pow_div_le_half h
  have hprodHalf : (1 / 2 : ℝ) ≤ ∏ j : Fin i, (1 - f j) := by
    linarith
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (i * r) := by positivity
  calc
    (2 : ℝ) ^ (i * r) / 2
        = (2 : ℝ) ^ (i * r) * (1 / 2) := by ring
    _ ≤ (2 : ℝ) ^ (i * r) * ∏ j : Fin i, (1 - f j) := by
          exact mul_le_mul_of_nonneg_left hprodHalf hpow_nonneg
    _ = ∏ j : Fin i, ((2 : ℝ) ^ r * (1 - f j)) := by
          dsimp [f]
          rw [Finset.prod_mul_distrib]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          rw [← pow_mul]
          congr 1
          exact Nat.mul_comm i r
    _ = ∏ j : Fin i, ((2 : ℝ) ^ r - (2 : ℝ) ^ (j : ℕ)) := by
          apply Finset.prod_congr rfl
          intro j _
          dsimp [f]
          field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ = (beta i r : ℝ) := by
          rw [real_beta_eq_prod i r h]

/-- Exponent arithmetic used in the square `β` estimate. -/
theorem beta_self_exponent_succ (n : ℕ) :
    n + (n + 1) * n = (n + 1) * (n + 1) - 1 := by
  rw [Nat.mul_succ]
  omega

/-- Power arithmetic used in the square `β` estimate. -/
theorem beta_self_power_succ (n : ℕ) :
    2 ^ n * (2 ^ (n + 1)) ^ n = 2 ^ ((n + 1) * (n + 1) - 1) := by
  rw [← pow_mul]
  rw [← pow_add]
  congr 1
  exact beta_self_exponent_succ n

/-- Square full-row-rank matrices satisfy the paper's numerator estimate. -/
theorem beta_self_le_two_pow_mul_sub_one (i : ℕ) :
    beta i i ≤ 2 ^ (i * i - 1) := by
  cases i with
  | zero =>
      rw [beta_eq_prod 0 0 le_rfl]
      simp
  | succ n =>
      rw [beta_eq_prod (n + 1) (n + 1) le_rfl]
      rw [Fin.prod_univ_succAbove (fun j : Fin (n + 1) => 2 ^ (n + 1) - 2 ^ (j : ℕ))
        (Fin.last n)]
      have hlast : 2 ^ (n + 1) - 2 ^ ((Fin.last n : Fin (n + 1)) : ℕ) = 2 ^ n := by
        simp only [Fin.val_last]
        rw [pow_succ]
        omega
      rw [hlast]
      calc
        2 ^ n * ∏ j : Fin n,
            (2 ^ (n + 1) - 2 ^ ((Fin.succAbove (Fin.last n) j : Fin (n + 1)) : ℕ))
            ≤ 2 ^ n * ∏ _ : Fin n, 2 ^ (n + 1) := by
              gcongr
              exact Nat.sub_le _ _
        _ = 2 ^ n * (2 ^ (n + 1)) ^ n := by
              simp
        _ = 2 ^ ((n + 1) * (n + 1) - 1) := beta_self_power_succ n

/-- Real form of the square numerator estimate, with the paper's factor `1/2`. -/
theorem real_beta_self_le_half_two_pow_mul {i : ℕ} (hi : 0 < i) :
    (beta i i : ℝ) ≤ (2 : ℝ) ^ (i * i) / 2 := by
  have hnat := beta_self_le_two_pow_mul_sub_one i
  have hcast : (beta i i : ℝ) ≤ ((2 ^ (i * i - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    (beta i i : ℝ) ≤ ((2 ^ (i * i - 1) : ℕ) : ℝ) := hcast
    _ = (2 : ℝ) ^ (i * i - 1) := by norm_num
    _ = (2 : ℝ) ^ (i * i) / 2 := by
          have hsucc : i * i = (i * i - 1) + 1 := by
            exact (Nat.succ_pred_eq_of_pos (Nat.mul_pos hi hi)).symm
          have hpow : (2 : ℝ) ^ (i * i) = (2 : ℝ) ^ (i * i - 1) * 2 := by
            conv_lhs => rw [hsucc]
            rw [pow_succ]
          rw [hpow]
          ring

/--
TR18-006 Lemma 4.3's numerical core: for separated dimensions, the ratio
`β_{i,i}/β_{i,l}` is at most `2^(i*i)/2^(i*l)`.
-/
theorem real_beta_self_div_beta_le_pow_ratio {i l : ℕ} (h : i < l) :
    (beta i i : ℝ) / (beta i l : ℝ) ≤
      (2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l) := by
  by_cases hi0 : i = 0
  · subst i
    rw [beta_eq_prod 0 0 le_rfl, beta_eq_prod 0 l (Nat.zero_le l)]
    norm_num
  · have hi : 0 < i := Nat.pos_of_ne_zero hi0
    have hnum : (beta i i : ℝ) ≤ (2 : ℝ) ^ (i * i) / 2 :=
      real_beta_self_le_half_two_pow_mul hi
    have hden : (2 : ℝ) ^ (i * l) / 2 ≤ (beta i l : ℝ) :=
      half_mul_two_pow_mul_le_real_beta h
    have hpow_pos : 0 < (2 : ℝ) ^ (i * l) / 2 := by positivity
    have hbeta_pos : 0 < (beta i l : ℝ) := lt_of_lt_of_le hpow_pos hden
    have hnum_nonneg : 0 ≤ (2 : ℝ) ^ (i * i) / 2 := by positivity
    calc
      (beta i i : ℝ) / (beta i l : ℝ)
          ≤ ((2 : ℝ) ^ (i * i) / 2) / ((2 : ℝ) ^ (i * l) / 2) := by
            rw [div_le_div_iff₀ hbeta_pos hpow_pos]
            calc
              (beta i i : ℝ) * ((2 : ℝ) ^ (i * l) / 2)
                  ≤ ((2 : ℝ) ^ (i * i) / 2) * ((2 : ℝ) ^ (i * l) / 2) := by
                    exact mul_le_mul_of_nonneg_right hnum hpow_pos.le
              _ ≤ ((2 : ℝ) ^ (i * i) / 2) * (beta i l : ℝ) := by
                    exact mul_le_mul_of_nonneg_left hden hnum_nonneg
      _ = (2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l) := by
            field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

/--
The coordinate prefix embedding `F₂^i ↪ F₂^r` for `i ≤ r`.

This gives an explicit element of `M[i,r]`, hence positivity of `β_{i,r}` in
the paper's valid range.
-/
def finPrefixLinearMap (i r : ℕ) :
    (Fin i → F2) →ₗ[F2] (Fin r → F2) where
  toFun c := fun j => if hj : (j : ℕ) < i then c ⟨j, hj⟩ else 0
  map_add' c d := by
    ext j
    by_cases hj : (j : ℕ) < i
    · simp [hj]
    · simp [hj]
  map_smul' a c := by
    ext j
    by_cases hj : (j : ℕ) < i
    · simp [hj]
    · simp [hj]

/-- The coordinate prefix embedding is injective. -/
theorem finPrefixLinearMap_injective {i r : ℕ} (h : i ≤ r) :
    Function.Injective (finPrefixLinearMap i r) := by
  intro c d hcd
  ext a
  have hcoord := congr_fun hcd ⟨a, Nat.lt_of_lt_of_le a.isLt h⟩
  simpa [finPrefixLinearMap, a.isLt] using hcoord

/-- The coordinate prefix embedding as a full-row-rank map. -/
def finPrefixFullRowRankMap {i r : ℕ} (h : i ≤ r) :
    FullRowRankMap (Fin i) (Fin r) :=
  ⟨finPrefixLinearMap i r, finPrefixLinearMap_injective h⟩

/-- `β_{i,r}` is positive whenever the row count is at most the column count. -/
theorem beta_pos_of_le {i r : ℕ} (h : i ≤ r) : 0 < beta i r := by
  unfold beta
  rw [Fintype.card_pos_iff]
  exact ⟨finPrefixFullRowRankMap h⟩

/--
Normalized form of the uniform factorization count: summing over
`A : M[r,l]` and `Q : M[i,r]` is the paper's constant multiple of the direct
sum over `M[i,l]`.
-/
theorem FullRowRankMap.sum_sum_tupleLinearMapAction_comp_eq_beta_ratio_fin
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    {i r l : ℕ} (hil : i ≤ l) (f : HVertex (Fin i) V → ℝ) (x : HVertex (Fin l) V) :
    (∑ A : FullRowRankMap (Fin r) (Fin l), ∑ Q : FullRowRankMap (Fin i) (Fin r),
      f (tupleLinearMapAction (Q : (Fin i → F2) →ₗ[F2] (Fin r → F2))
        (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin l → F2)) x))) =
      ((beta r l : ℝ) * (beta i r : ℝ) / (beta i l : ℝ)) *
        ∑ B : FullRowRankMap (Fin i) (Fin l),
          f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) := by
  classical
  have hmul :=
    FullRowRankMap.beta_mul_sum_sum_tupleLinearMapAction_comp_fin i r l f x
  have hbeta : (beta i l : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (beta_pos_of_le hil))
  calc
    (∑ A : FullRowRankMap (Fin r) (Fin l), ∑ Q : FullRowRankMap (Fin i) (Fin r),
      f (tupleLinearMapAction (Q : (Fin i → F2) →ₗ[F2] (Fin r → F2))
        (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin l → F2)) x)))
        = ((beta i l : ℝ) *
            (∑ A : FullRowRankMap (Fin r) (Fin l), ∑ Q : FullRowRankMap (Fin i) (Fin r),
              f (tupleLinearMapAction (Q : (Fin i → F2) →ₗ[F2] (Fin r → F2))
                (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin l → F2)) x)))) /
            (beta i l : ℝ) := by
          field_simp [hbeta]
    _ = (((beta r l : ℝ) * (beta i r : ℝ)) *
          ∑ B : FullRowRankMap (Fin i) (Fin l),
            f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) /
          (beta i l : ℝ) := by
          rw [hmul]
    _ = ((beta r l : ℝ) * (beta i r : ℝ) / (beta i l : ℝ)) *
        ∑ B : FullRowRankMap (Fin i) (Fin l),
          f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) := by
          field_simp [hbeta]

/--
TR18-006 Lemma 3.13, equation (7), for a fixed lower level `i`: the normalized
sum over factorizations `Q A` equals the β-weighted direct sum over `M[i,l]`.
-/
theorem FullRowRankMap.scaled_sum_sum_tupleLinearMapAction_comp_eq_beta_weight_fin
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    {i r l : ℕ} (hil : i ≤ l) (f : HVertex (Fin i) V → ℝ) (x : HVertex (Fin l) V) :
    ((1 : ℝ) / (beta r r : ℝ)) * ((1 : ℝ) / (beta i i : ℝ)) *
      (∑ A : FullRowRankMap (Fin r) (Fin l), ∑ Q : FullRowRankMap (Fin i) (Fin r),
        f (tupleLinearMapAction (Q : (Fin i → F2) →ₗ[F2] (Fin r → F2))
          (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin l → F2)) x))) =
      ((beta i r : ℝ) / (beta r r : ℝ)) *
        ((beta r l : ℝ) / (beta i l : ℝ)) *
          ((1 : ℝ) / (beta i i : ℝ)) *
            ∑ B : FullRowRankMap (Fin i) (Fin l),
              f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) := by
  rw [FullRowRankMap.sum_sum_tupleLinearMapAction_comp_eq_beta_ratio_fin hil f x]
  ring

/-- In particular, square full-rank matrices exist. -/
theorem beta_self_pos (i : ℕ) : 0 < beta i i :=
  beta_pos_of_le le_rfl

/-- A nonzero denominator form for square `β`. -/
theorem beta_self_ne_zero (i : ℕ) : beta i i ≠ 0 :=
  Nat.ne_of_gt (beta_self_pos i)

/-- A crude but useful upper bound: choose the rows arbitrarily. -/
theorem beta_le_two_pow_mul (i r : ℕ) : beta i r ≤ 2 ^ (i * r) := by
  unfold beta
  calc
    Fintype.card (FullRowRankMap (Fin i) (Fin r))
        ≤ Fintype.card (Fin i → (Fin r → F2)) :=
          FullRowRankMap.card_le_rowTuples
    _ = 2 ^ (i * r) := by
          rw [Fintype.card_fun, Fintype.card_fun]
          simp only [Fintype.card_fin]
          have hcard : Fintype.card F2 = 2 := by
            simp [F2]
          rw [hcard, ← Nat.pow_mul, mul_comm]

end Grassmann
