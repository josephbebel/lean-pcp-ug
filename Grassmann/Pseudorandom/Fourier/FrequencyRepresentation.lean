import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Grassmann.Pseudorandom.Fourier.Level
import Grassmann.HGraph.TupleAction
import Grassmann.Pseudorandom.ThreeWise.PairwiseFourier

/-!
# Frequency tuple representations

This file proves the linear-algebra decomposition used in Lemma 3.13 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006): a frequency
tuple of rank `i` is the dual action of a full-row-rank coefficient map on an independent
`i`-tuple with the same span, and for a fixed such `i`-tuple the coefficient map is unique, so
the tuples with a given rank-`i` span are counted by `β i l`. It also shows that two frequency
tuples with the same span differ by an invertible dual coordinate change, so the Fourier
coefficients of a basis-invariant function depend only on the span of the frequency tuple.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

section
open Grassmann.FullRowRankMap

/--
If a frequency tuple has rank `i`, then `i` of its coordinates can be selected
as an ordered independent tuple with the same span.
-/
theorem _root_.Grassmann.FullRowRankMap.exists_subtuple_linearIndependent_span_eq_of_frequencyRank_eq
    {i l : ℕ} {V : Type v}
    [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {S : Fin l → V} (hS : frequencyRank S = i) :
    ∃ idx : Fin i → Fin l,
      LinearIndependent F2 (fun k : Fin i => S (idx k)) ∧
        Submodule.span F2 (Set.range (fun k : Fin i => S (idx k))) =
          Submodule.span F2 (Set.range S) := by
  classical
  let W : Submodule F2 V := Submodule.span F2 (Set.range S)
  have : Module.Finite F2 W := Module.Finite.span_of_finite F2 (Set.finite_range S)
  have hfinrank : Module.finrank F2 W = i := by
    simpa [W, frequencyRank] using hS
  rcases Submodule.exists_fun_fin_finrank_span_eq F2 (Set.range S) with
    ⟨f, hf_mem, hf_span, hf_li⟩
  let e : Fin i ≃ Fin (Module.finrank F2 W) := finCongr hfinrank.symm
  choose idx hidx using fun k : Fin i => hf_mem (e k)
  refine ⟨idx, ?_, ?_⟩
  · have hfun : (fun k : Fin i => S (idx k)) = fun k : Fin i => f (e k) := by
      funext k
      exact hidx k
    rw [hfun]
    exact hf_li.comp e e.injective
  · have hfun : (fun k : Fin i => S (idx k)) = fun k : Fin i => f (e k) := by
      funext k
      exact hidx k
    have hrange : Set.range (fun k : Fin i => f (e k)) = Set.range f := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨e k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨e.symm k, by simp⟩
    rw [hfun, hrange]
    exact hf_span

/--
Every rank-`i` frequency tuple is the dual action of a full-row-rank map on an independent
`Fin i` frequency tuple spanning the same subspace.
-/
theorem _root_.Grassmann.FullRowRankMap.exists_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq
    {i l : ℕ} {V : Type v}
    [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {S : Fin l → V} (hS : frequencyRank S = i) :
    ∃ (T₀ : Fin i → V) (A : FullRowRankMap (Fin i) (Fin l)),
      frequencyRank T₀ = i ∧
        Submodule.span F2 (Set.range T₀) = Submodule.span F2 (Set.range S) ∧
          dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀ = S := by
  classical
  rcases exists_subtuple_linearIndependent_span_eq_of_frequencyRank_eq hS with
    ⟨idx, hidx_li, hidx_span⟩
  let T₀ : Fin i → V := fun k => S (idx k)
  let W : Submodule F2 V := Submodule.span F2 (Set.range T₀)
  let b : Module.Basis (Fin i) F2 W := Module.Basis.span hidx_li
  have hS_mem : ∀ j : Fin l, S j ∈ W := by
    intro j
    dsimp [W]
    rw [hidx_span]
    exact Submodule.subset_span (Set.mem_range_self j)
  let coords : Fin l → Fin i → F2 := fun j => b.equivFun ⟨S j, hS_mem j⟩
  let ALinear : (Fin i → F2) →ₗ[F2] (Fin l → F2) :=
    { toFun := fun c => fun j => ∑ k, c k * coords j k
      map_add' := by
        intro c d
        ext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        ext j
        simp [Finset.mul_sum, mul_assoc] }
  have hcoords_idx : ∀ k a : Fin i, coords (idx k) a = if k = a then 1 else 0 := by
    intro k a
    have hbasis :
        (⟨S (idx k), hS_mem (idx k)⟩ : W) = b k := by
      apply Subtype.ext
      change S (idx k) = ((Module.Basis.span hidx_li k : W) : V)
      rw [Module.Basis.coe_span_apply]
    dsimp [coords]
    rw [hbasis]
    exact Module.Basis.repr_self_apply (b := b) (i := k) a
  have hsingle : ∀ k : Fin i, ∀ j : Fin l,
      ALinear (Pi.single k (1 : F2)) j = coords j k := by
    intro k j
    dsimp [ALinear]
    rw [Finset.sum_eq_single k]
    · simp
    · intro a _ hak
      rw [Pi.single_eq_of_ne hak]
      simp
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hrow_eval : ∀ c : Fin i → F2, ∀ k : Fin i, ALinear c (idx k) = c k := by
    intro c k
    dsimp [ALinear]
    rw [Finset.sum_eq_single k]
    · rw [hcoords_idx k k]
      simp
    · intro a _ hak
      rw [hcoords_idx k a]
      rw [ite_eq_right (fun hka => hak hka.symm)]
      simp
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hAinj : Function.Injective ALinear := by
    intro c d hcd
    ext k
    have hk := congrFun hcd (idx k)
    rw [hrow_eval c k, hrow_eval d k] at hk
    exact hk
  let A : FullRowRankMap (Fin i) (Fin l) := ⟨ALinear, hAinj⟩
  refine ⟨T₀, A, ?_, ?_, ?_⟩
  · rw [frequencyRank_eq_card_of_linearIndependent hidx_li]
    simp
  · exact hidx_span
  · ext j
    have hsum_sub :
        (∑ k : Fin i, coords j k • (b k : W)) = ⟨S j, hS_mem j⟩ := by
      rw [← Module.Basis.equivFun_symm_apply b (coords j)]
      simp [coords]
    have hsum_val := congrArg Subtype.val hsum_sub
    have hbval : ∀ k : Fin i, ((b k : W) : V) = T₀ k := by
      intro k
      change ((Module.Basis.span hidx_li k : W) : V) = T₀ k
      rw [Module.Basis.coe_span_apply]
    change
      (∑ k : Fin i,
          ((A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) (Pi.single k (1 : F2))) j •
            T₀ k) = S j
    calc
      (∑ k : Fin i,
          ((A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) (Pi.single k (1 : F2))) j •
            T₀ k)
          = ∑ k : Fin i, coords j k • T₀ k := by
            apply Finset.sum_congr rfl
            intro k _
            rw [show
                ((A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) (Pi.single k (1 : F2))) j =
                  coords j k by
              change ALinear (Pi.single k (1 : F2)) j = coords j k
              exact hsingle k j]
      _ = S j := by
            calc
              (∑ k : Fin i, coords j k • T₀ k)
                  = ∑ k : Fin i, coords j k • ((b k : W) : V) := by
                    apply Finset.sum_congr rfl
                    intro k _
                    rw [hbval k]
              _ = S j := by
                    simpa using hsum_val

/--
Once an ordered basis `T₀` for the rank-`i` span is fixed, every target tuple
with that span is represented by a unique full-row-rank coefficient map.
-/
theorem _root_.Grassmann.FullRowRankMap.existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq_span
    {i l : ℕ} {V : Type v}
    [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {T₀ : Fin i → V} (hT₀ : frequencyRank T₀ = i)
    {S : Fin l → V} (hS : frequencyRank S = i)
    (hspan : Submodule.span F2 (Set.range T₀) = Submodule.span F2 (Set.range S)) :
    ∃! A : FullRowRankMap (Fin i) (Fin l),
      dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀ = S := by
  classical
  have hT₀li : LinearIndependent F2 T₀ := by
    apply linearIndependent_of_frequencyRank_eq_card
    rw [hT₀]
    simp
  rcases exists_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq hS with
    ⟨T₁, A₁, hT₁, hspan₁, hA₁⟩
  have hT₁li : LinearIndependent F2 T₁ := by
    apply linearIndependent_of_frequencyRank_eq_card
    rw [hT₁]
    simp
  have hspan₀₁ :
      Submodule.span F2 (Set.range T₀) = Submodule.span F2 (Set.range T₁) := by
    rw [hspan, ← hspan₁]
  rcases existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_span_eq_of_linearIndependent
      A₁ hT₀li hT₁li hspan₀₁ with
    ⟨A, hA, huniq⟩
  refine ⟨A, ?_, ?_⟩
  · exact hA.trans hA₁
  · intro B hB
    apply huniq
    rw [hB, ← hA₁]

/--
Cardinality form of the fixed-span representation theorem.  The rank-`i`
target tuples whose span is a fixed rank-`i` subspace are counted by the
full-row-rank matrices `M[i,l]`, i.e. by `β i l`.
-/
theorem _root_.Grassmann.FullRowRankMap.card_rankFrequencyTuplesWithSpan_eq_beta
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {T₀ : Fin i → V} (hT₀ : frequencyRank T₀ = i) :
    Fintype.card
        {S : {S : Fin l → V // frequencyRank S = i} //
          Submodule.span F2 (Set.range S.1) = Submodule.span F2 (Set.range T₀)} =
      beta i l := by
  classical
  let target :=
    {S : {S : Fin l → V // frequencyRank S = i} //
      Submodule.span F2 (Set.range S.1) = Submodule.span F2 (Set.range T₀)}
  let e : FullRowRankMap (Fin i) (Fin l) ≃ target :=
    { toFun := fun A =>
        ⟨⟨dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀, by
            rw [frequencyRank_dualFrequencyAction_fullRowRank A T₀, hT₀]⟩,
          by
            exact span_dualFrequencyAction_fullRowRank A T₀⟩
      invFun := fun S =>
        Classical.choose
          (existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq_span
            hT₀ S.1.2 S.2.symm)
      left_inv := by
        intro A
        let S : target :=
          ⟨⟨dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀, by
              rw [frequencyRank_dualFrequencyAction_fullRowRank A T₀, hT₀]⟩,
            by
              exact span_dualFrequencyAction_fullRowRank A T₀⟩
        let hex :=
          existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq_span
            hT₀ S.1.2 S.2.symm
        have huniq := (Classical.choose_spec hex).2
        exact (huniq A rfl).symm
      right_inv := by
        intro S
        let hex :=
          existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq_span
            hT₀ S.1.2 S.2.symm
        have hchosen := (Classical.choose_spec hex).1
        apply Subtype.ext
        apply Subtype.ext
        exact hchosen }
  rw [beta]
  exact Fintype.card_congr e.symm

/--
The chosen coefficient left inverse inverts a full-row-rank map on its row
space.  This is the pointwise form used to transport one row-space basis to
another.
-/
theorem _root_.Grassmann.FullRowRankMap.apply_coefficientLeftInverse_mem_rowSpace {κ : Type*} {ι : Type*}
    (A : FullRowRankMap κ ι) {x : ι → F2} (hx : x ∈ A.rowSpace) :
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (coefficientLeftInverse A x) = x := by
  rcases hx with ⟨c, rfl⟩
  have hcoeff :
      coefficientLeftInverse A ((A : (κ → F2) →ₗ[F2] (ι → F2)) c) = c := by
    exact congrFun (congrArg DFunLike.coe (coefficientLeftInverse_comp A)) c
  rw [hcoeff]

/--
Full-row-rank maps `A, B` with the same row-index type have isomorphic row spaces: write a
row-space vector of `A` in coordinates via `coefficientLeftInverse A`, then evaluate those
coordinates through `B`.
-/
def _root_.Grassmann.FullRowRankMap.rowSpaceEquivSameDomain {κ : Type*} {ι : Type*}
    (A B : FullRowRankMap κ ι) : A.rowSpace ≃ₗ[F2] B.rowSpace where
  toFun x :=
    ⟨(B : (κ → F2) →ₗ[F2] (ι → F2)) (coefficientLeftInverse A x),
      ⟨coefficientLeftInverse A x, rfl⟩⟩
  invFun x :=
    ⟨(A : (κ → F2) →ₗ[F2] (ι → F2)) (coefficientLeftInverse B x),
      ⟨coefficientLeftInverse B x, rfl⟩⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' a x := by
    apply Subtype.ext
    simp
  left_inv x := by
    apply Subtype.ext
    change
      (A : (κ → F2) →ₗ[F2] (ι → F2))
          (coefficientLeftInverse B
            ((B : (κ → F2) →ₗ[F2] (ι → F2)) (coefficientLeftInverse A x))) =
        x
    have hcoeff :
        coefficientLeftInverse B
            ((B : (κ → F2) →ₗ[F2] (ι → F2)) (coefficientLeftInverse A x)) =
          coefficientLeftInverse A x := by
      exact congrFun (congrArg DFunLike.coe (coefficientLeftInverse_comp B))
        (coefficientLeftInverse A x)
    rw [hcoeff]
    exact apply_coefficientLeftInverse_mem_rowSpace A x.2
  right_inv x := by
    apply Subtype.ext
    change
      (B : (κ → F2) →ₗ[F2] (ι → F2))
          (coefficientLeftInverse A
            ((A : (κ → F2) →ₗ[F2] (ι → F2)) (coefficientLeftInverse B x))) =
        x
    have hcoeff :
        coefficientLeftInverse A
            ((A : (κ → F2) →ₗ[F2] (ι → F2)) (coefficientLeftInverse B x)) =
          coefficientLeftInverse B x := by
      exact congrFun (congrArg DFunLike.coe (coefficientLeftInverse_comp A))
        (coefficientLeftInverse B x)
    rw [hcoeff]
    exact apply_coefficientLeftInverse_mem_rowSpace B x.2

@[simp]
theorem _root_.Grassmann.FullRowRankMap.rowSpaceEquivSameDomain_apply_image {κ : Type*} {ι : Type*}
    (A B : FullRowRankMap κ ι) (c : κ → F2) :
    (rowSpaceEquivSameDomain A B ⟨(A : (κ → F2) →ₗ[F2] (ι → F2)) c, ⟨c, rfl⟩⟩ :
      ι → F2) =
        (B : (κ → F2) →ₗ[F2] (ι → F2)) c := by
  unfold rowSpaceEquivSameDomain
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have hcoeff :
      coefficientLeftInverse A ((A : (κ → F2) →ₗ[F2] (ι → F2)) c) = c := by
    exact congrFun (congrArg DFunLike.coe (coefficientLeftInverse_comp A)) c
  rw [hcoeff]

/--
On the first summand, the complement-assembled ambient equivalence is exactly
the specified row-space equivalence.
-/
theorem _root_.Grassmann.FullRowRankMap.ambientLinearEquivOfIsCompl_apply_left {ι : Type*}
    (P Q P' Q' : Submodule F2 (ι → F2)) (hP : IsCompl P P') (hQ : IsCompl Q Q')
    (eP : P ≃ₗ[F2] Q) (eC : P' ≃ₗ[F2] Q') {x : ι → F2} (hx : x ∈ P) :
    ambientLinearEquivOfIsCompl P Q P' Q' hP hQ eP eC x = eP ⟨x, hx⟩ := by
  have hdecomp :
      (Submodule.prodEquivOfIsCompl P P' hP).symm x = ((⟨x, hx⟩ : P), 0) := by
    exact Submodule.prodEquivOfIsCompl_symm_apply_left P P' hP (⟨x, hx⟩ : P)
  unfold ambientLinearEquivOfIsCompl
  change
    (Submodule.prodEquivOfIsCompl Q Q' hQ)
        ((LinearEquiv.prodCongr eP eC)
          ((Submodule.prodEquivOfIsCompl P P' hP).symm x)) =
      eP ⟨x, hx⟩
  rw [hdecomp]
  simp

/--
For two full-row-rank maps `A, B` with the same row-index type, a linear automorphism of the
ambient space `ι → F2` with `E ∘ A = B`. It extends `rowSpaceEquivSameDomain A B` by an
arbitrary isomorphism between chosen complements of the two row spaces.
-/
def _root_.Grassmann.FullRowRankMap.codomainLinearEquivOfSameDomain {κ : Type*} {ι : Type*} [Fintype κ] [Fintype ι]
    (A B : FullRowRankMap κ ι) : (ι → F2) ≃ₗ[F2] (ι → F2) :=
  let P' := Classical.choose (Submodule.exists_isCompl A.rowSpace)
  let hP : IsCompl A.rowSpace P' := Classical.choose_spec (Submodule.exists_isCompl A.rowSpace)
  let Q' := Classical.choose (Submodule.exists_isCompl B.rowSpace)
  let hQ : IsCompl B.rowSpace Q' := Classical.choose_spec (Submodule.exists_isCompl B.rowSpace)
  let hcomp : Module.finrank F2 P' = Module.finrank F2 Q' :=
    isCompl_right_finrank_eq_of_left_finrank_eq A.rowSpace B.rowSpace P' Q' hP hQ
      (by rw [finrank_rowSpace A, finrank_rowSpace B])
  ambientLinearEquivOfIsCompl A.rowSpace B.rowSpace P' Q' hP hQ
    (rowSpaceEquivSameDomain A B) (LinearEquiv.ofFinrankEq P' Q' hcomp)

/--
The ambient equivalence from `codomainLinearEquivOfSameDomain` realizes the
target full-row-rank map after postcomposition.
-/
theorem _root_.Grassmann.FullRowRankMap.codomainLinearEquivOfSameDomain_comp {κ : Type*} {ι : Type*}
    [Fintype κ] [Fintype ι] (A B : FullRowRankMap κ ι) :
    (codomainLinearEquivOfSameDomain A B).toLinearMap.comp
        (A : (κ → F2) →ₗ[F2] (ι → F2)) =
      (B : (κ → F2) →ₗ[F2] (ι → F2)) := by
  apply LinearMap.ext
  intro c
  let P' := Classical.choose (Submodule.exists_isCompl A.rowSpace)
  let hP : IsCompl A.rowSpace P' := Classical.choose_spec (Submodule.exists_isCompl A.rowSpace)
  let Q' := Classical.choose (Submodule.exists_isCompl B.rowSpace)
  let hQ : IsCompl B.rowSpace Q' := Classical.choose_spec (Submodule.exists_isCompl B.rowSpace)
  let hcomp : Module.finrank F2 P' = Module.finrank F2 Q' :=
    isCompl_right_finrank_eq_of_left_finrank_eq A.rowSpace B.rowSpace P' Q' hP hQ
      (by rw [finrank_rowSpace A, finrank_rowSpace B])
  change
    codomainLinearEquivOfSameDomain A B
        ((A : (κ → F2) →ₗ[F2] (ι → F2)) c) =
      (B : (κ → F2) →ₗ[F2] (ι → F2)) c
  unfold codomainLinearEquivOfSameDomain
  change
    ambientLinearEquivOfIsCompl A.rowSpace B.rowSpace P' Q' hP hQ
        (rowSpaceEquivSameDomain A B) (LinearEquiv.ofFinrankEq P' Q' hcomp)
        ((A : (κ → F2) →ₗ[F2] (ι → F2)) c) =
      (B : (κ → F2) →ₗ[F2] (ι → F2)) c
  rw [ambientLinearEquivOfIsCompl_apply_left]
  · simp
  · exact ⟨c, rfl⟩

end

/--
Frequency tuples with the same span differ by an invertible dual coordinate change: there is a
linear automorphism `E` of `Fin l → F2` with `dualFrequencyAction E S = T`. The proof represents
both tuples over a common independent tuple and composes with
`codomainLinearEquivOfSameDomain`.
-/
theorem exists_linearEquiv_dualFrequencyAction_eq_of_span_eq
    {l : ℕ} {V : Type v}
    [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {S T : Fin l → V}
    (hspan :
      Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    ∃ E : (Fin l → F2) ≃ₗ[F2] (Fin l → F2),
      dualFrequencyAction E.toLinearMap S = T := by
  classical
  let i := frequencyRank S
  have hSrank : frequencyRank S = i := rfl
  have hTrank : frequencyRank T = i := by
    dsimp [i, frequencyRank]
    rw [← hspan]
  rcases FullRowRankMap.exists_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq
      (S := S) hSrank with
    ⟨T₀, A, hT₀rank, hT₀spanS, hA⟩
  have hT₀spanT :
      Submodule.span F2 (Set.range T₀) = Submodule.span F2 (Set.range T) := by
    rw [hT₀spanS, hspan]
  rcases
      FullRowRankMap.existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq_span
        hT₀rank hTrank hT₀spanT with
    ⟨B, hB, _huniq⟩
  refine ⟨FullRowRankMap.codomainLinearEquivOfSameDomain A B, ?_⟩
  rw [← hA, ← hB]
  rw [dualFrequencyAction_comp]
  rw [FullRowRankMap.codomainLinearEquivOfSameDomain_comp A B]

/--
For basis-invariant functions, the Fourier coefficient at a frequency tuple
depends only on the span of that tuple.
-/
theorem fourierCoeff_eq_of_span_eq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin l) V → ℝ} (hF : BasisInvariant F)
    {S T : Fin l → V}
    (hspan :
      Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    fourierCoeff B F S = fourierCoeff B F T := by
  rcases exists_linearEquiv_dualFrequencyAction_eq_of_span_eq hspan with ⟨E, hE⟩
  rw [fourierCoeff_eq_dualFrequencyAction B hF E S, hE]

end Grassmann.Pseudorandom
