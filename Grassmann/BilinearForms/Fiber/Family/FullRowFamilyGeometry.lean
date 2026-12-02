import Grassmann.BilinearForms.Fiber.Strip.SliceCoverFactorDifferences
import Grassmann.BilinearForms.Fiber.Cofactor.ElevatedCofactorCellCoefficient
import Grassmann.BilinearForms.Fiber.Family.CommonFamilyGrouping
import Grassmann.BilinearForms.Fiber.Family.FullRowAnchorOrthogonality

/-! Surviving pairs in the signed full-row family expansion. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- The literal common-P anchor supplies the three spaces in the
factor-difference rank bound, without assumed cover data. -/
theorem tensorCommonPFamilySpace_sliceCover {p q r : ℕ}
    (xi : Fin p → F2) (b b' : NonzeroVector q) (X : TensorSpace p q r)
    (hX : X ∈ tensorCommonPFamilySpace xi b b') :
    tensorSliceCover (Submodule.span F2 {xi})
      (Submodule.span F2 ({b.val,b'.val} : Set (Fin q → F2))) ⊥ X := by
  obtain ⟨Y,hY,Z,hZ,hYZ⟩ := Submodule.mem_sup.mp hX
  obtain ⟨T,hT,V,hV,hTV⟩ := Submodule.mem_sup.mp hY
  obtain ⟨B,hB⟩ := (mem_tensorStrip_row_iff _ _).mp hT
  obtain ⟨C,hC⟩ := (mem_tensorStrip_column_iff _ _).mp hV
  obtain ⟨C',hC'⟩ := (mem_tensorStrip_column_iff _ _).mp hZ
  refine ⟨tensorOfU xi B, tensorOfV b.val C + tensorOfV b'.val C', 0, ?_, ?_, ?_, ?_⟩
  · rw [← hYZ, ← hTV, hB, hC, hC']
    abel
  · apply Submodule.span_le.mpr
    rintro _ ⟨jk,rfl⟩
    let j := (finProdFinEquiv.symm jk).1
    let k := (finProdFinEquiv.symm jk).2
    have he : (tensorFlattenU p q r (tensorOfU xi B)).col jk = B j k • xi := by
      ext i
      change xi i * B j k = B j k * xi i
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self xi)
  · apply Submodule.span_le.mpr
    rintro _ ⟨ik,rfl⟩
    let i := (finProdFinEquiv.symm ik).1
    let k := (finProdFinEquiv.symm ik).2
    have he : (tensorFlattenV p q r (tensorOfV b.val C + tensorOfV b'.val C')).col ik =
        C i k • b.val + C' i k • b'.val := by
      ext j
      change b.val j * C i k + b'.val j * C' i k = C i k * b.val j + C' i k * b'.val j
      ring
    rw [he]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨ij,rfl⟩
    change (tensorFlattenUV p q r 0).row ij = 0
    ext k
    rfl

/-- High-rank inputs force their first-factor difference into the
singleton first-factor space of the actual output anchor. -/
theorem tensorCommonPFamilySpace_high_pair_difference {p q r : ℕ}
    (a a' xi : Fin p → F2) (b b' : NonzeroVector q) (A A' : TensorSpace p q r)
    (hA : A ∈ tensorStrip a b.val) (hA' : A' ∈ tensorStrip a' b'.val)
    (hQ : 4 < (tensorFlattenV p q r A).rank)
    (hQ' : 4 < (tensorFlattenV p q r A').rank)
    (hX : A+A' ∈ tensorCommonPFamilySpace xi b b') :
    a+a' = 0 ∨ a+a' = xi := by
  have hm : a+a' ∈ Submodule.span F2 {xi} := by
    by_contra hn
    have hc := tensorCommonPFamilySpace_sliceCover xi b b' (A+A') hX
    have hh := tensorSliceCover_factorDifference_rankQ_min_le
      (Submodule.span F2 {xi}) (Submodule.span F2 ({b.val,b'.val} : Set (Fin q → F2)))
      ⊥ a a' b.val b'.val A A' hA hA' hc hn
    have hd : Module.finrank F2 (Submodule.span F2 ({b.val,b'.val} : Set (Fin q → F2))) ≤ 2 := by
      have h := finrank_span_finset_le_card (R := F2) ({b.val,b'.val} : Finset (Fin q → F2))
      simp only [Finset.coe_insert, Finset.coe_singleton] at h
      exact h.trans Finset.card_le_two
    rw [finrank_bot] at hh
    omega
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  rcases f2_eq_zero_or_one c with hz | ho
  · left
    rw [hz,zero_smul] at hc
    exact hc.symm
  · right
    rw [ho,one_smul] at hc
    exact hc.symm

/-- The only surviving pairs in a full-row product projected onto the
common-P anchor are the intended difference and the equal-label diagonal. -/
theorem elevated_fullRow_pair_classification {p q r : ℕ}
    (a a' xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (A A' : TensorSpace p q r)
    (hc : tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
      (tensorSubmoduleProjection (tensorStrip a b.val) f)) A ≠ 0)
    (hc' : tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
      (tensorSubmoduleProjection (tensorStrip a' b'.val) f)) A' ≠ 0)
    (hX : A+A' ∈ tensorCommonPFamilySpace xi b b')
    (hQ : 2 < (tensorFlattenV p q r (A+A')).rank) :
    a+a' = xi ∨ (a=xi ∧ a'=xi) := by
  have ha := elevatedCompleteStrip_coefficient_ne_zero_label a b f A hc
  have ha' := elevatedCompleteStrip_coefficient_ne_zero_label a' b' f A' hc'
  let av : NonzeroVector p := ⟨a,ha⟩
  let av' : NonzeroVector p := ⟨a',ha'⟩
  rw [elevatedSoftTensorProjection_complete_eq_centered 5 (by omega) av b f] at hc
  rw [elevatedSoftTensorProjection_complete_eq_centered 5 (by omega) av' b' f] at hc'
  obtain ⟨hA,_,hAQ,_⟩ := elevatedSoftCentered_coefficient_ne_zero_support 5 av b f A hc
  obtain ⟨hA',_,hAQ',_⟩ := elevatedSoftCentered_coefficient_ne_zero_support 5 av' b' f A' hc'
  change A ∈ tensorStrip a b.val at hA
  change A' ∈ tensorStrip a' b'.val at hA'
  rcases tensorCommonPFamilySpace_high_pair_difference a a' xi b b' A A'
      hA hA' (by omega) (by omega) hX with hz | hsum
  · have heq : a=a' := by
      ext i
      exact (f2_add_eq_zero_iff_eq _ _).mp (congrFun hz i)
    have hXa : A+A' ∈ tensorCommonPFamilySpace a b b' := by
      apply Submodule.add_mem
      · apply Submodule.mem_sup_left
        rw [tensorStrip_sup_axes]
        exact hA
      · rw [← heq] at hA'
        rw [← tensorStrip_sup_axes] at hA'
        obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp hA'
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_left hY))
          (Submodule.mem_sup_right hZ)
    have haxi : a=xi := by
      by_contra hn
      have hh := rankQ_le_two_of_mem_tensorCommonPFamilySpace_inter
        a xi ha hxi hn b b' (A+A') hXa hX
      omega
    exact Or.inr ⟨haxi,heq.symm.trans haxi⟩
  · exact Or.inl hsum

end Grassmann.BilinearForms
