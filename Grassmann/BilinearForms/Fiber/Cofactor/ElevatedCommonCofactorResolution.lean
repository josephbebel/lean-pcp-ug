import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Cofactor.ElevatedCommonCofactorGeometry
import Grassmann.BilinearForms.Fiber.Cofactor.ElevatedCofactorCellCoefficient

/-! Part I, Theorem 5.2: exact signed resolution by shared bilinear cofactors. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The original signed coefficient pair is spent on its unique shared
rank-five cofactor, exactly when its output belongs to the literal anchor. -/
theorem elevated_commonP_coefficient_pair_resolution {p q r : ℕ}
    (a xi : Fin p → F2) (hxi : xi ≠ 0)
    (b b' : NonzeroVector q) (hbb : b ≠ b')
    (f : TensorSpace p q r → ℝ) (A A' : TensorSpace p q r) :
    (if A+A' ∈ tensorCommonPFamilySpace xi b b' then
      tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
        (tensorSubmoduleProjection (tensorStrip a b.val) f)) A *
      tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
        (tensorSubmoduleProjection (tensorStrip (a+xi) b'.val) f)) A' else 0) =
    ∑ B : MatrixSpace q r, if 5 ≤ B.rank then
      tensorFourierCoeff (fixedCofactorSoftCell B a b f) A *
      tensorFourierCoeff (fixedCofactorSoftCell B (a+xi) b' f) A' else 0 := by
  let c (u : Fin p → F2) (v : NonzeroVector q) (Y : TensorSpace p q r) :=
    tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
      (tensorSubmoduleProjection (tensorStrip u v.val) f)) Y
  have hterms (B : MatrixSpace q r) :
      (if 5 ≤ B.rank then tensorFourierCoeff (fixedCofactorSoftCell B a b f) A *
        tensorFourierCoeff (fixedCofactorSoftCell B (a+xi) b' f) A' else 0) =
      if 5 ≤ B.rank ∧ ∃ C C' : MatrixSpace p r,
          A = tensorOfU a B + tensorOfV b.val C ∧
          A' = tensorOfU (a+xi) B + tensorOfV b'.val C' then
        c a b A * c (a+xi) b' A' else 0 := by
    have hex : (∃ C C' : MatrixSpace p r,
        A = tensorOfU a B + tensorOfV b.val C ∧
        A' = tensorOfU (a+xi) B + tensorOfV b'.val C') ↔
        (∃ C, A = tensorOfU a B + tensorOfV b.val C) ∧
        (∃ C', A' = tensorOfU (a+xi) B + tensorOfV b'.val C') := by
      constructor
      · rintro ⟨C,C',h,h'⟩; exact ⟨⟨C,h⟩,⟨C',h'⟩⟩
      · rintro ⟨⟨C,h⟩,⟨C',h'⟩⟩; exact ⟨C,C',h,h'⟩
    rw [tensorFourierCoeff_fixedCofactorSoftCell_eq_complete,
      tensorFourierCoeff_fixedCofactorSoftCell_eq_complete]
    simp only [hex]
    by_cases hr : 5 ≤ B.rank <;>
      by_cases h : ∃ C, A = tensorOfU a B + tensorOfV b.val C <;>
      by_cases h' : ∃ C', A' = tensorOfU (a+xi) B + tensorOfV b'.val C' <;>
      simp [hr,h,h',c]
  simp_rw [hterms]
  change (if _ then c a b A * c (a+xi) b' A' else 0) = _
  by_cases hc : c a b A = 0
  · simp [hc]
  by_cases hc' : c (a+xi) b' A' = 0
  · simp [hc']
  have ha := elevatedCompleteStrip_coefficient_ne_zero_label a b f A hc
  have ha' := elevatedCompleteStrip_coefficient_ne_zero_label (a+xi) b' f A' hc'
  let av : NonzeroVector p := ⟨a,ha⟩
  let av' : NonzeroVector p := ⟨a+xi,ha'⟩
  have hsum : av.val + av'.val = xi := by
    ext i
    change a i + (a i + xi i) = xi i
    rw [← add_assoc,f2_add_self,zero_add]
  have hclass := elevated_commonP_anchor_iff_existsUnique_cofactor
    av av' b b' hbb xi hxi hsum f A A' hc hc'
  by_cases hanchor : A+A' ∈ tensorCommonPFamilySpace xi b b'
  · obtain ⟨B,hB,hunique⟩ := hclass.mp hanchor
    rw [ite_eq_left hanchor,Finset.sum_eq_single B]
    · exact (ite_eq_left hB).symm
    · intro D _ hne
      have hn : ¬(5 ≤ D.rank ∧ ∃ C C' : MatrixSpace p r,
          A = tensorOfU a D + tensorOfV b.val C ∧
          A' = tensorOfU (a+xi) D + tensorOfV b'.val C') :=
        fun hh => hne (hunique D hh)
      exact ite_eq_right hn
    · simp
  · rw [ite_eq_right hanchor]
    symm
    apply Finset.sum_eq_zero
    intro B _
    have hn : ¬(5 ≤ B.rank ∧ ∃ C C' : MatrixSpace p r,
        A = tensorOfU a B + tensorOfV b.val C ∧
        A' = tensorOfU (a+xi) B + tensorOfV b'.val C') := by
      rintro ⟨hr,C,C',h,h'⟩
      apply hanchor
      apply hclass.mpr
      refine ⟨B,⟨hr,C,C',h,h'⟩,?_⟩
      rintro D ⟨_,E,E',he,he'⟩
      exact tensor_sharedPCofactor_unique av av' b b' hbb D B E C E' C'
        (he.symm.trans h) (he'.symm.trans h')
    exact ite_eq_right hn

/-- Part I, Theorem 5.2: the complete projected common-P family is exactly
the signed sum of its actual rank-five shared-cofactor shift products. -/
theorem elevated_commonP_family_resolution {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q) (hbb : b ≠ b')
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    tensorSubmoduleProjection (tensorCommonPFamilySpace xi b b')
      (fun y => ∑ a : Fin p → F2,
        elevatedSoftTensorProjection 5 Finset.univ
          (tensorSubmoduleProjection (tensorStrip a b.val) f) y *
        elevatedSoftTensorProjection 5 Finset.univ
          (tensorSubmoduleProjection (tensorStrip (a+xi) b'.val) f) y) x =
      ∑ B : MatrixSpace q r, if 5 ≤ B.rank then fixedCofactorShiftProduct B xi b b' f x else 0 := by
  let g (a : Fin p → F2) (b : NonzeroVector q) :=
    elevatedSoftTensorProjection 5 Finset.univ (tensorSubmoduleProjection (tensorStrip a b.val) f)
  let H := tensorSubmoduleProjection (tensorCommonPFamilySpace xi b b')
    (fun y => ∑ a : Fin p → F2, g a b y * g (a+xi) b' y)
  let K (y : TensorSpace p q r) :=
    ∑ B : MatrixSpace q r, if 5 ≤ B.rank then fixedCofactorShiftProduct B xi b b' f y else 0
  have hcoeff (X : TensorSpace p q r) : tensorFourierCoeff H X = tensorFourierCoeff K X := by
    have hright : tensorFourierCoeff K X =
        ∑ B : MatrixSpace q r, ∑ a : Fin p → F2, ∑ A : TensorSpace p q r,
          if 5 ≤ B.rank then tensorFourierCoeff (fixedCofactorSoftCell B a b f) A *
            tensorFourierCoeff (fixedCofactorSoftCell B (a+xi) b' f) (A+X) else 0 := by
      dsimp only [K]
      rw [tensorFourierCoeff_sum]
      apply Finset.sum_congr rfl
      intro B _
      by_cases hr : 5 ≤ B.rank
      · simp only [hr,ite_true]
        unfold fixedCofactorShiftProduct
        rw [tensorFourierCoeff_sum]
        simp_rw [tensorFourierCoeff_mul]
      · simp [hr,tensorFourierCoeff,matrixFourierCoeff,Probability.avg]
    rw [hright]
    dsimp only [H]
    rw [tensorFourierCoeff_tensorSubmoduleProjection,tensorFourierCoeff_sum]
    simp_rw [tensorFourierCoeff_mul]
    calc
      _ = ∑ a : Fin p → F2, ∑ A : TensorSpace p q r,
          if X ∈ tensorCommonPFamilySpace xi b b' then
            tensorFourierCoeff (g a b) A * tensorFourierCoeff (g (a+xi) b') (A+X) else 0 := by
        by_cases hx : X ∈ tensorCommonPFamilySpace xi b b' <;> simp [hx]
      _ = ∑ a : Fin p → F2, ∑ A : TensorSpace p q r, ∑ B : MatrixSpace q r,
          if 5 ≤ B.rank then tensorFourierCoeff (fixedCofactorSoftCell B a b f) A *
            tensorFourierCoeff (fixedCofactorSoftCell B (a+xi) b' f) (A+X) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro A _
        have hh := elevated_commonP_coefficient_pair_resolution a xi hxi b b' hbb f A (A+X)
        have hx : A+(A+X)=X := by
          ext i j k
          change A i j k + (A i j k + X i j k) = X i j k
          rw [← add_assoc,f2_add_self,zero_add]
        rw [hx] at hh
        exact hh
      _ = ∑ a : Fin p → F2, ∑ B : MatrixSpace q r, ∑ A : TensorSpace p q r,
          if 5 ≤ B.rank then tensorFourierCoeff (fixedCofactorSoftCell B a b f) A *
            tensorFourierCoeff (fixedCofactorSoftCell B (a+xi) b' f) (A+X) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  change H x = K x
  rw [tensorFourier_inversion H x,tensorFourier_inversion K x]
  apply Finset.sum_congr rfl
  intro X _
  rw [hcoeff]

end Grassmann.BilinearForms
