import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorExistence
import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorUniqueness
import Grassmann.BilinearForms.Fiber.Family.CommonFamilyGrouping
import Grassmann.BilinearForms.Fiber.Filter.ElevatedCutoffProjection
import Grassmann.BilinearForms.Fiber.Fourier.RepeatedTransverseRankSeparation

/-! Part I, Lemma 5.1: unique high-rank cofactor on actual elevated support. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- The literal common-P output anchor selects one shared cofactor of rank
at least five, for actual nonzero complete-strip cutoff-five coefficients. -/
theorem elevated_commonP_anchor_iff_existsUnique_cofactor {p q r : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q) (hbb : b ≠ b')
    (xi : Fin p → F2) (hxi : xi ≠ 0) (hsum : a.val + a'.val = xi)
    (f : TensorSpace p q r → ℝ) (A A' : TensorSpace p q r)
    (hc : tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
      (tensorSubmoduleProjection (tensorStrip a.val b.val) f)) A ≠ 0)
    (hc' : tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
      (tensorSubmoduleProjection (tensorStrip a'.val b'.val) f)) A' ≠ 0) :
    A + A' ∈ tensorCommonPFamilySpace xi b b' ↔
      ∃! B : MatrixSpace q r, 5 ≤ B.rank ∧ ∃ C C' : MatrixSpace p r,
        A = tensorOfU a.val B + tensorOfV b.val C ∧
        A' = tensorOfU a'.val B + tensorOfV b'.val C' := by
  rw [elevatedSoftTensorProjection_complete_eq_centered 5 (by omega)] at hc hc'
  obtain ⟨hA,_,hQ,_⟩ := elevatedSoftCentered_coefficient_ne_zero_support 5 a b f A hc
  obtain ⟨hA',_⟩ := elevatedSoftCentered_coefficient_ne_zero_support 5 a' b' f A' hc'
  have haa : a ≠ a' := by
    intro hh
    apply hxi
    rw [← hsum,hh]
    ext i
    exact f2_add_self _
  have hflag : (A+A' ∈ tensorCommonPFamilySpace xi b b') ↔
      tensorCommonPCofactor (A+A') a.val a'.val b.val b'.val := by
    unfold tensorCommonPFamilySpace tensorCommonPCofactor
    rw [hsum]
  rw [hflag, tensorCommonPCofactor_iff_exists_shared a a' b b' haa A A' (A+A') hA hA' rfl]
  have hBrank (B : MatrixSpace q r) (C : MatrixSpace p r)
      (h : A = tensorOfU a.val B + tensorOfV b.val C) : 5 ≤ B.rank := by
    have he : (fun j i k => A i j k) = tensorOfU b.val C + tensorOfV a.val B := by
      rw [h]
      ext j i k
      change a.val i * B j k + b.val j * C i k = b.val j * C i k + a.val i * B j k
      ring
    have hh := tensorStrip_rankP_le_cofactor_rank_add_one b a.val C B
    rw [← he] at hh
    change (tensorFlattenV p q r A).rank ≤ B.rank + 1 at hh
    omega
  constructor
  · rintro ⟨B,C,C',h,h'⟩
    refine ⟨B,⟨hBrank B C h,C,C',h,h'⟩,?_⟩
    rintro D ⟨_,E,E',he,he'⟩
    exact tensor_sharedPCofactor_unique a a' b b' hbb D B E C E' C'
      (he.symm.trans h) (he'.symm.trans h')
  · rintro ⟨B,⟨_,C,C',h,h'⟩,_⟩
    exact ⟨B,C,C',h,h'⟩

end Grassmann.BilinearForms
