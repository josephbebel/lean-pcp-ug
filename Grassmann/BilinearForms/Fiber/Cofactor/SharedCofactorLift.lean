import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorExistence
import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorUniqueness
import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorEnergy
import Grassmann.BilinearForms.Fiber.Family.CommonPriorityGrouping

/-! HR3.20--21: the complete signed lift into shared-cofactor incidences. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- On actual retained coefficients, commonP is exactly one shared-cofactor
incidence. The signed coefficient product is unchanged. -/
theorem tensorSoftCentered_commonP_pair_lift {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (a a' : NonzeroVector p) (b b' : NonzeroVector q)
    (haa : a ≠ a') (hbb : b ≠ b') (A X : TensorSpace p q r)
    (hX : (tensorFlattenUV p q r X).rank = 3) :
    (if tensorCommonPCofactor X a.val a'.val b.val b'.val then
      tensorFourierCoeff (softTensorProjection Finset.univ (tensorCenteredStripProjection a b f)) A *
      tensorFourierCoeff (softTensorProjection Finset.univ (tensorCenteredStripProjection a' b' f)) (A+X)
    else 0) =
      ∑ B : MatrixSpace q r,
        if B ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A ∧
            B ∈ tensorSharedPCofactorsAtRankThreeOutputs a' b' (A+X) then
          tensorFourierCoeff (softTensorProjection Finset.univ (tensorCenteredStripProjection a b f)) A *
          tensorFourierCoeff (softTensorProjection Finset.univ (tensorCenteredStripProjection a' b' f)) (A+X)
        else 0 := by
  let d := tensorFourierCoeff (softTensorProjection Finset.univ (tensorCenteredStripProjection a b f)) A
  let d' := tensorFourierCoeff (softTensorProjection Finset.univ (tensorCenteredStripProjection a' b' f)) (A+X)
  change (if tensorCommonPCofactor X a.val a'.val b.val b'.val then d*d' else 0) =
    ∑ B : MatrixSpace q r, if B ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A ∧
      B ∈ tensorSharedPCofactorsAtRankThreeOutputs a' b' (A+X) then d*d' else 0
  by_cases hd : d*d' = 0
  · simp [hd]
  have hA := tensorSoftCentered_coefficient_ne_zero_support a b f A (mul_ne_zero_iff.mp hd).1
  have hA' := tensorSoftCentered_coefficient_ne_zero_support a' b' f (A+X) (mul_ne_zero_iff.mp hd).2
  have hx : A + (A+X) = X := by
    ext i j k
    change A i j k + (A i j k + X i j k) = X i j k
    rw [← add_assoc, f2_add_self, zero_add]
  have hx' : (A+X) + A = X := (add_comm _ _).trans hx
  have hequiv := tensorCommonPCofactor_iff_exists_shared a a' b b' haa A (A+X) X hA.1 hA'.1 hx.symm
  have hrep (B : MatrixSpace q r)
      (hB : B ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A ∧
        B ∈ tensorSharedPCofactorsAtRankThreeOutputs a' b' (A+X)) :
      ∃ C C' : MatrixSpace p r,
        A = tensorOfU a.val B + tensorOfV b.val C ∧
        A+X = tensorOfU a'.val B + tensorOfV b'.val C' := by
    obtain ⟨_, _, _, C, _, _, _, hC, _, _, _⟩ := (Finset.mem_filter.mp hB.1).2
    obtain ⟨_, _, _, C', _, _, _, hC', _, _, _⟩ := (Finset.mem_filter.mp hB.2).2
    exact ⟨C, C', hC, hC'⟩
  by_cases hp : tensorCommonPCofactor X a.val a'.val b.val b'.val
  · obtain ⟨B, C, C', hC, hC'⟩ := hequiv.mp hp
    have hB : B ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A ∧
        B ∈ tensorSharedPCofactorsAtRankThreeOutputs a' b' (A+X) := by
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          a', b', A+X, C, C', haa, hbb, hC, hC', (by omega), (by rw [hx]; exact hX)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          a, b, A, C', C, Ne.symm haa, Ne.symm hbb, hC', hC,
          (by omega), (by rw [hx']; exact hX)⟩
    rw [ite_eq_left hp, Finset.sum_eq_single B]
    · simp [hB]
    · intro D _ hDB
      have hn : ¬(D ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A ∧
          D ∈ tensorSharedPCofactorsAtRankThreeOutputs a' b' (A+X)) := by
        intro hD
        obtain ⟨E, E', hE, hE'⟩ := hrep D hD
        exact hDB (tensor_sharedPCofactor_unique a a' b b' hbb D B E C E' C'
          (hE.symm.trans hC) (hE'.symm.trans hC'))
      simp [hn]
    · simp
  · rw [ite_eq_right hp]
    symm
    apply Finset.sum_eq_zero
    intro B _
    have hn : ¬(B ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A ∧
        B ∈ tensorSharedPCofactorsAtRankThreeOutputs a' b' (A+X)) := by
      intro hB
      obtain ⟨C, C', hC, hC'⟩ := hrep B hB
      exact hp (hequiv.mpr ⟨B, C, C', hC, hC'⟩)
    simp [hn]

/-- HR3.21: every actual common-P group is the complete signed sum over
shared cofactors. The B-sum is not squared or bounded separately. -/
theorem tensorCommonPFamilyConvolution_sharedCofactor_lift {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (u : Fin p → F2) (b b' : NonzeroVector q)
    (hu : u ≠ 0) (hbb : b ≠ b') (X : TensorSpace p q r)
    (hX : (tensorFlattenUV p q r X).rank = 3) :
    tensorCommonPFamilyConvolution f u b b' X =
      ∑ B : MatrixSpace q r, ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
        ∑ A : TensorSpace p q r,
          if a.val + a'.val = u ∧
              B ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A ∧
              B ∈ tensorSharedPCofactorsAtRankThreeOutputs a' b' (A+X) then
            tensorFourierCoeff (softTensorProjection Finset.univ
              (tensorCenteredStripProjection a b f)) A *
            tensorFourierCoeff (softTensorProjection Finset.univ
              (tensorCenteredStripProjection a' b' f)) (A+X)
          else 0 := by
  have hpair (a a' : NonzeroVector p) :
      (if a.val + a'.val = u ∧ tensorCommonPCofactor X a.val a'.val b.val b'.val then
        tensorSoftStripPairConvolution f (a,b) (a',b') X else 0) =
      ∑ A : TensorSpace p q r, ∑ B : MatrixSpace q r,
        if a.val + a'.val = u ∧
            B ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A ∧
            B ∈ tensorSharedPCofactorsAtRankThreeOutputs a' b' (A+X) then
          tensorFourierCoeff (softTensorProjection Finset.univ
            (tensorCenteredStripProjection a b f)) A *
          tensorFourierCoeff (softTensorProjection Finset.univ
            (tensorCenteredStripProjection a' b' f)) (A+X)
        else 0 := by
    by_cases hs : a.val + a'.val = u
    · have haa : a ≠ a' := (nonzeroVector_add_ne_zero_iff a a').mp (hs ▸ hu)
      simp only [hs, true_and]
      calc
        _ = ∑ A : TensorSpace p q r,
            if tensorCommonPCofactor X a.val a'.val b.val b'.val then
              tensorFourierCoeff (softTensorProjection Finset.univ
                (tensorCenteredStripProjection a b f)) A *
              tensorFourierCoeff (softTensorProjection Finset.univ
                (tensorCenteredStripProjection a' b' f)) (A+X)
            else 0 := by
          by_cases hp : tensorCommonPCofactor X a.val a'.val b.val b'.val <;>
            simp [hp, tensorSoftStripPairConvolution]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro A _
          exact tensorSoftCentered_commonP_pair_lift f a a' b b' haa hbb A X hX
    · simp [hs]
  unfold tensorCommonPFamilyConvolution
  simp_rw [hpair]
  simp_rw [Finset.sum_comm (γ := TensorSpace p q r) (α := MatrixSpace q r),
    Finset.sum_comm (γ := NonzeroVector p) (α := MatrixSpace q r)]

end Grassmann.BilinearForms
