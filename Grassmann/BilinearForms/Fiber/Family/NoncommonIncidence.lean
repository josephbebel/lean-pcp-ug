import Grassmann.BilinearForms.Fiber.Family.NoncommonFactorSupport
import Grassmann.BilinearForms.Fiber.Family.NoncommonAggregate

/-! HR3.11: counting whole noncommon signed strip-pair convolutions. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- At a low-R-rank output, at most 2^32 whole ordered strip pairs have
nonzero signed convolution and neither common cofactor. -/
theorem tensorSoftStripPairConvolution_neither_common_card_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r)
    (hR : (tensorFlattenUV p q r X).rank ≤ 3) :
    (Finset.univ.filter fun st :
        (NonzeroVector p × NonzeroVector q) × (NonzeroVector p × NonzeroVector q) =>
      st.1.1 ≠ st.2.1 ∧ st.1.2 ≠ st.2.2 ∧
      ¬ tensorCommonPCofactor X st.1.1.val st.2.1.val st.1.2.val st.2.2.val ∧
      ¬ tensorCommonQCofactor X st.1.1.val st.2.1.val st.1.2.val st.2.2.val ∧
      tensorSoftStripPairConvolution f st.1 st.2 X ≠ 0).card ≤ 2 ^ 32 := by
  let T := Finset.univ.filter fun st :
      (NonzeroVector p × NonzeroVector q) × (NonzeroVector p × NonzeroVector q) =>
    st.1.1 ≠ st.2.1 ∧ st.1.2 ≠ st.2.2 ∧
    ¬ tensorCommonPCofactor X st.1.1.val st.2.1.val st.1.2.val st.2.2.val ∧
    ¬ tensorCommonQCofactor X st.1.1.val st.2.1.val st.1.2.val st.2.2.val ∧
    tensorSoftStripPairConvolution f st.1 st.2 X ≠ 0
  change T.card ≤ 2 ^ 32
  have hsupport (st) (hst : st ∈ T) :
      (st.1.1.val ∈ tensorPModeSpace X ∧ st.2.1.val ∈ tensorPModeSpace X) ∧
      (st.1.2.val ∈ tensorQModeSpace X ∧ st.2.2.val ∈ tensorQModeSpace X) ∧
      Module.finrank F2 (tensorPModeSpace X) ≤ 8 ∧
      Module.finrank F2 (tensorQModeSpace X) ≤ 8 := by
    obtain ⟨_, _, hP, hQ, hC⟩ := (Finset.mem_filter.mp hst).2
    obtain ⟨A, hA, hAX⟩ := tensorSoftStripPairConvolution_ne_zero_witness f st.1 st.2 X hC
    have he : X = A + (A + X) := by
      ext i j k
      change X i j k = A i j k + (A i j k + X i j k)
      rw [← add_assoc, f2_add_self, zero_add]
    have hX : X ∈ tensorStrip st.1.1.val st.1.2.val ⊔ tensorStrip st.2.1.val st.2.2.val := by
      rw [he]
      exact Submodule.add_mem_sup hA.1 hAX.1
    refine ⟨tensor_not_commonP_factors_mem _ _ _ _ A (A + X) X hA.1 hAX.1 he
      (by omega) (by omega) hP, ?_, ?_⟩
    · exact tensor_not_commonQ_factors_mem _ _ _ _ A (A + X) X hA.1 hAX.1 he
        (by omega) (by omega) hQ
    · exact tensorModeSpaces_finrank_le_eight_of_mem_two_strips X _ _ _ _ hX hR
  by_cases hempty : T = ∅
  · simp [hempty]
  obtain ⟨st, hst⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hdim := (hsupport st hst).2.2
  let E := tensorPModeSpace X
  let F := tensorQModeSpace X
  let encode (t : T) : (E × F) × (E × F) :=
    ((⟨t.val.1.1.val, (hsupport t.val t.property).1.1⟩,
      ⟨t.val.1.2.val, (hsupport t.val t.property).2.1.1⟩),
     (⟨t.val.2.1.val, (hsupport t.val t.property).1.2⟩,
      ⟨t.val.2.2.val, (hsupport t.val t.property).2.1.2⟩))
  have hinj : Function.Injective encode := by
    intro s t he
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        exact congrArg (fun y : (E × F) × (E × F) => y.1.1.val) he
      · apply Subtype.ext
        exact congrArg (fun y : (E × F) × (E × F) => y.1.2.val) he
    · apply Prod.ext
      · apply Subtype.ext
        exact congrArg (fun y : (E × F) × (E × F) => y.2.1.val) he
      · apply Subtype.ext
        exact congrArg (fun y : (E × F) × (E × F) => y.2.2.val) he
  have hE : Fintype.card E ≤ 2 ^ 8 := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    change 2 ^ Module.finrank F2 E ≤ 2 ^ 8
    exact Nat.pow_le_pow_right (by decide) hdim.1
  have hF : Fintype.card F ≤ 2 ^ 8 := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    change 2 ^ Module.finrank F2 F ≤ 2 ^ 8
    exact Nat.pow_le_pow_right (by decide) hdim.2
  have hc := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe] at hc
  simp only [Fintype.card_prod] at hc
  calc
    T.card ≤ (Fintype.card E * Fintype.card F) * (Fintype.card E * Fintype.card F) := hc
    _ ≤ (2 ^ 8 * 2 ^ 8) * (2 ^ 8 * 2 ^ 8) :=
      Nat.mul_le_mul (Nat.mul_le_mul hE hF) (Nat.mul_le_mul hE hF)
    _ = 2 ^ 32 := by norm_num

end Grassmann.BilinearForms
