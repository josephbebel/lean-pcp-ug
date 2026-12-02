import Grassmann.BilinearForms.Tensor.RankOneWalk

/-!
# Affine tensor packets and their common pure-tensor kernel

The bias `rankOneTensorWalkBias A` of a tensor frequency `A` is the average of the character
`χ_A` over pure tensors `a ⊗ b ⊗ c`. This file averages the bias over an affine packet
`A0 + H` of frequencies (`H` a subspace). By character orthogonality on `H`, the average equals
the average over pure tensors of `χ_{A0}` times the indicator that every frequency in `H`
vanishes there (`avg_affinePacketBias_eq_signedCommonKernel`). It is therefore at most the
density of pure tensors on which the whole linear span of `A0 + H` vanishes, and if an
`α`-fraction of the packet has bias at least `1/4`, that density is at least `α/4`
(`commonKernelDensity_ge_of_denseBiasQuarter`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A finite frequency subspace carries the inherited finite enumeration. -/
noncomputable instance tensorFrequencySubmoduleFintype {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) : Fintype H :=
  Fintype.ofFinite H

/-- Evaluation `A ↦ ⟨A, T⟩` at a fixed tensor `T`, as a linear functional of the tensor
frequency `A`. -/
def tensorEvaluationFunctional {p r q : ℕ} (T : TensorSpace p r q) :
    TensorSpace p r q →ₗ[F2] F2 where
  toFun A :=
    frobeniusPairing (tensorFlattenUV p r q A) (tensorFlattenUV p r q T)
  map_add' A B := by
    rw [show tensorFlattenUV p r q (A + B) =
        tensorFlattenUV p r q A + tensorFlattenUV p r q B by rfl]
    exact frobeniusPairing_add_left _ _ _
  map_smul' s A := by
    rw [show tensorFlattenUV p r q (s • A) =
        s • tensorFlattenUV p r q A by rfl]
    exact frobeniusPairing_smul_left _ _ _

@[simp] theorem tensorEvaluationFunctional_apply {p r q : ℕ}
    (T A : TensorSpace p r q) :
    tensorEvaluationFunctional T A =
      frobeniusPairing (tensorFlattenUV p r q A)
        (tensorFlattenUV p r q T) := by
  rfl

/-- Every frequency in `H` vanishes on the tensor `T`. -/
def tensorPacketCommonKernel {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (T : TensorSpace p r q) : Prop :=
  H ≤ LinearMap.ker (tensorEvaluationFunctional T)

/-- The real indicator of the common evaluation kernel of a frequency
subspace. -/
noncomputable def tensorPacketKernelIndicator {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (T : TensorSpace p r q) : ℝ := by
  classical
  exact if tensorPacketCommonKernel H T then 1 else 0

/-- The linear span of an affine packet `A0 + H`. -/
def affinePacketSpan {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (A0 : TensorSpace p r q) :
    Submodule F2 (TensorSpace p r q) :=
  H ⊔ F2 ∙ A0

theorem tensorCharacter_eq_f2Sign_evaluation {p r q : ℕ}
    (A T : TensorSpace p r q) :
    tensorCharacter A T =
      Grassmann.f2Sign (tensorEvaluationFunctional T A) := by
  rfl

/-- Tensor characters are multiplicative in their frequency. -/
theorem tensorCharacter_add_frequency {p r q : ℕ}
    (A B T : TensorSpace p r q) :
    tensorCharacter (A + B) T =
      tensorCharacter A T * tensorCharacter B T := by
  unfold tensorCharacter
  rw [show tensorFlattenUV p r q (A + B) =
      tensorFlattenUV p r q A + tensorFlattenUV p r q B by rfl]
  exact matrixCharacter_add _ _ _

/-- Exact character orthogonality on a tensor-frequency subspace. -/
theorem avg_tensorCharacter_submodule {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (T : TensorSpace p r q) :
    Probability.avg (fun A : H => tensorCharacter A.1 T) =
      tensorPacketKernelIndicator H T := by
  classical
  let phi : H →ₗ[F2] F2 := (tensorEvaluationFunctional T).comp H.subtype
  rw [show (fun A : H => tensorCharacter A.1 T) =
      fun A : H => Grassmann.f2Sign (phi A) by
    funext A
    rfl]
  by_cases hkernel : tensorPacketCommonKernel H T
  · rw [tensorPacketKernelIndicator, ite_eq_left hkernel]
    apply Grassmann.avg_f2Sign_linearMap_eq_one_of_eq_zero
    apply LinearMap.ext
    intro A
    exact LinearMap.mem_ker.mp (hkernel A.property)
  · rw [tensorPacketKernelIndicator, ite_eq_right hkernel]
    apply Grassmann.avg_f2Sign_linearMap_eq_zero_of_ne_zero
    intro hzero
    apply hkernel
    intro A hA
    rw [LinearMap.mem_ker]
    have hvalue := LinearMap.congr_fun hzero (⟨A, hA⟩ : H)
    simpa [phi] using hvalue

/-- Tensor-walk bias is nonnegative: after averaging one tensor coordinate it
is an average of inverse powers of two. -/
theorem rankOneTensorWalkBias_nonneg {p r q : ℕ}
    (A : TensorSpace p r q) :
    0 ≤ rankOneTensorWalkBias A := by
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  apply Probability.avg_nonneg
  intro b
  positivity

/-- The signed indicator left by averaging over `H` is pointwise bounded by
the common-kernel indicator for the whole linear span of `A0 + H`. -/
theorem signedKernelIndicator_le_spanKernelIndicator {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (A0 T : TensorSpace p r q) :
    tensorCharacter A0 T * tensorPacketKernelIndicator H T ≤
      tensorPacketKernelIndicator (affinePacketSpan H A0) T := by
  classical
  by_cases hH : tensorPacketCommonKernel H T
  · by_cases hA : tensorEvaluationFunctional T A0 = 0
    · have hspan : tensorPacketCommonKernel (affinePacketSpan H A0) T := by
        apply sup_le hH
        rw [Submodule.span_singleton_le_iff_mem]
        exact LinearMap.mem_ker.mpr hA
      rw [tensorPacketKernelIndicator, ite_eq_left hH,
        tensorPacketKernelIndicator, ite_eq_left hspan,
        tensorCharacter_eq_f2Sign_evaluation, hA]
      norm_num
    · have hAspan : A0 ∈ affinePacketSpan H A0 :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self A0)
      have hnspan : ¬tensorPacketCommonKernel (affinePacketSpan H A0) T := by
        intro hspan
        exact hA (LinearMap.mem_ker.mp (hspan hAspan))
      have hAone : tensorEvaluationFunctional T A0 = 1 :=
        (f2_eq_zero_or_one _).resolve_left hA
      rw [tensorPacketKernelIndicator, ite_eq_left hH,
        tensorPacketKernelIndicator, ite_eq_right hnspan,
        tensorCharacter_eq_f2Sign_evaluation, hAone]
      norm_num
  · have hnspan : ¬tensorPacketCommonKernel (affinePacketSpan H A0) T := by
      intro hspan
      apply hH
      exact le_sup_left.trans hspan
    rw [tensorPacketKernelIndicator, ite_eq_right hH,
      tensorPacketKernelIndicator, ite_eq_right hnspan]
    norm_num

/-- Averaging the tensor-walk bias over the
affine packet `A0 + H` leaves the `A0` character times the indicator of the
common evaluation kernel of `H`. -/
theorem avg_affinePacketBias_eq_signedCommonKernel {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (A0 : TensorSpace p r q) :
    Probability.avg (fun B : H => rankOneTensorWalkBias (A0 + B.1)) =
      Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 =>
            tensorCharacter A0 (pureTensor a b c) *
              tensorPacketKernelIndicator H (pureTensor a b c)))) := by
  unfold rankOneTensorWalkBias
  calc
    Probability.avg (fun B : H =>
        Probability.avg (fun c : Fin q → F2 =>
          Probability.avg (fun b : Fin r → F2 =>
            Probability.avg (fun a : Fin p → F2 =>
              tensorCharacter (A0 + B.1) (pureTensor a b c))))) =
      Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun B : H =>
          Probability.avg (fun b : Fin r → F2 =>
            Probability.avg (fun a : Fin p → F2 =>
              tensorCharacter (A0 + B.1) (pureTensor a b c))))) := by
        exact Probability.avg_avg_comm _
    _ = Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun B : H =>
            Probability.avg (fun a : Fin p → F2 =>
              tensorCharacter (A0 + B.1) (pureTensor a b c))))) := by
        apply Probability.avg_eq_of_const
        intro c
        exact Probability.avg_avg_comm _
    _ = Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 =>
            Probability.avg (fun B : H =>
              tensorCharacter (A0 + B.1) (pureTensor a b c))))) := by
        apply Probability.avg_eq_of_const
        intro c
        apply Probability.avg_eq_of_const
        intro b
        exact Probability.avg_avg_comm _
    _ = Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 =>
            tensorCharacter A0 (pureTensor a b c) *
              tensorPacketKernelIndicator H (pureTensor a b c)))) := by
        apply Probability.avg_eq_of_const
        intro c
        apply Probability.avg_eq_of_const
        intro b
        apply Probability.avg_eq_of_const
        intro a
        rw [show (fun B : H =>
            tensorCharacter (A0 + B.1) (pureTensor a b c)) =
          fun B : H =>
            tensorCharacter A0 (pureTensor a b c) *
              tensorCharacter B.1 (pureTensor a b c) by
            funext B
            rw [tensorCharacter_add_frequency]]
        rw [Probability.avg_mul_left, avg_tensorCharacter_submodule]

/-- The affine-packet average bias is at most the density of the common pure-
tensor kernel of the packet's linear span. -/
theorem affinePacketBias_le_commonKernelDensity {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (A0 : TensorSpace p r q) :
    Probability.avg (fun B : H => rankOneTensorWalkBias (A0 + B.1)) ≤
      Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 =>
            tensorPacketKernelIndicator (affinePacketSpan H A0)
              (pureTensor a b c)))) := by
  rw [avg_affinePacketBias_eq_signedCommonKernel]
  apply Probability.avg_le_avg
  intro c
  apply Probability.avg_le_avg
  intro b
  apply Probability.avg_le_avg
  intro a
  exact signedKernelIndicator_le_spanKernelIndicator H A0 (pureTensor a b c)

/-- If an `α`-fraction of an affine packet `A0 + H` satisfies a predicate `P`, and every
frequency satisfying `P` has tensor-walk bias at least `1/4`, then the whole linear span of the
packet vanishes on at least an `α/4` fraction of pure tensors. -/
theorem commonKernelDensity_ge_of_denseBiasQuarter {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (A0 : TensorSpace p r q)
    (P : TensorSpace p r q → Prop) [DecidablePred P] (alpha : ℝ)
    (hdensity : alpha ≤ Probability.avg (fun B : H =>
      if P (A0 + B.1) then (1 : ℝ) else 0))
    (hbias : ∀ B : H, P (A0 + B.1) →
      1 / 4 ≤ rankOneTensorWalkBias (A0 + B.1)) :
    alpha / 4 ≤
      Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 =>
            tensorPacketKernelIndicator (affinePacketSpan H A0)
              (pureTensor a b c)))) := by
  have hpoint : ∀ B : H,
      (1 / 4 : ℝ) * (if P (A0 + B.1) then 1 else 0) ≤
        rankOneTensorWalkBias (A0 + B.1) := by
    intro B
    by_cases hP : P (A0 + B.1)
    · rw [ite_eq_left hP, mul_one]
      exact hbias B hP
    · rw [ite_eq_right hP, mul_zero]
      exact rankOneTensorWalkBias_nonneg _
  have hpacket :
      alpha / 4 ≤ Probability.avg (fun B : H =>
        rankOneTensorWalkBias (A0 + B.1)) := by
    calc
      alpha / 4 = (1 / 4 : ℝ) * alpha := by ring
      _ ≤ (1 / 4 : ℝ) * Probability.avg (fun B : H =>
          if P (A0 + B.1) then (1 : ℝ) else 0) := by
        exact mul_le_mul_of_nonneg_left hdensity (by norm_num)
      _ = Probability.avg (fun B : H =>
          (1 / 4 : ℝ) * (if P (A0 + B.1) then 1 else 0)) := by
        rw [Probability.avg_mul_left]
      _ ≤ Probability.avg (fun B : H =>
          rankOneTensorWalkBias (A0 + B.1)) :=
        Probability.avg_le_avg hpoint
  exact hpacket.trans (affinePacketBias_le_commonKernelDensity H A0)

end
end Grassmann.BilinearForms
