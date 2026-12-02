import Grassmann.Pseudorandom.Section7.DeltaFubini

/-!
# Heterogeneous four-fiber reindexing

A generalization of `sum_four_deltaFiberWeight_indicator_eq` in which the four source families
have different frequency types `L₁, …, L₄` and the zero-sum indicator is replaced by an arbitrary
joint weight. This is the finite Fubini identity for the four distinct source types in equation
(30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators

universe u v

/-- Fubini for four fibers with different frequency maps: summing
`∏ᵢ deltaFiberValue amplitudeᵢ freqᵢ ℓᵢ · joint ℓ₁ ℓ₂ ℓ₃ ℓ₄` over all `(ℓ₁, …, ℓ₄)` equals summing
`∏ᵢ amplitudeᵢ sᵢ · joint (freq₁ s₁) … (freq₄ s₄)` over all sources `(s₁, …, s₄)`. -/
theorem sum_four_deltaFiberValue_mul
    {S1 S2 S3 S4 : Type u} {L1 L2 L3 L4 : Type v}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [Fintype L1] [Fintype L2] [Fintype L3] [Fintype L4]
    [DecidableEq L1] [DecidableEq L2] [DecidableEq L3] [DecidableEq L4]
    (amplitude1 : S1 → ℝ) (freq1 : S1 → L1)
    (amplitude2 : S2 → ℝ) (freq2 : S2 → L2)
    (amplitude3 : S3 → ℝ) (freq3 : S3 → L3)
    (amplitude4 : S4 → ℝ) (freq4 : S4 → L4)
    (joint : L1 → L2 → L3 → L4 → ℝ) :
    (∑ live1 : L1, ∑ live2 : L2, ∑ live3 : L3, ∑ live4 : L4,
      deltaFiberValue amplitude1 freq1 live1 *
        (deltaFiberValue amplitude2 freq2 live2 *
          (deltaFiberValue amplitude3 freq3 live3 *
            (deltaFiberValue amplitude4 freq4 live4 *
              joint live1 live2 live3 live4)))) =
      ∑ source1 : S1, ∑ source2 : S2, ∑ source3 : S3, ∑ source4 : S4,
        amplitude1 source1 *
          (amplitude2 source2 *
            (amplitude3 source3 *
              (amplitude4 source4 *
                joint (freq1 source1) (freq2 source2)
                  (freq3 source3) (freq4 source4)))) := by
  rw [show (∑ live1 : L1, ∑ live2 : L2, ∑ live3 : L3, ∑ live4 : L4,
      deltaFiberValue amplitude1 freq1 live1 *
        (deltaFiberValue amplitude2 freq2 live2 *
          (deltaFiberValue amplitude3 freq3 live3 *
            (deltaFiberValue amplitude4 freq4 live4 *
              joint live1 live2 live3 live4)))) =
      ∑ live1 : L1, deltaFiberValue amplitude1 freq1 live1 *
        ∑ live2 : L2, ∑ live3 : L3, ∑ live4 : L4,
          deltaFiberValue amplitude2 freq2 live2 *
            (deltaFiberValue amplitude3 freq3 live3 *
              (deltaFiberValue amplitude4 freq4 live4 *
                joint live1 live2 live3 live4)) by
    apply Finset.sum_congr rfl
    intro live1 _
    simp_rw [Finset.mul_sum]]
  rw [sum_deltaFiberValue_mul]
  apply Finset.sum_congr rfl
  intro source1 _
  rw [show (∑ live2 : L2, ∑ live3 : L3, ∑ live4 : L4,
      deltaFiberValue amplitude2 freq2 live2 *
        (deltaFiberValue amplitude3 freq3 live3 *
          (deltaFiberValue amplitude4 freq4 live4 *
            joint (freq1 source1) live2 live3 live4))) =
      ∑ live2 : L2, deltaFiberValue amplitude2 freq2 live2 *
        ∑ live3 : L3, ∑ live4 : L4,
          deltaFiberValue amplitude3 freq3 live3 *
            (deltaFiberValue amplitude4 freq4 live4 *
              joint (freq1 source1) live2 live3 live4) by
    apply Finset.sum_congr rfl
    intro live2 _
    simp_rw [Finset.mul_sum]]
  rw [sum_deltaFiberValue_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro source2 _
  rw [show (∑ live3 : L3, ∑ live4 : L4,
      deltaFiberValue amplitude3 freq3 live3 *
        (deltaFiberValue amplitude4 freq4 live4 *
          joint (freq1 source1) (freq2 source2) live3 live4)) =
      ∑ live3 : L3, deltaFiberValue amplitude3 freq3 live3 *
        ∑ live4 : L4, deltaFiberValue amplitude4 freq4 live4 *
          joint (freq1 source1) (freq2 source2) live3 live4 by
    apply Finset.sum_congr rfl
    intro live3 _
    rw [Finset.mul_sum]]
  rw [sum_deltaFiberValue_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro source3 _
  rw [sum_deltaFiberValue_mul]
  simp_rw [Finset.mul_sum]

end Grassmann.Pseudorandom
