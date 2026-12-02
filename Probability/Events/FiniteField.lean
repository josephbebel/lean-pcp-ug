import Probability.Events.Product
import Probability.Events.Bounds

/-!
# Zero probabilities of affine and bilinear expressions over a finite field

A nonconstant affine function `y ↦ c y + d` on a finite field `K` vanishes with probability
`1/|K|`, and a bilinear-affine expression `δxy + rx + sy + t` with `δ ≠ 0` vanishes on at most a
`2/|K|` fraction of pairs `(x, y)`. The second bound is the two-variable Schwartz–Zippel step in
the proof of Lemma 6.12 of Dinur–Harsha–Kindler, "Polynomially low error PCPs with polyloglog n
queries via modular composition" (soundness of the quadratic-Hadamard checks against linear
provers): once all other coordinates of the multiplication test are fixed, the test passes on at
most a `2/|K|` fraction of the remaining pairs.
-/

namespace Probability

open scoped BigOperators

noncomputable section

/-- A nonconstant affine function on a finite field has a single zero. -/
theorem affine_zero_eventProb {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {c : K} (hc : c ≠ 0) (d : K) :
    eventProb (fun y : K => c * y + d = 0) = 1 / (Fintype.card K : ℝ) := by
  classical
  change Probability.avg (fun y : K => propIndicator (c * y + d = 0)) =
    1 / (Fintype.card K : ℝ)
  unfold Probability.avg
  rw [Finset.sum_eq_single (-d / c)]
  · have hroot : c * (-d / c) + d = 0 := by
      field_simp [hc]
      ring
    simp [propIndicator, hroot]
  · intro y _hy hyroot
    have hne : c * y + d ≠ 0 := by
      intro hzero
      apply hyroot
      rw [eq_div_iff hc]
      linear_combination hzero
    simp [propIndicator, hne]
  · intro hmem
    simp at hmem

/--
Two-variable Schwartz–Zippel bound: if `δ ≠ 0`, the bilinear-affine expression
`δxy + rx + sy + t` vanishes on at most a `2 / |K|` fraction of pairs `(x, y) ∈ K × K`.
-/
theorem bilinearAffine_zero_eventProb_le_two_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {δ r s t : K} (hδ : δ ≠ 0) :
    eventProb (fun xy : K × K => δ * xy.1 * xy.2 + r * xy.1 + s * xy.2 + t = 0)
      ≤ 2 / (Fintype.card K : ℝ) := by
  classical
  rw [eventProb_prod_eq_avg_right]
  calc
    Probability.avg
        (fun x : K =>
          eventProb fun y : K => δ * x * y + r * x + s * y + t = 0)
        ≤ Probability.avg
            (fun x : K =>
              propIndicator (δ * x + s = 0) + 1 / (Fintype.card K : ℝ)) := by
          apply Probability.avg_le_avg'
          intro x
          by_cases hx : δ * x + s = 0
          · have hprob := eventProb_le_one
                (fun y : K => δ * x * y + r * x + s * y + t = 0)
            have hnonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
              exact div_nonneg zero_le_one (Nat.cast_nonneg _)
            have hone : (1 : ℝ) ≤ 1 + 1 / (Fintype.card K : ℝ) := by
              linarith
            simpa [propIndicator, hx] using le_trans hprob hone
          · have hfiber :
                eventProb (fun y : K => δ * x * y + r * x + s * y + t = 0) =
                  1 / (Fintype.card K : ℝ) := by
              have heq :
                  (fun y : K => δ * x * y + r * x + s * y + t = 0) =
                    (fun y : K => (δ * x + s) * y + (r * x + t) = 0) := by
                funext y
                apply propext
                constructor
                · intro h
                  calc
                    (δ * x + s) * y + (r * x + t) =
                        δ * x * y + r * x + s * y + t := by
                          ring
                    _ = 0 := h
                · intro h
                  calc
                    δ * x * y + r * x + s * y + t =
                        (δ * x + s) * y + (r * x + t) := by
                          ring
                    _ = 0 := h
              rw [heq]
              exact affine_zero_eventProb hx (r * x + t)
            simp [propIndicator, hx, hfiber]
    _ = eventProb (fun x : K => δ * x + s = 0) + 1 / (Fintype.card K : ℝ) := by
          rw [avg_add_const]
          rfl
    _ = 1 / (Fintype.card K : ℝ) + 1 / (Fintype.card K : ℝ) := by
          rw [affine_zero_eventProb hδ s]
    _ = 2 / (Fintype.card K : ℝ) := by
          ring

end

end Probability
