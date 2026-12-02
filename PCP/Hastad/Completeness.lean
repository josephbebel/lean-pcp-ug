import PCP.Hastad.Max3Lin
import PCP.Hastad.Soundness

/-!
# Completeness of the Håstad MAX-3LIN inner reduction

The completeness half of Håstad's three-query verifier (*Some optimal inapproximability
results*): for a projection game `G` and noise rate `ρ ≤ 1`, the dictator proof of a strategy
achieving `G.value` is accepted with probability `1/2 + (1/2 - ρ)·G.value`
(`exists_verifierAcceptance_dictator_eq_value`), so the weighted MAX-3LIN instance `max3Lin G ρ`
has value at least that much, and at least `1 - ρ` when `G.value = 1`.  The proof writes the
verifier's acceptance as the average over outer edges of the fixed-edge acceptance and uses the
fixed-edge dictator calculation.
-/

namespace PCP.Hastad

open scoped BigOperators
open Games

noncomputable section

section

open Probability

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Product probabilities can be evaluated by first sampling the left coordinate. -/
theorem fdist_prob_prod_eq_sum_fst (μ : FDist α) (ν : FDist β)
    (E : α × β → Prop) [DecidablePred E] :
    (μ.prod ν).prob E = ∑ a : α, (μ.p a : ℝ) * ν.prob (fun b : β => E (a, b)) := by
  classical
  unfold FDist.prob FDist.probNNReal
  rw [NNReal.coe_sum]
  calc
    (∑ z : α × β, ↑(if E z then (μ.prod ν).p z else 0))
        = ∑ z : α × β, if E z then ((μ.prod ν).p z : ℝ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro z _hz
          by_cases hE : E z <;> simp [hE]
    _ = ∑ z : α × β, if E z then (μ.p z.1 : ℝ) * (ν.p z.2 : ℝ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro z _hz
          rw [FDist.prod_apply]
          by_cases hE : E z <;> simp [hE]
    _ = ∑ a : α, ∑ b : β, if E (a, b) then (μ.p a : ℝ) * (ν.p b : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
    _ = ∑ a : α, (μ.p a : ℝ) * ∑ b : β, if E (a, b) then (ν.p b : ℝ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          calc
            (∑ b : β, if E (a, b) then (μ.p a : ℝ) * (ν.p b : ℝ) else 0)
                = ∑ b : β, (μ.p a : ℝ) * (if E (a, b) then (ν.p b : ℝ) else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro b _hb
                  by_cases hE : E (a, b) <;> simp [hE]
            _ = (μ.p a : ℝ) * ∑ b : β, if E (a, b) then (ν.p b : ℝ) else 0 := by
                  rw [Finset.mul_sum]
    _ = ∑ a : α, (μ.p a : ℝ) * ↑(∑ b : β, if E (a, b) then ν.p b else 0) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          congr 1
          rw [NNReal.coe_sum]
          refine Finset.sum_congr rfl ?_
          intro b _hb
          by_cases hE : E (a, b) <;> simp [hE]

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- Global verifier acceptance is the outer-edge average of fixed-edge acceptance. -/
theorem verifierAcceptance_eq_edgeAverage
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1) :
    verifierAcceptance G P ρ hρ =
      ∑ uv : X × Y, (G.q.p uv : ℝ) * fixedEdgeAcceptance G P ρ hρ uv.1 uv.2 := by
  classical
  simp [verifierAcceptance, sampleDist, fixedEdgeAcceptance, fixedEdgeSampleDist,
    fdist_prob_prod_eq_sum_fst, FDist.prob_map_preimage, Fintype.sum_prod_type,
    FDist.prod_apply, mul_assoc]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  refine Finset.sum_congr rfl ?_
  intro y _hy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro xb _hxb
  rw [Finset.mul_sum]

/-- Dictator proofs achieve exactly the global dictator-acceptance formula. -/
theorem verifierAcceptance_dictator_eq_dictatorAcceptance
    (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1) :
    verifierAcceptance G (InnerProof.dictator G σ) ρ hρ =
      dictatorAcceptance G (ρ : ℝ) σ := by
  classical
  rw [verifierAcceptance_eq_edgeAverage]
  unfold dictatorAcceptance
  refine Finset.sum_congr rfl ?_
  intro uv _huv
  rw [fixedEdgeAcceptance_dictator_eq_edgeAcceptance]

/-- Completeness for the verifier: some strategy's dictator proof is accepted with probability
exactly `1/2 + (1/2 - ρ)·G.value`. -/
theorem exists_verifierAcceptance_dictator_eq_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (ρ : NNReal) (hρ : ρ ≤ 1) :
    ∃ σ : Strategy X Y A B,
      verifierAcceptance G (InnerProof.dictator G σ) ρ hρ =
        1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value := by
  rcases exists_dictatorAcceptance_eq_value (G := G) (ρ := (ρ : ℝ)) with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  rw [verifierAcceptance_dictator_eq_dictatorAcceptance, hσ]

/-- Completeness for the weighted MAX-3LIN instance of the Håstad reduction: its value is at least
`1/2 + (1/2 - ρ)·G.value`. -/
theorem max3Lin_value_ge_completeness
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (ρ : NNReal) (hρ : ρ ≤ 1) :
    1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value ≤ (max3Lin G ρ hρ).value := by
  rcases exists_verifierAcceptance_dictator_eq_value (G := G) (ρ := ρ) hρ with ⟨σ, hσ⟩
  rw [← hσ]
  exact verifierAcceptance_le_max3Lin_value G ρ hρ (InnerProof.dictator G σ)

/-- Perfectly satisfiable outer games give MAX-3LIN value at least `1 - ρ`. -/
theorem max3Lin_value_ge_one_sub_noise_of_value_one
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) (hval : G.value = 1) :
    1 - (ρ : ℝ) ≤ (max3Lin G ρ hρ).value := by
  calc
    1 - (ρ : ℝ) = 1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value := by
      rw [hval]
      ring
    _ ≤ (max3Lin G ρ hρ).value := max3Lin_value_ge_completeness G ρ hρ

end

end

end PCP.Hastad
