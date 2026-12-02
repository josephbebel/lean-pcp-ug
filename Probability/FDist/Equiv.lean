import Probability.FDist.Conditioning
import Probability.FDist.TotalVariation.DataProcessing

/-!
# Total variation and finite equivalences

Pushing two finite distributions forward along an equivalence preserves their total variation
distance, point masses of such a pushforward are pulled-back point masses, and conditioning
commutes with the pushforward. These are used to compare equivalent representations of a
transcript, for example `((x, y), (s, t))` (questions, answers) against `((x, s), (y, t))` (each
player's question and answer), related by `edgeVisibleEquiv`.
-/

namespace Probability

noncomputable section

/-- The regrouping `((x, y), (s, t)) ↦ ((x, s), (y, t))`, from a pair of questions with a pair of
answers to the two players' question–answer pairs. -/
def edgeVisibleEquiv (X Y S T : Type*) :
    ((X × Y) × (S × T)) ≃ ((X × S) × (Y × T)) where
  toFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  left_inv := by
    intro z
    rcases z with ⟨⟨x, y⟩, ⟨s, t⟩⟩
    rfl
  right_inv := by
    intro z
    rcases z with ⟨⟨x, s⟩, ⟨y, t⟩⟩
    rfl

namespace FDist

variable {α β : Type*}
variable [Fintype α] [Fintype β]

/-- Pushing both finite distributions forward along an equivalence preserves total variation. -/
theorem tv_map_equiv (μ ν : FDist α) (e : α ≃ β) :
    FDist.tv (μ.map e) (ν.map e) = FDist.tv μ ν := by
  classical
  apply le_antisymm
  · exact FDist.tv_map_le μ ν e
  · have h :=
      FDist.tv_map_le (μ.map e) (ν.map e) e.symm
    rw [FDist.map_map, FDist.map_map] at h
    have hid : (fun x : α => e.symm (e x)) = id := by
      funext x
      simp
    rw [hid, FDist.map_id, FDist.map_id] at h
    exact h

/-- A total variation bound holds for the pushforwards along an equivalence iff it holds for the
original distributions. -/
theorem tv_map_equiv_le_iff {μ ν : FDist α} {e : α ≃ β} {ε : ℝ} :
    FDist.tv (μ.map e) (ν.map e) ≤ ε ↔ FDist.tv μ ν ≤ ε := by
  rw [FDist.tv_map_equiv μ ν e]

/-- Point masses of an equivalence pushforward are the corresponding pulled-back point masses. -/
theorem map_equiv_apply
    [DecidableEq α] [DecidableEq β]
    (μ : FDist α) (e : α ≃ β) (b : β) :
    (μ.map e).p b = μ.p (e.symm b) := by
  classical
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ha ha
    have hne : e a ≠ b := by
      intro hab
      apply ha
      exact e.injective (by simpa using hab)
    simp [hne]
  · intro hmem
    simp at hmem

/-- Conditioning after pushing forward by an equivalence is the pushforward of conditioning on
the preimage event. -/
theorem cond_map_equiv
    [DecidableEq α] [DecidableEq β]
    (μ : FDist α) (e : α ≃ β)
    (E : β → Prop) [DecidablePred E]
    (hE : (μ.map e).probNNReal E ≠ 0) :
    (μ.map e).cond E hE =
      (μ.cond (fun a => E (e a))
        (by
          rw [← FDist.probNNReal_map_preimage μ e E]
          exact hE)).map e := by
  classical
  apply FDist.ext
  intro b
  have hpre : μ.probNNReal (fun a => E (e a)) ≠ 0 := by
    rw [← FDist.probNNReal_map_preimage μ e E]
    exact hE
  by_cases hb : E b
  · rw [FDist.cond_apply_of_mem _ E hE hb]
    rw [FDist.map_equiv_apply]
    conv_rhs => rw [FDist.map_equiv_apply]
    rw [FDist.cond_apply_of_mem _ (fun a => E (e a))]
    · rw [← FDist.probNNReal_map_preimage μ e E]
    · simpa using hb
  · rw [FDist.cond_apply_of_not_mem _ E hE hb]
    conv_rhs => rw [FDist.map_equiv_apply]
    rw [FDist.cond_apply_of_not_mem _ (fun a => E (e a))]
    simpa using hb

end FDist

end

end Probability
