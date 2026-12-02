import Probability.FDist.Iid
import Probability.FDist.TotalVariation.Basic

/-!
# Iid event probabilities

This file records event-level probability computations for iid finite distributions.
-/

namespace Probability

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

/-- In an iid vector, the probability that every coordinate satisfies `E` is the `n`th power of
the one-coordinate probability. -/
theorem iid_probNNReal_forall (μ : FDist α)
    (E : α → Prop) [DecidablePred E] :
    ∀ n : ℕ,
      (iid μ n).probNNReal (fun xs => ∀ i : Fin n, E (xs i)) =
        (μ.probNNReal E) ^ n
  | 0 => by
      calc
        (iid μ 0).probNNReal (fun xs => ∀ i : Fin 0, E (xs i))
            = (iid μ 0).probNNReal (fun _ => True) := by
              exact FDist.probNNReal_congr _ (fun xs => by simp)
        _ = (μ.probNNReal E) ^ 0 := by
              simp
  | n + 1 => by
      classical
      change
        ((((iid μ n).prod μ).map (fun z => finSnoc z.1 z.2)).probNNReal
            (fun xs => ∀ i : Fin (n + 1), E (xs i))) =
          (μ.probNNReal E) ^ (n + 1)
      rw [probNNReal_map_preimage]
      have hcongr :
          (((iid μ n).prod μ).probNNReal
              (fun z : (Fin n → α) × α =>
                ∀ i : Fin (n + 1), E (finSnoc z.1 z.2 i))) =
            (((iid μ n).prod μ).probNNReal
              (fun z : (Fin n → α) × α =>
                (∀ i : Fin n, E (z.1 i)) ∧ E z.2)) := by
        refine FDist.probNNReal_congr _ ?_
        intro z
        constructor
        · intro h
          constructor
          · intro i
            simpa using h i.castSucc
          · simpa using h ⟨n, Nat.lt_succ_self n⟩
        · intro h i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [Fin.last, finSnoc] using h.2
          · simpa using h.1 j
      rw [hcongr]
      rw [probNNReal_prod_event (μ := iid μ n) (ν := μ)
        (E := fun xs : Fin n → α => ∀ i : Fin n, E (xs i)) (F := E)]
      rw [iid_probNNReal_forall μ E n]
      rw [pow_succ]

/-- Real-valued version of `iid_probNNReal_forall`. -/
theorem iid_prob_forall (μ : FDist α)
    (E : α → Prop) [DecidablePred E] (n : ℕ) :
    (iid μ n).prob (fun xs => ∀ i : Fin n, E (xs i)) =
      (μ.prob E) ^ n := by
  rw [prob, iid_probNNReal_forall]
  simp [prob]

end FDist

end

end Probability
