import Probability.Events.Basic

/-!
# Cardinality formulas for finite event probabilities

Uniform finite event probability is the fraction of points satisfying the event:
`eventProb E = |{ω | E ω}| / |Ω|`, stated once with the caller's decidability instance
(`eventProb_eq_filterCard_div`) and once with the classical one
(`eventProb_eq_filter_card_div`), and specialized to membership in a finite set
(`eventProb_mem_finset`).
-/

namespace Probability

noncomputable section

/-- Filter-cardinality formula with the caller's decidability instance. -/
theorem eventProb_eq_filterCard_div {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) [DecidablePred E] :
    eventProb E =
      ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold eventProb Probability.avg
  congr 1
  rw [← Finset.sum_boole (p := E) (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : E ω <;> simp [h]

/-- Uniform finite event probability as a filtered-cardinality ratio. -/
theorem eventProb_eq_filter_card_div {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) :
    eventProb E =
      ((@Finset.filter Ω E (Classical.decPred E) Finset.univ).card : ℝ) /
        (Fintype.card Ω : ℝ) := by
  exact @eventProb_eq_filterCard_div Ω _ E (Classical.decPred E)

/-- Uniform probability of membership in a finite set. -/
theorem eventProb_mem_finset {Ω : Type*} [Fintype Ω] (s : Finset Ω) :
    eventProb (fun ω : Ω => ω ∈ s) = (s.card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  rw [eventProb_eq_filterCard_div]
  have hfilter : (Finset.univ.filter fun ω : Ω => ω ∈ s) = s := by
    ext ω
    simp
  rw [hfilter]

end

end Probability
