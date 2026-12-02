import Grassmann.EKL.Fourier
import Probability.Average.WeightedFourthMoment

/-!
# Hölder bounds for rank projections

Pairing a rank projection with its input gives its squared norm. For inputs
valued in `[0, 1]`, weighted Hölder bounds this pairing by the input's mean
and the fourth moment of the projection.
-/

noncomputable section

namespace Grassmann.EKL

/-- Fourth-moment bound for a normalized complex sum over a finite subset. -/
lemma levelD_normalizedSupportFourth {α : Type*} [Fintype α] (s : Finset α) (g : α → ℂ) :
    ‖(∑ x ∈ s, g x) / (Fintype.card α : ℂ)‖ ^ 4 ≤
      ((s.card : ℝ) / (Fintype.card α : ℝ)) ^ 3 *
        ((∑ x, ‖g x‖ ^ 4) / (Fintype.card α : ℝ)) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl h =>
    let _ := h
    simp [Finset.eq_empty_of_isEmpty s]
  | inr h =>
    let _ := h
    let w : α → ℝ := fun x => if x ∈ s then 1 else 0
    have hw (x : α) : 0 ≤ w x := by by_cases hx : x ∈ s <;> simp [w, hx]
    have hw₁ (x : α) : w x ≤ 1 := by by_cases hx : x ∈ s <;> simp [w, hx]
    have hsum : (∑ x, (w x : ℂ) * g x) = ∑ x ∈ s, g x := by
      have hfilter : Finset.univ.filter (· ∈ s) = s := by ext x; simp
      calc
        (∑ x, (w x : ℂ) * g x) = ∑ x ∈ Finset.univ.filter (· ∈ s), g x := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x ∈ s <;> simp [w, hx]
        _ = _ := by rw [hfilter]
    have hmass : Probability.avg w = (s.card : ℝ) / (Fintype.card α : ℝ) := by
      unfold Probability.avg
      congr 1
      simp [w]
    have hbound := Probability.norm_weighted_complex_avg_pow_four_le_unweighted w g hw hw₁
    rw [hsum, hmass] at hbound
    exact hbound

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- For a function valued in `[0, 1]`, weighted Hölder controls the fourth
power of the squared norm of its rank projection. -/
theorem levelD_bounded_projection_holder {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (d : ℕ) (f : Bil K n m → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
    (mom 2 (levelPart ψ d (fun X => (f X : ℂ)))) ^ 4 ≤
      mom 4 (levelPart ψ d (fun X => (f X : ℂ))) * (Probability.avg f) ^ 3 := by
  let g := levelPart ψ d (fun X => (f X : ℂ))
  have hn : 0 ≤ mom 2 g := by unfold mom avgOn; positivity
  have hself : (mom 2 g : ℂ) = cavg (fun X => g X * star (g X)) := by
    unfold mom cavg avgOn
    simp only [Finset.card_univ]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro X _
    change (↑‖g X‖ ^ 2 : ℂ) = g X * (starRingEnd ℂ) (g X)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hpair : (mom 2 g : ℂ) =
      (∑ X, (f X : ℂ) * g X) / (Fintype.card (Bil K n m) : ℂ) := by
    rw [hself, ← levelPart_pairing_projection ψ hψ d (fun X => (f X : ℂ))]
    unfold cavg
    congr 1
    apply Finset.sum_congr rfl
    intro X _
    change g X * star (f X : ℂ) = (f X : ℂ) * g X
    rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
  have h := Probability.norm_weighted_complex_avg_pow_four_le_unweighted
    f g (fun X => (hf X).1) (fun X => (hf X).2)
  rw [← hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at h
  change (mom 2 g) ^ 4 ≤ mom 4 g * Probability.avg f ^ 3
  simpa only [mom, avgOn, Finset.card_univ, Probability.avg, mul_comm] using h

omit [Field K] [DecidableEq K] in
/-- A real-valued indicator's squared norm is its mean. -/
theorem mom_two_indicator_eq_avg {n m : ℕ} (f : Bil K n m → ℝ)
    (hf : ∀ X, f X = 0 ∨ f X = 1) :
    mom 2 (fun X => (f X : ℂ)) = Probability.avg f := by
  unfold mom avgOn Probability.avg
  simp only [Finset.card_univ]
  congr 1
  apply Finset.sum_congr rfl
  intro X _
  rcases hf X with h | h <;> simp [h]

/-- The rank projection bound for indicator functions. -/
theorem levelD_boolean_projection_holder {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (d : ℕ) (f : Bil K n m → ℝ) (hf : ∀ X, f X = 0 ∨ f X = 1) :
    (mom 2 (levelPart ψ d (fun X => (f X : ℂ)))) ^ 4 ≤
      mom 4 (levelPart ψ d (fun X => (f X : ℂ))) *
        (mom 2 (fun X => (f X : ℂ))) ^ 3 := by
  rw [mom_two_indicator_eq_avg f hf]
  apply levelD_bounded_projection_holder ψ hψ d f
  intro X
  rcases hf X with h | h <;> simp [h]

end Grassmann.EKL
