import Invariance.Mossel.Averaging.Iteration

/-!
# Relaxed averaging bounds in the `k √ε` form

This file states the quantitative one-coordinate averaging step of Lemma 6.7 of Mossel,
*Gaussian bounds for noise correlation of functions*, in the paper's `k √ε` form, together with
its iteration over `N` coordinates. The exact r-wise independence identity and the sharper
inactive-coordinate bound are proved in `Invariance.Mossel.Averaging.RWiseIndependence`; here
the loss is bounded by `|J| √η`, independent of how many factors are inactive. These bounds
enter the relaxed-influence version of the Majority is Stablest (MIST) theorem.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

section OneStep

variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq J]

/--
One-coordinate relaxed averaging in the form used in Mossel's Lemma 6.7: if at most `r` factors
are active on the fiber and every inactive factor is within second moment `η` of its fiber
average, then the one-coordinate replacement changes the product expectation by at most
`|J| √η`.
-/
theorem abs_avg_indexedPointwiseProduct_sub_averagedActiveFiberProduct_le_card_sqrt
    (P : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hP : rWiseIndependentUpTo P r)
    {s : Finset J} (hs : s.card ≤ r)
    (G : J → (J → A) → ℝ) (F : J → A → ℝ) (C : J → ℝ)
    (hG : ∀ j : J, ∀ x : J → A, 0 ≤ G j x ∧ G j x ≤ 1)
    (hF : ∀ j : J, ∀ a : A, 0 ≤ F j a ∧ F j a ≤ 1)
    (hC : ∀ j : J, 0 ≤ C j ∧ C j ≤ 1)
    (hactive : ∀ j : J, j ∈ s → ∀ x : J → A, G j x = F j (x j))
    {η : ℝ}
    (hinactive : ∀ j : J, j ∈ sᶜ →
      P.secondMoment (fun x : J → A => G j x - C j) ≤ η) :
    |P.avg (indexedPointwiseProduct G) -
        averagedActiveFiberProduct P s F C|
      ≤ (Fintype.card J : ℝ) * Real.sqrt η := by
  have hsharp :=
    abs_avg_indexedPointwiseProduct_sub_averagedActiveFiberProduct_le_inactive
      P hP hs G F C hG hF hC hactive hinactive
  have hcard_nat : sᶜ.card ≤ Fintype.card J :=
    Finset.card_le_univ sᶜ
  have hcard : ((sᶜ.card : ℕ) : ℝ) ≤ (Fintype.card J : ℝ) := by
    exact_mod_cast hcard_nat
  exact hsharp.trans
    (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg η))

end OneStep

section Iteration

variable {J : Type*} [Fintype J]

/--
Iterated relaxed averaging in the paper's coarse form.  Once every coordinate
replacement costs at most `|J| √η`, averaging across `N` coordinates costs
at most `|J| N √η`.
-/
theorem relaxed_average_iteration_bound_card_sqrt
    {N : ℕ} (E : ℕ → ℝ) {η : ℝ}
    (hstep : ∀ t : ℕ, t < N →
      |E t - E (t + 1)| ≤ (Fintype.card J : ℝ) * Real.sqrt η) :
    |E 0 - E N| ≤ (Fintype.card J : ℝ) * (N : ℝ) * Real.sqrt η := by
  exact relaxed_average_iteration_bound
    (N := N) (k := Fintype.card J) E hstep

end Iteration

end FiniteProbabilityMass

end

end Invariance.Mossel
