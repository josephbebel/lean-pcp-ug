import Grassmann.BilinearForms.Stage24.PhaseCharacter
import Probability.Average.L2

/-!
# Common phase in the phase-type lemma

This file proves Step 2 of the phase-type lemma (`phaseTypeLemma`): if two functions `F` and `G`
are close in `L²` to the parity lattices of phases `θ_F` and `θ_G`, and the sum `F(x) + G(y)` on
independent inputs is close to the even lattice `2ℤ`, then `θ_F = θ_G`. If the phases differed,
the three lattice errors would add up to at least one at every point, while their means add up
to at most `2η + 2η + η = 5η < 1`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A function of the second coordinate has the same uniform average on a product as on
that coordinate. -/
theorem avg_product_left_const {alpha beta : Type*}
    [Fintype alpha] [Fintype beta] [Nonempty alpha]
    (f : beta → ℝ) :
    Probability.avg (fun pair : alpha × beta ↦ f pair.2) = Probability.avg f := by
  calc
    Probability.avg (fun pair : alpha × beta ↦ f pair.2) =
        Probability.avg (fun pair : beta × alpha ↦ f pair.1) := by
      exact Probability.avg_equiv (Equiv.prodComm alpha beta)
        (fun pair : beta × alpha ↦ f pair.1)
    _ = Probability.avg f := Probability.avg_product_right_const f

/-- A nonnegative finite function with second moment at most `c^2` has first moment at
most `c`. -/
theorem avg_le_of_avg_sq_le_sq {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (f : alpha → ℝ) (hf : ∀ x, 0 ≤ f x) (c : ℝ) (hc : 0 ≤ c)
    (hsq : Probability.avg (fun x ↦ f x ^ 2) ≤ c ^ 2) :
    Probability.avg f ≤ c := by
  have havgNonneg : 0 ≤ Probability.avg f := Probability.avg_nonneg hf
  have hjensen := Probability.sq_avg_le_avg_sq_finite f
  nlinarith

/-- Distinct binary phases add to the odd phase. -/
theorem f2_add_eq_one_of_ne {theta theta' : F2} (hne : theta ≠ theta') :
    theta + theta' = 1 := by
  rcases f2_eq_zero_or_one theta with rfl | rfl <;>
    rcases f2_eq_zero_or_one theta' with rfl | rfl <;> simp_all

/-- If the two component phases differ, their individual lattice errors together with the
even-lattice error of the sum are pointwise at least one. -/
theorem one_le_phaseErrors_add_evenSumError_of_ne
    (theta theta' : F2) (hne : theta ≠ theta') (r s : ℝ) :
    1 ≤ parityLatticeDistance theta r + parityLatticeDistance theta' s +
      parityLatticeDistance 0 (r + s) := by
  have hphase : theta + theta' = 1 := f2_add_eq_one_of_ne hne
  have hseparation := one_le_parityLatticeDistance_add_of_ne 1 0 one_ne_zero (r + s)
  have hsubadd := parityLatticeDistance_add_le theta theta' r s
  rw [hphase] at hsubadd
  linarith

/-- Step 2 of the phase-type lemma. Let `0 ≤ η ≤ 1/20`. If the mean squared distance of `F` to the
parity lattice of `θ_F` and of `G` to that of `θ_G` are each at most `4η²`, and the mean squared
distance of `F(x) + G(y)` to the even lattice over independent `x, y` is at most `η²`, then
`θ_F = θ_G`. -/
theorem parityPhases_eq_of_independent_sum_close
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (F : alpha → ℝ) (G : beta → ℝ) (thetaF thetaG : F2) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance thetaF (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance thetaG (G y) ^ 2) ≤
      4 * eta ^ 2)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      parityLatticeDistance 0 (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2) :
    thetaF = thetaG := by
  by_contra hne
  let dF : alpha → ℝ := fun x ↦ parityLatticeDistance thetaF (F x)
  let dG : beta → ℝ := fun y ↦ parityLatticeDistance thetaG (G y)
  let dSum : alpha × beta → ℝ := fun pair ↦
    parityLatticeDistance 0 (F pair.1 + G pair.2)
  have hdF : Probability.avg dF ≤ 2 * eta := by
    apply avg_le_of_avg_sq_le_sq dF (fun _ ↦ Metric.infDist_nonneg)
      (2 * eta) (by positivity)
    dsimp [dF]
    nlinarith
  have hdG : Probability.avg dG ≤ 2 * eta := by
    apply avg_le_of_avg_sq_le_sq dG (fun _ ↦ Metric.infDist_nonneg)
      (2 * eta) (by positivity)
    dsimp [dG]
    nlinarith
  have hdSum : Probability.avg dSum ≤ eta := by
    apply avg_le_of_avg_sq_le_sq dSum (fun _ ↦ Metric.infDist_nonneg) eta heta
    exact hSum
  have haverage : 1 ≤ Probability.avg dF + Probability.avg dG + Probability.avg dSum := by
    calc
      1 = Probability.avg (fun _pair : alpha × beta ↦ (1 : ℝ)) := by
        rw [Probability.avg_const]
      _ ≤ Probability.avg (fun pair : alpha × beta ↦
          dF pair.1 + dG pair.2 + dSum pair) := by
        apply Probability.avg_le_avg
        intro pair
        exact one_le_phaseErrors_add_evenSumError_of_ne
          thetaF thetaG hne (F pair.1) (G pair.2)
      _ = Probability.avg (fun pair : alpha × beta ↦ dF pair.1) +
          Probability.avg (fun pair : alpha × beta ↦ dG pair.2) +
            Probability.avg dSum := by
        rw [Probability.avg_add, Probability.avg_add]
      _ = Probability.avg dF + Probability.avg dG + Probability.avg dSum := by
        rw [Probability.avg_product_right_const, avg_product_left_const]
  nlinarith

end
end Grassmann.BilinearForms
