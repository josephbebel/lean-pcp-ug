import Invariance.Mossel.Borell.Closed
import Invariance.Mossel.Borell.Extended

/-!
# Closed-interval Markov-factorized extended Borell corollary

This file extends the Markov-factorized form of Corollary 5.2 of Mossel, *Gaussian bounds for
noise correlation of functions*, from strict `0 < ρ < 1` to the interval `0 ≤ ρ ≤ 1` of the
paper.
-/

namespace Invariance.Mossel

open MeasureTheory

noncomputable section

/--
Upper bound in the Markov-factorized form of Mossel's Corollary 5.2, for `0 ≤ ρ ≤ 1`.
-/
theorem mossel_cor_bor_extended_closed_upper_from_markovImage
    {n : ℕ} (T : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ)
    (hT : GaussianMarkovImage n T)
    (f g : (Fin n → ℝ) → ℝ) (ρ μ ν V : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν)
    (hfactor : V = gaussianProductStability n ρ f (T g)) :
    V ≤ stabThrMax₂ ρ μ ν := by
  have hTg_meas : Measurable (T g) := hT.measurable hg_meas
  have hTg_range : ∀ x, 0 ≤ T g x ∧ T g x ≤ 1 := hT.range01 hg_range
  have hTg_mean : gaussianMean n (T g) = ν := by
    rw [hT.mean_preserving hg_meas hg_range, hg_mean]
  have hupper :=
    (mossel_cor_bor_closed n f (T g) ρ μ ν
      hf_meas hTg_meas hf_range hTg_range hρ hf_mean hTg_mean).2
  simpa [hfactor] using hupper

/--
Lower bound in the Markov-factorized form of Mossel's Corollary 5.2, for `0 ≤ ρ ≤ 1`.
-/
theorem mossel_cor_bor_extended_closed_lower_from_markovImage
    {n : ℕ} (T : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ)
    (hT : GaussianMarkovImage n T)
    (f g : (Fin n → ℝ) → ℝ) (ρ μ ν V Vcompl : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν)
    (hfactor_compl :
      Vcompl = gaussianProductStability n ρ f (T (fun x => 1 - g x)))
    (hcompl : Vcompl = μ - V) :
    stabThrMin₂ ρ μ ν ≤ V := by
  let gbar : (Fin n → ℝ) → ℝ := fun x => 1 - g x
  have hgbar_meas : Measurable gbar := measurable_const.sub hg_meas
  have hgbar_range : ∀ x, 0 ≤ gbar x ∧ gbar x ≤ 1 := by
    intro x
    have hx := hg_range x
    dsimp [gbar]
    constructor <;> linarith
  have hgbar_mean : gaussianMean n gbar = 1 - ν := by
    simpa [gbar, hg_mean] using
      gaussianMean_one_sub_of_measurable_range01 (n := n) g hg_meas hg_range
  have hTgbar_meas : Measurable (T gbar) := hT.measurable hgbar_meas
  have hTgbar_range : ∀ x, 0 ≤ T gbar x ∧ T gbar x ≤ 1 :=
    hT.range01 hgbar_range
  have hTgbar_mean : gaussianMean n (T gbar) = 1 - ν := by
    rw [hT.mean_preserving hgbar_meas hgbar_range, hgbar_mean]
  have hupper :=
    (mossel_cor_bor_closed n f (T gbar) ρ μ (1 - ν)
      hf_meas hTgbar_meas hf_range hTgbar_range hρ hf_mean hTgbar_mean).2
  have hprod_compl :
      gaussianProductStability n ρ f (T gbar) = μ - V := by
    rw [← hfactor_compl, hcompl]
  have hupper' : μ - V ≤ Gaussian.borellJ μ (1 - ν) ρ := by
    simpa [stabThrMax₂, hprod_compl] using hupper
  show μ - Gaussian.borellJ μ (1 - ν) ρ ≤ V
  linarith

/--
Markov-factorized form of Mossel's Corollary 5.2,
for `0 ≤ ρ ≤ 1`.
-/
theorem mossel_cor_bor_extended_closed_from_markovImage
    {n : ℕ} (T : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ)
    (hT : GaussianMarkovImage n T)
    (f g : (Fin n → ℝ) → ℝ) (ρ μ ν V Vcompl : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν)
    (hfactor : V = gaussianProductStability n ρ f (T g))
    (hfactor_compl :
      Vcompl = gaussianProductStability n ρ f (T (fun x => 1 - g x)))
    (hcompl : Vcompl = μ - V) :
    stabThrMin₂ ρ μ ν ≤ V ∧ V ≤ stabThrMax₂ ρ μ ν :=
  ⟨mossel_cor_bor_extended_closed_lower_from_markovImage T hT f g ρ μ ν V Vcompl
      hf_meas hg_meas hf_range hg_range hρ hf_mean hg_mean hfactor_compl hcompl,
    mossel_cor_bor_extended_closed_upper_from_markovImage T hT f g ρ μ ν V
      hf_meas hg_meas hf_range hg_range hρ hf_mean hg_mean hfactor⟩

end

end Invariance.Mossel
