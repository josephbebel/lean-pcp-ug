import Gaussian.Entropy.RealLine
import Gaussian.OU.Regularization.Main
import Gaussian.Calculus.Gradient.Bridge

/-!
# Gaussian entropy on `ℝ × ℝⁿ`

The Gaussian entropy for the product measure `gaussianReal 0 1 ⊗ coordinateGaussian n` on
`ℝ × (Fin n → ℝ)`, and its identification with the coordinate entropy on `Fin (n + 1) → ℝ`
after splitting off the first coordinate (`gaussianEntropyCoord_succ_eq_prod`); likewise for the
Fisher-information energy `½ ∫ |∇G|²/G` (`coordinateGaussian_succ_energy_eq_prod`). These are
the identifications used in the induction on dimension for the log-Sobolev inequality.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- The entropy `∫ G log G - (∫ G) log (∫ G)` with respect to the standard Gaussian measure
`gaussianReal 0 1 ⊗ coordinateGaussian n` on `ℝ × (Fin n → ℝ)`. -/
def gaussianEntropyProd
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ p, G p * Real.log (G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) -
    (∫ p, G p ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n))) *
      Real.log (∫ p, G p ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n))
        )

lemma gradient'_succ_head_eq_deriv
    {n : ℕ} (G : ℝ × (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    gradient' (fun y : Fin (n + 1) → ℝ => G (y 0, fun j : Fin n => y (Fin.succ j))) x 0 =
      deriv (fun z : ℝ => G (z, fun j : Fin n => x (Fin.succ j))) (x 0) := by
  have hupdate :
      (fun t : ℝ => Function.update x 0 t) =
        (fun t i => Fin.cases t (fun j : Fin n => x (Fin.succ j)) i) := by
    funext t i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Function.update, Fin.succ_ne_zero]
  rw [gradient', hupdate, deriv]
  rfl

lemma gradient'_succ_tail_eq_gradient'
    {n : ℕ} (G : ℝ × (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    gradient' (fun y : Fin (n + 1) → ℝ => G (y 0, fun k : Fin n => y (Fin.succ k))) x (Fin.succ j) =
      gradient' (fun y : Fin n → ℝ => G (x 0, y)) (fun k : Fin n => x (Fin.succ k)) j := by
  have hupdate :
      (fun t : ℝ => Function.update x (Fin.succ j) t) =
        (fun t i => Fin.cases (x 0) (Function.update (fun k : Fin n => x (Fin.succ k)) j t) i) := by
    funext t i
    refine Fin.cases ?_ ?_ i
    · have hneq : ¬ (0 : Fin (n + 1)) = Fin.succ j := by
        simp [eq_comm, Fin.succ_ne_zero]
      simp [Function.update, hneq]
    · intro k
      by_cases hk : k = j
      · subst hk
        simp [Function.update]
      · simp [Function.update, hk]
  rw [gradient', hupdate, gradient']
  rfl

/-- Splitting off the first coordinate, the Gaussian entropy on `Fin (n + 1) → ℝ` of
`x ↦ G (x 0, x ∘ Fin.succ)` equals the entropy of `G` on `ℝ × (Fin n → ℝ)`. -/
lemma gaussianEntropyCoord_succ_eq_prod
    {n : ℕ} (G : ℝ × (Fin n → ℝ) → ℝ) :
    gaussianEntropyCoord (n + 1)
      (fun x : Fin (n + 1) → ℝ => G (x 0, fun j : Fin n => x (Fin.succ j))) =
    gaussianEntropyProd n G := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hμ : MeasurePreserving e (Gaussian.coordinateGaussian (n + 1))
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    simpa [Gaussian.coordinateGaussian, e] using
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (μ := fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1) 0)
  rw [gaussianEntropyCoord, gaussianEntropyProd]
  have hI :
      (∫ x : Fin (n + 1) → ℝ, G (x 0, fun j : Fin n => x (Fin.succ j)) ∂Gaussian.coordinateGaussian (n + 1)) =
        ∫ p : ℝ × (Fin n → ℝ), G p ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    simpa [e, Function.comp_def, Fin.tail_def, Gaussian.Regularization.piFinSuccAbove_zero_fst,
      Gaussian.Regularization.piFinSuccAbove_zero_snd] using
      (MeasureTheory.MeasurePreserving.integral_comp
        (h₁ := hμ) (h₂ := e.measurableEmbedding) (g := G))
  congr 1
  · simpa [e, Function.comp_def, Fin.tail_def, Gaussian.Regularization.piFinSuccAbove_zero_fst,
      Gaussian.Regularization.piFinSuccAbove_zero_snd] using
      (MeasureTheory.MeasurePreserving.integral_comp
        (h₁ := hμ) (h₂ := e.measurableEmbedding)
        (g := fun p : ℝ × (Fin n → ℝ) => G p * Real.log (G p)))
  · rw [hI]

/-- Splitting off the first coordinate, the energy `½ ∫ |∇g|²/g` on `Fin (n + 1) → ℝ` of
`g x = G (x 0, x ∘ Fin.succ)` equals the integral over `ℝ × (Fin n → ℝ)` of
`½ (|∂₁G|² + |∇₂G|²)/G`. -/
lemma coordinateGaussian_succ_energy_eq_prod
    {n : ℕ} (G : ℝ × (Fin n → ℝ) → ℝ) :
    ∫ x : Fin (n + 1) → ℝ,
        (1 / 2 : ℝ) *
          ((∑ i : Fin (n + 1),
              (gradient' (fun y : Fin (n + 1) → ℝ => G (y 0, fun j : Fin n => y (Fin.succ j)))
                x i) ^ (2 : ℕ)) /
            G (x 0, fun j : Fin n => x (Fin.succ j))) ∂Gaussian.coordinateGaussian (n + 1) =
      ∫ p, (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
          ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
          G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hμ : MeasurePreserving e (Gaussian.coordinateGaussian (n + 1))
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    simpa [Gaussian.coordinateGaussian, e] using
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (μ := fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1) 0)
  have hpoint :
      ∀ x : Fin (n + 1) → ℝ,
        ((fun p : ℝ × (Fin n → ℝ) =>
          (1 / 2 : ℝ) *
            (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
              ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
              G p))
          (e x)) =
        (1 / 2 : ℝ) *
          ((∑ i : Fin (n + 1),
              (gradient' (fun y : Fin (n + 1) → ℝ => G (y 0, fun j : Fin n => y (Fin.succ j)))
                x i) ^ (2 : ℕ)) /
            G (x 0, fun j : Fin n => x (Fin.succ j))) := by
    intro x
    change
      (1 / 2 : ℝ) *
          (((deriv (fun z : ℝ => G (z, Fin.tail x)) (x 0)) ^ (2 : ℕ) +
            ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (x 0, y)) (Fin.tail x) j) ^ (2 : ℕ)) /
            G (x 0, Fin.tail x)) =
        (1 / 2 : ℝ) *
          ((∑ i : Fin (n + 1),
              (gradient' (fun y : Fin (n + 1) → ℝ => G (y 0, fun j : Fin n => y (Fin.succ j)))
                x i) ^ (2 : ℕ)) /
            G (x 0, fun j : Fin n => x (Fin.succ j)))
    rw [show Fin.tail x = (fun j : Fin n => x (Fin.succ j)) by rfl]
    rw [Fin.sum_univ_succ]
    rw [gradient'_succ_head_eq_deriv]
    have hsum :
        ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (x 0, y)) (fun j : Fin n => x (Fin.succ j)) j) ^ (2 : ℕ) =
          ∑ i : Fin n,
            (gradient' (fun y : Fin (n + 1) → ℝ => G (y 0, fun j : Fin n => y (Fin.succ j)))
              x i.succ) ^ (2 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [gradient'_succ_tail_eq_gradient']
    rw [hsum]
  have hcomp :=
    (MeasureTheory.MeasurePreserving.integral_comp
      (h₁ := hμ) (h₂ := e.measurableEmbedding)
      (g := fun p : ℝ × (Fin n → ℝ) =>
        (1 / 2 : ℝ) *
          (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
            ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
            G p)))
  have hleft :
      ∫ x : Fin (n + 1) → ℝ,
          (1 / 2 : ℝ) *
            ((∑ i : Fin (n + 1),
                (gradient' (fun y : Fin (n + 1) → ℝ => G (y 0, fun j : Fin n => y (Fin.succ j)))
                  x i) ^ (2 : ℕ)) /
              G (x 0, fun j : Fin n => x (Fin.succ j))) ∂Gaussian.coordinateGaussian (n + 1) =
        ∫ x : Fin (n + 1) → ℝ,
          ((fun p : ℝ × (Fin n → ℝ) =>
            (1 / 2 : ℝ) *
              (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
                ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
                G p)) (e x)) ∂Gaussian.coordinateGaussian (n + 1) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    exact (hpoint x).symm
  calc
    ∫ x : Fin (n + 1) → ℝ,
        (1 / 2 : ℝ) *
          ((∑ i : Fin (n + 1),
              (gradient' (fun y : Fin (n + 1) → ℝ => G (y 0, fun j : Fin n => y (Fin.succ j)))
                x i) ^ (2 : ℕ)) /
            G (x 0, fun j : Fin n => x (Fin.succ j))) ∂Gaussian.coordinateGaussian (n + 1)
        =
      ∫ x : Fin (n + 1) → ℝ,
        ((fun p : ℝ × (Fin n → ℝ) =>
          (1 / 2 : ℝ) *
            (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
              ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
              G p)) (e x)) ∂Gaussian.coordinateGaussian (n + 1) := hleft
    _ =
      ∫ p, (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
          ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
          G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := hcomp

end

end Gaussian
