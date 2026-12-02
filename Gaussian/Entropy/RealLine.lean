import Gaussian.Entropy.Coordinate

/-!
# Gaussian entropy on the real line

The entropy with respect to the standard Gaussian on `ℝ`, the one-dimensional log-Sobolev
proposition, and their agreement with the coordinate versions on `Fin 1 → ℝ`
(`gaussianEntropyCoord_one_eq_real`, `coordinateGaussian_one_energy_eq_real`).
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- The entropy `∫ h log h - (∫ h) log (∫ h)` with respect to the standard Gaussian on `ℝ`. -/
def gaussianEntropyReal
    (h : ℝ → ℝ) : ℝ :=
  ∫ x, h x * Real.log (h x) ∂ProbabilityTheory.gaussianReal 0 1 -
    (∫ x, h x ∂ProbabilityTheory.gaussianReal 0 1) *
      Real.log (∫ x, h x ∂ProbabilityTheory.gaussianReal 0 1)

/-- The one-dimensional Gaussian log-Sobolev inequality in entropy form: for every positive `C¹`
`h : ℝ → ℝ`, `Ent_γ(h) ≤ ½ ∫ h'²/h dγ`.

The integrals are Bochner integrals, which take the value `0` on non-integrable functions, and
no integrability is assumed. For a bounded positive `h` with infinite Fisher information the
right side is then `0` while the entropy is positive, so this universal claim is false as stated;
it is used only as a hypothesis. -/
def GaussianRealLogSobolevEntropyForm : Prop :=
  ∀ (h : ℝ → ℝ),
    (∀ x, 0 < h x) →
    ContDiff ℝ 1 h →
    gaussianEntropyReal h ≤
      ∫ x, (1 / 2 : ℝ) * ((deriv h x) ^ (2 : ℕ) / h x) ∂ProbabilityTheory.gaussianReal 0 1

lemma gradient'_coord_one_eq_deriv
    (h : ℝ → ℝ) (x : Fin 1 → ℝ) :
    gradient' (fun y : Fin 1 → ℝ => h (y 0)) x 0 = deriv h (x 0) := by
  have hupdate :
      (fun t : ℝ => Function.update x 0 t) = (fun t : ℝ => fun _ : Fin 1 => t) := by
    funext t
    ext i
    fin_cases i
    simp
  rw [gradient', hupdate, deriv]
  rfl

/-- The Gaussian entropy on `Fin 1 → ℝ` of `x ↦ h (x 0)` equals the Gaussian entropy of `h`
on `ℝ`. -/
lemma gaussianEntropyCoord_one_eq_real
    (h : ℝ → ℝ) :
    gaussianEntropyCoord 1 (fun x : Fin 1 → ℝ => h (x 0)) = gaussianEntropyReal h := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hμ :
      MeasurePreserving e (Gaussian.coordinateGaussian 1) (ProbabilityTheory.gaussianReal 0 1) := by
    simpa [Gaussian.coordinateGaussian, e] using
      (MeasureTheory.measurePreserving_piUnique
        (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1))
  rw [gaussianEntropyCoord, gaussianEntropyReal]
  have hI :
      (∫ x : Fin 1 → ℝ, h (x 0) ∂Gaussian.coordinateGaussian 1) =
        ∫ z : ℝ, h z ∂ProbabilityTheory.gaussianReal 0 1 := by
    simpa [e] using
      (MeasureTheory.MeasurePreserving.integral_comp
        (h₁ := hμ) (h₂ := e.measurableEmbedding) (g := h))
  congr 1
  · simpa [e] using
      (MeasureTheory.MeasurePreserving.integral_comp
        (h₁ := hμ) (h₂ := e.measurableEmbedding)
        (g := fun z : ℝ => h z * Real.log (h z)))
  · rw [hI]

/-- The energy `½ ∫ |∇g|²/g` on `Fin 1 → ℝ` of `g x = h (x 0)` equals `½ ∫ h'²/h` on `ℝ`. -/
lemma coordinateGaussian_one_energy_eq_real
    (h : ℝ → ℝ) :
    ∫ x : Fin 1 → ℝ,
        (1 / 2 : ℝ) *
          ((∑ i : Fin 1, (gradient' (fun y : Fin 1 → ℝ => h (y 0)) x i) ^ (2 : ℕ)) /
            h (x 0)) ∂Gaussian.coordinateGaussian 1 =
      ∫ z, (1 / 2 : ℝ) * ((deriv h z) ^ (2 : ℕ) / h z) ∂ProbabilityTheory.gaussianReal 0 1 := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hμ :
      MeasurePreserving e (Gaussian.coordinateGaussian 1) (ProbabilityTheory.gaussianReal 0 1) := by
    simpa [Gaussian.coordinateGaussian, e] using
      (MeasureTheory.measurePreserving_piUnique
        (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1))
  simpa [e, Fin.sum_univ_one, gradient'_coord_one_eq_deriv] using
    (MeasureTheory.MeasurePreserving.integral_comp
      (h₁ := hμ) (h₂ := e.measurableEmbedding)
      (g := fun z : ℝ => (1 / 2 : ℝ) * ((deriv h z) ^ (2 : ℕ) / h z)))

end

end Gaussian
