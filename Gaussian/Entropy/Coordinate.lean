import Gaussian.Entropy.Euclidean
import Gaussian.Calculus.Gradient.Bridge

/-!
# Gaussian entropy in coordinates

The Gaussian entropy and the entropy-form log-Sobolev proposition for functions on `Fin n → ℝ`
with the product Gaussian measure, their agreement with the versions on
`EuclideanSpace ℝ (Fin n)` (`gaussianEntropyEuc_eq_coordinate`), and the transfer of the
log-Sobolev proposition from coordinates to Euclidean space
(`gaussianEuclideanLogSobolevEntropyForm_of_coordinate`).
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- The entropy `∫ g log g - (∫ g) log (∫ g)` of `g` with respect to the standard Gaussian
measure `coordinateGaussian n` on `Fin n → ℝ`. -/
def gaussianEntropyCoord
    (n : ℕ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x) ∂Gaussian.coordinateGaussian n -
    (∫ x, g x ∂Gaussian.coordinateGaussian n) *
      Real.log (∫ x, g x ∂Gaussian.coordinateGaussian n)

/-- The Gaussian log-Sobolev inequality in entropy form on `Fin n → ℝ`: for every `n` and every
positive `C¹` function `g`, `Ent_γ(g) ≤ ½ ∫ |∇g|²/g dγ`.

The integrals are Bochner integrals, which take the value `0` on non-integrable functions, and
no integrability is assumed. For a bounded positive `g` with infinite Fisher information the
right side is then `0` while the entropy is positive, so this universal claim is false as stated;
it is used only as a hypothesis. -/
def GaussianCoordinateLogSobolevEntropyForm : Prop :=
  ∀ {n : ℕ} (g : (Fin n → ℝ) → ℝ),
    (∀ x, 0 < g x) →
    ContDiff ℝ 1 g →
    gaussianEntropyCoord n g ≤
      ∫ x, (1 / 2 : ℝ) *
        ((∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ)) / g x) ∂Gaussian.coordinateGaussian n

lemma gaussianEntropyEuc_eq_coordinate
    {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    gaussianEntropyEuc n (fun x => g x.ofLp) = gaussianEntropyCoord n g := by
  rw [gaussianEntropyEuc, gaussianEntropyCoord, Gaussian.gaussianMeasureEuc_eq_map]
  have hIntegral :
      ∫ x : Gaussian.GaussianSpaceEuc n, g x.ofLp * Real.log (g x.ofLp)
          ∂Measure.map (⇑(Gaussian.euclideanToCoord n)) (Gaussian.coordinateGaussian n)
        =
      ∫ x : Fin n → ℝ, g x * Real.log (g x) ∂Gaussian.coordinateGaussian n := by
        exact
          (MeasureTheory.integral_map_equiv (Gaussian.euclideanToCoord n)
            (fun y : Gaussian.GaussianSpaceEuc n => g y.ofLp * Real.log (g y.ofLp)))
  have hMean :
      ∫ x : Gaussian.GaussianSpaceEuc n, g x.ofLp
          ∂Measure.map (⇑(Gaussian.euclideanToCoord n)) (Gaussian.coordinateGaussian n)
        =
      ∫ x : Fin n → ℝ, g x ∂Gaussian.coordinateGaussian n := by
        exact
          (MeasureTheory.integral_map_equiv (Gaussian.euclideanToCoord n)
            (fun y : Gaussian.GaussianSpaceEuc n => g y.ofLp))
  rw [hIntegral, hMean]

lemma carreduChampSelfEuc_eq_gradient_sq
    {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Gaussian.carreduChampSelfEuc (fun y : Gaussian.GaussianSpaceEuc n => g y.ofLp) (WithLp.toLp 2 x) =
      ∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ) := by
  simp [Gaussian.carreduChampSelfEuc, Gaussian.carreduChampEuc, Gaussian.eGrad, gradient', pow_two]

/-- The coordinate form of the entropy log-Sobolev proposition implies the Euclidean form. -/
theorem gaussianEuclideanLogSobolevEntropyForm_of_coordinate
    (hcoord : GaussianCoordinateLogSobolevEntropyForm) :
    GaussianEuclideanLogSobolevEntropyForm := by
  intro n g hg_pos hg_smooth
  let gCoord : (Fin n → ℝ) → ℝ := fun x => g (WithLp.toLp 2 x)
  have hgCoord_pos : ∀ x, 0 < gCoord x := by
    intro x
    exact hg_pos _
  have hgCoord_smooth : ContDiff ℝ 1 gCoord := by
    exact hg_smooth.comp PiLp.contDiff_toLp
  have hbase := hcoord gCoord hgCoord_pos hgCoord_smooth
  rw [← gaussianEntropyEuc_eq_coordinate (g := gCoord)] at hbase
  refine hbase.trans_eq ?_
  symm
  rw [Gaussian.gaussianMeasureEuc_eq_map]
  calc
    ∫ x : Gaussian.GaussianSpaceEuc n,
        (1 / 2 : ℝ) * (Gaussian.carreduChampSelfEuc g x / g x)
        ∂Measure.map (⇑(Gaussian.euclideanToCoord n)) (Gaussian.coordinateGaussian n)
      =
        ∫ x : Fin n → ℝ,
          (1 / 2 : ℝ) *
            (Gaussian.carreduChampSelfEuc g (WithLp.toLp 2 x) / g (WithLp.toLp 2 x))
          ∂Gaussian.coordinateGaussian n := by
            exact
              (MeasureTheory.integral_map_equiv (Gaussian.euclideanToCoord n)
                (fun y : Gaussian.GaussianSpaceEuc n =>
                  (1 / 2 : ℝ) * (Gaussian.carreduChampSelfEuc g y / g y)))
    _ =
        ∫ x,
          (1 / 2 : ℝ) *
            ((∑ i : Fin n, (gradient' gCoord x i) ^ (2 : ℕ)) / gCoord x)
          ∂Gaussian.coordinateGaussian n := by
            refine integral_congr_ae ?_
            refine ae_of_all _ ?_
            intro x
            change
              (1 / 2 : ℝ) *
                  (Gaussian.carreduChampSelfEuc
                      (fun y : Gaussian.GaussianSpaceEuc n => gCoord y.ofLp) (WithLp.toLp 2 x) /
                    gCoord x)
                =
              (1 / 2 : ℝ) *
                ((∑ i : Fin n, (gradient' gCoord x i) ^ (2 : ℕ)) / gCoord x)
            rw [carreduChampSelfEuc_eq_gradient_sq (g := gCoord) (x := x)]

end

end Gaussian
