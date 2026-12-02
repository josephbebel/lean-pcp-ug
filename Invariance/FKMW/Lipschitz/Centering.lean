import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Slice.Harmonic.Gaussian.Measure

namespace Invariance.FKMW
open Probability Slice

open scoped BigOperators

/-!
# Centering Lipschitz test functions

The normalization `ψ0 t := ψ t - ψ 0` of a test function (`centeredAtZero`) keeps the Lipschitz
constant and satisfies `ψ0 0 = 0`; slice averages and Gaussian means of `ψ0 ∘ g` differ from
those of `ψ ∘ g` by the constant `ψ 0`.
-/

/-- The test function `ψ` shifted so that it vanishes at `0`: `t ↦ ψ t - ψ 0`. -/
def centeredAtZero (ψ : ℝ → ℝ) : ℝ → ℝ := fun t => ψ t - ψ 0

lemma centeredAtZero_apply (ψ : ℝ → ℝ) (t : ℝ) :
    centeredAtZero ψ t = ψ t - ψ 0 := rfl

lemma centeredAtZero_zero (ψ : ℝ → ℝ) :
    centeredAtZero ψ 0 = 0 := by
  simp [centeredAtZero]

lemma LipschitzWith.centeredAtZeroFn {C : NNReal} {ψ : ℝ → ℝ}
    (hψ : LipschitzWith C ψ) :
    LipschitzWith C (centeredAtZero ψ) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  have hxy := hψ.dist_le_mul x y
  have hdist :
      dist (Invariance.FKMW.centeredAtZero ψ x) (Invariance.FKMW.centeredAtZero ψ y) = dist (ψ x) (ψ y) := by
    simp [Invariance.FKMW.centeredAtZero, Real.dist_eq, sub_eq_add_neg]
  calc
    dist (centeredAtZero ψ x) (centeredAtZero ψ y) = dist (ψ x) (ψ y) := hdist
    _ ≤ (C : ℝ) * dist x y := hxy

lemma abs_centeredAtZero_le_lipschitz_mul_abs {C : NNReal} {ψ : ℝ → ℝ}
    (hψ : LipschitzWith C ψ) (t : ℝ) :
    |centeredAtZero ψ t| ≤ (C : ℝ) * |t| := by
  have h := hψ.dist_le_mul t 0
  simpa [centeredAtZero, Real.dist_eq, abs_sub_comm, mul_comm] using h

lemma avg_centeredAtZero_eq_avg_sub_const {n r : ℕ} [DecidableEq (Fin n)]
    [Nonempty (Slice n r)]
    (f : Slice n r → ℝ) (ψ : ℝ → ℝ) :
    avg (fun S : Slice n r => centeredAtZero ψ (f S)) =
      avg (fun S : Slice n r => ψ (f S)) - ψ 0 := by
  classical
  have hN_ne : ((Fintype.card (Slice n r) : ℝ)) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Slice n r) ≠ 0)
  unfold centeredAtZero avg
  calc
    (∑ S : Slice n r, (ψ (f S) - ψ 0)) / ((Fintype.card (Slice n r) : ℝ))
        = ((∑ S : Slice n r, ψ (f S)) - (∑ _S : Slice n r, ψ 0)) / ((Fintype.card (Slice n r) : ℝ)) := by
            simp [Finset.sum_sub_distrib]
    _ = ((∑ S : Slice n r, ψ (f S)) - (Fintype.card (Slice n r) : ℝ) * ψ 0) / ((Fintype.card (Slice n r) : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    _ = (∑ S : Slice n r, ψ (f S)) / ((Fintype.card (Slice n r) : ℝ)) - ψ 0 := by
            field_simp [hN_ne]

lemma gaussianMeanP_centeredAtZero_eq_sub_const {n : ℕ}
    (p : ℝ) (g : (Fin n → ℝ) → ℝ) (ψ : ℝ → ℝ)
    (h_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => ψ (g (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    gaussianMeanP n p (fun x => centeredAtZero ψ (g x)) =
      gaussianMeanP n p (fun x => ψ (g x)) - ψ 0 := by
  unfold gaussianMeanP centeredAtZero Gaussian.gaussianMean _root_.gaussianMean
  have hconst :
      MeasureTheory.Integrable (fun _x : Fin n → ℝ => ψ 0)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simp
  rw [MeasureTheory.integral_sub h_int hconst]
  simp

end Invariance.FKMW
