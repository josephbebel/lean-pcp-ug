import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Filter.TensorFilterKernel
import Grassmann.BilinearForms.Fiber.Filter.ElevatedCutoffProjection
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripSquareFunction

/-! Actual signed matrix-walk tape for the cutoff-five tensor filter. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The old cutoff-four tape followed by the three new rank-five factors. -/
abbrev tensorElevatedFilterTape (p q r : ℕ) := tensorFilterTape p q r ×
  (Bool × tensorUWalkTape p q r) × (Bool × tensorVWalkTape p q r) ×
    (Bool × tensorUVWalkTape p q r)

def tensorElevatedFilterWeight {p q r : ℕ} (z : tensorElevatedFilterTape p q r) : ℝ :=
  tensorFilterWeight z.1 * cutoffFactorWeight 5 z.2.1 *
    cutoffFactorWeight 5 z.2.2.1 * cutoffFactorWeight 5 z.2.2.2

def tensorElevatedFilterShift {p q r : ℕ} (z : tensorElevatedFilterTape p q r) : TensorSpace p q r :=
  tensorFilterShift z.1 + cutoffFactorShift tensorUWalkShift z.2.1 +
    cutoffFactorShift tensorVWalkShift z.2.2.1 + cutoffFactorShift tensorUVWalkShift z.2.2.2

/-- Exact total variation of the actual eighteen-factor translation tape. -/
theorem sum_abs_tensorElevatedFilterWeight {p q r : ℕ} :
    (∑ z : tensorElevatedFilterTape p q r, |tensorElevatedFilterWeight z|) =
      (151470 : ℝ)^3 := by
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, s]
    rw [Fintype.sum_prod_type]
    enter [2, u]
    rw [Fintype.sum_prod_type]
  simp only [tensorElevatedFilterWeight, abs_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_abs_cutoffFactorWeight,
    sum_abs_tensorFilterWeight]
  norm_num

/-- Signed spectral evaluation keeps all three newly appended walk factors. -/
theorem sum_tensorElevatedFilterWeight_character {p q r : ℕ} (A : TensorSpace p q r) :
    (∑ z : tensorElevatedFilterTape p q r,
      tensorElevatedFilterWeight z * tensorCharacter A (tensorElevatedFilterShift z)) =
      tensorRankCutoffMultiplier 5 A := by
  rw [tensorRankCutoffMultiplier_succ 4, tensorRankCutoffMultiplier_four]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, s]
    rw [Fintype.sum_prod_type]
    enter [2, u]
    rw [Fintype.sum_prod_type]
  simp only [tensorElevatedFilterWeight, tensorElevatedFilterShift, tensorCharacter_add]
  have regroup (s : tensorFilterTape p q r) (u : Bool × tensorUWalkTape p q r)
      (v : Bool × tensorVWalkTape p q r) (w : Bool × tensorUVWalkTape p q r) :
      tensorFilterWeight s * cutoffFactorWeight 5 u * cutoffFactorWeight 5 v * cutoffFactorWeight 5 w *
        (tensorCharacter A (tensorFilterShift s) * tensorCharacter A (cutoffFactorShift tensorUWalkShift u) *
          tensorCharacter A (cutoffFactorShift tensorVWalkShift v) * tensorCharacter A (cutoffFactorShift tensorUVWalkShift w)) =
      (tensorFilterWeight s * tensorCharacter A (tensorFilterShift s)) *
        (cutoffFactorWeight 5 u * tensorCharacter A (cutoffFactorShift tensorUWalkShift u)) *
        (cutoffFactorWeight 5 v * tensorCharacter A (cutoffFactorShift tensorVWalkShift v)) *
        (cutoffFactorWeight 5 w * tensorCharacter A (cutoffFactorShift tensorUVWalkShift w)) := by ring
  simp_rw [regroup]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_tensorFilterWeight_character,
    sum_cutoffFactorWeight_character, avg_tensorCharacter_UWalkShift,
    avg_tensorCharacter_VWalkShift, avg_tensorCharacter_UVWalkShift]

/-- The actual signed translation tape equals the literal cutoff-five
Fourier projection pointwise. -/
theorem tensorSignedTranslate_elevatedFilter_eq_projection {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    tensorSignedTranslate tensorElevatedFilterWeight tensorElevatedFilterShift f x =
      elevatedSoftTensorProjection 5 Finset.univ f x := by
  rw [tensorFourier_inversion
    (tensorSignedTranslate tensorElevatedFilterWeight tensorElevatedFilterShift f) x]
  simp only [tensorFourierCoeff_tensorSignedTranslate,
    sum_tensorElevatedFilterWeight_character, elevatedSoftTensorProjection]

/-- The cutoff-five filter transfers the intact vector-valued fourth moment
with its actual signed-kernel cost151470^12. -/
theorem elevatedSoftTensorProjection_five_squareFunction_le {p q r : ℕ}
    {I : Type*} [Fintype I] (v : I → TensorSpace p q r → ℝ) :
    Probability.avg (fun x => (∑ i, elevatedSoftTensorProjection 5 Finset.univ (v i) x ^ 2)^2) ≤
      (151470 : ℝ)^12 * Probability.avg (fun x => (∑ i, v i x ^ 2)^2) := by
  have h := tensorSignedTranslate_squareFunction_le tensorElevatedFilterWeight tensorElevatedFilterShift v
  simp only [tensorSignedTranslate_elevatedFilter_eq_projection,
    sum_abs_tensorElevatedFilterWeight] at h
  convert h using 1
  norm_num

/-- Corollary2.2 at cutoff five, for the original indicator and actual
complexity-two proper-cut anchor densities. -/
theorem elevatedSoftCenteredSquareFunction_five_le {n : ℕ}
    (S : TensorSpace n n n → Bool) (Delta : ℝ) (hDelta : Delta ≤ 1)
    (hAnchor : ∀ D : Anchors.ProperCutAnchor n, D.complexity ≤ 2 → ∀ x,
      tensorFiberDensity D.frequencySpace (Probability.boolIndicator S) x ≤ Delta) :
    Probability.avg (fun x => (∑ a : NonzeroVector n, ∑ b : NonzeroVector n,
      elevatedSoftTensorProjection 5 Finset.univ
        (tensorCenteredStripProjection a b (Probability.boolIndicator S)) x ^ 2)^2) ≤
      11307 * (151470 : ℝ)^12 * Delta * Probability.avg (Probability.boolIndicator S) := by
  have h := elevatedSoftTensorProjection_five_squareFunction_le
    (fun ab : NonzeroVector n × NonzeroVector n => tensorCenteredStripProjection ab.1 ab.2 (Probability.boolIndicator S))
  simp only [Fintype.sum_prod_type] at h
  have hcsf := tensorCenteredSquareFunction_indicator_second_moment_le S Delta hDelta hAnchor
  unfold tensorCenteredSquareFunction at hcsf
  calc
    _ ≤ _ := h
    _ ≤ (151470 : ℝ)^12 * (11307 * Delta * Probability.avg (Probability.boolIndicator S)) :=
      mul_le_mul_of_nonneg_left hcsf (by positivity)
    _ = _ := by ring

end Grassmann.BilinearForms
