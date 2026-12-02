import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Cofactor.FixedCofactorStarGeometry
import Grassmann.BilinearForms.Fiber.Fourier.ConditionalFanMoment

/-! Part I, Theorem 3.1: the actual fixed-cofactor star under proper-cut densities. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- The entire high-rank cofactor star has an energy-sensitive fourth moment;
its disjoint window energy is bounded by the original mean. -/
theorem tensorFixedCofactorStar_squareFunction_le {n : ℕ}
    (B : MatrixSpace n n) (hB : 2 < B.rank)
    (f : TensorSpace n n n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (Delta : ℝ) (hD0 : 0 ≤ Delta) (hD1 : Delta ≤ 1)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 →
      ∀ x, tensorFiberDensity D.frequencySpace f x ≤ Delta) :
    (Probability.avg (fun x => (∑ b : NonzeroVector n,
      tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f x ^ 2)^2) ≤
      8 * Delta * ∑ b : NonzeroVector n, Probability.avg (fun x =>
        tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f x ^ 2)) ∧
    (∑ b : NonzeroVector n, Probability.avg (fun x =>
      tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f x ^ 2)) ≤
      Probability.avg f := by
  have hS (b : Fin n → F2) (x : TensorSpace n n n) :
      tensorSubmoduleProjection (fixedCofactorSpace B ⊔ tensorStrip 0 b) f x ≤ Delta := by
    rw [tensorSubmoduleProjection_eq_fiberDensity,
      ← fixedCofactorStarAnchor_frequencySpace]
    exact hAnchor (fixedCofactorStarAnchor B b)
      (fixedCofactorStarAnchor_complexity_le_two B b) x
  have hU (x : TensorSpace n n n) :
      tensorSubmoduleProjection (fixedCofactorSpace B) f x ≤ Delta := by
    rw [← tensorSubmoduleProjection_nested (fixedCofactorSpace B)
      (fixedCofactorSpace B ⊔ tensorStrip 0 (0 : Fin n → F2)) le_sup_left f x]
    exact tensorSubmoduleProjection_le_const _ _ Delta (hS 0) x
  constructor
  · exact conditionalFan_squareFunction_le (fixedCofactorSpace B)
      (fun b : NonzeroVector n => tensorStrip 0 b.val)
      (fun b => fixedCofactorSpace_inf_column B hB b.val)
      (fun b b' hbb' => tensorStrip_column_inf_column b b' hbb')
      (fun b b' hbb' => fixedCofactorStar_inf B hB b b' hbb')
      f hf Delta hD0 hD1 hU (fun b => hS b.val)
  · exact conditionalFan_energy_le_mean (fixedCofactorSpace B)
      (fun b : NonzeroVector n => tensorStrip 0 b.val)
      (fun b b' hbb' => fixedCofactorStar_inf B hB b b' hbb') f hf

end Grassmann.BilinearForms
