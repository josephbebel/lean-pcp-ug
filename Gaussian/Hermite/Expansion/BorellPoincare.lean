import Gaussian.Hermite.Expansion.CorrelatedParseval
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Finset

/-!
# Marginal and reindexing lemmas for the two-function Gaussian Poincaré inequality

Small lemmas used in the Hermite/Parseval proof of the two-function Poincaré-type inequality
in `Gaussian.Hermite.Expansion.CoefficientBound`:

* `gaussianExpectation_fst`, `gaussianExpectation_snd`: under the `ρ`-correlated pair `(X, Y)`,
  the expectation of a function of `X` alone (resp. `Y` alone) is its standard Gaussian mean.
* `tsum_addUnit_mul_all`, `tsum_addUnit_sq_all`: for a fixed coordinate `i`, the shift
  `α ↦ α + eᵢ` turns `∑_α (αᵢ + 1) f(α + eᵢ)` into `∑_β βᵢ f(β)`.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators ENNReal InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (Gaussian.gaussianPi n)

/-! ## Marginals of the bivariate Gaussian product measure -/

lemma gaussianExpectation_fst
    (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : AEStronglyMeasurable f μg) :
    gaussianExpectation (n := n) ρ (fun x _y => f x) = gaussianMean n f := by
  unfold gaussianExpectation gaussianMean
  simp only
  -- `X` pushes `μbiv ρ` forward to the standard Gaussian (`measurePreserving_X`)
  have hmp := measurePreserving_X (n := n) ρ
  change (∫ xy, f (X (n := n) xy) ∂(μbiv (n := n) ρ)) = _
  have hmapX : Measure.map (X (n := n)) (μbiv (n := n) ρ) =
      Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
    simp [hmp.map_eq, Gaussian.gaussianPi, _root_.gaussianPi]
  have hf' : AEStronglyMeasurable f (Measure.map (X (n := n)) (μbiv (n := n) ρ)) := by
    rwa [hmapX]
  calc
    ∫ xy, f (X (n := n) xy) ∂(μbiv (n := n) ρ)
      = ∫ x, f x ∂(Measure.map (X (n := n)) (μbiv (n := n) ρ)) := by
          exact (integral_map hmp.aemeasurable hf').symm
    _ = _root_.gaussianMean n f := by
          rw [hmapX]

lemma gaussianExpectation_snd
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (f : (Fin n → ℝ) → ℝ) (hf : AEStronglyMeasurable f μg) :
    gaussianExpectation (n := n) ρ (fun _x y => f y) = gaussianMean n f := by
  unfold gaussianExpectation gaussianMean
  simp only
  -- `Y` pushes `μbiv ρ` forward to the standard Gaussian (`measurePreserving_Y`)
  have hmp := measurePreserving_Y (n := n) ρ hρ
  change (∫ xy, f (Y (n := n) xy) ∂(μbiv (n := n) ρ)) = _
  have hmapY : Measure.map (Y (n := n)) (μbiv (n := n) ρ) =
      Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
    simp [hmp.map_eq, Gaussian.gaussianPi, _root_.gaussianPi]
  have hf' : AEStronglyMeasurable f (Measure.map (Y (n := n)) (μbiv (n := n) ρ)) := by
    rwa [hmapY]
  calc
    ∫ xy, f (Y (n := n) xy) ∂(μbiv (n := n) ρ)
      = ∫ x, f x ∂(Measure.map (Y (n := n)) (μbiv (n := n) ρ)) := by
          exact (integral_map hmp.aemeasurable hf').symm
    _ = _root_.gaussianMean n f := by
          rw [hmapY]

/-! ## `addUnit/subUnit` reindexing for `tsum` -/

/-- The bijection `α ↦ α + eᵢ` between all multi-indices and those with `1 ≤ β i`. -/
def addUnitEquiv (i : Fin n) : (Fin n → ℕ) ≃ {β : Fin n → ℕ // 1 ≤ β i} where
  toFun α := ⟨addUnit (n := n) α i, by simp [addUnit]⟩
  invFun β := subUnit (n := n) β.1 i
  left_inv α := by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [subUnit, addUnit]
    · simp [subUnit, addUnit, Ne.symm hji]
  right_inv β := by
    ext j
    by_cases hji : j = i
    · subst hji
      have : β.1 j - 1 + 1 = β.1 j := Nat.sub_add_cancel β.2
      simp [addUnit, subUnit, this]
    · simp [addUnit, subUnit, Ne.symm hji]

lemma tsum_addUnit_mul
    (i : Fin n) (f : (Fin n → ℕ) → ℝ) :
    (∑' α : Fin n → ℕ, (α i + 1 : ℝ) * f (addUnit (n := n) α i)) =
      ∑' β : {β : Fin n → ℕ // 1 ≤ β i}, (β.1 i : ℝ) * f β.1 := by
  classical
  simpa [addUnitEquiv, addUnit, subUnit] using
    ((addUnitEquiv (n := n) i).tsum_eq
      (fun β => (β.1 i : ℝ) * f β.1))

lemma tsum_addUnit_sq
    (i : Fin n) (f : (Fin n → ℕ) → ℝ) :
    (∑' α : Fin n → ℕ, (α i + 1 : ℝ) * (f (addUnit (n := n) α i)) ^ 2) =
      ∑' β : {β : Fin n → ℕ // 1 ≤ β i}, (β.1 i : ℝ) * (f β.1) ^ 2 := by
  simpa using (tsum_addUnit_mul (n := n) i (fun β => (f β) ^ 2))

/-! ### Converting the `{β // 1 ≤ β i}` sums to unrestricted sums

Since the weight `(β i : ℝ)` is zero when `β i = 0`, we can freely extend the sum over
`{β // 1 ≤ β i}` to a sum over all multi-indices without changing the value. -/

lemma tsum_weight_ge1_eq_tsum
    (i : Fin n) (f : (Fin n → ℕ) → ℝ) :
    (∑' β : {β : Fin n → ℕ // 1 ≤ β i}, (β.1 i : ℝ) * f β.1) =
      ∑' β : Fin n → ℕ, (β i : ℝ) * f β := by
  classical
  have h :=
    (tsum_subtype (s := {β : Fin n → ℕ | 1 ≤ β i}) (f := fun β : Fin n → ℕ => (β i : ℝ) * f β))
  -- The indicator changes nothing, since the weight `β i` vanishes when `β i = 0`
  have hind :
      ({β : Fin n → ℕ | 1 ≤ β i}).indicator (fun β : Fin n → ℕ => (β i : ℝ) * f β) =
        fun β : Fin n → ℕ => (β i : ℝ) * f β := by
    funext β
    cases hβ : β i with
    | zero =>
        have : ¬ (1 ≤ β i) := by simp [hβ]
        simp [Set.indicator, hβ]
    | succ m =>
        have hmem : β ∈ {β : Fin n → ℕ | 1 ≤ β i} := by simp [hβ]
        simp [Set.indicator, hmem, hβ]
  rw [← hind]
  exact h

lemma tsum_weight_ge1_eq_tsum_sq
    (i : Fin n) (f : (Fin n → ℕ) → ℝ) :
    (∑' β : {β : Fin n → ℕ // 1 ≤ β i}, (β.1 i : ℝ) * (f β.1) ^ 2) =
      ∑' β : Fin n → ℕ, (β i : ℝ) * (f β) ^ 2 := by
  simpa using (tsum_weight_ge1_eq_tsum (n := n) i (fun β => (f β) ^ 2))

/-! ### All-index versions of `addUnit` reindexing -/

lemma tsum_addUnit_mul_all
    (i : Fin n) (f : (Fin n → ℕ) → ℝ) :
    (∑' α : Fin n → ℕ, (α i + 1 : ℝ) * f (addUnit (n := n) α i)) =
      ∑' β : Fin n → ℕ, (β i : ℝ) * f β := by
  -- Reindex to `{β // 1 ≤ β i}`, then extend to all `β`
  have h := tsum_addUnit_mul (n := n) i f
  simpa using h.trans (tsum_weight_ge1_eq_tsum (n := n) i f)

lemma tsum_addUnit_sq_all
    (i : Fin n) (f : (Fin n → ℕ) → ℝ) :
    (∑' α : Fin n → ℕ, (α i + 1 : ℝ) * (f (addUnit (n := n) α i)) ^ 2) =
      ∑' β : Fin n → ℕ, (β i : ℝ) * (f β) ^ 2 := by
  have h := tsum_addUnit_sq (n := n) i f
  simpa using h.trans (tsum_weight_ge1_eq_tsum_sq (n := n) i f)

end
end Hermite
end Gaussian
