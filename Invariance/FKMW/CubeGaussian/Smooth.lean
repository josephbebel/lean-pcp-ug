import Boolean.Polynomial.LindebergSwap
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Slice.Harmonic.Gaussian.Measure
import Gaussian.Integrability.Basic
open Finset

/-!
# The biased cube as a product measure

The invariance principle of Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*)
passes through the chain

  slice ν_r  →  biased cube μ_p  →  Gaussian 𝒢_p.

This file defines the `p`-biased measure on `{0,1}^n` as the product measure
`CubeMeasure.cubeBool` on `Fin n → Bool` and proves that its integral is `cubeMeanP`
(`CubeMeasure.integral_eq_cubeMeanP`). The slice → cube step is in
`Invariance.FKMW.SimilarSlices`; the Lindeberg replacement on the cube–Gaussian product space,
built on the single-coordinate swap bound `Boolean.Lindeberg.singleSwap_bound_poly`, is in
`Invariance.FKMW.CubeGaussian.MOO` (after Mossel–O'Donnell–Oleszkiewicz) and
`Invariance.FKMW.CubeGaussian.Main`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

/-! ### Bernoulli product measure on `Bool^n` -/

namespace CubeMeasure
open Boolean

/-- A Bernoulli(p) measure on `Bool`: mass `p` at `true` and `1-p` at `false`. -/
noncomputable def bernoulliBool (p : ℝ) : Measure Bool :=
  (ENNReal.ofReal p) • Measure.dirac true + (ENNReal.ofReal (1 - p)) • Measure.dirac false

lemma bernoulliBool_apply_true (p : ℝ) :
    bernoulliBool p {true} = ENNReal.ofReal p := by
  classical
  simp [bernoulliBool]

lemma bernoulliBool_apply_false (p : ℝ) :
    bernoulliBool p {false} = ENNReal.ofReal (1 - p) := by
  classical
  simp [bernoulliBool]

lemma bernoulliBool_isProbabilityMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBool p) := by
  classical
  refine ⟨?_⟩
  -- `Bool` is finite: compute mass on the disjoint union `{true} ∪ {false}`.
  let s1 : Set Bool := {true}
  let s2 : Set Bool := {false}
  have huniv : (Set.univ : Set Bool) = s1 ∪ s2 := by
    ext b; cases b <;> simp [s1, s2]
  have hdisj : Disjoint s1 s2 := by
    refine Set.disjoint_left.2 ?_
    intro b hb1 hb2
    have hb1' : b = true := by simpa [s1] using hb1
    have hb2' : b = false := by simpa [s2] using hb2
    have : (true : Bool) = false := by simp [hb1'] at hb2'
    cases this
  have hμuniv :
      bernoulliBool p Set.univ =
        bernoulliBool p s1 + bernoulliBool p s2 := by
    -- `measure_union` only needs measurability of the second set.
    have hmeas2 : MeasurableSet s2 := by
      simp [s2]
    simpa [huniv, s1, s2] using (measure_union (μ := bernoulliBool p) hdisj hmeas2)
  -- `p ∈ [0,1]` ensures `ENNReal.ofReal p + ENNReal.ofReal (1-p) = 1`.
  have hp' : 0 ≤ (1 - p) := sub_nonneg.mpr hp1
  calc
    bernoulliBool p Set.univ
        = bernoulliBool p s1 + bernoulliBool p s2 := hμuniv
    _ = ENNReal.ofReal p + ENNReal.ofReal (1 - p) := by
            simp [s1, s2, bernoulliBool_apply_true, bernoulliBool_apply_false]
    _ = ENNReal.ofReal (p + (1 - p)) := by
            -- `ofReal` is additive on nonnegative inputs
            exact (ENNReal.ofReal_add hp0 hp').symm
    _ = 1 := by simp

/-- The product Bernoulli measure on `Fin n → Bool`. -/
noncomputable def cubeBool (n : ℕ) (p : ℝ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n => bernoulliBool p)

lemma cubeBool_isProbabilityMeasure (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (cubeBool n p) := by
  classical
  have : IsProbabilityMeasure (bernoulliBool p) :=
    bernoulliBool_isProbabilityMeasure (p := p) hp0 hp1
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => bernoulliBool p) i) :=
    fun _ => inferInstance
  -- `Measure.pi` of probability measures is a probability measure.
  simpa [cubeBool] using
    (MeasureTheory.Measure.pi.instIsProbabilityMeasure (μ := fun _ : Fin n => bernoulliBool p))

lemma cubeBool_apply_singleton (n : ℕ) (p : ℝ) (x : Fin n → Bool) :
    cubeBool n p {x} = ∏ i : Fin n, bernoulliBool p {x i} := by
  classical
  -- `pi_singleton` requires `SigmaFinite`; on `Bool` the measure is finite.
  have : IsFiniteMeasure (bernoulliBool p) := by
    refine ⟨?_⟩
    -- `μ univ` is finite by direct computation.
    have h_eq : bernoulliBool p (Set.univ : Set Bool) =
        ENNReal.ofReal p + ENNReal.ofReal (1 - p) := by
      -- same computation as in `bernoulliBool_isProbabilityMeasure`, but without bounds on `p`
      let s1 : Set Bool := {true}
      let s2 : Set Bool := {false}
      have huniv : (Set.univ : Set Bool) = s1 ∪ s2 := by
        ext b; cases b <;> simp [s1, s2]
      have hdisj : Disjoint s1 s2 := by
        refine Set.disjoint_left.2 ?_
        intro b hb1 hb2
        have hb1' : b = true := by simpa [s1] using hb1
        have hb2' : b = false := by simpa [s2] using hb2
        have : (true : Bool) = false := by simp only [hb1', Bool.true_eq_false] at hb2'
        cases this
      have hmeas2 : MeasurableSet s2 := by
        simp only [MeasurableSpace.measurableSet_top, s2]
      have hμuniv :
          bernoulliBool p Set.univ =
            bernoulliBool p s1 + bernoulliBool p s2 := by
        simpa [huniv, s1, s2] using (measure_union (μ := bernoulliBool p) hdisj hmeas2)
      calc
        bernoulliBool p Set.univ
            = bernoulliBool p s1 + bernoulliBool p s2 := hμuniv
        _ = ENNReal.ofReal p + ENNReal.ofReal (1 - p) := by
              simp [s1, s2, bernoulliBool_apply_true, bernoulliBool_apply_false]
    -- `ENNReal.ofReal _ < ⊤`.
    rw [h_eq]
    exact (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have : ∀ i : Fin n, SigmaFinite (bernoulliBool p) := fun _ => by infer_instance
  -- Avoid `simp` here; it can trigger unrelated typeclass searches.
  change Measure.pi (fun _ : Fin n => bernoulliBool p) ({x} : Set (Fin n → Bool))
      = ∏ i : Fin n, bernoulliBool p ({x i} : Set Bool)
  exact MeasureTheory.Measure.pi_singleton (μ := fun _ : Fin n => bernoulliBool p) x

lemma cubeBool_real_apply_singleton (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Bool) :
    (cubeBool n p).real {x} = ∏ i : Fin n, (if x i then p else (1 - p)) := by
  classical
  -- Expand the singleton mass as a product and take `toReal`.
  have hμ : cubeBool n p {x} = ∏ i : Fin n, bernoulliBool p {x i} :=
    cubeBool_apply_singleton (n := n) (p := p) x
  -- Compute each 1D mass explicitly.
  have hfactor : ∀ i : Fin n, bernoulliBool p {x i} = ENNReal.ofReal (if x i then p else (1 - p)) := by
    intro i
    cases hxi : x i <;> simp [bernoulliBool_apply_true, bernoulliBool_apply_false]
  -- Nonnegativity of the real weights.
  have hx_nonneg : ∀ i : Fin n, 0 ≤ (if x i then p else (1 - p)) := by
    intro i
    by_cases hx : x i
    · simp [hx, hp0]
    · have : 0 ≤ (1 - p) := sub_nonneg.mpr hp1
      simp [hx, this]
  -- `Measure.real` is `ENNReal.toReal` applied to the measure value.
  simp [Measure.real, hμ, hfactor, hx_nonneg, ENNReal.toReal_prod]

/-! ### Relating `cubeMeanP` to an integral -/

/-- For `0 ≤ p ≤ 1`, the integral of any `g` against the `p`-biased product measure
`cubeBool n p` equals `cubeMeanP n p g`. -/
lemma integral_eq_cubeMeanP (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : (Fin n → Bool) → ℝ) :
    ∫ x, g x ∂(cubeBool n p) = cubeMeanP n p g := by
  classical
  -- Provide finiteness instances so `measure_lt_top` doesn't trigger huge typeclass searches.
  have : IsProbabilityMeasure (cubeBool n p) := cubeBool_isProbabilityMeasure (n := n) (p := p) hp0 hp1
  have : IsFiniteMeasure (cubeBool n p) := by infer_instance
  -- Build `Integrable g` directly (finite domain + finite measure).
  have hg_meas : AEStronglyMeasurable g (cubeBool n p) := by
    -- On a finite type, every function is measurable (singletons are measurable).
    have hg : Measurable g := by
      classical
      -- `Fin n → Bool` is finite.
      exact measurable_of_finite g
    exact hg.aestronglyMeasurable
  have hg_hfi : HasFiniteIntegral g (cubeBool n p) := by
    -- Use `lintegral_fintype` to turn the integral into a finite sum.
    have hlt :
        (∫⁻ x, ENNReal.ofReal ‖g x‖ ∂(cubeBool n p)) < ⊤ := by
      classical
      have hsum :
          (∑ x : (Fin n → Bool), ENNReal.ofReal ‖g x‖ * (cubeBool n p) {x}) < ⊤ := by
        refine ENNReal.sum_lt_top.2 ?_
        intro x hx
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (cubeBool n p) {x})
      have hlin :
          (∫⁻ x : (Fin n → Bool), ENNReal.ofReal ‖g x‖ ∂(cubeBool n p)) =
            ∑ x : (Fin n → Bool), ENNReal.ofReal ‖g x‖ * (cubeBool n p) {x} :=
        MeasureTheory.lintegral_fintype (μ := cubeBool n p) (f := fun x => ENNReal.ofReal ‖g x‖)
      rw [hlin]
      exact hsum
    simp only [HasFiniteIntegral.of_finite]
  have hg_int : Integrable g (cubeBool n p) := ⟨hg_meas, hg_hfi⟩
  -- Expand the integral as a sum of singleton masses and rewrite them with
  -- `cubeBool_real_apply_singleton`.
  have := (MeasureTheory.integral_fintype (μ := cubeBool n p) (f := g) hg_int)
  -- `integral_fintype` produces `∑ x, μ.real {x} • g x`.
  simp [cubeMeanP, this, cubeBool_real_apply_singleton (n := n) (p := p) hp0 hp1,
    mul_comm]

end CubeMeasure

end
