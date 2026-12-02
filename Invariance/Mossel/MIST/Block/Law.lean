import Invariance.Mossel.MIST.Replacement.FiberBlock

/-!
# Gaussian law preservation for coefficient-block replacement

The proof of the Majority is Stablest theorem (Theorem 6.3 of Mossel, *Gaussian bounds for noise
correlation of functions*) uses hybrids that replace one coefficient block at a time. This file
proves the probabilistic fact behind those hybrids: if the outside coefficient vector and the
active replacement vector are independent standard Gaussian vectors, then the vector assembled by
taking one block from the active vector and all other blocks from the outside vector is again a
standard product Gaussian.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussianCoordinateReplacement

variable {n m : ℕ}

/--
The product coordinate `i : Fin n` to which a flattened Gaussian coefficient coordinate belongs.
-/
def gaussianCoeffBlockCoord
    (r : Fin (gaussianCoeffTargetDim n m)) : Fin n :=
  ((finProdFinEquiv (m := n) (n := m + 1)).symm r).1

theorem gaussianCoordBlockReplace_eq
    (i : Fin n)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ)
    (r : Fin (gaussianCoeffTargetDim n m)) :
    gaussianCoordBlockReplace i tail active r =
      if gaussianCoeffBlockCoord r = i then active r else tail r := by
  rfl

theorem measurable_gaussianCoordBlockReplace
    (i : Fin n) :
    Measurable
      (fun xz :
          (Fin (gaussianCoeffTargetDim n m) → ℝ) ×
            (Fin (gaussianCoeffTargetDim n m) → ℝ) =>
        gaussianCoordBlockReplace i xz.1 xz.2) := by
  refine Measurable.of_eval fun r => ?_
  by_cases hr : gaussianCoeffBlockCoord r = i
  · simp [gaussianCoordBlockReplace_eq, hr]
    exact (measurable_pi_apply r).comp measurable_snd
  · simp [gaussianCoordBlockReplace_eq, hr]
    exact (measurable_pi_apply r).comp measurable_fst

theorem gaussianCoordBlockReplace_preimage_pi
    (i : Fin n)
    (s : Fin (gaussianCoeffTargetDim n m) → Set ℝ) :
    (fun xz :
        (Fin (gaussianCoeffTargetDim n m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim n m) → ℝ) =>
      gaussianCoordBlockReplace i xz.1 xz.2) ⁻¹' Set.univ.pi s
      =
    (Set.univ.pi
      (fun r : Fin (gaussianCoeffTargetDim n m) =>
        if gaussianCoeffBlockCoord r = i then Set.univ else s r)) ×ˢ
      (Set.univ.pi
        (fun r : Fin (gaussianCoeffTargetDim n m) =>
          if gaussianCoeffBlockCoord r = i then s r else Set.univ)) := by
  ext xz
  constructor
  · intro hx
    constructor
    · intro r _hr
      by_cases hri : gaussianCoeffBlockCoord r = i
      · simp [hri]
      · have hrx := hx r (by simp)
        simpa [gaussianCoordBlockReplace_eq, hri] using hrx
    · intro r _hr
      by_cases hri : gaussianCoeffBlockCoord r = i
      · have hrx := hx r (by simp)
        simpa [gaussianCoordBlockReplace_eq, hri] using hrx
      · simp [hri]
  · intro hx r _hr
    by_cases hri : gaussianCoeffBlockCoord r = i
    · have hactive := hx.2 r (by simp)
      simpa [gaussianCoordBlockReplace_eq, hri] using hactive
    · have htail := hx.1 r (by simp)
      simpa [gaussianCoordBlockReplace_eq, hri] using htail

theorem prod_block_complement_mul_block
    {M : Type*} [CommMonoid M]
    (i : Fin n) (a : Fin (gaussianCoeffTargetDim n m) → M) :
    (∏ r : Fin (gaussianCoeffTargetDim n m),
        if gaussianCoeffBlockCoord r = i then (1 : M) else a r) *
      (∏ r : Fin (gaussianCoeffTargetDim n m),
        if gaussianCoeffBlockCoord r = i then a r else (1 : M))
      =
    ∏ r : Fin (gaussianCoeffTargetDim n m), a r := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro r _hr
  by_cases hri : gaussianCoeffBlockCoord r = i <;> simp [hri]

/--
Assembling an independent Gaussian active coefficient block with an independent
Gaussian outside vector preserves the full product Gaussian law.
-/
theorem gaussianPi_prod_map_gaussianCoordBlockReplace
    (i : Fin n) :
    ((gaussianPi (gaussianCoeffTargetDim n m)).prod
        (gaussianPi (gaussianCoeffTargetDim n m))).map
        (fun xz :
            (Fin (gaussianCoeffTargetDim n m) → ℝ) ×
              (Fin (gaussianCoeffTargetDim n m) → ℝ) =>
          gaussianCoordBlockReplace i xz.1 xz.2)
      =
    gaussianPi (gaussianCoeffTargetDim n m) := by
  classical
  let D := gaussianCoeffTargetDim n m
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  symm
  refine Measure.pi_eq ?_
  intro s hs
  have hmeas_target : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi hs
  rw [Measure.map_apply (measurable_gaussianCoordBlockReplace i) hmeas_target]
  rw [gaussianCoordBlockReplace_preimage_pi i s]
  rw [Measure.prod_prod]
  have hleft_eval :
      gaussianPi D
          (Set.univ.pi
            (fun r : Fin D =>
              if gaussianCoeffBlockCoord r = i then Set.univ else s r))
        =
      ∏ r : Fin D,
        γ (if gaussianCoeffBlockCoord r = i then Set.univ else s r) := by
    simp [gaussianPi, γ, Measure.pi_pi]
  have hright_eval :
      gaussianPi D
          (Set.univ.pi
            (fun r : Fin D =>
              if gaussianCoeffBlockCoord r = i then s r else Set.univ))
        =
      ∏ r : Fin D,
        γ (if gaussianCoeffBlockCoord r = i then s r else Set.univ) := by
    simp [gaussianPi, γ, Measure.pi_pi]
  rw [hleft_eval, hright_eval]
  have hleft_prod :
      (∏ r : Fin D,
          γ (if gaussianCoeffBlockCoord r = i then Set.univ else s r))
        =
      ∏ r : Fin D,
        if gaussianCoeffBlockCoord r = i then (1 : ENNReal) else γ (s r) := by
    refine Finset.prod_congr rfl ?_
    intro r _hr
    by_cases hri : gaussianCoeffBlockCoord r = i <;> simp [hri]
  have hright_prod :
      (∏ r : Fin D,
          γ (if gaussianCoeffBlockCoord r = i then s r else Set.univ))
        =
      ∏ r : Fin D,
        if gaussianCoeffBlockCoord r = i then γ (s r) else (1 : ENNReal) := by
    refine Finset.prod_congr rfl ?_
    intro r _hr
    by_cases hri : gaussianCoeffBlockCoord r = i <;> simp [hri]
  rw [hleft_prod, hright_prod]
  exact prod_block_complement_mul_block
    (n := n) (m := m) (M := ENNReal) i (fun r => γ (s r))

/--
Integral form of block-replacement law preservation.

Averaging a function after assembling an independent active block and outside tail is the same as
averaging it under the original product Gaussian. This is the Fubini/change-of-variables form
used by Gaussian-block hybrids.
-/
theorem gaussianMean_gaussianMean_gaussianCoordBlockReplace_eq
    (i : Fin n)
    (F : (Fin (gaussianCoeffTargetDim n m) → ℝ) → ℝ)
    (hF_int : Integrable F (gaussianPi (gaussianCoeffTargetDim n m))) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun tail : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              F (gaussianCoordBlockReplace i tail active)))
      =
    gaussianMean (gaussianCoeffTargetDim n m) F := by
  let D := gaussianCoeffTargetDim n m
  let μ := gaussianPi D
  let φ :
      (Fin D → ℝ) × (Fin D → ℝ) → Fin D → ℝ :=
    fun xz => gaussianCoordBlockReplace i xz.1 xz.2
  have hφ_meas : Measurable φ := by
    simpa [φ, D] using
      (measurable_gaussianCoordBlockReplace (n := n) (m := m) i)
  have hmap :
      Measure.map φ (μ.prod μ) = μ := by
    simpa [φ, μ, D] using
      (gaussianPi_prod_map_gaussianCoordBlockReplace (n := n) (m := m) i)
  have hF_map_int : Integrable F (Measure.map φ (μ.prod μ)) := by
    simpa [hmap, μ, D] using hF_int
  have hcomp_int :
      Integrable (fun xz : (Fin D → ℝ) × (Fin D → ℝ) => F (φ xz))
        (μ.prod μ) :=
    hF_map_int.comp_measurable hφ_meas
  have hprod_to_single :
      (∫ xz : (Fin D → ℝ) × (Fin D → ℝ), F (φ xz) ∂(μ.prod μ))
        =
      ∫ z : Fin D → ℝ, F z ∂μ := by
    have hmap_aesm :
        AEStronglyMeasurable F (Measure.map φ (μ.prod μ)) := by
      simpa [hmap, μ, D] using hF_int.aestronglyMeasurable
    have hmap_integral :=
      MeasureTheory.integral_map
        (μ := μ.prod μ) (φ := φ) (f := F)
        hφ_meas.aemeasurable hmap_aesm
    simpa [hmap] using hmap_integral.symm
  have hiter_to_prod :
      (∫ tail : Fin D → ℝ,
          (∫ active : Fin D → ℝ, F (φ (tail, active)) ∂μ) ∂μ)
        =
      ∫ xz : (Fin D → ℝ) × (Fin D → ℝ), F (φ xz) ∂(μ.prod μ) := by
    simpa [MeasureTheory.integral_prod, Function.uncurry] using
      (MeasureTheory.integral_prod
        (μ := μ) (ν := μ)
        (f := fun xz : (Fin D → ℝ) × (Fin D → ℝ) => F (φ xz))
        hcomp_int).symm
  calc
    gaussianMean D
        (fun tail : Fin D → ℝ =>
          gaussianMean D
            (fun active : Fin D → ℝ => F (φ (tail, active))))
        =
      (∫ tail : Fin D → ℝ,
          (∫ active : Fin D → ℝ, F (φ (tail, active)) ∂μ) ∂μ) := by
        rfl
    _ =
      ∫ xz : (Fin D → ℝ) × (Fin D → ℝ), F (φ xz) ∂(μ.prod μ) :=
        hiter_to_prod
    _ =
      ∫ z : Fin D → ℝ, F z ∂μ := hprod_to_single
    _ =
      gaussianMean D F := by
        rfl

end GaussianCoordinateReplacement

end

end Invariance.Mossel
