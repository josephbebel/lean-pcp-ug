import Gaussian.Bivariate.Helpers
import Gaussian.Borell.CrossingCore
import Gaussian.NoiseStability.BooleanBridge
import Mathlib.Probability.Distributions.Fernique
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Gaussian.Measure.DensitySimp
import Gaussian.NoiseStability.LeMeasure
open Finset

namespace Gaussian

open BivariateGaussianHelpers

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-!
# Crossing probabilities and noise stability

Gaussian crossing-probability identities for sets of Gaussian measure `1/2`, following the
proof of Proposition 6.8 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*:

* the union bound along a Gaussian path: if `θ = cos(k arccos ρ)` then
  `crossingProb θ A ≤ k · crossingProb ρ A` (`crossing_union_bound`);
* the orthant probability `Pr(X > 0, Y < 0) = arccos(ρ)/(2π)` for a standard bivariate
  Gaussian with correlation `ρ` (`bivariate_gaussian_orthant_prob`), which makes the union bound
  an equality for halfspaces;
* the resulting transfer of the noise-stability deficit from `ρ` to `θ`, valid when
  `k · arccos ρ ≤ π` (`stability_subadditivity`).

See also: `Gaussian.Bivariate.Helpers` and `Gaussian.Borell.CommonAdvanced`.
-/


/-- For sets of measure 1/2, the noise stability is bounded by 1/2.

Noise stability is E[1_A(X) * 1_A(Y)] where (X,Y) have correlation ρ. Since 1_A(Y) ≤ 1, it is
at most E[1_A(X)] = gaussianMeasure A = 1/2. -/
lemma gaussianNoiseStabilitySet_le_half
    (A : Set (Fin n → ℝ)) (ρ : ℝ) (hA : MeasurableSet A)
    (hμ : gaussianMeasure A = 1/2) :
    gaussianNoiseStabilitySet A ρ ≤ 1/2 := by
  calc gaussianNoiseStabilitySet A ρ
      ≤ gaussianMeasure A := gaussianNoiseStabilitySet_le_measure A ρ hA
    _ = 1/2 := hμ

/-- A sequence that starts in `A` and is outside `A` at step `k` leaves `A` at some step
`j < k`: `x j ∈ A` and `x (j + 1) ∉ A`. -/
lemma exists_step_of_start_mem_of_end_not_mem {α : Type*} (A : Set α) :
    ∀ {k : ℕ} {x : ℕ → α}, x 0 ∈ A → x k ∉ A → ∃ j < k, x j ∈ A ∧ x (j + 1) ∉ A := by
  intro k
  induction k with
  | zero =>
      intro x h0 hk
      cases hk h0
  | succ k ih =>
      intro x h0 hk
      by_cases hk_mem : x k ∈ A
      · refine ⟨k, Nat.lt_succ_self k, hk_mem, ?_⟩
        simpa [Nat.succ_eq_add_one] using hk
      · rcases ih h0 hk_mem with ⟨j, hjlt, hjA, hjnA⟩
        exact ⟨j, Nat.lt_trans hjlt (Nat.lt_succ_self k), hjA, hjnA⟩

/-- For measurable `A`, `Stab_ρ(A) = Pr(X ∈ A, Y ∈ A)` under the product of `n` copies of
`bivariateGaussian ρ`. -/
lemma gaussianNoiseStabilitySet_eq_measureReal_both
    (A : Set (Fin n → ℝ)) (ρ : ℝ) (hA : MeasurableSet A) :
    gaussianNoiseStabilitySet A ρ =
      let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
      μn.real {xy : Fin n → ℝ × ℝ | (fun i => (xy i).1) ∈ A ∧ (fun i => (xy i).2) ∈ A} := by
  classical
  let μn : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let projSnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  have h_projFst : Measurable projFst := by
    change Measurable (projFstPi (n := n))
    exact measurable_projFstPi (n := n)
  have h_projSnd : Measurable projSnd := by
    change Measurable (projSndPi (n := n))
    exact measurable_projSndPi (n := n)
  have h_both_meas :
      MeasurableSet {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A} := by
    exact (h_projFst hA).inter (h_projSnd hA)
  unfold gaussianNoiseStabilitySet gaussianNoiseStabilitySet' gaussianNoiseStability setIndicator'
  -- After unfolding, the integrand simplifies to a nested `if` (still an indicator).
  have h_integrand' :
      (fun xy : Fin n → ℝ × ℝ =>
          if projSnd xy ∈ A then (if projFst xy ∈ A then (1 : ℝ) else 0) else 0) =
        Set.indicator {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A} (fun _ => (1 : ℝ)) := by
    funext xy
    by_cases h1 : projFst xy ∈ A <;> by_cases h2 : projSnd xy ∈ A <;> simp [h1, h2]
  -- Rewrite the integrand as an indicator and use `integral_indicator_one`.
  have h_ind :
      (∫ xy,
          Set.indicator {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A}
            (fun _ : Fin n → ℝ × ℝ => (1 : ℝ)) xy ∂μn) =
        μn.real {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A} := by
    change
      (∫ xy,
          Set.indicator {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A}
            (1 : (Fin n → ℝ × ℝ) → ℝ) xy ∂μn) =
        μn.real {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A}
    exact MeasureTheory.integral_indicator_one (μ := μn) h_both_meas
  simpa [μn, projFst, projSnd, h_integrand', MeasureTheory.measureReal_def] using h_ind

/-- For measurable `A` of Gaussian measure `1/2`, `crossingProb ρ A` is the probability
`Pr(X ∈ A, Y ∉ A)` under the product of `n` copies of `bivariateGaussian ρ`. -/
lemma crossingProb_eq_measureReal_crossing
    (A : Set (Fin n → ℝ)) (ρ : ℝ) (hA : MeasurableSet A)
    (hμ : gaussianMeasure A = 1/2) :
    crossingProb ρ A =
      let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
      μn.real {xy : Fin n → ℝ × ℝ | (fun i => (xy i).1) ∈ A ∧ (fun i => (xy i).2) ∉ A} := by
  classical
  let μn : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let projSnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  have h_projFst : Measurable projFst := by
    change Measurable (projFstPi (n := n))
    exact measurable_projFstPi (n := n)
  have h_projSnd : Measurable projSnd := by
    change Measurable (projSndPi (n := n))
    exact measurable_projSndPi (n := n)
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  have h_fst_map : μn.map projFst = γn := by
    change (bivariateGaussianPi n ρ).map (projFstPi (n := n)) = gaussianPi n
    exact bivariateGaussianPi_map_projFst (n := n) (ρ := ρ)
  have h_fst_real : μn.real (projFst ⁻¹' A) = gaussianMeasure A := by
    have : μn.real (projFst ⁻¹' A) = (μn.map projFst).real A := by
      simpa using (MeasureTheory.map_measureReal_apply (μ := μn) h_projFst hA).symm
    calc
      μn.real (projFst ⁻¹' A) = (μn.map projFst).real A := this
      _ = γn.real A := by simp only [h_fst_map]
      _ = gaussianMeasure A := by
        unfold gaussianMeasure gaussianMeasure'
        simp only [γn, γ, MeasureTheory.Measure.real]
  -- Identify the "both in A" event with `gaussianNoiseStabilitySet`.
  have h_both :
      gaussianNoiseStabilitySet A ρ =
        μn.real {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A} := by
    simpa [μn, projFst, projSnd] using gaussianNoiseStabilitySet_eq_measureReal_both (n := n) A ρ hA
  -- Decompose `{projFst ∈ A}` into the disjoint pieces `{projFst ∈ A ∧ projSnd ∈ A}` and
  -- `{projFst ∈ A ∧ projSnd ∉ A}`.
  have h_decomp :
      μn.real {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A} +
          μn.real {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∉ A} =
        μn.real (projFst ⁻¹' A) := by
    have h_t : MeasurableSet (projSnd ⁻¹' A) := h_projSnd hA
    have h_inter_add :=
      MeasureTheory.measureReal_inter_add_sdiff (μ := μn) (s := projFst ⁻¹' A) (t := projSnd ⁻¹' A) h_t
    have h_inter :
        (projFst ⁻¹' A) ∩ (projSnd ⁻¹' A) =
          {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∈ A} := by
      ext xy
      simp [projFst, projSnd]
    have h_diff :
        (projFst ⁻¹' A) \ (projSnd ⁻¹' A) =
          {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∉ A} := by
      ext xy
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_ofPred_eq, projFst, projSnd]
    simpa [h_inter, h_diff] using h_inter_add
  unfold crossingProb
  have h_half : μn.real (projFst ⁻¹' A) = (1 : ℝ) / 2 := by
    simpa [h_fst_real] using congrArg id hμ
  have h_local :
      (1 : ℝ) / 2 - gaussianNoiseStabilitySet A ρ =
        μn.real {xy : Fin n → ℝ × ℝ | projFst xy ∈ A ∧ projSnd xy ∉ A} := by
    linarith [h_decomp, h_both, h_half]
  simpa [μn, projFst, projSnd] using h_local

/-- **Gaussian path union bound.** For a measurable `A` of Gaussian measure `1/2`, `ρ ∈ [-1, 1]`
and `θ = cos(k · arccos ρ)`: `crossingProb θ A ≤ k · crossingProb ρ A`.

Proof: with `γ = arccos ρ` and independent standard Gaussians `Z₁, Z₂` on `ℝⁿ`, the points
`Xⱼ = Z₁ cos(jγ) + Z₂ sin(jγ)` form a path in which each consecutive pair `(Xⱼ, Xⱼ₊₁)` has
correlation `ρ` and the endpoints `(X₀, Xₖ)` have correlation `θ`. The event
`{X₀ ∈ A, Xₖ ∉ A}` is contained in `⋃ⱼ {Xⱼ ∈ A, Xⱼ₊₁ ∉ A}`, since a path from `A` to `Aᶜ`
must step out of `A` somewhere; the union bound and stationarity give
  Pr(X₀ ∈ A, Xₖ ∉ A) ≤ Σⱼ Pr(Xⱼ ∈ A, Xⱼ₊₁ ∉ A) = k · crossingProb ρ A. -/
lemma gaussianPathUnionBound
    (A : Set (Fin n → ℝ)) (ρ : ℝ) (k : ℕ)
    (hρ : -1 ≤ ρ ∧ ρ ≤ 1)
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure A = 1/2) :
    let θ := Real.cos (k * Real.arccos ρ)
    crossingProb θ A ≤ k * crossingProb ρ A := by
  intro θ
  classical
  -- Set up the Gaussian path construction from two independent n-dimensional Gaussians.
  let α : ℝ := Real.arccos ρ
  have hcos : Real.cos α = ρ := Real.cos_arccos hρ.1 hρ.2
  have hsqrt : Real.sqrt (1 - ρ ^ 2) = Real.sin α := by
    simpa [α] using (Real.sin_arccos ρ).symm
  have hθ : θ = Real.cos ((k : ℝ) * α) := by
    simp [θ, α]
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let μ2 : Measure (ℝ × ℝ) := γ.prod γ
  let μ0 : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => μ2)
  let X : ℕ → (Fin n → ℝ × ℝ) → (Fin n → ℝ) :=
    fun j zw i =>
      (zw i).1 * Real.cos ((j : ℝ) * α) + (zw i).2 * Real.sin ((j : ℝ) * α)
  let pairEnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) :=
    fun zw i => (X 0 zw i, X k zw i)
  let pairStep : ℕ → (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) :=
    fun j zw i => (X j zw i, X (j + 1) zw i)
  let E0k : Set (Fin n → ℝ × ℝ) := {zw | X 0 zw ∈ A ∧ X k zw ∉ A}
  let stepEvent : ℕ → Set (Fin n → ℝ × ℝ) := fun j => {zw | X j zw ∈ A ∧ X (j + 1) zw ∉ A}
  let projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let projSnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  let crossSet : Set (Fin n → ℝ × ℝ) := {xy | projFst xy ∈ A ∧ projSnd xy ∉ A}

  have h_cross_meas : MeasurableSet crossSet := by
    have h_projFst : Measurable projFst := by
      change Measurable (projFstPi (n := n))
      exact measurable_projFstPi (n := n)
    have h_projSnd : Measurable projSnd := by
      change Measurable (projSndPi (n := n))
      exact measurable_projSndPi (n := n)
    have h_preFst : MeasurableSet (projFst ⁻¹' A) := h_projFst hA
    have h_preSnd : MeasurableSet (projSnd ⁻¹' A) := h_projSnd hA
    have h_inter : MeasurableSet ((projFst ⁻¹' A) ∩ (projSnd ⁻¹' A)ᶜ) := h_preFst.inter h_preSnd.compl
    have h_eq : crossSet = (projFst ⁻¹' A) ∩ (projSnd ⁻¹' A)ᶜ := by
      ext xy
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, crossSet, projFst, projSnd]
    simpa [h_eq] using h_inter

  -- Combinatorial set containment: any path from A to Aᶜ crosses at some step.
  have h_subset : E0k ⊆ ⋃ j ∈ Finset.range k, stepEvent j := by
    intro zw hzw
    rcases exists_step_of_start_mem_of_end_not_mem (A := A) (x := fun m => X m zw) hzw.1 hzw.2 with
      ⟨j, hjlt, hjA, hjnA⟩
    have hjmem : j ∈ Finset.range k := Finset.mem_range.mpr hjlt
    refine Set.mem_iUnion.2 ?_
    refine ⟨j, ?_⟩
    refine Set.mem_iUnion.2 ?_
    exact ⟨hjmem, ⟨hjA, hjnA⟩⟩

  -- Each step pair has law `bivariateGaussian ρ` (stationarity of the rotated independent pair).
  have h_pairStep_map :
      ∀ j, (μ0.map (pairStep j)) = MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ) := by
    intro j
    -- Reduce to the one-dimensional statement via `Measure.pi_map_pi`.
    have h_meas_pairCoord :
        Measurable (fun z : ℝ × ℝ =>
          (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α),
            z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α))) := by
      fun_prop
    have h_ae :
        ∀ i : Fin n, AEMeasurable (fun z : ℝ × ℝ =>
          (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α),
            z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α))) μ2 :=
      fun _ => h_meas_pairCoord.aemeasurable
    have h_pairCoord_map :
        μ2.map (fun z : ℝ × ℝ =>
          (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α),
            z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α))) =
          bivariateGaussian ρ := by
      -- Identify this map with `gaussianCoupling ρ ∘ rotation (j*α)` and use rotation invariance.
      have hμ_id : (∫ x : ℝ, id x ∂γ) = (0 : ℝ) := by
        simp [γ]
      have h_rot : μ2.map (ContinuousLinearMap.rotation ((j : ℝ) * α)) = μ2 := by
        simpa [μ2] using
          (ProbabilityTheory.IsGaussian.map_rotation_eq_self (μ := γ) hμ_id ((j : ℝ) * α))
      have h_meas_rot :
          Measurable (ContinuousLinearMap.rotation ((j : ℝ) * α) : (ℝ × ℝ) → (ℝ × ℝ)) := by
        fun_prop
      have h_meas_coup : Measurable (gaussianCoupling ρ) := by
        exact (gaussianCoupling ρ).measurable
      -- Coordinate identity: the coupling after rotation produces the next point on the path.
      have h_coord :
          (fun z : ℝ × ℝ =>
              (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α),
                z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α))) =
            fun z => gaussianCoupling ρ (ContinuousLinearMap.rotation ((j : ℝ) * α) z) := by
        funext z
        have hX_succ :
            z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α) =
              Real.cos α * (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α)) +
                Real.sin α * (-z.1 * Real.sin ((j : ℝ) * α) + z.2 * Real.cos ((j : ℝ) * α)) := by
          -- Trigonometric addition formula for the path.
          simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, cos_add, sub_eq_add_neg, mul_add, mul_neg,
                    sin_add, mul_comm, add_left_comm, add_assoc, mul_left_comm, neg_mul, mul_assoc]
        ext
        · -- fst coordinate
          simp only [gaussianCoupling_apply,
                      ContinuousLinearMap.rotation_apply, smul_eq_mul, mul_comm, mul_neg, add_comm]
        · -- snd coordinate
          have hrot₁ :
              (ContinuousLinearMap.rotation ((j : ℝ) * α) z).1 =
                z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α) := by
            simp only [ContinuousLinearMap.rotation_apply, smul_eq_mul, mul_comm, mul_neg, add_comm]
          have hrot₂ :
              (ContinuousLinearMap.rotation ((j : ℝ) * α) z).2 =
                -z.1 * Real.sin ((j : ℝ) * α) + z.2 * Real.cos ((j : ℝ) * α) := by
            simp only [ContinuousLinearMap.rotation_apply, smul_eq_mul, mul_comm, mul_neg, add_comm, neg_mul]
          calc
            (z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α))
                = Real.cos α * (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α)) +
                    Real.sin α * (-z.1 * Real.sin ((j : ℝ) * α) + z.2 * Real.cos ((j : ℝ) * α)) := hX_succ
            _ = ρ * (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α)) +
                  Real.sqrt (1 - ρ ^ 2) *
                    (-z.1 * Real.sin ((j : ℝ) * α) + z.2 * Real.cos ((j : ℝ) * α)) := by
                  simp only [hcos, mul_add, neg_mul, mul_neg, mul_left_comm, mul_comm, mul_assoc, hsqrt]
            _ = (gaussianCoupling ρ (ContinuousLinearMap.rotation ((j : ℝ) * α) z)).2 := by
                  simp only [mul_add, sub_eq_add_neg, neg_mul, mul_comm, add_mul, mul_assoc, gaussianCoupling_apply, hrot₁, hrot₂]
      have h_map :
          μ2.map (fun z => gaussianCoupling ρ (ContinuousLinearMap.rotation ((j : ℝ) * α) z)) =
            bivariateGaussian ρ := by
        have : μ2.map (fun z => gaussianCoupling ρ (ContinuousLinearMap.rotation ((j : ℝ) * α) z)) =
            (μ2.map (ContinuousLinearMap.rotation ((j : ℝ) * α))).map (gaussianCoupling ρ) := by
          symm
          change
            (μ2.map (ContinuousLinearMap.rotation ((j : ℝ) * α))).map (gaussianCoupling ρ) =
              μ2.map (gaussianCoupling ρ ∘ ContinuousLinearMap.rotation ((j : ℝ) * α))
          exact MeasureTheory.Measure.map_map h_meas_coup h_meas_rot
        calc
          μ2.map (fun z => gaussianCoupling ρ (ContinuousLinearMap.rotation ((j : ℝ) * α) z))
              = (μ2.map (ContinuousLinearMap.rotation ((j : ℝ) * α))).map (gaussianCoupling ρ) := this
          _ = μ2.map (gaussianCoupling ρ) := by simp [h_rot]
          _ = bivariateGaussian ρ := by
            simp only [bivariateGaussian, μ2, γ]
      rw [h_coord]
      exact h_map
    have h_pairStep_meas : Measurable (pairStep j) := by
      classical
      unfold pairStep X
      refine Measurable.of_eval ?_
      intro i
      fun_prop
    have h_ae_pair :
        ∀ i : Fin n, AEMeasurable
          (fun z : ℝ × ℝ =>
            (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α),
              z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α))) μ2 :=
      fun _ => h_meas_pairCoord.aemeasurable
    have :
        μ0.map (pairStep j) =
          MeasureTheory.Measure.pi (fun _ : Fin n =>
            μ2.map (fun z : ℝ × ℝ =>
              (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α),
                z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α)))) := by
      simpa [μ0, pairStep, X] using (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => μ2) h_ae)
    calc
      μ0.map (pairStep j) =
          MeasureTheory.Measure.pi (fun _ : Fin n =>
            μ2.map (fun z : ℝ × ℝ =>
              (z.1 * Real.cos ((j : ℝ) * α) + z.2 * Real.sin ((j : ℝ) * α),
                z.1 * Real.cos (((j + 1 : ℕ) : ℝ) * α) + z.2 * Real.sin (((j + 1 : ℕ) : ℝ) * α)))) := this
      _ = MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ) := by
            congr 1
            funext i
            exact h_pairCoord_map

  -- Endpoint pair has law `bivariateGaussian θ`.
  have h_pairEnd_map :
      (μ0.map pairEnd) = MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian θ) := by
    -- Reduce to the one-dimensional statement via `Measure.pi_map_pi`.
    have h_meas_endCoord :
        Measurable (fun z : ℝ × ℝ =>
          (z.1, z.1 * Real.cos ((k : ℝ) * α) + z.2 * Real.sin ((k : ℝ) * α))) := by
      fun_prop
    have h_ae_end :
        ∀ i : Fin n, AEMeasurable (fun z : ℝ × ℝ =>
          (z.1, z.1 * Real.cos ((k : ℝ) * α) + z.2 * Real.sin ((k : ℝ) * α))) μ2 :=
      fun _ => h_meas_endCoord.aemeasurable
    have h_endCoord_map :
        μ2.map (fun z : ℝ × ℝ =>
          (z.1, z.1 * Real.cos ((k : ℝ) * α) + z.2 * Real.sin ((k : ℝ) * α))) =
          bivariateGaussian θ := by
      -- This is exactly the defining coupling, up to a possible sign of `sin (k*α)`.
      -- Use symmetry of the second coordinate to remove the sign.
      have hμ_id : (∫ x : ℝ, id x ∂γ) = (0 : ℝ) := by
        simp [γ]
      let t : ℝ := (k : ℝ) * α
      have ht : θ = Real.cos t := by
        simpa [t] using hθ
      -- Reflection on the second coordinate leaves `μ2` invariant.
      let negSnd : ℝ × ℝ → ℝ × ℝ := Prod.map id (fun y : ℝ => -y)
      have h_negSnd_meas : Measurable negSnd := by
        fun_prop
      have h_negSnd_map : μ2.map negSnd = μ2 := by
        -- Use `map_prod_map` and symmetry of `gaussianReal 0 1`.
        have h_prod :
            μ2.map negSnd =
              (γ.map (fun x : ℝ => x)).prod (γ.map (fun x : ℝ => -x)) := by
          change
            (γ.prod γ).map (Prod.map (fun x : ℝ => x) (fun y : ℝ => -y)) =
              (γ.map (fun x : ℝ => x)).prod (γ.map (fun x : ℝ => -x))
          exact (MeasureTheory.Measure.map_prod_map (μa := γ) (μc := γ)
            (f := fun x : ℝ => x) (g := fun x : ℝ => -x)
            (by fun_prop) (by fun_prop)).symm
        calc
          μ2.map negSnd = (γ.map (fun x : ℝ => x)).prod (γ.map (fun x : ℝ => -x)) := h_prod
          _ = γ.prod γ := by
                simp only [Measure.map_id', ProbabilityTheory.gaussianReal_map_neg, neg_zero, γ]
          _ = μ2 := by rfl
      by_cases hs : 0 ≤ Real.sin t
      · have hsin : Real.sin t = Real.sqrt (1 - Real.cos t ^ 2) := by
          simpa [abs_of_nonneg hs] using (Real.abs_sin_eq_sqrt_one_sub_cos_sq t)
        have hend :
            (fun z : ℝ × ℝ => (z.1, z.1 * Real.cos t + z.2 * Real.sin t)) =
              gaussianCoupling (Real.cos t) := by
          funext z
          simp only [gaussianCoupling_apply, hsin, mul_comm]
        calc
          μ2.map (fun z : ℝ × ℝ => (z.1, z.1 * Real.cos t + z.2 * Real.sin t))
              = μ2.map (gaussianCoupling (Real.cos t)) := by simp [hend]
          _ = bivariateGaussian (Real.cos t) := by simp [bivariateGaussian, μ2, γ]
          _ = bivariateGaussian θ := by simp [ht]
      · have hsneg : Real.sin t < 0 := lt_of_not_ge hs
        have hsin : Real.sin t = -Real.sqrt (1 - Real.cos t ^ 2) := by
          have : -Real.sin t = Real.sqrt (1 - Real.cos t ^ 2) := by
            simpa [abs_of_neg hsneg] using (Real.abs_sin_eq_sqrt_one_sub_cos_sq t)
          linarith
        have hend :
            (fun z : ℝ × ℝ => (z.1, z.1 * Real.cos t + z.2 * Real.sin t)) =
              gaussianCoupling (Real.cos t) ∘ negSnd := by
          funext z
          simp only [hsin, sub_eq_add_neg, mul_neg, Function.comp, gaussianCoupling_apply, mul_comm,
              Prod.map_snd, Prod.map_fst, neg_mul, negSnd, id]
        have h_meas_coup : Measurable (gaussianCoupling (Real.cos t)) := by
          exact (gaussianCoupling (Real.cos t)).measurable
        have h_map :
            μ2.map (gaussianCoupling (Real.cos t) ∘ negSnd) =
              bivariateGaussian (Real.cos t) := by
          have : μ2.map (gaussianCoupling (Real.cos t) ∘ negSnd) =
              (μ2.map negSnd).map (gaussianCoupling (Real.cos t)) := by
            symm
            exact MeasureTheory.Measure.map_map h_meas_coup h_negSnd_meas
          calc
            μ2.map (gaussianCoupling (Real.cos t) ∘ negSnd)
                = (μ2.map negSnd).map (gaussianCoupling (Real.cos t)) := this
            _ = μ2.map (gaussianCoupling (Real.cos t)) := by simp [h_negSnd_map]
            _ = bivariateGaussian (Real.cos t) := by
              simp only [bivariateGaussian, μ2, γ]
        simpa [hend, ht, t] using h_map
    have :
        μ0.map pairEnd =
          MeasureTheory.Measure.pi (fun _ : Fin n =>
            μ2.map (fun z : ℝ × ℝ =>
              (z.1, z.1 * Real.cos ((k : ℝ) * α) + z.2 * Real.sin ((k : ℝ) * α)))) := by
      simpa [μ0, pairEnd, X] using (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => μ2) h_ae_end)
    calc
      μ0.map pairEnd =
          MeasureTheory.Measure.pi (fun _ : Fin n =>
            μ2.map (fun z : ℝ × ℝ =>
              (z.1, z.1 * Real.cos ((k : ℝ) * α) + z.2 * Real.sin ((k : ℝ) * α)))) := this
      _ = MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian θ) := by
            congr 1
            funext i
            exact h_endCoord_map

  -- Convert crossing probabilities to `μ0.real` of the corresponding crossing events.
  have h_crossing_end :
      crossingProb θ A = μ0.real E0k := by
    have h_cross :=
      crossingProb_eq_measureReal_crossing (n := n) A θ hA hμ
    have h_preim : pairEnd ⁻¹' crossSet = E0k := by
      ext zw
      simp [pairEnd, crossSet, projFst, projSnd, E0k, X]
    have h_map_real : μ0.real E0k = (μ0.map pairEnd).real crossSet := by
      have h_pairEnd_meas : Measurable pairEnd := by
        classical
        unfold pairEnd X
        refine Measurable.of_eval ?_
        intro i
        simp
        fun_prop
      simpa [h_preim] using
        (MeasureTheory.map_measureReal_apply (μ := μ0) h_pairEnd_meas h_cross_meas).symm
    let μθ : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian θ)
    have h_cross' : crossingProb θ A = μθ.real crossSet := by
      simpa [μθ, crossSet, projFst, projSnd] using h_cross
    have h_measure : μ0.real E0k = μθ.real crossSet := by
      calc
        μ0.real E0k = (μ0.map pairEnd).real crossSet := h_map_real
        _ = μθ.real crossSet := by
              simp only [μθ, h_pairEnd_map]
    exact h_cross'.trans h_measure.symm

  have h_crossing_step :
      ∀ j, μ0.real (stepEvent j) = crossingProb ρ A := by
    intro j
    have h_cross := crossingProb_eq_measureReal_crossing (n := n) A ρ hA hμ
    have h_preim : (pairStep j) ⁻¹' crossSet = stepEvent j := by
      ext zw
      simp only [Nat.cast_add, Nat.cast_one, Set.preimage_ofPred_eq, Set.mem_ofPred_eq, pairStep, X, crossSet, projFst,
          projSnd, stepEvent]
    have h_pairStep_meas : Measurable (pairStep j) := by
      classical
      unfold pairStep X
      refine Measurable.of_eval ?_
      intro i
      simp only [Nat.cast_add, Nat.cast_one]
      fun_prop
    have h_map_real : μ0.real (stepEvent j) = (μ0.map (pairStep j)).real crossSet := by
      simpa [h_preim] using
        (MeasureTheory.map_measureReal_apply (μ := μ0) h_pairStep_meas h_cross_meas).symm
    let μρ : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    have h_cross' : crossingProb ρ A = μρ.real crossSet := by
      simpa [μρ, crossSet, projFst, projSnd] using h_cross
    have h_measure : μ0.real (stepEvent j) = μρ.real crossSet := by
      calc
        μ0.real (stepEvent j) = (μ0.map (pairStep j)).real crossSet := h_map_real
        _ = μρ.real crossSet := by
              simp only [μρ, h_pairStep_map j]
    exact h_measure.trans h_cross'.symm

  -- Union bound over the `k` steps.
  calc
    crossingProb θ A = μ0.real E0k := h_crossing_end
    _ ≤ μ0.real (⋃ j ∈ Finset.range k, stepEvent j) := by
          refine MeasureTheory.measureReal_mono h_subset (h₂ := ?_)
          simp only [Finset.mem_range, ne_eq, measure_ne_top, not_false_eq_true]
    _ ≤ ∑ j ∈ Finset.range k, μ0.real (stepEvent j) := by
          simpa using (MeasureTheory.measureReal_biUnion_finset_le (μ := μ0) (s := Finset.range k)
            (f := stepEvent))
    _ = ∑ _j ∈ Finset.range k, crossingProb ρ A := by
          simp only [h_crossing_step, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = k * crossingProb ρ A := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]


/-- **Union bound for correlated Gaussians** (the union bound in the proof of Proposition 6.8
of Mossel–Neeman, *Robust optimality of Gaussian noise stability*).

For a measurable `A` of Gaussian measure `1/2`, `ρ ∈ [-1, 1]` and `θ = cos(k · arccos ρ)`, the
crossing probability at correlation `θ` is at most `k` times the crossing probability at `ρ`.

Proof idea: along the path `Z(γ) = Z₁ cos γ + Z₂ sin γ` with `Z₁, Z₂` independent, `Z(0)` and
`Z(k γ)` have correlation `cos(k γ) = θ`, and a union bound over the `k` segments gives
  Pr(Z(0) ∈ A, Z(k γ) ∉ A) ≤ Σⱼ Pr(Z(j γ) ∈ A, Z((j+1) γ) ∉ A) = k · crossingProb ρ A.

The cases `k = 0` and `k = 1` are direct; for `k ≥ 2` this is `gaussianPathUnionBound`. -/
lemma crossing_union_bound
    (A : Set (Fin n → ℝ)) (ρ : ℝ) (k : ℕ)
    (hρ : -1 ≤ ρ ∧ ρ ≤ 1)
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure A = 1/2) :
    let θ := Real.cos (k * Real.arccos ρ)
    crossingProb θ A ≤ k * crossingProb ρ A := by
  intro θ
  -- At k = 0, θ = 1 and `crossingProb 1 A = 1/2 - γ(A) = 0`; at k = 1, cos(arccos ρ) = ρ.
  rcases k with _ | k'
  · -- k = 0
    have h_theta_one : θ = 1 := by
      simp only [θ, Nat.cast_zero, zero_mul, Real.cos_zero]
    simp only [Nat.cast_zero, zero_mul]
    unfold crossingProb
    rw [h_theta_one, gaussianNoiseStabilitySet_one A hA, hμ]
    norm_num
  · rcases k' with _ | k''
    · -- k = 1
      simp only [zero_add, Nat.cast_one, one_mul]
      have h_theta_eq_rho : θ = ρ := by
        simp only [θ, zero_add, Nat.cast_one, one_mul]
        exact Real.cos_arccos hρ.1 hρ.2
      rw [h_theta_eq_rho]
    · -- k ≥ 2: `gaussianPathUnionBound`.
      have h_k_ge_2 : k'' + 2 ≥ 2 := Nat.le_add_left 2 k''

      -- `crossingProb ρ A ≥ 0`, since `Stab_ρ(A) ≤ γ(A) = 1/2`
      have h_cross_nonneg : 0 ≤ crossingProb ρ A := by
        unfold crossingProb
        linarith [gaussianNoiseStabilitySet_le_half A ρ hA hμ]

      have h_result := gaussianPathUnionBound A ρ (k'' + 2) hρ hA hμ
      convert h_result using 2

/-! ### Orthant probability

The orthant probability `Pr(X > 0, Y < 0) = arccos(ρ)/(2π)` for a standard bivariate Gaussian
with correlation `ρ`. Writing `(X, Y) = (Z₁, ρ Z₁ + √(1 - ρ²) Z₂)` with `Z₁, Z₂` independent,
the quadrant pulls back to a wedge in the `(Z₁, Z₂)`-plane whose polar angles form an interval
of length `arccos ρ`. The product Gaussian density is radial, so in polar coordinates the wedge
mass is `arccos(ρ)/(2π)` times the total mass `1`; the radial integral cancels and is never
computed.
-/

/-- **Bivariate Gaussian Orthant Probability**

For standard bivariate Gaussian (X,Y) with correlation ρ ∈ (-1,1):
  Pr(X > 0, Y < 0) = arccos(ρ)/(2π)

This is equivalent to: Pr(X > 0, Y > 0) = 1/4 + arcsin(ρ)/(2π)
since arccos(ρ) = π/2 - arcsin(ρ). The proof writes the quadrant as a wedge of angle
`arccos ρ` for a pair of independent standard Gaussians and integrates in polar
coordinates. -/
lemma bivariate_gaussian_orthant_prob (ρ : ℝ) (hρ : -1 < ρ ∧ ρ < 1) :
    -- Pr_ρ(X > 0, Y < 0) for standard bivariate Gaussian
    let crossingQuadrant := (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0)
    crossingQuadrant.toReal = Real.arccos ρ / (2 * Real.pi) := by
  classical
  -- We prove the equivalent `ENNReal` statement and then take `toReal`.
  let Q : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let cq := (bivariateGaussian ρ) Q
  have hQ : MeasurableSet Q := MeasurableSet.prod measurableSet_Ioi measurableSet_Iio
  have hρ' : -1 ≤ ρ ∧ ρ ≤ 1 := neg_one_le_and_le_one_of_strict hρ
  have hρabs : |ρ| < 1 := abs_lt_one_of_neg_one_lt_and_lt_one hρ
  let γ : ℝ := Real.arccos ρ
  have hγ_pos : 0 < γ := arccos_pos_of_lt_one hρ.2
  have hγ_lt_pi : γ < Real.pi := arccos_lt_pi_of_neg_one_lt hρ.1 hρ'.2
  have hcosγ : Real.cos γ = ρ := cos_arccos' hρ'
  have hsinγ : Real.sin γ = Real.sqrt (1 - ρ ^ 2) := sin_arccos' ρ

  -- Unfold `bivariateGaussian` and pull back to independent Gaussians via `gaussianCoupling`.
  have hmeasCoupling : Measurable (gaussianCoupling ρ) := by
    exact (gaussianCoupling ρ).measurable
  have hcq_pull : cq = (μ.prod μ) ((gaussianCoupling ρ) ⁻¹' Q) := by
    simp only [cq, bivariateGaussian, MeasureTheory.Measure.map_apply hmeasCoupling hQ, μ]

  -- Simplify the preimage of the quadrant: it is a wedge in `ℝ × ℝ`.
  let W : Set (ℝ × ℝ) :=
    {p | 0 < p.1 ∧ ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2 < 0}
  have hW : (gaussianCoupling ρ) ⁻¹' Q = W := by
    ext p
    simp only [Set.mem_preimage, gaussianCoupling_apply, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio, Set.mem_ofPred_eq, Q, W]
  have hW_meas : MeasurableSet W := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst |>.measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2 < 0} :=
      isOpen_lt
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_const |>.measurableSet
    exact h1.inter h2

  -- Rewrite `μ.prod μ` as a Lebesgue measure with density, so that we can use polar coordinates.
  let pdf := ProbabilityTheory.gaussianPDF 0 1
  have hμ : μ = volume.withDensity pdf := by
    simpa [μ, pdf] using (ProbabilityTheory.gaussianReal_of_var_ne_zero (μ := (0 : ℝ))
      (v := (1)) (by simp))
  have hμprod :
      μ.prod μ = (volume : Measure (ℝ × ℝ)).withDensity (fun p => pdf p.1 * pdf p.2) := by
    have hpdf_meas : Measurable pdf := by
      simpa [pdf] using (ProbabilityTheory.measurable_gaussianPDF 0 (1 : NNReal))
    calc
      μ.prod μ =
          ((volume : Measure ℝ).withDensity pdf).prod ((volume : Measure ℝ).withDensity pdf) := by
            simp [hμ]
      _ =
          ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity (fun p => pdf p.1 * pdf p.2) := by
            simpa using
              (MeasureTheory.prod_withDensity (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
                hpdf_meas hpdf_meas)
      _ = (volume : Measure (ℝ × ℝ)).withDensity (fun p => pdf p.1 * pdf p.2) := by
            rfl

  -- Reduce to a polar-coordinate computation under `volume` on `ℝ × ℝ`.
  have hW_prob :
      cq = ENNReal.ofReal (Real.arccos ρ / (2 * Real.pi)) := by
    rw [hcq_pull, hW, hμprod]
    -- Pass to polar coordinates (`lintegral_comp_polarCoord_symm`). The density is radial and the
    -- wedge `W` is an angular interval of length `γ = arccos ρ`, so the wedge mass is
    -- `γ/(2π)` times the total mass 1.
    let J : Set ℝ := Set.Ioo (-(Real.pi / 2)) (γ - Real.pi / 2)
    have hJ_meas : MeasurableSet J := by simp [J]
    have hJ_subset : J ⊆ Set.Ioo (-Real.pi) Real.pi := by
      intro θ hθ
      have hθ1 : -Real.pi < θ := by
        have : -Real.pi < -(Real.pi / 2) := by linarith [Real.pi_pos]
        exact lt_of_lt_of_le this (le_of_lt hθ.1)
      have hθ2 : θ < Real.pi := by
        have : γ - Real.pi / 2 < Real.pi := by linarith [hγ_lt_pi]
        exact lt_trans hθ.2 this
      exact ⟨hθ1, hθ2⟩

    -- Membership in `W` in polar coordinates.
    have hW_polar :
        ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
          (polarCoord.symm p ∈ W ↔ p.2 ∈ J) := by
      intro p hp
      rcases hp with ⟨hr, hθ⟩
      have hr0 : 0 < p.1 := hr
      have hx : (polarCoord.symm p).1 = p.1 * Real.cos p.2 := by rfl
      have hy : (polarCoord.symm p).2 = p.1 * Real.sin p.2 := by rfl
      have hW_def :
          polarCoord.symm p ∈ W ↔
            (0 < p.1 * Real.cos p.2) ∧
              (ρ * (p.1 * Real.cos p.2) + Real.sqrt (1 - ρ ^ 2) * (p.1 * Real.sin p.2) < 0) := by
        simp only [polarCoord_symm_apply, Set.mem_ofPred_eq, W]
      -- Use `p.1 > 0` to cancel the radial factor.
      have hpos_cos : (0 < p.1 * Real.cos p.2) ↔ 0 < Real.cos p.2 := by
        constructor
        · intro h
          have hpr : 0 < p.1 := hr0
          rcases mul_pos_iff.mp h with ⟨_, hc⟩ | ⟨hp_neg, _⟩
          · exact hc
          · exact absurd hp_neg (not_lt.mpr hpr.le)
        · intro h
          exact mul_pos hr0 h
      have hineq :
          (ρ * (p.1 * Real.cos p.2) + Real.sqrt (1 - ρ ^ 2) * (p.1 * Real.sin p.2) < 0) ↔
            (Real.cos (γ - p.2) < 0) := by
        -- Factor out `p.1`, then use `cos(γ - θ) = cos γ * cos θ + sin γ * sin θ`.
        have hfactor : ρ * (p.1 * Real.cos p.2) + Real.sqrt (1 - ρ ^ 2) * (p.1 * Real.sin p.2) =
            p.1 * (ρ * Real.cos p.2 + Real.sqrt (1 - ρ ^ 2) * Real.sin p.2) := by ring
        rw [hfactor]
        have hr0' : 0 < p.1 := hr0
        -- ρ cos θ + √(1-ρ²) sin θ = cos(γ - θ)
        have hkey : ρ * Real.cos p.2 + Real.sqrt (1 - ρ ^ 2) * Real.sin p.2 = Real.cos (γ - p.2) := by
          rw [← hsinγ, ← hcosγ, Real.cos_sub]
        rw [hkey]
        constructor
        · intro h
          rcases mul_neg_iff.mp h with ⟨_, hcneg⟩ | ⟨hp_neg, _⟩
          · exact hcneg
          · exact absurd hp_neg (not_lt.mpr hr0'.le)
        · intro hcosneg
          exact mul_neg_of_pos_of_neg hr0' hcosneg
      -- Put the pieces together and convert the trigonometric inequalities to interval membership.
      have hθ_cos : 0 < Real.cos p.2 ↔ p.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · intro hcos
          -- On `(-π, π)`, `cos θ > 0` forces `θ ∈ (-π/2, π/2)`.
          have hθ_lt : p.2 < Real.pi / 2 := by
            by_contra h'
            have hθ' : Real.pi / 2 ≤ p.2 := le_of_not_gt h'
            have hcos_neg : Real.cos p.2 ≤ 0 := by
              cases' hθ'.eq_or_lt with heq hstrict
              · rw [← heq]; exact le_of_eq Real.cos_pi_div_two
              · exact le_of_lt (Real.cos_neg_of_pi_div_two_lt_of_lt hstrict (by linarith [hθ.2]))
            exact absurd hcos (not_lt_of_ge hcos_neg)
          have hθ_gt : -(Real.pi / 2) < p.2 := by
            by_contra h'
            have hθ' : p.2 ≤ -(Real.pi / 2) := le_of_not_gt h'
            have hcos_neg : Real.cos p.2 ≤ 0 := by
              cases' hθ'.eq_or_lt with heq hstrict
              · rw [heq]; simp [Real.cos_neg, Real.cos_pi_div_two]
              · have hneg : Real.pi / 2 < -p.2 := by linarith
                have hcn : Real.cos (-p.2) < 0 :=
                  Real.cos_neg_of_pi_div_two_lt_of_lt hneg (by linarith [hθ.1])
                simp only [Real.cos_neg] at hcn
                exact le_of_lt hcn
            exact absurd hcos (not_lt_of_ge hcos_neg)
          exact ⟨hθ_gt, hθ_lt⟩
        · intro hθI
          exact Real.cos_pos_of_mem_Ioo hθI
      -- θ ∈ (-π/2, π/2) and θ < γ - π/2 iff polarCoord.symm p ∈ W.
      have hcombine : polarCoord.symm p ∈ W ↔ (p.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ p.2 < γ - Real.pi / 2) := by
        rw [hW_def]
        constructor
        · intro ⟨hposcos, hineqneg⟩
          have hcos : 0 < Real.cos p.2 := hpos_cos.mp hposcos
          have hmemI : p.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := hθ_cos.mp hcos
          have hcosneg : Real.cos (γ - p.2) < 0 := hineq.mp hineqneg
          -- From cos(γ - p.2) < 0 and p.2 ∈ (-π/2, π/2), we get p.2 < γ - π/2.
          have hlt : p.2 < γ - Real.pi / 2 := by
            by_contra h'
            have hle : γ - Real.pi / 2 ≤ p.2 := le_of_not_gt h'
            have hgdiff : γ - p.2 ≤ Real.pi / 2 := by linarith
            -- From p.2 > -π/2 (hmemI.1), we get γ - p.2 < γ + π/2 < 3π/2.
            have hldiff : -(Real.pi / 2) < γ - p.2 := by linarith [hγ_pos, hmemI.2]
            cases' hgdiff.eq_or_lt with heq hstrict
            · have hcos_zero : Real.cos (γ - p.2) = 0 := by rw [heq]; exact Real.cos_pi_div_two
              exact absurd hcos_zero (ne_of_lt hcosneg)
            · have hcos_pos : 0 < Real.cos (γ - p.2) := Real.cos_pos_of_mem_Ioo ⟨hldiff, hstrict⟩
              exact absurd hcos_pos (not_lt_of_ge (le_of_lt hcosneg))
          exact ⟨hmemI, hlt⟩
        · intro ⟨hmemI, hlt⟩
          have hcos : 0 < Real.cos p.2 := hθ_cos.mpr hmemI
          have hposcos : 0 < p.1 * Real.cos p.2 := hpos_cos.mpr hcos
          -- From p.2 < γ - π/2 and p.2 > -π/2 (hmemI.1), derive cos(γ - p.2) < 0.
          have hlow : Real.pi / 2 < γ - p.2 := by linarith
          have hup : γ - p.2 < Real.pi + Real.pi / 2 := by linarith [hγ_lt_pi, hmemI.1]
          have hcosneg : Real.cos (γ - p.2) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlow hup
          have hineqneg := hineq.mpr hcosneg
          exact ⟨hposcos, hineqneg⟩
      have hfinal : polarCoord.symm p ∈ W ↔ p.2 ∈ J := by
        rw [hcombine]
        simp only [J, Set.mem_Ioo]
        constructor
        · intro ⟨⟨hlo, _⟩, hhi⟩
          exact ⟨hlo, hhi⟩
        · intro ⟨hlo, hhi⟩
          -- From `hhi : p.2 < γ - π/2` and `γ < π`, we get `p.2 < π - π/2 = π/2`
          have hp2_lt : p.2 < Real.pi / 2 := by linarith [hγ_lt_pi]
          exact ⟨⟨hlo, hp2_lt⟩, hhi⟩
      exact hfinal

    let dens := fun (q : ℝ × ℝ) => pdf q.1 * pdf q.2
    have h_total :
        (∫⁻ p in Set.univ, dens p ∂(volume : Measure (ℝ × ℝ))) = 1 := by
      -- This is `μ.prod μ` mass on `univ`.
      have : (μ.prod μ) Set.univ = 1 := by
        simp only [measure_univ]
      simpa [hμprod, dens, MeasureTheory.withDensity_apply, MeasurableSet.univ] using this

    -- Express both the wedge mass and total mass in polar coordinates.
    have h_polar_total :
        (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * dens (polarCoord.symm p)
            ∂(volume : Measure (ℝ × ℝ))) =
          (∫⁻ p in Set.univ, dens p ∂(volume : Measure (ℝ × ℝ))) := by
      -- `lintegral_comp_polarCoord_symm` is stated for the full space; apply it to `dens`.
      simpa [polarCoord_target, smul_eq_mul] using
        (lintegral_comp_polarCoord_symm (f := dens))

    have h_polar_wedge :
        (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
            (if p.2 ∈ J then dens (polarCoord.symm p) else 0)
            ∂(volume : Measure (ℝ × ℝ))) =
          (∫⁻ p in W, dens p ∂(volume : Measure (ℝ × ℝ))) := by
      have h_polar_ind :
          (∫⁻ p in polarCoord.target,
              ENNReal.ofReal p.1 *
                (Set.indicator W dens (polarCoord.symm p))
              ∂(volume : Measure (ℝ × ℝ))) =
            ∫⁻ p, Set.indicator W dens p ∂(volume : Measure (ℝ × ℝ)) := by
        simpa [polarCoord_target, smul_eq_mul] using
          (lintegral_comp_polarCoord_symm (f := Set.indicator W dens))
      have h_ind_set : (∫⁻ p, Set.indicator W dens p ∂(volume : Measure (ℝ × ℝ))) =
          ∫⁻ p in W, dens p ∂(volume : Measure (ℝ × ℝ)) := by
        simpa using (MeasureTheory.lintegral_indicator (μ := (volume : Measure (ℝ × ℝ))) hW_meas dens)
      -- On the target, `polarCoord.symm p ∈ W` iff `p.2 ∈ J`.
      have h_ind : ∀ p ∈ polarCoord.target,
          Set.indicator W dens (polarCoord.symm p) =
            if p.2 ∈ J then dens (polarCoord.symm p) else 0 := by
        intro p hp
        have hiff : polarCoord.symm p ∈ W ↔ p.2 ∈ J := hW_polar p hp
        by_cases hθJ : p.2 ∈ J
        · -- p.2 ∈ J means polarCoord.symm p ∈ W
          have hmem : polarCoord.symm p ∈ W := hiff.mpr hθJ
          simp only [Set.indicator, hmem, hθJ, ↓reduceIte]
        · -- p.2 ∉ J means polarCoord.symm p ∉ W
          have hnmem : polarCoord.symm p ∉ W := fun h => hθJ (hiff.mp h)
          simp only [Set.indicator, hnmem, hθJ, ↓reduceIte]
      have h_lhs : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
          Set.indicator W dens (polarCoord.symm p) ∂volume) =
          ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
            (if p.2 ∈ J then dens (polarCoord.symm p) else 0) ∂volume := by
        apply MeasureTheory.setLIntegral_congr_fun (MeasurableSet.prod measurableSet_Ioi measurableSet_Ioo)
        intro p hp
        simp only [Set.mem_prod] at hp
        have hp' : p ∈ polarCoord.target := by simp [polarCoord_target, hp]
        simp only [h_ind p hp']
      calc (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
              (if p.2 ∈ J then dens (polarCoord.symm p) else 0) ∂volume)
          = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
              Set.indicator W dens (polarCoord.symm p) ∂volume := h_lhs.symm
        _ = ∫⁻ p, Set.indicator W dens p ∂volume := h_polar_ind
        _ = ∫⁻ p in W, dens p ∂volume := h_ind_set

    let R : ℝ → ENNReal := fun r =>
      ENNReal.ofReal r *
        (pdf (r * Real.cos 0) * pdf (r * Real.sin 0))
    -- The wedge mass as a fraction of the total mass; the radial integral is not computed.
    have h_ratio :
        (∫⁻ p in W, dens p ∂(volume : Measure (ℝ × ℝ))) =
          ENNReal.ofReal (Real.arccos ρ / (2 * Real.pi)) := by
      -- The polar integrands depend on the angle only through the indicator of `J`, and share the
      -- same radial factor; so wedge mass / total mass = vol(J) / vol((-π, π)) = γ/(2π).
      -- We use that `volume (Ioo (-π) π) = 2π` and `volume J = γ`.
      have hvol_full :
          (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) = ENNReal.ofReal (2 * Real.pi) := by
        rw [Real.volume_Ioo]
        congr 1
        linarith [Real.pi_pos]
      have hvol_J : (volume J : ENNReal) = ENNReal.ofReal γ := by
        -- `J = (-(π/2), γ-π/2)` has length `γ`.
        simp only [J]
        rw [Real.volume_Ioo]
        congr 1
        ring
      -- The product density is radial: pdf(x) pdf(y) = (2π)⁻¹ exp(-(x² + y²)/2).

      have h_dens_radial : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
          dens (polarCoord.symm p) = ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-p.1^2 / 2)) := by
        intro p hp
        rcases hp with ⟨hr, hθ⟩
        simp only [dens]
        have hpdf_eq : ∀ z : ℝ, (pdf z : ENNReal) =
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z^2 / 2)) := by
          intro z
          simp only [pdf, ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal]
          apply congrArg ENNReal.ofReal
          simp only [sub_zero, NNReal.coe_one]
          ring_nf
        rw [hpdf_eq, hpdf_eq]
        have h_sum_sq : (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 = p.1^2 := by
          have hcs : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2
          calc (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2
              = p.1^2 * Real.cos p.2 ^ 2 + p.1^2 * Real.sin p.2 ^ 2 := by ring
            _ = p.1^2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
            _ = p.1^2 * 1 := by rw [hcs]
            _ = p.1^2 := by ring
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ _)]
        congr 1
        -- (√(2π))⁻¹ exp(-x²/2) * (√(2π))⁻¹ exp(-y²/2) = (2π)⁻¹ exp(-r²/2)
        have hsqrt_sq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
          rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
        have hexp_add : Real.exp (-(p.1 * Real.cos p.2)^2 / 2) * Real.exp (-(p.1 * Real.sin p.2)^2 / 2) =
            Real.exp (-p.1^2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          calc -(p.1 * Real.cos p.2) ^ 2 / 2 + -(p.1 * Real.sin p.2) ^ 2 / 2
              = -((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) / 2 := by ring
            _ = -p.1^2 / 2 := by rw [h_sum_sq]
        calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.1 * Real.cos p.2)^2 / 2)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.1 * Real.sin p.2)^2 / 2))
            = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-(p.1 * Real.cos p.2)^2 / 2) * Real.exp (-(p.1 * Real.sin p.2)^2 / 2)) := by ring
          _ = (2 * Real.pi)⁻¹ * Real.exp (-p.1^2 / 2) := by rw [hsqrt_sq, hexp_add]

      let F : ℝ → ENNReal := fun r => ENNReal.ofReal r *
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-r^2 / 2))

      -- On the target, the polar integrand equals F(r) (independent of θ)
      have h_integrand_eq : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
          ENNReal.ofReal p.1 * dens (polarCoord.symm p) = F p.1 := by
        intro p hp
        simp only [F]
        rw [h_dens_radial p hp]

      have hF_meas : Measurable F := by
        change Measurable
          ((fun r : ℝ => ENNReal.ofReal r) *
            fun r => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2)))
        exact (ENNReal.measurable_ofReal.comp measurable_id).mul
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul
              (Real.measurable_exp.comp
                (((measurable_id : Measurable (id : ℝ → ℝ)).pow_const (2 : ℕ)).neg.div_const 2))))

      let RI : ENNReal := ∫⁻ r in Set.Ioi (0 : ℝ), F r

      -- The total integral in polar coords factors as RI * vol((-π, π))
      have h_total_factor : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * dens (polarCoord.symm p)
          ∂(volume : Measure (ℝ × ℝ))) = RI * (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) := by
        simp only [polarCoord_target]
        calc (∫⁻ p in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal p.1 * dens (polarCoord.symm p) ∂volume)
            = ∫⁻ p in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi, F p.1 ∂volume := by
                apply MeasureTheory.setLIntegral_congr_fun
                · exact MeasurableSet.prod measurableSet_Ioi measurableSet_Ioo
                · intro p hp
                  simp at hp
                  have hp_target : p ∈ polarCoord.target := by simp [polarCoord_target, hp]
                  exact h_integrand_eq p hp_target
          _ = RI * (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) := by
                simp only [RI]
                -- Use Fubini: volume on ℝ × ℝ = volume.prod volume
                have hvol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
                rw [hvol_prod]
                have hFubini :
                    (∫⁻ p in (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi), F p.1 ∂volume.prod volume) =
                      ∫⁻ r in Set.Ioi (0 : ℝ),
                        ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi, F r ∂volume ∂volume := by
                  have hAe :
                      AEMeasurable (fun p : ℝ × ℝ => F p.1)
                        (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
                          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
                    (hF_meas.comp measurable_fst).aemeasurable
                  simpa using
                    (MeasureTheory.setLIntegral_prod
                      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
                      (s := Set.Ioi (0 : ℝ)) (t := Set.Ioo (-Real.pi) Real.pi)
                      (f := fun p : ℝ × ℝ => F p.1) hAe)
                refine hFubini.trans ?_
                have h_inner : ∀ r : ℝ, (∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, F r) =
                    F r * (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) := by
                  intro r
                  rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply MeasurableSet.univ]
                  simp
                simp_rw [h_inner]
                simpa using
                  (MeasureTheory.lintegral_mul_const
                    (μ := (volume.restrict (Set.Ioi (0 : ℝ))))
                    (r := (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal))
                    (f := F) hF_meas)

      -- From the total being 1: RI * vol((-π,π)) = 1, so RI = 1 / vol((-π,π))
      have h_RI_vol : RI * (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) = 1 := by
        calc RI * (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal)
            = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * dens (polarCoord.symm p)
                ∂(volume : Measure (ℝ × ℝ)) := h_total_factor.symm
          _ = ∫⁻ p in Set.univ, dens p ∂(volume : Measure (ℝ × ℝ)) := h_polar_total
          _ = 1 := h_total

      have h_vol_ne_zero : (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) ≠ 0 := by
        rw [hvol_full]
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * Real.pi))

      have h_vol_ne_top : (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) ≠ ⊤ := by
        rw [hvol_full]
        exact ENNReal.ofReal_ne_top

      have h_RI_eq : RI = 1 / (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) := by
        rw [ENNReal.eq_div_iff h_vol_ne_zero h_vol_ne_top]
        rw [mul_comm]
        exact h_RI_vol

      -- The wedge integral in polar coords factors as RI * vol(J)
      have h_wedge_factor :
          (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
              (if p.2 ∈ J then dens (polarCoord.symm p) else 0) ∂(volume : Measure (ℝ × ℝ))) =
            RI * (volume J : ENNReal) := by
        simp only [polarCoord_target]
        -- Rewrite the wedge integral as an integral of the radial function over `Set.Ioi 0 ×ˢ J`.
        have h_wedge_eq :
            (∫⁻ p in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal p.1 * (if p.2 ∈ J then dens (polarCoord.symm p) else 0) ∂volume) =
              ∫⁻ p in Set.Ioi 0 ×ˢ J, F p.1 ∂volume := by
          -- The integrand is `G(p)` on `Set.Ioi 0 ×ˢ J` and `0` outside, written as an indicator.
          have hJ_sub : J ⊆ Set.Ioo (-Real.pi) Real.pi := hJ_subset
          set s : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
          set t : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ J
          have hs_meas : MeasurableSet s := MeasurableSet.prod measurableSet_Ioi measurableSet_Ioo
          have ht_meas : MeasurableSet t := MeasurableSet.prod measurableSet_Ioi hJ_meas
          have ht_subset : t ⊆ s := by
            intro p hp
            simp [s, t, Set.mem_prod] at hp ⊢
            exact ⟨hp.1, hJ_sub hp.2⟩
          let G : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal p.1 * dens (polarCoord.symm p)
          have hG_on :
              ∀ p ∈ s,
                ENNReal.ofReal p.1 * (if p.2 ∈ J then dens (polarCoord.symm p) else 0) =
                  t.indicator G p := by
            intro p hp
            have hp_s : 0 < p.1 ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by
              simpa [s, Set.mem_prod] using hp
            have hp1 : 0 < p.1 := hp_s.1
            by_cases hJp : p.2 ∈ J
            · have hmem : p ∈ t := by
                simp [t, Set.mem_prod, hp1, hJp]
              simp [G, Set.indicator, hmem, hJp]
            · have hnmem : p ∉ t := by
                intro hpt
                have hp_t : 0 < p.1 ∧ p.2 ∈ J := by
                  simpa [t, Set.mem_prod] using hpt
                exact hJp hp_t.2
              simp [G, Set.indicator, hnmem, hJp]
          calc
            (∫⁻ p in s, ENNReal.ofReal p.1 *
                  (if p.2 ∈ J then dens (polarCoord.symm p) else 0) ∂volume) =
                ∫⁻ p in s, t.indicator G p ∂volume := by
                  apply MeasureTheory.setLIntegral_congr_fun hs_meas
                  intro p hp
                  simpa [s] using hG_on p hp
            _ = ∫⁻ p in t ∩ s, G p ∂volume := by
                  simpa [s, t] using
                    (MeasureTheory.setLIntegral_indicator (μ := (volume : Measure (ℝ × ℝ))) ht_meas G)
            _ = ∫⁻ p in t, G p ∂volume := by
                  have : t ∩ s = t := Set.inter_eq_left.mpr ht_subset
                  simp [this]
            _ = ∫⁻ p in t, F p.1 ∂volume := by
                  apply MeasureTheory.setLIntegral_congr_fun ht_meas
                  intro p hp
                  have hp_target : p ∈ polarCoord.target := by
                    have hp' : 0 < p.1 ∧ p.2 ∈ J := by
                      simpa [t, Set.mem_prod] using hp
                    have : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hJ_sub hp'.2
                    simp [polarCoord_target, hp'.1, this]
                  simpa [G] using (h_integrand_eq p hp_target)
            _ = ∫⁻ p in Set.Ioi 0 ×ˢ J, F p.1 ∂volume := by
                  rfl
        -- Factor the product integral over `Set.Ioi 0 ×ˢ J`.
        have h_prod_factor :
            (∫⁻ p in Set.Ioi 0 ×ˢ J, F p.1 ∂volume) =
              (∫⁻ r in Set.Ioi (0 : ℝ), F r) * (volume J) := by
          have hvol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
          rw [hvol_prod]
          have hFubiniJ :
              (∫⁻ p in (Set.Ioi (0 : ℝ) ×ˢ J), F p.1 ∂volume.prod volume) =
                ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ _θ in J, F r ∂volume ∂volume := by
            have hAe :
                AEMeasurable (fun p : ℝ × ℝ => F p.1)
                  (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ J)) :=
              (hF_meas.comp measurable_fst).aemeasurable
            simpa using
              (MeasureTheory.setLIntegral_prod
                (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
                (s := Set.Ioi (0 : ℝ)) (t := J)
                (f := fun p : ℝ × ℝ => F p.1) hAe)
          refine hFubiniJ.trans ?_
          have h_inner : ∀ r : ℝ, (∫⁻ _ in J, F r) = F r * (volume J : ENNReal) := by
            intro r
            rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply MeasurableSet.univ]
            simp
          simp_rw [h_inner]
          simpa using
            (MeasureTheory.lintegral_mul_const
              (μ := (volume.restrict (Set.Ioi (0 : ℝ))))
              (r := (volume J : ENNReal))
              (f := F) hF_meas)
        calc
          (∫⁻ p in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal p.1 * (if p.2 ∈ J then dens (polarCoord.symm p) else 0) ∂volume) =
              ∫⁻ p in Set.Ioi 0 ×ˢ J, F p.1 ∂volume := h_wedge_eq
          _ = (∫⁻ r in Set.Ioi (0 : ℝ), F r) * (volume J : ENNReal) := h_prod_factor
          _ = RI * (volume J : ENNReal) := by simp [RI]

      -- Combine: wedge = RI * vol(J) = (vol(J) / vol(full)) * 1 = γ/(2π)
      calc (∫⁻ p in W, dens p ∂volume)
          = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
              (if p.2 ∈ J then dens (polarCoord.symm p) else 0) ∂volume := by
                rw [← h_polar_wedge]
        _ = RI * (volume J : ENNReal) := h_wedge_factor
        _ = (1 / (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal)) * (volume J : ENNReal) := by
              rw [h_RI_eq]
        _ = (volume J : ENNReal) / (volume (Set.Ioo (-Real.pi) Real.pi) : ENNReal) := by
              rw [one_div, mul_comm]
              rfl
        _ = ENNReal.ofReal γ / ENNReal.ofReal (2 * Real.pi) := by
              rw [hvol_J, hvol_full]
        _ = ENNReal.ofReal (γ / (2 * Real.pi)) := by
              rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * Real.pi)]
          _ = ENNReal.ofReal (Real.arccos ρ / (2 * Real.pi)) := by
                simp only [γ]
    have hwd :
        (volume.withDensity fun p : ℝ × ℝ => pdf p.1 * pdf p.2) W =
          ∫⁻ p in W, dens p ∂(volume : Measure (ℝ × ℝ)) := by
      simpa [dens] using
        (MeasureTheory.withDensity_apply (μ := (volume : Measure (ℝ × ℝ))) dens hW_meas)
    rw [hwd]
    exact h_ratio

  have h_nonneg : 0 ≤ Real.arccos ρ / (2 * Real.pi) := by
    have h1 : 0 ≤ Real.arccos ρ := Real.arccos_nonneg ρ
    have h2 : 0 < (2 * Real.pi) := by nlinarith [Real.pi_pos]
    exact div_nonneg h1 h2.le
  have : cq.toReal = Real.arccos ρ / (2 * Real.pi) := by
    simp only [hW_prob, h_nonneg, ENNReal.toReal_ofReal]
  simpa [cq, Q] using this

/-- **NoAtoms for linear combination of n independent Gaussians**

For a non-zero vector `a : Fin n → ℝ`, the pushforward of the n-dimensional standard
Gaussian under the linear form L(x) = ∑ᵢ aᵢxᵢ is a 1D Gaussian with variance
σ² = ∑ᵢ aᵢ² > 0 (`gaussianReal_map_linearForm`), which has no atoms.

This generalizes `noAtoms_gaussianLinearCombination` from 2D to n dimensions. -/
lemma noAtoms_gaussianLinearForm (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, (a i)^2 ≠ 0) :
    MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.map (fun x : Fin n → ℝ => ∑ i, a i * x i)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) := by
  -- The law of `L(x) = ∑ᵢ aᵢ xᵢ` under the product Gaussian is `N(0, ∑ᵢ aᵢ²)`
  -- (`gaussianReal_map_linearForm`), which has no atoms since the variance is nonzero
  -- (`ProbabilityTheory.nullSingletonClass_gaussianReal`).
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
  let σ_sq : NNReal :=
    ⟨∑ i, (a i)^2, Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩
  have hσ_sq_ne : σ_sq ≠ 0 := by
    intro h
    have hsum_zero : ∑ i, a i ^ 2 = 0 := by
      exact congrArg NNReal.toReal h
    exact ha hsum_zero
  have h_law : γn.map L = ProbabilityTheory.gaussianReal 0 σ_sq := by
    convert gaussianReal_map_linearForm n a using 1
    congr 1
  -- The pushforward is a non-degenerate 1D Gaussian, hence atomless.
  simpa [γn, L, γ, h_law] using (ProbabilityTheory.nullSingletonClass_gaussianReal hσ_sq_ne)

/-- For `a ≠ 0`, the set of `xy : Fin n → ℝ × ℝ` whose first projection lies on the hyperplane
`{x | ∑ᵢ aᵢxᵢ = 0}` has measure zero under `Measure.pi (fun _ => bivariateGaussian ρ)`.

The first marginal is the standard Gaussian on `ℝⁿ`, and hyperplanes are null for it. -/
lemma hyperplane_preimage_bivariateGaussian_measure_zero
    (n : ℕ) (a : Fin n → ℝ) (ha : a ≠ 0) (ρ : ℝ) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let hyperplane := {x : Fin n → ℝ | ∑ i, a i * x i = 0}
    let projFst := fun (xy : Fin n → ℝ × ℝ) => fun i => (xy i).1
    μn (projFst ⁻¹' hyperplane) = 0 := by
  intro μn hyperplane projFst
  let γ := ProbabilityTheory.gaussianReal 0 1
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  have h_fst_map : μn.map projFst = γn := by
    change (bivariateGaussianPi n ρ).map (projFstPi (n := n)) = gaussianPi n
    exact bivariateGaussianPi_map_projFst (n := n) (ρ := ρ)
  have h_hyperplane_meas : MeasurableSet hyperplane := by
    have hL : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
      Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
    have h_eq : hyperplane = (fun x : Fin n → ℝ => ∑ i, a i * x i) ⁻¹' ({0} : Set ℝ) := by
      ext x; simp [hyperplane]
    rw [h_eq]
    exact (MeasurableSet.singleton (0 : ℝ)).preimage hL
  have h_projFst : Measurable projFst := by
    change Measurable (projFstPi (n := n))
    exact measurable_projFstPi (n := n)
  have h_hyperplane_zero : γn hyperplane = 0 := by
    have hσ_sq_pos : ∑ i, (a i)^2 > 0 := by
      have h_exists := Function.ne_iff.mp ha
      obtain ⟨i, hi⟩ := h_exists
      have h_pos_term : (a i)^2 > 0 := sq_pos_of_ne_zero hi
      exact Finset.sum_pos' (fun j _ => sq_nonneg (a j)) ⟨i, Finset.mem_univ i, h_pos_term⟩
    have hσ_sq_ne : ∑ i, (a i)^2 ≠ 0 := ne_of_gt hσ_sq_pos
    have h_meas_L : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
      Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
    rw [show hyperplane = (fun x : Fin n → ℝ => ∑ i, a i * x i) ⁻¹' {0} by ext x; simp [hyperplane]]
    rw [← MeasureTheory.Measure.map_apply h_meas_L (MeasurableSet.singleton 0)]
    have h_var_nonneg : (0 : ℝ) ≤ ∑ i, (a i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
    set v : NNReal := ⟨∑ i, (a i)^2, h_var_nonneg⟩ with hv_def
    have hv_ne : v ≠ 0 := by
      rw [ne_eq, NNReal.eq_iff, hv_def]
      simp only [NNReal.coe_zero]
      exact hσ_sq_ne
    have : MeasureTheory.NullSingletonClass (γn.map (fun x : Fin n → ℝ => ∑ i, a i * x i)) :=
      noAtoms_gaussianLinearForm n a hσ_sq_ne
    exact MeasureTheory.measure_singleton 0
  -- μn(projFst⁻¹(hyperplane)) = γn(hyperplane) = 0
  rw [← MeasureTheory.Measure.map_apply h_projFst h_hyperplane_meas, h_fst_map, h_hyperplane_zero]

/-- **Hyperplane has Gaussian measure zero**

For any non-zero vector `a`, the hyperplane {x | ⟨a,x⟩ = c} has Gaussian measure 0.
This is because the linear form L(x) = ∑ᵢ aᵢxᵢ has a 1D Gaussian distribution
with variance σ² = ∑ᵢ aᵢ² > 0, and 1D Gaussians with positive variance have no atoms. -/
lemma hyperplane_gaussianMeasure_zero (n : ℕ) (a : Fin n → ℝ) (c : ℝ) (ha : a ≠ 0) :
    gaussianMeasure {x : Fin n → ℝ | ∑ i, a i * x i = c} = 0 := by
  unfold gaussianMeasure gaussianMeasure'
  set γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) with hγn
  have h_eq : {x : Fin n → ℝ | ∑ i, a i * x i = c} =
      (fun x => ∑ i, a i * x i) ⁻¹' {c} := by ext; simp
  rw [h_eq]
  suffices h : γn ((fun x => ∑ i, a i * x i) ⁻¹' {c}) = 0 by
    simp only [h, ENNReal.toReal_zero]
  have h_meas : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  rw [← MeasureTheory.Measure.map_apply h_meas (MeasurableSet.singleton c)]
  -- The law of the linear form is a nondegenerate Gaussian, hence has no atoms
  have hσ_sq_pos : ∑ i, (a i)^2 > 0 := by
    have h_exists := Function.ne_iff.mp ha
    obtain ⟨i, hi⟩ := h_exists
    have h_pos_term : (a i)^2 > 0 := sq_pos_of_ne_zero hi
    exact Finset.sum_pos' (fun j _ => sq_nonneg (a j)) ⟨i, Finset.mem_univ i, h_pos_term⟩
  have hσ_sq_ne : ∑ i, (a i)^2 ≠ 0 := ne_of_gt hσ_sq_pos
  have h_noAtoms := noAtoms_gaussianLinearForm n a hσ_sq_ne
  exact h_noAtoms.measure_singleton c

/-- For a halfspace of Gaussian measure 1/2, the threshold must be 0.

If H = {x | ∑ᵢ aᵢxᵢ ≥ b} has gaussianMeasure H = 1/2, then b = 0.
This is because the Gaussian measure of a halfspace is 1 - Φ(b/σ) where σ = ‖a‖,
and Φ(0) = 1/2, so b/σ = 0 implies b = 0. -/
lemma halfspace_threshold_zero_of_measure_half
    (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0)
    (hμ : gaussianMeasure {x : Fin n → ℝ | ∑ i, a i * x i ≥ b} = 1/2) :
    b = 0 := by
  let σ_sq : ℝ := ∑ i, (a i)^2
  have hσ_sq_pos : 0 < σ_sq := by
    apply Finset.sum_pos'
    · intro i _; exact sq_nonneg (a i)
    · have ⟨i, hi⟩ := Function.ne_iff.mp ha
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let σ : ℝ := Real.sqrt σ_sq
  have hσ_pos : 0 < σ := Real.sqrt_pos_of_pos hσ_sq_pos

  -- The measure of H = { x | ∑ᵢ aᵢxᵢ ≥ b } is 1 - Φ(b/σ)
  have h_measure_formula : (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      {x | ∑ i, a i * x i ≥ b}).toReal = 1 - stdNormalCDF (b / σ) :=
    gaussianMeasure_halfspace_linearForm n a b hσ_sq_pos

  unfold gaussianMeasure gaussianMeasure' at hμ
  rw [h_measure_formula] at hμ
  have h_cdf_eq : stdNormalCDF (b / σ) = 1 / 2 := by linarith

  -- Φ(0) = 1/2 and Φ is injective, so b/σ = 0
  have h_b_div_σ_eq_zero : b / σ = 0 := by
    have h_cdf_zero : stdNormalCDF 0 = 1 / 2 := stdNormalCDF_zero
    exact stdNormalCDF_injective (h_cdf_eq.trans h_cdf_zero.symm)
  have := div_eq_zero_iff.mp h_b_div_σ_eq_zero
  cases this with
  | inl h => exact h
  | inr h => linarith [hσ_pos]

/-- **Halfspace crossing formula.** For a halfspace `H` of Gaussian measure `1/2` and
`ρ ∈ (-1, 1)`, `crossingProb ρ H = arccos(ρ)/(2π)`.

The halfspace is centered, the normalized linear form maps the `ρ`-correlated pair to a
standard bivariate Gaussian with correlation `ρ`, and `bivariate_gaussian_orthant_prob`
computes the crossing quadrant. -/
lemma halfspace_crossing_formula
    (H : Set (Fin n → ℝ)) (hH : IsHalfspace H) (hμ : gaussianMeasure H = 1/2)
    (ρ : ℝ) (hρ : -1 < ρ ∧ ρ < 1) :
    crossingProb ρ H = Real.arccos ρ / (2 * Real.pi) := by
  classical
  unfold IsHalfspace IsHalfspace' at hH
  obtain ⟨a, b, hH_eq⟩ := hH

  have hμ_orig : gaussianMeasure H = 1/2 := hμ

  -- `a ≠ 0`: otherwise `H` is `∅` or everything
  have ha_ne_zero : a ≠ 0 := by
    intro ha_zero
    simp only [ha_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hH_eq
    by_cases hb : b ≤ 0
    · -- H = univ, measure = 1 ≠ 1/2
      have hH_univ : H = Set.univ := by
        ext x; simp only [hH_eq, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hb
      rw [hH_univ] at hμ
      unfold gaussianMeasure gaussianMeasure' at hμ
      have h_prob : MeasureTheory.IsProbabilityMeasure
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
        inferInstance
      simp only at hμ
      rw [MeasureTheory.measure_univ, ENNReal.toReal_one] at hμ
      linarith
    · -- H = ∅, measure = 0 ≠ 1/2
      push Not at hb
      have hH_empty : H = ∅ := by
        ext x; simp only [hH_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hb
      rw [hH_empty] at hμ
      unfold gaussianMeasure gaussianMeasure' at hμ
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero] at hμ
      linarith

  let σ_sq : ℝ := ∑ i, (a i)^2
  have hσ_sq_pos : 0 < σ_sq := by
    apply Finset.sum_pos'
    · intro i _; exact sq_nonneg (a i)
    · have ⟨i, hi⟩ := Function.ne_iff.mp ha_ne_zero
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let σ : ℝ := Real.sqrt σ_sq
  have hσ_pos : 0 < σ := Real.sqrt_pos_of_pos hσ_sq_pos

  -- The threshold is 0: `γ(H) = 1 - Φ(b/σ) = 1/2`
  have h_measure_formula : (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      {x | ∑ i, a i * x i ≥ b}).toReal = 1 - stdNormalCDF (b / σ) :=
    gaussianMeasure_halfspace_linearForm n a b hσ_sq_pos

  unfold gaussianMeasure gaussianMeasure' at hμ
  rw [hH_eq] at hμ
  rw [h_measure_formula] at hμ
  have h_cdf_eq : stdNormalCDF (b / σ) = 1 / 2 := by linarith

  have h_b_div_σ_eq_zero : b / σ = 0 := by
    have h_cdf_zero : stdNormalCDF 0 = 1 / 2 := stdNormalCDF_zero
    exact stdNormalCDF_injective (h_cdf_eq.trans h_cdf_zero.symm)
  have hb_eq_zero : b = 0 := by
    have := div_eq_zero_iff.mp h_b_div_σ_eq_zero
    cases this with
    | inl h => exact h
    | inr h => linarith [hσ_pos]

  have hH_eq_nonneg : H = { x | ∑ i, a i * x i ≥ 0 } := by simp [hH_eq, hb_eq_zero]

  have hH_meas : MeasurableSet H := by
    rw [hH_eq]
    have hlinear : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
      Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
    exact measurableSet_le (measurable_const (a := b)) hlinear

  have h_crossing_meas := crossingProb_eq_measureReal_crossing H ρ hH_meas hμ_orig

  -- With `L̃ = L/σ`, the pair `(L̃(X), L̃(Y))` has law `bivariateGaussian ρ` when `(X, Y)` is
  -- drawn from the `n`-fold product of `bivariateGaussian ρ` (`bivariateGaussian_linearForm_map`).

  let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
  let L_normalized : (Fin n → ℝ) → ℝ := fun x => L x / σ

  let μn : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

  let projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let projSnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2



  let bivar_map : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun xy => (L_normalized (projFst xy), L_normalized (projSnd xy))

  have h_bivar_map_meas : Measurable bivar_map := by
    apply Measurable.prod
    · apply Measurable.div_const
      exact Finset.measurable_sum _ (fun i _ => measurable_const.mul ((measurable_pi_apply i).fst))
    · apply Measurable.div_const
      exact Finset.measurable_sum _ (fun i _ => measurable_const.mul ((measurable_pi_apply i).snd))

  have h_sum_sq_norm : ∑ i, (a i / σ)^2 = 1 := by
    have h_eq : ∑ i, (a i / σ)^2 = (∑ i, (a i)^2) / σ^2 := by
      simp only [div_pow]
      rw [← Finset.sum_div]
    rw [h_eq, Real.sq_sqrt (le_of_lt hσ_sq_pos)]
    exact div_self (ne_of_gt hσ_sq_pos)

  have h_pushforward : μn.map bivar_map = bivariateGaussian ρ := by
    have h_bivar_map :
        bivar_map =
          (fun xy : Fin n → ℝ × ℝ =>
            (∑ i, a i * (xy i).1 / σ, ∑ i, a i * (xy i).2 / σ)) := by
      funext xy
      ext <;>
        simp [bivar_map, L_normalized, L, projFst, projSnd, div_eq_mul_inv, Finset.sum_mul]
    simpa [h_bivar_map, μn, σ, σ_sq] using (bivariateGaussian_linearForm_map n a ρ hσ_sq_pos)

  -- crossingProb ρ H = μn(L(X) ≥ 0, L(Y) < 0) = (bivariateGaussian ρ)(Ici 0 ×ˢ Iio 0)
  --                = arccos ρ / (2π)

  have h_crossing_event : {xy : Fin n → ℝ × ℝ | projFst xy ∈ H ∧ projSnd xy ∉ H} =
      {xy : Fin n → ℝ × ℝ | L (projFst xy) ≥ 0 ∧ L (projSnd xy) < 0} := by
    ext xy
    simp only [Set.mem_ofPred_eq, hH_eq_nonneg, L]
    constructor
    · intro ⟨hin, hnot_in⟩
      exact ⟨hin, not_le.mp hnot_in⟩
    · intro ⟨hge, hlt⟩
      exact ⟨hge, not_le.mpr hlt⟩

  -- Dividing by `σ > 0` does not change signs
  have h_crossing_normalized : {xy : Fin n → ℝ × ℝ | L (projFst xy) ≥ 0 ∧ L (projSnd xy) < 0} =
      bivar_map ⁻¹' (Set.Ici 0 ×ˢ Set.Iio 0) := by
    ext xy
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Ici, Set.mem_Iio, bivar_map, L_normalized]
    constructor
    · intro ⟨hge, hlt⟩
      constructor
      · exact div_nonneg hge (le_of_lt hσ_pos)
      · exact div_neg_of_neg_of_pos hlt hσ_pos
    · intro ⟨hge_div, hlt_div⟩
      constructor
      · -- `L/σ ≥ 0` and `σ > 0` give `L ≥ 0`
        have h := div_nonneg_iff.mp hge_div
        cases h with
        | inl h => exact h.1
        | inr h => exact absurd hσ_pos (not_lt.mpr h.2)
      · -- `L/σ < 0` and `σ > 0` give `L < 0`
        exact neg_of_div_neg_left hlt_div (le_of_lt hσ_pos)

  have h_meas_crossing : MeasurableSet (Set.Ici (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
    MeasurableSet.prod measurableSet_Ici measurableSet_Iio

  rw [h_crossing_meas]
  simp only

  have h_eq_bivar : (μn.real {xy : Fin n → ℝ × ℝ | (fun i => (xy i).1) ∈ H ∧ (fun i => (xy i).2) ∉ H}) =
      (μn.map bivar_map).real (Set.Ici 0 ×ˢ Set.Iio 0) := by
    have h_set_eq : {xy : Fin n → ℝ × ℝ | (fun i => (xy i).1) ∈ H ∧ (fun i => (xy i).2) ∉ H} =
        bivar_map ⁻¹' (Set.Ici 0 ×ˢ Set.Iio 0) := by
      simp only [← h_crossing_event, ← h_crossing_normalized, projFst, projSnd]
    rw [h_set_eq]
    rw [MeasureTheory.map_measureReal_apply h_bivar_map_meas h_meas_crossing]

  rw [h_eq_bivar, h_pushforward]

  -- `Ici 0 ×ˢ Iio 0` and `Ioi 0 ×ˢ Iio 0` differ by the null set `{0} ×ˢ Iio 0`
  have h_orthant_eq : (bivariateGaussian ρ).real (Set.Ici 0 ×ˢ Set.Iio 0) =
      (bivariateGaussian ρ).real (Set.Ioi 0 ×ˢ Set.Iio 0) := by
    have h_diff : Set.Ici (0 : ℝ) ×ˢ Set.Iio (0 : ℝ) \ Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ) =
        {0} ×ˢ Set.Iio 0 := by
      ext ⟨x, y⟩
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ici, Set.mem_Iio, Set.mem_Ioi,
                 Set.mem_singleton_iff]
      constructor
      · intro ⟨⟨hx_ge, hy_lt⟩, h_not⟩
        push Not at h_not
        have hx_le : x ≤ 0 := le_of_not_gt (fun hx_pos => absurd (h_not hx_pos) (not_le.mpr hy_lt))
        exact ⟨le_antisymm hx_le hx_ge, hy_lt⟩
      · intro ⟨hx_eq, hy_lt⟩
        constructor
        · exact ⟨hx_eq.symm.le, hy_lt⟩
        · intro ⟨hx_pos, _⟩
          linarith
    have h_null : (bivariateGaussian ρ) ({0} ×ˢ Set.Iio 0) = 0 := by
      -- `{0} ×ˢ Iio 0` is Lebesgue-null and `bivariateGaussian ρ` has a density
      have hρ_abs : |ρ| < 1 := abs_lt.mpr hρ
      have h_wd := bivariateGaussian_withDensity ρ hρ_abs
      have h_ac : bivariateGaussian ρ ≪ MeasureTheory.volume.prod MeasureTheory.volume := by
        rw [h_wd]
        exact MeasureTheory.withDensity_absolutelyContinuous _ _
      have h_vol_zero : (MeasureTheory.volume (α := ℝ)).prod (MeasureTheory.volume (α := ℝ))
          ({0} ×ˢ Set.Iio 0) = 0 := by
        rw [MeasureTheory.Measure.prod_prod]
        simp only [Real.volume_singleton, zero_mul]
      exact h_ac h_vol_zero
    have h_subset : Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ) ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Iio (0 : ℝ) := by
      exact Set.prod_mono_left (Set.Ioi_subset_Ici_self)
    rw [MeasureTheory.Measure.real]
    rw [MeasureTheory.Measure.real]
    congr 1
    have h_meas_Ioi : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
      MeasurableSet.prod measurableSet_Ioi measurableSet_Iio
    have h_add := MeasureTheory.measure_sdiff h_subset h_meas_Ioi.nullMeasurableSet
        (measure_ne_top (bivariateGaussian ρ) _)
    rw [h_diff, h_null] at h_add
    have h_le : (bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Iio 0) ≤
        (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0) :=
      tsub_eq_zero_iff_le.mp h_add.symm
    have h_ge : (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0) ≤
        (bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Iio 0) :=
      MeasureTheory.measure_mono h_subset
    exact le_antisymm h_le h_ge

  rw [h_orthant_eq]

  have h_orthant := bivariate_gaussian_orthant_prob ρ hρ
  simp only at h_orthant
  rw [MeasureTheory.Measure.real]
  exact h_orthant

/-- **Halfspace crossing equality** (the equality case of the union bound in the proof of
Proposition 6.8 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*).

For a halfspace `H` of Gaussian measure `1/2`, `ρ ∈ (-1, 1)` and `k` with `k · arccos ρ ≤ π`,
the union bound is an equality: with `θ = cos(k · arccos ρ)`,
  crossingProb θ H = k · crossingProb ρ H.

For `k ≥ 1` and `k · arccos ρ < π`, `halfspace_crossing_formula` gives
`crossingProb θ H = arccos(θ)/(2π)` and `arccos θ = k · arccos ρ`. The cases `k = 0`
(`θ = 1`, both sides 0) and `k · arccos ρ = π` (`θ = -1`, where `Stab_{-1}(H) = 0` and both
sides are `1/2`) are treated separately. -/
lemma halfspace_crossing_equality
    (H : Set (Fin n → ℝ)) (hH : IsHalfspace H) (hμ : gaussianMeasure H = 1/2)
    (ρ : ℝ) (hρ : -1 < ρ ∧ ρ < 1) (k : ℕ) (hk : k * Real.arccos ρ ≤ Real.pi) :
    let θ := Real.cos (k * Real.arccos ρ)
    crossingProb θ H = k * crossingProb ρ H := by
  intro θ

  by_cases hk0 : k = 0
  · -- k = 0: θ = 1 and `crossingProb 1 H = 1/2 - γ(H) = 0`
    subst hk0
    have hθ_eq : θ = 1 := by
      show Real.cos (↑(0 : ℕ) * Real.arccos ρ) = 1
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
    rw [hθ_eq]
    simp only [Nat.cast_zero, zero_mul]
    unfold crossingProb
    have h_stab_one : gaussianNoiseStabilitySet H 1 = gaussianMeasure H := by
      unfold IsHalfspace IsHalfspace' at hH
      obtain ⟨a, b, hH_eq⟩ := hH
      have hH_meas : MeasurableSet H := by
        rw [hH_eq]
        have hlinear : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
          Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
        exact measurableSet_le (measurable_const (a := b)) hlinear
      exact gaussianNoiseStabilitySet_one H hH_meas
    rw [h_stab_one, hμ]
    ring

  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0

  have h_rho := halfspace_crossing_formula H hH hμ ρ hρ

  -- `0 < k · arccos ρ`
  have h_arccos_pos : 0 < Real.arccos ρ := Real.arccos_pos.mpr hρ.2
  have h_alpha_pos : 0 < k * Real.arccos ρ := by
    apply mul_pos
    · exact Nat.cast_pos.mpr hk_pos
    · exact h_arccos_pos
  have h_alpha_nonneg : 0 ≤ k * Real.arccos ρ := le_of_lt h_alpha_pos

  -- Boundary case `k · arccos ρ = π`: θ = -1, the right side is `π/(2π) = 1/2`, and
  -- `Stab_{-1}(H) = 0`, so the left side is `1/2` too.
  by_cases hkpi : k * Real.arccos ρ = Real.pi
  · -- k · arccos ρ = π
    have hθ_eq : θ = -1 := by
      show Real.cos (↑k * Real.arccos ρ) = -1
      rw [hkpi, Real.cos_pi]
    rw [hθ_eq, h_rho]
    have h_rhs : k * (Real.arccos ρ / (2 * Real.pi)) = 1/2 := by
      have h1 : (k : ℝ) * (Real.arccos ρ / (2 * Real.pi)) = (k * Real.arccos ρ) / (2 * Real.pi) := by
        ring
      rw [h1, hkpi]
      field_simp
    rw [h_rhs]
    unfold crossingProb
    have h_stab_neg_one : gaussianNoiseStabilitySet H (-1) = 0 := by
      -- `Stab_{-1}(H) = 0`: the halfspace is centered, `H = {x | L(x) ≥ 0}`; under
      -- `bivariateGaussian (-1)` we have `Y = -X`, so `X ∈ H ∧ Y ∈ H` forces `L(X) = 0`, and
      -- hyperplanes are Gaussian-null.
      have hH' := hH
      unfold IsHalfspace IsHalfspace' at hH'
      rcases hH' with ⟨a, b, hH_eq⟩
      have ha_ne_zero : a ≠ 0 := by
        intro ha_zero
        simp only [ha_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hH_eq
        by_cases hb : b ≤ 0
        ·
          have hH_univ : H = Set.univ := by
            ext x; simp [hH_eq, hb]
          rw [hH_univ] at hμ
          unfold gaussianMeasure gaussianMeasure' at hμ
          simp only [MeasureTheory.measure_univ, ENNReal.toReal_one] at hμ
          linarith
        ·
          push Not at hb
          have hH_empty : H = ∅ := by
            ext x; simp [hH_eq, hb]
          rw [hH_empty] at hμ
          unfold gaussianMeasure gaussianMeasure' at hμ
          simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero] at hμ
          linarith
      have hb_zero : b = 0 := by
        have hμ' : gaussianMeasure {x : Fin n → ℝ | ∑ i, a i * x i ≥ b} = 1/2 := by
          simpa [hH_eq] using hμ
        exact halfspace_threshold_zero_of_measure_half (n := n) a b ha_ne_zero hμ'
      have hH_eq0 : H = {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0} := by
        simp [hH_eq, hb_zero]
      have hH_meas : MeasurableSet H := by
        rw [hH_eq0]
        have hlinear : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
          Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
        exact measurableSet_le (measurable_const (a := (0 : ℝ))) hlinear
      let μn : Measure (Fin n → ℝ × ℝ) :=
        MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian (-1 : ℝ))
      let projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
      let projSnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
      have h_stab :
          gaussianNoiseStabilitySet H (-1) =
            μn.real {xy : Fin n → ℝ × ℝ | projFst xy ∈ H ∧ projSnd xy ∈ H} := by
        simpa [μn, projFst, projSnd] using
          (gaussianNoiseStabilitySet_eq_measureReal_both (n := n) H (-1) hH_meas)
      let antiDiag : Set (ℝ × ℝ) := {p | p.2 = -p.1}
      have h_antiDiag_meas : MeasurableSet antiDiag := by
        simpa [antiDiag] using measurableSet_eq_fun measurable_snd (measurable_fst.neg)
      have h_antiDiag_one : bivariateGaussian (-1 : ℝ) antiDiag = 1 := by
        have hmeas : Measurable (gaussianCoupling (-1 : ℝ)) := by
          exact (gaussianCoupling (-1 : ℝ)).measurable
        have h_pre : gaussianCoupling (-1 : ℝ) ⁻¹' antiDiag = Set.univ := by
          ext z
          rcases z with ⟨z₁, z₂⟩
          have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
          simp [antiDiag, gaussianCoupling_apply, h1]
        simp [bivariateGaussian, MeasureTheory.Measure.map_apply hmeas h_antiDiag_meas, h_pre]
      let D : Set (Fin n → ℝ × ℝ) := Set.univ.pi (fun _ : Fin n => antiDiag)
      have hD_meas : MeasurableSet D := by
        simpa [D] using MeasurableSet.univ_pi (fun _ => h_antiDiag_meas)
      have hD : μn D = 1 := by
        -- Expand `μn` and evaluate a product-measure on a `Set.pi` set.
        have :
            (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian (-1 : ℝ)))
                (Set.univ.pi (fun _ : Fin n => antiDiag)) = 1 := by
          rw [MeasureTheory.Measure.pi_pi]
          simp [h_antiDiag_one]
        simpa [μn, D] using this
      have hD_compl : μn Dᶜ = 0 := by
        have h_fin : μn D ≠ ⊤ := MeasureTheory.measure_ne_top _ _
        simpa [MeasureTheory.measure_univ, hD] using (MeasureTheory.measure_compl hD_meas h_fin)
      let hyperplane : Set (Fin n → ℝ) := {x | ∑ i, a i * x i = (0 : ℝ)}
      have h_hyperplane_gauss : gaussianMeasure hyperplane = 0 := by
        simpa [hyperplane] using hyperplane_gaussianMeasure_zero n a 0 ha_ne_zero
      let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
      let γn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
      have h_hyperplane_ennreal : γn hyperplane = 0 := by
        have ht : (γn hyperplane).toReal = 0 := by
          simpa [gaussianMeasure, gaussianMeasure', γn, γ, hyperplane] using h_hyperplane_gauss
        have hne : γn hyperplane ≠ ⊤ := MeasureTheory.measure_ne_top _ _
        rcases (ENNReal.toReal_eq_zero_iff (γn hyperplane)).1 ht with h0 | htop
        · exact h0
        · exact (hne htop).elim
      let hyperplane_preimage : Set (Fin n → ℝ × ℝ) := {xy | projFst xy ∈ hyperplane}
      have h_projFst : Measurable projFst := by
        simp only [projFst]
        exact Measurable.of_eval (fun i => (measurable_pi_apply i).fst)
      have h_hyperplane_meas : MeasurableSet hyperplane := by
        have hL : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
          Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
        have h_eq :
            hyperplane =
              (fun x : Fin n → ℝ => ∑ i, a i * x i) ⁻¹' ({0} : Set ℝ) := by
          ext x
          simp [hyperplane]
        rw [h_eq]
        exact (MeasurableSet.singleton (0 : ℝ)).preimage hL
      have h_fst_map : μn.map projFst = γn := by
        change (bivariateGaussianPi n (-1 : ℝ)).map (projFstPi (n := n)) = gaussianPi n
        exact bivariateGaussianPi_map_projFst (n := n) (ρ := (-1 : ℝ))
      have h_preimage_zero : μn hyperplane_preimage = 0 := by
        have : μn (projFst ⁻¹' hyperplane) = 0 := by
          rw [← MeasureTheory.Measure.map_apply h_projFst h_hyperplane_meas, h_fst_map, h_hyperplane_ennreal]
        change μn (projFst ⁻¹' hyperplane) = 0
        exact this
      let S : Set (Fin n → ℝ × ℝ) := {xy | projFst xy ∈ H ∧ projSnd xy ∈ H}
      have hS_subset : S ⊆ Dᶜ ∪ hyperplane_preimage := by
        intro xy hxy
        by_cases hDxy : xy ∈ D
        · right
          have hDcoord : ∀ i : Fin n, (xy i).2 = -(xy i).1 := by
            simpa [D, antiDiag] using hDxy
          have hSnd : projSnd xy = fun i => -(projFst xy i) := by
            funext i
            simpa [projFst, projSnd] using hDcoord i
          have hx : 0 ≤ ∑ i, a i * (projFst xy i) := by
            have : ∑ i, a i * (projFst xy i) ≥ 0 := by simpa [hH_eq0] using hxy.1
            simpa using this
          have hy : 0 ≤ ∑ i, a i * (projSnd xy i) := by
            have : ∑ i, a i * (projSnd xy i) ≥ 0 := by simpa [hH_eq0] using hxy.2
            simpa using this
          have hy' : ∑ i, a i * (projFst xy i) ≤ 0 := by
            have : ∑ i, a i * (projSnd xy i) = -∑ i, a i * (projFst xy i) := by
              simp [hSnd, mul_neg, Finset.sum_neg_distrib]
            linarith
          have h_eq : (∑ i, a i * (projFst xy i)) = 0 := by linarith
          simp [hyperplane_preimage, hyperplane, h_eq]
        · left
          exact hDxy
      have hS_zero : μn S = 0 := by
        have h_le : μn S ≤ μn (Dᶜ ∪ hyperplane_preimage) :=
          MeasureTheory.measure_mono hS_subset
        have h_le' : μn (Dᶜ ∪ hyperplane_preimage) ≤ μn Dᶜ + μn hyperplane_preimage :=
          MeasureTheory.measure_union_le _ _
        have : μn S ≤ 0 := by
          calc
            μn S ≤ μn (Dᶜ ∪ hyperplane_preimage) := h_le
            _ ≤ μn Dᶜ + μn hyperplane_preimage := h_le'
            _ = 0 := by simp [hD_compl, h_preimage_zero]
        exact le_antisymm this (zero_le)
      have : μn.real S = 0 := by simp [MeasureTheory.Measure.real, hS_zero]
      have hS_real : μn.real {xy : Fin n → ℝ × ℝ | projFst xy ∈ H ∧ projSnd xy ∈ H} = 0 := by
        simpa [S] using this
      exact h_stab.trans hS_real
    rw [h_stab_neg_one]
    ring

  -- Otherwise `k · arccos ρ < π`, so θ ∈ (-1, 1) and `arccos θ = k · arccos ρ`
  have h_alpha_lt_pi : k * Real.arccos ρ < Real.pi := lt_of_le_of_ne hk hkpi

  have hθ_bounds : -1 < θ ∧ θ < 1 := by
    constructor
    · -- θ = cos(k·arccos(ρ)) > -1 since k·arccos(ρ) < π
      have h_cos_mono := Real.cos_lt_cos_of_nonneg_of_le_pi h_alpha_nonneg (le_refl Real.pi) h_alpha_lt_pi
      rw [Real.cos_pi] at h_cos_mono
      exact h_cos_mono
    · -- θ = cos(k·arccos(ρ)) < 1 since k·arccos(ρ) > 0
      have h_cos_mono := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hk h_alpha_pos
      rw [Real.cos_zero] at h_cos_mono
      exact h_cos_mono

  have h_theta := halfspace_crossing_formula H hH hμ θ hθ_bounds

  have h_arccos_eq : Real.arccos θ = k * Real.arccos ρ := by
    have h_range : 0 ≤ k * Real.arccos ρ ∧ k * Real.arccos ρ ≤ Real.pi := ⟨h_alpha_nonneg, hk⟩
    exact Real.arccos_cos h_range.1 h_range.2

  rw [h_theta, h_arccos_eq, h_rho]
  ring

/-- **Correlation scaling of `J(1/2, 1/2; ·)`.** For `ρ ∈ (-1, 1)`, `k · arccos ρ ≤ π` and
`θ = cos(k · arccos ρ)`:
  1/2 - J(1/2, 1/2; θ) = k · (1/2 - J(1/2, 1/2; ρ)).

Proof: apply `halfspace_crossing_equality` and `halfspace_crossing_eq_borellJ` to the halfspace
`{x | x 0 ≥ 0}` in dimension 1. -/
lemma borellJ_correlation_scaling
    (ρ : ℝ) (hρ : -1 < ρ ∧ ρ < 1) (k : ℕ) (hk : k * Real.arccos ρ ≤ Real.pi) :
    let θ := Real.cos (k * Real.arccos ρ)
    (1:ℝ)/2 - borellJ (1/2) (1/2) θ = k * ((1:ℝ)/2 - borellJ (1/2) (1/2) ρ) := by
  intro θ
  let n : ℕ := 1
  let H : Set (Fin n → ℝ) := {x | x 0 ≥ 0}

  have hH : IsHalfspace H := by
    unfold IsHalfspace IsHalfspace'
    use fun _ => 1, 0
    ext x
    simp [H, ge_iff_le]

  -- `{x | x 0 ≥ 0}` has measure 1/2 by symmetry of the standard Gaussian
  have hμ : gaussianMeasure H = 1/2 := by
    unfold gaussianMeasure gaussianMeasure'
    have h_eq : H = (fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Ici 0 := by
      ext x
      rfl
    rw [h_eq]
    let γ := ProbabilityTheory.gaussianReal 0 1
    let γn := MeasureTheory.Measure.pi (fun _ : Fin 1 => γ)
    have : ∀ i : Fin 1, IsProbabilityMeasure γ := fun _ =>
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
    have h_map : γn.map (fun x : Fin 1 → ℝ => x 0) = γ := by
      simp only [γn, γ]
      rw [MeasureTheory.Measure.pi_map_eval]
      simp only [Finset.prod_eq_one (fun j _ => MeasureTheory.measure_univ), one_smul]
    have hπ : γn ((fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Ici 0) = γ (Set.Ici 0) := by
      rw [← MeasureTheory.Measure.map_apply (measurable_pi_apply 0) measurableSet_Ici, h_map]
    have h_noatoms : MeasureTheory.NullSingletonClass γ :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
    have h_ae : Set.Ici (0 : ℝ) =ᵐ[γ] Set.Ioi (0 : ℝ) := MeasureTheory.Ioi_ae_eq_Ici.symm
    have h_half : γ (Set.Ici 0) = ENNReal.ofReal (1/2) := by
        rw [MeasureTheory.measure_congr h_ae]
        have h_cdf : stdNormalCDF 0 = 1/2 := stdNormalCDF_zero
        have h_real := stdNormalCDF_Ioi (0 : ℝ)
        have h_finite : γ (Set.Ioi 0) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
        rw [← ENNReal.ofReal_toReal h_finite]
        congr 1
        change γ.real (Set.Ioi 0) = (1 : ℝ) / 2
        rw [stdNormalCDF_Ioi, h_cdf]
        ring
    show (MeasureTheory.Measure.pi (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1)
        ((fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Ici 0)).toReal = 1/2
    calc
      (MeasureTheory.Measure.pi (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1)
          ((fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Ici 0)).toReal
          = (γn ((fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Ici 0)).toReal := rfl
      _ = (γ (Set.Ici 0)).toReal := by rw [hπ]
      _ = (ENNReal.ofReal (1/2)).toReal := by rw [h_half]
      _ = 1/2 := by simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2)]

  have h_cross := halfspace_crossing_equality H hH hμ ρ hρ k hk

  have h_ρ := halfspace_crossing_eq_borellJ H hH hμ ρ
  have h_θ := halfspace_crossing_eq_borellJ H hH hμ θ

  simp only [θ] at h_cross h_θ
  rw [← h_θ, ← h_ρ]
  exact h_cross

/--
**Sub-additivity reduction** (Proposition 6.8 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*).

Let `A` be measurable of Gaussian measure `1/2`, `ρ ∈ (-1, 1)`, and `k · arccos ρ ≤ π`. If the
noise-stability deficit of `A` at `ρ` is at most `δ`, then at `θ = cos(k arccos ρ)` it is at
most `k δ`:
  J(1/2, 1/2; ρ) - Stab_ρ(A) ≤ δ  →  J(1/2, 1/2; θ) - Stab_θ(A) ≤ k δ.

Proof outline:

1. Path construction. For independent standard Gaussians $Z_1, Z_2$, the path
   $Z(\gamma) = Z_1 \cos\gamma + Z_2 \sin\gamma$ has $Z((j+1)\gamma)$ and $Z(j\gamma)$ with
   correlation $\cos\gamma$.

2. Union bound (`crossing_union_bound`). With $\gamma = \arccos(\rho)$ and
   $\theta = \cos(k\gamma)$:
   $$\Pr_\theta(X \in A, Y \notin A) \le \sum_{j=0}^{k-1} \Pr_\rho(X \in A, Y \notin A) = k \cdot \Pr_\rho(X \in A, Y \notin A)$$

3. Halfspace equality (`halfspace_crossing_equality`, `borellJ_correlation_scaling`). The
   inequality is an equality for halfspaces of measure 1/2, because
   $\Pr_\rho(X \in H, Y \notin H) = \frac{1}{2\pi}\arccos(\rho)$ for such halfspaces; hence
   $1/2 - J(1/2,1/2;\theta) = k (1/2 - J(1/2,1/2;\rho))$.

4. Deficit transfer (`crossing_deficit_eq`). The deficit equals the excess crossing probability
   over a halfspace, so the hypothesis reads `crossingProb ρ A ≤ δ + (1/2 - J(1/2, 1/2; ρ))`;
   combine with 2 and 3.

The statement assumes `k · arccos ρ ≤ π`. The paper states the proposition for every
`k ∈ ℕ`, but its proof uses `arccos θ = k · arccos ρ`, which holds only under this bound.
-/
theorem stability_subadditivity
    (A : Set (Fin n → ℝ))
    (ρ : ℝ) (k : ℕ)
    (δ : ℝ)
    (hρ : -1 ≤ ρ ∧ ρ ≤ 1)
    (hρ_strict : -1 < ρ ∧ ρ < 1)
    (hk : k * Real.arccos ρ ≤ Real.pi)
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure A = 1/2)
    (h_deficit : borellJ (1/2) (1/2) ρ - gaussianNoiseStabilitySet A ρ ≤ δ) :
    let θ := Real.cos (k * Real.arccos ρ)
    borellJ (1/2) (1/2) θ - gaussianNoiseStabilitySet A θ ≤ k * δ := by
    intro θ

    -- The crossing-deficit identity, the union bound and the scaling of `J(1/2, 1/2; ·)`
    have h_crossing_deficit := crossing_deficit_eq A ρ

    have h_union_bound := crossing_union_bound A ρ k hρ hA hμ

    have h_J_relation := borellJ_correlation_scaling ρ hρ_strict k hk

    have h_key : crossingProb θ A - ((1:ℝ)/2 - borellJ (1/2) (1/2) θ) ≤ k * δ := by
      calc crossingProb θ A - ((1:ℝ)/2 - borellJ (1/2) (1/2) θ)
          ≤ k * crossingProb ρ A - ((1:ℝ)/2 - borellJ (1/2) (1/2) θ) := by
            linarith [h_union_bound]
        _ = k * crossingProb ρ A - k * ((1:ℝ)/2 - borellJ (1/2) (1/2) ρ) := by
            rw [h_J_relation]
        _ = k * (crossingProb ρ A - ((1:ℝ)/2 - borellJ (1/2) (1/2) ρ)) := by ring
        _ = k * (borellJ (1/2) (1/2) ρ - gaussianNoiseStabilitySet A ρ) := by
            rw [← h_crossing_deficit]
        _ ≤ k * δ := by
            apply mul_le_mul_of_nonneg_left h_deficit
            exact Nat.cast_nonneg k

    unfold crossingProb at h_key
    linarith



end Gaussian
