import Invariance.FKMW.CubeGaussian.Main
import Invariance.FKMW.CubeGaussian.Lindeberg.RhsBound
import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Polynomial.OperatorSurjective

import Mathlib.MeasureTheory.Integral.Pi
open Finset

/-!
# Cube-to-Gaussian comparison via the Lindeberg telescope

The cube-to-Gaussian step of the invariance principle of Filmus–Kindler–Mossel–Wimmer. This file
identifies the endpoints of the Lindeberg telescope on the common space `CubeGaussian.μ`
(standardized Bernoulli coordinates `stdBool` and standard Gaussians) with the expectations

* `cubeMeanP n p (ψ ∘ harmonicExtensionBool f)` and
* `gaussianMeanP n p (ψ ∘ harmonicExtension f)`,

and so bounds their difference by the sum of the per-coordinate Lindeberg replacement errors.

`harmonicExtension` is invariant under shifts along the all-ones vector,
`harmonicExtension f (x + c) = harmonicExtension f x`. This removes the mean `p` of the
coordinates, so one can work with standardized coordinates.

## Main results

* `cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped`: the difference of the two
  expectations is at most the sum over coordinates of the worst-stage Lindeberg error.
* `cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_rawStepSup_and_polySplitB_sup`: the
  same difference bounded through the third moments `polySplitBThirdMomentSup`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

/-! Measurability of `Boolean.MultilinearPoly.eval` is
`Invariance.FKMW.MultilinearPoly.measurable_eval`. -/

namespace CubeGaussian
open Boolean Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-! ### Pushforward of the common space to the cube -/
set_option linter.unusedVariables false
lemma μCoord_map_fst (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (μCoord p).map (fun c : Coord => c.1) = CubeMeasure.bernoulliBool p := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p) hp0 hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  -- Mapping a product measure by `fst` yields `(ν univ) • μ`; the Gaussian mass is 1.
  have hmass : (ProbabilityTheory.gaussianReal 0 1) (Set.univ : Set ℝ) = 1 := by
    simp
  simp [μCoord, hmass]

omit [DecidableEq (Fin n)] in
lemma μ_map_projBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (μ (n := n) p).map (projBool n) = CubeMeasure.cubeBool n p := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p) hp0 hp1
  have : IsProbabilityMeasure (μCoord p) := μCoord_isProbabilityMeasure (p := p) hp0 hp1
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p) i) := fun _ => inferInstance
  -- `Measure.pi_map_pi` coordinatewise with `fst`.
  have hmeas : ∀ i : Fin n, AEMeasurable (fun c : Coord => c.1) (μCoord p) := by
    intro i
    exact measurable_fst.aemeasurable
  have hpi :
      (Measure.pi (fun _ : Fin n => μCoord p)).map (fun ω i => (ω i).1) =
        Measure.pi (fun _ : Fin n => (μCoord p).map (fun c : Coord => c.1)) := by
    simpa using
      (Measure.pi_map_pi (μ := fun _ : Fin n => μCoord p)
        (f := fun _ : Fin n => fun c : Coord => c.1) hmeas)
  have hcoord : (μCoord p).map (fun c : Coord => c.1) = CubeMeasure.bernoulliBool p :=
    μCoord_map_fst (p := p) hp0 hp1
  -- `simp [projBool]` only rewrites *applied* occurrences (the equation lemma carries
  -- both binders), so we feed simp the unapplied (η-expanded) form explicitly.
  have hprojBool : projBool n = fun (ω : Ω n) (i : Fin n) => (ω i).1 := rfl
  simpa [μ, hprojBool, CubeMeasure.cubeBool, hcoord] using hpi

omit [DecidableEq (Fin n)] in
lemma integral_comp_projBool_eq_cubeMeanP
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : (Fin n → Bool) → ℝ) :
    (∫ ω, g (projBool n ω) ∂(μ (n := n) p)) = cubeMeanP n p g := by
  classical
  have hφ : AEMeasurable (projBool n) (μ (n := n) p) := by
    refine AEMeasurable.of_eval (μ := μ (n := n) p) (f := projBool n) ?_
    intro i
    exact (measurable_fst.comp (measurable_pi_apply i)).aemeasurable
  have hg : AEStronglyMeasurable g ((μ (n := n) p).map (projBool n)) :=
    (measurable_of_finite g).aestronglyMeasurable
  have hint :=
    (MeasureTheory.integral_map (μ := μ (n := n) p) (φ := projBool n) hφ hg).symm
  -- Rewrite the mapped measure as `cubeBool` and then use `integral_eq_cubeMeanP`.
  have hmap := μ_map_projBool (n := n) (p := p) hp0 hp1
  calc
    (∫ ω, g (projBool n ω) ∂(μ (n := n) p)) =
        ∫ y : (Fin n → Bool), g y ∂(Measure.map (projBool n) (μ (n := n) p)) := hint
    _ = ∫ y : (Fin n → Bool), g y ∂(CubeMeasure.cubeBool n p) := by simp [hmap]
    _ = cubeMeanP n p g := (CubeMeasure.integral_eq_cubeMeanP (n := n) (p := p) hp0 hp1 g)

/-! ### Removing the mean shift inside `gaussianMeanP` for harmonic extensions -/
omit [DecidableEq (Fin n)] in
lemma gaussianMeanP_harmonicExtension_comp_eq_gaussianMean_scaled
    (f : Slice n r → ℝ) (p : ℝ) (ψ : ℝ → ℝ) :
    gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) =
      Gaussian.gaussianMean n (fun z =>
        ψ (harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i))) := by
  classical
  unfold gaussianMeanP
  have hshift :
      (fun z : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i))) =
        fun z : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i)) := by
    funext z
    have h :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := f)
        (x := fun i => Real.sqrt (p * (1 - p)) * z i) (c := p)
    have h' :
        harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
      simpa [add_comm, add_left_comm, add_assoc] using h
    simp [h']
  simp [hshift]

/-! ### The cube-to-Gaussian inequality with the Lindeberg right-hand side -/

/-- Cube-to-Gaussian comparison for a test function `ψ` of class `C³` with `|ψ'''| ≤ M` and bounded
`ψ`, `ψ'`, `ψ''`: `|E_cube ψ(f) - E_gauss ψ(f)|` is at most the sum over coordinates `k` of the
worst-stage Lindeberg error `(M/6) ∫ |polySplitB … k|^3 (|Z_k|^3 + |Z'_k|^3)`, where `Z` and `Z'` are
the hybrid inputs before and after replacing coordinate `k`. -/
theorem cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    -- Boundedness hypotheses (used to discharge integrability side-conditions internally).
    (A0 A1 A2 : ℝ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ A0)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (M / 6) *
                ∫ ω,
                    (|Lindeberg.polySplitB
                        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                    ∂(μΩ (n := n) p))
            k := by
  classical
  -- Normalize `DecidableEq` to avoid definitional-equality issues in `Finset.insert`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hp0' : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := le_of_lt hp1
  -- Apply the telescoping bound on the common space to the scaled polynomial.
  have htelescope :=
    (abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup_singleSwap (n := n)
      (poly := MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
      (p0 := p) (hp0 := hp0) (hp1 := hp1) (hψ := hψ) (M := M) (hM := hM)
      (A0 := A0) (A1 := A1) (A2 := A2)
      (hψ_bdd := hψ_bdd) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd))
  -- Rewrite the endpoints of the telescope as the cube/Gaussian means.
  -- 1) empty set: all standardized Bernoulli coordinates (via `projBool`, then `cubeMeanP`).
  have hempty :
      (∫ ω, ψ
          ((MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ∂(μΩ (n := n) p)) =
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
    -- `replaceOn ∅ = X`.
    have hx :
        (fun ω : Ω n =>
            ψ ((MultilinearPoly.scaleByCard σ
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
              (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω))) =
          fun ω : Ω n =>
            ψ ((MultilinearPoly.scaleByCard σ
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
              (fun i => X n p i ω)) := by
      funext ω
      simp [LindebergTelescope.replaceOn]
    -- Move to the cube by projecting `ω ↦ ω.1`.
    have hproj :
        (∫ ω, ψ ((MultilinearPoly.scaleByCard σ
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
              (fun i => X n p i ω)) ∂(μΩ (n := n) p)) =
          cubeMeanP n p (fun x =>
            ψ ((MultilinearPoly.scaleByCard σ
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
                (fun i => stdBool p (x i)))) := by
      have :=
        (integral_comp_projBool_eq_cubeMeanP (n := n) (p := p) hp0' hp1'
          (g := fun x : Fin n → Bool =>
            ψ ((MultilinearPoly.scaleByCard σ
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
                (fun i => stdBool p (x i)))))
      -- `projBool` just extracts the Bernoulli bits, so `X n p i ω = stdBool p ((projBool n ω) i)`.
      simpa [μΩ, projBool, X] using this
    -- Convert `poly.eval (stdBool)` back to `harmonicExtensionBool` using shift invariance.
    have hq_eval :
        ∀ x : Fin n → Bool,
          ((MultilinearPoly.scaleByCard σ
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
              (fun i => stdBool p (x i))) =
            harmonicExtensionBool (n := n) (r := r) f x := by
      intro x
      have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
        fun k x t => (harmonicExtension_spec f).multilinear k x t
      have hq :
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
              (fun i => σ * stdBool p (x i)) =
            harmonicExtension (n := n) (r := r) f (fun i => σ * stdBool p (x i)) := by
        simpa using
          (toMultilinearPoly_eval_eq_of_multilinear (n := n)
            (F := fun x : Fin n → ℝ => harmonicExtension (n := n) (r := r) f x) hf_multi
            (x := fun i => σ * stdBool p (x i)))
      have hscale :
          (MultilinearPoly.scaleByCard σ
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
                (fun i => stdBool p (x i)) =
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
                (fun i => σ * stdBool p (x i)) := by
        simpa using (MultilinearPoly.eval_scaleByCard (n := n) (c := σ)
          (p := toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
          (x := fun i => stdBool p (x i)))
      -- `stdBool` encodes `(bit - p)/σ`, so `σ*stdBool = (bit - p)`.
      have hσstd :
          (fun i => σ * stdBool p (x i)) =
            fun i => ((if x i then (1 : ℝ) else 0) - p) := by
        funext i
        have hσ : σ ≠ 0 := by
          have hσpos : 0 < σ := by
            have : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
            simpa [σ] using (Real.sqrt_pos.2 this)
          exact ne_of_gt hσpos
        -- Expand `stdBool` and cancel the `σ` via `σ * σ⁻¹ = 1`.
        -- (We avoid `simp` lemmas which prefer the `(σ * t) / σ` form.)
        have :
            σ * (((if x i then (1 : ℝ) else 0) - p) / σ) =
              ((if x i then (1 : ℝ) else 0) - p) := by
          simp [div_eq_mul_inv, hσ, mul_left_comm, mul_comm]
        simpa [stdBool, σ] using this
      -- Shift invariance of the harmonic extension.
      have hshift :=
        MultilinearPoly.harmonicExtension_shift_invariant (f := f)
          (x := fun i => ((if x i then (1 : ℝ) else 0) - p)) (c := p)
      have hhe :
          harmonicExtension (n := n) (r := r) f (fun i => ((if x i then (1 : ℝ) else 0) - p)) =
            harmonicExtensionBool (n := n) (r := r) f x := by
        -- Shift invariance gives `harmonicExtension (bit) = harmonicExtension (bit - p)`.
        have hshift' :
            harmonicExtension (n := n) (r := r) f (fun i => ((if x i then (1 : ℝ) else 0) - p)) =
              harmonicExtension (n := n) (r := r) f (fun i => ((if x i then (1 : ℝ) else 0) - p) + p) := by
          simpa [add_comm, add_left_comm, add_assoc] using hshift.symm
        have hbit :
            (fun i => ((if x i then (1 : ℝ) else 0) - p) + p) =
              fun i => (if x i then (1 : ℝ) else 0) := by
          funext i
          by_cases hx : x i <;> simp [hx, sub_eq_add_neg, add_comm]
        -- `boolToReal` likewise needs its unapplied form spelled out for `simp`.
        have hbtr : boolToReal x = fun i => if x i then (1 : ℝ) else 0 := rfl
        simpa [harmonicExtensionBool, hbit, hbtr] using hshift'
      calc
        (MultilinearPoly.scaleByCard σ
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
              (fun i => stdBool p (x i))
            =
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
                (fun i => σ * stdBool p (x i)) := hscale
        _ = harmonicExtension (n := n) (r := r) f (fun i => σ * stdBool p (x i)) := hq
        _ = harmonicExtension (n := n) (r := r) f (fun i => ((if x i then (1 : ℝ) else 0) - p)) := by
              simp [hσstd]
        _ = harmonicExtensionBool (n := n) (r := r) f x := hhe
    rw [hx]
    have : cubeMeanP n p (fun x => ψ
        ((MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
          fun i => stdBool p (x i))) =
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
      refine congrArg (cubeMeanP n p) ?_
      funext x
      simp [hq_eval x]
    simpa [this] using hproj
  -- 2) univ set: all Gaussian coordinates, identified with `gaussianMeanP` via shift invariance.
  have huniv :
      (∫ ω, ψ
          ((MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) Finset.univ i ω)) ∂(μΩ (n := n) p)) =
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) := by
    -- `replaceOn univ = Y`.
    have hy :
        (fun ω : Ω n =>
            ψ ((MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
              (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) Finset.univ i ω))) =
          fun ω : Ω n =>
            ψ ((MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
              (fun i => Y n i ω)) := by
      funext ω
      simp [LindebergTelescope.replaceOn]
    -- Map to Gaussian product space.
    have hmeas : Measurable (fun z : Fin n → ℝ =>
        ψ ((MultilinearPoly.scaleByCard σ
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval z)) := by
      classical
      have hψmeas : Measurable ψ := hψ.continuous.measurable
      exact hψmeas.comp
        (MultilinearPoly.measurable_eval
          (p := (MultilinearPoly.scaleByCard σ
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))))
    have hgauss :
        (∫ ω, ψ ((MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
            (fun i => Y n i ω)) ∂(μΩ (n := n) p)) =
          Gaussian.gaussianMean n (fun z =>
            ψ ((MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval z)) := by
      -- `Y n i ω = (projGauss n ω) i`.
      have : (fun ω : Ω n =>
          ψ ((MultilinearPoly.scaleByCard σ
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
              (fun i => Y n i ω))) =
          fun ω : Ω n =>
            (fun z : Fin n → ℝ =>
              ψ ((MultilinearPoly.scaleByCard σ
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval z)) (projGauss n ω) := by
        funext ω
        rfl
      simpa [μΩ, this] using
        (integral_comp_projGauss_eq_gaussianMean (n := n) (p := p) (hp0 := hp0') (hp1 := hp1')
          (F := fun z : Fin n → ℝ =>
            ψ ((MultilinearPoly.scaleByCard σ
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval z))
          hmeas)
    -- Convert this Gaussian mean to `gaussianMeanP` of `ψ ∘ harmonicExtension` using `eval = harmonicExtension`.
    have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
      fun k x t => (harmonicExtension_spec f).multilinear k x t
    have hq_eval : ∀ z : Fin n → ℝ,
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval z =
          harmonicExtension (n := n) (r := r) f z := by
      intro z
      simpa using
        (toMultilinearPoly_eval_eq_of_multilinear (n := n)
          (F := fun x : Fin n → ℝ => harmonicExtension (n := n) (r := r) f x) hf_multi (x := z))
    have hscale_eval : ∀ z : Fin n → ℝ,
        (MultilinearPoly.scaleByCard σ
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval z =
          harmonicExtension (n := n) (r := r) f (fun i => σ * z i) := by
      intro z
      -- `scaleByCard` moves inside `eval` as coordinate scaling.
      simp [MultilinearPoly.eval_scaleByCard, hq_eval]
    have hgaussP :
        Gaussian.gaussianMean n (fun z =>
          ψ ((MultilinearPoly.scaleByCard σ
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval z)) =
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) := by
      have :=
        (gaussianMeanP_harmonicExtension_comp_eq_gaussianMean_scaled (n := n) (r := r) (f := f) (p := p) ψ).symm
      simpa [hscale_eval] using this
    rw [hy]
    simpa [hgaussP] using hgauss
  -- The telescope is an `abs` of (univ - empty); flip it to (empty - univ) and rewrite.
  have htelescope' :
      |∫ ω, ψ
            ((MultilinearPoly.scaleByCard σ
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω) ∂(μΩ (n := n) p) -
          ∫ ω, ψ
            ((MultilinearPoly.scaleByCard σ
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p) (Y n) Finset.univ i ω) ∂(μΩ (n := n) p)| ≤
        ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
              (fun s k =>
                (M / 6) *
                  ∫ ω,
                      (|Lindeberg.polySplitB
                          (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                          (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                        ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                          (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                      ∂(μΩ (n := n) p))
              k := by
    simpa [abs_sub_comm] using htelescope
  -- `simp [LindebergTelescope.replaceOn]` turns the endpoints into the explicit `X`/`Y` forms,
  -- so we restate `hempty`/`huniv` in those forms.
  have hemptyX :
      (∫ ω, ψ
          ((MultilinearPoly.scaleByCard σ
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval fun i =>
            X n p i ω) ∂(μΩ (n := n) p)) =
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
    simpa [LindebergTelescope.replaceOn] using hempty
  have hunivY :
      (∫ ω, ψ
          ((MultilinearPoly.scaleByCard σ
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval fun i =>
            Y n i ω) ∂(μΩ (n := n) p)) =
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) := by
    simpa [LindebergTelescope.replaceOn] using huniv
  simpa [LindebergTelescope.replaceOn, hemptyX, hunivY] using htelescope'

/-- If the Lindeberg bound of `cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped`
holds and every stage's third moment `∫ |polySplitB … k|^3` is at most `B k`, then the cube and
Gaussian expectations differ by at most `∑_k (M/6) · B k · (1/√(p(1-p)) + 3)`. -/
theorem cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_rawStepSup_and_polySplitB_bound
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {ψ : ℝ → ℝ} (M : ℝ) (hM_nonneg : 0 ≤ M)
    (hraw :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
        ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
              (fun s k =>
                (M / 6) *
                  ∫ ω,
                      (|Lindeberg.polySplitB
                          (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                          (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                        ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                          (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                      ∂(μΩ (n := n) p))
              k)
    (B : Fin n → ℝ)
    (hB :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤ B k)
    (hB_nonneg : ∀ k : Fin n, 0 ≤ B k) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ ∑ k : Fin n, (M / 6) * B k * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hm6_nonneg : 0 ≤ M / 6 := by nlinarith
  have hconst_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p))) + 3 := by
    have hsqrt_pos : 0 < Real.sqrt (p * (1 - p)) := by
      apply Real.sqrt_pos.2
      exact mul_pos hp0 (sub_pos.mpr hp1)
    have hinv_pos : 0 < 1 / Real.sqrt (p * (1 - p)) := one_div_pos.mpr hsqrt_pos
    linarith
  have hterm :
      ∀ k : Fin n,
        LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (M / 6) *
                ∫ ω,
                    (|Lindeberg.polySplitB
                        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                    ∂(μΩ (n := n) p))
            k
          ≤ (M / 6) * B k * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
    intro k
    classical
    unfold LindebergTelescope.stepSup
    refine (Finset.sup'_le_iff
      (s := Finset.univ.powerset) (H := by simp)
      (f := fun s : Finset (Fin n) => if k ∈ s then 0 else
        (M / 6) *
          ∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
            ∂(μΩ (n := n) p))
      (a := (M / 6) * B k * ((1 / Real.sqrt (p * (1 - p))) + 3))).2 ?_
    intro s
    by_cases hk : k ∈ s
    · have hk_rhs_nonneg : 0 ≤ (M / 6) * B k * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
        exact mul_nonneg (mul_nonneg hm6_nonneg (hB_nonneg k)) hconst_nonneg
      have hk_rhs_nonneg' : 0 ≤ (M / 6) * B k * ((Real.sqrt (p * (1 - p)))⁻¹ + 3) := by
        simpa [one_div] using hk_rhs_nonneg
      simp [hk, hk_rhs_nonneg']
    · have hC : (∫ ω,
          (|Lindeberg.polySplitB
              (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
              (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p))
        ≤ B k := hB s k hk
      have hcoord :=
        integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_of_polySplitB_bound
          (n := n) (p0 := p) (s := s) (k := k)
          (hp0 := hp0) (hp1 := hp1)
          (poly := MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
          hk hC
      have hscaled :
          (M / 6) *
            (∫ ω,
              (|Lindeberg.polySplitB
                  (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                    (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                  (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ (3 : ℕ))
                  + (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
              ∂(μΩ (n := n) p))
          ≤ (M / 6) * (B k * ((1 / Real.sqrt (p * (1 - p))) + 3)) := by
        exact mul_le_mul_of_nonneg_left hcoord hm6_nonneg
      simpa [hk, mul_assoc, mul_left_comm, mul_comm] using hscaled
  calc
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (M / 6) *
                ∫ ω,
                    (|Lindeberg.polySplitB
                        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                    ∂(μΩ (n := n) p))
            k := hraw
    _ ≤ ∑ k : Fin n, (M / 6) * B k * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          exact hterm k

/-- The maximum, over hybrid stages `s` with `k ∉ s`, of the third absolute moment
`∫ |polySplitB … k|^3` on the common space: a stage-uniform bound for coordinate `k`. -/
noncomputable def polySplitBThirdMomentSup (f : Slice n r → ℝ) (p : ℝ) (k : Fin n) : ℝ :=
  Finset.sup'
    ((Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)))
    (by
      refine ⟨∅, ?_⟩
      simp)
    (fun s =>
      ∫ ω,
        (|Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
        ∂(μΩ (n := n) p))

lemma le_polySplitBThirdMomentSup
    (f : Slice n r → ℝ) (p : ℝ) (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    (∫ ω,
        (|Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
        ∂(μΩ (n := n) p))
      ≤ polySplitBThirdMomentSup (n := n) (r := r) f p k := by
  classical
  unfold polySplitBThirdMomentSup
  refine Finset.le_sup' (s := (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)))
    (f := fun s =>
      ∫ ω,
        (|Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
        ∂(μΩ (n := n) p)) ?_
  simp [hk]

lemma polySplitBThirdMomentSup_nonneg (f : Slice n r → ℝ) (p : ℝ) (k : Fin n) :
    0 ≤ polySplitBThirdMomentSup (n := n) (r := r) f p k := by
  classical
  unfold polySplitBThirdMomentSup
  have hs0 :
      ∅ ∈ (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)) := by
    simp
  have hs_nonneg :
      0 ≤
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (∅ : Finset (Fin n)) i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p)) := by
    refine integral_nonneg ?_
    intro ω
    exact pow_nonneg (abs_nonneg _) _
  have hle :
      (∫ ω,
          (|Lindeberg.polySplitB
              (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
              (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (∅ : Finset (Fin n)) i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p))
      ≤
        Finset.sup'
          (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s))
          (by
            refine ⟨∅, ?_⟩
            simp)
          (fun s =>
            ∫ ω,
              (|Lindeberg.polySplitB
                  (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                    (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                  (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
              ∂(μΩ (n := n) p)) := by
    exact Finset.le_sup' (f := fun s =>
      ∫ ω,
        (|Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
        ∂(μΩ (n := n) p)) hs0
  exact le_trans hs_nonneg hle

/-- The bound of
`cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_rawStepSup_and_polySplitB_bound` with
`B = polySplitBThirdMomentSup f p`. -/
theorem cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_rawStepSup_and_polySplitB_sup
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {ψ : ℝ → ℝ} (M : ℝ) (hM_nonneg : 0 ≤ M)
    (hraw :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
        ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
              (fun s k =>
                (M / 6) *
                  ∫ ω,
                      (|Lindeberg.polySplitB
                          (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                          (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                        ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                          (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                      ∂(μΩ (n := n) p))
              k) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ ∑ k : Fin n,
          (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) := by
  classical
  exact
    cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_rawStepSup_and_polySplitB_bound
      (n := n) (r := r) (f := f) (p := p) (hp0 := hp0) (hp1 := hp1)
      (ψ := ψ) (M := M) (hM_nonneg := hM_nonneg) (hraw := hraw)
      (B := polySplitBThirdMomentSup (n := n) (r := r) f p)
      (hB := by
        intro s k hk
        exact le_polySplitBThirdMomentSup (n := n) (r := r) (f := f) (p := p) s k hk)
      (hB_nonneg := by
        intro k
        exact polySplitBThirdMomentSup_nonneg (n := n) (r := r) (f := f) (p := p) k)

end CubeGaussian

end

end Invariance.FKMW
