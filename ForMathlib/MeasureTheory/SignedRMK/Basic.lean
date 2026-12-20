import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import ForMathlib.MeasureTheory.SignedRMK.CcDenseInC0
import ForMathlib.MeasureTheory.SignedRMK.C0Lattice
import ForMathlib.MeasureTheory.SignedRMK.PositiveFunctional
import ForMathlib.MeasureTheory.SignedRMK.OrderDualJordan

/-!
# Signed Riesz–Markov–Kakutani on `C₀`

Mathlib provides RMK for *positive* linear maps `C_c(X, ℝ) →ₚ[ℝ] ℝ` (see
`Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real`). This file proves a representation
theorem for general bounded linear functionals, by signed measures (differences of finite regular
measures). It is used for functions of bounded variation (BV) on Gaussian space.

For a non-compact locally compact space, the correct Banach space whose dual corresponds to
countably additive regular Borel measures is `C₀(X, ℝ)` (continuous functions vanishing at
infinity), not `C_b(X, ℝ)`.

The positive-functional representation extends the compactly supported RMK result to `C₀`.
The signed representation applies it to the two positive functionals supplied by
the functional Jordan decomposition (`SignedRMK.exists_pos_sub_pos_clm_of_clm'`).
-/

open scoped ZeroAtInfty CompactlySupported

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedRMK

variable {X : Type*} [TopologicalSpace X]

/-!
## Preliminary lemmas: positive functionals and the positive RMK theorem on `C_c`

Mathlib’s `RealRMK` theorem represents *positive* linear functionals on `C_c(X, ℝ)` as regular
measures.

The signed RMK theorem on `C₀(X, ℝ)` is proved in three steps:
1. restrict a bounded functional `Λ : C₀(X,ℝ) →L ℝ` to `C_c(X,ℝ)`;
2. build positive parts (Jordan/Hahn on functionals);
3. apply `RealRMK` to each positive part and glue back.

This section provides the "restriction + positive RMK" lemmas.
-/

-- `IsPositiveCLM` and its basic lemmas are in
-- `ForMathlib.MeasureTheory.SignedRMK.PositiveFunctional`.

/-- The linear map `C_c(X,ℝ) →ₗ[ℝ] C₀(X,ℝ)` given by the canonical coercion. -/
def ccToC0Linear : C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ) where
  toFun f := (ZeroAtInftyContinuousMap.ofClass f)
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp

@[simp] lemma ccToC0Linear_apply (f : C_c(X, ℝ)) :
    ccToC0Linear (X := X) f = (ZeroAtInftyContinuousMap.ofClass f) := rfl

/-- Restrict a bounded linear functional `C₀(X,ℝ) →L ℝ` to `C_c(X,ℝ)` via the coercion
`C_c(X,ℝ) → C₀(X,ℝ)`. -/
def restrictToCc (Λ : C₀(X, ℝ) →L[ℝ] ℝ) : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
  Λ.toLinearMap.comp (ccToC0Linear (X := X))

@[simp] lemma restrictToCc_apply (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (f : C_c(X, ℝ)) :
    restrictToCc (X := X) Λ f = Λ (ZeroAtInftyContinuousMap.ofClass f) := rfl

lemma IsPositiveCLM.restrictToCc_nonneg {Λ : C₀(X, ℝ) →L[ℝ] ℝ} (hΛ : IsPositiveCLM (X := X) Λ)
    (f : C_c(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ restrictToCc (X := X) Λ f := by
  exact hΛ (ZeroAtInftyContinuousMap.ofClass f) hf

/-- If `Λ : C₀(X,ℝ) →L ℝ` is positive, then its restriction to `C_c(X,ℝ)` is a positive linear map,
so it admits a Riesz measure representation on `C_c`. -/
noncomputable def restrictToCcPositive (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (hΛ : IsPositiveCLM (X := X) Λ) :
    C_c(X, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk (restrictToCc (X := X) Λ) (by
    intro f g hfg
    exact IsPositiveCLM.apply_le_apply_of_le (X := X) hΛ (f := (ZeroAtInftyContinuousMap.ofClass f)) (g := (ZeroAtInftyContinuousMap.ofClass g))
      (by intro x; exact hfg x))

@[simp] lemma restrictToCcPositive_apply (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (hΛ : IsPositiveCLM (X := X) Λ)
    (f : C_c(X, ℝ)) :
    restrictToCcPositive (X := X) Λ hΛ f = Λ (ZeroAtInftyContinuousMap.ofClass f) := by
  rfl

/-- **Positive RMK step (via `C_c`)**: if `Λ : C₀(X,ℝ) →L ℝ` is positive, then there exists a
regular measure `μ` such that on `C_c(X,ℝ)`,
`Λ f = ∫ f dμ`. -/
theorem exists_regular_measure_of_positive_clm
  [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (hΛ : IsPositiveCLM (X := X) Λ) :
    ∃ μ : Measure X,
      μ.Regular ∧
        (∀ f : C_c(X, ℝ), Λ (ZeroAtInftyContinuousMap.ofClass f) = ∫ x, f x ∂μ) := by
  classical
  let Λcc : C_c(X, ℝ) →ₚ[ℝ] ℝ := restrictToCcPositive (X := X) Λ hΛ
  refine ⟨RealRMK.rieszMeasure Λcc, by infer_instance, ?_⟩
  intro f
  simp [Λcc]

/-- Uniqueness: if a regular measure `μ` represents a positive functional `Λ` on `C_c`, then it
equals the Riesz measure of the restricted positive functional. -/
theorem rieszMeasure_eq_of_eq_integral_of_positive_clm
    [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (hΛ : IsPositiveCLM (X := X) Λ)
    (μ : Measure X) [μ.Regular]
    (hμ : ∀ f : C_c(X, ℝ), Λ (ZeroAtInftyContinuousMap.ofClass f) = ∫ x, f x ∂μ) :
    RealRMK.rieszMeasure (restrictToCcPositive (X := X) Λ hΛ) = μ := by
  classical
  let Λcc : C_c(X, ℝ) →ₚ[ℝ] ℝ := restrictToCcPositive (X := X) Λ hΛ
  apply (MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported
    (μ := RealRMK.rieszMeasure Λcc) (ν := μ)) ?_
  intro f
  have hR : (∫ x, f x ∂RealRMK.rieszMeasure Λcc) = Λcc f :=
    RealRMK.integral_rieszMeasure (Λ := Λcc) f
  simp only [RealRMK.integral_rieszMeasure, restrictToCcPositive_apply, hμ f, Λcc]

/-!
## Positive `C₀` RMK: upgrading the `C_c` measure to a finite measure on all of `C₀`

Using the density of `C_c` in `C₀`, we can extend the `RealRMK` representation from `C_c` to `C₀`,
once we know that the representing measure is finite.
-/

section PositiveC0

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

open scoped ZeroAtInfty CompactlySupported

open _root_.MeasureTheory

/-- The integral functional `f ↦ ∫ f dμ` on `C₀(X, ℝ)` for a finite measure `μ`, a bounded linear
map of norm at most `μ.real univ`. -/
noncomputable def c0IntegralCLM (μ : Measure X) [IsFiniteMeasure μ] :
    C₀(X, ℝ) →L[ℝ] ℝ :=
  (LinearMap.mkContinuous
      { toFun := fun f => ∫ x, f x ∂μ
        map_add' := by
          intro f g
          simpa [Pi.add_apply] using
            (integral_add (f := fun x => f x) (g := fun x => g x) (by
              -- integrability for bounded continuous functions
              change Integrable (f.toBCF : X → ℝ) μ
              exact BoundedContinuousFunction.integrable (μ := μ) f.toBCF)
              (by
                change Integrable (g.toBCF : X → ℝ) μ
                exact BoundedContinuousFunction.integrable (μ := μ) g.toBCF))
        map_smul' := by
          intro c f
          simpa [Pi.smul_apply, smul_eq_mul] using (integral_smul c (fun x => f x)) }
      (μ.real Set.univ)
      (by
        intro f
        -- bound by `μ.real univ * ‖f‖` via the bounded-continuous-function inequality
        have h :=
          (BoundedContinuousFunction.norm_integral_le_mul_norm (μ := μ) (f := f.toBCF))
        simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using h))

omit [T2Space X] [LocallyCompactSpace X] in
@[simp] lemma c0IntegralCLM_apply (μ : Measure X) [IsFiniteMeasure μ] (f : C₀(X, ℝ)) :
    c0IntegralCLM (X := X) μ f = ∫ x, f x ∂μ := rfl

omit [T2Space X] [LocallyCompactSpace X] in
lemma c0IntegralCLM_apply_cc (μ : Measure X) [IsFiniteMeasure μ] (f : C_c(X, ℝ)) :
    c0IntegralCLM (X := X) μ (ZeroAtInftyContinuousMap.ofClass f) = ∫ x, f x ∂μ := rfl

/-- For a finite **regular** measure `μ`, the operator norm of the integral functional on `C₀(X,ℝ)`
is exactly `μ.real univ`.

This lossless estimate relates operator norms of `C₀`-functionals to total variation bounds of
representing measures. -/
theorem opNorm_c0IntegralCLM_eq_measureReal_univ
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    ‖c0IntegralCLM (X := X) μ‖ = μ.real Set.univ := by
  classical
  set Λ : C₀(X, ℝ) →L[ℝ] ℝ := c0IntegralCLM (X := X) μ
  refine ContinuousLinearMap.opNorm_eq_of_bounds (φ := Λ) (M := μ.real Set.univ) (by positivity) ?_
    ?_
  · intro f
    -- upper bound: standard estimate for integrals of bounded functions
    have h :=
      (BoundedContinuousFunction.norm_integral_le_mul_norm (μ := μ) (f := f.toBCF))
    simpa [Λ, c0IntegralCLM_apply, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using h
  · intro N hN0 hN
    -- it suffices to show `μ univ ≤ ofReal N`, then take `toReal`
    have hμuniv_le : μ Set.univ ≤ ENNReal.ofReal N := by
      -- inner regularity: `μ univ = sup_{K compact} μ K`
      have huniv :
          μ Set.univ = ⨆ (K : Set X) (_ : K ⊆ Set.univ) (_ : IsCompact K), μ K := by
        simpa using
          (MeasureTheory.Measure.InnerRegularWRT.measure_eq_iSup
            (MeasureTheory.Measure.Regular.innerRegular (μ := μ)) (U := Set.univ) isOpen_univ)
      -- show `μ K ≤ ofReal N` for every compact `K`
      have hKle :
          (⨆ (K : Set X) (_ : K ⊆ Set.univ) (_ : IsCompact K), μ K) ≤ ENNReal.ofReal N := by
        refine iSup₂_le ?_
        intro K hKsub
        refine iSup_le ?_
        intro hK
        -- Choose a bump `φ` with `φ = 1` on `K` and `0 ≤ φ ≤ 1`.
        rcases SignedRMK.exists_bump_one_of_isCompact (X := X) K hK with ⟨φ, hφK, hφIcc⟩
        have hφnonneg : ∀ x, 0 ≤ (ContinuousMap.ofClass φ) x := fun x => (hφIcc x).1
        have hφnorm : ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ ≤ 1 := by
          have : ‖(ZeroAtInftyContinuousMap.ofClass φ).toBCF‖ ≤ 1 := by
            refine (BoundedContinuousFunction.norm_le (f := (ZeroAtInftyContinuousMap.ofClass φ).toBCF) (by positivity)).2 ?_
            intro x
            have hx := hφIcc x
            have hpos : 0 ≤ (ContinuousMap.ofClass φ) x := hx.1
            have hle : (ContinuousMap.ofClass φ) x ≤ 1 := hx.2
            have habs : |(ContinuousMap.ofClass φ) x| ≤ 1 := by
              refine abs_le.2 ?_
              constructor <;> linarith
            simpa [Real.norm_eq_abs] using habs
          simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using this
        -- Compare `μ.real K` to `∫ φ dμ` via monotonicity of the integral.
        have hμK_le_int : μ.real K ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ := by
          -- `μ.real K = ∫ 1_K dμ`
          have hμK :
              μ.real K = ∫ x, K.indicator (1 : X → ℝ) x ∂μ :=
            (integral_indicator_one (μ := μ) hK.measurableSet).symm
          -- `1_K ≤ φ` pointwise because `φ = 1` on `K` and `0 ≤ φ` everywhere
          have hle : ∀ x, K.indicator (1 : X → ℝ) x ≤ (ContinuousMap.ofClass φ) x := by
            intro x
            by_cases hx : x ∈ K
            · simp only [hx, Set.indicator_of_mem, Pi.one_apply, hφK x hx, le_refl]
            · have : 0 ≤ (ContinuousMap.ofClass φ) x := hφnonneg x
              simpa [Set.indicator, hx] using this
          have hint :
              (∫ x, K.indicator (1 : X → ℝ) x ∂μ) ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ := by
            refine integral_mono ?_ ?_ hle
            · -- integrability of the indicator of a compact set
              exact (continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet
            · exact φ.integrable
          simpa [hμK] using hint
        have hΛφ : ‖∫ x, (ZeroAtInftyContinuousMap.ofClass φ) x ∂μ‖ ≤ N * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ := by
          simpa [Λ] using hN (ZeroAtInftyContinuousMap.ofClass φ)
        have hΛφ' : (∫ x, (ZeroAtInftyContinuousMap.ofClass φ) x ∂μ) ≤ N := by
          -- positivity of the integrand implies `∫ φ ≥ 0`, so we can drop `‖·‖` and use `‖φ‖ ≤ 1`
          have hposInt : 0 ≤ ∫ x, (ZeroAtInftyContinuousMap.ofClass φ) x ∂μ := by
            have hpos : 0 ≤ᵐ[μ] fun x => (ZeroAtInftyContinuousMap.ofClass φ) x := by
              refine Filter.Eventually.of_forall ?_
              intro x
              simpa using hφnonneg x
            simpa using integral_nonneg_of_ae hpos
          have habs : |∫ x, (ZeroAtInftyContinuousMap.ofClass φ) x ∂μ| ≤ N * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ := by
            simpa [Real.norm_eq_abs] using hΛφ
          have hA : (∫ x, (ZeroAtInftyContinuousMap.ofClass φ) x ∂μ) ≤ N * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ := by
            have := (abs_le.mp habs).2
            simpa [abs_of_nonneg hposInt] using this
          have hB : N * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ ≤ N := by
            have : N * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ ≤ N * (1 : ℝ) :=
              mul_le_mul_of_nonneg_left hφnorm hN0
            simpa using this
          exact le_trans hA hB
        have hμK_le : μ.real K ≤ N := by
          have hsame : (∫ x, (ContinuousMap.ofClass φ) x ∂μ) = ∫ x, (ZeroAtInftyContinuousMap.ofClass φ) x ∂μ := rfl
          have : μ.real K ≤ ∫ x, (ZeroAtInftyContinuousMap.ofClass φ) x ∂μ := by simpa [hsame] using hμK_le_int
          exact le_trans this hΛφ'
        have hμK_neTop : μ K ≠ ⊤ := by
          have : μ K < ⊤ := (measure_lt_top μ K)
          exact ne_of_lt this
        exact (ENNReal.le_ofReal_iff_toReal_le (a := μ K) (ha := hμK_neTop) (hb := hN0)).2 (by
          simpa [Measure.real, measureReal_def] using hμK_le)
      simpa [huniv] using hKle
    have hμuniv_neTop : μ Set.univ ≠ ⊤ := by
      have : μ Set.univ < ⊤ := (measure_lt_top μ Set.univ)
      exact ne_of_lt this
    have : ENNReal.toReal (μ Set.univ) ≤ ENNReal.toReal (ENNReal.ofReal N) := by
      exact ENNReal.toReal_mono (by simp) hμuniv_le
    simpa [Measure.real, ENNReal.toReal_ofReal hN0] using this

theorem isFiniteMeasure_rieszMeasure_of_positive_clm
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (hΛ : IsPositiveCLM (X := X) Λ) :
    IsFiniteMeasure (RealRMK.rieszMeasure (restrictToCcPositive (X := X) Λ hΛ)) := by
  classical
  let Λcc : C_c(X, ℝ) →ₚ[ℝ] ℝ := restrictToCcPositive (X := X) Λ hΛ
  let μ : Measure X := RealRMK.rieszMeasure Λcc
  -- bound `μ K` uniformly over compact `K` using `rieszMeasure_le_of_eq_one` + `‖Λ‖`.
  have hKbound : ∀ K : Set X, IsCompact K → μ K ≤ ENNReal.ofReal ‖Λ‖ := by
    intro K hK
    -- choose a bump `φ` with `φ = 1` on `K` and `0 ≤ φ ≤ 1`
    rcases SignedRMK.exists_bump_one_of_isCompact (X := X) K hK with ⟨φ, hφK, hφIcc⟩
    have hφnonneg : ∀ x, 0 ≤ φ x := fun x => (hφIcc x).1
    have hμK : μ K ≤ ENNReal.ofReal (Λcc φ) := by
      simpa [μ, Λcc] using (RealRMK.rieszMeasure_le_of_eq_one (Λ := Λcc) hφnonneg hK hφK)
    have hΛφ : Λcc φ ≤ ‖Λ‖ := by
      have hnorm : ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ ≤ 1 := by
        have h0 : (0 : ℝ) ≤ (1 : ℝ) := by positivity
        have : ‖(ZeroAtInftyContinuousMap.ofClass φ).toBCF‖ ≤ 1 := by
          refine (BoundedContinuousFunction.norm_le (f := (ZeroAtInftyContinuousMap.ofClass φ).toBCF) h0).2 ?_
          intro x
          have hx := hφIcc x
          have hpos : 0 ≤ (φ : C_c(X, ℝ)) x := hx.1
          have hle : (φ : C_c(X, ℝ)) x ≤ 1 := hx.2
          have habs : |(φ : C_c(X, ℝ)) x| ≤ 1 := by
            simpa [abs_of_nonneg hpos] using hle
          simpa [Real.norm_eq_abs] using habs
        simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using this
      have habs : |Λ (ZeroAtInftyContinuousMap.ofClass φ)| ≤ ‖Λ‖ * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ := by
        simpa [Real.norm_eq_abs] using (ContinuousLinearMap.le_opNorm Λ (ZeroAtInftyContinuousMap.ofClass φ))
      -- positivity gives nonneg, so drop abs and use `‖φ‖ ≤ 1`
      have hposΛ : 0 ≤ Λ (ZeroAtInftyContinuousMap.ofClass φ) := hΛ (ZeroAtInftyContinuousMap.ofClass φ) hφnonneg
      have : Λ (ZeroAtInftyContinuousMap.ofClass φ) ≤ ‖Λ‖ := by
        have hA : Λ (ZeroAtInftyContinuousMap.ofClass φ) ≤ ‖Λ‖ * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ := by
          have := (abs_le.mp habs).2
          simpa [abs_of_nonneg hposΛ] using this
        have hB : ‖Λ‖ * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ ≤ ‖Λ‖ := by
          have : ‖Λ‖ * ‖(ZeroAtInftyContinuousMap.ofClass φ)‖ ≤ ‖Λ‖ * (1 : ℝ) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
          simpa using this
        exact le_trans hA hB
      simpa [Λcc, restrictToCcPositive_apply] using this
    exact le_trans hμK (by
      exact ENNReal.ofReal_le_ofReal hΛφ)
  -- use inner regularity of `μ` on `univ` (open)
  have hμreg : μ.Regular := by infer_instance
  have huniv :
      μ Set.univ = ⨆ (K : Set X) (_ : K ⊆ Set.univ) (_ : IsCompact K), μ K := by
    simpa using
      (MeasureTheory.Measure.InnerRegularWRT.measure_eq_iSup
        (MeasureTheory.Measure.Regular.innerRegular (μ := μ)) (U := Set.univ) isOpen_univ)
  have hsup : (⨆ (K : Set X) (_ : K ⊆ Set.univ) (_ : IsCompact K), μ K) ≤ ENNReal.ofReal ‖Λ‖ := by
    refine iSup₂_le ?_
    intro K hKsub
    refine iSup_le ?_
    intro hK
    exact (hKbound K hK)
  refine ⟨?_⟩
  have : μ Set.univ ≤ ENNReal.ofReal ‖Λ‖ := by simpa [huniv] using le_trans (le_of_eq huniv) hsup
  exact lt_of_le_of_lt this ENNReal.ofReal_lt_top

theorem exists_finite_regular_measure_of_positive_clm
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (hΛ : IsPositiveCLM (X := X) Λ) :
    ∃ μ : Measure X,
      IsFiniteMeasure μ ∧ μ.Regular ∧ (∀ f : C₀(X, ℝ), Λ f = ∫ x, f x ∂μ) := by
  classical
  let Λcc : C_c(X, ℝ) →ₚ[ℝ] ℝ := restrictToCcPositive (X := X) Λ hΛ
  let μ : Measure X := RealRMK.rieszMeasure Λcc
  have : IsFiniteMeasure μ := isFiniteMeasure_rieszMeasure_of_positive_clm (X := X) Λ hΛ
  have hμreg : μ.Regular := by infer_instance
  refine ⟨μ, inferInstance, hμreg, ?_⟩
  intro f
  -- `|Λ f - ∫ f dμ| < ε` for every `ε > 0`, so the difference is `0`
  have habs : ∀ ε : ℝ, 0 < ε → |Λ f - ∫ x, f x ∂μ| < ε := by
    intro ε hε
    set C : ℝ := ‖Λ‖ + μ.real Set.univ + 1
    have hCpos : 0 < C := by
      have : (0 : ℝ) < 1 := by norm_num
      have : 0 ≤ ‖Λ‖ + μ.real Set.univ := by positivity
      linarith
    have hε' : 0 < ε / C := div_pos hε hCpos
    rcases SignedRMK.exists_cc_norm_sub_lt (X := X) f hε' with ⟨g, hg⟩
    have hΛg : Λ (ZeroAtInftyContinuousMap.ofClass g) = ∫ x, g x ∂μ := by
      simp only [RealRMK.integral_rieszMeasure, restrictToCcPositive_apply, μ, Λcc]
    have h1 : |Λ f - ∫ x, f x ∂μ| ≤ C * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ := by
      have hfint : Integrable (fun x => f x) μ := by
        change Integrable (f.toBCF : X → ℝ) μ
        exact BoundedContinuousFunction.integrable (μ := μ) f.toBCF
      have hgint : Integrable (fun x => (ZeroAtInftyContinuousMap.ofClass g) x) μ := by
        change Integrable ((ZeroAtInftyContinuousMap.ofClass g).toBCF : X → ℝ) μ
        exact BoundedContinuousFunction.integrable (μ := μ) (ZeroAtInftyContinuousMap.ofClass g).toBCF
      have hdiff : Λ f - ∫ x, f x ∂μ =
          (Λ (f - (ZeroAtInftyContinuousMap.ofClass g)) - ∫ x, (f - (ZeroAtInftyContinuousMap.ofClass g)) x ∂μ) := by
        set g0 : C₀(X, ℝ) := (ZeroAtInftyContinuousMap.ofClass g)
        have h1 : Λ (f - g0) - ∫ x, (f - g0) x ∂μ =
            (Λ f - Λ g0) - (∫ x, f x ∂μ - ∫ x, g0 x ∂μ) := by
          have hLin : Λ (f - g0) = Λ f - Λ g0 := by simp [map_sub]
          have hInt : (∫ x, f x - g0 x ∂μ) = (∫ x, f x ∂μ) - (∫ x, g0 x ∂μ) :=
            integral_sub hfint hgint
          simp [hLin, hInt]
        have h2 : (Λ f - Λ g0) - (∫ x, f x ∂μ - ∫ x, g0 x ∂μ) =
            Λ f - ∫ x, f x ∂μ + (∫ x, g0 x ∂μ - Λ g0) := by
          ring
        have h3 : (∫ x, g0 x ∂μ - Λ g0) = 0 := by
          have : Λ g0 = ∫ x, g0 x ∂μ := by simpa [g0] using hΛg
          linarith
        have : Λ (f - g0) - ∫ x, (f - g0) x ∂μ = Λ f - ∫ x, f x ∂μ := by
          calc
            Λ (f - g0) - ∫ x, (f - g0) x ∂μ
                = (Λ f - Λ g0) - (∫ x, f x ∂μ - ∫ x, g0 x ∂μ) := h1
            _ = Λ f - ∫ x, f x ∂μ + (∫ x, g0 x ∂μ - Λ g0) := h2
            _ = Λ f - ∫ x, f x ∂μ := by simp [h3]
        simpa [g0] using this.symm
      have hΛdiff : ‖Λ (f - (ZeroAtInftyContinuousMap.ofClass g))‖ ≤ ‖Λ‖ * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ :=
        by simpa using (ContinuousLinearMap.le_opNorm Λ (f - (ZeroAtInftyContinuousMap.ofClass g)))
      have hIdiff :
          ‖∫ x, (f - (ZeroAtInftyContinuousMap.ofClass g)) x ∂μ‖ ≤ μ.real Set.univ * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ := by
        have h :=
          (BoundedContinuousFunction.norm_integral_le_mul_norm (μ := μ)
            (f := (f - (ZeroAtInftyContinuousMap.ofClass g)).toBCF))
        simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using h
      have hsum :
          ‖Λ (f - (ZeroAtInftyContinuousMap.ofClass g)) - ∫ x, (f - (ZeroAtInftyContinuousMap.ofClass g)) x ∂μ‖ ≤
            (‖Λ‖ + μ.real Set.univ) * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ := by
        calc
          ‖Λ (f - (ZeroAtInftyContinuousMap.ofClass g)) - ∫ x, (f - (ZeroAtInftyContinuousMap.ofClass g)) x ∂μ‖
              ≤ ‖Λ (f - (ZeroAtInftyContinuousMap.ofClass g))‖ + ‖∫ x, (f - (ZeroAtInftyContinuousMap.ofClass g)) x ∂μ‖ := norm_sub_le _ _
          _ ≤ ‖Λ‖ * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ + μ.real Set.univ * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ :=
            add_le_add hΛdiff hIdiff
          _ = (‖Λ‖ + μ.real Set.univ) * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ := by ring
      have hC :
          (‖Λ‖ + μ.real Set.univ) * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ ≤ C * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ := by
        have : (‖Λ‖ + μ.real Set.univ) ≤ C := by
          simp [C, le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by positivity)]
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have : ‖Λ f - ∫ x, f x ∂μ‖ ≤ C * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ := by
        simpa [hdiff] using le_trans hsum hC
      simpa [Real.norm_eq_abs] using this
    have h2 : C * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ < ε := by
      have hnorm : ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ < ε / C := by simpa using hg
      have : C * ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ < C * (ε / C) := by nlinarith [hnorm, hCpos]
      simpa [mul_div_cancel₀ ε (ne_of_gt hCpos)] using this
    exact lt_of_le_of_lt h1 h2
  have hzero : |Λ f - ∫ x, f x ∂μ| = 0 := by
    by_contra hne
    have hpos : 0 < |Λ f - ∫ x, f x ∂μ| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have := habs (|Λ f - ∫ x, f x ∂μ| / 2) (half_pos hpos)
    have hnot : ¬ |Λ f - ∫ x, f x ∂μ| < |Λ f - ∫ x, f x ∂μ| / 2 :=
      not_lt_of_ge (by nlinarith [le_of_lt hpos])
    exact hnot this
  have : Λ f - ∫ x, f x ∂μ = 0 := by
    simpa using (abs_eq_zero.mp hzero)
  linarith

end PositiveC0

/-!
## Signed RMK: reduce to the positive case

The functional-analytic step is to decompose an arbitrary bounded linear functional on
`C₀(X,ℝ)` as a difference of two **positive** bounded linear functionals. The positive `C₀` RMK
theorem above then gives finite regular measures for each part, and the two are glued.
-/

section SignedC0

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

open scoped ZeroAtInfty CompactlySupported

open _root_.MeasureTheory

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X] in
/-- **Jordan decomposition for functionals on `C₀`.**

This exposes `SignedRMK.exists_pos_sub_pos_clm_of_clm'` for signed RMK:
any bounded linear functional on `C₀(X,ℝ)` can be written as a difference of two positive bounded
linear functionals. -/
theorem exists_pos_sub_pos_clm_of_clm (Λ : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ ΛPlus ΛMinus : C₀(X, ℝ) →L[ℝ] ℝ,
      IsPositiveCLM (X := X) ΛPlus ∧
      IsPositiveCLM (X := X) ΛMinus ∧
      Λ = ΛPlus - ΛMinus := by
  simpa using SignedRMK.exists_pos_sub_pos_clm_of_clm' (X := X) Λ

/-- **Signed RMK (`C₀` form)**: a bounded linear functional on `C₀(X, ℝ)` is represented by a
difference of two regular finite measures.

It is applied to test functionals for functions of bounded variation, after identifying the
test-function space with a subspace of `C₀(X, ℝ)`.
-/
theorem exists_measure_sub_measure_of_clm
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ (μPlus μMinus : Measure X),
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧ Measure.Regular μPlus ∧ Measure.Regular μMinus ∧
      (∀ f : C₀(X, ℝ), Λ f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) := by
  classical
  obtain ⟨ΛPlus, ΛMinus, hPlus, hMinus, hΛ⟩ := exists_pos_sub_pos_clm_of_clm (X := X) Λ
  obtain ⟨μPlus, hμPlusFin, hμPlusReg, hμPlus⟩ :=
    exists_finite_regular_measure_of_positive_clm (X := X) ΛPlus hPlus
  obtain ⟨μMinus, hμMinusFin, hμMinusReg, hμMinus⟩ :=
    exists_finite_regular_measure_of_positive_clm (X := X) ΛMinus hMinus
  refine ⟨μPlus, μMinus, hμPlusFin, hμMinusFin, hμPlusReg, hμMinusReg, ?_⟩
  intro f
  -- expand `Λ = ΛPlus - ΛMinus` and substitute the integral representations
  have : Λ f = (ΛPlus f) - (ΛMinus f) := by
    simp only [hΛ, sub_apply]
  simp [this, hμPlus f, hμMinus f]

end SignedC0

/-!
## Signed RMK: the signed-measure form

The main output form is a difference of regular finite measures, which avoids reasoning about the
Jordan decomposition of an arbitrary signed measure.
-/

/-- A signed measure is *regular* in this sense if it is the difference `μPlus - μMinus` of two
regular finite measures. -/
def IsRegularSignedMeasure
 [MeasurableSpace X]
 (s : SignedMeasure X) : Prop :=
  ∃ (μPlus μMinus : Measure X),
    ∃ (hPlus : IsFiniteMeasure μPlus) (hMinus : IsFiniteMeasure μMinus),
      Measure.Regular μPlus ∧ Measure.Regular μMinus ∧
        s =
          (by
            classical
            letI : IsFiniteMeasure μPlus := hPlus
            letI : IsFiniteMeasure μMinus := hMinus
            exact μPlus.toSignedMeasure - μMinus.toSignedMeasure)

lemma IsRegularSignedMeasure.exists
 [MeasurableSpace X] [BorelSpace X]
  (s : SignedMeasure X) (hs : IsRegularSignedMeasure (X := X) s) :
    ∃ (μPlus μMinus : Measure X),
      ∃ (hPlus : IsFiniteMeasure μPlus) (hMinus : IsFiniteMeasure μMinus),
        Measure.Regular μPlus ∧ Measure.Regular μMinus ∧
          s =
            (by
              classical
              letI : IsFiniteMeasure μPlus := hPlus
              letI : IsFiniteMeasure μMinus := hMinus
              exact μPlus.toSignedMeasure - μMinus.toSignedMeasure) := hs

omit [TopologicalSpace X] in
/-- Every signed measure is the difference `μPlus - μMinus` of two finite measures (its Jordan
parts). -/
theorem exists_measure_sub_measure_of_signedMeasure
    [MeasurableSpace X]
    (s : SignedMeasure X) :
    ∃ (μPlus μMinus : Measure X) (hPlus : IsFiniteMeasure μPlus) (hMinus : IsFiniteMeasure μMinus),
      s =
        (by
          classical
          letI : IsFiniteMeasure μPlus := hPlus
          letI : IsFiniteMeasure μMinus := hMinus
          exact μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
  classical
  refine ⟨s.toJordanDecomposition.posPart, s.toJordanDecomposition.negPart, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  -- `s = pos - neg` is built into the Jordan decomposition API.
  simpa [JordanDecomposition.toSignedMeasure] using
    (MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition s).symm

/-- Signed RMK with the output also packaged as a signed measure `s = μPlus - μMinus`; the measure
form `exists_measure_sub_measure_of_clm` already contains the representation. -/
theorem exists_regular_signedMeasure_of_clm
    [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ (s : SignedMeasure X) (μPlus μMinus : Measure X),
      ∃ (hPlus : IsFiniteMeasure μPlus) (hMinus : IsFiniteMeasure μMinus),
        Measure.Regular μPlus ∧ Measure.Regular μMinus ∧
        s =
          (by
            classical
            letI : IsFiniteMeasure μPlus := hPlus
            letI : IsFiniteMeasure μMinus := hMinus
            exact μPlus.toSignedMeasure - μMinus.toSignedMeasure) ∧
        (∀ f : C₀(X, ℝ), Λ f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) := by
  classical
  obtain ⟨μPlus, μMinus, hμPlusFin, hμMinusFin, hμPlusReg, hμMinusReg, hΛ⟩ :=
    exists_measure_sub_measure_of_clm (X := X) Λ
  -- define the signed measure as a difference of the two regular finite measures
  refine ⟨(by
      classical
      letI : IsFiniteMeasure μPlus := hμPlusFin
      letI : IsFiniteMeasure μMinus := hμMinusFin
      exact μPlus.toSignedMeasure - μMinus.toSignedMeasure),
    μPlus, μMinus, hμPlusFin, hμMinusFin, hμPlusReg, hμMinusReg, ?_⟩
  constructor
  · rfl
  · intro f
    simp only [hΛ f]

/-- **Signed RMK (`C₀` form)**, with the instance hypotheses on `X` stated explicitly: a bounded
linear functional on `C₀(X, ℝ)` is represented by a difference of two regular finite measures.
-/
theorem exists_measure_sub_measure_of_clm_via_signedMeasure
    [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ (μPlus μMinus : Measure X),
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧ Measure.Regular μPlus ∧ Measure.Regular μMinus ∧
      (∀ f : C₀(X, ℝ), Λ f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) := by
  simpa using SignedRMK.exists_measure_sub_measure_of_clm (X := X) Λ

end SignedRMK

end

end ForMathlib
