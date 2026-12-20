import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Measure.Real
import ForMathlib.MeasureTheory.SignedRMK.Basic
import ForMathlib.MeasureTheory.RegularBumpApprox
import Mathlib.Topology.UrysohnsLemma

/-!
# Norm of the `C₀` functional associated to a signed measure

This file relates the operator norm of a functional `C₀(X,ℝ) →L[ℝ] ℝ` to the total-variation
mass of a representing signed measure, as needed for functions of bounded variation on Gaussian
space (finite perimeter, Gauss–Green, coarea).

Assuming regularity of both Jordan parts, the file proves the dual characterization
of total variation:

`‖f ↦ ∫ f ds‖ = (s.totalVariation).real univ`.

`opNorm_c0SignedIntegralCLM_eq_totalVariation_real_univ_of_regular` combines the
upper and lower inequalities to give this norm identity.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

open scoped ZeroAtInfty

/-!
## The `C₀` integral functional associated to a signed measure
-/

/-- The functional `f ↦ ∫ f ds` on `C₀(X, ℝ)` for a signed measure `s`, defined through the
Jordan decomposition as `∫ f d s⁺ - ∫ f d s⁻`, so no separate integral against a signed measure
is needed. -/
noncomputable def c0SignedIntegralCLM (s : MeasureTheory.SignedMeasure X) :
    C₀(X, ℝ) →L[ℝ] ℝ :=
  (SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.posPart) -
    (SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.negPart)

set_option linter.unusedSectionVars false
@[simp] lemma c0SignedIntegralCLM_apply (s : MeasureTheory.SignedMeasure X) (f : C₀(X, ℝ)) :
    c0SignedIntegralCLM (X := X) s f =
      (∫ x, f x ∂s.toJordanDecomposition.posPart) -
        (∫ x, f x ∂s.toJordanDecomposition.negPart) := by
  simp only [c0SignedIntegralCLM, sub_apply, SignedRMK.c0IntegralCLM_apply]

/-!
## Norm = total variation mass
-/

/-- The upper bound `‖f ↦ ∫ f ds‖ ≤ |s|(X)`, assuming regularity of the Jordan parts. -/
theorem opNorm_c0SignedIntegralCLM_le_totalVariation_real_univ_of_regular
    (s : MeasureTheory.SignedMeasure X)
    [s.toJordanDecomposition.posPart.Regular]
    [s.toJordanDecomposition.negPart.Regular] :
    ‖c0SignedIntegralCLM (X := X) s‖ ≤ s.totalVariation.real Set.univ := by
  classical
  -- `‖A - B‖ ≤ ‖A‖ + ‖B‖`
  have htri :
      ‖c0SignedIntegralCLM (X := X) s‖ ≤
        ‖SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.posPart‖ +
          ‖SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.negPart‖ := by
    -- `c0SignedIntegralCLM = A - B`
    simpa [c0SignedIntegralCLM] using
      (norm_sub_le
        (SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.posPart)
        (SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.negPart))
  -- rewrite both norms as `μ.real univ`
  have hpos :
      ‖SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.posPart‖ =
        s.toJordanDecomposition.posPart.real Set.univ := by
    simpa using
      (SignedRMK.opNorm_c0IntegralCLM_eq_measureReal_univ (X := X)
        (μ := s.toJordanDecomposition.posPart))
  have hneg :
      ‖SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.negPart‖ =
        s.toJordanDecomposition.negPart.real Set.univ := by
    simpa using
      (SignedRMK.opNorm_c0IntegralCLM_eq_measureReal_univ (X := X)
        (μ := s.toJordanDecomposition.negPart))
  -- and the sum is exactly `(pos + neg).real univ`
  have hsum :
      s.toJordanDecomposition.posPart.real Set.univ +
          s.toJordanDecomposition.negPart.real Set.univ =
        s.totalVariation.real Set.univ := by
    -- `totalVariation = pos + neg` and both parts are finite, so `measureReal_add_apply` applies.
    have hpos_top : s.toJordanDecomposition.posPart Set.univ ≠ ⊤ := by
      simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]
    have hneg_top : s.toJordanDecomposition.negPart Set.univ ≠ ⊤ := by
      simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]
    simpa [MeasureTheory.SignedMeasure.totalVariation] using
      (MeasureTheory.measureReal_add_apply
          (μ₁ := s.toJordanDecomposition.posPart) (μ₂ := s.toJordanDecomposition.negPart)
          (s := (Set.univ : Set X)) hpos_top hneg_top).symm
  calc
    ‖c0SignedIntegralCLM (X := X) s‖
        ≤ ‖SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.posPart‖ +
            ‖SignedRMK.c0IntegralCLM (X := X) s.toJordanDecomposition.negPart‖ := htri
    _ = s.toJordanDecomposition.posPart.real Set.univ +
          s.toJordanDecomposition.negPart.real Set.univ := by simp [hpos, hneg]
    _ = s.totalVariation.real Set.univ := hsum

/-- If `a, b ∈ [0,1]`, then `|a - b| ≤ 1`. -/
lemma abs_sub_le_one_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 := by
  refine abs_le.2 ?_
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The lower bound `|s|(X) ≤ ‖f ↦ ∫ f ds‖` on the operator norm of the signed integral functional,
assuming regularity of the Jordan parts.

This is the direction that converts operator-norm bounds into domination bounds for the
total-variation measure. The proof takes a measurable `N` with `s⁺ N = 0` and `s⁻ Nᶜ = 0`, open
sets `U₋ ⊇ N` and `U₊ ⊇ Nᶜ` with `s⁺ U₋ < ε/4` and `s⁻ U₊ < ε/4`, and `[0,1]`-valued bumps
`φ₊` supported in `U₊` and `φ₋` supported in `U₋` that capture the masses of `s⁺` and `s⁻` up to
`ε/4`; the test function `φ₊ - φ₋` has norm at most `1` and integral at least `|s|(X) - ε`.
-/
theorem totalVariation_real_univ_le_opNorm_c0SignedIntegralCLM
    (s : MeasureTheory.SignedMeasure X)
    [s.toJordanDecomposition.posPart.Regular]
    [s.toJordanDecomposition.negPart.Regular] :
    s.totalVariation.real Set.univ ≤ ‖c0SignedIntegralCLM (X := X) s‖ := by
  classical
  set μp : MeasureTheory.Measure X := s.toJordanDecomposition.posPart with hμp
  set μm : MeasureTheory.Measure X := s.toJordanDecomposition.negPart with hμm
  have : MeasureTheory.IsFiniteMeasure μp := by infer_instance
  have : MeasureTheory.IsFiniteMeasure μm := by infer_instance
  rcases s.toJordanDecomposition.mutuallySingular with ⟨N, hNmeas, hμpN, hμmNc⟩
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hε2 : 0 < ε / 4 := by nlinarith
  rcases ForMathlib.Measure.exists_isOpen_superset_measure_lt_ofReal_of_measure_eq_zero
      (X := X) (μ := μp) (A := N) (hμA := hμpN) (ε := ε / 4) hε2 with
    ⟨Up, hUpOpen, hNUp, hμpUp⟩
  have hNcMeas : MeasurableSet (Nᶜ) := hNmeas.compl
  rcases ForMathlib.Measure.exists_isOpen_superset_measure_lt_ofReal_of_measure_eq_zero
      (X := X) (μ := μm) (A := Nᶜ) (hμA := hμmNc) (ε := ε / 4) hε2 with
    ⟨Um, hUmOpen, hNcUm, hμmUm⟩
  rcases ForMathlib.Measure.exists_cc_Icc_tsupport_subset_isOpen_integral_ge_measure_sub
      (X := X) (μ := μp) (V := Um) hUmOpen (ε := ε / 4) hε2 with
    ⟨φp, hφpIcc, hφpSupp, hφpInt⟩
  rcases ForMathlib.Measure.exists_cc_Icc_tsupport_subset_isOpen_integral_ge_measure_sub
      (X := X) (μ := μm) (V := Up) hUpOpen (ε := ε / 4) hε2 with
    ⟨φm, hφmIcc, hφmSupp, hφmInt⟩
  let f0 : C₀(X, ℝ) := (ZeroAtInftyContinuousMap.ofClass φp) - (ZeroAtInftyContinuousMap.ofClass φm)
  have hf0_norm : ‖f0‖ ≤ 1 := by
    have hbcf : ‖(f0 : C₀(X, ℝ)).toBCF‖ ≤ 1 := by
      refine (BoundedContinuousFunction.norm_le (f := (f0 : C₀(X, ℝ)).toBCF) (by positivity)).2 ?_
      intro x
      have hp : ((ZeroAtInftyContinuousMap.ofClass φp) x) ∈ Set.Icc (0 : ℝ) 1 := by
        simpa using hφpIcc x
      have hm : ((ZeroAtInftyContinuousMap.ofClass φm) x) ∈ Set.Icc (0 : ℝ) 1 := by
        simpa using hφmIcc x
      have habs : |((ZeroAtInftyContinuousMap.ofClass φp) x) - ((ZeroAtInftyContinuousMap.ofClass φm) x)| ≤ 1 :=
        abs_sub_le_one_of_mem_Icc hp hm
      simpa [f0, Real.norm_eq_abs] using habs
    simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using hbcf
  have hΛf :
      c0SignedIntegralCLM (X := X) s f0 ≥
        (μp.real Set.univ + μm.real Set.univ) - ε := by
    have hΛ :
        c0SignedIntegralCLM (X := X) s f0 =
          (∫ x, φp.toContinuousMap x ∂μp) +
            (∫ x, φm.toContinuousMap x ∂μm) -
              ((∫ x, φm.toContinuousMap x ∂μp) + (∫ x, φp.toContinuousMap x ∂μm)) := by
      have hInt_φp_μp : MeasureTheory.Integrable (fun x => φp.toContinuousMap x) μp := by
        change MeasureTheory.Integrable (⇑((ZeroAtInftyContinuousMap.ofClass φp).toBCF)) μp
        exact BoundedContinuousFunction.integrable (μ := μp) (f := (ZeroAtInftyContinuousMap.ofClass φp).toBCF)
      have hInt_φm_μp : MeasureTheory.Integrable (fun x => φm.toContinuousMap x) μp := by
        change MeasureTheory.Integrable (⇑((ZeroAtInftyContinuousMap.ofClass φm).toBCF)) μp
        exact BoundedContinuousFunction.integrable (μ := μp) (f := (ZeroAtInftyContinuousMap.ofClass φm).toBCF)
      have hInt_φp_μm : MeasureTheory.Integrable (fun x => φp.toContinuousMap x) μm := by
        change MeasureTheory.Integrable (⇑((ZeroAtInftyContinuousMap.ofClass φp).toBCF)) μm
        exact BoundedContinuousFunction.integrable (μ := μm) (f := (ZeroAtInftyContinuousMap.ofClass φp).toBCF)
      have hInt_φm_μm : MeasureTheory.Integrable (fun x => φm.toContinuousMap x) μm := by
        change MeasureTheory.Integrable (⇑((ZeroAtInftyContinuousMap.ofClass φm).toBCF)) μm
        exact BoundedContinuousFunction.integrable (μ := μm) (f := (ZeroAtInftyContinuousMap.ofClass φm).toBCF)
      have hInt_sub_μp : MeasureTheory.Integrable (fun x => φp.toContinuousMap x - φm.toContinuousMap x) μp :=
        hInt_φp_μp.sub hInt_φm_μp
      have hInt_sub_μm : MeasureTheory.Integrable (fun x => φp.toContinuousMap x - φm.toContinuousMap x) μm :=
        hInt_φp_μm.sub hInt_φm_μm
      calc
        c0SignedIntegralCLM (X := X) s f0
            = (∫ x, (φp.toContinuousMap x - φm.toContinuousMap x) ∂μp) -
                (∫ x, (φp.toContinuousMap x - φm.toContinuousMap x) ∂μm) := by
                simp [c0SignedIntegralCLM_apply, f0, hμp, hμm]
        _ = ((∫ x, φp.toContinuousMap x ∂μp) - (∫ x, φm.toContinuousMap x ∂μp)) -
              ((∫ x, φp.toContinuousMap x ∂μm) - (∫ x, φm.toContinuousMap x ∂μm)) := by
                rw [MeasureTheory.integral_sub hInt_φp_μp hInt_φm_μp,
                  MeasureTheory.integral_sub hInt_φp_μm hInt_φm_μm]
        _ = (∫ x, φp.toContinuousMap x ∂μp) + (∫ x, φm.toContinuousMap x ∂μm) -
              ((∫ x, φm.toContinuousMap x ∂μp) + (∫ x, φp.toContinuousMap x ∂μm)) := by ring
    have hμpN' : μp N = 0 := by simpa [hμp] using hμpN
    have hμmNc' : μm (Nᶜ) = 0 := by simpa [hμm] using hμmNc
    have hμpUmc : μp (Umᶜ) = 0 := by
      have hsub : Umᶜ ⊆ N := by
        intro x hx
        have : x ∉ Um := hx
        have : x ∉ Nᶜ := by
          intro hxNc
          exact this (hNcUm hxNc)
        simpa using this
      have hle : μp (Umᶜ) ≤ 0 := by
        have : μp (Umᶜ) ≤ μp N := MeasureTheory.measure_mono hsub
        simpa [hμpN'] using this
      exact le_antisymm hle (by simp)
    have hμmUpc : μm (Upᶜ) = 0 := by
      have hsub : Upᶜ ⊆ Nᶜ := by
        intro x hx
        have : x ∉ Up := hx
        have : x ∉ N := by
          intro hxN
          exact this (hNUp hxN)
        simpa using this
      have hle : μm (Upᶜ) ≤ 0 := by
        have : μm (Upᶜ) ≤ μm (Nᶜ) := MeasureTheory.measure_mono hsub
        simpa [hμmNc'] using this
      exact le_antisymm hle (by simp)
    have hμpUm : μp Um = μp Set.univ := by
      have hUmMeas : MeasurableSet Um := hUmOpen.measurableSet
      simpa [hμpUmc] using (MeasureTheory.measure_add_measure_compl (μ := μp) (s := Um) hUmMeas)
    have hμmUp : μm Up = μm Set.univ := by
      have hUpMeas : MeasurableSet Up := hUpOpen.measurableSet
      simpa [hμmUpc] using (MeasureTheory.measure_add_measure_compl (μ := μm) (s := Up) hUpMeas)
    have hμpUm_real : μp.real Um = μp.real Set.univ := by
      simpa [MeasureTheory.Measure.real] using congrArg ENNReal.toReal hμpUm
    have hμmUp_real : μm.real Up = μm.real Set.univ := by
      simpa [MeasureTheory.Measure.real] using congrArg ENNReal.toReal hμmUp
    have hMainp :
        μp.real Set.univ - ε / 4 ≤ ∫ x, φp.toContinuousMap x ∂μp := by
      have : μp.real Um - ε / 4 ≤ ∫ x, φp.toContinuousMap x ∂μp := hφpInt
      simpa [hμpUm_real] using this
    have hMainm :
        μm.real Set.univ - ε / 4 ≤ ∫ x, φm.toContinuousMap x ∂μm := by
      have : μm.real Up - ε / 4 ≤ ∫ x, φm.toContinuousMap x ∂μm := hφmInt
      simpa [hμmUp_real] using this
    have hφp0 : ∀ x, x ∉ Um → φp.toContinuousMap x = 0 := by
      intro x hxUm
      have hxT : x ∉ tsupport (fun y => φp.toContinuousMap y) := by
        intro hxT
        exact hxUm (hφpSupp hxT)
      by_contra hne
      have hxSupp : x ∈ Function.support fun y => φp.toContinuousMap y := by
        simpa [Function.support, hne]
      have : x ∈ tsupport (fun y => φp.toContinuousMap y) := by
        simpa [tsupport] using (subset_closure hxSupp)
      exact hxT this
    have hφm0 : ∀ x, x ∉ Up → φm.toContinuousMap x = 0 := by
      intro x hxUp
      have hxT : x ∉ tsupport (fun y => φm.toContinuousMap y) := by
        intro hxT
        exact hxUp (hφmSupp hxT)
      by_contra hne
      have hxSupp : x ∈ Function.support fun y => φm.toContinuousMap y := by
        simpa [Function.support, hne]
      have : x ∈ tsupport (fun y => φm.toContinuousMap y) := by
        simpa [tsupport] using (subset_closure hxSupp)
      exact hxT this
    have hCross1 :
        (∫ x, φm.toContinuousMap x ∂μp) ≤ μp.real Up := by
      have hUpMeas : MeasurableSet Up := hUpOpen.measurableSet
      exact ForMathlib.Measure.integral_le_measureReal_of_Icc_of_eq_zero_off
        (X := X) (μ := μp) (hA := hUpMeas) (f := φm) hφmIcc hφm0
    have hCross2 :
        (∫ x, φp.toContinuousMap x ∂μm) ≤ μm.real Um := by
      have hUmMeas : MeasurableSet Um := hUmOpen.measurableSet
      exact ForMathlib.Measure.integral_le_measureReal_of_Icc_of_eq_zero_off
        (X := X) (μ := μm) (hA := hUmMeas) (f := φp) hφpIcc hφp0
    have hCrossSmall1 : (∫ x, φm.toContinuousMap x ∂μp) ≤ ε / 4 := by
      have : μp.real Up < ε / 4 := by
        have : (μp Up).toReal < ε / 4 := ENNReal.toReal_lt_of_lt_ofReal hμpUp
        change (μp Up).toReal < ε / 4
        exact this
      exact le_trans hCross1 (le_of_lt this)
    have hCrossSmall2 : (∫ x, φp.toContinuousMap x ∂μm) ≤ ε / 4 := by
      have : μm.real Um < ε / 4 := by
        have : (μm Um).toReal < ε / 4 := ENNReal.toReal_lt_of_lt_ofReal hμmUm
        change (μm Um).toReal < ε / 4
        exact this
      exact le_trans hCross2 (le_of_lt this)
    rw [hΛ]
    have hMain :
        (μp.real Set.univ + μm.real Set.univ) - ε / 2 ≤
          (∫ x, φp.toContinuousMap x ∂μp) + (∫ x, φm.toContinuousMap x ∂μm) := by
      linarith [hMainp, hMainm]
    have hCross :
        (∫ x, φm.toContinuousMap x ∂μp) + (∫ x, φp.toContinuousMap x ∂μm) ≤ ε / 2 := by
      linarith [hCrossSmall1, hCrossSmall2]
    linarith [hMain, hCross]
  have hnorm :
      s.totalVariation.real Set.univ ≤ ‖c0SignedIntegralCLM (X := X) s‖ + ε := by
    have htv :
        s.totalVariation.real Set.univ = μp.real Set.univ + μm.real Set.univ := by
      have hμpTop : μp Set.univ ≠ ⊤ := by
        simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]
      have hμmTop : μm Set.univ ≠ ⊤ := by
        simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]
      have hsum :
          μp.real Set.univ + μm.real Set.univ =
            (μp + μm).real Set.univ := by
        simpa using
          (MeasureTheory.measureReal_add_apply
            (μ₁ := μp) (μ₂ := μm) (s := (Set.univ : Set X)) hμpTop hμmTop).symm
      calc
        s.totalVariation.real Set.univ = (μp + μm).real Set.univ := by
          simp [μp, μm, MeasureTheory.SignedMeasure.totalVariation]
        _ = μp.real Set.univ + μm.real Set.univ := by simpa using hsum.symm
    have hΛabs :
        c0SignedIntegralCLM (X := X) s f0 ≤ ‖c0SignedIntegralCLM (X := X) s‖ := by
      have habs : |c0SignedIntegralCLM (X := X) s f0| ≤
          ‖c0SignedIntegralCLM (X := X) s‖ * ‖f0‖ := by
        simpa [Real.norm_eq_abs] using
          (ContinuousLinearMap.le_opNorm (c0SignedIntegralCLM (X := X) s) f0)
      have h1 :
          c0SignedIntegralCLM (X := X) s f0 ≤ ‖c0SignedIntegralCLM (X := X) s‖ * ‖f0‖ := by
        exact le_trans (le_abs_self _) habs
      have h2 :
          ‖c0SignedIntegralCLM (X := X) s‖ * ‖f0‖ ≤ ‖c0SignedIntegralCLM (X := X) s‖ := by
        have : ‖c0SignedIntegralCLM (X := X) s‖ * ‖f0‖ ≤ ‖c0SignedIntegralCLM (X := X) s‖ * (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hf0_norm (by positivity)
        simpa using this
      exact le_trans h1 h2
    have : μp.real Set.univ + μm.real Set.univ ≤ ‖c0SignedIntegralCLM (X := X) s‖ + ε := by
      have hlow : μp.real Set.univ + μm.real Set.univ - ε ≤ c0SignedIntegralCLM (X := X) s f0 := by
        linarith [hΛf]
      linarith [hlow, hΛabs]
    simpa [htv] using this
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hnorm


 /-- The norm identity `‖f ↦ ∫ f ds‖ = |s|(X)`, assuming regularity of the Jordan parts. -/
theorem opNorm_c0SignedIntegralCLM_eq_totalVariation_real_univ_of_regular
    (s : MeasureTheory.SignedMeasure X)
    [s.toJordanDecomposition.posPart.Regular]
    [s.toJordanDecomposition.negPart.Regular] :
    ‖c0SignedIntegralCLM (X := X) s‖ = s.totalVariation.real Set.univ := by
  refine le_antisymm ?_ ?_
  · exact opNorm_c0SignedIntegralCLM_le_totalVariation_real_univ_of_regular (X := X) s
  · exact totalVariation_real_univ_le_opNorm_c0SignedIntegralCLM (X := X) s

end SignedMeasure

end

end ForMathlib
