import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma
import ForMathlib.MeasureTheory.SignedRMK.CcDenseInC0
import ForMathlib.Topology.MetricSpace.CthickeningTsupport
import ForMathlib.MeasureTheory.BoundedDensityIntegrable

/-!
# Regular measures: approximation by bump functions

Approximation lemmas for a finite regular measure `μ` on a locally compact Hausdorff space, used
for the norm of the integration functional of a signed measure on `C₀`
(`ForMathlib.MeasureTheory.SignedMeasure.C0Norm`).

* `exists_cc_Icc_integral_ge_measure_sub`: for measurable `A` and `ε > 0` there is a bump
  `φ : C_c(X, ℝ)` with `0 ≤ φ ≤ 1` and `μ A - ε ≤ ∫ φ dμ`. Choose a compact `K ⊆ A` with
  `μ (A \ K)` small (inner regularity), a bump `φ = 1` on `K`, and use `μ K ≤ ∫ φ dμ`.
* `exists_cc_Icc_tsupport_subset_isOpen_integral_ge_measure_sub`: the same for an open `V`, with
  `tsupport φ ⊆ V`.
* `exists_cc_Icc_integral_abs_indicator_sub_le`: `L¹` approximation of an indicator `1_A` by such
  a bump.
* `exists_isOpen_superset_measure_lt_ofReal_of_measure_eq_zero`: a null set lies in open sets of
  arbitrarily small measure.
* `integral_le_measureReal_of_Icc_of_eq_zero_off`: `∫ f dμ ≤ μ A` for `0 ≤ f ≤ 1` vanishing
  off `A`.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace Measure

open Topology
open _root_.MeasureTheory

open scoped BigOperators

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

open scoped CompactlySupported
open scoped ZeroAtInfty

omit [LocallyCompactSpace X] in
/-- For a finite regular measure `μ`, and a measurable set `A`, we can find a compact subset
`K ⊆ A` such that `μ (A \ K) < ε`. This is mathlib's `MeasurableSet.exists_isCompact_sdiff_lt`
with the bound given as `ENNReal.ofReal ε` for real `ε > 0`. -/
lemma exists_isCompact_subset_measure_diff_lt_ofReal
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    [_root_.MeasureTheory.Measure.Regular μ]
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, K ⊆ A ∧ IsCompact K ∧ μ (A \ K) < ENNReal.ofReal ε := by
  have hAtop : μ A ≠ ⊤ := by
    exact (ne_of_lt (lt_of_le_of_lt (measure_mono (by simp only [Set.subset_univ]))
      (measure_lt_top μ Set.univ)))
  have hε0 : (ENNReal.ofReal ε) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le_of_gt hε]
  simpa using
    (MeasurableSet.exists_isCompact_sdiff_lt (μ := μ) (A := A) hA hAtop (ε := ENNReal.ofReal ε) hε0)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Given a compact set `K`, there exists `φ : C_c(X,ℝ)` with `φ = 1` on `K` and `0 ≤ φ ≤ 1`. -/
lemma exists_cc_oneOn_isCompact
    (K : Set X) (hK : IsCompact K) :
    ∃ φ : C_c(X, ℝ),
      (∀ x ∈ K, (ContinuousMap.ofClass φ) x = 1) ∧
      (∀ x, (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1) :=
  SignedRMK.exists_bump_one_of_isCompact (X := X) K hK

omit [LocallyCompactSpace X] in
/-- If `0 ≤ f ≤ 1` and `f = 1` on `K`, then `μ K ≤ ∫ f dμ`. -/
lemma measure_le_integral_of_Icc_oneOn_isCompact
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (K : Set X) (hK : IsCompact K)
    (f : C_c(X, ℝ))
    (hfK : ∀ x ∈ K, (ContinuousMap.ofClass f) x = 1)
    (hfIcc : ∀ x, (ContinuousMap.ofClass f) x ∈ Set.Icc (0 : ℝ) 1) :
    μ.real K ≤ ∫ x, (ContinuousMap.ofClass f) x ∂μ := by
  -- `μ.real K = ∫ 1_K dμ` and `1_K ≤ f`.
  have hμK :
      μ.real K = ∫ x, K.indicator (1 : X → ℝ) x ∂μ :=
    (integral_indicator_one (μ := μ) hK.measurableSet).symm
  have hle : ∀ x, K.indicator (1 : X → ℝ) x ≤ (ContinuousMap.ofClass f) x := by
    intro x
    by_cases hx : x ∈ K
    · have hx1 : K.indicator (1 : X → ℝ) x = (1 : ℝ) := by simp [Set.indicator_of_mem, hx]
      have hfx : (ContinuousMap.ofClass f) x = (1 : ℝ) := by simpa using (hfK x hx)
      simp [hx1, hfx]
    · have h0 : 0 ≤ f x := by
        simpa using (hfIcc x).1
      simp [Set.indicator, hx, h0]
  have hIntK : Integrable (fun x => K.indicator (1 : X → ℝ) x) μ := by
    -- `1` is integrable, hence so is its indicator
    change Integrable (K.indicator (fun _ : X => (1 : ℝ))) μ
    exact Integrable.indicator (s := K) (μ := μ)
      (integrable_const (c := (1 : ℝ)) : Integrable (fun _ : X => (1 : ℝ)) μ)
      hK.measurableSet
  have hIntf : Integrable (fun x => (ContinuousMap.ofClass f) x) μ := by
    -- bounded continuous functions are integrable for finite measures; we use `C_c → C₀ → BCF`.
    have : Integrable (fun x => (ZeroAtInftyContinuousMap.ofClass f) x) μ := by
      change Integrable ((ZeroAtInftyContinuousMap.ofClass f).toBCF : X → ℝ) μ
      exact BoundedContinuousFunction.integrable (μ := μ) (f := (ZeroAtInftyContinuousMap.ofClass f).toBCF)
    simpa using this
  have hint :
      (∫ x, K.indicator (1 : X → ℝ) x ∂μ) ≤ ∫ x, (ContinuousMap.ofClass f) x ∂μ :=
    integral_mono hIntK hIntf hle
  simpa [hμK] using hint

/-- For a finite regular measure `μ`, any measurable set `A` admits a bump function `φ : C_c`
with `0 ≤ φ ≤ 1` and `∫ φ dμ` arbitrarily close to `μ A`.

This is the form used to approximate the masses of the Jordan parts of a signed measure. -/
lemma exists_cc_Icc_integral_ge_measure_sub
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    [_root_.MeasureTheory.Measure.Regular μ]
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C_c(X, ℝ),
      (∀ x, (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1) ∧
      μ.real A - ε ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ := by
  classical
  -- pick compact `K ⊆ A` with `μ (A \ K)` small
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases exists_isCompact_subset_measure_diff_lt_ofReal (X := X) μ hA hε2 with
    ⟨K, hKA, hKc, hdiff⟩
  -- pick bump `φ = 1` on `K`
  rcases exists_cc_oneOn_isCompact (X := X) K hKc with ⟨φ, hφK, hφIcc⟩
  refine ⟨φ, hφIcc, ?_⟩
  -- show `(μ A).toReal - ε ≤ (μ K).toReal`
  have hA_le : μ A ≤ μ K + μ (A \ K) := by
    -- `A ⊆ K ∪ (A \ K)` and measure union bound
    calc
      μ A ≤ μ (K ∪ (A \ K)) := measure_mono (by
        intro x hxA
        by_cases hxK : x ∈ K
        · exact Or.inl hxK
        · exact Or.inr ⟨hxA, hxK⟩)
      _ ≤ μ K + μ (A \ K) := measure_union_le _ _
  have hsum_ne : μ K + μ (A \ K) ≠ ⊤ := by
    -- both terms are finite since `μ` is finite
    have hK : μ K ≠ ⊤ := (measure_ne_top μ K)
    have hD : μ (A \ K) ≠ ⊤ := (measure_ne_top μ (A \ K))
    exact ENNReal.add_ne_top.2 ⟨hK, hD⟩
  have hμA_toReal :
      (μ A).toReal ≤ (μ K).toReal + (μ (A \ K)).toReal := by
    have hmono : (μ A).toReal ≤ (μ K + μ (A \ K)).toReal :=
      ENNReal.toReal_mono hsum_ne hA_le
    have hK : μ K ≠ ⊤ := (measure_ne_top μ K)
    have hD : μ (A \ K) ≠ ⊤ := (measure_ne_top μ (A \ K))
    have hsum :
        (μ K + μ (A \ K)).toReal = (μ K).toReal + (μ (A \ K)).toReal :=
      ENNReal.toReal_add hK hD
    simpa [hsum] using hmono
  have hdiff_small : (μ (A \ K)).toReal < ε / 2 :=
    (ENNReal.toReal_lt_of_lt_ofReal hdiff)
  have hA_sub_le_K : (μ A).toReal - ε ≤ (μ K).toReal := by
    have : (μ A).toReal ≤ (μ K).toReal + ε / 2 := by
      linarith [hμA_toReal, (le_of_lt hdiff_small)]
    linarith
  -- `μ.real K ≤ ∫ φ`
  have hK_le_int : (μ K).toReal ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ := by
    have : μ.real K ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ :=
      measure_le_integral_of_Icc_oneOn_isCompact (X := X) (μ := μ) K hKc φ hφK hφIcc
    simpa [Measure.real, measureReal_def] using this
  have hA_real_sub : μ.real A - ε ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ := by
    have : (μ A).toReal - ε ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ :=
      le_trans hA_sub_le_K hK_le_int
    simpa [Measure.real, measureReal_def] using this
  exact hA_real_sub

/-- For a finite regular measure `μ` and an open set `V`, there exists a bump function `φ : C_c`
with `0 ≤ φ ≤ 1`, `tsupport φ ⊆ V`, and `∫ φ dμ` arbitrarily close to `μ.real V`.

Restricting the support in this way controls cross-terms in the lower bound for the norm of a
signed measure as a functional on `C₀`. -/
lemma exists_cc_Icc_tsupport_subset_isOpen_integral_ge_measure_sub
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    [_root_.MeasureTheory.Measure.Regular μ]
    {V : Set X} (hV : IsOpen V) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C_c(X, ℝ),
      (∀ x, (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1) ∧
      tsupport (ContinuousMap.ofClass φ) ⊆ V ∧
      μ.real V - ε ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ := by
  classical
  have hVmeas : MeasurableSet V := hV.measurableSet
  have hε2 : 0 < ε / 2 := half_pos hε
  -- pick compact `K ⊆ V` with `μ (V \ K)` small
  rcases exists_isCompact_subset_measure_diff_lt_ofReal (X := X) μ hVmeas hε2 with
    ⟨K, hKV, hKc, hdiff⟩
  -- Urysohn: compactly supported continuous function supported in `V` and equal to `1` on `K`.
  rcases exists_continuousMap_one_of_isCompact_subset_isOpen (X := X) (K := K) (V := V)
      hKc hV hKV with
    ⟨f, hfK, hfcomp, hftsupp, hfIcc⟩
  have hfcs : HasCompactSupport (f : X → ℝ) := by
    simpa [HasCompactSupport] using hfcomp
  let φ : C_c(X, ℝ) := ⟨f, hfcs⟩
  have hφIcc : ∀ x, (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    simpa [φ, CompactlySupportedContinuousMap.coe_mk] using hfIcc x
  have hφsupp : tsupport (ContinuousMap.ofClass φ) ⊆ V := by
    simpa [φ, CompactlySupportedContinuousMap.coe_mk] using hftsupp
  -- compare `μ.real V` to `μ.real K`
  have hV_le : μ V ≤ μ K + μ (V \ K) := by
    calc
      μ V ≤ μ (K ∪ (V \ K)) := measure_mono (by
        intro x hxV
        by_cases hxK : x ∈ K
        · exact Or.inl hxK
        · exact Or.inr ⟨hxV, hxK⟩)
      _ ≤ μ K + μ (V \ K) := measure_union_le _ _
  have hsum_ne : μ K + μ (V \ K) ≠ ⊤ := by
    have hK : μ K ≠ ⊤ := (measure_ne_top μ K)
    have hD : μ (V \ K) ≠ ⊤ := (measure_ne_top μ (V \ K))
    exact ENNReal.add_ne_top.2 ⟨hK, hD⟩
  have hμV_toReal :
      (μ V).toReal ≤ (μ K).toReal + (μ (V \ K)).toReal := by
    have hmono : (μ V).toReal ≤ (μ K + μ (V \ K)).toReal :=
      ENNReal.toReal_mono hsum_ne hV_le
    have hK : μ K ≠ ⊤ := (measure_ne_top μ K)
    have hD : μ (V \ K) ≠ ⊤ := (measure_ne_top μ (V \ K))
    have hsum :
        (μ K + μ (V \ K)).toReal = (μ K).toReal + (μ (V \ K)).toReal :=
      ENNReal.toReal_add hK hD
    simpa [hsum] using hmono
  have hdiff_small : (μ (V \ K)).toReal < ε / 2 :=
    ENNReal.toReal_lt_of_lt_ofReal hdiff
  have hV_sub_le_K : (μ V).toReal - ε ≤ (μ K).toReal := by
    have : (μ V).toReal ≤ (μ K).toReal + ε / 2 := by
      linarith [hμV_toReal, (le_of_lt hdiff_small)]
    linarith
  -- on `K`, `φ = 1`
  have hφK : Set.EqOn (ContinuousMap.ofClass φ) 1 K := by
    intro x hxK
    have : f x = (1 : ℝ) := hfK hxK
    simpa [φ, CompactlySupportedContinuousMap.coe_mk] using this
  have hK_le_int : (μ K).toReal ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ := by
    have : μ.real K ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ :=
      measure_le_integral_of_Icc_oneOn_isCompact (X := X) (μ := μ) K hKc φ hφK hφIcc
    simpa [Measure.real, measureReal_def] using this
  have hV_real_sub : μ.real V - ε ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ := by
    have : (μ V).toReal - ε ≤ ∫ x, (ContinuousMap.ofClass φ) x ∂μ :=
      le_trans hV_sub_le_K hK_le_int
    simpa [Measure.real, measureReal_def] using this
  exact ⟨φ, hφIcc, hφsupp, hV_real_sub⟩

omit [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Pointwise bound for `|1_A - φ|` when `0 ≤ φ ≤ 1` and `φ` vanishes outside `U`:
`|1_A - φ| ≤ 1_{A \ U} + 1_{U \ A} + 1_U · (1 - φ)`. -/
lemma abs_indicator_one_sub_cc_le
    {A U : Set X}
    (φ : C_c(X, ℝ))
    (hφIcc : ∀ x, (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1)
    (hφ0 : ∀ x, x ∉ U → (ContinuousMap.ofClass φ) x = 0) :
    (fun x : X => |(A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x|) ≤
      fun x : X =>
        (A \ U).indicator (fun _ : X => (1 : ℝ)) x +
          (U \ A).indicator (fun _ : X => (1 : ℝ)) x +
            U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x := by
  intro x
  by_cases hxU : x ∈ U
  · by_cases hxA : x ∈ A
    · -- `x ∈ U ∩ A`: RHS is `1 - φ x`.
      have hxAU : x ∉ A \ U := by
        intro hx
        exact hx.2 hxU
      have hxUA : x ∉ U \ A := by
        intro hx
        exact hx.2 hxA
      have hφx : (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1 := hφIcc x
      have hφ_le : (ContinuousMap.ofClass φ) x ≤ 1 := hφx.2
      have hsub_nonneg : 0 ≤ (1 : ℝ) - (ContinuousMap.ofClass φ) x := sub_nonneg.2 hφ_le
      have : |(A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x| ≤
          U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x := by
        have hsub_nonneg' : 0 ≤ (1 : ℝ) - φ x := by
          simpa using hsub_nonneg
        have habs_le : |(1 : ℝ) - φ x| ≤ (1 : ℝ) - φ x := by
          exact le_of_eq (by simp [abs_of_nonneg hsub_nonneg'])
        simpa [Set.indicator_of_mem, hxA, hxU] using habs_le
      -- Add the other nonnegative terms on the RHS.
      have hnonneg1 : 0 ≤ (A \ U).indicator (fun _ : X => (1 : ℝ)) x := by
        by_cases hx : x ∈ A \ U
        · simp [Set.indicator_of_mem, hx]
        · simp [Set.indicator_of_notMem, hx]
      have hnonneg2 : 0 ≤ (U \ A).indicator (fun _ : X => (1 : ℝ)) x := by
        by_cases hx : x ∈ U \ A
        · simp [Set.indicator_of_mem, hx]
        · simp [Set.indicator_of_notMem, hx]
      calc
        |(A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x|
            ≤ U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x := this
        _ ≤ (A \ U).indicator (fun _ : X => (1 : ℝ)) x +
              (U \ A).indicator (fun _ : X => (1 : ℝ)) x +
                U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x := by
              linarith [hnonneg1, hnonneg2]
    · have hxAU : x ∉ A \ U := by
        intro hx
        exact hx.2 hxU
      have hxUA : x ∈ U \ A := ⟨hxU, hxA⟩
      have hφx : (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1 := hφIcc x
      have habsφ : |(ContinuousMap.ofClass φ) x| ≤ 1 := by
        refine abs_le.2 ?_
        constructor <;> linarith [hφx.1, hφx.2]
      have hφ_le_one : (ContinuousMap.ofClass φ) x ≤ 1 := hφx.2
      have hnonneg : 0 ≤ (U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) := by
        have hsub_nonneg : 0 ≤ (1 : ℝ) - (ContinuousMap.ofClass φ) x := sub_nonneg.2 hφ_le_one
        simpa [Set.indicator_of_mem, hxU] using hsub_nonneg
      have hmain :
          |(A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x|
            ≤ (U \ A).indicator (fun _ : X => (1 : ℝ)) x := by
        simpa [Set.indicator_of_notMem, hxA, Set.indicator_of_mem, hxUA, sub_eq_add_neg, abs_neg] using habsφ
      have hR :
          (U \ A).indicator (fun _ : X => (1 : ℝ)) x ≤
            (A \ U).indicator (fun _ : X => (1 : ℝ)) x +
              (U \ A).indicator (fun _ : X => (1 : ℝ)) x +
                (U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) := by
        have hA0 : (A \ U).indicator (fun _ : X => (1 : ℝ)) x = 0 := by
          simp [Set.indicator_of_notMem, hxAU]
        linarith [hnonneg, hA0]
      exact le_trans hmain hR
  · have hφx : (ContinuousMap.ofClass φ) x = 0 := hφ0 x hxU
    by_cases hxA : x ∈ A
    · have hxAU : x ∈ A \ U := ⟨hxA, hxU⟩
      have hxUA : x ∉ U \ A := by
        intro hx
        exact hxU hx.1
      simp [Set.indicator_of_notMem, hxU, hφx, Set.indicator_of_mem, hxA, hxAU, hxUA,
        abs_of_nonneg, add_comm]
    · have hxAU : x ∉ A \ U := by
        intro hx
        exact hxA hx.1
      have hxUA : x ∉ U \ A := by
        intro hx
        exact hxU hx.1
      simp [Set.indicator_of_notMem, hxU, hxA, hφx]

/-- For a finite regular measure `μ`, any measurable set `A` admits a bump function `φ : C_c`
with `0 ≤ φ ≤ 1` and `∫ |1_A - φ| dμ` arbitrarily small.

This is an `L¹`-approximation of indicators by compactly supported continuous functions. -/
lemma exists_cc_Icc_integral_abs_indicator_sub_le
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    [_root_.MeasureTheory.Measure.Regular μ]
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C_c(X, ℝ),
      (∀ x, (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ x, |(A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x| ∂μ) ≤ ε := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  have hA_ne_top : μ A ≠ ⊤ := measure_ne_top μ A
  -- Outer regularity: approximate `A` from above by an open set with small excess measure.
  rcases (MeasurableSet.exists_isOpen_sdiff_lt (μ := μ) hA hA_ne_top
      (ε := ENNReal.ofReal (ε / 2)) (by
        simp [ENNReal.ofReal_eq_zero, not_le_of_gt hε2])) with
    ⟨U, hAU, hUopen, hUfinite, hμUA_lt⟩
  -- Build a bump `φ` supported in `U` with `∫ φ` close to `μ.real U`.
  rcases exists_cc_Icc_tsupport_subset_isOpen_integral_ge_measure_sub (X := X) (μ := μ)
      (V := U) hUopen hε2 with
    ⟨φ, hφIcc, hφsupp, hφInt⟩
  refine ⟨φ, hφIcc, ?_⟩
  have hφ0 : ∀ x, x ∉ U → (ContinuousMap.ofClass φ) x = 0 := by
    intro x hxU
    have hxTs : x ∉ tsupport (φ : X → ℝ) := by
      intro hxTs
      exact hxU (hφsupp hxTs)
    -- `φ x = 0` since `x` is outside the topological support
    simpa using (ForMathlib.Cc.eq_zero_of_notMem_tsupport (f := φ) (x := x) hxTs)
  -- Pointwise: reduce to the “excess” region `U \ A` and the deficit `μ.real U - ∫ φ`.
  have hpoint :
      (fun x : X => |(A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x|) ≤
        fun x : X =>
          (U \ A).indicator (fun _ : X => (1 : ℝ)) x +
            U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x := by
    intro x
    have hle :=
      abs_indicator_one_sub_cc_le (X := X) (A := A) (U := U) φ hφIcc hφ0 x
    -- drop the `(A \ U)` term using `A ⊆ U`
    have hAUmem : x ∉ A \ U := by
      intro hx
      exact hx.2 (hAU hx.1)
    simpa [Set.indicator_of_notMem, hAUmem, add_assoc, add_left_comm, add_comm] using hle
  -- integrability of the RHS (bounded by `2`)
  have hIntRHS :
      Integrable
        (fun x : X =>
          (U \ A).indicator (fun _ : X => (1 : ℝ)) x +
            U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) μ := by
    have hmeas :
        AEStronglyMeasurable
          (fun x : X =>
            (U \ A).indicator (fun _ : X => (1 : ℝ)) x +
              U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) μ := by
      -- measurable, hence a.e. strongly measurable
      refine (Measurable.aestronglyMeasurable ?_)
      refine (Measurable.add ?_ ?_)
      · exact (measurable_const.indicator ((hUopen.measurableSet.diff hA)))
      · exact ((measurable_const.sub φ.continuous.measurable).indicator hUopen.measurableSet)
    have hbound : ∀ x : X,
        |(U \ A).indicator (fun _ : X => (1 : ℝ)) x +
            U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x| ≤ 2 := by
      intro x
      have h1 :
          |(U \ A).indicator (fun _ : X => (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ U \ A
        · simp [Set.indicator_of_mem, hx]
        · simp [Set.indicator_of_notMem, hx]
      have h2 :
          |U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x| ≤ 1 := by
        by_cases hx : x ∈ U
        · have hφx : (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1 := hφIcc x
          have habs : |(1 : ℝ) - (ContinuousMap.ofClass φ) x| ≤ 1 :=
            SignedRMK.abs_one_sub_le_one_of_mem_Icc (t := (ContinuousMap.ofClass φ) x) hφx
          simpa [Set.indicator_of_mem, hx] using habs
        · simp [Set.indicator_of_notMem, hx]
      -- triangle inequality
      have htri :=
        (abs_add_le
            ((U \ A).indicator (fun _ : X => (1 : ℝ)) x)
            (U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x)).trans
          (add_le_add h1 h2)
      linarith
    refine MeasureTheory.integrable_of_ae_abs_le_const (μ := μ) (C := (2 : ℝ)) hmeas ?_
    exact MeasureTheory.ae_of_all μ (fun x => hbound x)
  -- Integrate the pointwise bound.
  have hIntLHS :
      Integrable (fun x : X => |(A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x|) μ := by
    -- dominated by the integrable RHS
    refine Integrable.mono' hIntRHS ?_ ?_
    · refine (Measurable.aestronglyMeasurable ?_)
      -- use `‖·‖` instead of `|·|` to avoid relying on a `Measurable.abs` lemma
      have hmeas :
          Measurable
            (fun x : X =>
              (A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x) := by
        exact (measurable_const.indicator hA).sub φ.continuous.measurable
      change Measurable
        (norm ∘ fun x : X =>
          (A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x)
      exact measurable_norm.comp hmeas
    · refine MeasureTheory.ae_of_all μ ?_
      intro x
      have h0 := hpoint x
      simpa [Real.norm_eq_abs] using h0
  have hIntIneq :
      (∫ x, |(A.indicator (fun _ : X => (1 : ℝ)) x) - (ContinuousMap.ofClass φ) x| ∂μ)
        ≤ ∫ x,
          ((U \ A).indicator (fun _ : X => (1 : ℝ)) x +
            U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) ∂μ := by
    exact integral_mono hIntLHS hIntRHS (fun x => hpoint x)
  -- Bound the integral of the RHS by `μ.real (U \ A) + (μ.real U - ∫ φ)`.
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hμUA_real : μ.real (U \ A) ≤ ε / 2 := by
    have hlt : (μ (U \ A)).toReal < ε / 2 :=
      ENNReal.toReal_lt_of_lt_ofReal hμUA_lt
    have : μ.real (U \ A) < ε / 2 := by
      simpa [Measure.real, measureReal_def] using hlt
    exact this.le
  have hIntUIndicator :
      (∫ x, U.indicator (fun x => (1 : ℝ) - φ x) x ∂μ)
        = μ.real U - ∫ x, φ x ∂μ := by
    have hIntU : Integrable (fun x : X => U.indicator (fun _ : X => (1 : ℝ)) x) μ := by
      simpa using
        (Integrable.indicator (s := U) (μ := μ) (integrable_const (c := (1 : ℝ))) hUmeas)
    have hIntφ : Integrable (fun x : X => φ x) μ := by
      have : Integrable (fun x : X => (ZeroAtInftyContinuousMap.ofClass φ) x) μ := by
        change Integrable ((ZeroAtInftyContinuousMap.ofClass φ).toBCF : X → ℝ) μ
        exact BoundedContinuousFunction.integrable (μ := μ) (f := (ZeroAtInftyContinuousMap.ofClass φ).toBCF)
      simpa using this
    have hpoint' :
        (fun x : X => U.indicator (fun x => (1 : ℝ) - φ x) x)
          = fun x : X => U.indicator (fun _ : X => (1 : ℝ)) x - φ x := by
      funext x
      by_cases hxU : x ∈ U
      · simp [Set.indicator_of_mem, hxU]
      · have hφx : φ x = 0 := by
          simpa using hφ0 x hxU
        simp [Set.indicator_of_notMem, hxU, hφx]
    have hIntU_one :
        (∫ x, U.indicator (fun _ : X => (1 : ℝ)) x ∂μ) = μ.real U := by
      change (∫ x, U.indicator (1 : X → ℝ) x ∂μ) = μ.real U
      exact integral_indicator_one (μ := μ) hUmeas
    have hsub :
        (∫ x, (U.indicator (fun _ : X => (1 : ℝ)) x - φ x) ∂μ)
          = (∫ x, U.indicator (fun _ : X => (1 : ℝ)) x ∂μ) - ∫ x, φ x ∂μ := by
      simpa using (integral_sub hIntU hIntφ)
    calc
      (∫ x, U.indicator (fun x => (1 : ℝ) - φ x) x ∂μ)
          = (∫ x, (U.indicator (fun _ : X => (1 : ℝ)) x - φ x) ∂μ) := by
              simp [hpoint']
      _ = (∫ x, U.indicator (fun _ : X => (1 : ℝ)) x ∂μ) - ∫ x, φ x ∂μ := hsub
      _ = μ.real U - ∫ x, φ x ∂μ := by simp [hIntU_one]
  have hμU_sub_int_le : μ.real U - ∫ x, φ x ∂μ ≤ ε / 2 := by
    have hφInt' : μ.real U - ε / 2 ≤ ∫ x, φ x ∂μ := by
      simpa using hφInt
    linarith [hφInt']
  have hRHS_le :
      (∫ x,
          ((U \ A).indicator (fun _ : X => (1 : ℝ)) x +
            U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) ∂μ)
        ≤ ε := by
    -- split integrals
    have hInt1 : Integrable (fun x : X => (U \ A).indicator (fun _ : X => (1 : ℝ)) x) μ := by
      simpa using
        (Integrable.indicator (s := (U \ A)) (μ := μ) (integrable_const (c := (1 : ℝ)))
          (hUmeas.diff hA))
    have hInt2 :
        Integrable (fun x : X => U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) μ := by
      have hmeas :
          AEStronglyMeasurable
            (fun x : X => U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) μ := by
        refine (Measurable.aestronglyMeasurable ?_)
        exact ((measurable_const.sub φ.continuous.measurable).indicator hUmeas)
      have hbound : ∀ x : X, |U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x| ≤ 1 := by
        intro x
        by_cases hx : x ∈ U
        · have hφx : (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1 := hφIcc x
          have habs : |(1 : ℝ) - (ContinuousMap.ofClass φ) x| ≤ 1 :=
            SignedRMK.abs_one_sub_le_one_of_mem_Icc (t := (ContinuousMap.ofClass φ) x) hφx
          simpa [Set.indicator_of_mem, hx] using habs
        · simp [Set.indicator_of_notMem, hx]
      refine MeasureTheory.integrable_of_ae_abs_le_const (μ := μ) (C := (1 : ℝ)) hmeas ?_
      exact MeasureTheory.ae_of_all μ (fun x => hbound x)
    have hIntDiff :
        (∫ x, (U \ A).indicator (fun _ : X => (1 : ℝ)) x ∂μ) = μ.real (U \ A) := by
      change (∫ x, (U \ A).indicator (1 : X → ℝ) x ∂μ) = μ.real (U \ A)
      exact integral_indicator_one (μ := μ) (hUopen.measurableSet.diff hA)
    calc
      (∫ x,
          ((U \ A).indicator (fun _ : X => (1 : ℝ)) x +
            U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x) ∂μ)
          = (∫ x, (U \ A).indicator (fun _ : X => (1 : ℝ)) x ∂μ) +
              ∫ x, U.indicator (fun x => (1 : ℝ) - (ContinuousMap.ofClass φ) x) x ∂μ := by
              simpa using (integral_add hInt1 hInt2)
      _ = μ.real (U \ A) + (μ.real U - ∫ x, φ x ∂μ) := by
            simp [hIntDiff, hIntUIndicator]
      _ ≤ (ε / 2) + (ε / 2) := by
            gcongr
      _ = ε := by ring
  exact le_trans hIntIneq hRHS_le

omit [LocallyCompactSpace X] [BorelSpace X] in
/-- If `μ` is a finite regular measure and `A` is measurable with `μ A = 0`, then for any `ε > 0`
there exists an open set `U ⊇ A` with `μ U < ε`. -/
lemma exists_isOpen_superset_measure_lt_ofReal_of_measure_eq_zero
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    [_root_.MeasureTheory.Measure.Regular μ]
    {A : Set X} (hμA : μ A = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ μ U < ENNReal.ofReal ε := by
  classical
  -- Use `Set.exists_isOpen_lt_of_lt` with `μ A = 0`.
  have hr : μ A < ENNReal.ofReal ε := by
    simpa [hμA] using (ENNReal.ofReal_pos.2 hε)
  rcases (Set.exists_isOpen_lt_of_lt (μ := μ) (A := A) (r := ENNReal.ofReal ε) hr) with
    ⟨U, hUA, hUopen, hμU⟩
  exact ⟨U, hUopen, hUA, hμU⟩

/-!
## Simple integral bounds for `C_c` functions in `[0,1]`

These bound cross-terms in the lower bound for the norm of a signed measure on `C₀`.
-/
omit [T2Space X] [LocallyCompactSpace X] in
/-- If `0 ≤ f ≤ 1` and `f` vanishes outside the measurable set `A`, then `∫ f dμ ≤ μ A`. -/
lemma integral_le_measureReal_of_Icc_of_eq_zero_off
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A)
    (f : C_c(X, ℝ))
    (hfIcc : ∀ x, (ContinuousMap.ofClass f) x ∈ Set.Icc (0 : ℝ) 1)
    (hf0 : ∀ x, x ∉ A → (ContinuousMap.ofClass f) x = 0) :
    (∫ x, (ContinuousMap.ofClass f) x ∂μ) ≤ μ.real A := by
  -- Replace the integrand by an indicator on `A`, then compare to the indicator of `1`.
  have hEq :
      (fun x => (ContinuousMap.ofClass f) x) = fun x => A.indicator (fun y => (ContinuousMap.ofClass f) y) x := by
    funext x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem, hx]
    · simp [Set.indicator, hx, hf0 x hx]
  -- `f ≤ 1` on `A`.
  have hle : ∀ x, A.indicator (fun y => (ContinuousMap.ofClass f) y) x ≤ A.indicator (1 : X → ℝ) x := by
    intro x
    by_cases hx : x ∈ A
    · have hf1 : (ContinuousMap.ofClass f) x ≤ 1 := (hfIcc x).2
      simpa [Set.indicator_of_mem, hx] using hf1
    · simp [Set.indicator, hx]
  have hIntf : Integrable (fun x => (ContinuousMap.ofClass f) x) μ := by
    -- bounded continuous functions are integrable for finite measures
    have : Integrable (fun x => (ZeroAtInftyContinuousMap.ofClass f) x) μ := by
      change Integrable ((ZeroAtInftyContinuousMap.ofClass f).toBCF : X → ℝ) μ
      exact BoundedContinuousFunction.integrable (μ := μ) (f := (ZeroAtInftyContinuousMap.ofClass f).toBCF)
    simpa using this
  have hInt1 : Integrable (fun x => (A.indicator (1 : X → ℝ) x)) μ := by
    change Integrable (A.indicator (fun _ : X => (1 : ℝ))) μ
    exact Integrable.indicator (s := A) (μ := μ)
      (integrable_const (c := (1 : ℝ)) : Integrable (fun _ : X => (1 : ℝ)) μ) hA
  have hIntAf : Integrable (fun x => A.indicator (fun y => (ContinuousMap.ofClass f) y) x) μ := by
    exact hIntf.indicator hA
  -- compare integrals
  have hmono :
      (∫ x, A.indicator (fun y => (ContinuousMap.ofClass f) y) x ∂μ) ≤ ∫ x, A.indicator (1 : X → ℝ) x ∂μ :=
    integral_mono hIntAf hInt1 hle
  have hμA : μ.real A = ∫ x, A.indicator (1 : X → ℝ) x ∂μ := by
    simpa using (integral_indicator_one (μ := μ) hA).symm
  have hmono' := hmono
  rw [← hμA] at hmono'
  have : (∫ x, (ContinuousMap.ofClass f) x ∂μ) ≤ μ.real A := by
    change (∫ x, (fun x => (ContinuousMap.ofClass f) x) x ∂μ) ≤ μ.real A
    rw [hEq]
    exact hmono'
  simpa using this


end Measure

end

end ForMathlib
