import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Regular
import ForMathlib.MeasureTheory.RegularBumpApprox
import ForMathlib.Topology.MetricSpace.DisjointBumps

/-!
# Disjoint bump approximation of finitely many indicators in `L¹`

For a finite regular measure `μ` on a locally compact metric space and finitely many
pairwise-disjoint measurable sets `A i`, each indicator `1_{A i}` can be approximated in `L¹(μ)`
to within any `ε > 0` by a compactly supported continuous `φ i` with values in `[0, 1]`, such
that the `tsupport`s of the `φ i` are pairwise disjoint
(`exists_cc_Icc_integral_abs_indicator_sub_le_pairwiseDisjoint`).

The construction is:
1. choose compact `K i ⊆ A i` with `μ (A i \ K i)` small (inner regularity);
2. choose open `U i ⊇ A i` with `μ (U i \ A i)` small (outer regularity);
3. build disjoint-support bumps `φ i` with `φ i = 1` on `K i` and `tsupport φ i ⊆ U i`;
4. bound `∫ |1_{A i} - φ i| ≤ μ (A i \ K i) + μ (U i \ A i)`
   (`integral_abs_indicator_one_sub_cc_le_of_isCompact_isOpen`).
-/

namespace ForMathlib

open scoped BigOperators

noncomputable section

namespace Measure

open _root_.MeasureTheory Topology _root_.Metric Set
open scoped CompactlySupported

variable {ι X : Type*} [PseudoMetricSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [LocallyCompactSpace X] in
/-- If `K` is compact, `U` open, `A ⊆ U` measurable, and `φ` is a compactly supported continuous
function with values in `[0, 1]`, equal to `1` on `K` and with `tsupport φ ⊆ U`, then
`∫ |1_A - φ| dμ ≤ μ (A \ K) + μ (U \ A)`. -/
lemma integral_abs_indicator_one_sub_cc_le_of_isCompact_isOpen
    (μ : Measure X) [IsFiniteMeasure μ]
    {A K U : Set X} (hA : MeasurableSet A)
    (hK : IsCompact K)
    (hU : IsOpen U) (hAU : A ⊆ U)
    (φ : C_c(X, ℝ))
    (hφIcc : ∀ x, φ.toContinuousMap x ∈ Set.Icc (0 : ℝ) 1)
    (hφK : ∀ x ∈ K, φ.toContinuousMap x = 1)
    (hφsupp : tsupport φ.toContinuousMap ⊆ U) :
    (∫ x, |(A.indicator (fun _ : X => (1 : ℝ)) x) - φ.toContinuousMap x| ∂μ)
      ≤ μ.real (A \ K) + μ.real (U \ A) := by
  -- pointwise bound by `1_{A\K} + 1_{U\A}`
  have hφ0 : ∀ x, x ∉ U → φ.toContinuousMap x = 0 := by
    intro x hxU
    have hxTs : x ∉ tsupport (φ : X → ℝ) := by
      intro hxTs
      exact hxU (hφsupp hxTs)
    simpa using (ForMathlib.Cc.eq_zero_of_notMem_tsupport (f := φ) (x := x) hxTs)
  have hpoint :
      (fun x : X => |(A.indicator (fun _ : X => (1 : ℝ)) x) - φ.toContinuousMap x|) ≤
        fun x : X =>
          (A \ K).indicator (fun _ : X => (1 : ℝ)) x + (U \ A).indicator (fun _ : X => (1 : ℝ)) x := by
    intro x
    by_cases hxU : x ∈ U
    · by_cases hxA : x ∈ A
      · by_cases hxK : x ∈ K
        · -- on `K`: both sides are `0`
          have hφx : φ.toContinuousMap x = 1 := hφK x hxK
          have hAx : (A.indicator (fun _ : X => (1 : ℝ)) x) = (1 : ℝ) := by
            simp [Set.indicator_of_mem, hxA]
          simp [hφx, hxK, hxA, hxU]
        · -- on `A \ K`: RHS is `1`
          have hAx : (A.indicator (fun _ : X => (1 : ℝ)) x) = (1 : ℝ) := by
            simp [Set.indicator_of_mem, hxA]
          have hφx : φ.toContinuousMap x ∈ Set.Icc (0 : ℝ) 1 := hφIcc x
          have hle : |(1 : ℝ) - φ.toContinuousMap x| ≤ 1 :=
            SignedRMK.abs_one_sub_le_one_of_mem_Icc (t := φ.toContinuousMap x) hφx
          -- `x ∈ A \ K` so the first indicator is `1`.
          have hxAK : x ∈ A \ K := ⟨hxA, hxK⟩
          have hxUA : x ∉ U \ A := by
            intro hx
            exact hx.2 hxA
          simpa [hAx, Set.indicator_of_mem, hxAK, Set.indicator_of_notMem, hxUA, add_zero] using hle
      · -- `x ∈ U \ A`: LHS is `|φ x|` and RHS is `1`
        have hxUA : x ∈ U \ A := ⟨hxU, hxA⟩
        have hAx : (A.indicator (fun _ : X => (1 : ℝ)) x) = (0 : ℝ) := by
          simp [Set.indicator_of_notMem, hxA]
        have hφx : φ.toContinuousMap x ∈ Set.Icc (0 : ℝ) 1 := hφIcc x
        have habs : |φ.toContinuousMap x| ≤ 1 := by
          -- `0 ≤ φ ≤ 1`
          refine abs_le.2 ?_
          constructor <;> linarith [hφx.1, hφx.2]
        have hxAK : x ∉ A \ K := by
          intro hx
          exact hxA hx.1
        simpa [hAx, Set.indicator_of_mem, hxUA, Set.indicator_of_notMem, hxAK, zero_add, sub_eq_add_neg, abs_neg] using habs
    · -- outside `U`, `φ x = 0` and `A ⊆ U`, so both sides are `0`
      have hxA : x ∉ A := by
        intro hxA
        exact hxU (hAU hxA)
      have hφx : φ.toContinuousMap x = 0 := hφ0 x hxU
      have hxAK : x ∉ A \ K := by
        intro hx
        exact hxA hx.1
      have hxUA : x ∉ U \ A := by
        intro hx
        exact hxU hx.1
      simp [Set.indicator_of_notMem, hxA, hφx, hxAK, hxUA]
  -- integrate and split
  have hInt1 : Integrable (fun x : X => (A \ K).indicator (fun _ : X => (1 : ℝ)) x) μ := by
    simpa using
      (Integrable.indicator (s := (A \ K)) (μ := μ) (integrable_const (c := (1 : ℝ)))
        (hA.diff hK.measurableSet))
  have hInt2 : Integrable (fun x : X => (U \ A).indicator (fun _ : X => (1 : ℝ)) x) μ := by
    simpa using
      (Integrable.indicator (s := (U \ A)) (μ := μ) (integrable_const (c := (1 : ℝ)))
        (hU.measurableSet.diff hA))
  have hIntRHS : Integrable (fun x : X =>
      (A \ K).indicator (fun _ : X => (1 : ℝ)) x + (U \ A).indicator (fun _ : X => (1 : ℝ)) x) μ :=
    hInt1.add hInt2
  have hIntLHS : Integrable (fun x : X =>
      |(A.indicator (fun _ : X => (1 : ℝ)) x) - φ.toContinuousMap x|) μ := by
    refine Integrable.mono' hIntRHS ?_ ?_
    · refine (Measurable.aestronglyMeasurable ?_)
      have hmeas :
          Measurable (fun x : X => (A.indicator (fun _ : X => (1 : ℝ)) x) - φ.toContinuousMap x) :=
        (measurable_const.indicator hA).sub φ.continuous.measurable
      change Measurable (norm ∘ fun x : X =>
        (A.indicator (fun _ : X => (1 : ℝ)) x) - φ.toContinuousMap x)
      exact measurable_norm.comp hmeas
    · exact MeasureTheory.ae_of_all μ (fun x => by
        have := hpoint x
        simpa [Real.norm_eq_abs] using this)
  have hmono :
      (∫ x, |(A.indicator (fun _ : X => (1 : ℝ)) x) - φ.toContinuousMap x| ∂μ)
        ≤ ∫ x, ((A \ K).indicator (fun _ : X => (1 : ℝ)) x +
          (U \ A).indicator (fun _ : X => (1 : ℝ)) x) ∂μ :=
    integral_mono hIntLHS hIntRHS hpoint
  have hIntAK : (∫ x, (A \ K).indicator (fun _ : X => (1 : ℝ)) x ∂μ) = μ.real (A \ K) := by
    change (∫ x, (A \ K).indicator (1 : X → ℝ) x ∂μ) = μ.real (A \ K)
    simpa [Measure.real, measureReal_def] using
      (integral_indicator_one (μ := μ) (hA.diff hK.measurableSet))
  have hIntUA : (∫ x, (U \ A).indicator (fun _ : X => (1 : ℝ)) x ∂μ) = μ.real (U \ A) := by
    change (∫ x, (U \ A).indicator (1 : X → ℝ) x ∂μ) = μ.real (U \ A)
    simpa [Measure.real, measureReal_def] using
      (integral_indicator_one (μ := μ) (hU.measurableSet.diff hA))
  calc
    (∫ x, |(A.indicator (fun _ : X => (1 : ℝ)) x) - φ.toContinuousMap x| ∂μ)
        ≤ ∫ x, ((A \ K).indicator (fun _ : X => (1 : ℝ)) x +
            (U \ A).indicator (fun _ : X => (1 : ℝ)) x) ∂μ := hmono
    _ = μ.real (A \ K) + μ.real (U \ A) := by
          simp [integral_add hInt1 hInt2, hIntAK, hIntUA]

/-- For a finite regular measure and finitely many pairwise-disjoint measurable sets `A i`
(`i ∈ t`), and any `ε > 0`, there are compactly supported continuous `φ i` with values in
`[0, 1]`, with `∫ |1_{A i} - φ i| dμ ≤ ε` for each `i ∈ t`, and with pairwise-disjoint
`tsupport`s. -/
theorem exists_cc_Icc_integral_abs_indicator_sub_le_pairwiseDisjoint
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    {t : Finset ι} (A : ι → Set X) (hA : ∀ i ∈ t, MeasurableSet (A i))
    (hdisj : (t : Set ι).Pairwise (fun i j => Disjoint (A i) (A j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → C_c(X, ℝ),
      (∀ i ∈ t, (∀ x, (φ i).toContinuousMap x ∈ Set.Icc (0 : ℝ) 1)) ∧
      (∀ i ∈ t, (∫ x, |(A i).indicator (fun _ : X => (1 : ℝ)) x - (φ i).toContinuousMap x| ∂μ) ≤ ε) ∧
      (t : Set ι).Pairwise (fun i j =>
        Disjoint (tsupport (φ i).toContinuousMap) (tsupport (φ j).toContinuousMap)) := by
  classical
  -- Split `ε` across the finite family.
  let N : ℝ := t.card
  have hNpos : 0 < N + 1 := by linarith [show (0 : ℝ) ≤ N by positivity]
  let εi : ℝ := ε / (2 * (N + 1))
  have hεi : 0 < εi := by
    have : 0 < 2 * (N + 1) := by nlinarith
    exact div_pos hε this
  -- Choose compacts `K0 i hi ⊆ A i` with small `μ (A i \ K0 i hi)`.
  choose K0 hK0A hK0c hμAK0 using fun i hi =>
    exists_isCompact_subset_measure_diff_lt_ofReal (X := X) (μ := μ) (hA i hi) hεi
  -- Choose opens `U0 i hi ⊇ A i` with small `μ (U0 i hi \ A i)`.
  choose U0 hAU0 hU0open hμUA0 using fun i hi =>
    (MeasurableSet.exists_isOpen_sdiff_lt (μ := μ) (hA i hi) (measure_ne_top μ (A i))
      (ε := ENNReal.ofReal εi) (by
        simp [ENNReal.ofReal_eq_zero, not_le_of_gt hεi]))
  -- Turn the dependent choices into total functions (only values on `t` matter).
  let K : ι → Set X := fun i => if hi : i ∈ t then K0 i hi else ∅
  let U : ι → Set X := fun i => if hi : i ∈ t then U0 i hi else ∅
  have hKA : ∀ i ∈ t, K i ⊆ A i := by
    intro i hi
    simpa [K, hi] using (hK0A i hi)
  have hKc : ∀ i ∈ t, IsCompact (K i) := by
    intro i hi
    simpa [K, hi] using (hK0c i hi)
  have hμAK : ∀ i ∈ t, μ (A i \ K i) < ENNReal.ofReal εi := by
    intro i hi
    simpa [K, hi] using (hμAK0 i hi)
  have hAU : ∀ i ∈ t, A i ⊆ U i := by
    intro i hi
    simpa [U, hi] using (hAU0 i hi)
  have hUopen : ∀ i ∈ t, IsOpen (U i) := by
    intro i hi
    simpa [U, hi] using (hU0open i hi)
  have hμUA : ∀ i ∈ t, μ (U i \ A i) < ENNReal.ofReal εi := by
    intro i hi
    simpa [U, hi] using (hμUA0 i hi)
  -- Disjointness of the compacts on `t`.
  have hKdisj : (t : Set ι).Pairwise (fun i j => Disjoint (K i) (K j)) := by
    intro i hi j hj hij
    refine (hdisj hi hj hij).mono (hKA i hi) (hKA j hj)
  -- Build disjoint bumps `φ i = 1` on `K i`, supported in `U i`.
  rcases exists_cc_oneOn_isCompact_tsupport_subset_pairwiseDisjoint (t := t)
      (K := K) (V := U) (hKc := hKc) (hVopen := hUopen)
      (hKV := fun i hi => (hKA i hi).trans (hAU i hi)) (hdisj := hKdisj) with
    ⟨φ, hφK, hφsupp, hφIcc, hφdisj⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro i hi
    exact hφIcc i hi
  · intro i hi
    -- Use the integral bound lemma with `K i ⊆ A i ⊆ U i`.
    have hAmeas : MeasurableSet (A i) := hA i hi
    have hKi : IsCompact (K i) := hKc i hi
    have hUi : IsOpen (U i) := hUopen i hi
    have hKAi : K i ⊆ A i := hKA i hi
    have hAUi : A i ⊆ U i := hAU i hi
    have hbound :=
      integral_abs_indicator_one_sub_cc_le_of_isCompact_isOpen (X := X) (μ := μ)
        (A := A i) (K := K i) (U := U i) hAmeas hKi hUi hAUi (φ i)
        (hφIcc i hi) (hφK i hi) (hφsupp i hi)
    -- convert `ENNReal` bounds to `ℝ` bounds
    have hμAK_real : μ.real (A i \ K i) < εi := by
      have := ENNReal.toReal_lt_of_lt_ofReal (hμAK i hi)
      simpa [Measure.real, measureReal_def] using this
    have hμUA_real : μ.real (U i \ A i) < εi := by
      have := ENNReal.toReal_lt_of_lt_ofReal (hμUA i hi)
      simpa [Measure.real, measureReal_def] using this
    have hsum : μ.real (A i \ K i) + μ.real (U i \ A i) < 2 * εi := by
      have hsum' : μ.real (A i \ K i) + μ.real (U i \ A i) < εi + εi :=
        add_lt_add hμAK_real hμUA_real
      have : εi + εi = 2 * εi := by ring
      simpa [this] using hsum'
    have h2εi : 2 * εi ≤ ε := by
      -- `2 * (ε / (2 * (N + 1))) ≤ ε`
      have hε0 : 0 ≤ ε := le_of_lt hε
      have hN0 : (0 : ℝ) ≤ N := by
        dsimp [N]
        exact_mod_cast (Nat.zero_le t.card)
      have hN1 : 1 ≤ N + 1 := by linarith
      -- `ε / (N+1) ≤ ε`
      have : ε / (N + 1) ≤ ε := div_le_self hε0 hN1
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      have hrewrite : 2 * εi = ε / (N + 1) := by
        unfold εi
        calc
          2 * (ε / (2 * (N + 1))) = (2 * ε) / (2 * (N + 1)) := by
            simpa [mul_assoc] using (mul_div_assoc 2 ε (2 * (N + 1))).symm
          _ = ε / (N + 1) := by
            simpa [mul_assoc] using (mul_div_mul_left ε (N + 1) (c := (2 : ℝ)) h2)
      simpa [hrewrite] using this
    have hsum_le : μ.real (A i \ K i) + μ.real (U i \ A i) ≤ ε :=
      le_trans hsum.le h2εi
    exact le_trans hbound hsum_le
  · exact hφdisj

end Measure

end

end ForMathlib
