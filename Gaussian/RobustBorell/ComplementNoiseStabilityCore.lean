import Gaussian.Borell.J.Basic
import Gaussian.Measure.Mean
import Gaussian.Bivariate.Properties
import Gaussian.Measure.Basic
import Gaussian.Bivariate.Product

/-!
# Complement identities for the bivariate Gaussian and `borellJ`

Symmetry identities for orthants of the bivariate Gaussian with correlation `ρ`, the mean of
`1 - f`, and the complement identity `J(1-u, 1-v; ρ) = 1 - u - v + J(u, v; ρ)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- Central symmetry of the bivariate Gaussian: `P(X ≥ a, Y ≥ b) = P(X ≤ -a, Y ≤ -b)`. -/
lemma bivariateGaussian_Ici_prod_Ici_eq_Iic_neg_prod_Iic_neg
    (ρ a b : ℝ) :
    (bivariateGaussian ρ).real (Set.Ici a ×ˢ Set.Ici b) =
      (bivariateGaussian ρ).real (Set.Iic (-a) ×ˢ Set.Iic (-b)) := by
  have hmap : (bivariateGaussian ρ).map Gaussian.negBoth = bivariateGaussian ρ :=
    bivariateGaussian_map_negBoth (ρ := ρ)
  have hpre :
      Gaussian.negBoth ⁻¹' (Set.Ici a ×ˢ Set.Ici b) = Set.Iic (-a) ×ˢ Set.Iic (-b) := by
    ext p
    rcases p with ⟨x, y⟩
    simp [Gaussian.negBoth]
    constructor
    · intro hp
      constructor <;> linarith
    · intro hp
      constructor <;> linarith
  have hμ :
      bivariateGaussian ρ (Set.Ici a ×ˢ Set.Ici b) =
        bivariateGaussian ρ (Set.Iic (-a) ×ˢ Set.Iic (-b)) := by
    calc
      bivariateGaussian ρ (Set.Ici a ×ˢ Set.Ici b) =
          (Measure.map Gaussian.negBoth (bivariateGaussian ρ)) (Set.Ici a ×ˢ Set.Ici b) := by
            simp [hmap]
      _ = bivariateGaussian ρ (Gaussian.negBoth ⁻¹' (Set.Ici a ×ˢ Set.Ici b)) := by
            rw [MeasureTheory.Measure.map_apply measurable_negBoth
              (measurableSet_Ici.prod measurableSet_Ici)]
      _ = bivariateGaussian ρ (Set.Iic (-a) ×ˢ Set.Iic (-b)) := by
            rw [hpre]
  simpa [MeasureTheory.Measure.real] using congrArg ENNReal.toReal hμ

/-- For `0 < ρ < 1`, open and closed upper orthants have the same bivariate Gaussian measure,
since the lines `x = a` and `y = b` are null. -/
lemma bivariateGaussian_Ioi_prod_Ioi_eq_Ici_prod_Ici
    (ρ a b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).real (Set.Ioi a ×ˢ Set.Ioi b) =
      (bivariateGaussian ρ).real (Set.Ici a ×ˢ Set.Ici b) := by
  let Uo : Set (ℝ × ℝ) := Set.Ioi a ×ˢ Set.Ioi b
  let Uc : Set (ℝ × ℝ) := Set.Ici a ×ˢ Set.Ici b
  have h_subset : Uo ⊆ Uc := by
    intro p hp
    rcases p with ⟨x, y⟩
    change a < x ∧ b < y at hp
    change a ≤ x ∧ b ≤ y
    exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hA0 :
      (bivariateGaussian ρ).real ({a} ×ˢ (Set.univ : Set ℝ)) = 0 := by
    have hEq : {a} ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' ({a} : Set ℝ) := by
      ext p
      rcases p with ⟨x, y⟩
      simp
    rw [hEq, ← MeasureTheory.map_measureReal_apply measurable_fst (measurableSet_singleton a)]
    rw [show Measure.map Prod.fst (bivariateGaussian ρ) = ProbabilityTheory.gaussianReal 0 1 by
      simpa [MeasureTheory.Measure.fst] using (bivariateGaussian_fst_marginal (ρ := ρ))]
    simp [MeasureTheory.Measure.real, gaussianReal_std_measure_singleton]
  have hB0 :
      (bivariateGaussian ρ).real ((Set.univ : Set ℝ) ×ˢ {b}) = 0 := by
    have hEq : (Set.univ : Set ℝ) ×ˢ {b} = Prod.snd ⁻¹' ({b} : Set ℝ) := by
      ext p
      rcases p with ⟨x, y⟩
      simp
    rw [hEq, ← MeasureTheory.map_measureReal_apply measurable_snd (measurableSet_singleton b)]
    rw [show Measure.map Prod.snd (bivariateGaussian ρ) = ProbabilityTheory.gaussianReal 0 1 by
      simpa [MeasureTheory.Measure.snd] using
        (bivariateGaussian_snd_marginal (ρ := ρ) (by
          rw [abs_of_pos hρ.1]
          exact hρ.2.le))]
    simp [MeasureTheory.Measure.real, gaussianReal_std_measure_singleton]
  have hAline0 :
      (bivariateGaussian ρ).real ({a} ×ˢ Set.Ici b) = 0 := by
    have hle :
        (bivariateGaussian ρ).real ({a} ×ˢ Set.Ici b) ≤
          (bivariateGaussian ρ).real ({a} ×ˢ (Set.univ : Set ℝ)) :=
      MeasureTheory.measureReal_mono
        (by
          intro p hp
          rcases p with ⟨x, y⟩
          exact ⟨hp.1, Set.mem_univ y⟩)
        (MeasureTheory.measure_ne_top _ _)
    rw [hA0] at hle
    exact le_antisymm hle MeasureTheory.measureReal_nonneg
  have hBline0 :
      (bivariateGaussian ρ).real (Set.Ici a ×ˢ {b}) = 0 := by
    have hle :
        (bivariateGaussian ρ).real (Set.Ici a ×ˢ {b}) ≤
          (bivariateGaussian ρ).real ((Set.univ : Set ℝ) ×ˢ {b}) :=
      MeasureTheory.measureReal_mono
        (by
          intro p hp
          rcases p with ⟨x, y⟩
          exact ⟨Set.mem_univ x, hp.2⟩)
        (MeasureTheory.measure_ne_top _ _)
    rw [hB0] at hle
    exact le_antisymm hle MeasureTheory.measureReal_nonneg
  have h_diff_subset :
      Uc \ Uo ⊆ ({a} ×ˢ Set.Ici b) ∪ (Set.Ici a ×ˢ {b}) := by
    intro p hp
    rcases p with ⟨x, y⟩
    rcases hp with ⟨hpUc, hpNotUo⟩
    by_cases hx : x = a
    · exact Or.inl ⟨hx, hpUc.2⟩
    · have hx_gt : a < x := lt_of_le_of_ne hpUc.1 (Ne.symm hx)
      have hy_eq : y = b := by
        by_cases hy : y = b
        · exact hy
        · have hy_gt : b < y := lt_of_le_of_ne hpUc.2 (Ne.symm hy)
          exact False.elim (hpNotUo ⟨hx_gt, hy_gt⟩)
      exact Or.inr ⟨hpUc.1, hy_eq⟩
  have h_diff_null :
      (bivariateGaussian ρ).real (Uc \ Uo) = 0 := by
    have hle_union :
        (bivariateGaussian ρ).real (Uc \ Uo) ≤
          (bivariateGaussian ρ).real (({a} ×ˢ Set.Ici b) ∪ (Set.Ici a ×ˢ {b})) :=
      MeasureTheory.measureReal_mono h_diff_subset (MeasureTheory.measure_ne_top _ _)
    have hle_zero :
        (bivariateGaussian ρ).real (({a} ×ˢ Set.Ici b) ∪ (Set.Ici a ×ˢ {b})) ≤ 0 := by
      calc
        (bivariateGaussian ρ).real (({a} ×ˢ Set.Ici b) ∪ (Set.Ici a ×ˢ {b}))
            ≤ (bivariateGaussian ρ).real ({a} ×ˢ Set.Ici b) +
                (bivariateGaussian ρ).real (Set.Ici a ×ˢ {b}) :=
              MeasureTheory.measureReal_union_le _ _
        _ = 0 := by rw [hAline0, hBline0]; ring
    exact le_antisymm (le_trans hle_union hle_zero) MeasureTheory.measureReal_nonneg
  have h_union : Uc = Uo ∪ (Uc \ Uo) := by
    exact (Set.union_sdiff_cancel h_subset).symm
  apply le_antisymm
  · exact MeasureTheory.measureReal_mono h_subset (MeasureTheory.measure_ne_top _ _)
  · calc
      (bivariateGaussian ρ).real Uc = (bivariateGaussian ρ).real (Uo ∪ (Uc \ Uo)) := by
        rw [← h_union]
      _ ≤ (bivariateGaussian ρ).real Uo + (bivariateGaussian ρ).real (Uc \ Uo) :=
        MeasureTheory.measureReal_union_le _ _
      _ = (bivariateGaussian ρ).real Uo := by
        rw [h_diff_null]
        ring

namespace OneFunc

/-- If `f` is measurable with values in `(0,1)` and has Gaussian mean `1/2`, so does `1 - f`. -/
lemma gaussianMean_one_sub_eq_half_of_mean_half
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = (1 / 2 : ℝ)) :
    gaussianMean n (fun x => 1 - f x) = (1 / 2 : ℝ) := by
  have hf_int : MeasureTheory.Integrable f (gaussianPi n) := by
    exact integrable_of_measurable_range01 (n := n) (f := f) hf_meas
      (by
        intro x
        have hx := hf_strict x
        constructor <;> linarith)
  have hsub :
      (∫ x : Fin n → ℝ, (1 - f x) ∂(gaussianPi n)) =
        (∫ _ : Fin n → ℝ, (1 : ℝ) ∂(gaussianPi n)) - ∫ x, f x ∂(gaussianPi n) := by
    simpa using (MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hf_int)
  have h_mean' : ∫ x : Fin n → ℝ, f x ∂(gaussianPi n) = (1 / 2 : ℝ) := by
    simpa [gaussianMean] using h_mean
  have hgoal : ∫ x : Fin n → ℝ, (1 - f x) ∂(gaussianPi n) = (1 / 2 : ℝ) := by
    rw [hsub, h_mean']
    simp [gaussianPi]
    ring
  simpa [gaussianMean] using hgoal

/-- Inclusion–exclusion for the upper orthant, for `0 < ρ < 1`:
`P(X ≥ a, Y ≥ b) = 1 - P(X ≤ a) - P(Y ≤ b) + P(X ≤ a, Y ≤ b)`. -/
lemma bivariateGaussian_Ici_prod_Ici_eq_one_sub_marginals_add_Iic_prod_Iic
    (ρ a b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).real (Set.Ici a ×ˢ Set.Ici b) =
      1
        - (bivariateGaussian ρ).real (Set.Iic a ×ˢ (Set.univ : Set ℝ))
        - (bivariateGaussian ρ).real ((Set.univ : Set ℝ) ×ˢ Set.Iic b)
        + (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b) := by
  let U : Set (ℝ × ℝ) := Set.Ioi a ×ˢ Set.Ioi b
  let A : Set (ℝ × ℝ) := Set.Iic a ×ˢ (Set.univ : Set ℝ)
  let B : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Iic b
  have hU_meas : MeasurableSet U := measurableSet_Ioi.prod measurableSet_Ioi
  have hCompl : Uᶜ = A ∪ B := by
    ext p
    rcases p with ⟨x, y⟩
    constructor
    · intro hp
      by_cases hx : x ≤ a
      · exact Or.inl ⟨hx, Set.mem_univ _⟩
      · have hx' : a < x := by linarith
        have hy : y ≤ b := by
          by_cases hy : y ≤ b
          · exact hy
          · have hy' : b < y := by linarith
            exact False.elim (hp ⟨hx', hy'⟩)
        exact Or.inr ⟨Set.mem_univ _, hy⟩
    · intro hp
      rcases hp with hp | hp
      · intro hU
        have hU' : a < x ∧ b < y := by
          simpa [U] using hU
        exact (not_lt_of_ge hp.1 hU'.1).elim
      · intro hU
        have hU' : a < x ∧ b < y := by
          simpa [U] using hU
        exact (not_lt_of_ge hp.2 hU'.2).elim
  have hInter : A ∩ B = Set.Iic a ×ˢ Set.Iic b := by
    ext p
    rcases p with ⟨x, y⟩
    simp [A, B]
  have hProb :
      (bivariateGaussian ρ).real U + (bivariateGaussian ρ).real Uᶜ = 1 := by
    simpa [MeasureTheory.probReal_univ] using
      (MeasureTheory.measureReal_add_measureReal_compl
        (μ := bivariateGaussian ρ) (s := U) hU_meas)
  have hInclExcl :
      (bivariateGaussian ρ).real (A ∪ B) +
          (bivariateGaussian ρ).real (A ∩ B) =
        (bivariateGaussian ρ).real A + (bivariateGaussian ρ).real B := by
    simpa using
      (measureReal_union_add_inter₀ (μ := bivariateGaussian ρ)
        (s := A) (t := B) (MeasurableSet.univ.prod measurableSet_Iic).nullMeasurableSet
        (measure_ne_top _ _) (measure_ne_top _ _))
  have hOpenClosed :
      (bivariateGaussian ρ).real U =
        (bivariateGaussian ρ).real (Set.Ici a ×ˢ Set.Ici b) :=
    bivariateGaussian_Ioi_prod_Ioi_eq_Ici_prod_Ici ρ a b hρ
  rw [hOpenClosed, hCompl] at hProb
  rw [hInter] at hInclExcl
  linarith

/-- The complement identity `J(1 - u, 1 - v; ρ) = 1 - u - v + J(u, v; ρ)` for `u, v ∈ (0,1)` and
`0 < ρ < 1`. -/
lemma borellJ_one_sub_one_sub_of_strict
    {u v ρ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hu : 0 < u ∧ u < 1)
    (hv : 0 < v ∧ v < 1) :
    borellJ (1 - u) (1 - v) ρ = 1 - u - v + borellJ u v ρ := by
  have hu' : 0 < 1 - u ∧ 1 - u < 1 := by
    constructor <;> linarith
  have hv' : 0 < 1 - v ∧ 1 - v < 1 := by
    constructor <;> linarith
  have hqU : stdNormalQuantile (1 - u) = -stdNormalQuantile u := by
    exact stdNormalQuantile_one_sub u hu.1 hu.2
  have hqV : stdNormalQuantile (1 - v) = -stdNormalQuantile v := by
    exact stdNormalQuantile_one_sub v hv.1 hv.2
  have hUpper :
      (bivariateGaussian ρ).real
          (Set.Ici (stdNormalQuantile u) ×ˢ Set.Ici (stdNormalQuantile v)) =
        1 - u - v +
          (bivariateGaussian ρ).real
            (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v)) := by
    have hbase :=
      bivariateGaussian_Ici_prod_Ici_eq_one_sub_marginals_add_Iic_prod_Iic
        (ρ := ρ) (a := stdNormalQuantile u) (b := stdNormalQuantile v) hρ
    have hfst : (bivariateGaussian ρ).real
        (Set.Iic (stdNormalQuantile u) ×ˢ (Set.univ : Set ℝ)) = u := by
      rw [bivariateGaussian_halfspace_fst_Iic ρ (stdNormalQuantile u)]
      exact stdNormalQuantile_spec u hu.1 hu.2
    have hsnd : (bivariateGaussian ρ).real
        ((Set.univ : Set ℝ) ×ˢ Set.Iic (stdNormalQuantile v)) = v := by
      rw [bivariateGaussian_halfspace_snd_Iic ρ (stdNormalQuantile v) hρ]
      exact stdNormalQuantile_spec v hv.1 hv.2
    rw [hfst, hsnd] at hbase
    exact hbase
  have hmain :
      (bivariateGaussian ρ).real
          (Set.Iic (stdNormalQuantile (1 - u)) ×ˢ Set.Iic (stdNormalQuantile (1 - v))) =
        1 - u - v +
          (bivariateGaussian ρ).real
            (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v)) := by
    rw [hqU, hqV]
    calc
      (bivariateGaussian ρ).real
          (Set.Iic (-stdNormalQuantile u) ×ˢ Set.Iic (-stdNormalQuantile v)) =
        (bivariateGaussian ρ).real
          (Set.Ici (stdNormalQuantile u) ×ˢ Set.Ici (stdNormalQuantile v)) := by
            symm
            exact bivariateGaussian_Ici_prod_Ici_eq_Iic_neg_prod_Iic_neg
              ρ (stdNormalQuantile u) (stdNormalQuantile v)
      _ = 1 - u - v +
            (bivariateGaussian ρ).real
              (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v)) := hUpper
  have hu0 : ¬ u ≤ 0 := not_le.mpr hu.1
  have hv0 : ¬ v ≤ 0 := not_le.mpr hv.1
  have hu1 : ¬ 1 ≤ u := not_le.mpr hu.2
  have hv1 : ¬ 1 ≤ v := not_le.mpr hv.2
  have hu0' : ¬ (1 - u) ≤ 0 := not_le.mpr hu'.1
  have hv0' : ¬ (1 - v) ≤ 0 := not_le.mpr hv'.1
  have hu1' : ¬ 1 ≤ 1 - u := not_le.mpr hu'.2
  have hv1' : ¬ 1 ≤ 1 - v := not_le.mpr hv'.2
  simpa [borellJ, hu0, hv0, hu1, hv1, hu0', hv0', hu1', hv1'] using hmain

end OneFunc

end

end Gaussian.RobustBorell
