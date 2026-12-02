import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.ConstantRegime.Coordinates.Direct.CubicReduction
import UniqueGames.ConstantRegime.Coordinates.Inactive.Boundary

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryCore

Low-level boundary-indicator infrastructure for the small-`lam` inactive-slice explicit-`ζ`
quadratic frontier.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Boundary-strip indicator for the inactive-slice explicit-`ζ` quadratic frontier. -/
def longCodePaperCoordinateInactiveBoundaryIndicator
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let B :=
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
  if B ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3) then 0 else 1

lemma longCodePaperCoordinateInactiveBoundaryIndicator_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    0 ≤ longCodePaperCoordinateInactiveBoundaryIndicator
      (q := q) (R := R) γ d k h lam x yr := by
  by_cases hB :
      longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
        ∈
      Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3)
  · unfold longCodePaperCoordinateInactiveBoundaryIndicator
    rw [ite_eq_left hB]
  · unfold longCodePaperCoordinateInactiveBoundaryIndicator
    rw [ite_eq_right hB]
    norm_num

lemma longCodePaperCoordinateInactiveBoundaryIndicator_le_one
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d k h lam x yr
      ≤
    1 := by
  by_cases hB :
      longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
        ∈
      Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3)
  · unfold longCodePaperCoordinateInactiveBoundaryIndicator
    rw [ite_eq_left hB]
    norm_num
  · unfold longCodePaperCoordinateInactiveBoundaryIndicator
    rw [ite_eq_right hB]

lemma longCodePaperCoordinateInactiveBoundaryMassIntegrand_eq_indicator_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBoundaryMassIntegrand
        (q := q) (R := R) γ d k h lam x yr
      =
    longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d k h lam x yr *
      longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  unfold longCodePaperCoordinateInactiveBoundaryMassIntegrand
    longCodePaperCoordinateInactiveBoundaryIndicator
  rfl

lemma measurable_longCodePaperCoordinateBase_splitAssemble_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Measurable
      (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
        longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) := by
  unfold longCodePaperCoordinateBase longCodePaperCoordinateBaseC
  refine Complex.continuous_re.measurable.comp ?_
  refine Finset.measurable_sum _ ?_
  intro β hβ
  let cβ : ℂ :=
    ((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) h β
  let dβ : ℂ :=
    Finset.prod
      (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
      (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)
  have hfactor :
      ∀ j ∈ Finset.univ.filter (fun j : Fin R => j.1 < k.1),
        Measurable (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
          longCodePaperGaussianFactor (q := q) (R := R) β j
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) := by
    intro j hj
    have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    have hjne : j ≠ k := ne_of_lt hjlt
    by_cases hβj : β j = 0
    · simp [longCodePaperGaussianFactor, hβj]
    · let a : LongCodePaperGaussianLabel q := ⟨β j, hβj⟩
      let s : longCodePaperGaussianInactiveIndex q R k := ⟨(j, a), hjne⟩
      have hsplit :
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
              ((longCodePaperGaussianEquiv q R) (j, a)))
            =
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            yr s) := by
        funext yr
        simpa using
          (longCodePaperGaussianSplitAssemble_apply_inactive'
            (q := q) (R := R) k (fun _ => 0) yr (j := j) hjne a)
      have hcoord :
          Measurable
            (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
              longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
                ((longCodePaperGaussianEquiv q R) (j, a))) := by
        rw [hsplit]
        exact
          (measurable_pi_apply s :
            Measurable
              (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
                yr s))
      have hcoordC :
          Measurable
            (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
              ((longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
                ((longCodePaperGaussianEquiv q R) (j, a))) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp hcoord
      simpa [a, longCodePaperGaussianFactor, hβj] using hcoordC
  have hprod :
      Measurable
        (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
          Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j =>
            longCodePaperGaussianFactor (q := q) (R := R) β j
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))) :=
    by
      simpa using
        (Finset.measurable_prod
          (s := Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (f := fun j (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) =>
            longCodePaperGaussianFactor (q := q) (R := R) β j
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
          hfactor)
  have hcβ : Measurable fun _ : longCodePaperGaussianInactiveIndex q R k → ℝ => cβ := measurable_const
  simpa [cβ, dβ, mul_assoc] using (hcβ.mul hprod).mul_const dβ

lemma measurable_longCodePaperCoordinateRestCoeffC_splitAssemble_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R) :
    Measurable
      (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
        longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) := by
  unfold longCodePaperCoordinateRestCoeffC
  let cβ : ℂ :=
    ((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) h β
  let dβ : ℂ :=
    Finset.prod
      (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
      (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)
  have hfactor :
      ∀ j ∈ Finset.univ.filter (fun j : Fin R => j.1 < k.1),
        Measurable (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
          longCodePaperGaussianFactor (q := q) (R := R) β j
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) := by
    intro j hj
    have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    have hjne : j ≠ k := ne_of_lt hjlt
    by_cases hβj : β j = 0
    · simp [longCodePaperGaussianFactor, hβj]
    · let a : LongCodePaperGaussianLabel q := ⟨β j, hβj⟩
      let s : longCodePaperGaussianInactiveIndex q R k := ⟨(j, a), hjne⟩
      have hsplit :
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
              ((longCodePaperGaussianEquiv q R) (j, a)))
            =
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            yr s) := by
        funext yr
        simpa using
          (longCodePaperGaussianSplitAssemble_apply_inactive'
            (q := q) (R := R) k (fun _ => 0) yr (j := j) hjne a)
      have hcoord :
          Measurable
            (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
              longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
                ((longCodePaperGaussianEquiv q R) (j, a))) := by
        rw [hsplit]
        exact
          (measurable_pi_apply s :
            Measurable
              (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
                yr s))
      have hcoordC :
          Measurable
            (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
              ((longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
                ((longCodePaperGaussianEquiv q R) (j, a))) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp hcoord
      simpa [a, longCodePaperGaussianFactor, hβj] using hcoordC
  have hprod :
      Measurable
        (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
          Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j =>
            longCodePaperGaussianFactor (q := q) (R := R) β j
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))) :=
    by
      simpa using
        (Finset.measurable_prod
          (s := Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (f := fun j (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) =>
            longCodePaperGaussianFactor (q := q) (R := R) β j
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
          hfactor)
  have hcβ : Measurable fun _ : longCodePaperGaussianInactiveIndex q R k → ℝ => cβ := measurable_const
  simpa [cβ, dβ, mul_assoc] using (hcβ.mul hprod).mul_const dβ

lemma measurable_longCodePaperCoordinateGaussianLabelCoeffC_splitAssemble_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R) :
    Measurable
      (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
        longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) := by
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  refine Finset.measurable_sum _ ?_
  intro β hβ
  exact measurable_longCodePaperCoordinateRestCoeffC_splitAssemble_zeroActive
    (q := q) (R := R) γ k h β x

lemma measurable_longCodePaperCoordinateInactiveBoundaryIndicator
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (x : LongCodePoint q R) :
    Measurable
      (longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d k h lam x) := by
  classical
  let B : (longCodePaperGaussianInactiveIndex q R k → ℝ) → ℝ := fun yr =>
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
  have hB_meas : Measurable B :=
    measurable_longCodePaperCoordinateBase_splitAssemble_zeroActive
      (q := q) (R := R) γ d k h x
  have hS :
      MeasurableSet
        {yr : longCodePaperGaussianInactiveIndex q R k → ℝ |
          B yr ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3)} := by
    exact hB_meas isOpen_Ioo.measurableSet
  change Measurable
    (fun yr =>
      if B yr ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3) then 0 else 1)
  exact Measurable.ite hS measurable_const measurable_const

lemma measurable_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Measurable
      (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
        longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) := by
  unfold longCodePaperCoordinateActiveLabelNormSqMass
  refine Finset.measurable_sum _ ?_
  intro a ha
  have hcoeff :=
    measurable_longCodePaperCoordinateGaussianLabelCoeffC_splitAssemble_zeroActive
      (q := q) (R := R) γ d k h a x
  change
    Measurable
      (Complex.normSq ∘ fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
        longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
  exact Complex.continuous_normSq.measurable.comp hcoeff

lemma longCodePaperCoordinateActiveLabelNormSqMass_rpow_threeHalves_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    0 ≤
      (longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ) := by
  exact Real.rpow_nonneg
    (longCodePaperCoordinateActiveLabelNormSqMass_nonneg
      (q := q) (R := R) γ d k h x z) _

lemma memLp_three_longCodePaperCoordinateInactiveBoundaryIndicator
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ) (x : LongCodePoint q R) :
    MeasureTheory.MemLp
      (fun yr =>
        longCodePaperCoordinateInactiveBoundaryIndicator
          (q := q) (R := R) γ d i h lam x yr)
      (ENNReal.ofReal (3 : ℝ))
      (Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)) := by
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
  refine MeasureTheory.MemLp.of_bound (μ := μr) ?_ 1 ?_
  · exact
      (measurable_longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d i h lam x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall ?_
    intro yr
    have hnonneg :=
      longCodePaperCoordinateInactiveBoundaryIndicator_nonneg
        (q := q) (R := R) γ d i h lam x yr
    have hle :=
      longCodePaperCoordinateInactiveBoundaryIndicator_le_one
        (q := q) (R := R) γ d i h lam x yr
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle

lemma longCodePaperCoordinateInactiveBoundaryIndicator_pow_three_eq_self
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ) (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    (longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d i h lam x yr) ^ (3 : ℝ)
      =
    longCodePaperCoordinateInactiveBoundaryIndicator
      (q := q) (R := R) γ d i h lam x yr := by
  by_cases hB :
      longCodePaperCoordinateBase (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
        ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3)
  · have h0 :
      longCodePaperCoordinateInactiveBoundaryIndicator
          (q := q) (R := R) γ d i h lam x yr
        = 0 := by
      unfold longCodePaperCoordinateInactiveBoundaryIndicator
      exact ite_eq_left hB
    rw [h0]
    exact Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)
  · have h1 :
      longCodePaperCoordinateInactiveBoundaryIndicator
          (q := q) (R := R) γ d i h lam x yr
        = 1 := by
      unfold longCodePaperCoordinateInactiveBoundaryIndicator
      exact ite_eq_right hB
    rw [h1]
    exact Real.one_rpow (3 : ℝ)

end

end UniqueGames.ConstantRegime
