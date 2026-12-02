import Gaussian.RobustBorell.Halfspace.Complement
import Gaussian.RobustBorell.Epigraph.Complement
import Gaussian.RobustBorell.Halfspace.ComplementCDF
import Gaussian.RobustBorell.Halfspace.FlipHead
import Gaussian.RobustBorell.Epigraph.FlipHead
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.RobustBorell.NearOpt.Defs
import Gaussian.RobustBorell.Halfspace.ShiftZero
import Gaussian.Halfspace.StrictNonstrict

/-!
# Zero-shift affine CDF approximation: positive head coefficient

Let `0 < f < 1` and let `H = {⟨w,y⟩ ≥ c}` be a halfspace in `ℝⁿ⁺¹` of Gaussian measure `1/2`
within symmetric difference `ε` of the epigraph `E(f)`, with head coefficient `w 0 > 0`. Then
`c = 0` and `H` is the hypograph of `g = Φ(⟨a₀, ·⟩)`. Up to a null set the hypograph of `g` is the
complement of its epigraph, so `γ(E(f) △ H) = 1 - ‖f - g‖_{L¹}`, and pointwise
`|f - (1 - g)| ≤ 1 - |f - g|`. Since `1 - g = Φ(⟨-a₀, ·⟩)`, this gives
`‖f - Φ(⟨-a₀, ·⟩)‖_{L¹} ≤ ε`.

The case `w 0 ≤ 0` is
`exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack_of_head_nonpos`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc
open ForMathlib

private lemma symmDiff_compl_right_eq_compl_symmDiff
    (A B : Set (Fin n → ℝ)) :
    symmDiff A (Set.compl B) = Set.compl (symmDiff A B) := by
  ext y
  constructor
  · intro hy
    rcases hy with hy | hy
    · rcases hy with ⟨hyA, hyNotBc⟩
      have hyB : y ∈ B := by
        by_contra hyB
        exact hyNotBc hyB
      have : y ∉ symmDiff A B := by
        simp [symmDiff, hyA, hyB]
      exact this
    · rcases hy with ⟨hyBc, hyNotA⟩
      have hyB : y ∉ B := by
        exact hyBc
      have : y ∉ symmDiff A B := by
        simp [symmDiff, hyNotA, hyB]
      exact this
  · intro hy
    have hyNot : y ∉ symmDiff A B := by
      exact hy
    by_cases hyA : y ∈ A
    · have hyB : y ∈ B := by
        by_contra hyB
        exact hyNot (by simp [symmDiff, hyA, hyB])
      have hyNotBc : y ∉ Bᶜ := by
        intro hyBc
        exact hyBc hyB
      left
      exact ⟨hyA, hyNotBc⟩
    · have hyB : y ∉ B := by
        intro hyB
        exact hyNot (by simp [symmDiff, hyA, hyB])
      right
      exact ⟨hyB, hyA⟩

private lemma abs_sub_one_sub_le_one_sub_abs_sub
    {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |u - (1 - v)| ≤ 1 - |u - v| := by
  by_cases huv : u ≤ v
  · have huv' : u - v ≤ 0 := sub_nonpos.mpr huv
    have habs : |u - v| = v - u := by
      simpa [sub_eq_add_neg] using abs_of_nonpos huv'
    have hmain : |u + v - 1| ≤ 1 + u - v := by
      refine abs_le.2 ?_
      constructor <;> nlinarith
    have hrew : u - (1 - v) = u + v - 1 := by ring
    rw [hrew]
    rw [habs]
    have hr : 1 - (v - u) = 1 + u - v := by ring
    rw [hr]
    exact hmain
  · have hvu : v ≤ u := le_of_not_ge huv
    have hvu' : 0 ≤ u - v := sub_nonneg.mpr hvu
    have habs : |u - v| = u - v := abs_of_nonneg hvu'
    have hmain : |u + v - 1| ≤ 1 - u + v := by
      refine abs_le.2 ?_
      constructor <;> nlinarith
    have hrew : u - (1 - v) = u + v - 1 := by ring
    rw [hrew]
    rw [habs]
    have hr : 1 - (u - v) = 1 - u + v := by ring
    rw [hr]
    exact hmain

private lemma gaussianMeasure'_symmDiff_eq_of_right_zero
    (A B C : Set (Fin n → ℝ))
    (hBC : gaussianMeasure' n (symmDiff B C) = 0) :
    gaussianMeasure' n (symmDiff A B) = gaussianMeasure' n (symmDiff A C) := by
  have hCB : gaussianMeasure' n (symmDiff C B) = 0 := by
    simpa [symmDiff, Set.sdiff_eq, Set.union_comm, Set.union_left_comm, Set.union_assoc,
      Set.inter_comm, Set.inter_left_comm, Set.inter_assoc] using hBC
  apply le_antisymm
  · have htri :=
      gaussianMeasure'_symmDiff_le_add (n := n) (A := A) (B := C) (C := B)
    have : gaussianMeasure' n (symmDiff A B) ≤ gaussianMeasure' n (symmDiff A C) := by
      simpa [hCB] using htri
    exact this
  · have htri :=
      gaussianMeasure'_symmDiff_le_add (n := n) (A := A) (B := B) (C := C)
    have : gaussianMeasure' n (symmDiff A C) ≤ gaussianMeasure' n (symmDiff A B) := by
      simpa [hBC] using htri
    exact this

private lemma gaussianMeasure'_compl_eq_one_sub
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    gaussianMeasure' n (Set.compl S) = 1 - gaussianMeasure' n S := by
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hle : γn S ≤ γn Set.univ := MeasureTheory.measure_mono (Set.subset_univ S)
  have hS_ne : γn S ≠ ⊤ := by
    simp [γn]
  have huniv : (γn Set.univ).toReal = (1 : ℝ) := by
    simp [γn]
  have hcomp : γn Sᶜ = γn Set.univ - γn S := by
    simpa using (MeasureTheory.measure_compl (μ := γn) hS hS_ne)
  unfold gaussianMeasure'
  change (γn Sᶜ).toReal = 1 - (γn S).toReal
  rw [hcomp]
  rw [ENNReal.toReal_sub_of_le hle (MeasureTheory.measure_ne_top _ _)]
  rw [huniv]

private lemma gaussianL1Distance'_one_sub_right_le_one_sub
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    gaussianL1Distance' n f (fun x => 1 - g x) ≤ 1 - gaussianL1Distance' n f g := by
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hint_abs :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => |f x - g x|) γn := by
    refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
    · exact (hf_meas.sub hg_meas).norm.aestronglyMeasurable
    · filter_upwards with x
      simpa [Real.norm_eq_abs] using
        abs_sub_le_one_of_zero_le_le_one (hf01 x).1 (hf01 x).2 (hg01 x).1 (hg01 x).2
  have hint_left :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => |f x - (1 - g x)|) γn := by
    refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
    · exact (hf_meas.sub (measurable_const.sub hg_meas)).norm.aestronglyMeasurable
    · filter_upwards with x
      have hle :
          |f x - (1 - g x)| ≤ 1 - |f x - g x| :=
        abs_sub_one_sub_le_one_sub_abs_sub (hf01 x).1 (hf01 x).2 (hg01 x).1 (hg01 x).2
      have hright : 1 - |f x - g x| ≤ 1 := by
        have habs : 0 ≤ |f x - g x| := abs_nonneg _
        linarith
      have : |f x - (1 - g x)| ≤ 1 := le_trans hle hright
      simpa [Real.norm_eq_abs] using this
  have hint_right :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => 1 - |f x - g x|) γn := by
    refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
    · exact (measurable_const.sub ((hf_meas.sub hg_meas).norm)).aestronglyMeasurable
    · filter_upwards with x
      have habs : |f x - g x| ≤ 1 := by
        exact abs_sub_le_one_of_zero_le_le_one (hf01 x).1 (hf01 x).2 (hg01 x).1 (hg01 x).2
      have hnonneg : 0 ≤ 1 - |f x - g x| := by linarith
      have hle_one : 1 - |f x - g x| ≤ (1 : ℝ) := by
        exact sub_le_self _ (abs_nonneg _)
      have : ‖1 - |f x - g x|‖ ≤ (1 : ℝ) := by
        simp [Real.norm_eq_abs, abs_of_nonneg hnonneg, hle_one]
      exact this
  have hmono :
      ∫ x : Fin n → ℝ, |f x - (1 - g x)| ∂γn ≤
        ∫ x : Fin n → ℝ, (1 - |f x - g x|) ∂γn := by
    refine MeasureTheory.integral_mono hint_left hint_right ?_
    intro x
    exact abs_sub_one_sub_le_one_sub_abs_sub (hf01 x).1 (hf01 x).2 (hg01 x).1 (hg01 x).2
  have hconst :
      (∫ x : Fin n → ℝ, (1 - |f x - g x|) ∂γn) = 1 - gaussianL1Distance' n f g := by
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hint_abs]
    simp [gaussianL1Distance', γn]
  simpa [gaussianL1Distance', γn] using hmono.trans_eq hconst

/-- Let `0 < f < 1` be measurable and let `{⟨w,y⟩ ≥ c}` be a halfspace in `ℝⁿ⁺¹` of Gaussian
measure `1/2` with `w 0 > 0` and symmetric difference at most `ε` with the epigraph `E(f)`. Then
for every `τ > 0` there is `a` with `‖f - Φ(⟨a, ·⟩)‖_{L¹} ≤ ε + τ`. The proof gives the bound `ε`;
the slack `τ` matches the statement of the case `w 0 ≤ 0`. -/
theorem exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack_of_head_pos
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : 0 < w 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε τ : ℝ) (hτ : 0 < τ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ a : Fin n → ℝ,
      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ ε + τ := by
  let a0 : Fin n → ℝ := hypographA_ofHalfspace (n := n) w
  let g : (Fin n → ℝ) → ℝ := cdfAffine (n := n) a0 0
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    exact ⟨le_of_lt (hf_strict x).1, le_of_lt (hf_strict x).2⟩
  have hw_ne : w ≠ 0 := by
    intro hw
    have : w 0 = 0 := by simp [hw]
    linarith
  have hσ_pos : 0 < ∑ i : Fin (n + 1), (w i) ^ 2 := by
    simpa [pow_two] using sum_sq_pos_of_ne_zero (n := n + 1) w hw_ne
  have hlin :
      ({y : Fin (n + 1) → ℝ | Gaussian.GaussianHalfspace.linearForm (n := n + 1) w y ≥ c}
        : Set (Fin (n + 1) → ℝ)) =
        halfspaceSet (n := n + 1) w c := by
    ext y
    simp [Gaussian.GaussianHalfspace.linearForm, halfspaceSet]
  have hc0 : c = 0 := by
    exact Gaussian.RobustBorell.GaussianHalfspace.threshold_eq_zero_of_gaussianMeasure'_halfspace_eq_half
      (n := n + 1) (a := w) (b := c) hσ_pos (by simpa [hlin] using hμ)
  have hH :
      halfspaceSet (n := n + 1) w c = hypographSet (n := n) g := by
    calc
      halfspaceSet (n := n + 1) w c
          =
        hypographHalfspace (n := n) a0 (hypographB_ofHalfspace (n := n) w c) := by
            simpa [a0] using
              halfspaceSet_eq_hypographHalfspace_of_head_pos (n := n) (w := w) (c := c) hw0
      _ = hypographHalfspace (n := n) a0 0 := by
        simp [a0, hypographB_ofHalfspace, hc0]
      _ = hypographSet (n := n) g := by
        simpa [g] using
          (hypographSet_cdfAffine_eq_hypographHalfspace (n := n) (a := a0) (b := (0 : ℝ))).symm
  have hsymm_hyp :
      gaussianMeasure' (n + 1) (symmDiff (epigraphSet (n := n) f) (hypographSet (n := n) g)) ≤ ε := by
    simpa [hH] using h_symm
  have hg_meas : Measurable g := by
    simpa [g] using measurable_cdfAffine (n := n) a0 0
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := by
    simpa [g] using range01_cdfAffine (n := n) a0 0
  have hg_strict : ∀ x, 0 < g x ∧ g x < 1 := by
    intro x
    exact ⟨stdNormalCDF_pos _, stdNormalCDF_lt_one _⟩
  have hnull :
      gaussianMeasure' (n + 1)
        (symmDiff (hypographSet (n := n) g) (Set.compl (epigraphSet (n := n) g))) = 0 :=
    gaussianMeasure'_symmDiff_hypographSet_compl_epigraphSet_eq_zero
      (n := n) (f := g) hg_meas
  have hsymm_compl :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (Set.compl (epigraphSet (n := n) g))) =
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (hypographSet (n := n) g)) := by
    symm
    exact gaussianMeasure'_symmDiff_eq_of_right_zero
      (n := n + 1)
      (A := epigraphSet (n := n) f)
      (B := hypographSet (n := n) g)
      (C := Set.compl (epigraphSet (n := n) g))
      hnull
  have hEsym_meas :
      MeasurableSet
        (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) := by
    exact
      (measurableSet_epigraphSet (n := n) (f := f) hf_meas).symmDiff
        (measurableSet_epigraphSet (n := n) (f := g) hg_meas)
  have hsymm_formula :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (hypographSet (n := n) g)) =
      1 - gaussianL1Distance' n f g := by
    calc
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (hypographSet (n := n) g))
          =
        gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (Set.compl (epigraphSet (n := n) g))) := by
            exact hsymm_compl.symm
      _ =
        gaussianMeasure' (n + 1)
          (Set.compl (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g))) := by
            simp [symmDiff_compl_right_eq_compl_symmDiff]
      _ = 1 -
          gaussianMeasure' (n + 1)
            (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) := by
            exact gaussianMeasure'_compl_eq_one_sub (n := n + 1)
              (S := symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) hEsym_meas
      _ = 1 - gaussianL1Distance' n f g := by
        rw [gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance'
          (n := n) (f := f) (g := g) hf_meas hg_meas hf_strict hg_strict]
  have hL1_le :
      gaussianL1Distance' n f (cdfAffine (n := n) (-a0) 0) ≤ ε := by
    have hmodel :
        cdfAffine (n := n) (-a0) 0 = fun x => 1 - g x := by
      funext x
      simpa [g] using congrFun (cdfAffine_neg (n := n) a0 (0 : ℝ)) x
    calc
      gaussianL1Distance' n f (cdfAffine (n := n) (-a0) 0)
          = gaussianL1Distance' n f (fun x => 1 - g x) := by rw [hmodel]
      _ ≤ 1 - gaussianL1Distance' n f g := by
        exact gaussianL1Distance'_one_sub_right_le_one_sub
          (n := n) (f := f) (g := g) hf_meas hg_meas hf01 hg01
      _ = gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (hypographSet (n := n) g)) := by
            rw [hsymm_formula]
      _ ≤ ε := hsymm_hyp
  refine ⟨-a0, ?_⟩
  linarith

end OneFunc

end

end Gaussian.RobustBorell
