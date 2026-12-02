import UniqueGames.ConstantRegime.MixedPrefix.OneCoord.ThirdMoment
import UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryProbability

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryProbabilityObstruction

The current inactive-slice boundary-probability target is too strong: for large `q`, the constant
function `h ≡ 1 / q` has zero low-degree influence but its base term already lies in the explicit
`ζ` boundary strip.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

lemma longCodePoint_eq_zero_of_degree_le_zero
    {q R : ℕ} [NeZero q] {β : LongCodePoint q R}
    (hdeg : longCodeDegree (q := q) β ≤ 0) :
    β = 0 := by
  ext j
  by_cases hβj : β j = 0
  · exact hβj
  · have hjmem : j ∈ longCodeSupport (q := q) β := by
      simp [longCodeSupport, hβj]
    have hcard_pos : 0 < (longCodeSupport (q := q) β).card := by
      exact Finset.card_pos.mpr ⟨j, hjmem⟩
    have hdeg_pos : 1 ≤ longCodeDegree (q := q) β := by
      simpa [longCodeDegree] using hcard_pos
    omega

lemma longCodePaperCoordinateBase_const_one_div_q
    {q : ℕ} [NeZero q]
    (γ : ℝ)
    (x : LongCodePoint q 1)
    (yr : longCodePaperGaussianInactiveIndex q 1 (0 : Fin 1) → ℝ) :
    longCodePaperCoordinateBase
        (q := q) (R := 1) γ 0 (0 : Fin 1) (fun _ => (1 / q : ℝ)) x
        (longCodePaperGaussianSplitAssemble
          (q := q) (R := 1) (0 : Fin 1) (fun _ => 0) yr)
      =
    1 / q := by
  unfold longCodePaperCoordinateBase longCodePaperCoordinateBaseC
  have hfilter :
      Finset.univ.filter
          (fun β : LongCodePoint q 1 =>
            β (0 : Fin 1) = 0 ∧ longCodeDegree (q := q) β ≤ 0)
        =
      ({0} : Finset (LongCodePoint q 1)) := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hβ
      exact longCodePoint_eq_zero_of_degree_le_zero (q := q) hβ.2
    · intro hβ
      subst hβ
      simp [longCodeDegree, longCodeSupport]
  rw [hfilter]
  simp [longCodeFourierCoeffReal_zero_eq_mean, longCodeMean, avg_const,
    longCodeDegree, longCodeSupport]

theorem not_MooUniformQaryPaperCoordinateExplicitZetaBoundaryProbabilityInactiveBoundConcreteSmallLam_of_eight_le
    {q : ℕ} [NeZero q]
    (hq : 8 ≤ q) :
    ¬ MooUniformQaryPaperCoordinateExplicitZetaBoundaryProbabilityInactiveBoundConcreteSmallLam q := by
  intro hboundary
  let h : LongCodeRealFunc q 1 := fun _ => (1 / q : ℝ)
  let i : Fin 1 := 0
  have hq_pos : 0 < (q : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < (8 : ℕ)) hq
  have hq_ge_one : (1 : ℝ) ≤ q := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ (8 : ℕ)) hq
  have hh0 : ∀ x, 0 ≤ h x := by
    intro x
    dsimp [h]
    positivity
  have hh1 : ∀ x, h x ≤ 1 := by
    intro x
    dsimp [h]
    have hqinv : (1 : ℝ) / q ≤ (1 : ℝ) / 1 := by
      simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by positivity) hq_ge_one
    simpa using hqinv
  have hmean : longCodeMean h = 1 / q := by
    simpa [h, longCodeMean] using (avg_const (α := LongCodePoint q 1) (c := (1 / q : ℝ)))
  have hinf : ∀ j : Fin 1, longCodeLowDegreeInfluence (q := q) (R := 1) 0 h j ≤ (1 / 4 : ℝ) := by
    intro j
    rw [longCodeLowDegreeInfluence_zero (q := q) (R := 1) j h]
    norm_num
  have hq_ge_eight : (8 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hone_div_q_le_one_div_eight : (1 : ℝ) / q ≤ 1 / 8 := by
    simpa using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 8) hq_ge_eight
  have hsqrt_three_lt_two : Real.sqrt 3 < 2 := by
    have hsq :
        (Real.sqrt 3) ^ (2 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hone_div_eight_lt_boundary : (1 / 8 : ℝ) < ((1 / 4 : ℝ) / Real.sqrt 3) := by
    have hden_lt : 4 * Real.sqrt 3 < (8 : ℝ) := by
      nlinarith
    have hden_pos : 0 < 4 * Real.sqrt 3 := by
      positivity
    have hrecip := one_div_lt_one_div_of_lt hden_pos hden_lt
    simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using hrecip
  have hone_div_q_lt_boundary : (1 / q : ℝ) < ((1 / 4 : ℝ) / Real.sqrt 3) := by
    exact lt_of_le_of_lt hone_div_q_le_one_div_eight hone_div_eight_lt_boundary
  have hnot_mem :
      ¬ ((1 / q : ℝ) ∈ Set.Ioo ((1 / 4 : ℝ) / Real.sqrt 3) (1 - (1 / 4 : ℝ) / Real.sqrt 3)) := by
    intro hmem
    exact not_lt_of_ge hone_div_q_lt_boundary.le hmem.1
  have hbound :=
    hboundary (1 / 2 : ℝ) 0 (1 / 4 : ℝ)
      (by positivity) (by norm_num) (by positivity) (by norm_num)
      h hh0 hh1 hmean hinf (1 / 4 : ℝ) (by positivity) (by norm_num) i
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q 1 i => gaussianReal 0 1)
  have hinner :
      ∀ x : LongCodePoint q 1,
        ∫ yr : longCodePaperGaussianInactiveIndex q 1 i → ℝ,
          longCodePaperCoordinateInactiveBoundaryIndicator
            (q := q) (R := 1) (1 / 2 : ℝ) 0 i h (1 / 4 : ℝ) x yr
          ∂μr
          =
        1 := by
    intro x
    have hconst :
        (fun yr : longCodePaperGaussianInactiveIndex q 1 i → ℝ =>
          longCodePaperCoordinateInactiveBoundaryIndicator
            (q := q) (R := 1) (1 / 2 : ℝ) 0 i h (1 / 4 : ℝ) x yr)
          =
        fun _ : longCodePaperGaussianInactiveIndex q 1 i → ℝ => (1 : ℝ) := by
      funext yr
      unfold longCodePaperCoordinateInactiveBoundaryIndicator
      rw [longCodePaperCoordinateBase_const_one_div_q (q := q)]
      rw [ite_eq_right hnot_mem]
    rw [hconst]
    simp [μr]
  have hleft :
      Probability.avg (fun x : LongCodePoint q 1 =>
        ∫ yr : longCodePaperGaussianInactiveIndex q 1 i → ℝ,
          longCodePaperCoordinateInactiveBoundaryIndicator
            (q := q) (R := 1) (1 / 2 : ℝ) 0 i h (1 / 4 : ℝ) x yr
          ∂μr)
        =
      1 := by
    calc
      Probability.avg (fun x : LongCodePoint q 1 =>
        ∫ yr : longCodePaperGaussianInactiveIndex q 1 i → ℝ,
          longCodePaperCoordinateInactiveBoundaryIndicator
            (q := q) (R := 1) (1 / 2 : ℝ) 0 i h (1 / 4 : ℝ) x yr
          ∂μr)
          =
        Probability.avg (fun _ : LongCodePoint q 1 => (1 : ℝ)) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            exact hinner x
      _ = 1 := by
            simpa using (avg_const (α := LongCodePoint q 1) (c := (1 : ℝ)))
  have hright :
      (((1 : ℝ) / 6) ^ (3 : ℕ)) *
          (Real.sqrt q + 2) ^ (2 : ℕ) *
            (8 * Real.sqrt q) ^ (0 : ℕ) *
              (longCodeLowDegreeInfluence (q := q) (R := 1) 0 h i ^ (3 / 2 : ℝ))
        =
      0 := by
    rw [longCodeLowDegreeInfluence_zero (q := q) (R := 1) i h]
    simp
  rw [hleft, hright] at hbound
  norm_num at hbound

end

end UniqueGames.ConstantRegime
