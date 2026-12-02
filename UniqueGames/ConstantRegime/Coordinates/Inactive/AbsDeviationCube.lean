import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinked
import UniqueGames.ConstantRegime.Coordinates.Active.MomentAveraged

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.AbsDeviationCube

First-power boundary reduction for the direct weighted corrected-mass package.

The old inactive route passed through the false weighted base-deviation theorem
`((B - 1 / q)^2) * V`. This file instead uses the first-power inequality

`1_boundary(B) * V ≤ gap⁻¹ * |B - 1 / q| * V`

followed by Hölder with exponents `(3, 3/2)`.

This file packages the corresponding scalar inactive theorem on
`|B - 1 / q|^3` and derives the direct explicit-`zeta` quadratic input from that
cubic bound, an active `L^(3/2)` moment bound, and the stated integrability assumptions.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Absolute inactive-slice deviation of the paper-coordinate base from `1 / q`. -/
def longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  let B :=
    longCodePaperCoordinateBase (q := q) (R := R) γ d i h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
  |B - 1 / (q : ℝ)|

/-- Cubic moment integrand for the inactive absolute base deviation. -/
def longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  (longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
    (q := q) (R := R) γ d i h x yr) ^ (3 : ℕ)

/-- Mixed inactive integrand `|B - 1 / q| * V` on the inactive slice. -/
def longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      (q := q) (R := R) γ d i h x yr *
    longCodePaperCoordinateActiveLabelNormSqMass
      (q := q) (R := R) γ d i h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)

lemma longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    0 ≤ longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      (q := q) (R := R) γ d i h x yr := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
  positivity

lemma longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    0 ≤ longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
      (q := q) (R := R) γ d i h x yr := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
  exact pow_nonneg
    (longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
      (q := q) (R := R) γ d i h x yr)
    _

lemma measurable_longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Measurable
      (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
        longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
          (q := q) (R := R) γ d i h x yr) := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
  simpa using
    (measurable_longCodePaperCoordinateBase_splitAssemble_zeroActive
      (q := q) (R := R) γ d i h x).sub_const (1 / (q : ℝ)) |>.abs

lemma ae_nonneg_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    0 ≤ᵐ[Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)]
      (fun yr =>
        longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble
            (q := q) (R := R) i (fun _ => 0) yr)) := by
  refine Filter.Eventually.of_forall ?_
  intro yr
  exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
    (q := q) (R := R) γ d i h x
    (longCodePaperGaussianSplitAssemble
      (q := q) (R := R) i (fun _ => 0) yr)

lemma memLp_three_of_integrable_norm_three_inactiveAbsDeviation
    {α : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E)
    (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x : α => ‖f x‖ ^ (3 : ℝ)) μ) :
    MeasureTheory.MemLp f 3 μ := by
  have hp_ne_zero : ENNReal.ofReal (3 : ℝ) ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.2 (by positivity : 0 < (3 : ℝ))
  have hp_ne_top : ENNReal.ofReal (3 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal (3 : ℝ)).toReal = (3 : ℝ) := by
    exact ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 : ℝ))
  have hint' :
      Integrable (fun x : α => ‖f x‖ ^ (ENNReal.ofReal (3 : ℝ)).toReal) μ := by
    rw [hp_toReal]
    exact hint
  have hmem :
      MeasureTheory.MemLp f (ENNReal.ofReal (3 : ℝ)) μ :=
    (MeasureTheory.integrable_norm_rpow_iff
      (f := f) (μ := μ) hf hp_ne_zero hp_ne_top).1 hint'
  simpa [ENNReal.ofReal_ofNat] using hmem

lemma integral_mul_le_rpow_oneThird_twoThird
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (I V : α → ℝ)
    (hI_nonneg : 0 ≤ᵐ[μ] I)
    (hV_nonneg : 0 ≤ᵐ[μ] V)
    (hI_mem : MeasureTheory.MemLp I 3 μ)
    (hV_mem : MeasureTheory.MemLp V (ENNReal.ofReal (3 / 2 : ℝ)) μ) :
    ∫ x : α, I x * V x ∂μ
      ≤
    (∫ x : α, I x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
      (∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
  have h_ofReal_3 : (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) := by
    simp [ENNReal.ofReal_ofNat]
  have hI_mem' : MeasureTheory.MemLp I (ENNReal.ofReal (3 : ℝ)) μ := by
    rw [← h_ofReal_3]
    exact hI_mem
  have hholder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) (p := (3 : ℝ)) (q := (3 / 2 : ℝ))
      (by constructor <;> norm_num)
      hI_nonneg hV_nonneg hI_mem' hV_mem
  calc
    ∫ x : α, I x * V x ∂μ
        ≤
      (∫ x : α, I x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
        (∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) := hholder
    _ =
      (∫ x : α, I x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
        (∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
      norm_num

lemma
    integrable_longCodePaperCoordinateActiveLabelNormSqMass_rpow_threeHalves_split_zeroActive_of_integrable
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (hV_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    Integrable
      (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
        (longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble
            (q := q) (R := R) i (fun _ => 0) yr)) ^ (3 / 2 : ℝ))
      (Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)) := by
  let e := longCodePaperGaussianEquiv q R
  let p : longCodePaperGaussianIndex q R → Prop := fun s => s.1 = i
  let μa : Measure ({s : longCodePaperGaussianIndex q R // p s} → ℝ) :=
    Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)
  let μr : Measure (longCodePaperGaussianInactiveIndex q R i → ℝ) :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : longCodePaperGaussianIndex q R => ℝ) p
  let Vcurried :
      ({s : longCodePaperGaussianIndex q R // p s} → ℝ) →
        (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun _ yr =>
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
        (3 / 2 : ℝ)
  have hV_idx_int :
      Integrable
        (fun z : longCodePaperGaussianIndex q R → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d i h x
            (fun j => z (e.symm j))) ^ (3 / 2 : ℝ))
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ))
        hV_int
  have hmp_symm :
      MeasurePreserving eSplit.symm (μa.prod μr)
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [eSplit, μa, μr, p] using
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1) p).symm
  have hV_prod_base :
      Integrable
        (fun w :
          (({s : longCodePaperGaussianIndex q R // p s} → ℝ) ×
            (longCodePaperGaussianInactiveIndex q R i → ℝ)) =>
          (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d i h x
            (fun j => eSplit.symm w (e.symm j))) ^ (3 / 2 : ℝ))
        (μa.prod μr) := by
    exact MeasurePreserving.integrable_comp_of_integrable hmp_symm hV_idx_int
  have hV_prod :
      Integrable (Function.uncurry Vcurried) (μa.prod μr) := by
    refine hV_prod_base.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    have hsplit :
        (fun j => eSplit.symm (ya, yr) (e.symm j))
          =
        longCodePaperGaussianSplitAssemble (q := q) (R := R) i
          (fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv
              (q := q) (R := R) i).symm a))
          yr := by
      have hidx :=
        congrArg
          (fun f : longCodePaperGaussianIndex q R → ℝ =>
            fun j => f (e.symm j))
          (piEquivPiSubtypeProd_symm_eq_longCodePaperGaussianSplitAssemble
            (q := q) (R := R) (k := i) (a := ya) (b := yr))
      change
        (fun j => eSplit.symm (ya, yr) (e.symm j))
          =
        (fun j =>
          longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) i
            (fun u =>
              ya ((longCodePaperGaussianActiveSubtypeEquiv
                (q := q) (R := R) i).symm u))
            yr (e.symm j))
      exact hidx
    rw [show (fun j => eSplit.symm (ya, yr) (e.symm j)) =
        longCodePaperGaussianSplitAssemble (q := q) (R := R) i
          (fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv
              (q := q) (R := R) i).symm a))
          yr from hsplit]
    rw [longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d i h x
      (ya := fun a =>
        ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) i).symm a))
      (yr := yr)]
    simp [Function.uncurry, Vcurried]
  have hright_base_int0 :
      Integrable (fun yr => ∫ ya, Vcurried ya yr ∂μa) μr := by
    simpa [Function.uncurry, μa, μr] using hV_prod.integral_prod_right
  refine hright_base_int0.congr ?_
  filter_upwards with yr
  simp [Vcurried, μa]

/-- Scalar inactive absolute-deviation cube input on the honest `q`-linked route. -/
def MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLam
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
      ∀ i : Fin R,
        (∀ x : LongCodePoint q R,
          Integrable
            (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
              longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
                (q := q) (R := R) γ d i h x yr)
            (Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) ∧
        Probability.avg (fun x : LongCodePoint q R =>
          ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
              (q := q) (R := R) γ d i h x yr
            ∂(Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
          ≤
        (((1 : ℝ) / 6) ^ (3 : ℕ)) *
          (Real.sqrt q + 2) ^ (2 : ℕ) *
          (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (3 : ℕ) *
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

lemma longCodePaperCoordinateInactiveBoundaryMassIntegrand_le_gapInv_mul_baseAbsDeviationWeighted
    {q R : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ) (hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ))
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveBoundaryMassIntegrand
        (q := q) (R := R) γ d i h lam x yr
      ≤
    (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
      longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
        (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let V := longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d i h x z0
  let gap : ℝ := 1 / (q : ℝ) - lam / Real.sqrt 3
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 hlam_gap
  have hV_nonneg : 0 ≤ V := by
    dsimp [V]
    exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
      (q := q) (R := R) γ d i h x z0
  by_cases hB : B ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3)
  · have hrhs_nonneg :
        0 ≤
          (1 / gap) *
            longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
              (q := q) (R := R) γ d i h x yr := by
      refine mul_nonneg (one_div_nonneg.2 hgap_pos.le) ?_
      unfold longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
        longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      dsimp [z0, B, V]
      exact mul_nonneg (abs_nonneg _) hV_nonneg
    simp [longCodePaperCoordinateInactiveBoundaryMassIntegrand,
      longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand,
      longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand,
      z0, B, hB]
    simpa [longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand,
      longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand, z0, B, gap] using hrhs_nonneg
  · have hB_cases : B ≤ lam / Real.sqrt 3 ∨ 1 - lam / Real.sqrt 3 ≤ B := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hB
      exact hB
    have hgap_le_abs :
        gap ≤ |B - 1 / (q : ℝ)| := by
      rcases hB_cases with hlow | hhigh
      · have haux : gap ≤ 1 / (q : ℝ) - B := by
          dsimp [gap]
          linarith
        have habs : |B - 1 / (q : ℝ)| = 1 / (q : ℝ) - B := by
          have hnonpos : B - 1 / (q : ℝ) ≤ 0 := by
            linarith
          rw [abs_of_nonpos hnonpos]
          ring
        rw [habs]
        exact haux
      · have hqq : (2 : ℝ) ≤ q := by
          exact_mod_cast hq
        have hqpos : 0 < (q : ℝ) := by positivity
        have hqinv_le_half : (1 : ℝ) / q ≤ 1 / 2 := by
          have htmp := one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hqq
          simpa using htmp
        have hone_minus_ge : 1 - 1 / (q : ℝ) ≥ 1 / (q : ℝ) := by
          nlinarith
        have haux : gap ≤ B - 1 / (q : ℝ) := by
          dsimp [gap]
          linarith
        have habs : |B - 1 / (q : ℝ)| = B - 1 / (q : ℝ) := by
          have hnonneg : 0 ≤ B - 1 / (q : ℝ) := by
            linarith
          exact abs_of_nonneg hnonneg
        rw [habs]
        exact haux
    have hscale :
        1 ≤ (1 / gap) * |B - 1 / (q : ℝ)| := by
      have hdiv : gap / gap ≤ |B - 1 / (q : ℝ)| / gap := by
        exact div_le_div_of_nonneg_right hgap_le_abs hgap_pos.le
      simpa [hgap_pos.ne', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
    calc
      longCodePaperCoordinateInactiveBoundaryMassIntegrand
          (q := q) (R := R) γ d i h lam x yr
        = V := by
            simp [longCodePaperCoordinateInactiveBoundaryMassIntegrand, z0, B, V, hB]
      _ ≤ ((1 / gap) * |B - 1 / (q : ℝ)|) * V := by
            simpa using mul_le_mul_of_nonneg_right hscale hV_nonneg
      _ =
        (1 / gap) *
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) γ d i h x yr := by
            unfold longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
              longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
            dsimp [z0, B, V, gap]
            ring

lemma longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_gapInv_mul_baseAbsDeviationWeighted
    {q R : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (lam : ℝ) (hlam : 0 < lam) (hlam_quarter : lam ≤ (1 : ℝ) / 4)
    (hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ))
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
      ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
      longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
        (q := q) (R := R) γ d i h x yr := by
  have hstep1 :
      longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
        ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        longCodePaperCoordinateInactiveBoundaryMassIntegrand
          (q := q) (R := R) γ d i h lam x yr := by
    exact
      longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_boundaryMass
        (q := q) (R := R) γ d i h x lam hlam hlam_quarter yr
  have hstep2 :
      longCodePaperCoordinateInactiveBoundaryMassIntegrand
          (q := q) (R := R) γ d i h lam x yr
        ≤
      (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
          (q := q) (R := R) γ d i h x yr := by
    exact
      longCodePaperCoordinateInactiveBoundaryMassIntegrand_le_gapInv_mul_baseAbsDeviationWeighted
        (q := q) (R := R) hq γ d i h lam hlam_gap x yr
  have hconst_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst / lam := by
    have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
      dsimp [mooExplicitZetaWitnessThirdDerivConst]
      positivity
    exact div_nonneg hthird_nonneg (le_of_lt hlam)
  calc
    longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
      ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      longCodePaperCoordinateInactiveBoundaryMassIntegrand
        (q := q) (R := R) γ d i h lam x yr := hstep1
    _ ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      ((1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
          (q := q) (R := R) γ d i h x yr) := by
            gcongr
    _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
          (q := q) (R := R) γ d i h x yr := by
            ring

lemma avg_integral_activeLabelNormSqMass_rpow_threeHalves_split_le_of_combinedActiveMomentBound
    {q : ℕ} [NeZero q]
    (hmoment : MooUniformQaryPaperCoordinateCombinedActiveMomentBound q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    {γ τ : ℝ} {d : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf : ∀ i : Fin R,
      longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ)
    (i : Fin R) :
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
          (3 / 2 : ℝ)
        ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
      ≤
    (1 / (Real.sqrt q + 2)) *
      ((8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
  have hmoment_i :=
    hmoment γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hsplit :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
            (3 / 2 : ℝ)
          ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) := by
    refine Probability.avg_eq_of_const ?_
    intro x
    exact
      gaussianMean_activeLabelNormSqMass_rpow_threeHalves_eq_split_of_integrable
        (q := q) (R := R) γ d i h x
        (hV_full_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i x)
  rw [hsplit] at hmoment_i
  have hs_pos : 0 < Real.sqrt q + 2 := by positivity
  have hdiv :
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
            (3 / 2 : ℝ)
          ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
      ≤
    ((8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) /
      (Real.sqrt q + 2) := by
    exact (le_div_iff₀ hs_pos).2
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmoment_i)
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam_of_baseAbsDeviationCube_and_combinedActiveMoment
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLam q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hmoment : MooUniformQaryPaperCoordinateCombinedActiveMomentBound q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam q := by
  refine ⟨hcorr_int, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
  let pMass : LongCodePoint q R → ℝ := fun x =>
    ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
      longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
        (q := q) (R := R) γ d i h x yr
      ∂μr
  let vMoment : LongCodePoint q R → ℝ := fun x =>
    ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
      (longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
        (3 / 2 : ℝ)
      ∂μr
  rcases hdev γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i with
    ⟨hdev_int, hdev_bound⟩
  have hinner :
      ∀ x : LongCodePoint q R,
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
          ∂μr
          ≤
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
          ((pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ)) := by
    intro x
    let Δ : (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun yr =>
      longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := q) (R := R) γ d i h x yr
    let V : (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun yr =>
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
    have hΔ_nonneg : 0 ≤ᵐ[μr] Δ := by
      refine Filter.Eventually.of_forall ?_
      intro yr
      exact longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
        (q := q) (R := R) γ d i h x yr
    have hV_nonneg : 0 ≤ᵐ[μr] V :=
      ae_nonneg_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
        (q := q) (R := R) γ d i h x
    have hΔ_norm_int :
        Integrable (fun yr => ‖Δ yr‖ ^ (3 : ℝ)) μr := by
      refine (hdev_int x).congr ?_
      filter_upwards with yr
      have hΔ_pt : 0 ≤ Δ yr := by
        exact longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
          (q := q) (R := R) γ d i h x yr
      rw [Real.norm_of_nonneg hΔ_pt]
      simp [Δ, longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand]
    have hΔ_mem :
        MeasureTheory.MemLp Δ 3 μr := by
      exact
        memLp_three_of_integrable_norm_three_inactiveAbsDeviation μr Δ
          (measurable_longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
            (q := q) (R := R) γ d i h x).aestronglyMeasurable
          hΔ_norm_int
    have hV_split_int :
        Integrable (fun yr => (V yr) ^ (3 / 2 : ℝ)) μr := by
      simpa [V] using
        integrable_longCodePaperCoordinateActiveLabelNormSqMass_rpow_threeHalves_split_zeroActive_of_integrable
          (q := q) (R := R) γ d i h x
          (hV_full_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i x)
    have hV_norm_int :
        Integrable (fun yr => ‖V yr‖ ^ (3 / 2 : ℝ)) μr := by
      refine hV_split_int.congr ?_
      filter_upwards with yr
      have hV_pt : 0 ≤ V yr := by
        exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
      rw [Real.norm_of_nonneg hV_pt]
    have hV_mem :
        MeasureTheory.MemLp V (ENNReal.ofReal (3 / 2 : ℝ)) μr := by
      exact
        memLp_threeHalves_of_integrable_norm_threeHalves μr V
          ((measurable_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
            (q := q) (R := R) γ d i h x).aestronglyMeasurable)
          hV_norm_int
    have hweighted_int : Integrable (fun yr => Δ yr * V yr) μr := by
      have : ENNReal.HolderTriple (3 : ENNReal) (ENNReal.ofReal (3 / 2 : ℝ)) 1 :=
        ⟨by
          rw [show (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) by norm_num,
            show (1 : ENNReal) = ENNReal.ofReal (1 : ℝ) by norm_num,
            ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (3 : ℝ)),
            ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (3 / 2 : ℝ)),
            ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (1 : ℝ)),
            ← ENNReal.ofReal_add (by positivity : 0 ≤ ((3 : ℝ)⁻¹))
                (by positivity : 0 ≤ ((3 / 2 : ℝ)⁻¹))]
          norm_num⟩
      change Integrable (Δ * V) μr
      exact
        MeasureTheory.MemLp.integrable_mul
          (p := (3 : ENNReal))
          (q := ENNReal.ofReal (3 / 2 : ℝ))
          hΔ_mem hV_mem
    calc
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
        ∂μr
        ≤
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
        ∂μr := by
          refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
          · refine Filter.Eventually.of_forall ?_
            intro yr
            unfold longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            exact mul_nonneg (abs_nonneg _)
              (longCodePaperCoordinateActiveLabelNormSqMass_nonneg
                (q := q) (R := R) γ d i h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr))
          · exact hweighted_int.const_mul _
          · refine Filter.Eventually.of_forall ?_
            intro yr
            exact
              longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_gapInv_mul_baseAbsDeviationWeighted
                (q := q) (R := R) hq γ d i h x lam hlam hlam_quarter hlam_gap yr
      _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
          ∂μr := by
            rw [MeasureTheory.integral_const_mul]
      _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        ((pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ)) := by
          have hconst_nonneg :
              0 ≤
                (mooExplicitZetaWitnessThirdDerivConst / lam) *
                  (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) := by
            have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
              dsimp [mooExplicitZetaWitnessThirdDerivConst]
              positivity
            have hgap_pos : 0 < 1 / (q : ℝ) - lam / Real.sqrt 3 := by
              exact sub_pos.2 hlam_gap
            exact mul_nonneg
              (div_nonneg hthird_nonneg (le_of_lt hlam))
              (one_div_nonneg.2 (le_of_lt hgap_pos))
          gcongr
          have hweighted :
              ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
                  (q := q) (R := R) γ d i h x yr
                ∂μr
                ≤
              (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, (Δ yr) ^ (3 : ℝ) ∂μr) ^
                (1 / 3 : ℝ) *
              (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, (V yr) ^ (3 / 2 : ℝ) ∂μr) ^
                (2 / 3 : ℝ) := by
            have hcongr :
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                  longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
                    (q := q) (R := R) γ d i h x yr
                  ∂μr
                  =
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, Δ yr * V yr ∂μr := by
              refine MeasureTheory.integral_congr_ae ?_
              refine Filter.Eventually.of_forall ?_
              intro yr
              simp [Δ, V, longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand]
            rw [hcongr]
            exact integral_mul_le_rpow_oneThird_twoThird
              (μ := μr) Δ V hΔ_nonneg hV_nonneg hΔ_mem hV_mem
          have hΔ_cube_eq :
              (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, (Δ yr) ^ (3 : ℝ) ∂μr)
                = pMass x := by
            dsimp [pMass, Δ]
            refine MeasureTheory.integral_congr_ae ?_
            refine Filter.Eventually.of_forall ?_
            intro yr
            simp [longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand]
          have hV_eq :
              (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, (V yr) ^ (3 / 2 : ℝ) ∂μr)
                = vMoment x := by
            rfl
          rw [← hΔ_cube_eq, ← hV_eq]
          exact hweighted
  have hpMass_nonneg : ∀ x : LongCodePoint q R, 0 ≤ pMass x := by
    intro x
    dsimp [pMass]
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun yr =>
        longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand_nonneg
          (q := q) (R := R) γ d i h x yr))
  have hvMoment_nonneg : ∀ x : LongCodePoint q R, 0 ≤ vMoment x := by
    intro x
    dsimp [vMoment]
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun yr =>
        longCodePaperCoordinateActiveLabelNormSqMass_rpow_threeHalves_nonneg
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)))
  have hmain :
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
          ∂μr)
        ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        ((Probability.avg pMass) ^ (1 / 3 : ℝ) *
          (Probability.avg vMoment) ^ (2 / 3 : ℝ)) := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
          ∂μr)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
          ((pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ))) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _
          exact hinner x
      _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        Probability.avg (fun x : LongCodePoint q R =>
          (pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ)) := by
            rw [Probability.avg_const_mul]
      _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        ((Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)) := by
            have hconst_nonneg :
                0 ≤
                  (mooExplicitZetaWitnessThirdDerivConst / lam) *
                    (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) := by
              have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
                dsimp [mooExplicitZetaWitnessThirdDerivConst]
                positivity
              exact mul_nonneg
                (div_nonneg hthird_nonneg (le_of_lt hlam))
                (one_div_nonneg.2 (le_of_lt (sub_pos.2 hlam_gap)))
            gcongr
            exact avg_mul_rpow_oneThird_twoThird_le pMass vMoment hpMass_nonneg hvMoment_nonneg
  let D : ℝ :=
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))
  let gap : ℝ := 1 / (q : ℝ) - lam / Real.sqrt 3
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 hlam_gap
  have hgap_nonneg : 0 ≤ gap := le_of_lt hgap_pos
  have hgap_le_one : gap ≤ 1 := by
    have hqreal : (2 : ℝ) ≤ q := by
      exact_mod_cast hq
    have hqinv_le_half : (1 : ℝ) / q ≤ 1 / 2 := by
      have htmp := one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hqreal
      simpa using htmp
    have hgap_le_inv : gap ≤ 1 / (q : ℝ) := by
      dsimp [gap]
      have hlam_nonneg : 0 ≤ lam / Real.sqrt 3 := by positivity
      linarith
    exact le_trans hgap_le_inv (le_trans hqinv_le_half (by norm_num))
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    have hInf_nonneg :
        0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
      exact longCodeLowDegreeInfluence_nonneg_mixedPrefix (q := q) (R := R) d i h
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hInf_nonneg _)
  have hA_bound :
      Probability.avg vMoment ≤ (1 / (Real.sqrt q + 2)) * D := by
    exact
      avg_integral_activeLabelNormSqMass_rpow_threeHalves_split_le_of_combinedActiveMomentBound
        (q := q) hmoment hV_full_int hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hprob_bound :
      Probability.avg pMass ≤ (((1 : ℝ) / 6) ^ (3 : ℕ)) * (Real.sqrt q + 2) ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D) := by
    simpa [pMass, D, gap, mul_assoc, mul_left_comm, mul_comm] using hdev_bound
  have hroot_bound :
      (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)
        ≤
      ((1 : ℝ) / 6) * (gap * D) := by
    have hpavg_nonneg : 0 ≤ Probability.avg pMass := Probability.avg_nonneg hpMass_nonneg
    have hvavg_nonneg : 0 ≤ Probability.avg vMoment := Probability.avg_nonneg hvMoment_nonneg
    have hp_root :
        (Probability.avg pMass) ^ (1 / 3 : ℝ)
          ≤
        ((((1 : ℝ) / 6) ^ (3 : ℕ)) * (Real.sqrt q + 2) ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D)) ^ (1 / 3 : ℝ) := by
      exact Real.rpow_le_rpow hpavg_nonneg hprob_bound (by positivity)
    have hv_root :
        (Probability.avg vMoment) ^ (2 / 3 : ℝ)
          ≤
        (((1 / (Real.sqrt q + 2)) * D) ^ (2 / 3 : ℝ)) := by
      exact Real.rpow_le_rpow hvavg_nonneg hA_bound (by positivity)
    calc
      (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)
          ≤
        ((((1 : ℝ) / 6) ^ (3 : ℕ)) * (Real.sqrt q + 2) ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D)) ^ (1 / 3 : ℝ) *
          (((1 / (Real.sqrt q + 2)) * D) ^ (2 / 3 : ℝ)) := by
            gcongr
      _ = ((1 : ℝ) / 6) * (gap * D) := by
            have hs_pos : 0 < Real.sqrt q + 2 := by positivity
            have hs_nonneg : 0 ≤ Real.sqrt q + 2 := le_of_lt hs_pos
            have hsq_nonneg : 0 ≤ (Real.sqrt q + 2) ^ (2 : ℕ) := by positivity
            have hgapD_nonneg : 0 ≤ gap ^ (3 : ℕ) * D := by
              exact mul_nonneg (pow_nonneg hgap_nonneg _) hD_nonneg
            have hleft :
                ((((1 : ℝ) / 6) ^ (3 : ℕ)) * (Real.sqrt q + 2) ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D)) ^ (1 / 3 : ℝ)
                  =
                ((1 : ℝ) / 6) * (Real.sqrt q + 2) ^ (2 / 3 : ℝ) * (gap * D ^ (1 / 3 : ℝ)) := by
              calc
                ((((1 : ℝ) / 6) ^ (3 : ℕ)) * (Real.sqrt q + 2) ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D)) ^ (1 / 3 : ℝ)
                    = ((((1 : ℝ) / 6) ^ (3 : ℕ)) * (Real.sqrt q + 2) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) *
                        ((gap ^ (3 : ℕ) * D) ^ (1 / 3 : ℝ)) := by
                          rw [Real.mul_rpow (by positivity) hgapD_nonneg]
                _ = (((1 : ℝ) / 6) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
                        ((Real.sqrt q + 2) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) *
                        ((gap ^ (3 : ℕ) * D) ^ (1 / 3 : ℝ)) := by
                          rw [Real.mul_rpow (by positivity) hsq_nonneg]
                _ = ((1 : ℝ) / 6) * (Real.sqrt q + 2) ^ (2 / 3 : ℝ) *
                        ((gap ^ (3 : ℕ)) ^ (1 / 3 : ℝ) * D ^ (1 / 3 : ℝ)) := by
                          rw [Real.mul_rpow (pow_nonneg hgap_nonneg _) hD_nonneg]
                          have hsq_pow :
                              (((Real.sqrt q + 2) ^ (2 : ℕ) : ℝ) ^ (1 / 3 : ℝ))
                                = (Real.sqrt q + 2) ^ (2 / 3 : ℝ) := by
                            calc
                              (((Real.sqrt q + 2) ^ (2 : ℕ) : ℝ) ^ (1 / 3 : ℝ))
                                  = ((Real.sqrt q + 2) ^ (2 : ℝ)) ^ (1 / 3 : ℝ) := by
                                      rw [show (((Real.sqrt q + 2) ^ (2 : ℕ) : ℝ)) =
                                        (Real.sqrt q + 2) ^ (2 : ℝ) by
                                        simp]
                              _ = (Real.sqrt q + 2) ^ ((2 : ℝ) * (1 / 3 : ℝ)) := by
                                      rw [Real.rpow_mul hs_nonneg]
                              _ = (Real.sqrt q + 2) ^ (2 / 3 : ℝ) := by
                                      congr 1
                                      norm_num
                          rw [hsq_pow]
                          norm_num [Real.rpow_natCast]
                _ = ((1 : ℝ) / 6) * (Real.sqrt q + 2) ^ (2 / 3 : ℝ) * (gap * D ^ (1 / 3 : ℝ)) := by
                          have hgap_pow :
                              (gap ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = gap := by
                            calc
                              (gap ^ (3 : ℕ)) ^ (1 / 3 : ℝ)
                                  = gap ^ ((3 : ℝ) * (1 / 3 : ℝ)) := by
                                      rw [show (gap ^ (3 : ℕ) : ℝ) = gap ^ (3 : ℝ) by
                                        simp,
                                        Real.rpow_mul hgap_nonneg]
                              _ = gap ^ (1 : ℝ) := by congr 1; norm_num
                              _ = gap := by rw [Real.rpow_one]
                          rw [hgap_pow]
            have hright :
                (((1 / (Real.sqrt q + 2)) * D) ^ (2 / 3 : ℝ))
                  = (Real.sqrt q + 2) ^ (-(2 / 3 : ℝ)) * D ^ (2 / 3 : ℝ) := by
              rw [Real.mul_rpow (by positivity) hD_nonneg]
              rw [one_div, Real.inv_rpow hs_nonneg, Real.rpow_neg hs_nonneg]
            rw [hleft, hright]
            have hs_cancel :
                (Real.sqrt q + 2) ^ (2 / 3 : ℝ) * (Real.sqrt q + 2) ^ (-(2 / 3 : ℝ)) = 1 := by
              calc
                (Real.sqrt q + 2) ^ (2 / 3 : ℝ) * (Real.sqrt q + 2) ^ (-(2 / 3 : ℝ))
                    = (Real.sqrt q + 2) ^ ((2 / 3 : ℝ) + (-(2 / 3 : ℝ))) := by
                        rw [← Real.rpow_add hs_pos]
                _ = (Real.sqrt q + 2) ^ (0 : ℝ) := by congr 1; ring
                _ = 1 := by rw [Real.rpow_zero]
            have hD_cube :
                D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) = D := by
              by_cases hD0 : D = 0
              · simp [hD0]
              · have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD0)
                calc
                  D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) = D ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by
                    rw [← Real.rpow_add hD_pos]
                  _ = D ^ (1 : ℝ) := by congr 1; norm_num
                  _ = D := by rw [Real.rpow_one]
            calc
              ((1 : ℝ) / 6) * (Real.sqrt q + 2) ^ (2 / 3 : ℝ) * (gap * D ^ (1 / 3 : ℝ)) *
                  ((Real.sqrt q + 2) ^ (-(2 / 3 : ℝ)) * D ^ (2 / 3 : ℝ))
                  =
                ((1 : ℝ) / 6) * gap *
                  ((Real.sqrt q + 2) ^ (2 / 3 : ℝ) * (Real.sqrt q + 2) ^ (-(2 / 3 : ℝ))) *
                  (D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) := by
                    ring
              _ = ((1 : ℝ) / 6) * gap * D := by rw [hs_cancel, hD_cube]; ring
              _ = ((1 : ℝ) / 6) * (gap * D) := by ring
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
      ∂μr)
      ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / gap) *
      ((1 : ℝ) / 6) * (gap * D) := by
          have hconst_nonneg :
              0 ≤ (mooExplicitZetaWitnessThirdDerivConst / lam) * (1 / gap) := by
            have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
              dsimp [mooExplicitZetaWitnessThirdDerivConst]
              positivity
            exact mul_nonneg
              (div_nonneg hthird_nonneg (le_of_lt hlam))
              (one_div_nonneg.2 hgap_nonneg)
          calc
            Probability.avg (fun x : LongCodePoint q R =>
              ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
              ∂μr)
                ≤
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                (1 / gap) *
                ((Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)) := hmain
            _ ≤
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                (1 / gap) *
                (((1 : ℝ) / 6) * (gap * D)) := by
                  simpa [mul_assoc] using
                    (mul_le_mul_of_nonneg_left hroot_bound hconst_nonneg)
            _ =
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                (1 / gap) *
                ((1 : ℝ) / 6) * (gap * D) := by
                  ring
    _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 6) *
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          dsimp [D]
          field_simp [hgap_pos.ne']

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect_of_baseAbsDeviationCube_and_averagedLabelCoeffCubeBound
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hcoeff : MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound q)
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect q := by
  let hmoment :
      MooUniformQaryPaperCoordinateCombinedActiveMomentBound q :=
    mooUniformQaryPaperCoordinateCombinedActiveMomentBound_of_averagedLabelCoeffCubeBound
      (q := q) hcoeff
  exact
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect_of_inactiveBound
      (mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam_of_baseAbsDeviationCube_and_combinedActiveMoment
        (q := q) hq hcorr_int hdev hV_full_int hmoment)

theorem
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_baseAbsDeviationCube_and_averagedLabelCoeffCubeBound
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hcoeff : MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound q)
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect q := by
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_weightedCorrectedMassBound
      (mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect_of_baseAbsDeviationCube_and_averagedLabelCoeffCubeBound
        (q := q) hq hcorr_int hV_full_int hcoeff hdev)

end

end UniqueGames.ConstantRegime
