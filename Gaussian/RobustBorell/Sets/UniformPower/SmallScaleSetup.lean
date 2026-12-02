import Gaussian.RobustBorell.Sets.CorrelationTransfer
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Main
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Wrappers
import Gaussian.RobustBorell.Sets.UniformPower.Constants
import Gaussian.RobustBorell.Sets.UniformFacts
import Gaussian.RobustBorell.TimeReversal.PowerBounds

/-!
# Setup for the small-scale regime

For a set `A` of Gaussian measure `1/2` that is `δ`-near-optimal at a correlation `ρ > rho0 ε`,
`smallScale_branch_data` passes to a reduced correlation `θ = cos(k · arccos ρ)` in the window
`[sin(ε/2), sin ε]` (the change of correlation of Proposition 6.8 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*), at which `A` is `δθ`-near-optimal with
`δθ = ((π/2)/√(2(1-ρ)) + 1) δ`, and applies the explicit time-reversal theorem for sets at `θ`.
`SmallScaleBranchData` records the result. The lemmas below bound `δθ` and `εcloseTR` when
`X = δ/√(1-ρ)` is at most the cutoff `xcut ε`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

/-- The data of the small-scale regime: a reduced correlation `θ ∈ [sin(ε/2), sin ε]`, the
transferred deficit `δθ = ((π/2)/√(2(1-ρ)) + 1) δ > 0` with `A` `δθ`-near-optimal at `θ`, an
accuracy `0 < η ≤ min δθ (1/4)`, a halfspace `{⟨a,x⟩ ≥ b}` of measure `1/2`, a time `t₀` in the
window of `θ`, a shift `s ≥ 0`, and the closeness bound `εcloseTR` given explicitly, such that
one of the three cases of the explicit time-reversal witness holds (`s = 0`, `s > 0`, or
`S_θ(A) ≤ 1/4 + εcloseTR/2`). -/
structure SmallScaleBranchData
    (n : ℕ) (A : Set (Fin n → ℝ)) (ε ρ δ : ℝ) where
  θ : ℝ
  δθ : ℝ
  η : ℝ
  a : Fin n → ℝ
  b : ℝ
  t₀ : ℝ
  s : ℝ
  εcloseTR : ℝ
  hθwin : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)
  hδθ_def : δθ = ((Real.pi / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ
  hδθ_pos : 0 < δθ
  hnear_θ :
    gaussianNoiseStabilitySet (n := n) A θ ≥ borellJ (1 / 2) (1 / 2) θ - δθ
  hη_pos : 0 < η
  hη0 : 0 ≤ η
  hη_le : η ≤ δθ
  hη_le_quarter : η ≤ (1 / 4 : ℝ)
  ht₀_left : section6_paperBaseTime θ < t₀
  ht₀_right : t₀ < section6_paperTopTime ε θ
  hs0 : 0 ≤ s
  hμB :
    gaussianMeasure' n {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} = (1 / 2 : ℝ)
  hεclose_def :
    εcloseTR =
      (1 + max
            ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
              (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + ε)) *
        section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε δθ
  hbranches :
    (s = 0 ∧
      l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime θ) (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n ((section6_paperBaseTime θ) + s)
          (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})) ≤
        εcloseTR ∧
      gaussianMeasure' n
          (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
        section6TimeRevRHS θ εcloseTR) ∨
    ((0 < s ∧
        l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime θ) (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n ((section6_paperBaseTime θ) + s)
            (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})) ≤
          εcloseTR ∧
        gaussianMeasure' n
          (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
        8 *
          max (smallSSetWitnessMeanHalf (section6_paperBaseTime θ) εcloseTR δθ)
            ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt
                (smallSSetWitnessMeanHalf (section6_paperBaseTime θ) εcloseTR δθ))) ∨
      ((1 / 4 : ℝ) + εcloseTR / 2 ≥ gaussianNoiseStabilitySet (n := n) A θ ∧
        gaussianMeasure' n
            (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤ 1))

/-- Construction of `SmallScaleBranchData` for a measurable set `A` of measure `1/2` that is
`δ`-near-optimal at `ρ ∈ (rho0 ε, 1)`, for `0 < ε < 1/4`. -/
def smallScale_branch_data
    {ε ρ δ : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hA : MeasurableSet A) (hμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (hρ0 : UniformPower.rho0 ε < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 < δ)
    (hnear :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1 / 2) (1 / 2) ρ - δ) :
    SmallScaleBranchData n A ε ρ δ := by
  classical
  have hε_piDiv2 : ε < Real.pi / 2 :=
    RobustSetBorell.eps_lt_pi_div_two_of_lt_quarter (hε_lt := hε_lt)
  have hρ_lt_one : ρ < 1 := hρ.2
  have h_deficit :
      borellJ (1 / 2) (1 / 2) ρ - gaussianNoiseStabilitySet (n := n) A ρ ≤ δ := by
    linarith [hnear]
  let hchange :=
    Borell.change_rho_deficit_bound_explicit (n := n)
      (A := A) (hA := hA) (hμ := by simpa [gaussianMeasure] using hμ)
      (ε := ε) (hε := hε) (hε_piDiv2 := le_of_lt hε_piDiv2)
      (ρ := ρ) (hρ0 := by simpa [UniformPower.rho0] using hρ0) (hρ := hρ_lt_one)
      (δ := δ) (hδ := le_of_lt hδ) (h_deficit := h_deficit)
  let k : ℕ := Classical.choose hchange
  let hchange1 := Classical.choose_spec hchange
  let θ : ℝ := Classical.choose hchange1
  have hchange2 := Classical.choose_spec hchange1
  have hθ_def : θ = Real.cos (k * Real.arccos ρ) := hchange2.1
  have hθwin : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε) := hchange2.2.1
  have h_deficit_θ :
      borellJ (1 / 2) (1 / 2) θ - gaussianNoiseStabilitySet (n := n) A θ ≤
        ((Real.pi / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ := hchange2.2.2
  set δθ : ℝ := ((Real.pi / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ
  have hδθ_pos : 0 < δθ := by
    have hsqrt_pos : 0 < Real.sqrt (2 * (1 - ρ)) := by
      have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
      exact Real.sqrt_pos.2 this
    have hfactor_pos : 0 < (Real.pi / 2) / Real.sqrt (2 * (1 - ρ)) + 1 := by
      have : 0 < (Real.pi / 2) / Real.sqrt (2 * (1 - ρ)) := div_pos (by positivity) hsqrt_pos
      linarith
    exact mul_pos hfactor_pos hδ
  have hnear_θ :
      gaussianNoiseStabilitySet (n := n) A θ ≥ borellJ (1 / 2) (1 / 2) θ - δθ := by
    have : borellJ (1 / 2) (1 / 2) θ - gaussianNoiseStabilitySet (n := n) A θ ≤ δθ := by
      simpa [δθ] using h_deficit_θ
    linarith
  set η : ℝ := min δθ (1 / 4 : ℝ)
  have hη_pos : 0 < η := by
    have : (0 : ℝ) < (1 / 4 : ℝ) := by norm_num
    exact lt_min_iff.2 ⟨hδθ_pos, this⟩
  have hη0 : 0 ≤ η := le_of_lt hη_pos
  have hη_le : η ≤ δθ := by simp [η]
  have hη_le_quarter : η ≤ (1 / 4 : ℝ) := by simp [η]
  have hθ_pos : 0 < θ :=
    BorellTexUniform.WitnessPower.theta_pos_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_piDiv2 hθwin
  have hθ_lt_one : θ < 1 :=
    BorellTexUniform.WitnessPower.theta_lt_one_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_piDiv2 hθwin
  let hwit :=
    robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed
      (n := n) (α := ε) (hα := hε)
      (A := A) (hA := hA) (hμ := hμ)
      (ρ := θ) (hρ := ⟨hθ_pos, hθ_lt_one⟩)
      (δ := δθ) (hδ := hδθ_pos)
      (h_near_opt := hnear_θ) (η := η) hη_pos
  let a : Fin n → ℝ := Classical.choose hwit
  let hwit1 := Classical.choose_spec hwit
  let b : ℝ := Classical.choose hwit1
  let hwit2 := Classical.choose_spec hwit1
  let t₀ : ℝ := Classical.choose hwit2
  let hwit3 := Classical.choose_spec hwit2
  let s : ℝ := Classical.choose hwit3
  let hwit4 := Classical.choose_spec hwit3
  let εcloseTR : ℝ := Classical.choose hwit4
  have hwit5 := Classical.choose_spec hwit4
  rcases hwit5 with ⟨ht₀_left, ht₀_right, hs0, hμB, hεclose_def, hbranches⟩
  exact
    { θ := θ
      δθ := δθ
      η := η
      a := a
      b := b
      t₀ := t₀
      s := s
      εcloseTR := εcloseTR
      hθwin := hθwin
      hδθ_def := rfl
      hδθ_pos := hδθ_pos
      hnear_θ := hnear_θ
      hη_pos := hη_pos
      hη0 := hη0
      hη_le := hη_le
      hη_le_quarter := hη_le_quarter
      ht₀_left := ht₀_left
      ht₀_right := ht₀_right
      hs0 := hs0
      hμB := hμB
      hεclose_def := hεclose_def
      hbranches := hbranches }

/-- The transferred deficit satisfies `δθ ≤ Ktrans · X` with `X = δ/√(1-ρ)`. -/
lemma SmallScaleBranchData.deltaTransfer_le
    {ε ρ δ X : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (d : SmallScaleBranchData n A ε ρ δ)
    (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 < δ)
    (hX : X = δ / Real.sqrt (1 - ρ)) :
    d.δθ ≤ RobustSetBorell.Ktrans * X := by
  have := RobustSetBorell.deltaTransfer_le_Ktrans_mul_X (ρ := ρ) (δ := δ) hρ (le_of_lt hδ)
  simpa [hX, d.hδθ_def] using this

lemma SmallScaleBranchData.deltaTransfer_half
    {ε ρ δ X : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (d : SmallScaleBranchData n A ε ρ δ)
    (hX_le : X ≤ UniformPower.xcut ε)
    (hδθ_le : d.δθ ≤ RobustSetBorell.Ktrans * X) :
    d.δθ ≤ (1 / 2 : ℝ) := by
  have hXcut_le1 : UniformPower.xcut ε ≤ 1 / (2 * RobustSetBorell.Ktrans) := by
    dsimp [UniformPower.xcut]
    exact min_le_left _ _
  have hX_le' : X ≤ 1 / (2 * RobustSetBorell.Ktrans) := le_trans hX_le hXcut_le1
  have hKpos : 0 < RobustSetBorell.Ktrans := RobustSetBorell.Ktrans_pos
  have hmul :
      RobustSetBorell.Ktrans * X ≤
        RobustSetBorell.Ktrans * (1 / (2 * RobustSetBorell.Ktrans)) :=
    mul_le_mul_of_nonneg_left hX_le' (le_of_lt hKpos)
  have : RobustSetBorell.Ktrans * X ≤ (1 / 2 : ℝ) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hKpos.ne'] using hmul
  exact le_trans hδθ_le this

lemma SmallScaleBranchData.deltaTransfer_gap
    {ε ρ δ X : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (d : SmallScaleBranchData n A ε ρ δ)
    (hX_le : X ≤ UniformPower.xcut ε)
    (hδθ_le : d.δθ ≤ RobustSetBorell.Ktrans * X) :
    d.δθ ≤ UniformPower.gap ε / 2 := by
  have hXcut_le : UniformPower.xcut ε ≤ UniformPower.gap ε / (2 * RobustSetBorell.Ktrans) := by
    dsimp [UniformPower.xcut]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hX_le' : X ≤ UniformPower.gap ε / (2 * RobustSetBorell.Ktrans) := le_trans hX_le hXcut_le
  have hKpos : 0 < RobustSetBorell.Ktrans := RobustSetBorell.Ktrans_pos
  have hmul :
      RobustSetBorell.Ktrans * X ≤
        RobustSetBorell.Ktrans * (UniformPower.gap ε / (2 * RobustSetBorell.Ktrans)) :=
    mul_le_mul_of_nonneg_left hX_le' (le_of_lt hKpos)
  have : RobustSetBorell.Ktrans * X ≤ UniformPower.gap ε / 2 := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hKpos.ne'] using hmul
  exact le_trans hδθ_le this

/-- If `δθ ≤ 1/2`, then `εcloseTR ≤ closeTRConst ε · δθ^p`. -/
lemma SmallScaleBranchData.closeTR_le
    {ε ρ δ : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (d : SmallScaleBranchData n A ε ρ δ)
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hε_piDiv2 : ε < Real.pi / 2)
    (hscale_pos : 0 < RobustSetBorell.closeTRScaleConst ε)
    (hδθ_half : d.δθ ≤ (1 / 2 : ℝ)) :
    d.εcloseTR ≤ RobustSetBorell.closeTRConst ε * d.δθ ^ (UniformPower.p ε) := by
  let p : ℝ := UniformPower.p ε
  have hscale_le : (1 + max
      ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
        (1 / Real.sqrt (1 - Real.exp (-2 * (d.t₀ + d.s))))) 8) ^ (1 / (1 + ε)) ≤
        RobustSetBorell.closeTRScaleConst ε :=
    RobustSetBorell.closeTRScale_bound (ε := ε) (θ := d.θ) (t₀ := d.t₀) (s := d.s)
      hε hε_lt d.hθwin d.ht₀_left d.hs0
  have hwit_le :
      section6_paperSameTimeWitnessKminMixed_paper d.η d.θ d.t₀ ε d.δθ ≤
        BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta ε * d.δθ ^ p := by
    simpa [p, UniformPower.p] using
      (BorellTexUniform.WitnessPower.section6_paperSameTimeWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow_eta
        (ε := ε) (θ := d.θ) (t₀ := d.t₀) (X := d.δθ) (η := d.η)
        hε hε_lt hε_piDiv2 d.hθwin d.ht₀_left (le_of_lt d.hδθ_pos) hδθ_half
        d.hη0 d.hη_le d.hη_le_quarter)
  calc
    d.εcloseTR
        = (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (d.t₀ + d.s))))) 8) ^ (1 / (1 + ε)) *
            section6_paperSameTimeWitnessKminMixed_paper d.η d.θ d.t₀ ε d.δθ := d.hεclose_def
    _ ≤ RobustSetBorell.closeTRScaleConst ε *
          (BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta ε * d.δθ ^ p) := by
            have hwit_nonneg :
                0 ≤ section6_paperSameTimeWitnessKminMixed_paper d.η d.θ d.t₀ ε d.δθ :=
              section6_paperSameTimeWitnessKminMixed_paper_nonneg (η := d.η) (ρ := d.θ)
                (t₀ := d.t₀) (α := ε) (δ := d.δθ)
            exact mul_le_mul hscale_le hwit_le hwit_nonneg (le_of_lt hscale_pos)
    _ = RobustSetBorell.closeTRConst ε * d.δθ ^ p := by
          simp [RobustSetBorell.closeTRConst, mul_left_comm, mul_comm]

/-- Below the cutoff `X ≤ xcut ε`, the closeness bound satisfies `εcloseTR ≤ gap ε / 2`. -/
lemma SmallScaleBranchData.closeTR_gap
    {ε ρ δ X : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (d : SmallScaleBranchData n A ε ρ δ)
    (hε : 0 < ε)
    (hp_pos : 0 < UniformPower.p ε)
    (hX0 : 0 ≤ X) (hX_le : X ≤ UniformPower.xcut ε)
    (hclose_pos : 0 < RobustSetBorell.closeTRConst ε)
    (hδθ_le : d.δθ ≤ RobustSetBorell.Ktrans * X)
    (hcloseTR_le : d.εcloseTR ≤ RobustSetBorell.closeTRConst ε * d.δθ ^ UniformPower.p ε) :
    d.εcloseTR ≤ UniformPower.gap ε / 2 := by
  let p : ℝ := UniformPower.p ε
  let Cclose : ℝ := RobustSetBorell.closeTRConst ε
  let Acrit : ℝ := (UniformPower.gap ε / 2) / (Cclose * (RobustSetBorell.Ktrans ^ p))
  have hAcrit_pos : 0 < Acrit := by
    have hkpow_pos : 0 < RobustSetBorell.Ktrans ^ p := Real.rpow_pos_of_pos RobustSetBorell.Ktrans_pos _
    have hden_pos : 0 < Cclose * (RobustSetBorell.Ktrans ^ p) := by
      dsimp [Cclose]
      exact mul_pos hclose_pos hkpow_pos
    have hnum_pos : 0 < (UniformPower.gap ε / 2 : ℝ) := by
      exact div_pos (UniformPower.gap_pos (hε := hε)) (by norm_num)
    exact div_pos hnum_pos hden_pos
  have hX_leA : X ≤ Acrit ^ (1 / p) := by
    have hXcut_le : UniformPower.xcut ε ≤ Acrit ^ (1 / p) := by
      dsimp [Acrit, Cclose, p]
      exact UniformPower.xcut_le_closeTR_crit ε
    exact le_trans hX_le hXcut_le
  have hp0 : 0 ≤ p := le_of_lt hp_pos
  have hXp_le : X ^ p ≤ Acrit := by
    have h1 : X ^ p ≤ (Acrit ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow hX0 hX_leA hp0
    have h2 : (Acrit ^ (1 / p)) ^ p = Acrit := by
      have hp_ne : p ≠ 0 := ne_of_gt hp_pos
      calc
        (Acrit ^ (1 / p)) ^ p = Acrit ^ ((1 / p) * p) :=
          (Real.rpow_mul (le_of_lt hAcrit_pos) (1 / p) p).symm
        _ = Acrit ^ (1 : ℝ) := by rw [one_div_mul_cancel hp_ne]
        _ = Acrit := by simp
    exact le_trans h1 (le_of_eq h2)
  have hδθp_le : d.δθ ^ p ≤ (RobustSetBorell.Ktrans ^ p) * Acrit := by
    have hδθp_leKX : d.δθ ^ p ≤ (RobustSetBorell.Ktrans * X) ^ p :=
      Real.rpow_le_rpow (le_of_lt d.hδθ_pos) hδθ_le hp0
    have hmul : (RobustSetBorell.Ktrans * X) ^ p = (RobustSetBorell.Ktrans ^ p) * (X ^ p) :=
      Real.mul_rpow (le_of_lt RobustSetBorell.Ktrans_pos) hX0
    have hXp_le' :
        (RobustSetBorell.Ktrans ^ p) * (X ^ p) ≤ (RobustSetBorell.Ktrans ^ p) * Acrit :=
      RobustSetBorell.mul_le_mul_of_nonneg_left_rpow
        (K := RobustSetBorell.Ktrans) (p := p) (a := X ^ p) (b := Acrit)
        RobustSetBorell.Ktrans_pos hXp_le
    exact le_trans hδθp_leKX (le_trans (le_of_eq hmul) hXp_le')
  have hclose' : d.εcloseTR ≤ Cclose * ((RobustSetBorell.Ktrans ^ p) * Acrit) := by
    have hclose0 : d.εcloseTR ≤ Cclose * (d.δθ ^ p) := by
      simpa [Cclose, p, UniformPower.p] using hcloseTR_le
    have hclose1 : Cclose * (d.δθ ^ p) ≤ Cclose * ((RobustSetBorell.Ktrans ^ p) * Acrit) := by
      exact RobustSetBorell.mul_le_mul_of_nonneg_left_real hδθp_le (le_of_lt hclose_pos)
    exact le_trans hclose0 hclose1
  have hfinal : Cclose * ((RobustSetBorell.Ktrans ^ p) * Acrit) = UniformPower.gap ε / 2 := by
    have hkpow_ne : (RobustSetBorell.Ktrans ^ p : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos RobustSetBorell.Ktrans_pos p).ne'
    dsimp [Acrit, Cclose]
    field_simp [hclose_pos.ne', hkpow_ne, mul_assoc, mul_left_comm, mul_comm]
  exact le_trans hclose' (le_of_eq hfinal)

end BorellTexUniform

end

end Gaussian.RobustBorell
