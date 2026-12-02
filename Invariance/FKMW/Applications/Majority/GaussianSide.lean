import Gaussian.Borell.Nonrobust
import Gaussian.Borell.J.Lipschitz
import Gaussian.NoiseStability.Squared
import Gaussian.NoiseOp.Multilinear
import Gaussian.NoiseOp.MeasurePreserving
import Gaussian.Linear.MultilinearParseval
import Gaussian.NoiseStability.Coupling

/-!
# Gaussian side of Majority is Stablest on the slice

Steps (3) and (4) of the proof of Theorem 6.3 of Filmus, Kindler, Mossel and Wimmer, *Invariance
principle on the slice*.  For a multilinear polynomial `P` on standard Gaussian space, with
`F = P` and `g̃ = clamp_{[0,1]} F`, there is `L ≥ 0` (a Lipschitz constant of `Γ_ρ`) such that

  `E[Sq(U_{√ρ} F)] ≤ Γ_ρ(μ) + (2 + L) E[dist_{[0,1]}(F)] + L |E[F] - μ|`

for every real `μ` (`gaussian_sq_noise_le_borelGamma`), where `U_{√ρ} F` is the noisy polynomial
`scaleByCard √ρ P` (`gaussianNoiseOp_eval_eq_eval_scaleByCard`), `Sq` is the clamped square
and `Γ_ρ = borelGamma ρ`.  Ingredients: `U_{√ρ}` is an `L¹` contraction (proved here for
integrable functions, `noiseOp_abs_mean_le`), `Sq` is 2-Lipschitz, `stab_ρ[g̃] = E[Sq(U_{√ρ} g̃)]`
(`gaussianNoiseStability_as_Sq`), Borell's theorem (`borell_gaussian_stability_bound_measurable`)
and the Lipschitz bound for `Γ_ρ` (`borelGamma_lipschitz`).
-/

namespace Invariance.FKMW

section

namespace Applications

namespace Majority
open Boolean Gaussian

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The noise-operator integrand of a multilinear polynomial is integrable for each `x`. -/
lemma integrable_eval_affine (P : MultilinearPoly n) (a b : ℝ) (x : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => P.eval (fun i => a * x i + b * z i)) (Gaussian.gaussianPi n) := by
  classical
  unfold MultilinearPoly.eval
  refine integrable_finsetSum _ (fun S _ => ?_)
  exact (Gaussian.Multilinear.integrable_prod_affine_pi S a b x).const_mul _

/-- `U_ρ` is an `L¹` contraction on integrable functions: `E|∫ h(ρx + √(1-ρ²)z) dz| ≤ E|h|`. -/
lemma noiseOp_abs_mean_le (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) (h : (Fin n → ℝ) → ℝ) (hm : Measurable h)
    (hi : Integrable h (Gaussian.gaussianPi n)) :
    Integrable (fun x => ∫ z, h (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂Gaussian.gaussianPi n)
        (Gaussian.gaussianPi n) ∧
      Gaussian.gaussianMean n (fun x => |∫ z, h (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)
        ∂Gaussian.gaussianPi n|) ≤ Gaussian.gaussianMean n (fun x => |h x|) := by
  have hmp := Gaussian.measurePreserving_stdCouplingVec (n := n) ρ hρ
  have hT : Measurable (Gaussian.stdCouplingVec (n := n) ρ) :=
    Gaussian.measurable_stdCouplingVec ρ
  have hint : Integrable (fun xz => h (Gaussian.stdCouplingVec (n := n) ρ xz))
      ((Gaussian.gaussianPi n).prod (Gaussian.gaussianPi n)) := by
    have : Integrable h (((Gaussian.gaussianPi n).prod (Gaussian.gaussianPi n)).map
        (Gaussian.stdCouplingVec (n := n) ρ)) := by rw [hmp.map_eq]; exact hi
    exact (integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable).1 this
  have hint_abs := hint.abs
  refine ⟨hint.integral_prod_left, ?_⟩
  have h1 : ∫ xz, |h (Gaussian.stdCouplingVec (n := n) ρ xz)|
      ∂((Gaussian.gaussianPi n).prod (Gaussian.gaussianPi n)) = ∫ y, |h y| ∂Gaussian.gaussianPi n := by
    have := integral_map (μ := (Gaussian.gaussianPi n).prod (Gaussian.gaussianPi n)) hT.aemeasurable
      (f := fun y => |h y|) (by rw [hmp.map_eq]; exact hm.abs.aestronglyMeasurable)
    rw [hmp.map_eq] at this
    exact this.symm
  have h2 := integral_prod (fun xz => |h (Gaussian.stdCouplingVec (n := n) ρ xz)|) hint_abs
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [← h1, h2]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
    hint_abs.integral_prod_left (Filter.Eventually.of_forall fun x => ?_)
  show _ ≤ ∫ y, |h (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * y i)| ∂Gaussian.gaussianPi n
  have := norm_integral_le_integral_norm (μ := Gaussian.gaussianPi n)
    (fun z => h (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
  simp only [Real.norm_eq_abs] at this
  exact this

lemma measurable_clamp01 : Measurable clamp01 := clamp01_lipschitz.continuous.measurable

/-- **Gaussian side of Theorem 6.3** (steps (3)–(4) of the paper's proof): for `0 < ρ < 1` there
is `L ≥ 0` such that for every multilinear polynomial `P` and every real `μ`,
`E[Sq(U_{√ρ} P)] ≤ Γ_ρ(μ) + (2 + L) E[dist_{[0,1]}(P)] + L |E[P] - μ|` under the standard
Gaussian measure. -/
theorem gaussian_sq_noise_le_borelGamma (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {n : ℕ} (P : MultilinearPoly n) (μ : ℝ),
    Gaussian.gaussianMean n (fun z => clampedSq ((Slice.MultilinearPoly.scaleByCard (Real.sqrt ρ) P).eval z)) ≤
      borelGamma ρ μ + (2 + L) * Gaussian.gaussianMean n (fun z => distToUnitInterval (P.eval z)) +
        L * |Gaussian.gaussianMean n (fun z => P.eval z) - μ| := by
  obtain ⟨L, hL0, hL⟩ := borelGamma_lipschitz ρ hρ
  refine ⟨L, hL0.le, fun {n} P μ => ?_⟩
  set s : ℝ := Real.sqrt ρ with hs
  have hs_sq : s ^ 2 ≤ 1 := by rw [hs, Real.sq_sqrt hρ.1.le]; exact hρ.2.le
  set F : (Fin n → ℝ) → ℝ := fun z => P.eval z with hFdef
  set g : (Fin n → ℝ) → ℝ := clampFunction F with hgdef
  have hF_meas : Measurable F := MultilinearPoly.measurable_eval P
  have hg_meas : Measurable g := measurable_clamp01.comp hF_meas
  have hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := clampFunction_bounded F
  have hF_int : Integrable F (Gaussian.gaussianPi n) := Gaussian.Multilinear.integrable_eval P
  have hg_int : Integrable g (Gaussian.gaussianPi n) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro x; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hg_bdd x]
  set η : ℝ := Gaussian.gaussianMean n (fun z => distToUnitInterval (F z)) with hη
  -- the noisy functions `U_{√ρ} F` and `U_{√ρ} g̃`
  set UF : (Fin n → ℝ) → ℝ := fun x => gaussianNoiseOp n s F x with hUF
  set Ug : (Fin n → ℝ) → ℝ := fun x => gaussianNoiseOp n s g x with hUg
  have hUF_eq : ∀ x, UF x = (Slice.MultilinearPoly.scaleByCard s P).eval x := fun x =>
    Gaussian.MultilinearPoly.gaussianNoiseOp_eval_eq_eval_scaleByCard P s x
  have hdiff_eq : ∀ x, UF x - Ug x =
      ∫ z, (F - g) (fun i => s * x i + Real.sqrt (1 - s ^ 2) * z i) ∂Gaussian.gaussianPi n := by
    intro x
    have h1 : Integrable (fun z : Fin n → ℝ => F (fun i => s * x i + Real.sqrt (1 - s ^ 2) * z i))
        (Gaussian.gaussianPi n) := integrable_eval_affine P s _ x
    have h2 : Integrable (fun z : Fin n → ℝ => g (fun i => s * x i + Real.sqrt (1 - s ^ 2) * z i))
        (Gaussian.gaussianPi n) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall ?_)
      · exact (hg_meas.comp (Measurable.of_eval fun i =>
          measurable_const.add (measurable_const.mul (measurable_pi_apply i)))).aestronglyMeasurable
      · intro z; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hg_bdd (fun i => s * x i + Real.sqrt (1 - s ^ 2) * z i)]
    simp only [hUF, hUg, gaussianNoiseOp, Pi.sub_apply]
    rw [integral_sub h1 h2]
  obtain ⟨hdiff_int, hdiff_le⟩ := noiseOp_abs_mean_le s hs_sq (F - g) (hF_meas.sub hg_meas)
    (hF_int.sub hg_int)
  have hdiff_int' : Integrable (fun x => UF x - Ug x) (Gaussian.gaussianPi n) := by
    simpa only [hdiff_eq] using hdiff_int
  have hL1 : Gaussian.gaussianMean n (fun x => |UF x - Ug x|) ≤ η := by
    have e1 : Gaussian.gaussianMean n (fun x => |UF x - Ug x|) = Gaussian.gaussianMean n (fun x =>
        |∫ z, (F - g) (fun i => s * x i + Real.sqrt (1 - s ^ 2) * z i) ∂Gaussian.gaussianPi n|) := by
      simp only [hdiff_eq]
    rw [e1]
    refine hdiff_le.trans (le_of_eq ?_)
    rw [hη, ← clamp_l1_diff_eq_distToInterval]
    rfl
  have hUF_meas : Measurable UF := by
    have : UF = fun x => (Slice.MultilinearPoly.scaleByCard s P).eval x := funext hUF_eq
    rw [this]; exact MultilinearPoly.measurable_eval _
  have hUg_ae : AEStronglyMeasurable Ug (Gaussian.gaussianPi n) := by
    have : Ug = fun x => UF x - (UF x - Ug x) := by funext x; ring
    rw [this]
    exact hUF_meas.aestronglyMeasurable.sub hdiff_int'.aestronglyMeasurable
  have hSqUF_int : Integrable (fun x => clampedSq (UF x)) (Gaussian.gaussianPi n) := by
    refine Integrable.of_bound (measurable_clampedSq.comp hUF_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [clampedSq_bounded (UF x)]
  have hSqUg_int : Integrable (fun x => clampedSq (Ug x)) (Gaussian.gaussianPi n) := by
    refine Integrable.of_bound (measurable_clampedSq.comp_aemeasurable
      hUg_ae.aemeasurable).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [clampedSq_bounded (Ug x)]
  have hSq_close : Gaussian.gaussianMean n (fun x => clampedSq (UF x)) ≤
      Gaussian.gaussianMean n (fun x => clampedSq (Ug x)) + 2 * η := by
    have hlip : ∀ x, clampedSq (UF x) ≤ clampedSq (Ug x) + 2 * |UF x - Ug x| := by
      intro x
      have := clampedSq_lipschitz.dist_le_mul (UF x) (Ug x)
      rw [Real.dist_eq, Real.dist_eq] at this
      have h' := le_abs_self (clampedSq (UF x) - clampedSq (Ug x))
      push_cast at this
      linarith
    have hmono := integral_mono hSqUF_int (hSqUg_int.add (hdiff_int'.abs.const_mul 2)) hlip
    unfold Gaussian.gaussianMean _root_.gaussianMean at hL1 ⊢
    simp only [Pi.add_apply] at hmono
    rw [integral_add hSqUg_int (hdiff_int'.abs.const_mul 2), integral_const_mul] at hmono
    linarith
  -- Borell for the clamped function
  have hstab : gaussianNoiseStability n ρ g = Gaussian.gaussianMean n (fun x => clampedSq (Ug x)) := by
    simpa [hUg, hs] using gaussianNoiseStability_as_Sq n ρ g hρ.1.le hρ.2.le hg_bdd hg_meas
  have hborell := Gaussian.borell_gaussian_stability_bound_measurable n g ρ hρ hg_meas hg_bdd
    (Gaussian.gaussianMean n g) rfl
  -- the mean of the clamped function
  have hmean_g : |Gaussian.gaussianMean n g - Gaussian.gaussianMean n F| ≤ η := by
    have e : Gaussian.gaussianMean n g - Gaussian.gaussianMean n F = ∫ x, (g x - F x) ∂Gaussian.gaussianPi n := by
      unfold Gaussian.gaussianMean _root_.gaussianMean
      rw [integral_sub hg_int hF_int]
    rw [e]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    rw [hη, ← clamp_l1_diff_eq_distToInterval]
    unfold Gaussian.gaussianMean _root_.gaussianMean
    congr 1; funext x; rw [abs_sub_comm]
  have hΓ : borelGamma ρ (Gaussian.gaussianMean n g) ≤ borelGamma ρ μ + L * |Gaussian.gaussianMean n g - μ| := by
    have := hL (Gaussian.gaussianMean n g) μ
    linarith [le_abs_self (borelGamma ρ (Gaussian.gaussianMean n g) - borelGamma ρ μ)]
  have htri : |Gaussian.gaussianMean n g - μ| ≤ η + |Gaussian.gaussianMean n F - μ| := by
    calc |Gaussian.gaussianMean n g - μ| = |(Gaussian.gaussianMean n g - Gaussian.gaussianMean n F) + (Gaussian.gaussianMean n F - μ)| := by
          ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hmean_g le_rfl)
  have hgoal_eq : (fun z => clampedSq ((Slice.MultilinearPoly.scaleByCard s P).eval z)) =
      fun x => clampedSq (UF x) := by funext x; rw [hUF_eq]
  rw [hgoal_eq]
  have : Gaussian.gaussianMean n (fun z => P.eval z) = Gaussian.gaussianMean n F := rfl
  rw [this]
  have := mul_le_mul_of_nonneg_left htri hL0.le
  linarith

end

end Majority

end Applications

end

end Invariance.FKMW
