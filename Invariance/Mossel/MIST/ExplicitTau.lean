import Invariance.Mossel.MIST.AlphaBounds
import Invariance.Mossel.MIST.QuantitativeSmoothing
import Invariance.Mossel.MIST.UniformPower
import Invariance.Mossel.MIST.ZeroCorrelation

/-!
# Explicit `τ` for Mossel's two-function MIST theorem

This file carries out the final scalar parameter arithmetic for Theorem 6.3 (Majority Is Stablest,
MIST) of Mossel, *Gaussian bounds for noise correlation of functions*. The analytic results it uses
provide:

* the quantitative smoothing scale `γ = Ω(ε(1-ρ)/log(1/ε))`;
* an `α`-uniform smoothed `ζ` power-law constant;
* an absolute bound on the cutoff-denominator inflation.

The file compares the paper's displayed threshold

`τ = ε ^ (C log(1/α) log(1/ε) / (ε(1-ρ)))`

with these power-law budgets, and proves Theorem 6.3 with this `τ` for `0 < ε ≤ 1/2`.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

/-- The threshold `τ = ε ^ (C log(1/α) log(1/ε) / (ε(1-ρ)))` displayed in Mossel's
Theorem 6.3. -/
def mistPaperExplicitTau (C α ρ ε : ℝ) : ℝ :=
  ε ^ (C * Real.log (1 / α) * Real.log (1 / ε) / (ε * (1 - ρ)))

/-- Compare a paper power-form threshold to an arbitrary lower power-budget base. -/
lemma mistPaperExplicitTau_le_base_rpow_of_base_power
    {C α ρ ε base S p : ℝ}
    (hε0 : 0 < ε) (hεle1 : ε ≤ 1)
    (hp0 : 0 ≤ p)
    (hbase : ε ^ S ≤ base)
    (hExp :
      S * p ≤ C * Real.log (1 / α) * Real.log (1 / ε) /
        (ε * (1 - ρ))) :
    mistPaperExplicitTau C α ρ ε ≤ base ^ p := by
  have hleft :
      ε ^ (C * Real.log (1 / α) * Real.log (1 / ε) /
          (ε * (1 - ρ))) ≤ ε ^ (S * p) := by
    apply Real.rpow_le_rpow_of_exponent_ge hε0 hεle1
    exact hExp
  have hpow : (ε ^ S) ^ p = ε ^ (S * p) := by
    rw [Real.rpow_mul hε0.le]
  have hright : ε ^ (S * p) ≤ base ^ p := by
    rw [← hpow]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hε0.le S) hbase hp0
  exact hleft.trans hright

/-- Lower bound the linear `ε/(4C)` budget base by a fixed power of `ε`. -/
lemma explicitTau_linear_base_power_le
    {ε Cfin : ℝ} {s S : ℕ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hs : (1 / 2 : ℝ) ^ s ≤ 1 / (4 * Cfin))
    (hS : s + 1 ≤ S) :
    ε ^ (S : ℝ) ≤ (ε / 4) / Cfin := by
  have hεnonneg : 0 ≤ ε := hε0.le
  have hεle1 : ε ≤ 1 := by linarith
  have hpowS_le : ε ^ (S : ℝ) ≤ ε ^ ((s + 1 : ℕ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hε0 hεle1
    exact_mod_cast hS
  have hpow_nat : ε ^ (s + 1) ≤ ε * ((1 / 2 : ℝ) ^ s) := by
    calc
      ε ^ (s + 1) = ε ^ s * ε := by rw [pow_succ']; ring
      _ ≤ (1 / 2 : ℝ) ^ s * ε := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hεnonneg hεhalf s) hεnonneg
      _ = ε * ((1 / 2 : ℝ) ^ s) := by ring
  have htarget_nat : ε ^ (s + 1) ≤ (ε / 4) / Cfin := by
    calc
      ε ^ (s + 1) ≤ ε * ((1 / 2 : ℝ) ^ s) := hpow_nat
      _ ≤ ε * (1 / (4 * Cfin)) := by gcongr
      _ = (ε / 4) / Cfin := by ring
  rw [← Real.rpow_natCast] at htarget_nat
  exact hpowS_le.trans htarget_nat

/-- Lower bound the quadratic `(ε/16)^2/C` budget base by a fixed power of `ε`. -/
lemma explicitTau_quadratic_base_power_le
    {ε Cfin : ℝ} {s S : ℕ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hs : (1 / 2 : ℝ) ^ s ≤ 1 / (256 * Cfin))
    (hS : s + 2 ≤ S) :
    ε ^ (S : ℝ) ≤ (((ε / 16) ^ (2 : ℕ)) / Cfin) := by
  have hεnonneg : 0 ≤ ε := hε0.le
  have hεle1 : ε ≤ 1 := by linarith
  have hpowS_le : ε ^ (S : ℝ) ≤ ε ^ ((s + 2 : ℕ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hε0 hεle1
    exact_mod_cast hS
  have hpow_nat : ε ^ (s + 2) ≤ ε ^ (2 : ℕ) * ((1 / 2 : ℝ) ^ s) := by
    calc
      ε ^ (s + 2) = ε ^ s * ε ^ (2 : ℕ) := by
        rw [show s + 2 = s + (2 : ℕ) by omega, pow_add]
      _ ≤ (1 / 2 : ℝ) ^ s * ε ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hεnonneg hεhalf s) (sq_nonneg ε)
      _ = ε ^ (2 : ℕ) * ((1 / 2 : ℝ) ^ s) := by ring
  have htarget_nat : ε ^ (s + 2) ≤ (((ε / 16) ^ (2 : ℕ)) / Cfin) := by
    calc
      ε ^ (s + 2) ≤ ε ^ (2 : ℕ) * ((1 / 2 : ℝ) ^ s) := hpow_nat
      _ ≤ ε ^ (2 : ℕ) * (1 / (256 * Cfin)) := by gcongr
      _ = ((ε / 16) ^ (2 : ℕ)) / Cfin := by ring
  rw [← Real.rpow_natCast] at htarget_nat
  exact hpowS_le.trans htarget_nat

/--
The quantitative smoothing lower bound controls the internal power-law
exponent by the paper exponent.
-/
lemma explicitTau_internal_exponent_le
    {S B C α ρ ε γ c : ℝ}
    (hS : 0 ≤ S) (hB : 0 < B)
    (hC : S * (6 * B * 32) ≤ C)
    (hK : 0 < Real.log (1 / α))
    (hL : 0 < Real.log (1 / ε))
    (hε : 0 < ε) (hρden : 0 < 1 - ρ)
    (hγ : ε * (1 - ρ) / (32 * Real.log (1 / ε)) ≤ γ)
    (hγ0 : 0 < γ)
    (hc : c = (1 / 6) / B) :
    S * (Real.log (1 / α) / (c * γ)) ≤
      C * Real.log (1 / α) * Real.log (1 / ε) / (ε * (1 - ρ)) := by
  let K := Real.log (1 / α)
  let L := Real.log (1 / ε)
  subst c
  have hdenγ : 0 < ε * (1 - ρ) / (32 * L) := by positivity
  have hinvγ : 1 / γ ≤ 1 / (ε * (1 - ρ) / (32 * L)) := by
    exact one_div_le_one_div_of_le hdenγ hγ
  have hcalc : K / (((1 / 6 : ℝ) / B) * γ) = K * (6 * B) * (1 / γ) := by
    field_simp [hB.ne', hγ0.ne']
  change S * (K / (((1 / 6 : ℝ) / B) * γ)) ≤
      C * K * L / (ε * (1 - ρ))
  rw [hcalc]
  have hpinv :
      K * (6 * B) * (1 / γ) ≤
        K * (6 * B) * (1 / (ε * (1 - ρ) / (32 * L))) := by
    gcongr
  have hinv_eq :
      1 / (ε * (1 - ρ) / (32 * L)) = 32 * L / (ε * (1 - ρ)) := by
    field_simp [hε.ne', hρden.ne', hL.ne']
  calc
    S * (K * (6 * B) * (1 / γ))
        ≤ S * (K * (6 * B) * (1 / (ε * (1 - ρ) / (32 * L)))) := by
          exact mul_le_mul_of_nonneg_left hpinv hS
    _ = S * (6 * B * 32) * K * L / (ε * (1 - ρ)) := by
          rw [hinv_eq]
          ring
    _ ≤ C * K * L / (ε * (1 - ρ)) := by
          gcongr

namespace MultilinearCoefficientModel

/-- Low-degree influence is monotone in the degree cutoff. -/
theorem lowDegreeInfluence_mono_degree
    {n m : ℕ} (Q : MultilinearCoefficientModel n m) {d₁ d₂ : ℕ}
    (hdeg : d₁ ≤ d₂) (i : Fin n) :
    Q.lowDegreeInfluence d₁ i ≤ Q.lowDegreeInfluence d₂ i := by
  unfold lowDegreeInfluence
  refine Finset.sum_le_sum ?_
  intro σ _hσ
  by_cases hterm₁ : Q.degree σ ≤ d₁ ∧ σ i ≠ 0
  · have hterm₂ : Q.degree σ ≤ d₂ ∧ σ i ≠ 0 :=
      ⟨hterm₁.1.trans hdeg, hterm₁.2⟩
    simp [hterm₁, hterm₂]
  · by_cases hterm₂ : Q.degree σ ≤ d₂ ∧ σ i ≠ 0
    · have hnotdeg₁ : ¬ Q.degree σ ≤ d₁ := by
        intro hdeg₁
        exact hterm₁ ⟨hdeg₁, hterm₂.2⟩
      simp [hterm₂, hnotdeg₁, Q.coeffSq_nonneg σ]
    · simp [hterm₁, hterm₂]

end MultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m : ℕ}

/--
The paper cutoff `floor(log(1/τ) log(1/α))` is antitone in `τ` on the
small-parameter range.
-/
theorem mistPaperLowDegreeCutoff_antitone_tau
    {α τsmall τbig : ℝ}
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hτsmall0 : 0 < τsmall)
    (hτle : τsmall ≤ τbig)
    (hτbighalf : τbig < 1 / 2) :
    mistPaperLowDegreeCutoff α τbig ≤
      mistPaperLowDegreeCutoff α τsmall := by
  have hτbig0 : 0 < τbig := lt_of_lt_of_le hτsmall0 hτle
  have hτsmalllt1 : τsmall < 1 := by linarith
  have hαlt1 : α < 1 := by linarith
  have hKnonneg : 0 ≤ Real.log (1 / α) := by
    exact (Real.log_pos (one_lt_one_div hα0 hαlt1)).le
  have hinv :
      1 / τbig ≤ 1 / τsmall :=
    one_div_le_one_div_of_le hτsmall0 hτle
  have hlog :
      Real.log (1 / τbig) ≤ Real.log (1 / τsmall) :=
    Real.log_le_log (one_div_pos.mpr hτbig0) hinv
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right hlog hKnonneg)

/--
The paper low-degree influence hypothesis is monotone when the threshold is
made smaller.
-/
theorem mistPaperLowDegreeInfluence_mono_tau
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {N : ℕ} {α τsmall τbig : ℝ}
    {f : NonemptyTensorPowerType X N → ℝ}
    {g : NonemptyTensorPowerType Y N → ℝ}
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hτsmall0 : 0 < τsmall)
    (hτle : τsmall ≤ τbig)
    (hτbighalf : τbig < 1 / 2)
    (hInf : MistPaperLowDegreeInfluence PXY EX EY N α τsmall f g) :
    MistPaperLowDegreeInfluence PXY EX EY N α τbig f g := by
  intro i
  have hcut :
      mistPaperLowDegreeCutoff α τbig ≤
        mistPaperLowDegreeCutoff α τsmall :=
    mistPaperLowDegreeCutoff_antitone_tau
      hα0 hαhalf hτsmall0 hτle hτbighalf
  have hleft_cut :
      (pairLeftSourceModel EX N f).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τbig) i
        ≤
      (pairLeftSourceModel EX N f).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τsmall) i :=
    (pairLeftSourceModel EX N f).lowDegreeInfluence_mono_degree hcut i
  have hright_cut :
      (pairRightSourceModel EY N g).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τbig) i
        ≤
      (pairRightSourceModel EY N g).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τsmall) i :=
    (pairRightSourceModel EY N g).lowDegreeInfluence_mono_degree hcut i
  have hleft_small :
      (pairLeftSourceModel EX N f).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τsmall) i
        ≤ τsmall :=
    (le_max_left _ _).trans (hInf i)
  have hright_small :
      (pairRightSourceModel EY N g).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τsmall) i
        ≤ τsmall :=
    (le_max_right _ _).trans (hInf i)
  exact max_le
    ((hleft_cut.trans hleft_small).trans hτle)
    ((hright_cut.trans hright_small).trans hτle)

/-- Uniform MIST conclusions are monotone when the low-influence threshold is made smaller. -/
theorem mistPaperUniformTwoFunctionConclusion_mono_tau
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ρ ε τsmall τbig : ℝ}
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hτsmall0 : 0 < τsmall)
    (hτle : τsmall ≤ τbig)
    (hτbighalf : τbig < 1 / 2)
    (hconcl :
      MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τbig) :
    MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τsmall := by
  intro N f g hfg hInf
  exact hconcl N f g hfg
    (mistPaperLowDegreeInfluence_mono_tau PXY EX EY
      hα0 hαhalf hτsmall0 hτle hτbighalf hInf)

/-- The displayed explicit threshold is positive for positive `ε`. -/
lemma mistPaperExplicitTau_pos
    {C α ρ ε : ℝ} (hε0 : 0 < ε) :
    0 < mistPaperExplicitTau C α ρ ε := by
  dsimp [mistPaperExplicitTau]
  positivity

/-- Increasing the constant in the paper exponent makes the explicit `τ` smaller. -/
lemma mistPaperExplicitTau_antitone_const
    {C₁ C₂ α ρ ε : ℝ}
    (hC : C₁ ≤ C₂)
    (hK : 0 ≤ Real.log (1 / α))
    (hL : 0 ≤ Real.log (1 / ε))
    (hden : 0 < ε * (1 - ρ))
    (hε0 : 0 < ε) (hεle1 : ε ≤ 1) :
    mistPaperExplicitTau C₂ α ρ ε ≤
      mistPaperExplicitTau C₁ α ρ ε := by
  dsimp [mistPaperExplicitTau]
  apply Real.rpow_le_rpow_of_exponent_ge hε0 hεle1
  gcongr

/--
For the small-error range used by the explicit parameter theorem, a large
enough absolute constant makes the displayed threshold less than `1/2`.
-/
lemma mistPaperExplicitTau_lt_half_of_const_ge_ten
    {C α ρ ε : ℝ}
    (hC : (10 : ℝ) ≤ C)
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    mistPaperExplicitTau C α ρ ε < 1 / 2 := by
  have hεle1 : ε ≤ 1 := by linarith
  have hαlt1 : α < 1 := by linarith
  have hKpos : 0 < Real.log (1 / α) :=
    Real.log_pos (one_lt_one_div hα0 hαlt1)
  have htwo_le_inv_eps : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  have hL_ge_log2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) htwo_le_inv_eps
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    exact le_of_lt
      (lt_trans (by norm_num : (1 / 2 : ℝ) < 0.6931471803)
        Real.log_two_gt_d9)
  have hKhalf : (1 / 2 : ℝ) ≤ Real.log (1 / α) := by
    have htwo_le_inv_alpha : (2 : ℝ) ≤ 1 / α := by
      rw [le_div_iff₀ hα0]
      nlinarith
    exact hhalf_le_log2.trans
      (Real.log_le_log (by norm_num) htwo_le_inv_alpha)
  have hLhalf : (1 / 2 : ℝ) ≤ Real.log (1 / ε) :=
    hhalf_le_log2.trans hL_ge_log2
  have hρden : 0 < 1 - ρ := by linarith
  have hden_le : ε * (1 - ρ) ≤ 1 / 2 := by
    have hρden_le : 1 - ρ ≤ 1 := by linarith
    nlinarith
  have hExponent_ge_two :
      (2 : ℝ) ≤
        C * Real.log (1 / α) * Real.log (1 / ε) /
          (ε * (1 - ρ)) := by
    have hleft_le : 2 * (ε * (1 - ρ)) ≤ 1 := by
      nlinarith
    have hright_ge : 1 ≤ C * Real.log (1 / α) * Real.log (1 / ε) := by
      calc
        (1 : ℝ) ≤ 10 * (1 / 2) * (1 / 2) := by norm_num
        _ ≤ C * Real.log (1 / α) * Real.log (1 / ε) := by
          gcongr
    rw [le_div_iff₀ (mul_pos hε0 hρden)]
    nlinarith
  have hτ_le_sq :
      mistPaperExplicitTau C α ρ ε ≤ ε ^ (2 : ℝ) := by
    dsimp [mistPaperExplicitTau]
    apply Real.rpow_le_rpow_of_exponent_ge hε0 hεle1
    exact hExponent_ge_two
  have hεsq : ε ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hε0.le hεhalf 2
  have hsq_half : (1 / 2 : ℝ) ^ (2 : ℕ) < 1 / 2 := by norm_num
  rw [← Real.rpow_natCast] at hεsq
  exact lt_of_le_of_lt (hτ_le_sq.trans hεsq) hsq_half

/--
The uniform explicit-power Gaussian truncation estimate used in the explicit-`τ` form of
Mossel's Theorem 6.3. It combines the finite SVD scalar-hybrid step, the `α`-uniform low-degree
`ζ` power estimate, and the exponential tail absorption into the single rectangular truncation
hypothesis needed by the Borell argument.
-/
theorem rectangularGaussianPairTargetTruncMean_le_uniformExplicitPower_of_mistPaper
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α γ τ B : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hB1 : 1 ≤ B)
    (hBpos : 0 < B)
    (hKbound :
      Real.log (gaussianBlockZetaCjAbsorbBase α 1) + 1 ≤
        B * Real.log (1 / α))
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (hτpos : 0 < τ)
    (hτhalf : τ < 1 / 2)
    (hatomLeft : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperLeftMarginalSeq PXY i) α)
    (hatomRight : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperRightMarginalSeq PXY i) α)
    {N : ℕ}
    {f : NonemptyTensorPowerType X N → ℝ}
    {g : NonemptyTensorPowerType Y N → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hInf : MistPaperLowDegreeInfluence PXY EX EY N α τ f g) :
    rectangularGaussianPairTargetTruncMean
        (gaussianCoefficientScalarTarget
          (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedLeft
            (fun i : ℕ => marginalLeft (PXY i)) N γ f))
        (gaussianCoefficientScalarTarget
          (pairSVDRightChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedRight
            (fun i : ℕ => marginalRight (PXY i)) N γ g))
      ≤ (60 + 10 * Real.exp 1) *
        τ ^ (((1 / 6 : ℝ) / B) * γ / Real.log (1 / α)) := by
  let A : ℝ := gaussianBlockZetaCjAbsorbBase α 1
  let K : ℝ := Real.log (1 / α)
  let c : ℝ := (1 / 6) / B
  have hαlt1 : α < 1 := by linarith
  have hKpos : 0 < K := by
    dsimp [K]
    exact Real.log_pos (one_lt_one_div hα0 hαlt1)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hA : 1 < A := by
    dsimp [A]
    exact one_lt_gaussianBlockZetaCjAbsorbBase α 1
  have hKboundLocal : Real.log A + 1 ≤ B * Real.log (1 / α) := by
    simpa [A] using hKbound
  let dScaled := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
  let dPaper := smoothedTruncationPowerDegree c K τ
  have hd : dScaled = dPaper := by
    dsimp [dScaled, dPaper, c, K]
    exact smoothedTruncationPowerDegree_oneSix_mul_eq
      (B := B) (K := Real.log (1 / α)) (τ := τ) hBpos
  let QL :=
    pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
  let QR :=
    pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
  let Q := mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g
  have hγ0le : 0 ≤ γ := hγ0.le
  have hγ1le : γ ≤ 1 := le_of_lt hγ1
  have hleft_small : ∀ i : Fin (N + 1), QL.lowDegreeInfluence dScaled i ≤ τ := by
    intro i
    simpa [QL, dScaled] using
      mistPaperLeftSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
        PXY EX EY hB1 hα0 hαhalf hτpos hτhalf hγ0le hγ1le
        f g hInf i
  have hright_small : ∀ i : Fin (N + 1), QR.lowDegreeInfluence dScaled i ≤ τ := by
    intro i
    simpa [QR, dScaled] using
      mistPaperRightSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
        PXY EX EY hB1 hα0 hαhalf hτpos hτhalf hγ0le hγ1le
        f g hInf i
  have hleft_var : QL.lowDegreeVariance dScaled ≤ 1 := by
    have hquarter :
        QL.lowDegreeVariance dScaled ≤ 1 / 4 := by
      simpa [QL, dScaled] using
        mistPaperLeftSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
          PXY EX EY hγ0le hγ1le f g hfg dScaled
    linarith
  have hright_var : QR.lowDegreeVariance dScaled ≤ 1 := by
    have hquarter :
        QR.lowDegreeVariance dScaled ≤ 1 / 4 := by
      simpa [QR, dScaled] using
        mistPaperRightSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
          PXY EX EY hγ0le hγ1le f g hfg dScaled
    linarith
  have hsmoothQ :
      ∀ lam : ℝ, 0 < lam →
        (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam
          ≤ 12 * lam ^ (2 : ℕ) +
            2 * A ^ dScaled * ((1 / lam) * Real.sqrt τ) +
            2 * Real.exp (-γ * dScaled) := by
    intro lam hlam
    have hhybrid :
        MistPaperMarginalScalarLowSourceHybridAvailability PXY EX EY N α :=
      mistPaperMarginalScalarLowSourceHybridAvailability_orderedMixed
        PXY EX EY hα0 hatomLeft hatomRight
    rcases hhybrid γ hγ0 hγ1 B hB1 τ hτpos hτhalf
        f g hfg hInf lam hlam with
      ⟨⟨Hleft, Hright⟩⟩
    let leftSource :=
      mistPaperLeftLowDegreeSourceScalarSmoothZetaMean
        PXY EX EY N γ f dScaled lam
    let rightSource :=
      mistPaperRightLowDegreeSourceScalarSmoothZetaMean
        PXY EX EY N γ g dScaled lam
    let leftTarget :=
      mistPaperLeftLowDegreeGaussianSmoothZetaMean
        PXY EX EY N γ f dScaled lam
    let rightTarget :=
      mistPaperRightLowDegreeGaussianSmoothZetaMean
        PXY EX EY N γ g dScaled lam
    let budget : ℝ := A ^ dScaled * ((1 / lam) * Real.sqrt τ)
    have hleft_hyb_abs : |leftTarget - leftSource| ≤ budget := by
      simpa [leftTarget, leftSource, budget, A, QL, dScaled] using
        Hleft.abs_target_sub_source_le_absorbBase_pow
          hlam hleft_small hleft_var
    have hright_hyb_abs : |rightTarget - rightSource| ≤ budget := by
      simpa [rightTarget, rightSource, budget, A, QR, dScaled] using
        Hright.abs_target_sub_source_le_absorbBase_pow
          hlam hright_small hright_var
    have hleft_hyb : leftTarget ≤ leftSource + budget := by
      have hle : leftTarget - leftSource ≤ |leftTarget - leftSource| :=
        le_abs_self _
      linarith
    have hright_hyb : rightTarget ≤ rightSource + budget := by
      have hle : rightTarget - rightSource ≤ |rightTarget - rightSource| :=
        le_abs_self _
      linarith
    have hleft_source :
        leftSource ≤
          6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) := by
      simpa [leftSource, dScaled] using
        mistPaperLeftLowDegreeSourceScalarSmoothZetaMean_le_six_lam_sq_add_expTail
          PXY EX EY hγ0le hγ1le f g hfg dScaled hlam
    have hright_source :
        rightSource ≤
          6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) := by
      simpa [rightSource, dScaled] using
        mistPaperRightLowDegreeSourceScalarSmoothZetaMean_le_six_lam_sq_add_expTail
          PXY EX EY hγ0le hγ1le f g hfg dScaled hlam
    have hexp_sq :
        (Real.exp (-γ * dScaled)) ^ (2 : ℕ)
          ≤ Real.exp (-γ * dScaled) := by
      exact exp_sq_le_self_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hγ0.le) (Nat.cast_nonneg dScaled))
    have htarget_split :
        (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam =
          leftTarget + rightTarget := by
      simpa [Q, leftTarget, rightTarget, dScaled] using
        mistPaperSVDChangedLowDegreeGaussianSmoothZetaMean_eq_scalar_sum
          PXY EX EY γ f g dScaled hlam
    calc
      (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam
          = leftTarget + rightTarget := htarget_split
      _ ≤ (leftSource + budget) + (rightSource + budget) := by
          linarith
      _ ≤
          (6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) + budget) +
          (6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) + budget) := by
          linarith
      _ ≤ 12 * lam ^ (2 : ℕ) + 2 * budget +
          2 * Real.exp (-γ * dScaled) := by
          nlinarith
      _ = 12 * lam ^ (2 : ℕ) +
          2 * A ^ dScaled * ((1 / lam) * Real.sqrt τ) +
          2 * Real.exp (-γ * dScaled) := by
          dsimp [budget]
          ring
  have hpower_scaled :=
    VectorMultilinearCoefficientModel.forall_dim_gaussianZetaMean_le_powerLaw_uniformConstant_explicit_of_smooth_bound_expTail_oneSix
      (k := 2)
      (A := A) (K := B * Real.log (1 / α)) (C₀ := 12) (C₁ := 2) (M := 2)
      hA hKboundLocal (by norm_num) (by norm_num) (by norm_num)
      Q γ τ hγ0 hγ1 hτpos hτhalf hsmoothQ
  have hexp :
      (1 / 6 : ℝ) * γ / (B * K) =
        c * γ / K := by
    dsimp [c]
    exact oneSix_div_mul_exponent_eq
      (B := B) (K := K) (γ := γ) hBpos
  have hlowτ :
      mistPaperSVDChangedLowDegreeGaussianZetaMean PXY EX EY γ f g dPaper
        ≤ (6 * (2 : ℝ) + 12 + 2 + 2 * Real.exp 1 + 1) *
          τ ^ (c * γ / K) := by
    change
      (Q.lowDegreePart dPaper).gaussianZetaMean
        ≤ (6 * (2 : ℝ) + 12 + 2 + 2 * Real.exp 1 + 1) *
          τ ^ (c * γ / K)
    rw [← hd]
    rw [← hexp]
    simpa [Q, dScaled, K, VectorMultilinearCoefficientModel.gaussianZetaMean]
      using hpower_scaled
  have hfull :=
    mistPaperSVDChangedGaussianZetaMean_le_two_lowDegree_add_two_expTail
      PXY EX EY hγ0.le (le_of_lt hγ1) f g hfg dPaper
  have htail_exp :
      Real.exp (-γ * dPaper) ≤
        Real.exp 1 * τ ^ (c * γ / K) := by
    simpa [dPaper, K] using
      exp_neg_gamma_smoothedTruncationPowerDegree_le_exp_one
        (K := K) (c := c) hKpos hc γ τ hγ0 hγ1 hτpos hτhalf
  have htail_sq :
      (Real.exp (-γ * dPaper)) ^ (2 : ℕ) ≤
        Real.exp 1 * τ ^ (c * γ / K) := by
    have hsquare_le :
        (Real.exp (-γ * dPaper)) ^ (2 : ℕ) ≤ Real.exp (-γ * dPaper) := by
      exact exp_sq_le_self_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hγ0.le) (Nat.cast_nonneg dPaper))
    exact hsquare_le.trans htail_exp
  have hvec :
      mistPaperSVDChangedGaussianZetaMean PXY EX EY γ f g
        ≤ (60 + 10 * Real.exp 1) * τ ^ (c * γ / K) := by
    let p : ℝ := τ ^ (c * γ / K)
    have hp : 0 ≤ p := by
      dsimp [p]
      positivity
    have hmain :
        mistPaperSVDChangedGaussianZetaMean PXY EX EY γ f g
          ≤ 2 * ((6 * (2 : ℝ) + 12 + 2 + 2 * Real.exp 1 + 1) * p) +
            2 * (Real.exp 1 * p) := by
      dsimp [p]
      nlinarith
    have hconst :
        2 * ((6 * (2 : ℝ) + 12 + 2 + 2 * Real.exp 1 + 1) * p) +
            2 * (Real.exp 1 * p)
          ≤ (60 + 10 * Real.exp 1) * p := by
      nlinarith [hp, (Real.exp_pos 1).le]
    exact hmain.trans hconst
  rw [← mistPaperSVDChangedGaussianZetaMean_eq_rectangularTruncMean
    PXY EX EY γ f g]
  simpa [c, K] using hvec

/--
Mossel's Theorem 6.3 for positive correlation, with the displayed threshold.

There is an absolute constant `Cₘ > 0` such that for every finite correlated pair source `PXY`
with atoms of mass at least `α` (where `0 < α ≤ 1/2`) and maximal correlation at most `ρ`
(where `0 < ρ < 1`), and every `0 < ε ≤ 1/2`, the threshold `τ = mistPaperExplicitTau Cₘ α ρ ε`
satisfies `0 < τ < 1/2` and `MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ` holds. The
constant is explicit but not optimized.
-/
theorem exists_constant_mossel_thm_MIST_paper_orderedHybrid_finiteAtom_pos_uniformPrefix_explicitTau :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
      ∀ {Xsrc Ysrc : Type*} [Fintype Xsrc] [Fintype Ysrc] {msrc : ℕ}
        (PXY : ℕ → FiniteProbabilityMass (Xsrc × Ysrc))
        (EX : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperLeftMarginalSeq PXY i) msrc)
        (EY : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperRightMarginalSeq PXY i) msrc)
        {α ρ ε : ℝ},
        0 < α →
        α ≤ 1 / 2 →
        (0 < ρ ∧ ρ < 1) →
        0 < ε →
        ε ≤ 1 / 2 →
        (∀ i : ℕ,
          FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
        (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
          let τ : ℝ := mistPaperExplicitTau Cₘ α ρ ε
          0 < τ ∧ τ < 1 / 2 ∧
            MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ := by
  let Cfin : ℝ := 60 + 10 * Real.exp 1
  have hCfin : 0 < Cfin := by
    dsimp [Cfin]
    positivity
  rcases
      MultilinearCoefficientModel.exists_nat_pow_le_of_lt_one
        (ρ := (1 / 2 : ℝ)) (ε := 1 / (4 * Cfin))
        (by norm_num) (by norm_num) (by positivity) with
    ⟨sLin, hsLin_pos, hsLin⟩
  rcases
      MultilinearCoefficientModel.exists_nat_pow_le_of_lt_one
        (ρ := (1 / 2 : ℝ)) (ε := 1 / (256 * Cfin))
        (by norm_num) (by norm_num) (by positivity) with
    ⟨sQuad, hsQuad_pos, hsQuad⟩
  let S : ℕ := max (sLin + 1) (sQuad + 2)
  let B : ℝ := 300000
  let Cₘ : ℝ := (S : ℝ) * (6 * B * 32) + 10
  have hCm_pos : 0 < Cₘ := by
    dsimp [Cₘ]
    positivity
  refine ⟨Cₘ, hCm_pos, ?_⟩
  intro Xsrc Ysrc _instX _instY msrc PXY EX EY α ρ ε
    hα0 hαhalf hρ hε0 hεhalf hatom hmax
  change
    0 < mistPaperExplicitTau Cₘ α ρ ε ∧
      mistPaperExplicitTau Cₘ α ρ ε < 1 / 2 ∧
        MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε
          (mistPaperExplicitTau Cₘ α ρ ε)
  set τ : ℝ := mistPaperExplicitTau Cₘ α ρ ε with hτdef
  let γ : ℝ := MultilinearCoefficientModel.quantitativeSmoothingGamma ρ (ε / 4)
  let A : ℝ := gaussianBlockZetaCjAbsorbBase α 1
  let K : ℝ := Real.log (1 / α)
  let c : ℝ := (1 / 6) / B
  have hεle1 : ε ≤ 1 := by linarith
  have hαlt1 : α < 1 := by linarith
  have hKpos : 0 < K := by
    dsimp [K]
    exact Real.log_pos (one_lt_one_div hα0 hαlt1)
  have htwo_le_inv_alpha : (2 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  have hK_ge_log2 : Real.log 2 ≤ K := by
    dsimp [K]
    exact Real.log_le_log (by norm_num) htwo_le_inv_alpha
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    exact le_of_lt
      (lt_trans (by norm_num : (1 / 2 : ℝ) < 0.6931471803)
        Real.log_two_gt_d9)
  have hKhalf : (1 / 2 : ℝ) ≤ K := hhalf_le_log2.trans hK_ge_log2
  have htwo_le_inv_eps : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  have hL_ge_log2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) htwo_le_inv_eps
  have hLhalf : (1 / 2 : ℝ) ≤ Real.log (1 / ε) :=
    hhalf_le_log2.trans hL_ge_log2
  have hLpos : 0 < Real.log (1 / ε) := by linarith
  have hBpos : 0 < B := by
    dsimp [B]
    norm_num
  have hB1 : 1 ≤ B := by
    dsimp [B]
    norm_num
  have hBbound : B ≤ 300000 := by
    dsimp [B]
    norm_num
  have hA : 1 < A := by
    dsimp [A]
    exact one_lt_gaussianBlockZetaCjAbsorbBase α 1
  have hKbound : Real.log A + 1 ≤ B * K := by
    dsimp [A, B, K]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      log_gaussianBlockZetaCjAbsorbBase_one_add_one_le_const_mul_log_inv_alpha
        (α := α) hα0 hαhalf
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hγlower :
      ε * (1 - ρ) / (32 * Real.log (1 / ε)) ≤ γ := by
    dsimp [γ]
    exact
      MultilinearCoefficientModel.quantitativeSmoothingGamma_eps_quarter_lower_bound
        hρ.1.le hρ.2 hε0 hεhalf
  have hsmoothPack :=
    forall_prefix_pairBonamiProductSmoothingError_of_finiteSVD_quantitative
      PXY EX EY hρ.1 hρ.2 hmax hε0 hεle1
  have hγ0 : 0 < γ := by
    simpa [γ] using hsmoothPack.1
  have hγ1 : γ < 1 := by
    simpa [γ] using hsmoothPack.2.1
  have hsmoothAll :
      ∀ (N : ℕ) (f : NonemptyTensorPowerType Xsrc N → ℝ)
        (g : NonemptyTensorPowerType Ysrc N → ℝ),
        PairFunctionsMemIccLeftRight f g →
          PairBonamiProductSmoothingError PXY
            (fun i : ℕ => marginalLeft (PXY i))
            (fun i : ℕ => marginalRight (PXY i))
            N γ ε f g := by
    simpa [γ] using hsmoothPack.2.2
  have hτpos : 0 < τ := by
    rw [hτdef]
    dsimp [mistPaperExplicitTau]
    positivity
  have hCm_ge_budget : (S : ℝ) * (6 * B * 32) ≤ Cₘ := by
    dsimp [Cₘ]
    linarith
  have hρden : 0 < 1 - ρ := by
    linarith
  have hExponent_ge_two :
      (2 : ℝ) ≤ Cₘ * K * Real.log (1 / ε) / (ε * (1 - ρ)) := by
    have hCm_ge_ten : (10 : ℝ) ≤ Cₘ := by
      have hbudget_nonneg : 0 ≤ (S : ℝ) * (6 * B * 32) := by
        positivity
      dsimp [Cₘ]
      linarith
    have hden_le : ε * (1 - ρ) ≤ 1 / 2 := by
      have hρden_le : 1 - ρ ≤ 1 := by linarith
      nlinarith
    have hleft_le : 2 * (ε * (1 - ρ)) ≤ 1 := by
      nlinarith
    have hright_ge : 1 ≤ Cₘ * K * Real.log (1 / ε) := by
      calc
        (1 : ℝ) ≤ 10 * (1 / 2) * (1 / 2) := by norm_num
        _ ≤ Cₘ * K * Real.log (1 / ε) := by
          gcongr
    rw [le_div_iff₀ (mul_pos hε0 hρden)]
    nlinarith
  have hτhalf : τ < 1 / 2 := by
    have hεsq : ε ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hε0.le hεhalf 2
    have hτ_le_sq : τ ≤ ε ^ (2 : ℝ) := by
      rw [hτdef]
      dsimp [mistPaperExplicitTau, K]
      apply Real.rpow_le_rpow_of_exponent_ge hε0 hεle1
      simpa [K] using hExponent_ge_two
    have hsq_half : (1 / 2 : ℝ) ^ (2 : ℕ) < 1 / 2 := by norm_num
    rw [← Real.rpow_natCast] at hεsq
    exact lt_of_le_of_lt (hτ_le_sq.trans hεsq) hsq_half
  have hS_nonneg : 0 ≤ (S : ℝ) := by positivity
  have hS_lin : sLin + 1 ≤ S := by
    dsimp [S]
    exact le_max_left _ _
  have hS_quad : sQuad + 2 ≤ S := by
    dsimp [S]
    exact le_max_right _ _
  have hlinBase :
      ε ^ (S : ℝ) ≤ (ε / 4) / Cfin :=
    explicitTau_linear_base_power_le hε0 hεhalf hsLin hS_lin
  have hquadBase :
      ε ^ (S : ℝ) ≤ (((ε / 16) ^ (2 : ℕ)) / Cfin) :=
    explicitTau_quadratic_base_power_le hε0 hεhalf hsQuad hS_quad
  have hp_nonneg : 0 ≤ K / (c * γ) := by
    positivity
  have hExp :
      (S : ℝ) * (K / (c * γ)) ≤
        Cₘ * K * Real.log (1 / ε) / (ε * (1 - ρ)) := by
    simpa [K] using
      explicitTau_internal_exponent_le
        (S := (S : ℝ)) (B := B) (C := Cₘ)
        (α := α) (ρ := ρ) (ε := ε) (γ := γ) (c := c)
        hS_nonneg hBpos hCm_ge_budget hKpos hLpos hε0 hρden
        hγlower hγ0 rfl
  have hτlin :
      τ ≤ (((ε / 4) / Cfin) ^ (K / (c * γ))) := by
    rw [hτdef]
    simpa [K] using
      mistPaperExplicitTau_le_base_rpow_of_base_power
        (C := Cₘ) (α := α) (ρ := ρ) (ε := ε)
        (base := (ε / 4) / Cfin) (S := (S : ℝ))
        (p := K / (c * γ)) hε0 hεle1 hp_nonneg hlinBase hExp
  have hτquad :
      τ ≤ ((((ε / 16) ^ (2 : ℕ)) / Cfin) ^ (K / (c * γ))) := by
    rw [hτdef]
    simpa [K] using
      mistPaperExplicitTau_le_base_rpow_of_base_power
        (C := Cₘ) (α := α) (ρ := ρ) (ε := ε)
        (base := ((ε / 16) ^ (2 : ℕ)) / Cfin) (S := (S : ℝ))
        (p := K / (c * γ)) hε0 hεle1 hp_nonneg hquadBase hExp
  have hatomH : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PXY i) α := by
    intro i ω hω
    exact hatom i ω hω
  have hatomLeft : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperLeftMarginalSeq PXY i) α := by
    intro i
    simpa [paperLeftMarginalSeq] using
      FiniteProbabilityMass.marginalLeft_hypercontractivity_nonzeroAtomMassAtLeast
        (PXY i) (hatomH i)
  have hatomRight : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperRightMarginalSeq PXY i) α := by
    intro i
    simpa [paperRightMarginalSeq] using
      FiniteProbabilityMass.marginalRight_hypercontractivity_nonzeroAtomMassAtLeast
        (PXY i) (hatomH i)
  refine ⟨hτpos, hτhalf, ?_⟩
  intro N f g hfg hInf
  let ζ : ℝ := Cfin * τ ^ (c * γ / K)
  have hζlin : ζ ≤ ε / 4 := by
    dsimp [ζ]
    exact
      smoothedPowerLaw_error_le hc hCfin hγ0 hKpos
        (by positivity : 0 < ε / 4) hτpos.le hτlin
  have hζquad : ζ ≤ (ε / 16) ^ (2 : ℕ) := by
    dsimp [ζ]
    exact
      smoothedPowerLaw_error_le hc hCfin hγ0 hKpos
        (by positivity : 0 < (ε / 16) ^ (2 : ℕ))
        hτpos.le hτquad
  have htrunc :
      rectangularGaussianPairTargetTruncMean
          (gaussianCoefficientScalarTarget
            (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
            (pairBonamiSmoothedLeft
              (fun i : ℕ => marginalLeft (PXY i)) N γ f))
        (gaussianCoefficientScalarTarget
          (pairSVDRightChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedRight
            (fun i : ℕ => marginalRight (PXY i)) N γ g))
      ≤ ζ := by
    have htruncPower :=
      rectangularGaussianPairTargetTruncMean_le_uniformExplicitPower_of_mistPaper
        PXY EX EY hα0 hαhalf hB1 hBpos
        (by simpa [A, K] using hKbound)
        hγ0 hγ1 hτpos hτhalf hatomLeft hatomRight hfg hInf
    simpa [ζ, Cfin, c, K] using htruncPower
  exact
    pairTwoFunctionTwoSided_of_finiteSVD_fixedGamma_and_diagonalGaussianCoefficientSmallTrunc
      PXY EX EY hρ hmax hε0 hγ0 hγ1 f g hfg
      (hsmoothAll N f g hfg) hζlin hζquad htrunc

variable [DecidableEq X] [DecidableEq Y]

/--
Mossel's Theorem 6.3 for correlation `ρ = 0`, for any threshold `0 < τ < 1/2`: when every
coordinate of the source has maximal correlation `0`, the two sides are independent, so
`E[f g] = E[f] E[g]`, and both `stabThrMin₂ 0` and `stabThrMax₂ 0` equal that product.
-/
theorem mossel_thm_MIST_paper_zero_uniformPrefix_anyTau
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ε τ : ℝ}
    (hε : 0 < ε)
    (_hτ0 : 0 < τ)
    (_hτhalf : τ < 1 / 2)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) 0) :
    MistPaperUniformTwoFunctionConclusion PXY EX EY α 0 ε τ := by
  intro N f g hfg _hInf
  let prob := mistPaperPairSource PXY N
  let μ := (FiniteProbabilityMass.marginalLeft prob).avg f
  let ν := (FiniteProbabilityMass.marginalRight prob).avg g
  have hprefix :
      FiniteProbabilityMass.pairwiseIndependent prob := by
    simpa [prob, mistPaperPairSource] using
      FiniteProbabilityMass.pairwiseIndependent_pairTensorPrefixMass
        PXY
        (fun i : ℕ =>
          FiniteProbabilityMass.pairwiseIndependent_of_maxCorrelationAtMost_zero
            (hmax i))
        N
  have hpair :
      FiniteProbabilityMass.pairAvg prob f g = μ * ν := by
    simpa [μ, ν] using
      FiniteProbabilityMass.pairAvg_eq_mul_marginal_avgs_of_pairwiseIndependent
        hprefix f g
  have hμ : 0 ≤ μ ∧ μ ≤ 1 := by
    simpa [μ] using
      FiniteProbabilityMass.avg_mem_Icc
        (FiniteProbabilityMass.marginalLeft prob) f hfg.1
  have hν : 0 ≤ ν ∧ ν ≤ 1 := by
    simpa [ν] using
      FiniteProbabilityMass.avg_mem_Icc
        (FiniteProbabilityMass.marginalRight prob) g hfg.2
  have hmax0 : stabThrMax₂ 0 μ ν = μ * ν :=
    stabThrMax₂_zero hμ hν
  have hmin0 : stabThrMin₂ 0 μ ν = μ * ν :=
    stabThrMin₂_zero hμ hν
  constructor
  · rw [hpair, hmin0]
    linarith
  · rw [hpair, hmax0]
    linarith

/--
Mossel's Theorem 6.3 for nonnegative correlation, with the displayed threshold.

There is an absolute constant `Cₘ > 0` such that for every finite correlated pair source with
atoms of mass at least `α` (where `0 < α ≤ 1/2`) and maximal correlation at most `ρ`
(where `0 ≤ ρ < 1`), and every `0 < ε ≤ 1/2`, the threshold `τ = mistPaperExplicitTau Cₘ α ρ ε`
satisfies `0 < τ < 1/2` and the uniform two-function conclusion holds at `τ`. The case `ρ = 0`
uses `mossel_thm_MIST_paper_zero_uniformPrefix_anyTau`.
-/
theorem exists_constant_mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix_explicitTau :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
      ∀ {Xsrc Ysrc : Type*} [Fintype Xsrc] [Fintype Ysrc] {msrc : ℕ}
        (PXY : ℕ → FiniteProbabilityMass (Xsrc × Ysrc))
        (EX : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperLeftMarginalSeq PXY i) msrc)
        (EY : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperRightMarginalSeq PXY i) msrc)
        {α ρ ε : ℝ},
        0 < α →
        α ≤ 1 / 2 →
        0 ≤ ρ →
        ρ < 1 →
        0 < ε →
        ε ≤ 1 / 2 →
        (∀ i : ℕ,
          FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
        (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
          let τ : ℝ := mistPaperExplicitTau Cₘ α ρ ε
          0 < τ ∧ τ < 1 / 2 ∧
            MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ := by
  rcases
      exists_constant_mossel_thm_MIST_paper_orderedHybrid_finiteAtom_pos_uniformPrefix_explicitTau with
    ⟨Cpos, hCpos, hpos⟩
  let Cₘ : ℝ := max Cpos 10
  have hCm_pos : 0 < Cₘ := by
    dsimp [Cₘ]
    exact lt_of_lt_of_le hCpos (le_max_left _ _)
  refine ⟨Cₘ, hCm_pos, ?_⟩
  intro Xsrc Ysrc _instX _instY msrc PXY EX EY α ρ ε
    hα0 hαhalf hρ0 hρ1 hε0 hεhalf hatom hmax
  change
    0 < mistPaperExplicitTau Cₘ α ρ ε ∧
      mistPaperExplicitTau Cₘ α ρ ε < 1 / 2 ∧
        MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε
          (mistPaperExplicitTau Cₘ α ρ ε)
  set τ : ℝ := mistPaperExplicitTau Cₘ α ρ ε with hτdef
  have hτpos : 0 < τ := by
    rw [hτdef]
    exact mistPaperExplicitTau_pos hε0
  have hCm_ge_ten : (10 : ℝ) ≤ Cₘ := by
    dsimp [Cₘ]
    exact le_max_right _ _
  have hτhalf : τ < 1 / 2 := by
    rw [hτdef]
    exact mistPaperExplicitTau_lt_half_of_const_ge_ten
      hCm_ge_ten hα0 hαhalf hρ0 hρ1 hε0 hεhalf
  refine ⟨hτpos, hτhalf, ?_⟩
  by_cases hρpos : 0 < ρ
  · let τpos : ℝ := mistPaperExplicitTau Cpos α ρ ε
    have hposPack :
        0 < τpos ∧ τpos < 1 / 2 ∧
          MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τpos := by
      simpa [τpos] using
        hpos PXY EX EY hα0 hαhalf ⟨hρpos, hρ1⟩
          hε0 hεhalf hatom hmax
    have hαlt1 : α < 1 := by linarith
    have hKnonneg : 0 ≤ Real.log (1 / α) := by
      exact (Real.log_pos (one_lt_one_div hα0 hαlt1)).le
    have hεle1 : ε ≤ 1 := by linarith
    have hεlt1 : ε < 1 := by linarith
    have hLnonneg : 0 ≤ Real.log (1 / ε) := by
      exact (Real.log_pos (one_lt_one_div hε0 hεlt1)).le
    have hden : 0 < ε * (1 - ρ) := by
      exact mul_pos hε0 (by linarith)
    have hCpos_le : Cpos ≤ Cₘ := by
      dsimp [Cₘ]
      exact le_max_left _ _
    have hτle : τ ≤ τpos := by
      rw [hτdef]
      dsimp [τpos]
      exact mistPaperExplicitTau_antitone_const
        hCpos_le hKnonneg hLnonneg hden hε0 hεle1
    exact
      mistPaperUniformTwoFunctionConclusion_mono_tau
        PXY EX EY hα0 hαhalf hτpos hτle hposPack.2.1
        hposPack.2.2
  · have hρeq : ρ = 0 := le_antisymm (le_of_not_gt hρpos) hρ0
    subst ρ
    let := Classical.decEq Xsrc
    let := Classical.decEq Ysrc
    exact
      mossel_thm_MIST_paper_zero_uniformPrefix_anyTau
        PXY EX EY hε0 hτpos hτhalf hmax

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
