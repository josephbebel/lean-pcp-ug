import Invariance.FKMW.ExplicitDenominator.EndgameCutoffPow4
import Invariance.FKMW.ParameterChoice.ChooseMBudget
import Invariance.FKMW.ParameterChoice.TriBumpData
import Invariance.FKMW.Truncation.Budget
open Finset

/-!
# Explicit-`Ed` invariance bound: choice of `M` with the finer cutoff mollification

The choice of the truncation height `M` (as in `Invariance.FKMW.ExplicitDenominator.ChooseM`) for
the variant of `Invariance.FKMW.ExplicitDenominator.EndgameCutoffPow4`, which mollifies the cutoff
with smoothing index `kChi := kFromSigmaPow4 σ`. This is the form used with the paper's choice of
`σ`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- The explicit-`Ed` invariance bound with cutoff smoothing index `kFromSigmaPow4 σ` and the
truncation height `M` optimized: the numerator error is
`En = EnBound_prod_triBump_chooseM_cutoffPow4 n r p f d τslice σ C` and the denominator error is
`Ed = Ed_triBump_SBool n p σ kDen`. If the truncation tail term `b` vanishes, `M = 1` is used;
otherwise a choice of `M > 0` with `a*M + b/M = 2√(ab)` is used. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDen_cutoffPow4
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) (hσ_le_one : σ ≤ 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) *
                (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (kDen : ℕ) :
    ∃ En Ed : ℝ,
      En = EnBound_prod_triBump_chooseM_cutoffPow4 n r p f d τslice σ ⟨C, le_of_lt hC_pos⟩ ∧
      Ed = Ed_triBump_SBool n p σ kDen ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              |gaussianMeanP n p (fun x =>
                  centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
  classical
  let τcube : ℝ := τcubeCCC2016 n p d τslice
  let kPsi : ℕ := kFromSigma σ
  let kChi : ℕ := kFromSigmaPow4 σ
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩
  let data : TriBumpChooseMData n r :=
    triBumpChooseMDataCutoffPow4 p f d τslice σ Cnn

  -- Second moments in the truncation tail term.
  let E2g : ℝ := data.secondMomentGaussian
  let E2c : ℝ := data.secondMomentCube
  let b : ℝ := data.tailBudget
  let a : ℝ := data.smoothBudget

  let En : ℝ := EnBound_prod_triBump_chooseM_cutoffPow4 n r p f d τslice σ Cnn

  have hb_nonneg : 0 ≤ b := by
    simpa [b, data] using data.tailBudget_nonneg hp_pos hp_lt_one

  by_cases hb0 : b = 0
  ·
    -- Degenerate case: `b = 0`. Use `M = 1`, so the `a*M + b/M` contribution is `a`.
    rcases
        abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen_cutoffPow4
          (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
          (f := f)
          (d := d) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
          (hn_large := hn_large)
          (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
          (hVar := hVar)
          (τslice := τslice) (h_low_influence := h_low_influence)
          (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
          (hMass_large := hMass_large)
          (kDen := kDen)
          (M := 1) (hM := by norm_num)
      with ⟨En1, Ed, hEn1, hEd, hbound1⟩
    have hEn1' :
        En1 =
          (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) +
            EnSmooth_prod_triBump_mollify n p d τcube σ 1 kPsi kChi := by
      have hb0mul : ((Cnn : ℝ) ^ 2) * (E2g + E2c) = 0 := by
        simpa [b, E2g, E2c, data, triBumpChooseMDataCutoffPow4, triBumpChooseMData,
          TriBumpChooseMData.tailBudget, TriBumpChooseMData.secondMoment,
          TriBumpChooseMData.secondMomentGaussian, TriBumpChooseMData.secondMomentCube]
          using hb0
      have hb0sum : ((Cnn : ℝ) ^ 2) * E2g + ((Cnn : ℝ) ^ 2) * E2c = 0 := by
        simpa [mul_add, add_assoc, add_left_comm, add_comm] using hb0mul
      have htmp :
          En1 =
            (((Cnn : ℝ) ^ 2) * E2g + ((Cnn : ℝ) ^ 2) * E2c) +
              (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) +
                EnSmooth_prod_triBump_mollify n p d τcube σ 1 kPsi kChi := by
        -- Unfold `En_prod...` (with `M = 1`) and group terms.
        dsimp only at hEn1
        simp only [hEn1, En_prod_triBump_trunc_mollify_twoK, div_eq_mul_inv, inv_one,
          one_mul, mul_comm, add_comm, add_left_comm, Cnn, E2g, E2c, kPsi, τcube, kChi,
          data, triBumpChooseMDataCutoffPow4, triBumpChooseMData,
          TriBumpChooseMData.secondMomentGaussian, TriBumpChooseMData.secondMomentCube]
        ring
      -- Cancel the (vanishing) second-moment terms.
      calc
        En1 =
            (((Cnn : ℝ) ^ 2) * E2g + ((Cnn : ℝ) ^ 2) * E2c) +
              (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) +
                EnSmooth_prod_triBump_mollify n p d τcube σ 1 kPsi kChi := htmp
        _ =
            (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) +
              EnSmooth_prod_triBump_mollify n p d τcube σ 1 kPsi kChi := by
          simp [hb0sum]
    have hEn' :
        En = data.offset + a := by
      have hb0data : data.tailBudget = 0 := by
        simpa [b] using hb0
      change data.enBoundOptimizedOrUnit = data.offset + a
      dsimp [TriBumpChooseMData.enBoundOptimizedOrUnit]
      rw [ite_eq_left hb0data]
    have hEn1Eq : En1 = En := by
      -- `a = EnSmooth ... 1 ...` by definition.
      simpa [a, hEn', data, triBumpChooseMDataCutoffPow4, triBumpChooseMData, TriBumpChooseMData.tauCube,
        TriBumpChooseMData.offset, TriBumpChooseMData.smoothBudget,
        TriBumpChooseMData.smoothBudgetAt] using hEn1'
    refine ⟨En, Ed, rfl, hEd, ?_⟩
    simpa [hEn1Eq] using hbound1
  ·
    have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    -- Show `a > 0` (it contains a strictly positive cutoff mollification term).
    have ha_pos : 0 < a := by
      simpa [a, data] using data.smoothBudget_pos hp_pos hp_lt_one hσ_pos

    rcases
        abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen_cutoffPow4
          (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
          (f := f)
          (d := d) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
          (hn_large := hn_large)
          (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
          (hVar := hVar)
          (τslice := τslice) (h_low_influence := h_low_influence)
          (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
          (hMass_large := hMass_large)
          (kDen := kDen)
          (M := 1) (hM := by norm_num)
      with ⟨_, Ed, _, hEd, _⟩

    have hb_expr_ne : ¬ ((Cnn : ℝ) ^ 2) * (E2g + E2c) = 0 := by
      simpa [b, E2g, E2c, data, triBumpChooseMDataCutoffPow4, triBumpChooseMData,
        TriBumpChooseMData.tailBudget, TriBumpChooseMData.secondMoment,
        TriBumpChooseMData.secondMomentGaussian, TriBumpChooseMData.secondMomentCube]
        using hb0
    have hsum_nonneg : 0 ≤ E2g + E2c :=
      add_nonneg
        (by simpa [E2g, data] using data.secondMomentGaussian_nonneg)
        (by simpa [E2c, data] using data.secondMomentCube_nonneg hp_pos hp_lt_one)
    have hb_def : b = ((Cnn : ℝ) ^ 2) * (E2g + E2c) := by
      rfl
    have hsqrt_ab :
        Real.sqrt (a * b) = (Cnn : ℝ) * Real.sqrt (a * (E2g + E2c)) := by
      have hab : a * b = ((Cnn : ℝ) ^ 2) * (a * (E2g + E2c)) := by
        rw [hb_def]
        ring
      calc
        Real.sqrt (a * b) = Real.sqrt (((Cnn : ℝ) ^ 2) * (a * (E2g + E2c))) := by
          rw [hab]
        _ = Real.sqrt ((Cnn : ℝ) ^ 2) * Real.sqrt (a * (E2g + E2c)) := by
          simp only [NNReal.zero_le_coe, pow_succ_nonneg, sqrt_mul, sqrt_sq]
        _ = (Cnn : ℝ) * Real.sqrt (a * (E2g + E2c)) := by
          simp only [NNReal.zero_le_coe, sqrt_sq]
    let offset : ℝ := data.offset
    let main : ℝ :=
      σ * StandardizedWeight.s n p *
        (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))))
    let extra : ℝ :=
      |gaussianMeanP n p (fun x =>
          centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed
    have hbound :
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          main + (En + extra) / (σ / 32) := by
      have hEn_eq : En = offset + 2 * Real.sqrt (a * b) := by
        have hb_ne : b ≠ 0 := ne_of_gt hb_pos
        have hb_ne_data : data.tailBudget ≠ 0 := by
          simpa [b] using hb_ne
        change data.enBoundOptimizedOrUnit = offset + 2 * Real.sqrt (a * b)
        dsimp [TriBumpChooseMData.enBoundOptimizedOrUnit]
        rw [ite_eq_right hb_ne_data]
      have hstep := chooseM_budget_eq_in_num_over_sigma
        (ha := ha_pos) (hb := hb_pos) (hσ_pos := hσ_pos)
        (lhs := |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))|)
        (main := main) (extra := extra) (offset := offset) (a := a) (b := b) ?_
      · rw [hEn_eq]
        exact hstep
      · intro M' hM'_pos
        rcases
            abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen_cutoffPow4
              (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
              (f := f)
              (d := d) (hd := hd) (hdeg := hdeg)
              (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
              (hn_large := hn_large)
              (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
              (hVar := hVar)
              (τslice := τslice) (h_low_influence := h_low_influence)
              (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
              (hMass_large := hMass_large)
              (kDen := kDen)
              (M := M') (hM := hM'_pos)
          with ⟨EnM', Ed', hEnM', hEd', hboundM'⟩
        have hEnM'' :
            EnM' = En_prod_triBump_trunc_mollify_twoK n r p f d τcube σ M' Cnn kPsi kChi := by
          simpa [τcube, kPsi, kChi, Cnn] using hEnM'
        have hEnSmooth' :
            EnSmooth_prod_triBump_mollify n p d τcube σ M' kPsi kChi = M' * a := by
          simpa [τcube, kPsi, kChi, a, data, TriBumpChooseMData.smoothBudgetAt, TriBumpChooseMData.tauCube, triBumpChooseMDataCutoffPow4, triBumpChooseMData,
            TriBumpChooseMData.smoothBudget, mul_assoc] using
            (data.smoothBudgetAt_eq_mul M')
        have hEnM_form' :
            EnM' = offset + (a * M' + b / M') := by
          simp [hEnM'', En_prod_triBump_trunc_mollify_twoK, τcube, kPsi, kChi, Cnn, b,
            hEnSmooth', offset, data, triBumpChooseMDataCutoffPow4, triBumpChooseMData,
            TriBumpChooseMData.offset, TriBumpChooseMData.tailBudget,
            TriBumpChooseMData.secondMoment, TriBumpChooseMData.secondMomentGaussian,
            TriBumpChooseMData.secondMomentCube, add_left_comm, add_comm, mul_add,
            div_eq_mul_inv, mul_assoc, mul_comm]
        have hEdEq : Ed' = Ed := by
          rw [hEd]
          exact hEd'
        rw [hEnM_form', hEdEq] at hboundM'
        change
          |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
            main + ((offset + (a * M' + b / M')) + extra) / (σ / 32)
        change
          |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
            main + ((offset + (a * M' + b / M')) + extra) / (σ / 32) at hboundM'
        exact hboundM'
    refine ⟨En, Ed, rfl, hEd, ?_⟩
    change
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        main + (En + extra) / (σ / 32)
    exact hbound

end

end

end

end Invariance.FKMW
