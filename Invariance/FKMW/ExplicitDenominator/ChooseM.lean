import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.ParameterChoice.ChooseMBudget
import Invariance.FKMW.ParameterChoice.TriBumpData
import Invariance.FKMW.ExplicitDenominator.Endgame
import Invariance.FKMW.Truncation.Budget
import Invariance.FKMW.Cutoff.SliceMixture
open Finset

/-!
# Explicit-`Ed` invariance bound: choice of the truncation height `M`

A step of the final estimate in the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer: the truncation height `M` is chosen to balance the terms
`a*M + b/M` of the numerator error, which removes the parameter `M > 0` from
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd`
(`Invariance.FKMW.ExplicitDenominator.Endgame`). The numerator error becomes the optimized bound
`EnBound_prod_triBump_chooseM`.

Unlike the `..._noEd` lemmas, the explicit denominator error `Ed` is kept.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

/-- The `𝒢_p` Gaussian expectation of a constant is that constant. -/
lemma gaussianMeanP_const (n : ℕ) (p c : ℝ) :
    gaussianMeanP n p (fun _ : Fin n → ℝ => c) = c := by
  unfold gaussianMeanP
  change _root_.gaussianMean n (fun _ : Fin n → ℝ => c) = c
  unfold _root_.gaussianMean
  simp

/-- The explicit-`Ed` invariance bound with the truncation height `M` optimized: the numerator
error is `En = EnBound_prod_triBump_chooseM n r p f d τslice σ C` and the denominator error is
`Ed = Ed_triBump_SBool n p σ kDen`. When the truncation tail term `b` vanishes (which forces
`harmonicExtensionBool f = 0`), `M = 1` is used; otherwise a choice of `M > 0` with
`a*M + b/M = 2√(ab)` is used. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDen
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
      En = EnBound_prod_triBump_chooseM n r p f d τslice σ ⟨C, le_of_lt hC_pos⟩ ∧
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
  let k : ℕ := kFromSigma σ
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩
  let data : TriBumpChooseMData n r :=
    triBumpChooseMDataFromSigma p f d τslice σ Cnn

  -- Second moments that appear in the truncation tail term.
  let E2g : ℝ := data.secondMomentGaussian
  let E2c : ℝ := data.secondMomentCube
  let b : ℝ := data.tailBudget
  let a : ℝ := data.smoothBudget

  have hE2g_nonneg : 0 ≤ E2g := by
    simpa [E2g, data] using data.secondMomentGaussian_nonneg
  have hE2c_nonneg : 0 ≤ E2c := by
    simpa [E2c, data] using data.secondMomentCube_nonneg hp_pos hp_lt_one
  have hb_nonneg : 0 ≤ b := by
    simpa [b, data] using data.tailBudget_nonneg hp_pos hp_lt_one

  let En : ℝ := EnBound_prod_triBump_chooseM n r p f d τslice σ Cnn
  have hσ32_pos : 0 < (σ / 32 : ℝ) := sigma_div_32_pos hσ_pos
  have hσ32_nonneg : 0 ≤ (σ / 32 : ℝ) := le_of_lt hσ32_pos

  by_cases hb0 : b = 0
  ·
    -- Degenerate case: the second-moment tail term vanishes, which forces `harmonicExtensionBool f = 0`.
    have hC2_ne : ((Cnn : ℝ) ^ 2) ≠ 0 := by
      have hC_ne : (Cnn : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (Cnn : ℝ) := by exact hC_pos
        exact ne_of_gt this
      exact pow_ne_zero 2 hC_ne
    have hsum0 : E2g + E2c = 0 := by
      -- from `b = C^2*(E2g+E2c)` and `C ≠ 0`
      have : (E2g + E2c) = 0 := by
        have hb0' : ((Cnn : ℝ) ^ 2) * (E2g + E2c) = 0 := by
          simpa [b, E2g, E2c, data, triBumpChooseMDataFromSigma, triBumpChooseMData,
            TriBumpChooseMData.tailBudget, TriBumpChooseMData.secondMoment,
            TriBumpChooseMData.secondMomentGaussian, TriBumpChooseMData.secondMomentCube]
            using hb0
        rcases mul_eq_zero.mp hb0' with h | h
        · exact (hC2_ne h).elim
        · exact h
      simpa using this
    have hE2c_le0 : E2c ≤ 0 := by
      have hE2c_eq : E2c = -E2g := by linarith [hsum0]
      rw [hE2c_eq]
      exact neg_nonpos.mpr hE2g_nonneg
    have hE2c0 : E2c = 0 := le_antisymm hE2c_le0 hE2c_nonneg
    have hterm0 :
        ∀ x : Fin n → Bool,
          (harmonicExtensionBool (n := n) (r := r) f x) ^ 2 *
              (∏ i : Fin n, if x i then p else (1 - p)) = 0 := by
      have hsum' :
          (∑ x : Fin n → Bool,
              ((harmonicExtensionBool (n := n) (r := r) f x) ^ 2) *
                (∏ i : Fin n, if x i then p else (1 - p))) = 0 := by
        simpa [E2c, cubeMeanP, data, triBumpChooseMDataFromSigma, triBumpChooseMData, TriBumpChooseMData.secondMomentCube] using hE2c0
      have hnonneg :
          ∀ x : Fin n → Bool,
            0 ≤ ((harmonicExtensionBool (n := n) (r := r) f x) ^ 2) *
                (∏ i : Fin n, if x i then p else (1 - p)) := by
        intro x
        exact mul_nonneg (sq_nonneg _) (cubeWeight_nonneg n p hp_pos hp_lt_one x)
      have hzero :=
        (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin n → Bool)))
              (f := fun x : Fin n → Bool =>
                ((harmonicExtensionBool (n := n) (r := r) f x) ^ 2) *
                  (∏ i : Fin n, if x i then p else (1 - p)))
              (by
                intro x _hx
                exact hnonneg x)).1 (by simpa using hsum')
      intro x
      exact hzero x (by simp)
    have hheb0 : ∀ x : Fin n → Bool, harmonicExtensionBool (n := n) (r := r) f x = 0 := by
      intro x
      have hw_pos :
          0 < (∏ i : Fin n, if x i then p else (1 - p)) := by
        refine Finset.prod_pos ?_
        intro i _hi
        split_ifs with hx
        · exact hp_pos
        · exact sub_pos.mpr hp_lt_one
      have hw_ne : (∏ i : Fin n, if x i then p else (1 - p)) ≠ 0 := ne_of_gt hw_pos
      have hsq :
          (harmonicExtensionBool (n := n) (r := r) f x) ^ 2 = 0 := by
        have hmul0 := hterm0 x
        rcases mul_eq_zero.mp hmul0 with h | h
        · exact h
        · exact (hw_ne h).elim
      -- `t^2 = 0` in `ℝ` implies `t = 0`.
      have : harmonicExtensionBool (n := n) (r := r) f x = 0 := by
        exact sq_eq_zero_iff.mp hsq
      exact this
    have hf0 : f = 0 := by
      funext S
      -- Evaluate at the slice point `sliceToBool S`.
      simpa [harmonicExtensionBool_sliceToBool_eq] using (hheb0 (sliceToBool S))

    let Ed : ℝ := Ed_triBump_SBool n p σ kDen
    refine ⟨En, Ed, ?_, ?_, ?_⟩
    · simp [En, Cnn]
    · rfl
    ·
      -- With `f = 0`, both expectations are equal, so the LHS is zero.
      have hHE : harmonicExtension (n := n) (r := r) f = 0 := by
        simpa [hf0] using (harmonicExtension_zero (n := n) (r := r) hrn)
      have hHEb : harmonicExtensionBool (n := n) (r := r) f = 0 := by
        funext x
        -- `harmonicExtensionBool` is `harmonicExtension` evaluated on `{0,1}` indicators.
        simp [harmonicExtensionBool, hHE]
      have hLHS0 :
          |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| = 0 := by
        -- Reduce to constant expectations.
        have hgauss : gaussianMeanP n p (fun _x : Fin n → ℝ => ψ 0) = ψ 0 := by
          exact gaussianMeanP_const n p (ψ 0)
        have hslice : sliceAvgBool n r (fun _x : Fin n → Bool => ψ 0) = ψ 0 :=
          SliceCutoffMixture.sliceAvgBool_const (n := n) (k := r) (c := ψ 0) hrn
        simp [hHE, hHEb, hgauss, hslice]
      -- Conclude from nonnegativity of the RHS.
      have hRHS_nonneg :
          0 ≤
            σ * StandardizedWeight.s n p *
                (C *
                  Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                    ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
              (En +
                    |gaussianMeanP n p (fun x =>
                        centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) /
                (σ / 32) := by
        have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
        have hs_nonneg : 0 ≤ StandardizedWeight.s n p := by
          dsimp [StandardizedWeight.s]
          exact Real.sqrt_nonneg _
        have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
        have hmix_nonneg :
            0 ≤
              σ * StandardizedWeight.s n p *
                  (C *
                    Real.sqrt ((4 / (n : ℝ)) *
                      ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                        ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * (n : ℝ))) * 2)))) := by
          refine mul_nonneg (mul_nonneg hσ_nonneg hs_nonneg) ?_
          exact mul_nonneg hC_nonneg (Real.sqrt_nonneg _)
        have hEn_nonneg : 0 ≤ En := by
          simpa [En, EnBound_prod_triBump_chooseM, data,
            triBumpChooseMDataFromSigma, triBumpChooseMData]
            using data.enBoundOptimized_nonneg
        have hEd_nonneg : 0 ≤ Ed := by
          -- `Ed = BE + 2*δ` is nonnegative.
          dsimp [Ed, Ed_triBump_SBool]
          -- `simp` does not unfold this reliably; unfold it directly.
          have hδ_nonneg :
              0 ≤
                (‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kDen).rOut := by
            refine mul_nonneg ?_ ?_
            · exact NNReal.coe_nonneg _
            ·
              have hrOut_pos : 0 < (LipschitzSmoothApprox1D.mollifierBump kDen).rOut := by
                simpa [LipschitzSmoothApprox1D.mollifierBump_rOut] using
                  (LipschitzSmoothApprox1D.mollifierRadius_pos kDen)
              exact le_of_lt hrOut_pos
          have hBE_nonneg :
              0 ≤
                ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kDen) t|
                      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
                    ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
            refine div_nonneg ?_ (Real.sqrt_nonneg _)
            refine mul_nonneg ?_ ?_
            ·
              refine div_nonneg ?_ (by norm_num)
              exact MeasureTheory.integral_nonneg (by intro _t; exact abs_nonneg _)
            ·
              have h_inv_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
              exact add_nonneg h_inv_nonneg (by norm_num)
          have htwo_delta_nonneg :
              0 ≤ 2 *
                ((‖(1 / σ : ℝ)‖₊ : ℝ) *
                  (LipschitzSmoothApprox1D.mollifierBump kDen).rOut) := by
            positivity
          exact add_nonneg hBE_nonneg htwo_delta_nonneg
        have hfrac_nonneg :
            0 ≤ (En + |gaussianMeanP n p (fun x =>
                  centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
          refine div_nonneg ?_ hσ32_nonneg
          refine add_nonneg hEn_nonneg ?_
          exact mul_nonneg (abs_nonneg _) hEd_nonneg
        exact add_nonneg hmix_nonneg hfrac_nonneg
      have :
          |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
            σ * StandardizedWeight.s n p *
                (C *
                  Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                    ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
              (En +
                    |gaussianMeanP n p (fun x =>
                        centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) /
                (σ / 32) := by
        calc
          |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
                sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))|
              = 0 := hLHS0
          _ ≤
              σ * StandardizedWeight.s n p *
                  (C *
                    Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                      ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
                (En +
                      |gaussianMeanP n p (fun x =>
                          centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) /
                  (σ / 32) := hRHS_nonneg
      simpa using this
  ·
    have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    -- Choose the minimizer `M = sqrt(b/a)` so `a*M + b/M = 2*sqrt(a*b)`.
    have ha_pos : 0 < a := by
      simpa [a, data] using data.smoothBudget_pos hp_pos hp_lt_one hσ_pos

    rcases
        abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen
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
        simp [En, EnBound_prod_triBump_chooseM, offset, a, b, data,
          triBumpChooseMDataFromSigma, triBumpChooseMData,
          TriBumpChooseMData.enBoundOptimized]
      have hstep := chooseM_budget_eq_in_num_over_sigma
        (ha := ha_pos) (hb := hb_pos) (hσ_pos := hσ_pos)
        (lhs := |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))|)
        (main := main) (extra := extra) (offset := offset) (a := a) (b := b) ?_
      · rw [hEn_eq]
        exact hstep
      · intro M' hM'_pos
        rcases
            abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen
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
            EnM' = En_prod_triBump_trunc_mollify n r p f d τcube σ M' Cnn k := by
          simpa [τcube, Cnn, k] using hEnM'
        have hEnSmooth' :
            EnSmooth_prod_triBump_mollify n p d τcube σ M' k k = M' * a := by
          simpa [τcube, k, a, data, triBumpChooseMDataFromSigma, triBumpChooseMData, TriBumpChooseMData.smoothBudgetAt, TriBumpChooseMData.tauCube,
            TriBumpChooseMData.smoothBudget, mul_assoc] using
            (data.smoothBudgetAt_eq_mul M')
        have hEnM_form' :
            EnM' = offset + (a * M' + b / M') := by
          simp [hEnM'', En_prod_triBump_trunc_mollify, τcube, k, Cnn, b, hEnSmooth',
            offset, data, triBumpChooseMDataFromSigma, triBumpChooseMData,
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

/-- The bound of
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDen`
with the denominator smoothing index `kDen = kFromSigma σ`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM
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
          ≤ Real.sqrt (n : ℝ)) :
    ∃ En Ed : ℝ,
      En = EnBound_prod_triBump_chooseM n r p f d τslice σ ⟨C, le_of_lt hC_pos⟩ ∧
      Ed = Ed_triBump_SBool n p σ (kFromSigma σ) ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              |gaussianMeanP n p (fun x =>
                  centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
  simpa using
    (abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDen
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
      (hMass_large := hMass_large)
      (kDen := kFromSigma σ))
