import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.ParameterChoice.ChooseMBudget
import Invariance.FKMW.ParameterChoice.TriBumpData
open Finset

/-!
# Choice of the truncation height `M`

In the cutoff argument of the proof of the invariance theorem of Filmus–Kindler–Mossel–Wimmer
(CCC 2016), the numerator error has the form `offset + a*M + b/M` (smooth invariance and truncation
error). This file chooses `M` to balance the two terms, so that the bound no longer takes `M > 0`
as a parameter.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- The invariance bound of
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd`
with the truncation height `M` chosen to balance `a*M + b/M`. The proof takes
`En = (triBumpChooseMDataFromSigma p f d τslice σ C).enBoundLoose`; as stated, however, `En` is only
quantified existentially, with no constraint, so the statement itself is trivially satisfiable. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd_chooseM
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
    ∃ En : ℝ,
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En / (σ / 32)) +
            |gaussianMeanP n p (fun x =>
                centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| := by
  classical
  let τcube : ℝ := τcubeCCC2016 n p d τslice
  let k : ℕ := kFromSigma σ
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩
  let data : TriBumpChooseMData n r :=
    triBumpChooseMDataFromSigma p f d τslice σ Cnn
  -- Second moments that appear in the truncation error term.
  let E2g : ℝ := data.secondMomentGaussian
  let E2c : ℝ := data.secondMomentCube
  let b : ℝ := data.tailBudget
  let a : ℝ := data.smoothBudget

  have hb_nonneg : 0 ≤ b := by
    simpa [b, data] using data.tailBudget_nonneg hp_pos hp_lt_one

  have ha_nonneg : 0 ≤ a := by
    simpa [a, data] using data.smoothBudget_nonneg hp_pos hp_lt_one hσ_pos

  let offset : ℝ := data.offset
  let main : ℝ :=
    σ * StandardizedWeight.s n p *
      (C *
        Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))))
  let tail : ℝ :=
    |gaussianMeanP n p (fun x => centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))|
  let En : ℝ := data.enBoundLoose
  refine ⟨En, ?_⟩
  refine chooseM_budget_over_sigma (ha := ha_nonneg) (hb := hb_nonneg) (hσ_pos := hσ_pos) ?_
  intro M hMpos
  rcases
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
        (hVar := hVar)
        (τslice := τslice) (h_low_influence := h_low_influence)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
        (hMass_large :=
          massLarge_berryEsseenKernelConst_of_expanded (n := n) (p := p) (σ := σ)
            hMass_large)
        (M := M) (hM := hMpos)
    with ⟨EnM, hEnM, hboundM⟩
  have hEnM' :
      EnM = En_prod_triBump_trunc_mollify n r p f d τcube σ M Cnn k := by
    simpa [τcube, Cnn, k] using hEnM
  have hEnSmooth :
      EnSmooth_prod_triBump_mollify n p d τcube σ M k k = M * a := by
    simpa [τcube, k, a, data, triBumpChooseMDataFromSigma, triBumpChooseMData,
      TriBumpChooseMData.tauCube, TriBumpChooseMData.smoothBudgetAt,
      TriBumpChooseMData.smoothBudget, mul_assoc] using
      (data.smoothBudgetAt_eq_mul M)
  have hEnM_form :
      EnM = offset + (a * M + b / M) := by
    simp [hEnM', En_prod_triBump_trunc_mollify, τcube, k, Cnn, b, hEnSmooth, offset,
      data, triBumpChooseMDataFromSigma, triBumpChooseMData,
      TriBumpChooseMData.offset, TriBumpChooseMData.tailBudget,
      TriBumpChooseMData.secondMoment, TriBumpChooseMData.secondMomentGaussian,
      TriBumpChooseMData.secondMomentCube, add_left_comm, add_comm,
      mul_add, div_eq_mul_inv, mul_assoc, mul_comm]
  simpa only [main, tail, En, TriBumpChooseMData.enBoundLoose, hEnM_form, offset, a, b,
    add_assoc, add_left_comm, add_comm] using hboundM

end

end

end
