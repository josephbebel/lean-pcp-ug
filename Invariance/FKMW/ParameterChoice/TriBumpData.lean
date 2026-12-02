import Invariance.FKMW.ParameterChoice.Basic
import Invariance.FKMW.ParameterChoice.Pow4
import Invariance.FKMW.Lipschitz.MollifierConstants
open Finset

/-!
# Parameter data for choosing the truncation height

In the last step of the proof of the invariance theorem of Filmus, Kindler, Mossel and Wimmer
(Invariance principle on the slice, CCC 2016), a Lipschitz test function is truncated at a height
`M`, mollified, and multiplied by the triangular cutoff `CutoffBump.triBump`; the resulting error
bound is then optimized over `M`. Both versions of that argument (with the smoothing indices
`kFromSigma` and with the explicit-denominator index `kFromSigmaPow4`) use the same scalar
quantities: the cube influence budget `τcube`, the smoothing indices, the second moments of the
harmonic extension under the Gaussian and the `p`-biased cube measures, the smooth-invariance
term at `M = 1`, the tail coefficient, and the mollification offset. This file collects them in
the structure `TriBumpChooseMData` and proves their nonnegativity.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-- The parameters of the truncation-height optimization: the bias `p`, the slice function `f`,
its degree `d`, the slice influence budget `tauSlice`, the cutoff width `sigma`, the Lipschitz
constant `C` of the test function, and the mollifier indices `kPsi` (for the test function) and
`kChi` (for the cutoff). -/
structure TriBumpChooseMData (n r : ℕ) where
  p : ℝ
  f : Slice n r → ℝ
  d : ℕ
  tauSlice : ℝ
  sigma : ℝ
  C : NNReal
  kPsi : ℕ
  kChi : ℕ

/-- The `TriBumpChooseMData` with the given fields. -/
noncomputable def triBumpChooseMData
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ)
    (d : ℕ) (tauSlice sigma : ℝ) (C : NNReal) (kPsi kChi : ℕ) :
    TriBumpChooseMData n r where
  p := p
  f := f
  d := d
  tauSlice := tauSlice
  sigma := sigma
  C := C
  kPsi := kPsi
  kChi := kChi

/-- The parameter data with both mollifier indices equal to `kFromSigma sigma`. -/
noncomputable def triBumpChooseMDataFromSigma
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ)
    (d : ℕ) (tauSlice sigma : ℝ) (C : NNReal) :
    TriBumpChooseMData n r :=
  triBumpChooseMData p f d tauSlice sigma C (kFromSigma sigma) (kFromSigma sigma)

/-- The parameter data with `kPsi = kFromSigma sigma` and `kChi = kFromSigmaPow4 sigma`, as used
in the explicit-denominator version of the argument. -/
noncomputable def triBumpChooseMDataCutoffPow4
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ)
    (d : ℕ) (tauSlice sigma : ℝ) (C : NNReal) :
    TriBumpChooseMData n r :=
  triBumpChooseMData p f d tauSlice sigma C (kFromSigma sigma) (kFromSigmaPow4 sigma)

namespace TriBumpChooseMData
open Slice Boolean

/-- The cube influence budget `τcubeCCC2016` derived from the slice influence budget. -/
noncomputable def tauCube {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  τcubeCCC2016 n data.p data.d data.tauSlice

/-- The second moment `E[f̃(√(p(1-p)) z)²]` of the harmonic extension `f̃` of `f` under the
standard Gaussian `z`. -/
noncomputable def secondMomentGaussian {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
    (harmonicExtension (n := n) (r := r) data.f
      (fun i => Real.sqrt (data.p * (1 - data.p)) * z i)) ^ (2 : ℕ))

/-- The second moment of the harmonic extension of `f` under the `p`-biased cube measure. -/
noncomputable def secondMomentCube {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  cubeMeanP n data.p (fun x : Fin n → Bool =>
    (harmonicExtensionBool (n := n) (r := r) data.f x) ^ 2)

/-- The sum of the Gaussian and cube second moments. -/
noncomputable def secondMoment {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  data.secondMomentGaussian + data.secondMomentCube

/-- The truncation-tail coefficient `C² · secondMoment`. -/
noncomputable def tailBudget {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  ((data.C : ℝ) ^ 2) * data.secondMoment

/-- The smooth-invariance error term `EnSmooth_prod_triBump_mollify` at truncation height `M`;
it is linear in `M` (`smoothBudgetAt_eq_mul`). -/
noncomputable def smoothBudgetAt {n r : ℕ} (data : TriBumpChooseMData n r) (M : ℝ) : ℝ :=
  EnSmooth_prod_triBump_mollify n data.p data.d data.tauCube data.sigma M data.kPsi data.kChi

/-- The smooth-invariance error term at `M = 1`. -/
noncomputable def smoothBudget {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  data.smoothBudgetAt 1

/-- The mollification offset `2 C · rOut`, where `rOut` is the outer radius of the mollifier bump
of index `kPsi`. -/
noncomputable def offset {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  2 * ((data.C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump data.kPsi).rOut)

/-- The error bound `offset + S + T + 2√(S T) = offset + (√S + √T)²`, with `S = smoothBudget`
and `T = tailBudget`. -/
noncomputable def enBoundLoose {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  data.offset + data.smoothBudget + data.tailBudget +
    2 * Real.sqrt (data.smoothBudget * data.tailBudget)

/-- The error bound after optimizing the truncation height: `offset + 2√(S T)`, with
`S = smoothBudget` and `T = tailBudget`. -/
noncomputable def enBoundOptimized {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  data.offset + 2 * Real.sqrt (data.smoothBudget * data.tailBudget)

/-- The optimized error bound `offset + 2√(S T)` when the tail coefficient `T` is nonzero, and
`offset + S` (truncation height `1`) when `T = 0`. -/
noncomputable def enBoundOptimizedOrUnit {n r : ℕ} (data : TriBumpChooseMData n r) : ℝ :=
  data.offset +
    if data.tailBudget = 0 then data.smoothBudget
    else 2 * Real.sqrt (data.smoothBudget * data.tailBudget)

lemma secondMomentGaussian_nonneg
    {n r : ℕ} (data : TriBumpChooseMData n r) :
    0 ≤ data.secondMomentGaussian := by
  simp [secondMomentGaussian, Gaussian.gaussianMean]
  exact MeasureTheory.integral_nonneg (fun _z => sq_nonneg _)

lemma secondMomentCube_nonneg
    {n r : ℕ} (data : TriBumpChooseMData n r)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1) :
    0 ≤ data.secondMomentCube := by
  unfold secondMomentCube cubeMeanP
  refine Finset.sum_nonneg ?_
  intro x _hx
  exact mul_nonneg (sq_nonneg _) (cubeWeight_nonneg n data.p hp_pos hp_lt_one x)

lemma secondMoment_nonneg
    {n r : ℕ} (data : TriBumpChooseMData n r)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1) :
    0 ≤ data.secondMoment :=
  add_nonneg data.secondMomentGaussian_nonneg
    (data.secondMomentCube_nonneg hp_pos hp_lt_one)

lemma tailBudget_nonneg
    {n r : ℕ} (data : TriBumpChooseMData n r)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1) :
    0 ≤ data.tailBudget := by
  exact mul_nonneg (sq_nonneg _) (data.secondMoment_nonneg hp_pos hp_lt_one)

lemma smoothBudgetAt_eq_mul
    {n r : ℕ} (data : TriBumpChooseMData n r) (M : ℝ) :
    data.smoothBudgetAt M = M * data.smoothBudget := by
  simpa [smoothBudgetAt, smoothBudget] using
    (EnSmooth_prod_triBump_mollify_eq_mul (n := n) (p0 := data.p)
      (d := data.d) (τ := data.tauCube) (σ := data.sigma)
      (M := M) (kPsi := data.kPsi) (kChi := data.kChi))

lemma smoothBudget_nonneg
    {n r : ℕ} (data : TriBumpChooseMData n r)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1)
    (hσ_pos : 0 < data.sigma) :
    0 ≤ data.smoothBudget := by
  have hσ_nonneg : 0 ≤ data.sigma := le_of_lt hσ_pos
  have hp1_pos : 0 < (1 - data.p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < data.p * (1 - data.p) := mul_pos hp_pos hp1_pos
  have hp1p_nonneg : 0 ≤ data.p * (1 - data.p) := le_of_lt hp1p_pos
  have hrOut_nonneg : 0 ≤ (LipschitzSmoothApprox1D.mollifierBump data.kChi).rOut := by
    have hrOut_pos : 0 < (LipschitzSmoothApprox1D.mollifierBump data.kChi).rOut := by
      simpa [LipschitzSmoothApprox1D.mollifierBump_rOut] using
        (LipschitzSmoothApprox1D.mollifierRadius_pos data.kChi)
    exact le_of_lt hrOut_pos
  have hI1Psi : 0 ≤ mollifierI1 data.kPsi := mollifierI1_nonneg data.kPsi
  have hI2Psi : 0 ≤ mollifierI2 data.kPsi := mollifierI2_nonneg data.kPsi
  have hI3Psi : 0 ≤ mollifierI3 data.kPsi := mollifierI3_nonneg data.kPsi
  have hI1Chi : 0 ≤ mollifierI1 data.kChi := mollifierI1_nonneg data.kChi
  have hI2Chi : 0 ≤ mollifierI2 data.kChi := mollifierI2_nonneg data.kChi
  have hI3Chi : 0 ≤ mollifierI3 data.kChi := mollifierI3_nonneg data.kChi
  have : 0 ≤ data.smoothBudgetAt 1 := by
    simp (config := {zeta := true})
      [smoothBudgetAt, EnSmooth_prod_triBump_mollify]
    positivity [hσ_nonneg, hp1p_nonneg, hrOut_nonneg,
      hI1Psi, hI2Psi, hI3Psi, hI1Chi, hI2Chi, hI3Chi]
  simpa [smoothBudget] using this

lemma smoothBudget_pos
    {n r : ℕ} (data : TriBumpChooseMData n r)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1)
    (hσ_pos : 0 < data.sigma) :
    0 < data.smoothBudget := by
  have hσ_inv_pos : 0 < (1 / data.sigma : ℝ) := by positivity
  have hσ_inv_nonneg : 0 ≤ (1 / data.sigma : ℝ) := le_of_lt hσ_inv_pos
  have hrOut_pos : 0 < (LipschitzSmoothApprox1D.mollifierBump data.kChi).rOut := by
    simpa [LipschitzSmoothApprox1D.mollifierBump_rOut] using
      (LipschitzSmoothApprox1D.mollifierRadius_pos data.kChi)
  have hp1_pos : 0 < (1 - data.p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < data.p * (1 - data.p) := mul_pos hp_pos hp1_pos
  have hd_nonneg : 0 ≤ (data.d : ℝ) := by exact_mod_cast (Nat.zero_le data.d)
  have hT_nonneg : 0 ≤ (data.d : ℝ) / (data.p * (1 - data.p)) * (10 : ℝ) := by
    have hdiv_nonneg : 0 ≤ (data.d : ℝ) / (data.p * (1 - data.p)) :=
      div_nonneg hd_nonneg (le_of_lt hp1p_pos)
    exact mul_nonneg hdiv_nonneg (by norm_num)
  have : 0 < data.smoothBudgetAt 1 := by
    simp (config := {zeta := true})
      [smoothBudgetAt, EnSmooth_prod_triBump_mollify]
    refine add_pos_of_nonneg_of_pos ?_ ?_
    · positivity [hT_nonneg]
    · positivity [hσ_inv_pos, hσ_inv_nonneg, hrOut_pos]
  simpa [smoothBudget] using this

lemma offset_nonneg
    {n r : ℕ} (data : TriBumpChooseMData n r) :
    0 ≤ data.offset := by
  have hrOut_pos : 0 < (LipschitzSmoothApprox1D.mollifierBump data.kPsi).rOut := by
    simpa [LipschitzSmoothApprox1D.mollifierBump_rOut] using
      (LipschitzSmoothApprox1D.mollifierRadius_pos data.kPsi)
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (mul_nonneg data.C.2 (le_of_lt hrOut_pos))

lemma enBoundOptimized_nonneg
    {n r : ℕ} (data : TriBumpChooseMData n r) :
    0 ≤ data.enBoundOptimized := by
  exact add_nonneg data.offset_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _))

end TriBumpChooseMData

/-- The optimized truncation-height error bound for the data with both mollifier indices
`kFromSigma σ`. -/
noncomputable def EnBound_prod_triBump_chooseM
    (n r : ℕ) (p : ℝ) (f : Slice n r → ℝ)
    (d : ℕ) (τslice σ : ℝ) (C : NNReal) : ℝ :=
  (triBumpChooseMDataFromSigma (n := n) (r := r) p f d τslice σ C).enBoundOptimized

/-- The error bound `enBoundOptimizedOrUnit` for the data with mollifier indices `kFromSigma σ`
and `kFromSigmaPow4 σ`. -/
noncomputable def EnBound_prod_triBump_chooseM_cutoffPow4
    (n r : ℕ) (p : ℝ) (f : Slice n r → ℝ)
    (d : ℕ) (τslice σ : ℝ) (C : NNReal) : ℝ :=
  (triBumpChooseMDataCutoffPow4 (n := n) (r := r) p f d τslice σ C).enBoundOptimizedOrUnit

end

end

end

end Invariance.FKMW
