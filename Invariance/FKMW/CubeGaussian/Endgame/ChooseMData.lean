import Invariance.FKMW.CubeGaussian.Endgame.Lipschitz
import Invariance.FKMW.Lipschitz.MollifierConstants
import Invariance.FKMW.Helpers.SliceInfluenceNonneg
import Invariance.FKMW.Helpers.LinearArith
open Finset

/-!
# Constants of the cube-versus-Gaussian bound with optimized truncation height

The cube-versus-Gaussian bound for a Lipschitz test function is obtained by truncating and
mollifying the test function and then choosing the truncation height `M` to balance the terms
`a * M + b / M`. It has two variants: one assuming a bound `τslice` on the slice influences (turned
into a cube influence bound by `τcubeCCC2016`), and one assuming a uniform cube influence bound
together with a bound on the sum of the cube influences. This file names the kernel constant, the
second-moment term, the shape of the final right-hand side and the coefficient `A` of each variant,
so that the bounds in `Invariance.FKMW.CubeGaussian.Endgame.ChooseM` and
`Invariance.FKMW.CubeGaussian.Endgame.ChooseMSumInfluence` can be stated compactly.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice

open CubeGaussian

/-! ### Shared scalar terms -/

/-- `max 1 (I₃(k) / 6)`, where `I₃(k) = mollifierI3 k` is the `L¹` norm of the third derivative of
the mollifier kernel of index `k`; the Taylor constant of the mollified test function, bounded
below by `1`. -/
noncomputable def cubeGaussianChooseMK3 (k : ℕ) : ℝ :=
  max 1 (mollifierI3 k / 6)

/-- The factor `1/√(p(1-p)) + 3`, which bounds the third absolute moments of the coordinates entering
the Lindeberg replacement step. -/
noncomputable def cubeGaussianKernelFactor (p : ℝ) : ℝ :=
  (1 / Real.sqrt (p * (1 - p))) + 3

/-- The sum of the second moments of the harmonic extension of `f` under the `p`-biased cube and
under the matching Gaussian measure. -/
noncomputable def cubeGaussianSecondMomentBudget
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ) : ℝ :=
  cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
    gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ))

/-- `2 C r_k`, where `r_k = 1/(k+1)` is the outer radius of the mollifier bump of index `k`: the
cost of replacing a `C`-Lipschitz test function by its mollification, counted on both sides. -/
noncomputable def cubeGaussianChooseMOffset (C : ℝ) (k : ℕ) : ℝ :=
  2 * C * (LipschitzSmoothApprox1D.mollifierBump k).rOut

/-- The final right-hand side `2 C r_k + C A + 2 C √(A E₂)` of the cube-versus-Gaussian bound,
with `A` the coefficient of the truncation height and `E₂` the second-moment term. -/
noncomputable def cubeGaussianChooseMRhs (A E2 C : ℝ) (k : ℕ) : ℝ :=
  cubeGaussianChooseMOffset C k + C * A + 2 * C * Real.sqrt (A * E2)

/-! ### Uniform slice-influence choose-`M` data -/

/-- Parameters of the slice-influence variant of the bound: the density `p`, the slice function
`f`, the degree bound `d`, the slice influence bound `tauSlice` and the mollifier index `k`. -/
structure CubeGaussianUniformChooseMData (n r : ℕ) where
  p : ℝ
  f : Slice n r → ℝ
  d : ℕ
  tauSlice : ℝ
  k : ℕ

/-- The `CubeGaussianUniformChooseMData` record with the given fields. -/
noncomputable def cubeGaussianUniformChooseMData
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ) (d : ℕ) (tauSlice : ℝ) (k : ℕ) :
    CubeGaussianUniformChooseMData n r where
  p := p
  f := f
  d := d
  tauSlice := tauSlice
  k := k

namespace CubeGaussianUniformChooseMData

/-- The Taylor constant `cubeGaussianChooseMK3 k` of this parameter set. -/
noncomputable def k3 {n r : ℕ} (data : CubeGaussianUniformChooseMData n r) : ℝ :=
  cubeGaussianChooseMK3 data.k

/-- The uniform cube influence bound `τcubeCCC2016 n p d tauSlice` derived from the slice influence
bound. -/
noncomputable def tauCube {n r : ℕ} (data : CubeGaussianUniformChooseMData n r) : ℝ :=
  τcubeCCC2016 n data.p data.d data.tauSlice

/-- The coefficient `A` of the truncation height with the raw constant `I₃(k)/6`:
`(I₃(k)/6) · (1/√(p(1-p)) + 3) · n · √(K(p)^{2d} τ³)`, with `K = replaceOnK` and `τ = tauCube`. -/
noncomputable def rawA {n r : ℕ} (data : CubeGaussianUniformChooseMData n r) : ℝ :=
  (mollifierI3 data.k / 6) * cubeGaussianKernelFactor data.p *
    ((n : ℝ) * Real.sqrt ((((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
      (data.tauCube ^ (3 : ℕ))))

/-- The coefficient `A` of the truncation height, with `I₃(k)/6` replaced by
`cubeGaussianChooseMK3 k ≥ I₃(k)/6`. -/
noncomputable def a {n r : ℕ} (data : CubeGaussianUniformChooseMData n r) : ℝ :=
  data.k3 * cubeGaussianKernelFactor data.p *
    ((n : ℝ) * Real.sqrt ((((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
      (data.tauCube ^ (3 : ℕ))))

/-- The second-moment term `cubeGaussianSecondMomentBudget p f`. -/
noncomputable def secondMoment {n r : ℕ} (data : CubeGaussianUniformChooseMData n r) : ℝ :=
  cubeGaussianSecondMomentBudget data.p data.f

/-- The right-hand side of the bound for a `C`-Lipschitz test function. -/
noncomputable def rhs {n r : ℕ} (data : CubeGaussianUniformChooseMData n r) (C : ℝ) : ℝ :=
  cubeGaussianChooseMRhs data.a data.secondMoment C data.k

end CubeGaussianUniformChooseMData

/-! ### Sum-influence choose-`M` data -/

/-- Parameters of the sum-influence variant of the bound: the density `p`, the slice function `f`,
the degree bound `d`, a uniform bound `tauCube` on the cube influences, a bound
`influenceSumBound` on their sum, and the mollifier index `k`. -/
structure CubeGaussianSumChooseMData (n r : ℕ) where
  p : ℝ
  f : Slice n r → ℝ
  d : ℕ
  tauCube : ℝ
  influenceSumBound : ℝ
  k : ℕ

/-- The `CubeGaussianSumChooseMData` record with the given fields (`T` is the influence-sum
bound). -/
noncomputable def cubeGaussianSumChooseMData
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ) (d : ℕ) (tauCube T : ℝ) (k : ℕ) :
    CubeGaussianSumChooseMData n r where
  p := p
  f := f
  d := d
  tauCube := tauCube
  influenceSumBound := T
  k := k

namespace CubeGaussianSumChooseMData

/-- The Taylor constant `cubeGaussianChooseMK3 k` of this parameter set. -/
noncomputable def k3 {n r : ℕ} (data : CubeGaussianSumChooseMData n r) : ℝ :=
  cubeGaussianChooseMK3 data.k

/-- The coefficient `A` of the truncation height with the raw constant `I₃(k)/6`:
`(I₃(k)/6) · (1/√(p(1-p)) + 3) · √(K(p)^{2d}) · √τ · T`, with `K = replaceOnK`, `τ = tauCube` and
`T = influenceSumBound`. -/
noncomputable def rawA {n r : ℕ} (data : CubeGaussianSumChooseMData n r) : ℝ :=
  (mollifierI3 data.k / 6) * cubeGaussianKernelFactor data.p *
    (Real.sqrt (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
      Real.sqrt data.tauCube * data.influenceSumBound)

/-- The coefficient `A` of the truncation height, with `I₃(k)/6` replaced by
`cubeGaussianChooseMK3 k ≥ I₃(k)/6`. -/
noncomputable def a {n r : ℕ} (data : CubeGaussianSumChooseMData n r) : ℝ :=
  data.k3 * cubeGaussianKernelFactor data.p *
    (Real.sqrt (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
      Real.sqrt data.tauCube * data.influenceSumBound)

/-- The second-moment term `cubeGaussianSecondMomentBudget p f`. -/
noncomputable def secondMoment {n r : ℕ} (data : CubeGaussianSumChooseMData n r) : ℝ :=
  cubeGaussianSecondMomentBudget data.p data.f

/-- The right-hand side of the bound for a `C`-Lipschitz test function. -/
noncomputable def rhs {n r : ℕ} (data : CubeGaussianSumChooseMData n r) (C : ℝ) : ℝ :=
  cubeGaussianChooseMRhs data.a data.secondMoment C data.k

end CubeGaussianSumChooseMData

/-! ### Positivity and monotonicity lemmas -/

lemma cubeGaussianChooseMK3_pos (k : ℕ) : 0 < cubeGaussianChooseMK3 k := by
  dsimp [cubeGaussianChooseMK3]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)

lemma mollifierI3_div_six_le_cubeGaussianChooseMK3 (k : ℕ) :
    mollifierI3 k / 6 ≤ cubeGaussianChooseMK3 k := by
  dsimp [cubeGaussianChooseMK3]
  exact le_max_right _ _

lemma cubeGaussianKernelFactor_pos {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 < cubeGaussianKernelFactor p := by
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp_mul_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hsqrt_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hp_mul_pos
  have : 0 < (1 / Real.sqrt (p * (1 - p)) : ℝ) := one_div_pos.mpr hsqrt_pos
  dsimp [cubeGaussianKernelFactor]
  positivity

lemma cubeGaussianKernelFactor_nonneg {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ cubeGaussianKernelFactor p :=
  le_of_lt (cubeGaussianKernelFactor_pos hp_pos hp_lt_one)

lemma cubeGaussianSecondMomentBudget_nonneg
    {n r : ℕ} {p : ℝ} (f : Slice n r → ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ cubeGaussianSecondMomentBudget (n := n) (r := r) p f := by
  have hE2c_nonneg :
      0 ≤ cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
    unfold cubeMeanP
    refine Finset.sum_nonneg ?_
    intro x _hx
    exact mul_nonneg (sq_nonneg _) (cubeWeight_nonneg n p hp_pos hp_lt_one x)
  have hE2g_nonneg :
      0 ≤ gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)) := by
    simp [gaussianMeanP, Gaussian.gaussianMean]
    refine MeasureTheory.integral_nonneg ?_
    intro _z
    exact sq_nonneg _
  exact add_nonneg hE2c_nonneg hE2g_nonneg

lemma replaceOnK_sq_pow_pos (p : ℝ) (d : ℕ) :
    0 < (((replaceOnK p) ^ (2 : ℕ)) ^ d : ℝ) := by
  have hρ_pos : 0 < (replaceOnK p : ℝ) := by
    have hρ_ge_one : (1 : ℝ) ≤ replaceOnK p := one_le_replaceOnK (p0 := p)
    exact lt_of_lt_of_le (by norm_num) hρ_ge_one
  have : 0 < ((replaceOnK p) ^ (2 : ℕ) : ℝ) := by positivity
  exact pow_pos this d

lemma tauCubeCCC2016_sliceCoeff_nonneg
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hnmd_pos : 0 < (n : ℝ) - (d : ℝ)) :
    0 ≤
      ((2 * (n : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) *
        (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) := by
  have hn_posR : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  have hden_pos : 0 < p * (1 - p) * ((n : ℝ) - (d : ℝ)) :=
    p_mul_one_sub_p_mul_sub_pos hp_pos hp_lt_one hnmd_pos
  have hfac_nonneg :
      0 ≤ (2 * (n : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) := by
    exact div_nonneg (by positivity) (le_of_lt hden_pos)
  have hinner_nonneg :
      0 ≤ (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by
    have hden2_pos : 0 < p * (1 - p) * (n : ℝ) :=
      p_mul_one_sub_p_mul_nat_pos hp_pos hp_lt_one hn_posR
    have hfrac_nonneg : 0 ≤ 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) :=
      div_nonneg (by positivity) (le_of_lt hden2_pos)
    positivity
  exact mul_nonneg hfac_nonneg hinner_nonneg

lemma tauCubeCCC2016_tailCoeff_pos
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hnmd_pos : 0 < (n : ℝ) - (d : ℝ)) :
    0 <
      ((2 * (d : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) *
        ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
  have hn_posR : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  have hden_pos : 0 < p * (1 - p) * ((n : ℝ) - (d : ℝ)) :=
    p_mul_one_sub_p_mul_sub_pos hp_pos hp_lt_one hnmd_pos
  have hfac_pos : 0 < (2 * (d : ℝ)) / (p * (1 - p) * ((n : ℝ) - (d : ℝ))) := by
    have hd_posR : 0 < (d : ℝ) := by exact_mod_cast hd_pos
    exact div_pos (by positivity) hden_pos
  have hinner_pos : 0 < (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2 := by
    have hden2_pos : 0 < p * (1 - p) * (n : ℝ) :=
      p_mul_one_sub_p_mul_nat_pos hp_pos hp_lt_one hn_posR
    have hfrac_nonneg : 0 ≤ 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) :=
      div_nonneg (by positivity) (le_of_lt hden2_pos)
    have hone_pos : 0 < (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by
      positivity
    positivity
  exact mul_pos hfac_pos hinner_pos

lemma tauCubeCCC2016_pos_of_tauSlice_nonneg
    {n d : ℕ} {p tauSlice : ℝ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hnmd_pos : 0 < (n : ℝ) - (d : ℝ))
    (htau_nonneg : 0 ≤ tauSlice) :
    0 < τcubeCCC2016 n p d tauSlice := by
  have hbase_pos :
      0 <
        ((2 * (d : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
    exact tauCubeCCC2016_tailCoeff_pos hn_pos hd_pos hp_pos hp_lt_one hnmd_pos
  have hfirst_nonneg :
      0 ≤
        ((2 * (n : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) *
            (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * tauSlice := by
    exact mul_nonneg
      (tauCubeCCC2016_sliceCoeff_nonneg hn_pos hp_pos hp_lt_one hnmd_pos)
      htau_nonneg
  dsimp [τcubeCCC2016]
  exact lt_of_lt_of_le hbase_pos (le_add_of_nonneg_left hfirst_nonneg)

lemma CubeGaussianUniformChooseMData.a_pos
    {n r : ℕ} (data : CubeGaussianUniformChooseMData n r)
    (hn_pos : 0 < n) (hd_pos : 0 < data.d)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1)
    (hnmd_pos : 0 < (n : ℝ) - (data.d : ℝ))
    (htau_nonneg : 0 ≤ data.tauSlice) :
    0 < data.a := by
  have hn_posR : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  have hpow_pos : 0 < (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d : ℝ) :=
    replaceOnK_sq_pow_pos data.p data.d
  have htail_pos : 0 < data.tauCube :=
    tauCubeCCC2016_pos_of_tauSlice_nonneg (n := n) (d := data.d) (p := data.p)
      hn_pos hd_pos hp_pos hp_lt_one hnmd_pos htau_nonneg
  have hsqrt_tail_pos :
      0 < Real.sqrt ((((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
        (data.tauCube ^ (3 : ℕ))) := by
    have hins_pos :
        0 < (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d : ℝ) *
          (data.tauCube ^ (3 : ℕ)) := by
      exact mul_pos hpow_pos (pow_pos htail_pos 3)
    exact Real.sqrt_pos.2 hins_pos
  have hn_mul_sqrt_pos :
      0 < (n : ℝ) * Real.sqrt ((((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
        (data.tauCube ^ (3 : ℕ))) :=
    mul_pos hn_posR hsqrt_tail_pos
  have h12 : 0 < data.k3 * cubeGaussianKernelFactor data.p :=
    mul_pos (cubeGaussianChooseMK3_pos data.k)
      (cubeGaussianKernelFactor_pos hp_pos hp_lt_one)
  dsimp [CubeGaussianUniformChooseMData.a, CubeGaussianUniformChooseMData.k3]
  simpa [mul_assoc, CubeGaussianUniformChooseMData.k3] using mul_pos h12 hn_mul_sqrt_pos

lemma CubeGaussianSumChooseMData.a_pos
    {n r : ℕ} (data : CubeGaussianSumChooseMData n r)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1)
    (htau_pos : 0 < data.tauCube) (hT_pos : 0 < data.influenceSumBound) :
    0 < data.a := by
  have hpow_pos : 0 < (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d : ℝ) :=
    replaceOnK_sq_pow_pos data.p data.d
  have htail_pos : 0 < Real.sqrt data.tauCube := Real.sqrt_pos.2 htau_pos
  have hprod_pos :
      0 < Real.sqrt (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
        Real.sqrt data.tauCube * data.influenceSumBound := by
    have : 0 < Real.sqrt (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) :=
      Real.sqrt_pos.2 hpow_pos
    exact mul_pos (mul_pos this htail_pos) hT_pos
  have h12 : 0 < data.k3 * cubeGaussianKernelFactor data.p :=
    mul_pos (cubeGaussianChooseMK3_pos data.k)
      (cubeGaussianKernelFactor_pos hp_pos hp_lt_one)
  dsimp [CubeGaussianSumChooseMData.a, CubeGaussianSumChooseMData.k3]
  simpa [mul_assoc, CubeGaussianSumChooseMData.k3] using mul_pos h12 hprod_pos

lemma CubeGaussianUniformChooseMData.rawA_le_a
    {n r : ℕ} (data : CubeGaussianUniformChooseMData n r)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1) :
    data.rawA ≤ data.a := by
  have hfactor_nonneg :
      0 ≤ cubeGaussianKernelFactor data.p *
          ((n : ℝ) * Real.sqrt ((((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
            (data.tauCube ^ (3 : ℕ)))) := by
    have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    exact mul_nonneg (cubeGaussianKernelFactor_nonneg hp_pos hp_lt_one)
      (mul_nonneg hn_nonneg (Real.sqrt_nonneg _))
  have hmul :=
    mul_le_mul_of_nonneg_right (mollifierI3_div_six_le_cubeGaussianChooseMK3 data.k)
      hfactor_nonneg
  simpa [CubeGaussianUniformChooseMData.rawA, CubeGaussianUniformChooseMData.a,
    CubeGaussianUniformChooseMData.k3, mul_assoc] using hmul

lemma CubeGaussianSumChooseMData.rawA_le_a
    {n r : ℕ} (data : CubeGaussianSumChooseMData n r)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1)
    (hT_nonneg : 0 ≤ data.influenceSumBound) :
    data.rawA ≤ data.a := by
  have hfactor_nonneg :
      0 ≤ cubeGaussianKernelFactor data.p *
        (Real.sqrt (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
          Real.sqrt data.tauCube * data.influenceSumBound) := by
    have htail_nonneg :
        0 ≤ Real.sqrt (((replaceOnK data.p) ^ (2 : ℕ)) ^ data.d) *
          Real.sqrt data.tauCube * data.influenceSumBound :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hT_nonneg
    exact mul_nonneg (cubeGaussianKernelFactor_nonneg hp_pos hp_lt_one) htail_nonneg
  have hmul :=
    mul_le_mul_of_nonneg_right (mollifierI3_div_six_le_cubeGaussianChooseMK3 data.k)
      hfactor_nonneg
  simpa [CubeGaussianSumChooseMData.rawA, CubeGaussianSumChooseMData.a,
    CubeGaussianSumChooseMData.k3, mul_assoc] using hmul

lemma CubeGaussianUniformChooseMData.mul_rawA_le_mul_a
    {n r : ℕ} (data : CubeGaussianUniformChooseMData n r)
    {Mtr : ℝ} (hMtr_nonneg : 0 ≤ Mtr)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1) :
    Mtr * data.rawA ≤ Mtr * data.a := by
  exact mul_le_mul_of_nonneg_left (data.rawA_le_a hp_pos hp_lt_one) hMtr_nonneg

lemma CubeGaussianSumChooseMData.mul_rawA_le_mul_a
    {n r : ℕ} (data : CubeGaussianSumChooseMData n r)
    {Mtr : ℝ} (hMtr_nonneg : 0 ≤ Mtr)
    (hp_pos : 0 < data.p) (hp_lt_one : data.p < 1)
    (hT_nonneg : 0 ≤ data.influenceSumBound) :
    Mtr * data.rawA ≤ Mtr * data.a := by
  exact mul_le_mul_of_nonneg_left (data.rawA_le_a hp_pos hp_lt_one hT_nonneg) hMtr_nonneg

end

end

end

end Invariance.FKMW
