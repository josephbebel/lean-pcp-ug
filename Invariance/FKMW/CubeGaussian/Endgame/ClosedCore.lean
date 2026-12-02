import Invariance.FKMW.Theorem.EndpointsCore
import Invariance.FKMW.CubeGaussian.Endgame.ChooseM

/-!
# Closed-form constants for the cube-to-Gaussian step

Explicit constants `paperClosedCube*` for the cube-versus-Gaussian comparison of the invariance
principle of Filmus–Kindler–Mossel–Wimmer, obtained from the slice-influence variant of the bound
(`CubeGaussianUniformChooseMData`) with the mollifier index fixed to `k = 0`, and the bound
`abs_cubeMeanP_sub_gaussianMeanP_le_paperClosedCubeGaussErr` stated with them.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

open CubeGaussian

/-- The mollifier index used for the closed-form constants, `k = 0` (mollifier radius `1`). -/
noncomputable def paperClosedCubeK : ℕ := 0

/-- The Taylor constant `cubeGaussianChooseMK3 0`. -/
noncomputable def paperClosedCubeK3 : ℝ :=
  cubeGaussianChooseMK3 paperClosedCubeK

/-- The cube influence bound `τcubeCCC2016 n p d τslice` derived from a slice influence bound. -/
noncomputable def paperClosedCubeTaucube
    (n : ℕ) (p : ℝ) (d : ℕ) (τslice : ℝ) : ℝ :=
  τcubeCCC2016 n p d τslice

/-- The coefficient `A` of the truncation height at mollifier index `0`:
`K₃ · (1/√(p(1-p)) + 3) · n · √(K(p)^{2d} τ³)`, with `K₃ = paperClosedCubeK3`, `K = replaceOnK`
and `τ = paperClosedCubeTaucube n p d τslice`. -/
noncomputable def paperClosedCubeA
    (n : ℕ) (p : ℝ) (d : ℕ) (τslice : ℝ) : ℝ :=
  paperClosedCubeK3 * cubeGaussianKernelFactor p *
    ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
      ((paperClosedCubeTaucube n p d τslice) ^ (3 : ℕ))))

/-- The sum of the cube and Gaussian second moments of the harmonic extension of `f`. -/
noncomputable def paperClosedCubeE2
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ) : ℝ :=
  cubeGaussianSecondMomentBudget (n := n) (r := r) p f

/-- The closed-form cube-versus-Gaussian error
`2C + C A + 2 C √(A E₂)` (`cubeGaussianChooseMRhs` at mollifier index `0`). -/
noncomputable def paperClosedCubeGaussErr
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ) (d : ℕ) (τslice C : ℝ) : ℝ :=
  cubeGaussianChooseMRhs (paperClosedCubeA n p d τslice)
    (paperClosedCubeE2 (n := n) (r := r) p f) C paperClosedCubeK

/-- The right-hand side `paperSigmaEndpointRhs` of the invariance bound for the endpoint `ep`, with
the cube-versus-Gaussian error `paperClosedCubeGaussErr` added when `ep` is the cube. -/
noncomputable def paperClosedCubeEndpointRhs
    {n r : ℕ} (ep : Endpoint) (p : ℝ) (f : Slice n r → ℝ)
    (d : ℕ) (τslice En C : ℝ) : ℝ :=
  paperSigmaEndpointRhs (n := n) (r := r) ep p f d τslice En C
    (paperClosedCubeGaussErr (n := n) (r := r) p f d τslice C)

/-- Cube-versus-Gaussian bound with closed-form constants: for a slice function `f` of degree at
most `d ≥ 1`, variance at most `1` and slice influences at most `τslice`, at density
`p = r/n ≤ 1/2` with `n ≥ d²/(p(1-p))`, and a `C`-Lipschitz `ψ`,
`|E_cube ψ(f) - E_gauss ψ(f)| ≤ paperClosedCubeGaussErr p f d τslice C`. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_paperClosedCubeGaussErr
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1 / 2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ paperClosedCubeGaussErr (n := n) (r := r) p f d τslice C := by
  simpa [paperClosedCubeGaussErr, paperClosedCubeE2, paperClosedCubeA,
    paperClosedCubeTaucube, paperClosedCubeK3, paperClosedCubeK,
    cubeGaussianUniformChooseMData, CubeGaussianUniformChooseMData.rhs, CubeGaussianUniformChooseMData.a,
    CubeGaussianUniformChooseMData.secondMoment, CubeGaussianUniformChooseMData.k3,
    CubeGaussianUniformChooseMData.tauCube, cubeGaussianChooseMRhs,
    cubeGaussianChooseMOffset, cubeGaussianChooseMK3, cubeGaussianKernelFactor] using
    (Invariance.FKMW.abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_chooseM_of_lowDegree_of_sliceInfluence
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (k := paperClosedCubeK))

end

end

end
