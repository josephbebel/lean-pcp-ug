import UniqueGames.ConstantRegime.Pinning.Near1.ComponentReductions
import UniqueGames.ConstantRegime.Pinning.Collision.MuPFromTailForcing

import Mathlib.Tactic.Linarith

/-!
# ConstantRegime: `P`-component pinning from a near-`1` lazy eigenvalue (via tail forcing)

The conditional reduction combines:

* `UniqueGames.ConstantRegime.Pinning.Near1.ComponentReductions` (near-`1` component eigenvalue bounds), and
* `UniqueGames.ConstantRegime.Pinning.Collision.MuPFromTailForcing` (the head-contraction range bound)

to show that a near-`1` eigenvalue for the lazy mixed walk forces the head contraction
range to land in the forcing submodule `T`, assuming a tail forcing hypothesis.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => Tensor (n1 :: tailDims)
local notation "d" => (tailDims.length + 1)
local notation "dR" => ((d : ℕ) : ℝ)

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupG1_MuPPin : AddCommGroup G1 := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeG1_MuPPin : Fintype G1 := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqG1_MuPPin : DecidableEq G1 := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleG1_MuPPin : Module F2 G1 := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

theorem muPEigenvalueMix_eq_cayleyEigenvalueGT (r : G1) :
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
      =
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muP (n1 := n1) (tailDims := tailDims)) r := by
  classical
  -- Both sides are the same `wavg` against the dot-product pairing; unfold the abbreviations.
  simp [muPEigenvalueMix, eigenMix, BpairMix, cayleyEigenvalue, cayleyEigenvalueGT, chiGT, chi]

theorem range_contractHeadLinear_le_of_muEigenvalueMix_ge
    (params : TailForcingParams tailDims)
    {τ : ℝ} (hd2 : 2 ≤ d)
    (hτ : dR * (2 * τ) < params.ε0 / 2)
    (r : G1)
    (h :
      muEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) ≤ params.T := by
  classical
  -- Reduce to a near-`1` bound for the `P` component.
  have hP :
      muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - dR * (2 * τ) :=
    muPEigenvalueMix_ge_of_muEigenvalueMix_ge (n1 := n1) (tailDims := tailDims)
      (τ := τ) (r := r) hd2 h
  -- Transport to the `cayleyEigenvalueGT` form expected by `MuPPinningFromTailForcing`.
  have hP' :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muP (n1 := n1) (tailDims := tailDims)) r
        ≥ 1 - dR * (2 * τ) := by
    have hEq := muPEigenvalueMix_eq_cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims) (r := r)
    simpa [hEq] using hP
  -- Apply the forcing lemma, with `η := dR * (2 * τ)`.
  exact
    range_contractHeadLinear_le_of_muP_eigen_ge (n1 := n1) (tailDims := tailDims)
      (params := params) (η := dR * (2 * τ)) (by linarith) r hP'

end

end

end UniqueGames.ConstantRegime
