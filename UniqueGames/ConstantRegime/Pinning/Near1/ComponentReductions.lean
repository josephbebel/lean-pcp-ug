import UniqueGames.ConstantRegime.Pinning.Near1.MuMixComponents

import Mathlib.Tactic.Linarith

/-!
# ConstantRegime: near-1 eigenvalue reductions to components

This file composes:

* the lazy-walk eigenvalue identity `mu = lazy muMix`, and
* the `muMix` mixture decomposition bounds from `UniqueGames.ConstantRegime.Pinning.Near1.MuMixComponents`,

to package the bookkeeping lemma:

> if the lazy mixed walk `mu` has a near-`1` eigenvalue at `r`, then each component of `muMix`
> (`P`, each `C_j`, and `B`) has a near-`1` eigenvalue at `r`, with an explicit loss.

These bounds supply the component eigenvalue hypotheses used in local tail-forcing arguments.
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
local instance instAddCommGroupG1_ComponentRed : AddCommGroup G1 :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeG1_ComponentRed : Fintype G1 :=
  UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqG1_ComponentRed : DecidableEq G1 :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleG1_ComponentRed : Module F2 G1 :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

noncomputable abbrev muEigenvalueMix (r : G1) : ℝ :=
  eigenMix (n1 := n1) (tailDims := tailDims) (μ := mu (n1 := n1) (tailDims := tailDims)) r

theorem muEigenvalueMix_eq_half_one_add_muMixEigenvalueMix (r : G1) :
    muEigenvalueMix (n1 := n1) (tailDims := tailDims) r
      =
    ((1 : ℝ) / 2) *
      (1 + muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r) := by
  classical
  -- `mu` is definitionally the lazy version of `muMix`.
  dsimp [muEigenvalueMix, mu, muMixEigenvalueMix, eigenMix]
  exact @cayleyEigenvalue_lazy G1
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
      (BpairMix (n1 := n1) (tailDims := tailDims))
      (μ := muMix (n1 := n1) (tailDims := tailDims))
      r

theorem muMixEigenvalueMix_ge_of_muEigenvalueMix_ge {τ : ℝ} (r : G1)
    (h : muEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - 2 * τ := by
  have hEq := muEigenvalueMix_eq_half_one_add_muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r
  linarith [h, hEq]

theorem muPEigenvalueMix_ge_of_muEigenvalueMix_ge {τ : ℝ} (r : G1) (hd2 : 2 ≤ d)
    (h : muEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - dR * (2 * τ) := by
  have hmix : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - 2 * τ :=
    muMixEigenvalueMix_ge_of_muEigenvalueMix_ge (n1 := n1) (tailDims := tailDims) (r := r) h
  -- Apply the `muMix`→`P` component bound with `τ' = 2τ`.
  simpa [two_mul, mul_assoc, mul_left_comm, mul_comm] using
    (muPEigenvalueMix_ge_of_muMixEigenvalueMix_ge (n1 := n1) (tailDims := tailDims) (τ := 2 * τ) r hd2 hmix)

theorem muBEigenvalueMix_ge_of_muEigenvalueMix_ge {τ : ℝ} (r : G1) (hd2 : 2 ≤ d)
    (h : muEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - dR * (2 * τ) := by
  have hmix : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - 2 * τ :=
    muMixEigenvalueMix_ge_of_muEigenvalueMix_ge (n1 := n1) (tailDims := tailDims) (r := r) h
  simpa [two_mul, mul_assoc, mul_left_comm, mul_comm] using
    (muBEigenvalueMix_ge_of_muMixEigenvalueMix_ge (n1 := n1) (tailDims := tailDims) (τ := 2 * τ) r hd2 hmix)

theorem muCjEigenvalueMix_ge_of_muEigenvalueMix_ge {τ : ℝ} (r : G1) (k : ℕ)
    (hd3 : 3 ≤ d) (hk : k ∈ Finset.range (d - 2))
    (h : muEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r ≥ 1 - dR * (2 * τ) := by
  have hmix : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - 2 * τ :=
    muMixEigenvalueMix_ge_of_muEigenvalueMix_ge (n1 := n1) (tailDims := tailDims) (r := r) h
  simpa [two_mul, mul_assoc, mul_left_comm, mul_comm] using
    (muCjEigenvalueMix_ge_of_muMixEigenvalueMix_ge (n1 := n1) (tailDims := tailDims)
      (τ := 2 * τ) (r := r) (k := k) hd3 hk hmix)

end

end

end UniqueGames.ConstantRegime
