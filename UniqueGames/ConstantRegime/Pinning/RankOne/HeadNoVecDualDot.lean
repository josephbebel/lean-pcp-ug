import UniqueGames.ConstantRegime.Pinning.RankOne.HeadContraction

import Mathlib.Algebra.Module.Submodule.Basic

/-!
# ConstantRegime: head rank-one characterization without `VecDualDot`

This file duplicates the key lemma from `ConstantRegime/HeadRankOne.lean` (membership in the
dictator-frequency subspace `Lambda y` from a 1-dimensional range condition on
`contractHeadLinear`) but avoids importing `UniqueGames.LinearAlgebraF2.VecDualDot`.

This is useful in parts of the near-`1` pinning chain that also import `HeadLiftEigen`, because
`VecDualDot` and `HeadLiftEigen` both define a constant named `dotLin`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "V1T" => Vec n1
local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupWT_HeadRankOneNo : AddCommGroup WT :=
  UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instModuleWT_HeadRankOneNo : Module F2 WT :=
  UniqueGames.instModuleTensor (dims := tailDims)
local instance instDecidableEqWT_HeadRankOneNo : DecidableEq WT :=
  UniqueGames.instDecidableEqTensor (dims := tailDims)

local instance instAddCommGroupGT_HeadRankOneNo : AddCommGroup GT :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instModuleGT_HeadRankOneNo : Module F2 GT :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_HeadRankOneNo : DecidableEq GT :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))

/-- Standard basis vector in `Vec n`. -/
noncomputable def headRankOneNoBasisVec {n : ℕ} (i : Fin n) : Vec n :=
  fun j : Fin n => if j = i then (1 : F2) else 0

@[simp] lemma headRankOneNoBasisVec_apply {n : ℕ} (i j : Fin n) :
    headRankOneNoBasisVec (n := n) i j = if j = i then (1 : F2) else 0 := rfl

lemma noVecDual_contractHead_basisVec (i : Fin n1) (r : GT) :
    contractHead (n1 := n1) (tailDims := tailDims) (headRankOneNoBasisVec (n := n1) i) r
      =
    fun widx : Idx tailDims => r (i, widx) := by
  classical
  funext widx
  unfold contractHead headRankOneNoBasisVec
  -- Only the `j = i` term contributes.
  simp [Finset.sum_ite_eq', Finset.mem_univ]

lemma noVecDual_contractHeadLinear_basisVec (i : Fin n1) (r : GT) :
    contractHeadLinear (n1 := n1) (tailDims := tailDims) r
        (headRankOneNoBasisVec (n := n1) i)
      =
    fun widx : Idx tailDims => r (i, widx) := by
  classical
  simp [contractHeadLinear_apply,
    noVecDual_contractHead_basisVec (n1 := n1) (tailDims := tailDims) (i := i)]

theorem noVecDual_mem_Lambda_of_range_contractHeadLinear_le_span (r : GT) (y : WT)
    (h : LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) ≤
      Submodule.span F2 ({y} : Set WT)) :
    r ∈ Lambda (n1 := n1) (tailDims := tailDims) y := by
  classical
  -- First show every head slice lies in `span {y}`.
  have hs :
      ∀ i : Fin n1,
        (fun widx : Idx tailDims => r (i, widx)) ∈ Submodule.span F2 ({y} : Set WT) := by
    intro i
    have :
        contractHeadLinear (n1 := n1) (tailDims := tailDims) r
            (headRankOneNoBasisVec (n := n1) i)
          ∈
        Submodule.span F2 ({y} : Set WT) := by
      exact h (LinearMap.mem_range_self _ _)
    simpa [
      noVecDual_contractHeadLinear_basisVec (n1 := n1) (tailDims := tailDims) (i := i)
        (r := r)] using this
  -- For each `i`, choose a coefficient `a0 i` with `a0 i • y = slice i`.
  have hcoeff :
      ∀ i : Fin n1, ∃ c : F2, c • y = fun widx : Idx tailDims => r (i, widx) := by
    intro i
    exact Submodule.mem_span_singleton.mp (hs i)
  let a0 : V1T := fun i : Fin n1 => Classical.choose (hcoeff i)
  have ha0 :
      ∀ i : Fin n1, (a0 i) • y = fun widx : Idx tailDims => r (i, widx) := by
    intro i
    exact Classical.choose_spec (hcoeff i)
  -- Now show `r = tensorHead a0 y` by ext on indices.
  refine ⟨a0, ?_⟩
  ext idx
  rcases idx with ⟨i, widx⟩
  have := congrArg (fun t : WT => t widx) (ha0 i)
  simpa [tensorHead, tensorHeadLinear, Pi.smul_apply, smul_eq_mul] using this

end

end

end UniqueGames.ConstantRegime
