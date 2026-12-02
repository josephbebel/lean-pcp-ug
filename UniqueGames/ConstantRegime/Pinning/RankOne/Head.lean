import UniqueGames.ConstantRegime.Pinning.RankOne.HeadContraction
import UniqueGames.LinearAlgebraF2.VecDualDot

import Mathlib.Algebra.Module.Submodule.Basic

/-!
# ConstantRegime: rank-one head characterization via `contractHeadLinear`

This file provides small linear-algebra lemmas that recognize membership in a dictator-frequency
subspace `Lambda y` by checking that the head contraction map has image contained in the
1-dimensional submodule `span {y}`.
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
local instance instAddCommGroupWT_HeadRankOne : AddCommGroup WT :=
  UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instModuleWT_HeadRankOne : Module F2 WT :=
  UniqueGames.instModuleTensor (dims := tailDims)
local instance instDecidableEqWT_HeadRankOne : DecidableEq WT :=
  UniqueGames.instDecidableEqTensor (dims := tailDims)

local instance instAddCommGroupGT_HeadRankOne : AddCommGroup GT :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instModuleGT_HeadRankOne : Module F2 GT :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_HeadRankOne : DecidableEq GT :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))

lemma contractHead_basisVec (i : Fin n1) (r : GT) :
    contractHead (n1 := n1) (tailDims := tailDims) (basisVec (n := n1) i) r
      =
    fun widx : Idx tailDims => r (i, widx) := by
  classical
  funext widx
  unfold contractHead basisVec
  -- Only the `j = i` term contributes.
  simp [Finset.sum_ite_eq', Finset.mem_univ]

lemma contractHeadLinear_basisVec (i : Fin n1) (r : GT) :
    contractHeadLinear (n1 := n1) (tailDims := tailDims) r (basisVec (n := n1) i)
      =
    fun widx : Idx tailDims => r (i, widx) := by
  classical
  simp [contractHeadLinear_apply, contractHead_basisVec (n1 := n1) (tailDims := tailDims) (i := i)]

theorem mem_Lambda_of_range_contractHeadLinear_le_span (r : GT) (y : WT)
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
        contractHeadLinear (n1 := n1) (tailDims := tailDims) r (basisVec (n := n1) i)
          ∈
        Submodule.span F2 ({y} : Set WT) := by
      -- `f x` is always in the range, hence in the target submodule.
      exact h (LinearMap.mem_range_self _ _)
    -- Rewrite `f (basisVec i)` as the actual slice.
    simpa [contractHeadLinear_basisVec (n1 := n1) (tailDims := tailDims) (i := i) (r := r)] using this
  -- For each `i`, choose a coefficient `a0 i` with `a0 i • y = slice i`.
  have hcoeff :
      ∀ i : Fin n1, ∃ c : F2, c • y = fun widx : Idx tailDims => r (i, widx) := by
    intro i
    -- Membership in the singleton span.
    exact Submodule.mem_span_singleton.mp (hs i)
  classical
  let a0 : V1T := fun i : Fin n1 => Classical.choose (hcoeff i)
  have ha0 :
      ∀ i : Fin n1, (a0 i) • y = fun widx : Idx tailDims => r (i, widx) := by
    intro i
    exact Classical.choose_spec (hcoeff i)
  -- Now show `r = tensorHead a0 y` by ext on indices.
  refine ⟨a0, ?_⟩
  ext idx
  rcases idx with ⟨i, widx⟩
  -- Evaluate `ha0` at coordinate `widx`.
  have := congrArg (fun t : WT => t widx) (ha0 i)
  -- `tensorHead a0 y (i,widx) = a0 i * y widx`.
  simpa [tensorHead, tensorHeadLinear, Pi.smul_apply, smul_eq_mul] using this

end

end

end UniqueGames.ConstantRegime
