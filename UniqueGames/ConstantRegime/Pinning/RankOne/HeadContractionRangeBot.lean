import UniqueGames.ConstantRegime.Pinning.RankOne.HeadContraction

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: `contractHeadLinear` range in `⊥` forces the tensor to be `0`

This is a small linear-algebra utility: if the head contraction map

`contractHeadLinear r : Vec n1 →ₗ[F2] Tensor tailDims`

has trivial range, then `r = 0`.

Contraction against the explicit coordinate vector `headBotBasisVec i` recovers the tensor's
`i`-th coordinate slice.  Trivial range forces every such slice to vanish.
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
local instance instAddCommGroupWT_HeadBot : AddCommGroup WT :=
  UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instModuleWT_HeadBot : Module F2 WT :=
  UniqueGames.instModuleTensor (dims := tailDims)
local instance instDecidableEqWT_HeadBot : DecidableEq WT :=
  UniqueGames.instDecidableEqTensor (dims := tailDims)

local instance instAddCommGroupGT_HeadBot : AddCommGroup GT :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instModuleGT_HeadBot : Module F2 GT :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_HeadBot : DecidableEq GT :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))

local instance instAddCommGroupV1T_HeadBot : AddCommGroup V1T := by infer_instance
local instance instModuleV1T_HeadBot : Module F2 V1T := by infer_instance

def headBotBasisVec (i : Fin n1) : V1T :=
  fun j : Fin n1 => if j = i then (1 : F2) else 0

@[simp] lemma headBotBasisVec_apply (i j : Fin n1) :
    headBotBasisVec (n1 := n1) i j = if j = i then (1 : F2) else 0 := rfl

lemma contractHead_headBotBasisVec (i : Fin n1) (r : GT) :
    contractHead (n1 := n1) (tailDims := tailDims) (headBotBasisVec (n1 := n1) i) r
      =
    fun widx : Idx tailDims => r (i, widx) := by
  classical
  funext widx
  unfold contractHead headBotBasisVec
  -- Only the `j = i` term contributes.
  simp [Finset.sum_ite_eq', Finset.mem_univ]

theorem tensor_eq_zero_of_range_contractHeadLinear_le_bot (r : GT)
    (h : LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) ≤ ⊥) :
    r = 0 := by
  classical
  -- Each head slice is `0` since it lies in `⊥`.
  funext idx
  rcases idx with ⟨i, widx⟩
  have hmem :
      contractHeadLinear (n1 := n1) (tailDims := tailDims) r
        (headBotBasisVec (n1 := n1) i) ∈ (⊥ : Submodule F2 WT) :=
    h (LinearMap.mem_range_self _ (headBotBasisVec (n1 := n1) i))
  have hzero :
      contractHeadLinear (n1 := n1) (tailDims := tailDims) r
        (headBotBasisVec (n1 := n1) i) = 0 := by
    simpa using hmem
  -- Read off the `(i,widx)` coordinate.
  have :
      contractHead (n1 := n1) (tailDims := tailDims) (headBotBasisVec (n1 := n1) i) r
          widx = 0 := by
    -- `contractHeadLinear r (basisVec i) = 0` as a tail tensor.
    have := congrArg (fun t : WT => t widx) hzero
    simpa [contractHeadLinear_apply] using this
  -- Rewrite the contraction against `basisVec i` as the slice `r(i,·)`.
  change r (i, widx) = 0
  simpa [contractHead_headBotBasisVec (n1 := n1) (tailDims := tailDims) (i := i) (r := r)]
    using this

end

end

end UniqueGames.ConstantRegime
