import UniqueGames.ConstantRegime.Pinning.RankOne.HeadNoVecDualDot
import UniqueGames.LinearAlgebraF2.SubmoduleCardTwo

/-!
# ConstantRegime: getting `Lambda y` membership from a small head-contraction range

This file derives dictator-subspace membership from a cardinality bound:

* if `Nat.card (LinearMap.range (contractHeadLinear r)) ≤ 2`,
  then `r ∈ Lambda y` for some `y`.

This is useful for turning “rank/cardinality” conclusions into dictator-subspace membership via
the `HeadRankOneNoVecDualDot` lemma.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "V1T" => Vec n1
local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)

/-!
## From small range to `Lambda y`

The theorem below has the following form:

```
theorem exists_mem_Lambda_of_card_range_contractHeadLinear_le_two (r : GT)
    (hcard : Nat.card (↥(LinearMap.range (contractHeadLinear r))) ≤ 2) :
    ∃ y : Tensor tailDims, r ∈ Lambda y
```

The proof uses explicit `@...` instance arguments to combine the cardinality-to-span lemma
with head-contraction and `Lambda` definitions that carry named local tensor instances.
The nonzero corollary chooses a nonzero tail generator when `r ≠ 0`.
-/

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupWT_HeadRankOneCard : AddCommGroup WT :=
  UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instModuleWT_HeadRankOneCard : Module F2 WT :=
  UniqueGames.instModuleTensor (dims := tailDims)
local instance instFintypeWT_HeadRankOneCard : Fintype WT :=
  UniqueGames.instFintypeTensor (dims := tailDims)

local instance instAddCommGroupGT_HeadRankOneCard : AddCommGroup GT :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instModuleGT_HeadRankOneCard : Module F2 GT :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local instance instAddCommGroupV1T_HeadRankOneCard : AddCommGroup V1T := by infer_instance
local instance instModuleV1T_HeadRankOneCard : Module F2 V1T := by infer_instance
local instance instFintypeV1T_HeadRankOneCard : Fintype V1T := by infer_instance

lemma mem_Lambda_zero_iff_eq_zero (r : GT) :
    r ∈ Lambda (n1 := n1) (tailDims := tailDims) (0 : WT) ↔ r = 0 := by
  classical
  constructor
  · intro hr
    rcases (LinearMap.mem_range.1 hr) with ⟨a, ha⟩
    have hzero : tensorHeadLinear (n1 := n1) (tailDims := tailDims) (0 : WT) a = 0 := by
      ext idx
      rcases idx with ⟨i, widx⟩
      change
        tensorHeadLinear (n1 := n1) (tailDims := tailDims) (0 : WT) a (i, widx) =
          (fun _ : Idx (n1 :: tailDims) => (0 : F2)) (i, widx)
      simp [tensorHeadLinear, tensorHead]
    -- `ha : tensorHeadLinear 0 a = r`.
    calc
      r = tensorHeadLinear (n1 := n1) (tailDims := tailDims) (0 : WT) a := by
          simpa using ha.symm
      _ = 0 := hzero
  · intro hr
    subst hr
    simp

theorem exists_mem_Lambda_of_card_range_contractHeadLinear_le_two (r : GT)
    (hcard : Nat.card (↥(LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r))) ≤ 2) :
    ∃ y : WT, r ∈ Lambda (n1 := n1) (tailDims := tailDims) y := by
  classical
  rcases
      (@range_le_span_of_card_range_le_two V1T
          instAddCommGroupV1T_HeadRankOneCard instModuleV1T_HeadRankOneCard
          WT
          instAddCommGroupWT_HeadRankOneCard instModuleWT_HeadRankOneCard instFintypeWT_HeadRankOneCard
          (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) hcard) with
    ⟨y, hy⟩
  refine ⟨y, ?_⟩
  exact
    noVecDual_mem_Lambda_of_range_contractHeadLinear_le_span
      (n1 := n1) (tailDims := tailDims) (r := r) (y := y) hy

theorem exists_mem_Lambda_of_card_range_contractHeadLinear_le_two_of_ne_zero (r : GT) (hr : r ≠ 0)
    (hcard : Nat.card (↥(LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r))) ≤ 2) :
    ∃ y : WT, y ≠ 0 ∧ r ∈ Lambda (n1 := n1) (tailDims := tailDims) y := by
  classical
  rcases
      (@range_le_span_of_card_range_le_two V1T
          instAddCommGroupV1T_HeadRankOneCard instModuleV1T_HeadRankOneCard
          WT
          instAddCommGroupWT_HeadRankOneCard instModuleWT_HeadRankOneCard instFintypeWT_HeadRankOneCard
          (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) hcard) with
    ⟨y, hy⟩
  have hrΛ : r ∈ Lambda (n1 := n1) (tailDims := tailDims) y :=
    noVecDual_mem_Lambda_of_range_contractHeadLinear_le_span
      (n1 := n1) (tailDims := tailDims) (r := r) (y := y) hy
  have hy0 : y ≠ 0 := by
    intro hy0
    have : r = 0 := (mem_Lambda_zero_iff_eq_zero (n1 := n1) (tailDims := tailDims) (r := r)).1 (by
      simpa [hy0] using hrΛ)
    exact hr this
  exact ⟨y, hy0, hrΛ⟩

end

end

end UniqueGames.ConstantRegime
