import UniqueGames.ConstantRegime.Pinning.RankOne.HeadLiftEigen
import UniqueGames.Walk.Mixed
import UniqueGames.Walk.CollisionBias

/-!
# ConstantRegime: prefix collision pinning

This module gives the contraction-vanishing identities for the `C_j` component
analysis in `ConstantRegime/constantregime.md`. For the head-lifted distributions
`muP`, `muCj`, and `muB`, the Cayley eigenvalue equals the weighted probability
that a contraction is zero.

These are algebraic identities. Turning the vanishing events into collision
or bias estimates on tails and prefixes is a separate obligation for the
tail-forcing argument.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section HeadLiftEndpoints

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)

theorem cayleyEigenvalueGT_muP_eq_wavg_indicator_contract_eq_zero (r : GT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muP (n1 := n1) (tailDims := tailDims)) r
      =
    wavg (μ := distRankOne (dims := tailDims)) (fun w : WT =>
      if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0) := by
  change cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
      (μ := liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims))) r
    =
      wavg (μ := distRankOne (dims := tailDims)) (fun w : WT =>
        if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0)
  exact cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero (n1 := n1) (tailDims := tailDims)
    (ν := distRankOne (dims := tailDims)) (r := r)

theorem cayleyEigenvalueGT_muCj_eq_wavg_indicator_contract_eq_zero (j : ℕ) (r : GT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
      =
    wavg (μ := tailDistC (tailDims := tailDims) j) (fun w : WT =>
      if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0) := by
  change cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
      (μ := liftHead (n1 := n1) (tailDims := tailDims) (tailDistC (tailDims := tailDims) j)) r
    =
      wavg (μ := tailDistC (tailDims := tailDims) j) (fun w : WT =>
        if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0)
  exact cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero (n1 := n1) (tailDims := tailDims)
    (ν := tailDistC (tailDims := tailDims) j) (r := r)

theorem cayleyEigenvalueGT_muB_eq_wavg_indicator_contract_eq_zero (r : GT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muB (n1 := n1) (tailDims := tailDims)) r
      =
    wavg (μ := tailDistB (tailDims := tailDims)) (fun w : WT =>
      if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0) := by
  change cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
      (μ := liftHead (n1 := n1) (tailDims := tailDims) (tailDistB (tailDims := tailDims))) r
    =
      wavg (μ := tailDistB (tailDims := tailDims)) (fun w : WT =>
        if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0)
  exact cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero (n1 := n1) (tailDims := tailDims)
    (ν := tailDistB (tailDims := tailDims)) (r := r)

end HeadLiftEndpoints

end

end UniqueGames.ConstantRegime
