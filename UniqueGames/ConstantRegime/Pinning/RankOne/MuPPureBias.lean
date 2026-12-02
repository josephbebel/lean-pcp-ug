import UniqueGames.ConstantRegime.Pinning.RankOne.HeadLiftEigen
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadContraction

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: the `P` component eigenvalue as an average of tail pure-biases

For `muP` (head-lift of `distRankOne` on the tail), we can rewrite the Cayley eigenvalue at
`r : V1 ⊗ W` as an average over head vectors `a : V1` of the tail pure-bias at the contracted
frequency `contractHead a r`.

This is the clean bridge from a near-`1` eigenvalue for the `P` component to the tail-forcing
interface (`pureBias`).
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
local instance instAddCommGroupWT_MuP : AddCommGroup WT :=
  UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instModuleWT_MuP : Module F2 WT :=
  UniqueGames.instModuleTensor (dims := tailDims)
local instance instFintypeWT_MuP : Fintype WT :=
  UniqueGames.instFintypeTensor (dims := tailDims)
local instance instDecidableEqWT_MuP : DecidableEq WT :=
  UniqueGames.instDecidableEqTensor (dims := tailDims)

local instance instAddCommGroupGT_MuP : AddCommGroup GT :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instModuleGT_MuP : Module F2 GT :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))
local instance instFintypeGT_MuP : Fintype GT :=
  UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_MuP : DecidableEq GT :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))

local instance instAddCommGroupV1T_MuP : AddCommGroup V1T := by infer_instance
local instance instFintypeV1T_MuP : Fintype V1T := by infer_instance
local instance instDecidableEqV1T_MuP : DecidableEq V1T := by infer_instance
local instance instModuleV1T_MuP : Module F2 V1T := by infer_instance

lemma wavg_wavg_comm (μ : WT → NNReal) (ν : V1T → NNReal) (f : WT → V1T → ℝ) :
    wavg (μ := μ) (fun w : WT => wavg (μ := ν) (fun a : V1T => f w a))
      =
    wavg (μ := ν) (fun a : V1T => wavg (μ := μ) (fun w : WT => f w a)) := by
  classical
  unfold wavg
  -- Both sides are double sums; swap the order.
  -- We keep the weights on the outside so this is a simple `sum_comm`.
  calc
    (∑ w : WT, (μ w : ℝ) * ∑ a : V1T, (ν a : ℝ) * f w a)
        =
      ∑ w : WT, ∑ a : V1T, (μ w : ℝ) * ((ν a : ℝ) * f w a) := by
        refine Finset.sum_congr rfl ?_
        intro w _hw
        -- distribute the outer `μ w` across the inner sum
        calc
          (μ w : ℝ) * ∑ a : V1T, (ν a : ℝ) * f w a
              =
            ∑ a : V1T, (μ w : ℝ) * ((ν a : ℝ) * f w a) := by
              simpa [mul_assoc] using
                (Finset.mul_sum (s := (Finset.univ : Finset V1T))
                  (f := fun a : V1T => (ν a : ℝ) * f w a) (a := (μ w : ℝ)))
          _ = ∑ a : V1T, (μ w : ℝ) * ((ν a : ℝ) * f w a) := rfl
    _ =
      ∑ a : V1T, ∑ w : WT, (μ w : ℝ) * ((ν a : ℝ) * f w a) := by
        simpa using
          (Finset.sum_comm (s := (Finset.univ : Finset WT)) (t := (Finset.univ : Finset V1T))
            (f := fun w a => (μ w : ℝ) * ((ν a : ℝ) * f w a)))
    _ =
      ∑ a : V1T, (ν a : ℝ) * ∑ w : WT, (μ w : ℝ) * f w a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        -- factor out `ν a` from the inner `w`-sum
        have hfactor :
            (∑ w : WT, (μ w : ℝ) * ((ν a : ℝ) * f w a))
              =
            (ν a : ℝ) * ∑ w : WT, (μ w : ℝ) * f w a := by
          -- rewrite pointwise, then use `mul_sum`
          calc
            (∑ w : WT, (μ w : ℝ) * ((ν a : ℝ) * f w a))
                =
              ∑ w : WT, (ν a : ℝ) * ((μ w : ℝ) * f w a) := by
                refine Finset.sum_congr rfl ?_
                intro w _hw
                simp [mul_assoc, mul_left_comm, mul_comm]
            _ =
              (ν a : ℝ) * ∑ w : WT, (μ w : ℝ) * f w a := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset WT))
                    (f := fun w : WT => (μ w : ℝ) * f w a) (a := (ν a : ℝ))).symm
        exact hfactor
    _ = (∑ a : V1T, (ν a : ℝ) * (∑ w : WT, (μ w : ℝ) * f w a)) := rfl

theorem cayleyEigenvalueGT_muP_eq_wavg_unif_pureBias_contractHead (r : GT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muP (n1 := n1) (tailDims := tailDims)) r
      =
    wavg (μ := unif (A := V1T)) (fun a : V1T =>
      pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r)) := by
  classical
  -- Start from the head-lift eigenvalue formula.
  have hP :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muP (n1 := n1) (tailDims := tailDims)) r
        =
      wavg (μ := distRankOne (dims := tailDims)) (fun w : WT =>
        if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0) := by
    simpa [muP] using
      (cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero
        (n1 := n1) (tailDims := tailDims) (ν := distRankOne (dims := tailDims)) (r := r))
  -- Rewrite the indicator as a uniform `V1`-average of a character.
  have hind : ∀ w : WT,
      (if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0)
        =
      wavg (μ := unif (A := V1T)) (fun a : V1T =>
        signF2 (dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r))) := by
    intro w
    -- Use `wavg_unif_signF2_dot` with `s := contract w r`.
    simpa using
      (wavg_unif_signF2_dot (n1 := n1)
        (s := contract (n1 := n1) (tailDims := tailDims) w r)).symm
  -- Swap the `w` and `a` averages.
  rw [hP]
  -- Replace the integrand pointwise using `hind`.
  have :
      wavg (μ := distRankOne (dims := tailDims)) (fun w : WT =>
          if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0)
        =
      wavg (μ := distRankOne (dims := tailDims)) (fun w : WT =>
        wavg (μ := unif (A := V1T)) (fun a : V1T =>
          signF2 (dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r)))) := by
    refine congrArg (fun t => wavg (μ := distRankOne (dims := tailDims)) t) ?_
    funext w
    simp [hind w]
  rw [this]
  -- Commute the iterated sums.
  rw [wavg_wavg_comm (n1 := n1) (tailDims := tailDims)
    (μ := distRankOne (dims := tailDims)) (ν := unif (A := V1T))
    (f := fun w a =>
      signF2 (dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r)))]
  -- After swapping, identify the inner `wavg` as the tail `pureBias`.
  -- This uses the dot-commutation lemma from `HeadContraction`.
  -- Note: `chi` is `signF2` of the pairing.
  have hinner : ∀ a : V1T,
      wavg (μ := distRankOne (dims := tailDims)) (fun w : WT =>
          signF2 (dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r)))
        =
      pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) := by
    intro a
    -- Unfold `pureBias` and rewrite its character as `signF2` of `tensorPairingDims`.
    unfold pureBias cayleyEigenvalue
    -- Replace `chi` by `signF2` and use the dot commutation lemma.
    unfold wavg
    refine Finset.sum_congr rfl ?_
    intro w _hw
    -- One summand at `w`.
    have hdot :
        dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r)
          =
        tensorPairingDims tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) w :=
      dot_contract_eq_tensorPairing_contractHead (n1 := n1) (tailDims := tailDims) (a := a) (w := w) (r := r)
    -- `chi` for `tensorPairingDims` is `signF2` of the pairing.
    simp [chi, hdot, signF2]
  -- Replace the inner `wavg` using `hinner`.
  refine congrArg (fun g => wavg (μ := unif (A := V1T)) g) ?_
  funext a
  exact hinner a

end

end

end UniqueGames.ConstantRegime
