import UniqueGames.ConstantRegime.Pinning.RankOne.MuPPureBias
import UniqueGames.ConstantRegime.Pinning.TailForcing.Half
import UniqueGames.Walk.WavgMarkov

import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# ConstantRegime: pinning the head-contraction range from a near-`1` `P` eigenvalue

This file packages the first forcing step in the near-`1` pinning pipeline:

If the `P` component eigenvalue is close to `1`, then (by `MuPEigenvaluePureBias`) the uniform
average over `a : V₁` of the tail pure-biases `pureBias (contractHead a r)` is close to `1`.

Assuming a tail-forcing hypothesis `TailForcingParams tailDims`, a Markov argument shows that
`contractHead a r` lands in the forcing submodule `T` for more than half of head vectors `a`.
Over `F₂`, this implies `range (contractHeadLinear r) ≤ T`.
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
local instance instAddCommGroupWT_MuPForce : AddCommGroup WT := UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instFintypeWT_MuPForce : Fintype WT := UniqueGames.instFintypeTensor (dims := tailDims)
local instance instDecidableEqWT_MuPForce : DecidableEq WT := UniqueGames.instDecidableEqTensor (dims := tailDims)
local instance instModuleWT_MuPForce : Module F2 WT := UniqueGames.instModuleTensor (dims := tailDims)

local instance instAddCommGroupGT_MuPForce : AddCommGroup GT := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeGT_MuPForce : Fintype GT := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_MuPForce : DecidableEq GT := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleGT_MuPForce : Module F2 GT := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local instance instAddCommGroupV1T_MuPForce : AddCommGroup V1T := by infer_instance
local instance instFintypeV1T_MuPForce : Fintype V1T := by infer_instance
local instance instDecidableEqV1T_MuPForce : DecidableEq V1T := by infer_instance
local instance instModuleV1T_MuPForce : Module F2 V1T := by infer_instance

lemma pureBias_le_one (s : WT) :
    pureBias tailDims s ≤ (1 : ℝ) := by
  classical
  have hdist : IsProbDist (G := WT) (distRankOne (dims := tailDims)) :=
    isProbDist_distRankOne (dims := tailDims)
  -- Provide tensor instances explicitly to avoid typeclass inference brittleness.
  simpa [pureBias] using
    (@cayleyEigenvalue_le_one WT
      (UniqueGames.instAddCommGroupTensor (dims := tailDims))
      (UniqueGames.instFintypeTensor (dims := tailDims))
      (UniqueGames.instModuleTensor (dims := tailDims))
      (B := tensorPairingDims tailDims)
      (μ := distRankOne (dims := tailDims))
      hdist s)

lemma wavg_unif_indicator_eq_card_subtype_div (P : V1T → Prop) [DecidablePred P] :
    wavg (μ := unif (A := V1T)) (fun a : V1T => if P a then (1 : ℝ) else 0)
      =
    (Fintype.card {a : V1T // P a} : ℝ) / (Fintype.card V1T : ℝ) := by
  classical
  unfold wavg unif
  have hcoeff :
      (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) = (1 : ℝ) / (Fintype.card V1T : ℝ) := by
    simp [one_div]
  -- Factor out the constant uniform weight.
  have hsum :
      (∑ a : V1T, (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) * (if P a then (1 : ℝ) else 0))
        =
      (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) *
        (∑ a : V1T, (if P a then (1 : ℝ) else 0)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Finset.mul_sum (s := (Finset.univ : Finset V1T))
        (f := fun a : V1T => (if P a then (1 : ℝ) else 0))
        (a := (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ))).symm
  -- Evaluate the indicator sum as a filtered cardinality.
  have hind_filter :
      (∑ a : V1T, (if P a then (1 : ℝ) else 0))
        =
      ((Finset.univ.filter P).card : ℝ) := by
    simp
  have hcard_subtype :
      ((Finset.univ.filter P).card : ℝ) = (Fintype.card {a : V1T // P a} : ℝ) := by
    -- `Fintype.card_subtype` gives the nat equality.
    have hnat :
        Fintype.card {a : V1T // P a} = (Finset.univ.filter P).card := by
      simpa using (Fintype.card_subtype (p := P) (α := V1T))
    exact_mod_cast hnat.symm
  calc
    (∑ a : V1T, (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) * (if P a then (1 : ℝ) else 0))
        =
      (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) *
        (∑ a : V1T, (if P a then (1 : ℝ) else 0)) := hsum
    _ =
      (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) *
        (Fintype.card {a : V1T // P a} : ℝ) := by
        -- rewrite the indicator sum into `card(filter P)` then into `card(subtype)`.
        simp [hind_filter, hcard_subtype]
    _ =
      ((1 : ℝ) / (Fintype.card V1T : ℝ)) * (Fintype.card {a : V1T // P a} : ℝ) := by
        simp
    _ = (Fintype.card {a : V1T // P a} : ℝ) / (Fintype.card V1T : ℝ) := by
        simp [div_eq_mul_inv, mul_comm]

lemma card_lt_two_mul_card_of_wavg_unif_indicator_gt_half
    (P : V1T → Prop) [DecidablePred P]
    (h :
      (1 : ℝ) / 2 <
        wavg (μ := unif (A := V1T)) (fun a : V1T => if P a then (1 : ℝ) else 0)) :
    Nat.card V1T < 2 * Nat.card {a : V1T // P a} := by
  classical
  have hEq := wavg_unif_indicator_eq_card_subtype_div (n1 := n1) (P := P)
  -- Rewrite the inequality in terms of cardinals.
  have h' :
      (1 : ℝ) / 2 <
        (Fintype.card {a : V1T // P a} : ℝ) / (Fintype.card V1T : ℝ) := by
    simpa [hEq] using h
  have hcard0 : (0 : ℝ) < (Fintype.card V1T : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := V1T))
  -- Clear denominators.
  have hmul :
      ((1 : ℝ) / 2) * (Fintype.card V1T : ℝ) < (Fintype.card {a : V1T // P a} : ℝ) := by
    -- `x < y / z` with `0 < z` implies `x * z < y`.
    -- (`simp` only for commutativity/associativity normalization.)
    simpa [mul_assoc, mul_left_comm, mul_comm] using (lt_div_iff₀ hcard0).1 h'
  -- Simplify using `nlinarith` (no division remaining).
  have hmul2 :
      (Fintype.card V1T : ℝ) < (2 : ℝ) * (Fintype.card {a : V1T // P a} : ℝ) := by
    nlinarith [hmul]
  -- Cast back to naturals, rewriting `Nat.card` as `Fintype.card`.
  have hmul2' :
      (Nat.card V1T : ℝ) < (2 : ℝ) * (Nat.card {a : V1T // P a} : ℝ) := by
    simpa [Nat.card_eq_fintype_card] using hmul2
  exact_mod_cast hmul2'

theorem range_contractHeadLinear_le_of_muP_eigen_ge
    (params : TailForcingParams tailDims)
    {η : ℝ} (hη : η < params.ε0 / 2)
    (r : GT)
    (hP :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muP (n1 := n1) (tailDims := tailDims)) r
        ≥ 1 - η) :
    LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) ≤ params.T := by
  classical
  -- Rewrite the eigenvalue as an average of tail `pureBias`.
  have hEq :=
    cayleyEigenvalueGT_muP_eq_wavg_unif_pureBias_contractHead (n1 := n1) (tailDims := tailDims) r
  have havg :
      wavg (μ := unif (A := V1T)) (fun a : V1T =>
          pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r))
        ≥ 1 - η := by
    simpa [hEq] using hP
  -- Markov bound: the set where `pureBias ≤ 1 - ε0` has small mass.
  have hprob : IsProbDist (G := V1T) (unif (A := V1T)) :=
    isProbDist_unif (A := V1T)
  have hf_le_one :
      ∀ a : V1T,
        pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 := by
    intro a
    exact pureBias_le_one (tailDims := tailDims)
      (s := contractHead (n1 := n1) (tailDims := tailDims) a r)
  have hbad_le :
      wavg (μ := unif (A := V1T)) (fun a : V1T =>
          if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
          then (1 : ℝ) else 0)
        ≤ η / params.ε0 := by
    exact
      wavg_indicator_le_div_of_wavg_ge (μ := unif (A := V1T)) hprob
        (f := fun a : V1T =>
          pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r))
        (hf_le_one := hf_le_one)
        (η := η) (δ := params.ε0) params.hε0 havg
  -- Hence the "good bias" set has mass > 1/2.
  have hη' : η / params.ε0 < (1 : ℝ) / 2 := by
    have hεpos : 0 < params.ε0 := params.hε0
    have : η / params.ε0 < (params.ε0 / 2) / params.ε0 :=
      div_lt_div_of_pos_right hη hεpos
    have hright : (params.ε0 / 2) / params.ε0 = (1 : ℝ) / 2 := by
      have hεne : (params.ε0 : ℝ) ≠ 0 := ne_of_gt hεpos
      simp [div_eq_mul_inv, hεne, mul_comm]
    simpa [hright] using this
  have hgood_gt_half :
      (1 : ℝ) / 2 <
        wavg (μ := unif (A := V1T)) (fun a : V1T =>
          if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
          then (0 : ℝ) else 1) := by
    -- Good mass is `1 - bad mass`.
    have hgood_eq :
        wavg (μ := unif (A := V1T)) (fun a : V1T =>
            if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
            then (0 : ℝ) else 1)
          =
        (1 : ℝ) -
          wavg (μ := unif (A := V1T)) (fun a : V1T =>
              if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
              then (1 : ℝ) else 0) := by
      have hind :
          (fun a : V1T =>
              if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
              then (0 : ℝ) else 1)
            =
          fun a : V1T =>
            (1 : ℝ) -
              (if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
              then (1 : ℝ) else 0) := by
        funext a
        by_cases ha :
            pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0 <;>
          simp [ha]
      simpa [hind] using
        (wavg_one_sub_eq_one_sub_wavg (μ := unif (A := V1T)) hprob
          (fun a : V1T =>
            if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
            then (1 : ℝ) else 0))
    have hhalf : (1 : ℝ) / 2 < (1 : ℝ) - (η / params.ε0) := by linarith [hη']
    have hgood_ge :
        (1 : ℝ) - (η / params.ε0) ≤
          wavg (μ := unif (A := V1T)) (fun a : V1T =>
            if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
            then (0 : ℝ) else 1) := by
      have : (1 : ℝ) - (η / params.ε0) ≤ (1 : ℝ) -
          wavg (μ := unif (A := V1T)) (fun a : V1T =>
            if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
            then (1 : ℝ) else 0) := by
        exact sub_le_sub_left hbad_le _
      simpa [hgood_eq] using this
    exact lt_of_lt_of_le hhalf hgood_ge

  -- Transfer the `> 1/2` bound from "good bias" to "membership in `T`" using forcing.
  let Pmem : V1T → Prop :=
    fun a : V1T =>
      contractHead (n1 := n1) (tailDims := tailDims) a r ∈ params.T
  have hmem_ge :
      wavg (μ := unif (A := V1T)) (fun a : V1T => if Pmem a then (1 : ℝ) else 0)
        ≥
      wavg (μ := unif (A := V1T)) (fun a : V1T =>
        if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
        then (0 : ℝ) else 1) := by
    -- Pointwise domination: if `pureBias > 1 - ε0`, then `contractHead a r ∈ T`.
    have hpoint : ∀ a : V1T,
        (if pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
          then (0 : ℝ) else 1)
          ≤
        (if Pmem a then (1 : ℝ) else 0) := by
      intro a
      by_cases hbad :
          pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≤ 1 - params.ε0
      · have hnonneg : 0 ≤ (if Pmem a then (1 : ℝ) else 0) := by
          by_cases haT : Pmem a <;> simp [haT]
        simpa [hbad] using hnonneg
      · have hgood : pureBias tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) ≥ 1 - params.ε0 := by
          linarith
        have haT : Pmem a := params.mem_of_high_bias _ hgood
        simp [hbad, haT]
    -- Sum the pointwise inequality with nonnegative weights.
    unfold wavg
    refine Finset.sum_le_sum ?_
    intro a _ha
    have hμa : 0 ≤ (unif (A := V1T) a : ℝ) := NNReal.coe_nonneg _
    exact mul_le_mul_of_nonneg_left (hpoint a) hμa

  have hmem_gt_half :
      (1 : ℝ) / 2 <
        wavg (μ := unif (A := V1T)) (fun a : V1T => if Pmem a then (1 : ℝ) else 0) := by
    exact lt_of_lt_of_le hgood_gt_half hmem_ge

  -- Convert `> 1/2` mass into a cardinality inequality for the preimage subtype.
  have hcard :
      Nat.card V1T < 2 * Nat.card
        (@preimageSubmodule V1T (Tensor tailDims)
          (instAddCommGroupV1T_MuPForce) (instModuleV1T_MuPForce)
          (UniqueGames.instAddCommGroupTensor (dims := tailDims)) (UniqueGames.instModuleTensor (dims := tailDims))
          (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) params.T) := by
    classical
    -- The subtype `preimageSubmodule` is definitional to `{a // Pmem a}`.
    have hpre :
        Nat.card
            (@preimageSubmodule V1T (Tensor tailDims)
              (instAddCommGroupV1T_MuPForce) (instModuleV1T_MuPForce)
              (UniqueGames.instAddCommGroupTensor (dims := tailDims)) (UniqueGames.instModuleTensor (dims := tailDims))
              (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) params.T)
          =
        Nat.card {a : V1T // Pmem a} := by
      -- Both are definitional, but `simp` is the simplest proof.
      rfl
    have hcard' :
        Nat.card V1T < 2 * Nat.card {a : V1T // Pmem a} :=
      card_lt_two_mul_card_of_wavg_unif_indicator_gt_half (n1 := n1) (P := Pmem) hmem_gt_half
    simpa [hpre] using hcard'

  -- Conclude `range ≤ T` by the `> half implies all` lemma.
  exact
    (@range_le_of_card_lt_two_mul_card_preimageSubmodule V1T (Tensor tailDims)
      (instAddCommGroupV1T_MuPForce) (instFintypeV1T_MuPForce) (instModuleV1T_MuPForce)
      (UniqueGames.instAddCommGroupTensor (dims := tailDims)) (UniqueGames.instModuleTensor (dims := tailDims))
      (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) params.T hcard)

end

end

end UniqueGames.ConstantRegime
