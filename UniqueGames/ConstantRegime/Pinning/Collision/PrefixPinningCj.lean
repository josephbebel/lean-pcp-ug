import UniqueGames.ConstantRegime.Pinning.Collision.PrefixPinning
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadLiftEigen
import UniqueGames.ConstantRegime.Pinning.Collision.SuffixFromConv

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: the `C_j` collision formula (prefix/suffix decomposition)

This file packages the key algebraic step for the `C_j` components:

* start from the head-lift eigenvalue endpoint
  `λ_{μ_Cj}(r) = 𝔼_{w ∼ tailDistC j}[1_{contract w r = 0}]`,
* unfold `tailDistC` into a product distribution on `(prefix, suffixSum)`,
* rewrite the inner expectation over `suffixSum = t₁ + t₂` as a collision probability of a
  pushforward distribution (using `SuffixCollisionFromConv`).

The result is an explicit formula

`λ_{μ_Cj}(r) = 𝔼_{prefix}[ collisionProb (pushforward distRankOne (suffixContract prefix)) ]`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section WavgProd

variable {A B : Type*} [Fintype A] [Fintype B]

lemma wavg_congr (μ : A → NNReal) {f g : A → ℝ} (hfg : ∀ a : A, f a = g a) :
    wavg (μ := μ) f = wavg (μ := μ) g := by
  classical
  unfold wavg
  refine Finset.sum_congr rfl ?_
  intro a _ha
  simp [hfg a]

lemma prefixCollisionCj_wavg_prodDist_eq_wavg_wavg
    (μ : A → NNReal) (ν : B → NNReal) (g : A × B → ℝ) :
    wavg (μ := prodDist (μ := μ) (ν := ν)) g
      =
    wavg (μ := μ) (fun a : A => wavg (μ := ν) (fun b : B => g (a, b))) := by
  classical
  unfold wavg prodDist
  calc
    (∑ x : A × B, ((μ x.1 * ν x.2 : NNReal) : ℝ) * g x)
        =
      ∑ a : A, ∑ b : B, (μ a : ℝ) * ((ν b : ℝ) * g (a, b)) := by
        simp only [NNReal.coe_mul, mul_comm, Fintype.sum_prod_type, mul_assoc]
    _ =
      ∑ a : A, (μ a : ℝ) * ∑ b : B, (ν b : ℝ) * g (a, b) := by
        refine Finset.sum_congr rfl ?_
        intro a
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Finset.mul_sum (s := (Finset.univ : Finset B))
            (f := fun b : B => (ν b : ℝ) * g (a, b)) (a := (μ a : ℝ))).symm

end WavgProd

section PushforwardCongr

variable {A B : Type*} [Fintype A] [DecidableEq B]
variable (μ : A → NNReal)

lemma pushforward_congr (f g : A → B) (hfg : ∀ a : A, f a = g a) :
    pushforward (μ := μ) f = pushforward (μ := μ) g := by
  classical
  funext b
  unfold pushforward
  refine Finset.sum_congr rfl ?_
  intro a _ha
  simp [hfg a]

end PushforwardCongr

section CastTensorEq

lemma castTensor_eq_castTensor {dims dims' : List ℕ} (h₁ h₂ : dims = dims') (x : Tensor dims) :
    castTensor h₁ x = castTensor h₂ x := by
  cases h₁
  cases h₂
  rfl

end CastTensorEq

section MuCjCollision

variable {n1 : ℕ} {tailDims : List ℕ} (j : ℕ)

local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)
local notation "V1T" => Vec n1

local notation "k" => j - 1
local notation "prefDims" => tailDims.take k
local notation "sufDims" => tailDims.drop k

local notation "Pref" => Tensor prefDims
local notation "Suf" => Tensor sufDims

-- Instances for the concrete tensor model (named to avoid global-name clashes across modules).
local instance instAddCommGroupWT_CjCollision : AddCommGroup WT := UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instFintypeWT_CjCollision : Fintype WT := UniqueGames.instFintypeTensor (dims := tailDims)
local instance instDecidableEqWT_CjCollision : DecidableEq WT := UniqueGames.instDecidableEqTensor (dims := tailDims)
local instance instModuleWT_CjCollision : Module F2 WT := UniqueGames.instModuleTensor (dims := tailDims)

local instance instAddCommGroupGT_CjCollision : AddCommGroup GT := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeGT_CjCollision : Fintype GT := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_CjCollision : DecidableEq GT := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleGT_CjCollision : Module F2 GT := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local instance instAddCommGroupV1T_CjCollision : AddCommGroup V1T := by infer_instance
local instance instFintypeV1T_CjCollision : Fintype V1T := by infer_instance
local instance instDecidableEqV1T_CjCollision : DecidableEq V1T := by infer_instance
local instance instModuleV1T_CjCollision : Module F2 V1T := by infer_instance

local instance instAddCommGroupPref_CjCollision : AddCommGroup Pref := UniqueGames.instAddCommGroupTensor (dims := prefDims)
local instance instFintypePref_CjCollision : Fintype Pref := UniqueGames.instFintypeTensor (dims := prefDims)
local instance instDecidableEqPref_CjCollision : DecidableEq Pref := UniqueGames.instDecidableEqTensor (dims := prefDims)
local instance instModulePref_CjCollision : Module F2 Pref := UniqueGames.instModuleTensor (dims := prefDims)

local instance instAddCommGroupSuf_CjCollision : AddCommGroup Suf := UniqueGames.instAddCommGroupTensor (dims := sufDims)
local instance instFintypeSuf_CjCollision : Fintype Suf := UniqueGames.instFintypeTensor (dims := sufDims)
local instance instDecidableEqSuf_CjCollision : DecidableEq Suf := UniqueGames.instDecidableEqTensor (dims := sufDims)
local instance instModuleSuf_CjCollision : Module F2 Suf := UniqueGames.instModuleTensor (dims := sufDims)

noncomputable def tailMap (hcat : prefDims ++ sufDims = tailDims) : Pref × Suf → WT :=
  fun ps => tailConcatOf (tailDims := tailDims) (j := j) hcat ps.1 ps.2

lemma tailDistC_eq_pushforward_tailMap (hcat : prefDims ++ sufDims = tailDims) :
    tailDistC (tailDims := tailDims) j
      =
    pushforward
      (μ := prodDist (μ := distRankOne (dims := prefDims))
            (ν := suffixSum (tailDims := tailDims) (j := j)))
      (tailMap (tailDims := tailDims) (j := j) hcat) := by
  classical
  -- Unfold `tailDistC`; the only mismatch is the proof used in `castTensor`.
  -- We eliminate that mismatch using proof-irrelevance (`castTensor_eq_castTensor`).
  let μ0 : Pref × Suf → NNReal :=
    prodDist (μ := distRankOne (dims := prefDims)) (ν := suffixSum (tailDims := tailDims) (j := j))
  have htail :
      tailDistC (tailDims := tailDims) j
        =
      pushforward (μ := μ0) (fun ps : Pref × Suf =>
        castTensor (by simp [List.take_append_drop])
          (tensorConcat prefDims sufDims ps.1 ps.2)) := by
    -- This is a definitional unfolding of `tailDistC`.
    -- After unfolding, the only mismatch is the proof used in `castTensor`.
    simp [tailDistC, μ0, suffixSum]
  have hmap :
      pushforward (μ := μ0) (fun ps : Pref × Suf =>
        castTensor (by simp [List.take_append_drop])
          (tensorConcat prefDims sufDims ps.1 ps.2))
        =
      pushforward (μ := μ0) (tailMap (tailDims := tailDims) (j := j) hcat) := by
    -- Change the pushforward map pointwise; the measure `μ0` is the same on both sides.
    refine pushforward_congr (μ := μ0)
      (f := fun ps : Pref × Suf =>
        castTensor (by simp [List.take_append_drop])
          (tensorConcat prefDims sufDims ps.1 ps.2))
      (g := tailMap (tailDims := tailDims) (j := j) hcat) ?_
    intro ps
    -- `tailMap` is `castTensor hcat (tensorConcat ...)` packaged via `tailConcatOf`.
    simp only [tailMap, tailConcatOf]
  -- Combine.
  simpa [μ0] using htail.trans hmap

/-! ### Main packaging: eigenvalue as prefix-average of collision probabilities -/

theorem cayleyEigenvalueGT_muCj_eq_wavg_prefix_collision (r : GT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
      =
    wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
      collisionProb (μ :=
        pushforward (μ := distRankOne (dims := sufDims))
          (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
            (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p))) := by
  classical
  -- Step 1: head-lift endpoint.
  have h0 :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        =
      wavg (μ := tailDistC (tailDims := tailDims) j) (fun w : WT =>
        if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0) := by
    exact
      cayleyEigenvalueGT_muCj_eq_wavg_indicator_contract_eq_zero
        (n1 := n1) (tailDims := tailDims) (j := j) (r := r)
  -- Step 2: rewrite `tailDistC` using an explicit `hcat`.
  let hcat : prefDims ++ sufDims = tailDims :=
    pref_append_suf_eq_tail (tailDims := tailDims) (j := j)
  have htail :
      tailDistC (tailDims := tailDims) j
        =
      pushforward
        (μ := prodDist (μ := distRankOne (dims := prefDims))
              (ν := suffixSum (tailDims := tailDims) (j := j)))
        (tailMap (tailDims := tailDims) (j := j) hcat) := by
    simpa [hcat] using tailDistC_eq_pushforward_tailMap (tailDims := tailDims) (j := j) hcat
  rw [h0, htail]
  -- Step 3: pushforward `wavg`.
  have hpush :=
    wavg_pushforward
      (μ := prodDist (μ := distRankOne (dims := prefDims))
            (ν := suffixSum (tailDims := tailDims) (j := j)))
      (f := tailMap (tailDims := tailDims) (j := j) hcat)
      (g := fun w : WT => if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0)
  -- Rewrite using `hpush` and split the product average.
  -- (We unfold `wavg` in the intermediate step to avoid `simp` trying to normalize the whole expression.)
  have hsplit :
      wavg
          (μ :=
            prodDist (μ := distRankOne (dims := prefDims))
              (ν := suffixSum (tailDims := tailDims) (j := j)))
          (fun ps : Pref × Suf =>
            if contract (n1 := n1) (tailDims := tailDims)
                  (tailMap (tailDims := tailDims) (j := j) hcat ps) r = 0 then (1 : ℝ) else 0)
        =
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
        wavg (μ := suffixSum (tailDims := tailDims) (j := j)) (fun t : Suf =>
          if contract (n1 := n1) (tailDims := tailDims)
                (tailMap (tailDims := tailDims) (j := j) hcat (p, t)) r = 0 then (1 : ℝ) else 0)) := by
    -- This is just iterated expectation for `prodDist`.
    simpa [tailMap] using
      (prefixCollisionCj_wavg_prodDist_eq_wavg_wavg
        (μ := distRankOne (dims := prefDims))
        (ν := suffixSum (tailDims := tailDims) (j := j))
        (g := fun ps : Pref × Suf =>
          if contract (n1 := n1) (tailDims := tailDims)
                (tailMap (tailDims := tailDims) (j := j) hcat ps) r = 0 then (1 : ℝ) else 0))
  -- Put together `hpush` and `hsplit`.
  rw [hpush, hsplit]
  -- Step 4: rewrite the inner suffix expectation as a collision probability, pointwise in `p`.
  refine wavg_congr (μ := distRankOne (dims := prefDims)) ?_
  intro p
  have hcoll :
      wavg (μ := suffixSum (tailDims := tailDims) (j := j)) (fun t : Suf =>
            if suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p t = 0 then (1 : ℝ) else 0)
        =
      collisionProb (μ :=
        pushforward (μ := distRankOne (dims := sufDims))
          (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p)) := by
    simpa using
      (wavg_suffixSum_indicator_eq_zero_eq_collisionProb_of
        (n1 := n1) (tailDims := tailDims) (j := j) (hcat := hcat) (r := r) (p := p))
  -- Convert the `contract (tailMap ...)` form into `suffixContractOf`, then apply `hcoll`.
  calc
    wavg (μ := suffixSum (tailDims := tailDims) (j := j)) (fun t : Suf =>
          if contract (n1 := n1) (tailDims := tailDims)
                (tailMap (tailDims := tailDims) (j := j) hcat (p, t)) r = 0 then (1 : ℝ) else 0)
        =
      wavg (μ := suffixSum (tailDims := tailDims) (j := j)) (fun t : Suf =>
            if suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p t = 0 then (1 : ℝ) else 0) := by
      simp [tailMap, suffixContractOf]
      rfl
    _ = _ := hcoll

end MuCjCollision

end

end UniqueGames.ConstantRegime
