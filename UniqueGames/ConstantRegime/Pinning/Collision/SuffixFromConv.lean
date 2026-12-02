import UniqueGames.ConstantRegime.Pinning.Collision.FromConv
import UniqueGames.Walk.DictatorSubspaces

/-!
# ConstantRegime: suffix collision from convolution

This file isolates the small, axioms-free algebraic step used in the `C_j` analysis:

If the suffix is sampled as a sum `t = t₁ + t₂` of two independent rank-one draws, then for a
prefix-dependent *additive* map `L`, the weighted probability `Pr[L(t)=0]` equals the collision
probability of the pushforward of the rank-one distribution along `L`.

The main lemma here is `wavg_suffixSum_indicator_eq_zero_eq_collisionProb`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section SuffixCollision

variable {n1 : ℕ} {tailDims : List ℕ} (j : ℕ)

local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)
local notation "V1T" => Vec n1

local notation "k" => j - 1
local notation "prefDims" => tailDims.take k
local notation "sufDims" => tailDims.drop k

local notation "Pref" => Tensor prefDims
local notation "Suf" => Tensor sufDims

-- Instances for the concrete tensor model.
local instance instAddCommGroupWT : AddCommGroup WT := UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instFintypeWT : Fintype WT := UniqueGames.instFintypeTensor (dims := tailDims)
local instance instDecidableEqWT : DecidableEq WT := UniqueGames.instDecidableEqTensor (dims := tailDims)
local instance instModuleWT : Module F2 WT := UniqueGames.instModuleTensor (dims := tailDims)

local instance instAddCommGroupGT : AddCommGroup GT := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeGT : Fintype GT := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT : DecidableEq GT := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleGT : Module F2 GT := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local instance instAddCommGroupV1T : AddCommGroup V1T := by infer_instance
local instance instFintypeV1T : Fintype V1T := by infer_instance
local instance instDecidableEqV1T : DecidableEq V1T := by infer_instance
local instance instModuleV1T : Module F2 V1T := by infer_instance

local instance instAddCommGroupPref : AddCommGroup Pref := UniqueGames.instAddCommGroupTensor (dims := prefDims)
local instance instFintypePref : Fintype Pref := UniqueGames.instFintypeTensor (dims := prefDims)
local instance instDecidableEqPref : DecidableEq Pref := UniqueGames.instDecidableEqTensor (dims := prefDims)
local instance instModulePref : Module F2 Pref := UniqueGames.instModuleTensor (dims := prefDims)

local instance instAddCommGroupSuf : AddCommGroup Suf := UniqueGames.instAddCommGroupTensor (dims := sufDims)
local instance instFintypeSuf : Fintype Suf := UniqueGames.instFintypeTensor (dims := sufDims)
local instance instDecidableEqSuf : DecidableEq Suf := UniqueGames.instDecidableEqTensor (dims := sufDims)
local instance instModuleSuf : Module F2 Suf := UniqueGames.instModuleTensor (dims := sufDims)

lemma castTensor_add {dims dims' : List ℕ} (h : dims = dims') (x y : Tensor dims) :
    castTensor h (x + y) = castTensor h x + castTensor h y := by
  cases h
  rfl

lemma tensorConcat_add_right (dims₁ dims₂ : List ℕ) (x : Tensor dims₁) (y₁ y₂ : Tensor dims₂) :
    tensorConcat dims₁ dims₂ x (y₁ + y₂) = tensorConcat dims₁ dims₂ x y₁ + tensorConcat dims₁ dims₂ x y₂ := by
  funext idx
  simp [tensorConcat, Pi.add_apply, mul_add]

lemma contract_add_left (y₁ y₂ : WT) (r : GT) :
    contract (n1 := n1) (tailDims := tailDims) (y₁ + y₂) r
      =
    contract (n1 := n1) (tailDims := tailDims) y₁ r +
      contract (n1 := n1) (tailDims := tailDims) y₂ r := by
  classical
  ext i
  simp [contract, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma pref_append_suf_eq_tail : prefDims ++ sufDims = tailDims := by
  simp [List.take_append_drop]

noncomputable def tailConcatOf (hcat : prefDims ++ sufDims = tailDims) : Pref → Suf → WT :=
  fun p t =>
    castTensor hcat
      (tensorConcat prefDims sufDims p t)

noncomputable def suffixContractOf (hcat : prefDims ++ sufDims = tailDims) (r : GT) (p : Pref) : Suf → V1T :=
  fun t =>
    contract (n1 := n1) (tailDims := tailDims)
      (tailConcatOf (tailDims := tailDims) (j := j) hcat p t) r

lemma suffixContractOf_add (hcat : prefDims ++ sufDims = tailDims) (r : GT) (p : Pref) (t₁ t₂ : Suf) :
    suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p (t₁ + t₂)
      =
    suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p t₁ +
      suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p t₂ := by
  classical
  unfold suffixContractOf tailConcatOf
  -- Reduce to additivity of `tensorConcat`/`castTensor` and linearity of `contract` in the tail argument.
  -- First rewrite the tail tensor.
  have htail :
      castTensor hcat (tensorConcat prefDims sufDims p (t₁ + t₂))
        =
      castTensor hcat (tensorConcat prefDims sufDims p t₁) +
        castTensor hcat (tensorConcat prefDims sufDims p t₂) := by
    -- Use additivity of `tensorConcat` in the second argument, then additivity of `castTensor`.
    rw [tensorConcat_add_right (dims₁ := prefDims) (dims₂ := sufDims) (x := p) (y₁ := t₁) (y₂ := t₂)]
    simpa using
      (castTensor_add (h := hcat)
        (x := tensorConcat prefDims sufDims p t₁)
        (y := tensorConcat prefDims sufDims p t₂))
  -- Now apply `contract_add_left`.
  rw [htail]
  simp [contract_add_left (n1 := n1) (tailDims := tailDims) (r := r)]

noncomputable def suffixSum : Suf → NNReal :=
  conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))

theorem wavg_suffixSum_indicator_eq_zero_eq_collisionProb_of (hcat : prefDims ++ sufDims = tailDims)
    (r : GT) (p : Pref) :
    wavg (μ := suffixSum (tailDims := tailDims) (j := j))
        (fun t : Suf =>
          if suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p t = 0 then (1 : ℝ) else 0)
      =
    collisionProb (μ :=
      pushforward (μ := distRankOne (dims := sufDims))
        (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p)) := by
  classical
  -- Apply the generic "conv ⇒ collision" identity with the additive map `suffixContract`.
  have hadd :
      ∀ t₁ t₂ : Suf,
        suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p (t₁ + t₂)
          =
        suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p t₁ +
          suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p t₂ := by
    intro t₁ t₂
    simpa using suffixContractOf_add (n1 := n1) (tailDims := tailDims) (j := j)
      (hcat := hcat) (r := r) (p := p) t₁ t₂
  -- `suffixSum` is definitional as `conv μ μ`.
  simpa [suffixSum] using
    (wavg_conv_indicator_eq_zero_eq_collisionProb_pushforward (G := Suf) (H := V1T)
      (μ := distRankOne (dims := sufDims))
      (f := suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j) hcat r p)
      (hadd := hadd))

theorem wavg_suffixSum_indicator_eq_zero_eq_collisionProb (r : GT) (p : Pref) :
    wavg (μ := suffixSum (tailDims := tailDims) (j := j))
        (fun t : Suf =>
          if suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
              (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p t = 0 then (1 : ℝ) else 0)
      =
    collisionProb (μ :=
      pushforward (μ := distRankOne (dims := sufDims))
        (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
          (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)) := by
  simpa using
    (wavg_suffixSum_indicator_eq_zero_eq_collisionProb_of (n1 := n1) (tailDims := tailDims) (j := j)
      (hcat := pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) (r := r) (p := p))

end SuffixCollision

end

end UniqueGames.ConstantRegime
