import UniqueGames.ConstantRegime.Pinning.Collision.PrefixPinning
import UniqueGames.ConstantRegime.Pinning.Collision.FromConv

/-!
# ConstantRegime: rewriting the `C_j` endpoint into collision probabilities

This file uses the endpoint identity from
`UniqueGames.ConstantRegime.Pinning.Collision.PrefixPinning`.

Starting from the head-lift endpoint

`λ_{μ_Cj}(r) = 𝔼_{w ∼ tailDistC j}[ 1_{contract w r = 0} ]`,

we rewrite the inner expectation over the `suffixSum = t₁ + t₂` sampling into a collision
probability for the pushforward of `distRankOne` along a prefix-dependent contraction map.

This is the exact algebraic bridge needed to connect near-`1` eigenvalues to tail forcing.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section WavgProd

variable {A B : Type*} [Fintype A] [Fintype B]

lemma prefixCollisionFromConv_wavg_prodDist_eq_wavg_wavg
    (μ : A → NNReal) (ν : B → NNReal) (g : A × B → ℝ) :
    wavg (μ := prodDist (μ := μ) (ν := ν)) g
      =
    wavg (μ := μ) (fun a : A => wavg (μ := ν) (fun b : B => g (a, b))) := by
  classical
  unfold wavg prodDist
  -- Reindex the sum over `A × B` as an iterated sum, then pull out the constant factor `μ a`.
  -- (This is the finite-sum analogue of iterated expectation.)
  calc
    (∑ x : A × B, ((μ x.1 * ν x.2 : NNReal) : ℝ) * g x)
        =
      ∑ a : A, ∑ b : B, (μ a : ℝ) * ((ν b : ℝ) * g (a, b)) := by
        simp [Fintype.sum_prod_type, mul_assoc, mul_comm]
    _ =
      ∑ a : A, (μ a : ℝ) * ∑ b : B, (ν b : ℝ) * g (a, b) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        -- factor out `μ a`
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Finset.mul_sum (s := (Finset.univ : Finset B))
            (f := fun b : B => (ν b : ℝ) * g (a, b)) (a := (μ a : ℝ))).symm

end WavgProd

section MuCjCollision

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)

-- Instances for the concrete tensor model.
local instance : AddCommGroup WT := UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance : Fintype WT := UniqueGames.instFintypeTensor (dims := tailDims)
local instance : DecidableEq WT := UniqueGames.instDecidableEqTensor (dims := tailDims)
local instance : Module F2 WT := UniqueGames.instModuleTensor (dims := tailDims)

local instance : AddCommGroup GT := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance : Fintype GT := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance : DecidableEq GT := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance : Module F2 GT := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local notation "V1T" => Vec n1

local instance : AddCommGroup V1T := by infer_instance
local instance : Fintype V1T := by infer_instance
local instance : DecidableEq V1T := by infer_instance
local instance : Module F2 V1T := by infer_instance

lemma prefixCollisionFromConv_castTensor_add {dims dims' : List ℕ}
    (h : dims = dims') (x y : Tensor dims) :
    castTensor h (x + y) = castTensor h x + castTensor h y := by
  cases h
  rfl

lemma castTensor_congr {dims dims' : List ℕ} (h h' : dims = dims') (x : Tensor dims) :
    castTensor h x = castTensor h' x := by
  cases h
  cases h'
  rfl

lemma prefixCollisionFromConv_tensorConcat_add_right
    (dims₁ dims₂ : List ℕ) (x : Tensor dims₁) (y₁ y₂ : Tensor dims₂) :
    tensorConcat dims₁ dims₂ x (y₁ + y₂) = tensorConcat dims₁ dims₂ x y₁ + tensorConcat dims₁ dims₂ x y₂ := by
  funext idx
  simp [tensorConcat, Pi.add_apply, mul_add]

lemma prefixCollisionFromConv_contract_add_left (y₁ y₂ : WT) (r : GT) :
    contract (n1 := n1) (tailDims := tailDims) (y₁ + y₂) r
      =
    contract (n1 := n1) (tailDims := tailDims) y₁ r +
      contract (n1 := n1) (tailDims := tailDims) y₂ r := by
  classical
  ext i
  simp [contract, Pi.add_apply, mul_add, Finset.sum_add_distrib]

section

variable (j : ℕ)

local notation "k" => j - 1
local notation "prefDims" => tailDims.take k
local notation "sufDims" => tailDims.drop k

local notation "Pref" => Tensor prefDims
local notation "Suf" => Tensor sufDims

local instance : AddCommGroup Pref := UniqueGames.instAddCommGroupTensor (dims := prefDims)
local instance : Fintype Pref := UniqueGames.instFintypeTensor (dims := prefDims)
local instance : DecidableEq Pref := UniqueGames.instDecidableEqTensor (dims := prefDims)
local instance : Module F2 Pref := UniqueGames.instModuleTensor (dims := prefDims)

local instance : AddCommGroup Suf := UniqueGames.instAddCommGroupTensor (dims := sufDims)
local instance : Fintype Suf := UniqueGames.instFintypeTensor (dims := sufDims)
local instance : DecidableEq Suf := UniqueGames.instDecidableEqTensor (dims := sufDims)
local instance : Module F2 Suf := UniqueGames.instModuleTensor (dims := sufDims)

lemma prefixCollisionFromConv_pref_append_suf_eq_tail : prefDims ++ sufDims = tailDims := by
  simp [List.take_append_drop]

noncomputable def tailConcat : Pref → Suf → WT :=
  fun p t =>
    castTensor (dims := prefDims ++ sufDims) (dims' := tailDims)
        (by
          -- `List.take_append_drop` gives `take k tailDims ++ drop k tailDims = tailDims`.
          simp)
      (tensorConcat prefDims sufDims p t)

lemma castTensor_tensorConcat_eq_tailConcat
    (h : prefDims ++ sufDims = tailDims) (p : Pref) (t : Suf) :
    castTensor h (tensorConcat prefDims sufDims p t)
      =
    tailConcat (tailDims := tailDims) (j := j) p t := by
  classical
  -- `tailConcat` uses the canonical `take_append_drop` proof; `castTensor` is proof-irrelevant.
  unfold tailConcat
  exact
    (castTensor_congr (dims := prefDims ++ sufDims) (dims' := tailDims) (h := h)
      (h' := (by simp))
      (x := tensorConcat prefDims sufDims p t))

lemma tailConcat_add_right (p : Pref) (t₁ t₂ : Suf) :
    tailConcat (tailDims := tailDims) (j := j) p (t₁ + t₂)
      =
    tailConcat (tailDims := tailDims) (j := j) p t₁ +
      tailConcat (tailDims := tailDims) (j := j) p t₂ := by
  classical
  unfold tailConcat
  -- Reduce to additivity of `tensorConcat` and of `castTensor`.
  simp [prefixCollisionFromConv_castTensor_add, prefixCollisionFromConv_tensorConcat_add_right]

noncomputable def suffixContract (r : GT) (p : Pref) : Suf → V1T :=
  fun t =>
    contract (n1 := n1) (tailDims := tailDims)
      (tailConcat (tailDims := tailDims) (j := j) p t) r

lemma suffixContract_add (r : GT) (p : Pref) (t₁ t₂ : Suf) :
    suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p (t₁ + t₂)
      =
    suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₁ +
      suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₂ := by
  classical
  unfold suffixContract
  -- Use `tailConcat_add_right` then linearity of `contract` in the tail argument.
  rw [tailConcat_add_right (tailDims := tailDims) (j := j) (p := p) (t₁ := t₁) (t₂ := t₂)]
  simp [prefixCollisionFromConv_contract_add_left (n1 := n1) (tailDims := tailDims) (r := r)]

noncomputable def prefixCollisionFromConv_suffixSum : Suf → NNReal :=
  conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))

lemma indicator_add_eq_zero_eq_indicator_eqV1 (x y : V1T) :
    (if x + y = 0 then (1 : ℝ) else 0) = if x = y then (1 : ℝ) else 0 := by
  classical
  by_cases h : x = y
  · subst h
    have hx : x + x = 0 := by
      -- In an `F₂`-module, `x + x = 0`.
      calc
        x + x = (1 : F2) • x + (1 : F2) • x := by simp
        _ = ((1 : F2) + (1 : F2)) • x := by
          symm
          simp [add_smul]
        _ = (0 : F2) • x := by
          have h11 : ((1 : F2) + (1 : F2)) = 0 := by decide
          simp [h11]
        _ = 0 := by simp
    simp [hx]
  · have hne : x + y ≠ 0 := by
      intro hxy
      apply h
      exact (add_eq_zero_iff_eq_of_char2 (x := x) (y := y)).1 hxy
    simp [h, hne]

lemma indicator_suffixContract_add_eq_zero (r : GT) (p : Pref) (t₁ t₂ : Suf) :
    (if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p (t₁ + t₂) = 0 then (1 : ℝ) else 0)
      =
    if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₁ =
        suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₂ then (1 : ℝ) else 0 := by
  classical
  have hadd :
      suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p (t₁ + t₂)
        =
      suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₁ +
        suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₂ := by
    simpa using suffixContract_add (n1 := n1) (tailDims := tailDims) (j := j) (r := r) (p := p) t₁ t₂
  -- Rewrite using additivity, then use the characteristic-2 indicator lemma.
  simpa [hadd] using
    (indicator_add_eq_zero_eq_indicator_eqV1
      (x := suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₁)
      (y := suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₂))

lemma prefixCollisionFromConv_wavg_suffixSum_indicator_eq_zero_eq_collisionProb
    (r : GT) (p : Pref) :
    wavg (μ := prefixCollisionFromConv_suffixSum (tailDims := tailDims) (j := j))
        (fun t : Suf =>
          if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t = 0 then (1 : ℝ) else 0)
      =
    collisionProb (μ :=
      pushforward (μ := distRankOne (dims := sufDims))
        (suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p)) := by
  classical
  -- Expand the convolution expectation as an iterated expectation.
  have hconv :=
    wavg_conv_eq_wavg_wavg (G := Suf)
      (μ := distRankOne (dims := sufDims))
      (ν := distRankOne (dims := sufDims))
      (f := fun t : Suf =>
        if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t = 0 then (1 : ℝ) else 0)
  -- Convert `f (t₁ + t₂)` into an equality test using characteristic `2`.
  have hrewrite :
      (fun t₁ : Suf =>
          wavg (μ := distRankOne (dims := sufDims)) fun t₂ : Suf =>
            if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p (t₁ + t₂) = 0 then (1 : ℝ) else 0)
        =
      fun t₁ : Suf =>
        wavg (μ := distRankOne (dims := sufDims)) fun t₂ : Suf =>
          if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₁ =
              suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₂ then (1 : ℝ) else 0 := by
    funext t₁
    refine congrArg (fun t => wavg (μ := distRankOne (dims := sufDims)) t) ?_
    funext t₂
    simpa using indicator_suffixContract_add_eq_zero
      (n1 := n1) (tailDims := tailDims) (j := j) (r := r) (p := p) t₁ t₂
  -- Assemble: wavg over convolution = collision probability of the pushforward.
  calc
      wavg (μ := prefixCollisionFromConv_suffixSum (tailDims := tailDims) (j := j))
        (fun t : Suf =>
          if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t = 0 then (1 : ℝ) else 0)
        =
      wavg (μ := conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims)))
        (fun t : Suf =>
          if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t = 0 then (1 : ℝ) else 0) := by
        rfl
    _ =
      wavg (μ := distRankOne (dims := sufDims)) (fun t₁ : Suf =>
        wavg (μ := distRankOne (dims := sufDims)) (fun t₂ : Suf =>
          if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p (t₁ + t₂) = 0 then (1 : ℝ) else 0)) := by
        exact hconv
    _ =
      wavg (μ := distRankOne (dims := sufDims)) (fun t₁ : Suf =>
        wavg (μ := distRankOne (dims := sufDims)) (fun t₂ : Suf =>
          if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₁ =
              suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t₂ then (1 : ℝ) else 0)) := by
        simp [hrewrite]
    _ = collisionProb (μ :=
      pushforward (μ := distRankOne (dims := sufDims))
        (suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p)) := by
        -- Use the general pushforward collision identity from `CollisionFromConv`.
        symm
        simpa using
          (collisionProb_pushforward_eq_wavg_wavg (μ := distRankOne (dims := sufDims))
            (f := suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p))

/-!
## The full `C_j` collision formula

The theorem below rewrites the head-lift endpoint for
`μ_Cj` into a prefix-average of collision probabilities on the suffix.

It transports the `tailDistC` pushforward across `castTensor` and applies
`wavg_suffixSum_indicator_eq_zero_eq_collisionProb` to each fixed prefix.
-/

theorem cayleyEigenvalueGT_muCj_eq_wavg_prefix_collision_fromConv (r : GT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
      =
    wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
      collisionProb (μ :=
        pushforward (μ := distRankOne (dims := sufDims))
          (suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p))) := by
  classical
  -- Start from the head-lift endpoint.
  have h0 :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        =
      wavg (μ := tailDistC (tailDims := tailDims) j) (fun w : WT =>
        if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0) := by
    exact cayleyEigenvalueGT_muCj_eq_wavg_indicator_contract_eq_zero
      (n1 := n1) (tailDims := tailDims) (j := j) (r := r)
  -- Unfold `tailDistC` and rewrite the `wavg` along the pushforward.
  rw [h0]
  -- `tailDistC` is a pushforward of `prefix × suffixSum`.
  -- (We keep this as a `simp` step to avoid brittle manual `let` bookkeeping.)
  simp [tailDistC]
  -- Rewrite the outer `wavg` along that pushforward.
  rw [wavg_pushforward]
  -- Replace the `castTensor ⋯ (tensorConcat …)` tail map by `tailConcat`.
  simp [castTensor_tensorConcat_eq_tailConcat]
  -- Pushforward step.
  have hpush :
      wavg
          (μ :=
            prodDist (μ := distRankOne (dims := prefDims))
              (ν := conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))))
          (fun ps : Pref × Suf =>
            if contract (n1 := n1) (tailDims := tailDims)
                (tailConcat (tailDims := tailDims) (j := j) ps.1 ps.2) r = 0
            then (1 : ℝ) else 0)
        =
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
        wavg (μ := conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))) (fun t : Suf =>
          if contract (n1 := n1) (tailDims := tailDims)
              (tailConcat (tailDims := tailDims) (j := j) p t) r = 0
          then (1 : ℝ) else 0)) := by
    -- Iterated expectation for the product distribution.
    simpa using
      (prefixCollisionFromConv_wavg_prodDist_eq_wavg_wavg
        (μ := distRankOne (dims := prefDims))
        (ν := conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims)))
        (g := fun ps : Pref × Suf =>
          if contract (n1 := n1) (tailDims := tailDims)
              (tailConcat (tailDims := tailDims) (j := j) ps.1 ps.2) r = 0
          then (1 : ℝ) else 0))
  -- Apply product splitting, then rewrite the inner suffix average as a collision probability.
  -- Finally rewrite `contract (tailConcat p t) r` as `suffixContract r p t`.
  -- (The last step is definitional via `suffixContract`.)
  have hpush' :
      wavg
          (μ :=
            prodDist (μ := distRankOne (dims := prefDims))
              (ν := conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))))
          (fun a : Pref × Suf =>
            if contract (n1 := n1) (tailDims := tailDims)
                (tailConcat (tailDims := tailDims) (j := j) a.1 a.2) r = 0
            then (1 : ℝ) else 0)
        =
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
        wavg (μ := conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))) (fun t : Suf =>
          if contract (n1 := n1) (tailDims := tailDims)
              (tailConcat (tailDims := tailDims) (j := j) p t) r = 0
          then (1 : ℝ) else 0)) := by
    simpa using hpush
  refine hpush'.trans ?_
  -- Pointwise in `p`.
  refine Finset.sum_congr rfl ?_
  intro p _hp
  have hinner :=
    prefixCollisionFromConv_wavg_suffixSum_indicator_eq_zero_eq_collisionProb
      (n1 := n1) (tailDims := tailDims) (j := j)
      (r := r) (p := p)
  have hinner' :
      wavg (μ := conv (G := Suf) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))) (fun t : Suf =>
          if contract (n1 := n1) (tailDims := tailDims)
              (tailConcat (tailDims := tailDims) (j := j) p t) r = 0
          then (1 : ℝ) else 0)
        =
      collisionProb (μ :=
        pushforward (μ := distRankOne (dims := sufDims))
          (suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p)) := by
    -- `suffixSum` is `conv`, and `suffixContract` is `contract (tailConcat …)`.
    change wavg (μ := prefixCollisionFromConv_suffixSum (tailDims := tailDims) (j := j))
        (fun t : Suf =>
          if suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p t = 0
          then (1 : ℝ) else 0)
      =
        collisionProb (μ :=
          pushforward (μ := distRankOne (dims := sufDims))
            (suffixContract (n1 := n1) (tailDims := tailDims) (j := j) r p))
    exact hinner
  -- Multiply both sides by the prefix weight and close by rewriting.
  simp [hinner']

end

end MuCjCollision

end

end UniqueGames.ConstantRegime
