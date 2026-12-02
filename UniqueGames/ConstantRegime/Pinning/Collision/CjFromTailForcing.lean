import UniqueGames.ConstantRegime.Pinning.Collision.PrefixGoodPrefixes
import UniqueGames.ConstantRegime.Walk.PrefixContract
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadContraction
import UniqueGames.Walk.DotPairingNondegenerate
import UniqueGames.ConstantRegime.Pinning.TailForcing.Half
import UniqueGames.ConstantRegime.Pinning.RankOne.PureBiasBounds
import UniqueGames.Walk.CollisionBias
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadLiftEigen

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# ConstantRegime: `C_j` pinning from tail forcing (local step)

Fix a prefix `p` and a frequency `r : V1 ⊗ W`. The `C_j` component defines a distribution on `V1`
obtained by pushing the suffix rank-one distribution through a linear contraction map.

This file packages the local forcing step used in the constant-regime chain:

If the induced `V1` distribution has collision probability close to `1`, then (by collision-vs-bias)
for more than half of head frequencies `a : V1` the corresponding suffix pure-bias is close to `1`.
Assuming a tail forcing hypothesis on the suffix, this implies the whole head-to-suffix contraction
map has image contained in the forcing submodule.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ} (j : ℕ)

local notation "V1T" => Vec n1
local notation "GT" => Tensor (n1 :: tailDims)

local notation "k" => j - 1
local notation "prefDims" => tailDims.take k
local notation "sufDims" => tailDims.drop k

local notation "Pref" => Tensor prefDims
local notation "Suf" => Tensor sufDims

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupSuf_CjPin : AddCommGroup Suf := UniqueGames.instAddCommGroupTensor (dims := sufDims)
local instance instFintypeSuf_CjPin : Fintype Suf := UniqueGames.instFintypeTensor (dims := sufDims)
local instance instDecidableEqSuf_CjPin : DecidableEq Suf := UniqueGames.instDecidableEqTensor (dims := sufDims)
local instance instModuleSuf_CjPin : Module F2 Suf := UniqueGames.instModuleTensor (dims := sufDims)

local instance instAddCommGroupV1T_CjPin : AddCommGroup V1T := by infer_instance
local instance instFintypeV1T_CjPin : Fintype V1T := by infer_instance
local instance instDecidableEqV1T_CjPin : DecidableEq V1T := by infer_instance
local instance instModuleV1T_CjPin : Module F2 V1T := by infer_instance

local instance instAddCommGroupGT_CjPin : AddCommGroup GT := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeGT_CjPin : Fintype GT := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_CjPin : DecidableEq GT := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleGT_CjPin : Module F2 GT := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local instance instAddCommGroupPref_CjPin : AddCommGroup Pref := UniqueGames.instAddCommGroupTensor (dims := prefDims)
local instance instFintypePref_CjPin : Fintype Pref := UniqueGames.instFintypeTensor (dims := prefDims)
local instance instDecidableEqPref_CjPin : DecidableEq Pref := UniqueGames.instDecidableEqTensor (dims := prefDims)
local instance instModulePref_CjPin : Module F2 Pref := UniqueGames.instModuleTensor (dims := prefDims)

noncomputable def castTensorLinear {dims dims' : List ℕ} (h : dims = dims') : Tensor dims →ₗ[F2] Tensor dims' := by
  cases h
  exact LinearMap.id

lemma castTensorLinear_apply {dims dims' : List ℕ} (h : dims = dims') (x : Tensor dims) :
    castTensorLinear (dims := dims) (dims' := dims') h x = castTensor h x := by
  cases h
  rfl

lemma tensorPairingDims_castTensor_right {dims dims' : List ℕ} (h : dims = dims')
    (x : Tensor dims') (y : Tensor dims) :
    tensorPairingDims dims' x (castTensor h y) = tensorPairingDims dims (castTensor h.symm x) y := by
  cases h
  rfl

/-- `chi` specialized to the tensor-dot pairing on `Tensor dims`, with explicit instances. -/
noncomputable def chiTensorPairingDims (dims : List ℕ) (r : Tensor dims) : Tensor dims → ℝ :=
  @chi (G := Tensor dims)
    (UniqueGames.instAddCommGroupTensor (dims := dims))
    (UniqueGames.instModuleTensor (dims := dims))
    (tensorPairingDims dims) r

@[simp] lemma chiTensorPairingDims_apply (dims : List ℕ) (r x : Tensor dims) :
    chiTensorPairingDims dims r x =
      @chi (G := Tensor dims)
        (UniqueGames.instAddCommGroupTensor (dims := dims))
        (UniqueGames.instModuleTensor (dims := dims))
        (tensorPairingDims dims) r x := by
  rfl

noncomputable def cjSliceLinear (r : GT) (p : Pref) : V1T →ₗ[F2] Tensor sufDims :=
  ((prefixContractLinear (dims₁ := prefDims) (dims₂ := sufDims) p).comp
      (castTensorLinear (dims := tailDims) (dims' := prefDims ++ sufDims)
          (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)).symm)).comp
    (contractHeadLinear (n1 := n1) (tailDims := tailDims) r)

lemma cjSliceLinear_apply (r : GT) (p : Pref) (a : V1T) :
    cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p a
      =
    prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
      (castTensor (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)).symm
        (contractHead (n1 := n1) (tailDims := tailDims) a r)) := by
  classical
  simp [cjSliceLinear, castTensorLinear_apply, prefixContractLinear, contractHeadLinear_apply]

/-- Tail-specialized version of `preimageSubmodule`, with explicit instances. -/
noncomputable abbrev preimageSubmoduleSuf
    (f : V1T →ₗ[F2] Tensor sufDims) (T : Submodule F2 (Tensor sufDims)) :=
  @preimageSubmodule (V := V1T) (W := Tensor sufDims)
    (by infer_instance) (by infer_instance)
    (UniqueGames.instAddCommGroupTensor (dims := sufDims)) (UniqueGames.instModuleTensor (dims := sufDims)) f T

-- The induced distribution on the head space `V1T` obtained by pushing forward the tail rank-one
-- distribution through the suffix contraction map.
noncomputable def inducedV1Dist (r : GT) (p : Pref) : V1T → NNReal :=
  pushforward (μ := distRankOne (dims := sufDims))
    (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
      (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)

/-! ## Bias identity: `V1`-bias equals suffix `pureBias` -/

lemma bias_suffixContract_eq_pureBias (r : GT) (p : Pref) (a : V1T) :
    bias (B := dotPairing (ι := Fin n1))
        (μ :=
          pushforward (μ := distRankOne (dims := sufDims))
            (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
              (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)) a
      =
    pureBias sufDims (cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p a) := by
  classical
  -- Expand `bias` as a `wavg` and push it back along the pushforward.
  have hbias :
      bias (B := dotPairing (ι := Fin n1))
          (μ :=
            pushforward (μ := distRankOne (dims := sufDims))
              (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
                (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)) a
        =
      wavg (μ := distRankOne (dims := sufDims)) (fun t : Suf =>
        chi (dotPairing (ι := Fin n1)) a
          (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
            (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p t)) := by
    simpa [bias, cayleyEigenvalue] using
      (wavg_pushforward
        (μ := distRankOne (dims := sufDims))
        (f := suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
          (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)
        (g := fun x : V1T => chi (dotPairing (ι := Fin n1)) a x))
  -- Rewrite the character in terms of a suffix pairing.
  have hchi :
      (fun t : Suf =>
          chi (dotPairing (ι := Fin n1)) a
            (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
              (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p t))
        =
      fun t : Suf =>
        chiTensorPairingDims sufDims (cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p a) t := by
    funext t
    -- Expand `chi` on `dotPairing`.
    have hdotPair : dotPairing (ι := Fin n1) a
        (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
          (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p t)
          =
        dot (ι := Fin n1) a
          (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
            (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p t) := by
      simp [dotPairing_apply]
    -- Rewrite `dot a (suffixContractOf ...)` as a suffix tensor pairing.
    -- Step 1: commute dot with the tail contraction.
    have hdot_contract :
        dot (ι := Fin n1) a
            (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
              (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p t)
          =
        tensorPairingDims tailDims
          (contractHead (n1 := n1) (tailDims := tailDims) a r)
          (tailConcatOf (tailDims := tailDims) (j := j)
            (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) p t) := by
      -- Unfold `suffixContractOf` and apply `dot_contract_eq_tensorPairing_contractHead`.
      simpa [suffixContractOf] using
        (dot_contract_eq_tensorPairing_contractHead (n1 := n1) (tailDims := tailDims)
          (a := a)
          (w := tailConcatOf (tailDims := tailDims) (j := j)
            (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) p t)
          (r := r))
    -- Step 2: move the `castTensor` inside `tailConcatOf` across the pairing.
    have hcast :
        tensorPairingDims tailDims
            (contractHead (n1 := n1) (tailDims := tailDims) a r)
            (tailConcatOf (tailDims := tailDims) (j := j)
              (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) p t)
          =
        tensorPairingDims (prefDims ++ sufDims)
            (castTensor (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)).symm
              (contractHead (n1 := n1) (tailDims := tailDims) a r))
            (tensorConcat prefDims sufDims p t) := by
      -- `tailConcatOf hcat p t = castTensor hcat (tensorConcat p t)`.
      simp [tailConcatOf, tensorPairingDims_castTensor_right
        (h := pref_append_suf_eq_tail (tailDims := tailDims) (j := j))]
    -- Step 3: apply the prefix/suffix pairing identity.
    have hpref :
        tensorPairingDims (prefDims ++ sufDims)
            (castTensor (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)).symm
              (contractHead (n1 := n1) (tailDims := tailDims) a r))
            (tensorConcat prefDims sufDims p t)
          =
        tensorPairingDims sufDims
          (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
            (castTensor (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)).symm
              (contractHead (n1 := n1) (tailDims := tailDims) a r))) t := by
      simpa using
        (tensorPairingDims_tensorConcat_eq_tensorPairingDims_prefixContract
          (dims₁ := prefDims) (dims₂ := sufDims)
          (p := p)
          (s := castTensor (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)).symm
            (contractHead (n1 := n1) (tailDims := tailDims) a r))
          (t := t))
    -- Put it together and rewrite `cjSliceLinear`.
    have hpair_final :
        dotPairing (ι := Fin n1) a
            (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
              (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p t)
          =
        tensorPairingDims sufDims (cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p a) t := by
      -- combine the chain and finish by unfolding `cjSliceLinear_apply`.
      -- First rewrite via the `dot` identity.
      have :
          dotPairing (ι := Fin n1) a
              (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
                (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p t)
            =
          tensorPairingDims sufDims
            (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
              (castTensor (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)).symm
                (contractHead (n1 := n1) (tailDims := tailDims) a r))) t := by
        -- unfold the dotPairing into dot, then use `hdot_contract` and the subsequent rewrites.
        simp [hdotPair, hdot_contract, hcast, hpref]
      -- Now replace the suffix tensor by `cjSliceLinear ... a`.
      simpa [cjSliceLinear_apply (n1 := n1) (tailDims := tailDims) (j := j) (r := r) (p := p) (a := a)]
        using this
    -- Finally, turn the equality of pairing values into equality of characters.
    simp [chiTensorPairingDims, chi, hpair_final]
  -- Replace in the `wavg` and identify `pureBias`.
  rw [hbias]
  rw [hchi]
  simp [pureBias, cayleyEigenvalue, wavg, chiTensorPairingDims]

/-! ## Tail forcing on a single head frequency -/

lemma cjSliceLinear_mem_T_of_notBad
    (params : TailForcingParams sufDims)
    (hsuf : sufDims ≠ [])
    (r : GT) (p : Pref) (a : V1T)
    (ha :
      ¬ (bias (B := dotPairing (ι := Fin n1))
            (μ :=
              pushforward (μ := distRankOne (dims := sufDims))
                (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
                  (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)) a) ^ 2
            ≤ (1 : ℝ) - params.ε0) :
    cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p a ∈ params.T := by
  classical
  -- Work with the induced distribution on `V1T`.
  let μV : V1T → NNReal :=
    pushforward (μ := distRankOne (dims := sufDims))
      (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
        (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)
  have hbias_sq :
      (1 : ℝ) - params.ε0 < (bias (B := dotPairing (ι := Fin n1)) (μ := μV) a) ^ 2 := by
    -- Unfold `μV` and use the negated `≤` assumption.
    have :
        ¬ (bias (B := dotPairing (ι := Fin n1)) (μ := μV) a) ^ 2 ≤ (1 : ℝ) - params.ε0 := by
      simpa [μV] using ha
    exact lt_of_not_ge this
  have hbias_eq :
      bias (B := dotPairing (ι := Fin n1)) (μ := μV) a
        =
      pureBias sufDims (cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p a) := by
    -- Identify the bias as a suffix `pureBias`.
    simpa [μV] using
      (bias_suffixContract_eq_pureBias (n1 := n1) (tailDims := tailDims) (j := j)
        (r := r) (p := p) (a := a))
  have hbias_nonneg :
      0 ≤ bias (B := dotPairing (ι := Fin n1)) (μ := μV) a := by
    simpa [hbias_eq] using
      (pureBias_nonneg_of_ne_nil (dims := sufDims) hsuf
        (s := cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p a))
  have hbias_le_one :
      bias (B := dotPairing (ι := Fin n1)) (μ := μV) a ≤ 1 := by
    simpa [hbias_eq] using
      (pureBias_le_one (dims := sufDims)
        (s := cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p a))
  -- From `bias^2 > 1 - ε0` and `0 ≤ bias ≤ 1`, we get `bias > 1 - ε0`.
  have hbias_ge : bias (B := dotPairing (ι := Fin n1)) (μ := μV) a ≥ 1 - params.ε0 := by
    have hsq_le_self :
        (bias (B := dotPairing (ι := Fin n1)) (μ := μV) a) ^ 2
          ≤
        bias (B := dotPairing (ι := Fin n1)) (μ := μV) a := by
      have :=
        mul_le_mul_of_nonneg_left hbias_le_one hbias_nonneg
      simpa [pow_two, mul_assoc] using this
    have : 1 - params.ε0 < bias (B := dotPairing (ι := Fin n1)) (μ := μV) a :=
      lt_of_lt_of_le hbias_sq hsq_le_self
    exact le_of_lt this
  -- Apply the tail forcing hypothesis.
  apply params.mem_of_high_bias
  simpa [hbias_eq] using hbias_ge

lemma card_bad_lt_half_of_prefixCollision_ge
    (params : TailForcingParams sufDims)
    {η : ℝ} (hη : η < params.ε0 / 2)
    (r : GT) (p : Pref)
    (hcol : (1 : ℝ) - η ≤ prefixCollision (n1 := n1) (tailDims := tailDims) j r p) :
    (Finset.card (Finset.univ.filter fun a : V1T =>
          (bias (B := dotPairing (ι := Fin n1))
              (μ := inducedV1Dist (n1 := n1) (tailDims := tailDims) (j := j) r p) a) ^ 2
            ≤ (1 : ℝ) - params.ε0) : ℝ)
      <
    (Fintype.card V1T : ℝ) / 2 := by
  classical
  let μV : V1T → NNReal := inducedV1Dist (n1 := n1) (tailDims := tailDims) (j := j) r p
  have hμV : IsProbDist (G := V1T) μV := by
    simpa [μV, inducedV1Dist] using
      (isProbDist_pushforward
        (A := Suf) (B := V1T)
        (μ := distRankOne (dims := sufDims))
        (hμ := isProbDist_distRankOne (dims := sufDims))
        (f := suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
          (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p))
  have hB : (dotPairing (ι := Fin n1)).flip.Nondegenerate :=
    dotPairing_flip_nondegenerate (ι := Fin n1)
  have hcol' : (1 : ℝ) - η ≤ collisionProb (μ := μV) := by
    simpa [prefixCollision, μV, inducedV1Dist] using hcol
  -- Apply the collision-vs-bias counting lemma.
  simpa [μV] using
    (card_bad_lt_half_of_collisionProb_ge (B := dotPairing (ι := Fin n1)) (μ := μV)
      hB hμV (η := η) (δ := params.ε0) params.hε0 hη hcol')

lemma card_subtype_notBad_gt_half_of_card_filter_Bad_lt_half
    (Bad : V1T → Prop) [DecidablePred Bad]
    (hbad_lt : (Finset.card (Finset.univ.filter Bad) : ℝ) < (Fintype.card V1T : ℝ) / 2) :
    (Fintype.card { a : V1T // ¬ Bad a } : ℝ) > (Fintype.card V1T : ℝ) / 2 := by
  classical
  have hsum :
      (Finset.card (Finset.univ.filter Bad) : ℝ) +
          (Finset.card (Finset.univ.filter fun a => ¬ Bad a) : ℝ)
        =
      (Fintype.card V1T : ℝ) := by
    have hnat :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V1T)) (p := Bad)
    exact_mod_cast hnat
  have hy :
      (Finset.card (Finset.univ.filter fun a => ¬ Bad a) : ℝ)
        =
      (Fintype.card V1T : ℝ) - (Finset.card (Finset.univ.filter Bad) : ℝ) := by
    have hsum' :
        (Finset.card (Finset.univ.filter fun a => ¬ Bad a) : ℝ) +
            (Finset.card (Finset.univ.filter Bad) : ℝ)
          =
        (Fintype.card V1T : ℝ) := by
      simpa [add_comm, add_left_comm, add_assoc] using hsum
    simpa using (eq_sub_of_add_eq hsum')
  have hN2_lt :
      (Fintype.card V1T : ℝ) / 2 <
        (Fintype.card V1T : ℝ) - (Finset.card (Finset.univ.filter Bad) : ℝ) := by
    have h' :=
      sub_lt_sub_left hbad_lt (Fintype.card V1T : ℝ)
        -- `c - b < c - a` with `a = card(filter Bad)` and `b = card(V)/2`.
    -- `N - N/2 = N/2`.
    simpa [sub_half] using h'
  have hgood :
      (Finset.card (Finset.univ.filter fun a => ¬ Bad a) : ℝ) > (Fintype.card V1T : ℝ) / 2 := by
    -- rewrite using the complement-card identity
    have : (Fintype.card V1T : ℝ) / 2 <
        (Finset.card (Finset.univ.filter fun a => ¬ Bad a) : ℝ) := by
      simpa [hy] using hN2_lt
    exact this
  have hsub :
      (Fintype.card { a : V1T // ¬ Bad a } : ℝ)
        =
      (Finset.card (Finset.univ.filter fun a => ¬ Bad a) : ℝ) := by
    have hnat :
        Fintype.card { a : V1T // ¬ Bad a } =
          (Finset.univ.filter fun a : V1T => ¬ Bad a).card := by
      simpa using (Fintype.card_subtype (p := fun a : V1T => ¬ Bad a) (α := V1T))
    exact_mod_cast hnat
  rw [hsub]
  exact hgood

lemma natCard_lt_two_mul_card_of_half_lt {V S : Type*} [Fintype V] [Fintype S]
    (h : (Fintype.card V : ℝ) / 2 < (Fintype.card S : ℝ)) :
    Nat.card V < 2 * Nat.card S := by
  classical
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hreal : (Fintype.card V : ℝ) < (2 : ℝ) * (Fintype.card S : ℝ) := by
    have h' : (Fintype.card V : ℝ) < (Fintype.card S : ℝ) * 2 :=
      (div_lt_iff₀ h2pos).1 h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h'
  have hnat : (Nat.card V : ℝ) < (2 : ℝ) * (Nat.card S : ℝ) := by
    simpa [Nat.card_eq_fintype_card] using hreal
  exact_mod_cast hnat

lemma natCard_lt_two_mul_natCard_of_half_lt {V S : Type*} [Fintype V]
    (h : (Fintype.card V : ℝ) / 2 < (Nat.card S : ℝ)) :
    Nat.card V < 2 * Nat.card S := by
  classical
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hreal : (Fintype.card V : ℝ) < (2 : ℝ) * (Nat.card S : ℝ) := by
    have h' : (Fintype.card V : ℝ) < (Nat.card S : ℝ) * 2 :=
      (div_lt_iff₀ h2pos).1 h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h'
  have hnat : (Nat.card V : ℝ) < (2 : ℝ) * (Nat.card S : ℝ) := by
    simpa [Nat.card_eq_fintype_card] using hreal
  exact_mod_cast hnat

/-! ## Pinning lemma for a fixed prefix -/

/-- A head frequency is `C_j`-bad if its induced bias squared is at most `1 - ε0`. -/
def cjBad (params : TailForcingParams sufDims) (r : GT) (p : Pref) (a : V1T) : Prop :=
  (bias (B := dotPairing (ι := Fin n1))
        (μ := inducedV1Dist (n1 := n1) (tailDims := tailDims) (j := j) r p) a) ^ 2
    ≤ (1 : ℝ) - params.ε0

lemma cjGood_card_gt_half_of_prefixCollision_ge
    (params : TailForcingParams sufDims)
    {η : ℝ} (hη : η < params.ε0 / 2)
    (r : GT) (p : Pref)
    (hcol : (1 : ℝ) - η ≤ prefixCollision (n1 := n1) (tailDims := tailDims) j r p) :
    (Nat.card { a : V1T // ¬ cjBad (n1 := n1) (tailDims := tailDims) (j := j) params r p a } : ℝ)
      > (Fintype.card V1T : ℝ) / 2 := by
  classical
  let Bad : V1T → Prop :=
    fun a : V1T => cjBad (n1 := n1) (tailDims := tailDims) (j := j) params r p a
  have hbad_lt :
      (Finset.card (Finset.univ.filter Bad) : ℝ) < (Fintype.card V1T : ℝ) / 2 := by
    exact card_bad_lt_half_of_prefixCollision_ge
      (n1 := n1) (tailDims := tailDims) (j := j)
      (params := params) (η := η) hη (r := r) (p := p) hcol
  have hgood_fintype :
      (Fintype.card { a : V1T // ¬ Bad a } : ℝ) > (Fintype.card V1T : ℝ) / 2 := by
    simpa using
      (card_subtype_notBad_gt_half_of_card_filter_Bad_lt_half (n1 := n1) (Bad := Bad) hbad_lt)
  have hnat :
      (Nat.card { a : V1T // ¬ Bad a } : ℝ) = (Fintype.card { a : V1T // ¬ Bad a } : ℝ) := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := { a : V1T // ¬ Bad a }))
  -- Replace `Nat.card` by `Fintype.card`.
  simpa [Bad, hnat] using hgood_fintype

noncomputable def cjGoodToPreimage (params : TailForcingParams sufDims) (hsuf : sufDims ≠ [])
    (r : GT) (p : Pref) :
    { a : V1T // ¬ cjBad (n1 := n1) (tailDims := tailDims) (j := j) params r p a } →
      { v : V1T // cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p v ∈ params.T } :=
  fun a =>
    ⟨a.1, by
      apply
        cjSliceLinear_mem_T_of_notBad (n1 := n1) (tailDims := tailDims) (j := j)
          (params := params) (hsuf := hsuf) (r := r) (p := p) (a := a.1)
      simpa [cjBad, inducedV1Dist] using a.2⟩

lemma cjGoodToPreimage_injective (params : TailForcingParams sufDims) (hsuf : sufDims ≠ [])
    (r : GT) (p : Pref) :
    Function.Injective (cjGoodToPreimage (n1 := n1) (tailDims := tailDims) (j := j)
      (params := params) (hsuf := hsuf) r p) := by
  intro x y hxy
  apply Subtype.ext
  have :
      (cjGoodToPreimage (n1 := n1) (tailDims := tailDims) (j := j)
          (params := params) (hsuf := hsuf) r p x).1
        =
      (cjGoodToPreimage (n1 := n1) (tailDims := tailDims) (j := j)
          (params := params) (hsuf := hsuf) r p y).1 :=
    congrArg Subtype.val hxy
  simpa [cjGoodToPreimage] using this

lemma natCard_cjGood_le_preimage (params : TailForcingParams sufDims) (hsuf : sufDims ≠ [])
    (r : GT) (p : Pref) :
    Nat.card { a : V1T // ¬ cjBad (n1 := n1) (tailDims := tailDims) (j := j) params r p a }
      ≤
    Nat.card
      { v : V1T // cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p v ∈ params.T } := by
  classical
  let Pre :=
    { v : V1T // cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p v ∈ params.T }
  -- `Pre` is finite as a subtype of the finite type `V1T`.
  have : Finite Pre :=
    Finite.of_injective (fun x : Pre => (x.1 : V1T)) (by
      intro x y hxy
      apply Subtype.ext
      simpa using hxy)
  simpa [Pre] using
    (Nat.card_le_card_of_injective
      (cjGoodToPreimage (n1 := n1) (tailDims := tailDims) (j := j)
        (params := params) (hsuf := hsuf) r p)
      (cjGoodToPreimage_injective (n1 := n1) (tailDims := tailDims) (j := j)
        (params := params) (hsuf := hsuf) (r := r) (p := p)))

theorem range_le_of_natCard_lt_two_mul_preimageSubtype
    (params : TailForcingParams sufDims)
    (f : V1T →ₗ[F2] Tensor sufDims)
    (hNat : Nat.card V1T < 2 * Nat.card { v : V1T // f v ∈ params.T }) :
    LinearMap.range f ≤ params.T := by
  classical
  -- Avoid typeclass search for the suffix module instance by using `@preimageSubmodule`.
  let Pre' :=
    @preimageSubmodule (V := V1T) (W := Tensor sufDims)
      (by infer_instance) (by infer_instance)
      (UniqueGames.instAddCommGroupTensor (dims := sufDims)) (UniqueGames.instModuleTensor (dims := sufDims))
      f params.T
  -- Convert the card hypothesis to the `preimageSubmodule` form.
  have hNat' : Nat.card V1T < 2 * Nat.card Pre' := by
    dsimp [Pre']
    exact hNat
  exact
    @range_le_of_card_lt_two_mul_card_preimageSubmodule (V := V1T) (W := Tensor sufDims)
      (by infer_instance) (by infer_instance) (by infer_instance)
      (UniqueGames.instAddCommGroupTensor (dims := sufDims)) (UniqueGames.instModuleTensor (dims := sufDims))
      (f := f) (T := params.T) (by
        change Nat.card V1T < 2 * Nat.card Pre'
        exact hNat')

theorem range_cjSliceLinear_le_of_natCard_lt_two_mul_preimage
    (params : TailForcingParams sufDims)
    (r : GT) (p : Pref)
    (hNat :
      Nat.card V1T <
        2 *
          Nat.card
            { v : V1T // cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p v ∈ params.T }) :
    LinearMap.range (cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p) ≤ params.T := by
  classical
  let f : V1T →ₗ[F2] Tensor sufDims :=
    cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p
  have hNat' : Nat.card V1T < 2 * Nat.card { v : V1T // f v ∈ params.T } := by
    simpa [f] using hNat
  have : LinearMap.range f ≤ params.T :=
    range_le_of_natCard_lt_two_mul_preimageSubtype (n1 := n1) (tailDims := tailDims) (j := j)
      (params := params) (f := f) hNat'
  simpa [f] using this

theorem range_cjSliceLinear_le_of_cjGood_card_gt_half
    (params : TailForcingParams sufDims)
    (hsuf : sufDims ≠ [])
    (r : GT) (p : Pref)
    (hgood_card_gt_half :
      (Nat.card { a : V1T // ¬ cjBad (n1 := n1) (tailDims := tailDims) (j := j) params r p a } : ℝ)
        > (Fintype.card V1T : ℝ) / 2) :
    LinearMap.range (cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p) ≤ params.T := by
  classical
  let Good : Type :=
    { a : V1T // ¬ cjBad (n1 := n1) (tailDims := tailDims) (j := j) params r p a }
  let Pre :=
    { v : V1T // cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p v ∈ params.T }
  have hNatGood : Nat.card V1T < 2 * Nat.card Good := by
    have hhalf : (Fintype.card V1T : ℝ) / 2 < (Nat.card Good : ℝ) := by
      simpa [Good] using hgood_card_gt_half
    simpa using (natCard_lt_two_mul_natCard_of_half_lt (V := V1T) (S := Good) hhalf)
  have hNat :
      Nat.card V1T < 2 * Nat.card Pre := by
    have hgood_le : Nat.card Good ≤ Nat.card Pre := by
      simpa [Good, Pre] using
        (natCard_cjGood_le_preimage (n1 := n1) (tailDims := tailDims) (j := j)
          (params := params) (hsuf := hsuf) (r := r) (p := p))
    have hmul : 2 * Nat.card Good ≤ 2 * Nat.card Pre :=
      Nat.mul_le_mul_left 2 hgood_le
    exact lt_of_lt_of_le hNatGood hmul
  simpa [Pre] using
    (range_cjSliceLinear_le_of_natCard_lt_two_mul_preimage (n1 := n1) (tailDims := tailDims) (j := j)
      (params := params) (r := r) (p := p) hNat)

theorem range_cjSliceLinear_le_of_prefixCollision_ge
    (params : TailForcingParams sufDims)
    (hsuf : sufDims ≠ [])
    {η : ℝ} (hη : η < params.ε0 / 2)
    (r : GT) (p : Pref)
    (hcol : (1 : ℝ) - η ≤ prefixCollision (n1 := n1) (tailDims := tailDims) j r p) :
    LinearMap.range (cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p) ≤ params.T := by
  have hgood_card_gt_half :=
    cjGood_card_gt_half_of_prefixCollision_ge (n1 := n1) (tailDims := tailDims) (j := j)
      (params := params) (η := η) hη (r := r) (p := p) hcol
  exact
    range_cjSliceLinear_le_of_cjGood_card_gt_half (n1 := n1) (tailDims := tailDims) (j := j)
      (params := params) (hsuf := hsuf) (r := r) (p := p) hgood_card_gt_half

end

end

end UniqueGames.ConstantRegime
