import UniqueGames.ConstantRegime.Pinning.Collision.PrefixPinningCj
import UniqueGames.ConstantRegime.Pinning.Collision.ProbBounds
import UniqueGames.Walk.WavgMarkov
import UniqueGames.Walk.MixedProb

/-!
# ConstantRegime: good prefixes from a near-1 `C_j` eigenvalue

This file packages the clean bookkeeping step used in the `C_j` analysis:

If the `C_j` component has a near-`1` eigenvalue at frequency `r`, then under the prefix sampling
(`p ∼ distRankOne` on the first `j-1` tail factors), the collision probability of the induced
pushforward distribution on `V1` is close to `1` for most prefixes.

Technically we record a Markov-style bound on the prefix mass of the "bad" set.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ} (j : ℕ)

local notation "k" => j - 1
local notation "prefDims" => tailDims.take k
local notation "sufDims" => tailDims.drop k

local notation "Pref" => Tensor prefDims
local notation "Suf" => Tensor sufDims
local notation "GT" => Tensor (n1 :: tailDims)
local notation "V1T" => Vec n1

-- Named instances to avoid cross-module global-name clashes.
local instance instFintypePref_GoodPrefixes : Fintype Pref := UniqueGames.instFintypeTensor (dims := prefDims)
local instance instDecidableEqPref_GoodPrefixes : DecidableEq Pref := UniqueGames.instDecidableEqTensor (dims := prefDims)

local instance instFintypeSuf_GoodPrefixes : Fintype Suf := UniqueGames.instFintypeTensor (dims := sufDims)
local instance instAddCommGroupSuf_GoodPrefixes : AddCommGroup Suf := UniqueGames.instAddCommGroupTensor (dims := sufDims)
local instance instDecidableEqSuf_GoodPrefixes : DecidableEq Suf := UniqueGames.instDecidableEqTensor (dims := sufDims)
local instance instModuleSuf_GoodPrefixes : Module F2 Suf := UniqueGames.instModuleTensor (dims := sufDims)

local instance instAddCommGroupV1T_GoodPrefixes : AddCommGroup V1T := by infer_instance
local instance instFintypeV1T_GoodPrefixes : Fintype V1T := by infer_instance
local instance instDecidableEqV1T_GoodPrefixes : DecidableEq V1T := by infer_instance
local instance instModuleV1T_GoodPrefixes : Module F2 V1T := by infer_instance

noncomputable def prefixCollision (r : GT) (p : Pref) : ℝ :=
  collisionProb (μ :=
    pushforward (μ := distRankOne (dims := sufDims))
      (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
        (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p))

lemma prefixCollision_le_one (r : GT) (p : Pref) :
    prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 := by
  classical
  -- The distribution inside `collisionProb` is a pushforward of `distRankOne`, hence a prob. dist.
  have hdist :
      IsProbDist (G := V1T)
        (pushforward (μ := distRankOne (dims := sufDims))
          (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
            (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)) := by
    -- `distRankOne` is a prob. dist, and pushforward preserves total mass.
    exact
      isProbDist_pushforward (A := Suf) (B := V1T)
        (μ := distRankOne (dims := sufDims))
        (hμ := isProbDist_distRankOne (dims := sufDims))
        (f := suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
          (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)
  -- Apply the general `collisionProb ≤ 1` lemma.
  simpa [prefixCollision] using
    (collisionProb_le_one_of_isProbDist (G := V1T)
      (μ :=
        pushforward (μ := distRankOne (dims := sufDims))
          (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
            (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p))
      hdist)

theorem badPrefixMass_le_of_muCj_eigen_ge
    (r : GT) {η δ : ℝ} (hδ : 0 < δ)
    (havg :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        ≥ 1 - η) :
    wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
        if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0)
      ≤
    η / δ := by
  classical
  -- Rewrite the `C_j` eigenvalue as a prefix average of collision probabilities.
  have hEq :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        =
      wavg (μ := distRankOne (dims := prefDims))
        (prefixCollision (n1 := n1) (tailDims := tailDims) j r) := by
    change cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        =
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
        collisionProb (μ :=
          pushforward (μ := distRankOne (dims := sufDims))
            (suffixContractOf (n1 := n1) (tailDims := tailDims) (j := j)
              (pref_append_suf_eq_tail (tailDims := tailDims) (j := j)) r p)))
    exact cayleyEigenvalueGT_muCj_eq_wavg_prefix_collision
      (n1 := n1) (tailDims := tailDims) (j := j) r
  have hprob : IsProbDist (G := Pref) (distRankOne (dims := prefDims)) :=
    isProbDist_distRankOne (dims := prefDims)
  have havg' :
      wavg (μ := distRankOne (dims := prefDims))
          (prefixCollision (n1 := n1) (tailDims := tailDims) j r)
        ≥ 1 - η := by
    -- Transport `havg` across `hEq`.
    simpa [hEq] using havg
  -- Apply the generic Markov bound on `wavg`.
  exact
    wavg_indicator_le_div_of_wavg_ge (A := Pref)
      (μ := distRankOne (dims := prefDims)) hprob
      (f := prefixCollision (n1 := n1) (tailDims := tailDims) j r)
      (hf_le_one := prefixCollision_le_one (n1 := n1) (tailDims := tailDims) (j := j) (r := r))
      (η := η) (δ := δ) hδ havg'

theorem exists_prefix_prefixCollision_gt_of_muCj_eigen_ge
    (r : GT) {η δ : ℝ} (hδ : 0 < δ) (hηδ : η < δ)
    (havg :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        ≥ 1 - η) :
    ∃ p : Pref, prefixCollision (n1 := n1) (tailDims := tailDims) j r p > 1 - δ := by
  classical
  have hbad :
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
          if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0)
        ≤
      η / δ :=
    badPrefixMass_le_of_muCj_eigen_ge (n1 := n1) (tailDims := tailDims) (j := j)
      (r := r) (η := η) (δ := δ) hδ havg
  have hprob : IsProbDist (G := Pref) (distRankOne (dims := prefDims)) :=
    isProbDist_distRankOne (dims := prefDims)
  have hconst : wavg (μ := distRankOne (dims := prefDims)) (fun _p : Pref => (1 : ℝ)) = 1 := by
    -- use the helper from `WavgMarkov`
    simpa using (wavg_const_one (A := Pref) (μ := distRankOne (dims := prefDims)) hprob)
  -- If all prefixes were bad, the indicator would be identically `1`, contradicting `hbad < 1`.
  by_contra hnone
  have hall_bad : ∀ p : Pref, prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ := by
    intro p
    by_contra hp
    exact hnone ⟨p, lt_of_not_ge hp⟩
  have hind_one :
      (fun p : Pref =>
          if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0)
        =
      fun _p : Pref => (1 : ℝ) := by
    funext p
    simp [hall_bad p]
  have hbad_eq_one :
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
          if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0)
        = 1 := by
    simp [hind_one, hconst]
  have hlt1 : (η / δ : ℝ) < 1 := by
    have : η / δ < δ / δ := by
      exact (div_lt_div_of_pos_right hηδ hδ)
    simpa [div_self (ne_of_gt hδ)] using this
  have : (1 : ℝ) ≤ η / δ := by
    -- `hbad` together with `hbad_eq_one`
    simpa [hbad_eq_one] using hbad
  exact (not_lt_of_ge this) hlt1

theorem goodPrefixMass_gt_half_of_muCj_eigen_ge
    (r : GT) {η δ : ℝ} (hδ : 0 < δ) (hη : η < δ / 2)
    (havg :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        ≥ 1 - η) :
    (1 : ℝ) / 2 <
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
        if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (0 : ℝ) else 1) := by
  classical
  -- Bad mass bound.
  have hbad :
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
          if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0)
        ≤
      η / δ :=
    badPrefixMass_le_of_muCj_eigen_ge (n1 := n1) (tailDims := tailDims) (j := j)
      (r := r) (η := η) (δ := δ) hδ havg
  have hprob : IsProbDist (G := Pref) (distRankOne (dims := prefDims)) :=
    isProbDist_distRankOne (dims := prefDims)
  -- Express good mass as `1 - bad mass`.
  have hgood_eq :
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
          if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (0 : ℝ) else 1)
        =
      (1 : ℝ) -
        wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
          if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0) := by
    -- `good = 1 - bad`, then use linearity of `wavg`.
    have hind :
        (fun p : Pref =>
            if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (0 : ℝ) else 1)
          =
        fun p : Pref =>
          (1 : ℝ) -
            (if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0) := by
      funext p
      by_cases hp :
          prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ <;> simp [hp]
    -- Now push through `wavg`.
    simpa [hind] using
      (wavg_one_sub_eq_one_sub_wavg (A := Pref) (μ := distRankOne (dims := prefDims)) hprob
        (fun p : Pref =>
          if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0))
  -- Turn `η < δ/2` into `η/δ < 1/2`.
  have hηδ' : η / δ < (1 : ℝ) / 2 := by
    have : η / δ < (δ / 2) / δ := (div_lt_div_of_pos_right hη hδ)
    have hδsimp : (δ / 2) / δ = (1 : ℝ) / 2 := by
      -- `(δ/2)/δ = 1/2` since `δ ≠ 0`.
      have hδ0 : (δ : ℝ) ≠ 0 := ne_of_gt hδ
      -- Work in `ℝ` with commutativity/associativity so `simp` can cancel `δ * δ⁻¹`.
      simp only [div_eq_mul_inv, mul_comm, ne_eq, hδ0, not_false_eq_true, inv_mul_cancel_left₀,
        one_mul]
    simpa [hδsimp] using this
  -- Conclude: `goodMass = 1 - badMass > 1 - 1/2 = 1/2`.
  -- Cleanup: just use `hgood_eq` and `hηδ'`.
  have hhalf : (1 : ℝ) / 2 < (1 : ℝ) - (η / δ) := by linarith [hηδ']
  have hgood_ge : (1 : ℝ) - (η / δ) ≤
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
        if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (0 : ℝ) else 1) := by
    -- from `hbad` and `hgood_eq`
    have : (1 : ℝ) - (η / δ) ≤ (1 : ℝ) -
        wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
          if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - δ then (1 : ℝ) else 0) := by
      exact sub_le_sub_left hbad _
    simpa [hgood_eq] using this
  exact lt_of_lt_of_le hhalf hgood_ge

/-!
### Quantitative "many good prefixes" corollary

This is the common instantiation of the Markov bound with `δ = sqrt η`, giving a `sqrt`-loss.
-/

theorem badPrefixMass_le_sqrt_of_muCj_eigen_ge
    (r : GT) {η : ℝ} (hη : 0 < η)
    (havg :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        ≥ 1 - η) :
    wavg (μ := distRankOne (dims := prefDims)) (fun p : Pref =>
        if prefixCollision (n1 := n1) (tailDims := tailDims) j r p ≤ 1 - Real.sqrt η then (1 : ℝ) else 0)
      ≤
    Real.sqrt η := by
  classical
  have hδ : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hbad :=
    badPrefixMass_le_of_muCj_eigen_ge (n1 := n1) (tailDims := tailDims) (j := j)
      (r := r) (η := η) (δ := Real.sqrt η) hδ havg
  -- Simplify `η / sqrt η = sqrt η`.
  have hsqrt_ne : (Real.sqrt η : ℝ) ≠ 0 := ne_of_gt hδ
  have hsqrt : η / Real.sqrt η = Real.sqrt η := by
    -- Multiply both sides by `sqrt η`.
    apply (div_eq_iff hsqrt_ne).2
    -- `η = sqrt η * sqrt η`.
    simp only [Real.mul_self_sqrt (le_of_lt hη)]
  simpa [hsqrt] using hbad

end

end

end UniqueGames.ConstantRegime
