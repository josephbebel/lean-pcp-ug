import UniqueGames.ConstantRegime.Pinning.Near1.ComponentReductions
import UniqueGames.ConstantRegime.Pinning.Near1.MuPPinning
import UniqueGames.ConstantRegime.Pinning.Near1.CjGoodPrefixes
import UniqueGames.ConstantRegime.Pinning.Collision.CjFromTailForcing
import UniqueGames.ConstantRegime.Pinning.Collision.PrefixGoodPrefixes

import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-!
# ConstantRegime: triangular pinning constraints from a near-`1` lazy eigenvalue

This file derives triangular range constraints under local tail-forcing hypotheses.

Concretely, a near-`1` eigenvalue for the lazy mixed walk implies:

* (P-step) `range (contractHeadLinear r) ≤ T` for the tail forcing submodule on the full tail;
* (Cj-step) for each `C_j` component, there exists a prefix `p` such that
  `range (cjSliceLinear j r p) ≤ T` for the suffix forcing submodule.

These range constraints do not themselves establish a near-`1` spectrum cover by dictator
subspaces; such a cover is a separate hypothesis in the pinning reduction.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => Tensor (n1 :: tailDims)
local notation "d" => (tailDims.length + 1)
local notation "dR" => ((d : ℕ) : ℝ)

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupG1_Triangular : AddCommGroup G1 :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeG1_Triangular : Fintype G1 :=
  UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqG1_Triangular : DecidableEq G1 :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleG1_Triangular : Module F2 G1 :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local notation "V1T" => Vec n1

lemma drop_sufDims_ne_nil_of_mem_range (k : ℕ) (hk : k ∈ Finset.range (d - 2)) :
    tailDims.drop (k + 1) ≠ [] := by
  classical
  -- `k ∈ range(d-2)` means `k < d-2 = tailDims.length - 1`, hence `k+1 < tailDims.length`.
  have hklt : k < d - 2 := by
    simpa [Finset.mem_range] using hk
  have hklt' : k < tailDims.length - 1 := by
    -- Here `d = tailDims.length + 1` is just notation, so `hklt` already expands to
    -- `k < (tailDims.length + 1) - 2`, which simplifies to `k < tailDims.length - 1`.
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hklt
  have hk1lt : k + 1 < tailDims.length := by
    -- `k < n-1` implies `k+1 < n`.
    exact Nat.succ_lt_of_lt_pred hklt'
  -- If `drop (k+1) = []`, then `length ≤ k+1`, contradiction.
  intro hdrop
  have hlen : tailDims.length - (k + 1) = 0 := by
    -- `length (drop n l) = length l - n`, so `drop n l = []` forces `length l - n = 0`.
    simpa [List.length_drop] using congrArg List.length hdrop
  have hle : tailDims.length ≤ k + 1 :=
    (Nat.sub_eq_zero_iff_le).1 hlen
  exact (Nat.not_le_of_lt hk1lt) hle

theorem range_contractHeadLinear_le_of_muEigenvalue_ge
    (params : TailForcingParams tailDims)
    {τ : ℝ} (hd2 : 2 ≤ d)
    (hτ : dR * (2 * τ) < params.ε0 / 2)
    (r : G1)
    (h : muEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) ≤ params.T := by
  simpa using
    (range_contractHeadLinear_le_of_muEigenvalueMix_ge (n1 := n1) (tailDims := tailDims)
      (params := params) (τ := τ) hd2 hτ r h)

theorem exists_prefix_range_cjSliceLinear_le_of_muEigenvalue_ge
    (k : ℕ) (hk : k ∈ Finset.range (d - 2))
    (params : TailForcingParams (tailDims.drop (k + 1)))
    {τ : ℝ} (hd3 : 3 ≤ d)
    (hτ : dR * (2 * τ) < params.ε0 / 4)
    (r : G1)
    (h : muEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    ∃ p : Tensor (tailDims.take (k + 1)),
      LinearMap.range
          (cjSliceLinear (n1 := n1) (tailDims := tailDims) (k + 2) r p) ≤
        params.T := by
  classical
  -- Abbreviate `j = k + 2`.
  set j : ℕ := k + 2
  have hsuf : tailDims.drop (j - 1) ≠ [] := by
    -- `j - 1 = k + 1`.
    have : j - 1 = k + 1 := by
      simp [j]
    simpa [this, j] using drop_sufDims_ne_nil_of_mem_range (tailDims := tailDims) (k := k) hk
  -- Component reduction: lazy near-`1` ⇒ `C_j` near-`1`.
  have hCj :
      muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) j r ≥ 1 - dR * (2 * τ) := by
    -- `muCjEigenvalueMix` in this file is defined in `Near1PinningFromForcing` and used in
    -- `Near1PinningComponentReductions`.
    have hk' : k ∈ Finset.range (d - 2) := hk
    simpa [j] using
      (muCjEigenvalueMix_ge_of_muEigenvalueMix_ge (n1 := n1) (tailDims := tailDims)
        (τ := τ) (r := r) (k := k) hd3 hk' h)
  -- Transport to the `cayleyEigenvalueGT` form expected by `PrefixCollisionGoodPrefixes`.
  have hCj' :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        ≥
      1 - dR * (2 * τ) := by
    simpa [muCjEigenvalueMix_eq_cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims) (j := j) (r := r)] using
      hCj
  -- Choose `δ = ε0 / 4` to fit the `CjPinningFromTailForcing` threshold.
  set δ : ℝ := params.ε0 / 4
  have hδpos : 0 < δ := by
    have hε : 0 < params.ε0 := params.hε0
    have hrat : 0 < (1 : ℝ) / 4 := by norm_num
    have : 0 < params.ε0 * ((1 : ℝ) / 4) := mul_pos hε hrat
    simpa [δ, div_eq_mul_inv, mul_assoc] using this
  have hηδ : dR * (2 * τ) < δ := by
    simpa [δ] using hτ
  -- Existence of a good prefix with collision `> 1 - δ`.
  have hexists :
      ∃ p : Tensor (tailDims.take (j - 1)),
        prefixCollision (n1 := n1) (tailDims := tailDims) j r p > 1 - δ := by
    -- Apply the generic `exists_prefix` lemma to the `cayleyEigenvalueGT` eigenvalue.
    exact
      (exists_prefix_prefixCollision_gt_of_muCj_eigen_ge (n1 := n1) (tailDims := tailDims) (j := j)
        (r := r) (η := dR * (2 * τ)) (δ := δ) hδpos hηδ hCj')
  rcases hexists with ⟨p, hp⟩
  -- Convert strict `>` into the `≥` form used by `range_cjSliceLinear_le_of_prefixCollision_ge`.
  have hcol : (1 : ℝ) - δ ≤ prefixCollision (n1 := n1) (tailDims := tailDims) j r p :=
    le_of_lt hp
  -- Show `δ < ε0 / 2` to feed into `CjPinningFromTailForcing`.
  have hδ_lt : δ < params.ε0 / 2 := by
    have hε : 0 < params.ε0 := params.hε0
    -- `a / 4 < a / 2` for `a > 0` since `2 < 4`.
    simpa [δ] using
      (div_lt_div_of_pos_left (a := params.ε0) (b := (4 : ℝ)) (c := (2 : ℝ))
        hε (show (0 : ℝ) < (2 : ℝ) by norm_num) (show (2 : ℝ) < (4 : ℝ) by norm_num))
  -- Apply the deterministic `prefixCollision ≥ 1 - δ` ⇒ `range ≤ T` lemma.
  refine ⟨?_, ?_⟩
  · -- `p` already has the right type after rewriting `j - 1 = k + 1`.
    have : j - 1 = k + 1 := by simp [j]
    -- `Tensor (tailDims.take (j-1))` is definally the same as `Tensor (tailDims.take (k+1))`.
    simpa [this, j] using p
  · have : j - 1 = k + 1 := by simp [j]
    -- `sufDims = drop (j-1)` matches the `params` type by construction.
    have hparams : tailDims.drop (j - 1) = tailDims.drop (k + 1) := by
      simp [this]
    -- Use `hparams` only to rewrite the statement to match the `params` binder.
    -- The actual pinning lemma is already stated with `sufDims := drop (j-1)`.
    -- Build the range bound and then rewrite `j` back to `k+2`.
    have hrange :
        LinearMap.range (cjSliceLinear (n1 := n1) (tailDims := tailDims) j r p) ≤ params.T := by
      -- `δ < ε0/2` is exactly the `hη` requirement, with `η := δ`.
      -- Also note: the `params` binder already has `sufDims = drop (k+1) = drop (j-1)`.
      have hη' : δ < params.ε0 / 2 := hδ_lt
      -- Use `hsuf` to discharge the nonempty-suffix hypothesis.
      -- The `params` type is definitional; no rewriting is needed.
      simpa [j, δ] using
        (range_cjSliceLinear_le_of_prefixCollision_ge (n1 := n1) (tailDims := tailDims) (j := j)
          (params := params) (hsuf := by
            -- `hsuf : drop (j-1) ≠ []` as required.
            simpa using hsuf)
          (η := δ) (hη := hη') (r := r) (p := p) (hcol := by
            simpa [j] using hcol))
    -- Finally, rewrite `j` and `j-1` back into `k+2` / `k+1` in the statement.
    simpa [j] using hrange

end

end

end UniqueGames.ConstantRegime
