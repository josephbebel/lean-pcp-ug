import UniqueGames.ConstantRegime.Pinning.Near1.FromForcing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Defs

/-!
# ConstantRegime: component near-1 eigenvalue bounds for `muMix`

This file packages a basic consequence of the `muMix` eigenvalue decomposition:

* if `muMix` has a near-`1` eigenvalue at `r`, then each component (`P`, each `C_j`, and `B`)
  has a near-`1` eigenvalue at `r`, with a quantitative loss of a factor `d`.

These lemmas are bookkeeping (no forcing / rank arguments yet), but they are the bridge that lets
the later pinning proof reduce to analyzing components.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => Tensor (n1 :: tailDims)
local notation "d" => (tailDims.length + 1)
local notation "dR" => ((d : ℕ) : ℝ)

lemma invD_pos : (0 : ℝ) < (((1 : NNReal) / d : NNReal) : ℝ) := by
  -- `d = tailDims.length + 1` is positive.
  have hd : (0 : ℝ) < dR := by
    exact_mod_cast Nat.succ_pos tailDims.length
  -- Coerce to the standard `1 / d` expression.
  have hcoe : (((1 : NNReal) / d : NNReal) : ℝ) = (1 : ℝ) / d := by
    simp
  simpa [hcoe] using (one_div_pos.2 hd)

lemma muPEigenvalueMix_le_one (r : G1) :
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≤ (1 : ℝ) := by
  -- `muP` is a probability distribution, so eigenvalues are ≤ 1.
  have hμ :
      IsProbDist (G := G1) (muP (n1 := n1) (tailDims := tailDims)) := by
    simpa using (isProbDist_muP (n1 := n1) (tailDims := tailDims))
  simpa [muPEigenvalueMix, eigenMix] using
    (@cayleyEigenvalue_le_one G1
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
      (BpairMix (n1 := n1) (tailDims := tailDims))
      (μ := muP (n1 := n1) (tailDims := tailDims))
      hμ r)

lemma muBEigenvalueMix_le_one (r : G1) :
    muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≤ (1 : ℝ) := by
  have hμ :
      IsProbDist (G := G1) (muB (n1 := n1) (tailDims := tailDims)) := by
    simpa using (isProbDist_muB (n1 := n1) (tailDims := tailDims))
  simpa [muBEigenvalueMix, eigenMix] using
    (@cayleyEigenvalue_le_one G1
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
      (BpairMix (n1 := n1) (tailDims := tailDims))
      (μ := muB (n1 := n1) (tailDims := tailDims))
      hμ r)

lemma muCjEigenvalueMix_le_one (j : ℕ) (r : G1) :
    muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) j r ≤ (1 : ℝ) := by
  have hμ :
      IsProbDist (G := G1) (muCj (n1 := n1) (tailDims := tailDims) j) := by
    simpa using (isProbDist_muCj (n1 := n1) (tailDims := tailDims) j)
  simpa [muCjEigenvalueMix, eigenMix] using
    (@cayleyEigenvalue_le_one G1
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
      (BpairMix (n1 := n1) (tailDims := tailDims))
      (μ := muCj (n1 := n1) (tailDims := tailDims) j)
      hμ r)

lemma sum_muCjEigenvalueMix_le (r : G1) :
    (Finset.range (d - 2)).sum (fun k =>
        muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
      ≤
    ((d - 2 : ℕ) : ℝ) := by
  classical
  have hterm :
      ∀ k, k ∈ Finset.range (d - 2) →
        muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r ≤ (1 : ℝ) := by
    intro k hk
    exact muCjEigenvalueMix_le_one (n1 := n1) (tailDims := tailDims) (j := k + 2) r
  have :
      (Finset.range (d - 2)).sum (fun k =>
          muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
        ≤
      (Finset.range (d - 2)).sum (fun _k => (1 : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact hterm k hk
  -- `∑_{k < d-2} 1 = d-2`.
  simpa using this

lemma sum_muCjEigenvalueMix_le_sub (r : G1) (hd2 : 2 ≤ d) :
    (Finset.range (d - 2)).sum (fun k =>
        muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
      ≤
    dR - ((2 : ℕ) : ℝ) := by
  have hle := sum_muCjEigenvalueMix_le (n1 := n1) (tailDims := tailDims) (r := r)
  have hcast : ((d - 2 : ℕ) : ℝ) = dR - ((2 : ℕ) : ℝ) :=
    (Nat.cast_sub hd2 : ((d - 2 : ℕ) : ℝ) = dR - ((2 : ℕ) : ℝ))
  exact le_trans hle (le_of_eq hcast)

lemma sum_range_le_of_le_one {m : ℕ} (f : ℕ → ℝ) (hf : ∀ i < m, f i ≤ (1 : ℝ))
    (k : ℕ) (hk : k < m) :
    (Finset.range m).sum f ≤ f k + ((m - 1 : ℕ) : ℝ) := by
  classical
  have hk' : k ∈ Finset.range m := by
    simpa [Finset.mem_range] using hk
  -- Split off the `k`-term.
  rw [← Finset.add_sum_erase (s := Finset.range m) (f := f) hk']
  -- Bound the remaining sum termwise by `1`.
  have hrest :
      ((Finset.range m).erase k).sum f ≤ ((Finset.range m).erase k).sum (fun _i => (1 : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have himem : i ∈ Finset.range m := (Finset.mem_erase.1 hi).2
    have hil : i < m := by
      simpa [Finset.mem_range] using himem
    exact hf i hil
  -- Compute the constant sum as `m-1`.
  have hcard : ((Finset.range m).erase k).sum (fun _i => (1 : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
    have hcardNat : ((Finset.range m).erase k).card = m - 1 := by
      simpa using (Finset.card_erase_of_mem (s := Finset.range m) hk')
    -- Sum of `1` over a finset is its cardinality.
    simp [hcardNat]
  -- Finish.
  have := add_le_add_left hrest (f k)
  -- `f k + ∑ f ≤ f k + (m-1)`.
  simpa [hcard, add_assoc] using this

lemma mul_lt_mul_of_pos_left_real {a b c : ℝ} (hbc : b < c) (ha : 0 < a) :
    a * b < a * c := by
  have hsub : 0 < a * (c - b) := mul_pos ha (sub_pos.2 hbc)
  have hsub' : 0 < a * c - a * b := by
    simpa [mul_sub] using hsub
  exact (sub_pos.1 hsub')

theorem muPEigenvalueMix_ge_of_muMixEigenvalueMix_ge {τ : ℝ} (r : G1) (hd2 : 2 ≤ d)
    (h : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - dR * τ := by
  classical
  -- Use the decomposition of `muMix`'s eigenvalue.
  have hEq :=
    muMixEigenvalueMix_eq_invD_mul_componentSum (n1 := n1) (tailDims := tailDims) r
  -- Write `muMix = invD * S`.
  set invD : ℝ := (((1 : NNReal) / d : NNReal) : ℝ)
  set S : ℝ :=
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
      +
    (Finset.range (d - 2)).sum (fun k =>
      muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
      +
    muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r
  have hEq' :
      muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r = invD * S := by
    simp [invD, S, hEq]
  -- Contrapositive: if `P` dips below `1 - d τ`, then `muMix` dips below `1 - τ`.
  by_contra hP
  have hP' :
      muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r < 1 - dR * τ := by
    exact lt_of_not_ge hP
  have hB_le := muBEigenvalueMix_le_one (n1 := n1) (tailDims := tailDims) (r := r)
  have hC_le' := sum_muCjEigenvalueMix_le_sub (n1 := n1) (tailDims := tailDims) (r := r) hd2
  have hS_lt : S < dR * (1 - τ) := by
    -- `S < (1 - dτ) + (d-2) + 1 = d - dτ = d * (1-τ)`.
    -- We only need a coarse upper bound on the `C`-sum and on `B`.
    set bound : ℝ := ((1 - dR * τ) + (dR - ((2 : ℕ) : ℝ))) + (1 : ℝ)
    have hPC_lt :
        muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
            +
          (Finset.range (d - 2)).sum (fun k =>
            muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
          <
        (1 - dR * τ) + (dR - ((2 : ℕ) : ℝ)) := by
      exact add_lt_add_of_lt_of_le hP' hC_le'
    have hS_lt' :
        muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
            +
          (Finset.range (d - 2)).sum (fun k =>
            muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
            +
          muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r
          <
        bound := by
      have := add_lt_add_of_lt_of_le hPC_lt hB_le
      simpa [S, bound] using this
    have hbound : bound = dR * (1 - τ) := by
      simp [bound]
      ring
    exact lt_of_lt_of_eq hS_lt' hbound
  have hinvD : 0 < invD := by
    simpa [invD] using invD_pos (tailDims := tailDims)
  have hmuMix_lt : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r < 1 - τ := by
    -- Multiply the strict inequality on `S` by the positive scalar `invD = 1/d`.
    have hmul : invD * S < invD * (dR * (1 - τ)) := by
      exact mul_lt_mul_of_pos_left_real (a := invD) hS_lt hinvD
    have hright : invD * (dR * (1 - τ)) = 1 - τ := by
      calc
        invD * (dR * (1 - τ)) = ((tailDims.length + 1 : ℕ) : ℝ)⁻¹ * (((tailDims.length + 1 : ℕ) : ℝ) * (1 - τ)) := by
          simp [invD, div_eq_mul_inv]
        _ = (((tailDims.length + 1 : ℕ) : ℝ)⁻¹ * ((tailDims.length + 1 : ℕ) : ℝ)) * (1 - τ) := by
          simp [mul_assoc]
        _ = 1 - τ := by
          have hpos : (0 : ℝ) < (↑tailDims.length : ℝ) + 1 := by
            have : (0 : ℝ) < ((tailDims.length + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_pos tailDims.length
            simpa [Nat.cast_add, Nat.cast_one] using this
          have hne : (↑tailDims.length : ℝ) + 1 ≠ 0 := ne_of_gt hpos
          have h1 : ((↑tailDims.length : ℝ) + 1)⁻¹ * ((↑tailDims.length : ℝ) + 1) = (1 : ℝ) :=
            inv_mul_cancel₀ hne
          simp [h1]
    have : invD * S < 1 - τ := lt_of_lt_of_eq hmul hright
    simpa [hEq'] using this
  exact (not_lt_of_ge h) hmuMix_lt

theorem muBEigenvalueMix_ge_of_muMixEigenvalueMix_ge {τ : ℝ} (r : G1) (hd2 : 2 ≤ d)
    (h : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - dR * τ := by
  classical
  have hEq :=
    muMixEigenvalueMix_eq_invD_mul_componentSum (n1 := n1) (tailDims := tailDims) r
  set invD : ℝ := (((1 : NNReal) / d : NNReal) : ℝ)
  set S : ℝ :=
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
      +
    (Finset.range (d - 2)).sum (fun k =>
      muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
      +
    muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r
  have hEq' :
      muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r = invD * S := by
    simp [invD, S, hEq]
  by_contra hB
  have hB' :
      muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r < 1 - dR * τ := by
    exact lt_of_not_ge hB
  have hP_le := muPEigenvalueMix_le_one (n1 := n1) (tailDims := tailDims) (r := r)
  have hC_le' := sum_muCjEigenvalueMix_le_sub (n1 := n1) (tailDims := tailDims) (r := r) hd2
  have hS_lt : S < dR * (1 - τ) := by
    set bound : ℝ := ((1 : ℝ) + (dR - ((2 : ℕ) : ℝ))) + (1 - dR * τ)
    have hPC_le :
        muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
            +
          (Finset.range (d - 2)).sum (fun k =>
            muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
          ≤
        (1 : ℝ) + (dR - ((2 : ℕ) : ℝ)) := by
      exact add_le_add hP_le hC_le'
    have hS_lt' :
        muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
            +
          (Finset.range (d - 2)).sum (fun k =>
            muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
            +
          muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r
          <
        bound := by
      have := add_lt_add_of_le_of_lt hPC_le hB'
      simpa [S, bound] using this
    have hbound : bound = dR * (1 - τ) := by
      simp [bound]
      ring
    exact lt_of_lt_of_eq hS_lt' hbound
  have hinvD : 0 < invD := by
    simpa [invD] using invD_pos (tailDims := tailDims)
  have hmuMix_lt : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r < 1 - τ := by
    have hmul : invD * S < invD * (dR * (1 - τ)) := by
      exact mul_lt_mul_of_pos_left_real (a := invD) hS_lt hinvD
    have hright : invD * (dR * (1 - τ)) = 1 - τ := by
      calc
        invD * (dR * (1 - τ)) = ((tailDims.length + 1 : ℕ) : ℝ)⁻¹ * (((tailDims.length + 1 : ℕ) : ℝ) * (1 - τ)) := by
          simp [invD, div_eq_mul_inv]
        _ = (((tailDims.length + 1 : ℕ) : ℝ)⁻¹ * ((tailDims.length + 1 : ℕ) : ℝ)) * (1 - τ) := by
          simp [mul_assoc]
        _ = 1 - τ := by
          have hpos : (0 : ℝ) < (↑tailDims.length : ℝ) + 1 := by
            have : (0 : ℝ) < ((tailDims.length + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_pos tailDims.length
            simpa [Nat.cast_add, Nat.cast_one] using this
          have hne : (↑tailDims.length : ℝ) + 1 ≠ 0 := ne_of_gt hpos
          have h1 : ((↑tailDims.length : ℝ) + 1)⁻¹ * ((↑tailDims.length : ℝ) + 1) = (1 : ℝ) :=
            inv_mul_cancel₀ hne
          simp [h1]
    have : invD * S < 1 - τ := lt_of_lt_of_eq hmul hright
    simpa [hEq'] using this
  exact (not_lt_of_ge h) hmuMix_lt

theorem muCjEigenvalueMix_ge_of_muMixEigenvalueMix_ge {τ : ℝ} (r : G1) (k : ℕ) (hd3 : 3 ≤ d)
    (hk : k ∈ Finset.range (d - 2))
    (h : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r ≥ 1 - dR * τ := by
  classical
  have hEq :=
    muMixEigenvalueMix_eq_invD_mul_componentSum (n1 := n1) (tailDims := tailDims) r
  set invD : ℝ := (((1 : NNReal) / d : NNReal) : ℝ)
  set CS : ℝ :=
    (Finset.range (d - 2)).sum (fun i =>
      muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (i + 2) r)
  set S : ℝ :=
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r + CS + muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r
  have hEq' :
      muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r = invD * S := by
    simp [invD, CS, S, hEq, add_assoc]
  by_contra hCk
  have hCk' :
      muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r < 1 - dR * τ := by
    exact lt_of_not_ge hCk
  -- Bound the `C`-sum by `C_k + (d-3)`.
  have hklt : k < d - 2 := by
    simpa [Finset.mem_range] using hk
  have hCS_le :
      CS ≤ muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r + ((d - 3 : ℕ) : ℝ) := by
    -- Use `sum_range_le_of_le_one` with `m = d-2`.
    have hle1 : ∀ i < d - 2,
        muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (i + 2) r ≤ (1 : ℝ) := by
      intro i hi
      exact muCjEigenvalueMix_le_one (n1 := n1) (tailDims := tailDims) (j := i + 2) r
    have := sum_range_le_of_le_one (m := d - 2)
      (f := fun i => muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (i + 2) r)
      hle1 k hklt
    -- `m - 1 = d - 3`.
    simpa [CS, Nat.sub_sub, add_assoc, add_left_comm, add_comm] using this
  -- Bound `P` and `B` by `1`.
  have hP_le := muPEigenvalueMix_le_one (n1 := n1) (tailDims := tailDims) (r := r)
  have hB_le := muBEigenvalueMix_le_one (n1 := n1) (tailDims := tailDims) (r := r)
  have hS_lt : S < dR * (1 - τ) := by
    -- `S < 1 + (C_k + (d-3)) + 1`, and `C_k < 1 - dτ`.
    set bound : ℝ := (1 : ℝ) + ((1 - dR * τ) + ((d - 3 : ℕ) : ℝ)) + (1 : ℝ)
    have hCS_lt :
        CS < (1 - dR * τ) + ((d - 3 : ℕ) : ℝ) := by
      have hCk_add :
          muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r + ((d - 3 : ℕ) : ℝ)
            < (1 - dR * τ) + ((d - 3 : ℕ) : ℝ) := by
        have :=
          add_lt_add_left hCk' ((d - 3 : ℕ) : ℝ)
        simpa [add_comm, add_left_comm, add_assoc] using this
      exact lt_of_le_of_lt hCS_le hCk_add
    have hPC_lt :
        muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r + CS
          <
        (1 : ℝ) + ((1 - dR * τ) + ((d - 3 : ℕ) : ℝ)) := by
      exact add_lt_add_of_le_of_lt hP_le hCS_lt
    have hS_lt' :
        muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r + CS +
            muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r
          <
        bound := by
      have := add_lt_add_of_lt_of_le hPC_lt hB_le
      simpa [S, bound] using this
    have hcast3 : ((d - 3 : ℕ) : ℝ) = dR - ((3 : ℕ) : ℝ) :=
      (Nat.cast_sub hd3 : ((d - 3 : ℕ) : ℝ) = dR - ((3 : ℕ) : ℝ))
    have hbound : bound = dR * (1 - τ) := by
      -- Rewrite `d-3` in terms of `d` so `ring_nf` can finish.
      dsimp [bound]
      rw [hcast3]
      ring_nf
    exact lt_of_lt_of_eq hS_lt' hbound
  have hinvD : 0 < invD := by
    simpa [invD] using invD_pos (tailDims := tailDims)
  have hmuMix_lt : muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r < 1 - τ := by
    have hmul : invD * S < invD * (dR * (1 - τ)) := by
      exact mul_lt_mul_of_pos_left_real (a := invD) hS_lt hinvD
    have hright : invD * (dR * (1 - τ)) = 1 - τ := by
      calc
        invD * (dR * (1 - τ)) = ((tailDims.length + 1 : ℕ) : ℝ)⁻¹ * (((tailDims.length + 1 : ℕ) : ℝ) * (1 - τ)) := by
          simp [invD, div_eq_mul_inv]
        _ = (((tailDims.length + 1 : ℕ) : ℝ)⁻¹ * ((tailDims.length + 1 : ℕ) : ℝ)) * (1 - τ) := by
          simp [mul_assoc]
        _ = 1 - τ := by
          have hpos : (0 : ℝ) < (↑tailDims.length : ℝ) + 1 := by
            have : (0 : ℝ) < ((tailDims.length + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_pos tailDims.length
            simpa [Nat.cast_add, Nat.cast_one] using this
          have hne : (↑tailDims.length : ℝ) + 1 ≠ 0 := ne_of_gt hpos
          have h1 : ((↑tailDims.length : ℝ) + 1)⁻¹ * ((↑tailDims.length : ℝ) + 1) = (1 : ℝ) :=
            inv_mul_cancel₀ hne
          simp [h1]
    have : invD * S < 1 - τ := lt_of_lt_of_eq hmul hright
    simpa [hEq'] using this
  exact (not_lt_of_ge h) hmuMix_lt

end

end

end UniqueGames.ConstantRegime
