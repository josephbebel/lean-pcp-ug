import UniqueGames.ConstantRegime.Pinning.RankOne.LastTwoFactor
import UniqueGames.ConstantRegime.Pinning.TailForcing.Interface

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ConstantRegime: tail forcing for two factors (axiom-free)

For `dims = [m,n]`, the rank-one distribution is uniform on `u ⊗ v` and `pureBias [m,n] s`
equals the bilinear bias of the induced bilinear map `bilinOfTensor s`.

In particular, `pureBias [m,n] s` takes values in `{1, 1/2, 1/4, ...}`. Hence any lower bound
`pureBias [m,n] s ≥ 1 - ε0` with `ε0 < 1/2` forces `s = 0`, so the forcing submodule can be
taken to be `⊥`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section

variable {m n : ℕ}

local notation "dims2" => ([m, n] : List ℕ)
local notation "T2" => Tensor dims2

local notation "U" => Vec m
local notation "V" => Vec n

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupT2_TailTwo : AddCommGroup T2 :=
  UniqueGames.instAddCommGroupTensor (dims := dims2)
local instance instFintypeT2_TailTwo : Fintype T2 :=
  UniqueGames.instFintypeTensor (dims := dims2)
local instance instDecidableEqT2_TailTwo : DecidableEq T2 :=
  UniqueGames.instDecidableEqTensor (dims := dims2)
local instance instModuleT2_TailTwo : Module F2 T2 :=
  UniqueGames.instModuleTensor (dims := dims2)

local instance instAddCommGroupU_TailTwo : AddCommGroup U := by infer_instance
local instance instFintypeU_TailTwo : Fintype U := by infer_instance
local instance instDecidableEqU_TailTwo : DecidableEq U := by infer_instance
local instance instModuleU_TailTwo : Module F2 U := by infer_instance

local instance instAddCommGroupV_TailTwo : AddCommGroup V := by infer_instance
local instance instFintypeV_TailTwo : Fintype V := by infer_instance
local instance instDecidableEqV_TailTwo : DecidableEq V := by infer_instance
local instance instModuleV_TailTwo : Module F2 V := by infer_instance

-- Local basis vectors (to avoid importing `VecDualDot`, which conflicts with `HeadLiftEigen.dotLin`).
def basisVecU (i : Fin m) : U :=
  fun j : Fin m => if j = i then (1 : F2) else 0

def basisVecV (i : Fin n) : V :=
  fun j : Fin n => if j = i then (1 : F2) else 0

@[simp] lemma basisVecU_apply (i j : Fin m) :
    basisVecU (m := m) i j = if j = i then (1 : F2) else 0 := rfl

@[simp] lemma basisVecV_apply (i j : Fin n) :
    basisVecV (n := n) i j = if j = i then (1 : F2) else 0 := rfl

lemma bilinOfTensor_apply_basisVec_basisVec (s : T2) (i : Fin m) (j : Fin n) :
    bilinOfTensor (m := m) (n := n) s (basisVecU (m := m) i) (basisVecV (n := n) j) =
      s (i, (j, PUnit.unit)) := by
  classical
  -- Expand and note only the `(i,j)` term contributes.
  simp [bilinOfTensor, basisVecU, basisVecV, Finset.sum_ite_eq', Finset.mem_univ,
    mul_left_comm, mul_comm]

lemma bilinOfTensor_ne_zero_of_ne_zero (s : T2) (hs : s ≠ 0) :
    bilinOfTensor (m := m) (n := n) s ≠ 0 := by
  classical
  intro hβ
  -- Extract a nonzero coordinate of `s`.
  have hidx : ∃ idx : Idx dims2, s idx ≠ 0 := by
    by_contra h
    have hs0 : s = 0 := by
      funext idx
      have : ¬ s idx ≠ 0 := by
        intro hne
        exact h ⟨idx, hne⟩
      exact not_not.mp this
    exact hs hs0
  rcases hidx with ⟨idx, hne⟩
  rcases idx with ⟨i, ⟨j, _⟩⟩
  -- Evaluate at basis vectors to read off the `(i,j)` coordinate.
  have hval :
      bilinOfTensor (m := m) (n := n) s (basisVecU (m := m) i) (basisVecV (n := n) j) = 0 := by
    have := congrArg (fun β => β (basisVecU (m := m) i) (basisVecV (n := n) j)) hβ
    simpa using this
  have : s (i, (j, PUnit.unit)) = 0 := by
    simpa [bilinOfTensor_apply_basisVec_basisVec (m := m) (n := n) (s := s) (i := i) (j := j)] using hval
  exact hne this

lemma two_le_card_range_bilinOfTensor_of_ne_zero (s : T2) (hs : s ≠ 0) :
    2 ≤ Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) := by
  classical
  -- Find a nonzero element in the range by reading off a nonzero coefficient.
  have hidx : ∃ idx : Idx dims2, s idx ≠ 0 := by
    by_contra h
    have hs0 : s = 0 := by
      funext idx
      have : ¬ s idx ≠ 0 := by
        intro hne
        exact h ⟨idx, hne⟩
      exact not_not.mp this
    exact hs hs0
  rcases hidx with ⟨idx, hne⟩
  rcases idx with ⟨i, ⟨j, _⟩⟩
  let w : V →ₗ[F2] F2 :=
    bilinOfTensor (m := m) (n := n) s (basisVecU (m := m) i)
  have hwmem : w ∈ LinearMap.range (bilinOfTensor (m := m) (n := n) s) := by
    exact ⟨basisVecU (m := m) i, rfl⟩
  have hwne : w ≠ 0 := by
    intro hw0
    have :
        w (basisVecV (n := n) j) = 0 := by
      simp [hw0]
    have :
        s (i, (j, PUnit.unit)) = 0 := by
      -- Expand `w` and use the coordinate identity.
      simpa [w, bilinOfTensor_apply_basisVec_basisVec (m := m) (n := n) (s := s) (i := i) (j := j)] using this
    exact hne this
  -- Inject `Bool` into the range using `0` and `w`.
  have : Fintype ↥(LinearMap.range (bilinOfTensor (m := m) (n := n) s)) := Fintype.ofFinite _
  have hcard :
      Fintype.card Bool ≤ Fintype.card ↥(LinearMap.range (bilinOfTensor (m := m) (n := n) s)) := by
    classical
    refine Fintype.card_le_of_injective (f := fun b : Bool => ?_) ?_
    · refine if b then ⟨0, ?_⟩ else ⟨w, hwmem⟩
      exact ⟨0, by simp⟩
    · intro b₁ b₂ hb
      -- `true` maps to `0`, `false` maps to `w`.
      cases b₁ <;> cases b₂ <;> simp at hb <;> try rfl
      · -- `w = 0` contradiction
        exfalso
        exact hwne (congrArg Subtype.val hb)
      · -- `0 = w` contradiction
        exfalso
        exact hwne (congrArg Subtype.val hb.symm)
  have hcard' : 2 ≤ Fintype.card ↥(LinearMap.range (bilinOfTensor (m := m) (n := n) s)) := by
    -- `card Bool = 2`.
    simpa using hcard
  -- Convert `Fintype.card` to `Nat.card`.
  -- Use `Nat.card_eq_fintype_card` in the direction `Fintype.card = Nat.card`.
  let α := ↥(LinearMap.range (bilinOfTensor (m := m) (n := n) s))
  have hcardEq : Nat.card α = Fintype.card α := by
    simp
  -- rewrite the RHS of `hcard'`.
  have : 2 ≤ Nat.card α := by
    -- `hcard' : 2 ≤ Fintype.card α`
    -- replace `Fintype.card α` with `Nat.card α`.
    simpa [hcardEq] using hcard'
  simpa [α] using this

lemma pureBias_two_le_half_of_ne_zero (s : T2) (hs : s ≠ 0) :
    pureBias dims2 s ≤ (1 : ℝ) / 2 := by
  classical
  -- Rewrite `pureBias` as `1 / card(range)`.
  have hEq := pureBias_two_eq_inv_card_range (m := m) (n := n) (s := s)
  -- A nonzero tensor gives a range with at least two elements.
  have hcard : 2 ≤ Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) :=
    two_le_card_range_bilinOfTensor_of_ne_zero (m := m) (n := n) (s := s) hs
  have hcardR : (2 : ℝ) ≤ (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ) := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) < (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ) := by
    have : 0 < Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) := Nat.card_pos
    exact_mod_cast this
  -- `2 ≤ c` implies `1/c ≤ 1/2`.
  have hle : (1 : ℝ) / (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ) ≤
      (1 : ℝ) / 2 := by
    have : (1 : ℝ) / (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ) ≤
        (1 : ℝ) / (2 : ℝ) := by
      -- use monotonicity of `one_div` on positive reals
      exact one_div_le_one_div_of_le (by norm_num) hcardR
    simpa using this
  simpa [hEq] using hle

noncomputable def tailForcingParams_twoFactor_of_eps (ε0 : ℝ) (hε0 : 0 < ε0) (hε0' : ε0 < (1 : ℝ) / 2) :
    TailForcingParams dims2 where
  ε0 := ε0
  T := ⊥
  hε0 := hε0
  mem_of_high_bias := by
    intro s hs
    -- If `s ≠ 0` then `pureBias s ≤ 1/2`, contradicting `pureBias s ≥ 1 - ε0` with `ε0 < 1/2`.
    by_cases hsz : s = 0
    · subst hsz
      simp
    · have hle : pureBias dims2 s ≤ (1 : ℝ) / 2 :=
        pureBias_two_le_half_of_ne_zero (m := m) (n := n) (s := s) hsz
      have hgt : (1 : ℝ) / 2 < 1 - ε0 := by linarith
      have : (1 : ℝ) / 2 < pureBias dims2 s := lt_of_lt_of_le hgt hs
      have : False := (not_lt_of_ge hle) this
      exact False.elim this

end

end

end UniqueGames.ConstantRegime
