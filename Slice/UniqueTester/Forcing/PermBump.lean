import Slice.PermAction
import Slice.BlockBump.Defs
import Slice.Restrict  -- for conditionalMean / indicatorRestrictAt equality if needed

/-!
# Permutation Equivariance of Bump Conditions

This file establishes that singleton bump conditions are equivariant under
coordinate permutations. If a family `U` has a singleton bump, then so does
any permuted family `sigma * U`, and vice versa.

## Main Results

* `mean_indicator_perm_invariant`: The mean of an indicator is invariant under permuting the family.
* `conditionalMean_indicator_perm`: Conditional means transform equivariantly under permutations.
* `hasSingletonBump_equivariant`: Singleton bumps are preserved by coordinate permutations.

## Mathematical Context

These results justify working with arbitrary representative families: if we can find
a singleton bump in any permuted version, we can translate back to find one in the
original family.
-/

open Finset

namespace Slice.UniqueTester
open Probability

variable {n r : ℕ}

/-- **Permuted family.** Apply a coordinate permutation `sigma` to every slice in `U`. -/
def permuteFamily (σ : Equiv.Perm (Fin n)) (U : Finset (Slice n r)) :
    Finset (Slice n r) :=
  U.image (permOnSlice σ)

/-- **Inverse composition identity.** `sigma^{-1}(sigma(S)) = S` for slices. -/
@[simp]
lemma permOnSlice_symm_apply (σ : Equiv.Perm (Fin n)) (S : Slice n r) :
  permOnSlice σ.symm (permOnSlice σ S) = S := by
  classical
  ext i
  simp only [permOnSlice, Finset.mem_image]
  constructor
  · intro ⟨j, ⟨k, hk, hjk⟩, hij⟩
    have h1 : σ.symm j = k := by simp [← hjk]
    have h2 : i = σ.symm j := by simp [← hij]
    rw [h2, h1]
    exact hk
  · intro hi
    use σ i
    constructor
    · use i, hi
    · simp

@[simp]
lemma permOnSlice_apply_symm (σ : Equiv.Perm (Fin n)) (S : Slice n r) :
  permOnSlice σ (permOnSlice σ.symm S) = S := by
  classical
  ext i
  simp only [permOnSlice, Finset.mem_image]
  constructor
  · intro ⟨j, ⟨k, hk, hjk⟩, hij⟩
    have h1 : σ j = k := by simp [← hjk]
    have h2 : i = σ j := by simp [← hij]
    rw [h2, h1]
    exact hk
  · intro hi
    use σ.symm i
    constructor
    · use i, hi
    · simp

lemma permOnSlice_injective (σ : Equiv.Perm (Fin n)) :
  Function.Injective (permOnSlice (n:=n) (r:=r) σ) := by
  intro S T hST
  have : permOnSlice σ.symm (permOnSlice σ S)
        = permOnSlice σ.symm (permOnSlice σ T) := by
    rw [hST]
  simp at this
  exact this

/-- **Mean invariance under permutation.**

The mean of an indicator is unchanged when the family is permuted by `sigma`. -/
lemma mean_indicator_perm_invariant
  (σ : Equiv.Perm (Fin n)) (U : Finset (Slice n r)) :
  mean (indicator (permuteFamily σ U))
    = mean (indicator U) := by
  classical
  -- Define the Equiv on slices
  let σ_slice : Equiv.Perm (Slice n r) := {
    toFun := permOnSlice σ
    invFun := permOnSlice σ.symm
    left_inv := by intro; simp
    right_inv := by intro; simp
  }
  -- indicator (Uσ) equals indicator U ∘ permOnSlice σ⁻¹
  have hcomp :
    indicator (permuteFamily σ U)
      = fun S : Slice n r =>
          indicator U (permOnSlice σ.symm S) := by
    funext S
    simp only [indicator, permuteFamily, Finset.mem_image]
    -- S ∈ image(U,σ) iff ∃ T ∈ U with σ·T = S iff σ⁻¹·S ∈ U
    have key : (∃ a ∈ U, permOnSlice σ a = S) ↔ (permOnSlice σ.symm S ∈ U) := by
      constructor
      · intro ⟨T, hT, hTS⟩
        have : permOnSlice σ.symm S = T := by
          rw [← hTS]; simp
        rw [this]
        exact hT
      · intro hS
        use permOnSlice σ.symm S, hS
        simp
    by_cases h : (∃ a ∈ U, permOnSlice σ a = S)
    · rw [ite_eq_left h, ite_eq_left (key.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hn => h (key.mpr hn))]
  -- Use permutation invariance
  -- havg says: E[fun S => indicator U (σ_slice S)] = E[indicator U]
  -- and σ_slice = permOnSlice σ, so this is exactly what we need
  have havg : avg (fun S : Slice n r => indicator U (permOnSlice σ S))
              = avg (indicator U) := by
    exact avg_perm_invariant (α := Slice n r) (σ := σ_slice) (f := indicator U)
  -- But we need it for σ.symm, so apply to σ.symm instead
  have havg' : avg (fun S : Slice n r => indicator U (permOnSlice σ.symm S))
              = avg (indicator U) := by
    let σ_slice' : Equiv.Perm (Slice n r) := {
      toFun := permOnSlice σ.symm
      invFun := permOnSlice σ
      left_inv := by intro; simp
      right_inv := by intro; simp
    }
    exact avg_perm_invariant (α := Slice n r) (σ := σ_slice') (f := indicator U)
  unfold mean
  rw [hcomp]
  exact havg'

/-- **Equivariant transport of conditional means.**

Conditional means transform contravariantly: `alpha_j(sigma * U) = alpha_{sigma^{-1}(j)}(U)`. -/
lemma conditionalMean_indicator_perm
  (σ : Equiv.Perm (Fin n)) (U : Finset (Slice n r)) (j : Fin n) :
  conditionalMean (indicator (permuteFamily σ U)) j
    =
  conditionalMean (indicator U) (σ.symm j) := by
  classical
  by_cases hr : r = 0
  · -- When r = 0, conditional mean is 0
    simp [conditionalMean, hr]
  · -- When r > 0
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    -- Define the Equiv on slices
    let σ_slice : Equiv.Perm (Slice n r) := {
      toFun := permOnSlice σ
      invFun := permOnSlice σ.symm
      left_inv := by intro; simp
      right_inv := by intro; simp
    }
    -- Indicator composition
    have hind :
      indicator (permuteFamily σ U)
        = fun S : Slice n r =>
            indicator U (permOnSlice σ.symm S) := by
      funext S
      simp only [indicator, permuteFamily, Finset.mem_image]
      have key : (∃ a ∈ U, permOnSlice σ a = S) ↔ (permOnSlice σ.symm S ∈ U) := by
        constructor
        · intro ⟨T, hT, hTS⟩
          have : permOnSlice σ.symm S = T := by
            rw [← hTS]; simp
          rw [this]
          exact hT
        · intro hS
          use permOnSlice σ.symm S, hS
          simp
      by_cases h : (∃ a ∈ U, permOnSlice σ a = S)
      · rw [ite_eq_left h, ite_eq_left (key.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun hn => h (key.mpr hn))]
    -- Membership transport
    have hmem : ∀ S : Slice n r, (j ∈ S.1) ↔ (σ.symm j ∈ (permOnSlice σ.symm S).1) := by
      intro S
      simp [permOnSlice_mem]
    -- Rewrite both conditional means
    rw [conditionalMean_wellDefined hr_pos, conditionalMean_wellDefined hr_pos]
    congr 1
    -- Now prove avg equality
    have havg : avg (fun S : Slice n r =>
        if j ∈ S.1 then indicator (permuteFamily σ U) S else 0)
      = avg (fun S : Slice n r =>
        if σ.symm j ∈ S.1 then indicator U S else 0) := by
      -- Rewrite LHS using hind and hmem
      have : (fun S : Slice n r =>
          if j ∈ S.1 then indicator (permuteFamily σ U) S else 0)
        = (fun S : Slice n r =>
          if σ.symm j ∈ (permOnSlice σ.symm S).1
          then indicator U (permOnSlice σ.symm S)
          else 0) := by
        funext S
        rw [hind]
        by_cases h : j ∈ S.1
        · rw [ite_eq_left h]
          have : σ.symm j ∈ (permOnSlice σ.symm S).1 := (hmem S).mp h
          rw [ite_eq_left this]
        · rw [ite_eq_right h]
          have : σ.symm j ∉ (permOnSlice σ.symm S).1 := fun hn => h ((hmem S).mpr hn)
          rw [ite_eq_right this]
      rw [this]
      -- Apply avg_perm_invariant for σ_slice.symm
      let σ_slice' : Equiv.Perm (Slice n r) := {
        toFun := permOnSlice σ.symm
        invFun := permOnSlice σ
        left_inv := by intro; simp
        right_inv := by intro; simp
      }
      exact avg_perm_invariant (α := Slice n r) (σ := σ_slice')
                (f := fun S => if σ.symm j ∈ S.1 then indicator U S else 0)
    exact havg

/-- **Equivariance of singleton bumps.**

A singleton bump exists for `U` iff it exists for the permuted family `sigma * U`,
with the same parameters `(c_0, mu)`. This allows working with any convenient
coordinate system. -/
lemma hasSingletonBump_equivariant
  (σ : Equiv.Perm (Fin n))
  (U : Finset (Slice n r))
  (c₀ μ : ℝ) :
  hasSingletonBump (permuteFamily σ U) c₀ μ
  ↔ hasSingletonBump U c₀ μ := by
  classical
  -- Unfold the definition and use the conditional-mean transport
  simp only [hasSingletonBump]
  constructor
  · intro ⟨j, hj⟩
    -- Set i := σ⁻¹ j
    use σ.symm j
    -- conditionalMean(σ·U, j) = conditionalMean(U, σ⁻¹ j)
    have heq := conditionalMean_indicator_perm (σ := σ) (U := U) (j := j)
    rw [heq] at hj
    exact hj
  · intro ⟨i, hi⟩
    -- Push the index forward by σ
    use σ i
    have heq := conditionalMean_indicator_perm (σ := σ) (U := U) (j := σ i)
    -- heq says: conditionalMean (indicator (permuteFamily σ U)) (σ i) = conditionalMean (indicator U) (σ.symm (σ i))
    -- We know σ.symm (σ i) = i, so RHS = conditionalMean (indicator U) i
    have hσ : σ.symm (σ i) = i := by simp
    rw [hσ] at heq
    -- Now heq : conditionalMean (indicator (permuteFamily σ U)) (σ i) = conditionalMean (indicator U) i
    -- We need: (1 + c₀) * μ < conditionalMean (indicator (permuteFamily σ U)) (σ i)
    rw [heq]
    exact hi

end Slice.UniqueTester
