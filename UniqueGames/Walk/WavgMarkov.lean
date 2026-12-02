import Boolean.FiniteGroup.Cayley
import UniqueGames.Walk.Lazy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Markov-style bounds for `wavg`

If `μ : A → NNReal` is a probability distribution (`IsProbDist μ`) and `f : A → ℝ` satisfies
`f ≤ 1`, then a lower bound on `wavg μ f` implies an upper bound on the `μ`-mass of the set where
`f` is noticeably below `1`.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section

variable {A : Type*} [Fintype A]
variable (μ : A → NNReal)

lemma wavg_const_one (hμ : IsProbDist (G := A) μ) :
    wavg (μ := μ) (fun _a : A => (1 : ℝ)) = 1 := by
  classical
  unfold wavg
  calc
    (∑ a : A, (μ a : ℝ) * (1 : ℝ)) = ∑ a : A, (μ a : ℝ) := by simp
    _ = 1 := by simpa [IsProbDist] using hμ

lemma wavg_one_sub_eq_one_sub_wavg (hμ : IsProbDist (G := A) μ) (f : A → ℝ) :
    wavg (μ := μ) (fun a : A => (1 : ℝ) - f a) = (1 : ℝ) - wavg (μ := μ) f := by
  classical
  unfold wavg
  -- Distribute the sum and use `∑ μ = 1`.
  have hsum :
      (∑ a : A, (μ a : ℝ) * ((1 : ℝ) - f a))
        =
      (∑ a : A, (μ a : ℝ) * (1 : ℝ)) - (∑ a : A, (μ a : ℝ) * f a) := by
    simp [mul_sub, Finset.sum_sub_distrib]
  -- `∑ (μ a) * 1 = ∑ μ a = 1`.
  have hone : (∑ a : A, (μ a : ℝ) * (1 : ℝ)) = 1 := by
    simpa [mul_one, IsProbDist] using hμ
  calc
    (∑ a : A, (μ a : ℝ) * ((1 : ℝ) - f a))
        = (∑ a : A, (μ a : ℝ) * (1 : ℝ)) - (∑ a : A, (μ a : ℝ) * f a) := hsum
    _ = 1 - (∑ a : A, (μ a : ℝ) * f a) := by rw [hone]

/-- Markov's inequality for the deficit `1 - f`: if `μ` is a probability distribution, `f ≤ 1`,
`0 < δ` and `wavg μ f ≥ 1 - η`, then the `μ`-mass of `{a | f a ≤ 1 - δ}` is at most `η / δ`. -/
theorem wavg_indicator_le_div_of_wavg_ge
    (hμ : IsProbDist (G := A) μ)
    (f : A → ℝ)
    (hf_le_one : ∀ a : A, f a ≤ 1)
    {η δ : ℝ}
    (hδ : 0 < δ)
    (havg : wavg (μ := μ) f ≥ 1 - η) :
    wavg (μ := μ) (fun a : A => if f a ≤ 1 - δ then (1 : ℝ) else 0) ≤ η / δ := by
  classical
  -- Let `deficit a := 1 - f a`.
  let deficit : A → ℝ := fun a : A => (1 : ℝ) - f a
  have hdef_nonneg : ∀ a : A, 0 ≤ deficit a := by
    intro a
    have : 0 ≤ (1 : ℝ) - f a := by linarith [hf_le_one a]
    simpa [deficit] using this
  -- Define the bad set.
  let bad : Finset A := Finset.univ.filter fun a : A => f a ≤ 1 - δ
  -- On `bad`, the deficit is at least `δ`.
  have hδ_le_def : ∀ a : A, a ∈ bad → δ ≤ deficit a := by
    intro a ha
    have ha' : f a ≤ 1 - δ := (Finset.mem_filter.1 ha).2
    have : δ ≤ (1 : ℝ) - f a := by linarith
    simpa [deficit] using this
  -- Bound `δ * mass(bad)` by the expected deficit.
  have hmass :
      δ * wavg (μ := μ) (fun a : A => if f a ≤ 1 - δ then (1 : ℝ) else 0)
        ≤
      wavg (μ := μ) deficit := by
    unfold wavg
    -- Compare termwise inside the sum.
    have hterm :
        ∀ a : A,
          δ * ((μ a : ℝ) * (if f a ≤ 1 - δ then (1 : ℝ) else 0))
            ≤
          (μ a : ℝ) * deficit a := by
      intro a
      by_cases ha : f a ≤ 1 - δ
      · have ha_mem : a ∈ bad := by
          simp [bad, ha]
        have hδa : δ ≤ deficit a := hδ_le_def a ha_mem
        have hμa : 0 ≤ (μ a : ℝ) := NNReal.coe_nonneg (μ a)
        -- Multiply `δ ≤ deficit a` by `(μ a : ℝ)`.
        have := mul_le_mul_of_nonneg_left hδa hμa
        simpa [ha, deficit, mul_assoc, mul_left_comm, mul_comm] using this
      · -- Not bad: LHS is `0`, RHS is nonnegative.
        have hμa : 0 ≤ (μ a : ℝ) := NNReal.coe_nonneg (μ a)
        have : 0 ≤ (μ a : ℝ) * deficit a := mul_nonneg hμa (hdef_nonneg a)
        simpa [ha] using this
    have hsum :
        δ * (∑ a : A, (μ a : ℝ) * (if f a ≤ 1 - δ then (1 : ℝ) else 0))
          ≤
        ∑ a : A, (μ a : ℝ) * deficit a := by
      have hmul :
          δ * (∑ a : A, (μ a : ℝ) * (if f a ≤ 1 - δ then (1 : ℝ) else 0))
            =
          ∑ a : A, δ * ((μ a : ℝ) * (if f a ≤ 1 - δ then (1 : ℝ) else 0)) := by
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset A))
            (f := fun a : A => (μ a : ℝ) * (if f a ≤ 1 - δ then (1 : ℝ) else 0)) (a := δ))
      rw [hmul]
      refine Finset.sum_le_sum ?_
      intro a _ha
      exact hterm a
    simpa [deficit] using hsum
  -- Convert the lower bound on `wavg μ f` into an upper bound on the expected deficit.
  have hdef_le : wavg (μ := μ) deficit ≤ η := by
    have hdef_eq : wavg (μ := μ) deficit = (1 : ℝ) - wavg (μ := μ) f := by
      simpa [deficit] using (wavg_one_sub_eq_one_sub_wavg (μ := μ) hμ f)
    have : (1 : ℝ) - wavg (μ := μ) f ≤ η := by linarith
    simpa [hdef_eq] using this
  -- Divide by `δ > 0`.
  have : wavg (μ := μ) (fun a : A => if f a ≤ 1 - δ then (1 : ℝ) else 0) ≤ η / δ := by
    have hmass' :
        (wavg (μ := μ) (fun a : A => if f a ≤ 1 - δ then (1 : ℝ) else 0)) * δ
          ≤
        wavg (μ := μ) deficit := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmass
    exact (le_div_iff₀ hδ).2 (le_trans hmass' hdef_le)
  exact this

end

end

end
end UniqueGames
