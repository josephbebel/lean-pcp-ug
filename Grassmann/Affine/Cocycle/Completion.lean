import Grassmann.Affine.Cocycle.Integration
import Grassmann.Affine.RobustSoundness.BaseCase

/-!
# Completion from an exact derivative cocycle

The last algebraic step of the induction for the finite-difference low-degree test. Suppose `Q` is
an exact additive cocycle, each `Q h` has finite-difference degree at most `d`, and `Q h x` equals
the derivative `f (x + h) - f x` except on an `ε` fraction of pairs `(h, x)`. The potential
`P x = Q x 0` then has degree at most `d + 1`, and the two-point test `f y - P y = f x - P x`
rejects `f - P` exactly where `Q` disagrees with the derivative of `f`. The degree-zero robust
base case `exists_constant_close_of_firstDerivativeReject_le` makes `f - P` `ε`-close to a
constant `c`, so `f` is `ε`-close to the degree-`(d + 1)` function `P + c`
(`exists_degreeLE_succ_close_of_exactCocycle_derivativeApprox`).
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/-- The bijection `(x, y) ↦ (y - x, x)` from point pairs to (direction, base point) pairs. -/
def pairDerivativeApproxEquiv [AddCommGroup V] : V × V ≃ DerivativeApproxSample V where
  toFun pair := (pair.2 - pair.1, pair.1)
  invFun sample := (sample.2, sample.2 + sample.1)
  left_inv pair := by
    ext <;> simp
  right_inv sample := by
    ext <;> simp

/-- Additive derivative of a pointwise difference. -/
theorem additiveDerivative_sub
    [AddCommGroup V] [Ring K]
    (f g : V → K) (h x : V) :
    additiveDerivative (fun y : V => f y - g y) h x =
      additiveDerivative f h x - additiveDerivative g h x := by
  unfold additiveDerivative
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm]

/-- `a - c ≠ b - d ↔ c - d ≠ a - b` in an additive commutative group. -/
theorem sub_ne_sub_iff_sub_ne_sub
    [AddCommGroup K] (a b c d : K) :
    a - c ≠ b - d ↔ c - d ≠ a - b := by
  constructor
  · intro h heq
    apply h
    apply sub_eq_zero.mp
    calc
      (a - c) - (b - d) = (a - b) - (c - d) := by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_left_comm,
          add_comm]
      _ = 0 := by
        rw [heq]
        simp
  · intro h heq
    apply h
    apply sub_eq_zero.mp
    calc
      (c - d) - (a - b) = (b - d) - (a - c) := by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_left_comm,
          add_comm]
      _ = 0 := by
        rw [← heq]
        simp

/--
For an exact cocycle `Q` with potential `P`, the two-point test rejects `f - P` on the pair
`(x, y)` exactly when `Q (y - x) x` differs from the derivative `f y - f x`.
-/
theorem sampleDerivativeReject_sub_cocyclePotential_iff_derivativeApproxError
    [AddCommGroup V] [Ring K]
    {Q : V → V → K} (hQ : DerivativeCocycleExact Q)
    (f : V → K) (pair : V × V) :
    SampleDerivativeReject
        (fun x : V => f x - cocyclePotential Q x)
        pairBase pairDirection pair ↔
      derivativeApproxSampleError f Q (pairDerivativeApproxEquiv pair) := by
  classical
  rw [sampleDerivativeReject_pair_iff]
  unfold derivativeApproxSampleError derivativeApproxError
  change
    f pair.2 - cocyclePotential Q pair.2 ≠
        f pair.1 - cocyclePotential Q pair.1 ↔
      Q (pair.2 - pair.1) pair.1 ≠
        additiveDerivative f (pair.2 - pair.1) pair.1
  have hy : pair.1 + (pair.2 - pair.1) = pair.2 := by
    exact add_sub_cancel pair.1 pair.2
  have hP :
      Q (pair.2 - pair.1) pair.1 =
        additiveDerivative (cocyclePotential Q) (pair.2 - pair.1) pair.1 :=
    (additiveDerivative_cocyclePotential hQ (pair.2 - pair.1) pair.1).symm
  rw [hP]
  unfold additiveDerivative
  rw [hy]
  exact sub_ne_sub_iff_sub_ne_sub
    (f pair.2) (f pair.1) (cocyclePotential Q pair.2) (cocyclePotential Q pair.1)

/--
For an exact cocycle `Q` with potential `P`, the rejection probability of the two-point test for
`f - P` equals the probability that `Q h x` differs from the derivative of `f` at a uniform
`(h, x)`.
-/
theorem firstDerivativeReject_sub_cocyclePotential_eventProb_eq_derivativeApprox
    [Fintype V] [AddCommGroup V] [Ring K]
    {Q : V → V → K} (hQ : DerivativeCocycleExact Q)
    (f : V → K) :
    Probability.eventProb
        (SampleDerivativeReject
          (fun x : V => f x - cocyclePotential Q x)
          pairBase pairDirection) =
      Probability.eventProb (derivativeApproxSampleError f Q) := by
  exact Probability.eventProb_equiv (pairDerivativeApproxEquiv (V := V))
    (SampleDerivativeReject
      (fun x : V => f x - cocyclePotential Q x)
      pairBase pairDirection)
    (derivativeApproxSampleError f Q)
    (sampleDerivativeReject_sub_cocyclePotential_iff_derivativeApproxError hQ f)

/-- Adding a constant to a degree-`≤ d+1` function preserves degree `≤ d+1`. -/
theorem degreeLE_succ_add_const_of_degreeLE_succ
    [AddCommGroup V] [Ring K]
    {f : V → K} (c : K) (hf : DegreeLE (d + 1) f) :
    DegreeLE (d + 1) (fun x : V => f x + c) := by
  apply degreeLE_succ_of_forall_additiveDerivative_degreeLE
  intro h
  refine degreeLE_of_eq
    (f := additiveDerivative (fun x : V => f x + c) h)
    (g := additiveDerivative f h) ?_
    (degreeLE_additiveDerivative_of_degreeLE_succ h hf)
  intro x
  simp [additiveDerivative]

/-- `a ≠ b + c ↔ a - b ≠ c`. -/
theorem ne_add_const_iff_sub_ne
    [AddCommGroup K] (a b c : K) :
    a ≠ b + c ↔ a - b ≠ c := by
  constructor
  · intro h hsub
    exact h ((sub_eq_iff_eq_add'.mp hsub))
  · intro h hsum
    exact h ((sub_eq_iff_eq_add'.mpr hsum))

/--
Completion from an exact cocycle. If `Q` is an exact additive cocycle, every `Q h` has
finite-difference degree `≤ d`, and `Q h x ≠ f (x + h) - f x` for at most an `ε` fraction of
pairs `(h, x)`, then `f` is `ε`-close to a function of degree `≤ d + 1`.
-/
theorem exists_degreeLE_succ_close_of_exactCocycle_derivativeApprox
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (f : V → K) {Q : V → V → K} {ε : ℝ}
    (hQ : DerivativeCocycleExact Q)
    (hdeg : ∀ h : V, DegreeLE d (Q h))
    (happrox : Probability.eventProb (derivativeApproxSampleError f Q) ≤ ε) :
    ∃ g : V → K,
      DegreeLE (d + 1) g ∧ Probability.eventProb (fun x : V => f x ≠ g x) ≤ ε := by
  let P : V → K := cocyclePotential Q
  let R : V → K := fun x : V => f x - P x
  have hreject :
      Probability.eventProb (SampleDerivativeReject R pairBase pairDirection) ≤ ε := by
    rw [show
        Probability.eventProb (SampleDerivativeReject R pairBase pairDirection) =
          Probability.eventProb
            (SampleDerivativeReject
              (fun x : V => f x - cocyclePotential Q x)
              pairBase pairDirection) by
        rfl]
    rw [firstDerivativeReject_sub_cocyclePotential_eventProb_eq_derivativeApprox hQ f]
    exact happrox
  rcases exists_constant_close_of_firstDerivativeReject_le R hreject with ⟨c, hc⟩
  refine ⟨fun x : V => P x + c, ?_, ?_⟩
  · exact degreeLE_succ_add_const_of_degreeLE_succ c
      (degreeLE_cocyclePotential_of_derivativeCocycleExact hQ hdeg)
  · have hevent :
        (fun x : V => f x ≠ P x + c) = (fun x : V => R x ≠ c) := by
      funext x
      exact propext (ne_add_const_iff_sub_ne (f x) (P x) c)
    rw [hevent]
    exact hc

end FiniteDifference

end

end Grassmann.Affine
