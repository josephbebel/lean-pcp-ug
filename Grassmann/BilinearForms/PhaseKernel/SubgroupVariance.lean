import Probability.Average.Fubini

/-!
# Subgroup variance

This file proves the variance identity for averaging a real function `F` on a finite abelian
group `G` along the cosets of a subgroup `K`, used in the rounding step (Phase K in the outline of
`Grassmann.BilinearForms.MainTheorem`):
`E_{t ∈ K} E_x (F(x + t) - F(x))² = 2 E_x (F(x) - A_K F(x))²`, where `A_K F` is the coset
average (`avg_subgroup_sq_additiveDerivative`). Small derivatives along `K` therefore make `F`
close to a function constant on cosets of `K`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

instance fintypeAddSubgroup {G : Type*} [AddGroup G] [Fintype G]
    (K : AddSubgroup G) : Fintype K :=
  Fintype.ofFinite K

/-- Translation `x ↦ x + a` by a fixed element of an additive group, as an equivalence. -/
def addRightEquiv {G : Type*} [AddCommGroup G] (a : G) : G ≃ G where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by simp
  right_inv x := by simp

/-- Uniform averages on a finite additive group are translation invariant. -/
theorem avg_add_right {G : Type*} [AddCommGroup G] [Fintype G]
    (a : G) (F : G → ℝ) :
    Probability.avg (fun x => F (x + a)) = Probability.avg F := by
  exact Probability.avg_equiv (addRightEquiv a) F

/-- The coset average `x ↦ E_{t ∈ K} F(x + t)` of `F` along the subgroup `K`. -/
def subgroupAverage {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) (F : G → ℝ) (x : G) : ℝ :=
  Probability.avg (fun t : K => F (x + t.1))

/-- Translation `k ↦ k + t` by an element `t` of the subgroup `K`, as a permutation of `K`. -/
def addSubgroupRightEquiv {G : Type*} [AddCommGroup G]
    (K : AddSubgroup G) (t : K) : K ≃ K where
  toFun k := k + t
  invFun k := k - t
  left_inv k := by simp
  right_inv k := by simp

/-- Coset averages are invariant under translation by the averaging subgroup. -/
theorem subgroupAverage_add {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) (F : G → ℝ) (x : G) (t : K) :
    subgroupAverage K F (x + t.1) = subgroupAverage K F x := by
  unfold subgroupAverage
  calc
    Probability.avg (fun k : K => F (x + t.1 + k.1)) =
        Probability.avg (fun k : K => F (x + (k + t).1)) := by
      apply Probability.avg_eq_of_const
      intro k
      congr 1
      simp only [AddSubgroup.coe_add]
      abel
    _ = Probability.avg (fun k : K => F (x + k.1)) := by
      exact Probability.avg_equiv (addSubgroupRightEquiv K t)
        (fun k : K => F (x + k.1))

/-- Coset averaging is an orthogonal projection for the uniform inner product. -/
theorem avg_subgroupAverage_mul {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) (F : G → ℝ) :
    Probability.avg (fun x => subgroupAverage K F x * F x) =
      Probability.avg (fun x => subgroupAverage K F x ^ 2) := by
  let A := subgroupAverage K F
  calc
    Probability.avg (fun x => A x * F x) =
        Probability.avg (fun _t : K => Probability.avg (fun x => A x * F x)) := by
      rw [Probability.avg_const]
    _ = Probability.avg (fun t : K => Probability.avg (fun x => A (x + t.1) * F (x + t.1))) := by
      apply Probability.avg_eq_of_const
      intro t
      symm
      exact avg_add_right t.1 (fun x => A x * F x)
    _ = Probability.avg (fun t : K => Probability.avg (fun x => A x * F (x + t.1))) := by
      apply Probability.avg_eq_of_const
      intro t
      apply Probability.avg_eq_of_const
      intro x
      rw [show A (x + t.1) = A x by exact subgroupAverage_add K F x t]
    _ = Probability.avg (fun x => Probability.avg (fun t : K => A x * F (x + t.1))) :=
      Probability.avg_avg_comm _
    _ = Probability.avg (fun x => A x * Probability.avg (fun t : K => F (x + t.1))) := by
      apply Probability.avg_eq_of_const
      intro x
      rw [Probability.avg_mul_left]
    _ = Probability.avg (fun x => A x ^ 2) := by
      apply Probability.avg_eq_of_const
      intro x
      change A x * A x = A x ^ 2
      ring

/-- Averaging a translated square over subgroup directions preserves the global square mean. -/
theorem avg_subgroup_avg_translate_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) (F : G → ℝ) :
    Probability.avg (fun t : K => Probability.avg (fun x : G => F (x + t.1) ^ 2)) =
      Probability.avg (fun x => F x ^ 2) := by
  calc
    Probability.avg (fun t : K => Probability.avg (fun x : G => F (x + t.1) ^ 2)) =
        Probability.avg (fun _t : K => Probability.avg (fun x : G => F x ^ 2)) := by
      apply Probability.avg_eq_of_const
      intro t
      exact avg_add_right t.1 (fun x => F x ^ 2)
    _ = Probability.avg (fun x : G => F x ^ 2) := Probability.avg_const _

/-- The averaged translate correlation is the inner product with the coset average. -/
theorem avg_subgroup_avg_translate_mul {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) (F : G → ℝ) :
    Probability.avg (fun t : K => Probability.avg (fun x : G => F (x + t.1) * F x)) =
      Probability.avg (fun x => subgroupAverage K F x * F x) := by
  rw [Probability.avg_avg_comm]
  apply Probability.avg_eq_of_const
  intro x
  calc
    Probability.avg (fun t : K => F (x + t.1) * F x) =
        F x * Probability.avg (fun t : K => F (x + t.1)) := by
      rw [show (fun t : K => F (x + t.1) * F x) =
          fun t => F x * F (x + t.1) by
        funext t
        ring]
      rw [Probability.avg_mul_left]
    _ = subgroupAverage K F x * F x := by
      unfold subgroupAverage
      ring

/-- Subgroup variance identity (Phase K):
`E_{t ∈ K} E_x (F(x + t) - F(x))² = 2 E_x (F(x) - subgroupAverage K F x)²`. -/
theorem avg_subgroup_sq_additiveDerivative {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) (F : G → ℝ) :
    Probability.avg (fun t : K => Probability.avg (fun x : G => (F (x + t.1) - F x) ^ 2)) =
      2 * Probability.avg (fun x => (F x - subgroupAverage K F x) ^ 2) := by
  let A := subgroupAverage K F
  have hleft : Probability.avg (fun t : K =>
      Probability.avg (fun x : G => (F (x + t.1) - F x) ^ 2)) =
      2 * Probability.avg (fun x => F x ^ 2) - 2 * Probability.avg (fun x => A x * F x) := by
    rw [show (fun t : K => Probability.avg (fun x : G => (F (x + t.1) - F x) ^ 2)) =
        fun t => Probability.avg (fun x : G => F (x + t.1) ^ 2) -
          2 * Probability.avg (fun x : G => F (x + t.1) * F x) +
          Probability.avg (fun x : G => F x ^ 2) by
      funext t
      rw [show (fun x : G => (F (x + t.1) - F x) ^ 2) =
          fun x => F (x + t.1) ^ 2 - 2 * (F (x + t.1) * F x) + F x ^ 2 by
        funext x
        ring]
      rw [Probability.avg_add, Probability.avg_sub, Probability.avg_mul_left]]
    rw [Probability.avg_add, Probability.avg_sub, Probability.avg_mul_left, Probability.avg_const]
    rw [avg_subgroup_avg_translate_sq K F, avg_subgroup_avg_translate_mul K F]
    dsimp [A]
    ring
  have hright : 2 * Probability.avg (fun x => (F x - A x) ^ 2) =
      2 * Probability.avg (fun x => F x ^ 2) - 2 * Probability.avg (fun x => A x * F x) := by
    rw [show (fun x => (F x - A x) ^ 2) =
        fun x => F x ^ 2 - 2 * (A x * F x) + A x ^ 2 by
      funext x
      ring]
    rw [Probability.avg_add, Probability.avg_sub, Probability.avg_mul_left]
    have hprojection := avg_subgroupAverage_mul K F
    change Probability.avg (fun x => A x * F x) = Probability.avg (fun x => A x ^ 2) at hprojection
    rw [← hprojection]
    ring
  change Probability.avg (fun t : K => Probability.avg (fun x : G => (F (x + t.1) - F x) ^ 2)) =
    2 * Probability.avg (fun x => (F x - A x) ^ 2)
  rw [hleft, hright]

/-- If the mean over `t ∈ K` of `E_x (F(x + t) - F(x))²` is at most `ε`, then `F` is within mean
squared distance `ε / 2` of its coset average, a function constant on cosets of `K`. -/
theorem avg_sq_sub_subgroupAverage_le {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) (F : G → ℝ) (ε : ℝ)
    (hderivative : Probability.avg (fun t : K =>
      Probability.avg (fun x : G => (F (x + t.1) - F x) ^ 2)) ≤ ε) :
    Probability.avg (fun x => (F x - subgroupAverage K F x) ^ 2) ≤ ε / 2 := by
  have hvariance := avg_subgroup_sq_additiveDerivative K F
  nlinarith

end
end Grassmann.BilinearForms
