import Probability.Events.Basic

/-!
# The telescoping identity of the sumcheck lemma

This file formalizes the finite telescoping identity used in the sumcheck lemma of
Dinur–Harsha–Kindler, *Polynomially low error PCPs with polyloglog n queries via modular
composition* (DHK, arXiv:1505.06362).  The paper defines nested partial sums

`s_{i-1}(x_1,...,x_{i-1},0,...) = ∑_{h ∈ H} s_i(x_1,...,x_{i-1},h,0,...)`

and observes that, if all these identities and the final zero check pass, then the full sum
of the last function is zero.  `sumcheck_telescopes` states that argument for arbitrary
functions on `Fin n → H` with values in an additive commutative monoid, without a particular
polynomial representation.
-/

namespace PCP

open scoped BigOperators

noncomputable section

variable {H K : Type*}

/--
Splitting a function on `Fin (n+1)` into its prefix on `Fin n` and its last
coordinate.  This is the finite-product decomposition underlying the sumcheck
telescoping step.
-/
def finFunctionSnocEquiv (n : ℕ) :
    (Fin (n + 1) → H) ≃ (Fin n → H) × H where
  toFun y := (Fin.init y, y (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv y := by
    exact Fin.snoc_init_self y
  right_inv p := by
    ext i
    · exact congrFun (Fin.init_snoc (α := fun _ => H) p.2 p.1) i
    · exact Fin.snoc_last (α := fun _ => H) p.2 p.1

/-- Finite Fubini over the last coordinate of `Fin (n+1) → H`. -/
theorem sum_snoc [Fintype H] [AddCommMonoid K] (n : ℕ)
    (f : (Fin (n + 1) → H) → K) :
    (∑ y : Fin (n + 1) → H, f y) =
      ∑ x : Fin n → H, ∑ a : H, f (Fin.snoc x a) := by
  rw [Fintype.sum_equiv (finFunctionSnocEquiv (H := H) n)
    f (fun p : (Fin n → H) × H => f (Fin.snoc p.1 p.2))]
  · rw [Fintype.sum_prod_type]
  · intro y
    change f y = f (Fin.snoc (Fin.init y) (y (Fin.last n)))
    rw [Fin.snoc_init_self]

/--
One sumcheck telescoping step: if `F` is the partial sum of `G` over the next
coordinate, then the total sum of `F` equals the total sum of `G`.
-/
theorem sum_eq_sum_snoc_of_step [Fintype H] [AddCommMonoid K] (n : ℕ)
    (F : (Fin n → H) → K) (G : (Fin (n + 1) → H) → K)
    (hstep : ∀ x : Fin n → H, F x = ∑ a : H, G (Fin.snoc x a)) :
    (∑ x : Fin n → H, F x) = ∑ y : Fin (n + 1) → H, G y := by
  rw [sum_snoc]
  apply Finset.sum_congr rfl
  intro x _hx
  exact hstep x

/--
The telescoping step of the DHK sumcheck lemma.  A chain of partial-sum identities from arity
`0` through arity `m`, plus the zero check at arity `0`, forces the full arity-`m` sum to be
zero.
-/
theorem sumcheck_telescopes [Fintype H] [AddCommMonoid K]
    (F : (n : ℕ) → (Fin n → H) → K)
    (m : ℕ)
    (hstep : ∀ ⦃n : ℕ⦄, n < m → ∀ x : Fin n → H,
      F n x = ∑ a : H, F (n + 1) (Fin.snoc x a))
    (hzero : F 0 Fin.elim0 = 0) :
    (∑ x : Fin m → H, F m x) = 0 := by
  induction m with
  | zero =>
      simp
      rw [Subsingleton.elim (default : Fin 0 → H) Fin.elim0]
      exact hzero
  | succ m ih =>
      have hprev : (∑ x : Fin m → H, F m x) = 0 := by
        apply ih
        intro n hn x
        exact hstep (Nat.lt_trans hn (Nat.lt_succ_self m)) x
      have hlink :
          (∑ x : Fin m → H, F m x) =
            ∑ y : Fin (m + 1) → H, F (m + 1) y := by
        apply sum_eq_sum_snoc_of_step
        intro x
        exact hstep (Nat.lt_succ_self m) x
      rw [← hlink]
      exact hprev

end

end PCP
