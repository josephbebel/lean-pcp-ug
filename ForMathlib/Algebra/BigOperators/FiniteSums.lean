import Mathlib

/-!
# Sums over coordinate-restricted tuples and squared fiber totals

* `sum_tuple_compl`: if `f : (Fin k → α) → ℝ` sums to zero along every coordinate, then its sum
  over tuples with all coordinates outside a set `p` is `(-1)^k` times its sum over tuples with
  all coordinates in `p`.
* `sum_mul_fiber_sum_eq_sum_sq`: for `g : X → Y`,
  `∑ x, f x * ∑_{y, g y = g x} f y = ∑ z, (∑_{x, g x = z} f x)²`.
-/

namespace ForMathlib

open Finset
open scoped BigOperators

/-- If `f` sums to zero along every coordinate, then summing it over tuples with all coordinates
outside `p` equals `(-1)^k` times the sum over tuples with all coordinates in `p`. -/
theorem sum_tuple_compl {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ∀ (k : ℕ) (f : (Fin k → α) → ℝ),
      (∀ (r : Fin k) (S : Fin k → α), (∑ i : α, f (Function.update S r i)) = 0) →
      (∑ S : Fin k → {i : α // ¬p i}, f (fun r => (S r).val)) =
        (-1 : ℝ)^k * ∑ S : Fin k → {i : α // p i}, f (fun r => (S r).val) := by
  intro k
  induction k with
  | zero =>
    intro f hz
    simp only [pow_zero, one_mul]
    apply Fintype.sum_equiv (Equiv.ofUnique _ _)
    intro S
    congr 1
    funext r
    exact Fin.elim0 r
  | succ k ih =>
    intro f hz
    cases isEmpty_or_nonempty α with
    | inl hempty =>
      have := hempty
      simp
    | inr hnonempty =>
      have := hnonempty
      have hupdate (x : α) (S : Fin k → α) (r : Fin k) (i : α) :
          Fin.cons x (Function.update S r i) = Function.update (Fin.cons x S : Fin (k+1) → α) r.succ i := by
        funext q
        refine Fin.cases ?_ (fun q => ?_) q
        · rw [Function.update_of_ne (Fin.succ_ne_zero r).symm]
          rfl
        · by_cases h : q=r <;> simp [h]
      have htail (x : α) :
          (∑ S : Fin k → {i : α // ¬p i},
            f (Fin.cons x (fun r => (S r).val))) =
          (-1 : ℝ)^k * ∑ S : Fin k → {i : α // p i},
            f (Fin.cons x (fun r => (S r).val)) := by
        apply ih (fun S => f (Fin.cons x S))
        intro r S
        simpa only [hupdate] using hz r.succ (Fin.cons x S)
      have hhead (S : Fin k → α) :
          (∑ i : {i : α // ¬p i}, f (Fin.cons i.val S)) =
            -(∑ i : {i : α // p i}, f (Fin.cons i.val S)) := by
        have hzero := hz 0 (Fin.cons (Classical.choice hnonempty) S)
        simp only [Fin.update_cons_zero] at hzero
        have hsplit := Fintype.sum_subtype_add_sum_subtype p (fun i => f (Fin.cons i S))
        rw [hzero] at hsplit
        linarith
      have hsplit (q : α → Prop) [DecidablePred q] :
          (∑ S : Fin (k+1) → {i : α // q i}, f (fun r => (S r).val)) =
          ∑ i : {i : α // q i}, ∑ S : Fin k → {i : α // q i},
            f (Fin.cons i.val (fun r => (S r).val)) := by
        have h := (Fin.consEquiv (fun _ : Fin (k+1) => {i : α // q i})).sum_comp
          (fun S => f (fun r => (S r).val))
        simp only [Fintype.sum_prod_type] at h
        simpa only [Fin.consEquiv, Equiv.coe_fn_mk, ← Function.comp_def, Fin.comp_cons] using h.symm
      rw [hsplit (fun i => ¬p i), hsplit p]
      simp_rw [htail]
      rw [← mul_sum, sum_comm]
      simp_rw [hhead, sum_neg_distrib]
      rw [sum_comm, pow_succ]
      ring


/-- Pairing each `x` with the total of `f` over its fiber `g⁻¹(g x)` gives the sum of the squared
fiber totals. -/
theorem sum_mul_fiber_sum_eq_sum_sq {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (g : X → Y) (f : X → ℝ) :
    (∑ x, f x * ∑ y, if g y = g x then f y else 0) =
      ∑ z, (∑ x, if g x = z then f x else 0)^2 := by
  classical
  rw [← Finset.sum_fiberwise univ g
    (fun x => f x * ∑ y, if g y = g x then f y else 0)]
  apply sum_congr rfl
  intro z hz
  rw [sum_filter]
  calc
    _ = ∑ x, (if g x=z then f x else 0) *
        (∑ y, if g y=z then f y else 0) := by
      apply sum_congr rfl
      intro x hx
      by_cases h : g x=z <;> simp [h]
    _ = _ := by rw [← sum_mul,pow_two]

end ForMathlib
