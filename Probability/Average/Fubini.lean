import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Probability.Average.Lemmas

/-!
# Fubini and fiber selection for finite uniform averages

The uniform average over a product of finite types is the iterated average, and a uniform
average decomposes over the fibers of a map whose fibers all have the same size.  The file also
proves the selection lemmas used in finite stability arguments: if an average is below a
threshold, some fiber average is too, and a finite Markov inequality.  The product decomposition
also holds when either factor is empty; the selection lemmas require nonempty sample spaces.
-/

noncomputable section

namespace Probability

open scoped BigOperators

/-- Uniform average over a product is the average of right fibers. -/
theorem avg_prod_eq_avg_right {A B : Type*} [Fintype A] [Fintype B]
    (f : A × B → ℝ) :
    Probability.avg f = Probability.avg (fun a : A => Probability.avg (fun b : B => f (a, b))) := by
  classical
  unfold Probability.avg
  by_cases hA : Fintype.card A = 0
  · have _hEmpty : IsEmpty A := Fintype.card_eq_zero_iff.mp hA
    simp
  · by_cases hB : Fintype.card B = 0
    · have _hEmpty : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
      simp
    · have hcardA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast hA
      rw [Fintype.card_prod]
      rw [Nat.cast_mul]
      rw [← Finset.univ_product_univ]
      rw [Finset.sum_product]
      simp [div_eq_mul_inv, mul_comm, mul_assoc, hcardA]
      rw [Finset.mul_sum]

/-- Uniform average over a product is the average of left fibers. -/
theorem avg_prod_eq_avg_left {A B : Type*} [Fintype A] [Fintype B]
    (f : A × B → ℝ) :
    avg f = avg (fun b : B => avg (fun a : A => f (a, b))) := by
  calc
    avg f = avg (fun p : B × A => f (p.2, p.1)) :=
      (avg_equiv (Equiv.prodComm B A) f).symm
    _ = avg (fun b : B => avg (fun a : A => f (a, b))) :=
      avg_prod_eq_avg_right (fun p : B × A => f (p.2, p.1))

/-- A uniform average over a product is the iterated uniform average. -/
theorem avg_prod_eq_avg_avg {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β → ℝ) :
    avg (fun ab : α × β => f ab.1 ab.2) =
      avg (fun a : α => avg (fun b : β => f a b)) := by
  classical
  exact avg_prod_eq_avg_right (fun ab : α × β => f ab.1 ab.2)

/-- If a product average is below a threshold, some first-coordinate fiber average is too. -/
theorem exists_avg_lt_of_avg_prod_lt {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β → ℝ) (ε : ℝ)
    (h : avg (fun ab : α × β => f ab.1 ab.2) < ε) :
    ∃ a : α, avg (fun b : β => f a b) < ε := by
  by_contra hnone
  push Not at hnone
  have havg : ε ≤ avg (fun a : α => avg (fun b : β => f a b)) := by
    rw [← avg_const (α := α) ε]
    apply avg_le_avg
    exact hnone
  rw [← avg_prod_eq_avg_avg] at havg
  exact (not_lt_of_ge havg) h


/-- Finite Markov inequality, expressed as the average of a bad-event indicator. -/
theorem avg_indicator_ge_le_div_avg {α : Type*} [Fintype α]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (threshold : ℝ) (hthreshold : 0 < threshold) :
    avg (fun a => if threshold ≤ f a then 1 else 0) ≤ avg f / threshold := by
  calc
    avg (fun a => if threshold ≤ f a then 1 else 0) ≤
        avg (fun a => f a / threshold) := by
      apply avg_le_avg
      intro a
      by_cases hbad : threshold ≤ f a
      · rw [ite_eq_left hbad]
        apply (le_div_iff₀ hthreshold).2
        rw [one_mul]
        exact hbad
      · rw [ite_eq_right hbad]
        exact div_nonneg (hf a) (le_of_lt hthreshold)
    _ = avg f / threshold := by
      rw [show (fun a => f a / threshold) = fun a => threshold⁻¹ * f a by
        funext a
        rw [div_eq_inv_mul]]
      rw [avg_mul_left, div_eq_mul_inv]
      ring

/-- A pointwise strict upper bound is also a strict upper bound for a nonempty finite average. -/
theorem avg_lt_of_forall_lt {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (c : ℝ) (h : ∀ a, f a < c) :
    avg f < c := by
  classical
  unfold avg
  have hcardPos : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  apply (div_lt_iff₀ hcardPos).2
  calc
    ∑ a, f a < ∑ _a : α, c := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro a ha
      exact h a
    _ = c * Fintype.card α := by
      simp [nsmul_eq_mul, mul_comm]

/-- A uniform average decomposes as the average over `b` of the averages over the fibers
`map ⁻¹' {b}`, provided every fiber has the same positive size `d`. -/

theorem avg_eq_avg_fiber_avg_of_fiber_card_const_pos
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (map : Ω → β) (h : Ω → ℝ) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ b : β, Fintype.card {ω : Ω // map ω = b} = d) :
    Probability.avg h =
      Probability.avg (fun b : β =>
        Probability.avg (fun q : {ω : Ω // map ω = b} => h q.1)) := by
  classical
  unfold Probability.avg
  have hfilt : ∀ b : β,
      (Finset.univ.filter (fun ω : Ω => map ω = b)).card = d := by
    intro b
    rw [← Fintype.card_subtype]
    exact hreg b
  have hsum : (∑ ω : Ω, h ω) =
      ∑ b : β, ∑ q : {ω : Ω // map ω = b}, h q.1 := by
    calc
      (∑ ω : Ω, h ω) =
          ∑ b : β, ∑ x ∈ (Finset.univ.filter
            (fun ω : Ω => map ω = b)), h x := by
            symm
            exact Finset.sum_fiberwise (Finset.univ : Finset Ω) map h
      _ = ∑ b : β, ∑ q : {ω : Ω // map ω = b}, h q.1 := by
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_subtype
          (Finset.univ.filter (fun ω : Ω => map ω = b))
          (by intro x; simp)
          h
  rw [hsum]
  have hΩ : Fintype.card Ω = Fintype.card β * d := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := map) (t := Finset.univ)
        (H := fun ω _ => Finset.mem_univ (map ω))]
    simp_rw [hfilt]
    simp
  simp_rw [hreg]
  rw [hΩ, Nat.cast_mul]
  have hdR : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hd)
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  field_simp [hdR]

end Probability
