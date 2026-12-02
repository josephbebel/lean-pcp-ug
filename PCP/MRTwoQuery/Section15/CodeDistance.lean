import PCP.Composition.Soundness

/-!
# Relative distance of a concatenated code

`concatCode_agreement_le` is the abstract product-code distance fact behind the BAD₂ bound in
the Section 18 soundness analysis of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant
Error": if two base functions agree on at most an `α` fraction of base points, and the inner
(Hadamard) code makes distinct base values agree on at most a `β` fraction of coordinates, then
the two concatenated words `pq ↦ Had (fᵢ pq.1) pq.2` agree on at most an `α + β` fraction of
positions.  For the `RM ⋄ Had` concatenation (Reed-Muller outer code, Hadamard inner code) this
is `d'/|𝔽| + 1/|𝕃|`.
-/

namespace PCP.MRTwoQuery
section
open Probability

/-- Average is monotone: pointwise `≤` lifts to averages. -/
private theorem avg_le_avg_aux {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : Probability.avg f ≤ Probability.avg g := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _hx => h x) (Nat.cast_nonneg _)

/-- The average of `g + const` equals `avg g + const`, for a nonempty domain. -/
private theorem avg_add_const_aux {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (c : ℝ) :
    Probability.avg (fun x => g x + c) = Probability.avg g + c := by
  unfold Probability.avg
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib]
  rw [add_div]
  congr 1
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

/-- The event `fun _ => True` has probability `1` when the domain is nonempty. -/
private theorem eventProb_true_aux {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    Probability.eventProb (fun _ : Ω => True) = 1 := by
  classical
  unfold Probability.eventProb Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [ite_true]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  field_simp

/-- **Concatenated-code relative distance.**  Two concatenated words `pq ↦ Had (f1 pq.1) pq.2`
and `pq ↦ Had (f2 pq.1) pq.2` (base functions `f1,f2 : Base → Val`, inner code `Had : Val →
Coord → Sym`) agree on at most an `α + β` fraction of positions `(p,y) ∈ Base × Coord`, given
the base functions agree on `≤ α` of base points and, for distinct base values, their `Had`
encodings agree on `≤ β` of coordinates.  For `RM ⋄ Had` the bound is `d'/|𝔽| + 1/|𝕃|`. -/
theorem concatCode_agreement_le {Base Val Coord Sym : Type*}
    [Fintype Base] [Fintype Coord] [Nonempty Base] [Nonempty Coord] [DecidableEq Val]
    (f1 f2 : Base → Val) (Had : Val → Coord → Sym)
    {α β : ℝ} (hβ : 0 ≤ β)
    (hbase : Probability.eventProb (fun p : Base => f1 p = f2 p) ≤ α)
    (hhad : ∀ a b : Val, a ≠ b →
      Probability.eventProb (fun y : Coord => Had a y = Had b y) ≤ β) :
    Probability.eventProb (fun pq : Base × Coord => Had (f1 pq.1) pq.2 = Had (f2 pq.1) pq.2)
      ≤ α + β := by
  classical
  rw [eventProb_prod_eq_avg_right]
  -- Per-point bound: agreement probability `1` if the base values agree, else at most `β`.
  have hpoint : ∀ p : Base,
      Probability.eventProb (fun y : Coord => Had (f1 p) y = Had (f2 p) y)
        ≤ (if f1 p = f2 p then (1 : ℝ) else 0) + β := by
    intro p
    by_cases hp : f1 p = f2 p
    · -- Equal base values: the event always holds.
      have hev : Probability.eventProb (fun y : Coord => Had (f1 p) y = Had (f2 p) y) = 1 := by
        have : (fun y : Coord => Had (f1 p) y = Had (f2 p) y) = (fun _ : Coord => True) := by
          funext y
          rw [hp]
          simp
        rw [this, eventProb_true_aux]
      rw [hev]
      simp only [hp, ite_true]
      linarith
    · -- Distinct base values: bound by β.
      have hev : Probability.eventProb (fun y : Coord => Had (f1 p) y = Had (f2 p) y) ≤ β :=
        hhad (f1 p) (f2 p) hp
      simp only [hp, ite_false, zero_add]
      exact hev
  -- Average the per-point bound.
  calc
    Probability.avg (fun p : Base =>
        Probability.eventProb (fun y : Coord => Had (f1 p) y = Had (f2 p) y))
        ≤ Probability.avg (fun p : Base => (if f1 p = f2 p then (1 : ℝ) else 0) + β) :=
          avg_le_avg_aux hpoint
    _ = Probability.avg (fun p : Base => if f1 p = f2 p then (1 : ℝ) else 0) + β :=
          avg_add_const_aux _ _
    _ = Probability.eventProb (fun p : Base => f1 p = f2 p) + β := by
          congr 1
          unfold Probability.eventProb
          apply Probability.avg_eq_of_const
          intro p
          by_cases hp : f1 p = f2 p <;> simp [hp]
    _ ≤ α + β := by linarith

end
end PCP.MRTwoQuery
