import Slice.Agreement.MixedUG.Instance
open Finset

/-!
# Choosing a good coordinate: from lifted labelings to an outer labeling

Plurality decoding produces a coordinatewise labeling `g : V → Fin n → Label`. This file proves
the averaging argument that turns it into a labeling of the outer Unique Games instance
`outerUG`:

* `newTester_val_eq_avg_outerUG_val_coordLabeling`: the lifted value `Slice.liftedVal` of `g`
  equals the average over coordinates `i` of the value of the outer labeling `v ↦ g v i`;
* `exists_coord_outerUG_val_ge_newTester_val`: hence some coordinate `i` gives an outer labeling
  of value at least the lifted value of `g`.
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open scoped BigOperators
open BigOperators

noncomputable section

section

variable {n r : ℕ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Label : Type*} [Fintype Label] [DecidableEq Label] [Nonempty Label]
variable {E : Type*} [Fintype E]

/-- Turn a coordinatewise labeling `g : V → Fin n → Label` into an outer labeling by fixing `i`. -/
abbrev _root_.Slice.UniqueTester.coordLabeling (g : V → Fin n → Label) (i : Fin n) : V → Label :=
  fun v => g v i

/-- Some point attains at least the average: for `f : α → ℝ` on a nonempty finite type there is
`a` with `avg f ≤ f a`. -/
lemma _root_.Probability.exists_ge_avg {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, avg f ≤ f a := by
  classical
  obtain ⟨a, _ha, hmax⟩ :=
    Finset.exists_max_image (s := (Finset.univ : Finset α)) (f := f) (by simp)
  refine ⟨a, ?_⟩
  unfold Probability.avg
  have hsum :
      (Finset.univ.sum f) ≤ (Finset.univ.sum fun _x : α => f a) := by
    refine Finset.sum_le_sum ?_
    intro x hx
    have hx' : x ∈ (Finset.univ : Finset α) := hx
    exact hmax x hx'
  have hden : 0 ≤ (Fintype.card α : ℝ) := by exact Nat.cast_nonneg _
  have hdiv := div_le_div_of_nonneg_right hsum hden
  simpa [Finset.sum_const, nsmul_eq_mul] using hdiv

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
/-- The lifted value of a coordinatewise labeling `g` (for `0 < r ≤ n` and positive total weight)
equals the average over coordinates `i` of the outer value of `coordLabeling g i`. -/
lemma _root_.Slice.UniqueTester.newTester_val_eq_avg_outerUG_val_coordLabeling
    (hr : 0 < r) (hrn : r ≤ n)
    (g : V → Fin n → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E) g constr w
      =
    avg (fun i : Fin n => (outerUG (constr := constr) (w := w)).val
      (coordLabeling (n := n) (V := V) (Label := Label) g i)) := by
  classical
  have hn0 : n ≠ 0 := by
    exact Nat.ne_of_gt (lt_of_lt_of_le hr hrn)
  -- Both values are ratios over the same positive total weight; compare numerators.
  have htotpos : (0 : ℝ) < ((outerUG (constr := constr) (w := w)).tot : ℝ) := by
    simpa [Games.Unique.UG.tot, outerUG, Slice.UniqueTester.totalWeight] using hposW
  -- The outer value at each coordinate as a ratio
  have hOuterVal :
      ∀ i : Fin n,
        (outerUG (constr := constr) (w := w)).val
            (coordLabeling (n := n) (V := V) (Label := Label) g i)
          =
        ((outerUG (constr := constr) (w := w)).satWeight
              (coordLabeling (n := n) (V := V) (Label := Label) g i) : ℝ)
          / (Slice.UniqueTester.totalWeight (E := E) w : ℝ) := by
    intro i
    have htot :
        ((outerUG (constr := constr) (w := w)).tot : ℝ)
          =
        (Slice.UniqueTester.totalWeight (E := E) w : ℝ) := by
      simp [Games.Unique.UG.tot, outerUG, Slice.UniqueTester.totalWeight]
    have hval :=
      Games.Unique.UG.val_eq_div_of_tot_pos
        (G := outerUG (constr := constr) (w := w))
        (ℓ := coordLabeling (n := n) (V := V) (Label := Label) g i) htotpos
    simpa [htot] using hval
  -- The outer satisfied weight as a sum of `w e * coordConstraintSatisfiedInd`
  have hOuterSat :
      ∀ i : Fin n,
        ((outerUG (constr := constr) (w := w)).satWeight
              (coordLabeling (n := n) (V := V) (Label := Label) g i) : ℝ)
          =
        ∑ e : E, (w e : ℝ) * coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g (constr e) i := by
    intro i
    classical
    unfold Games.Unique.UG.satWeight
    simp [Games.Unique.UG.sat, outerUG, coordLabeling]
    refine Fintype.sum_congr _ _ ?_
    intro e
    by_cases hs : g (constr e).v i = (constr e).π (g (constr e).u i)
    · simp [coordConstraintSatisfiedInd, coordConstraintSatisfied, hs, mul_one]
    · simp [coordConstraintSatisfiedInd, coordConstraintSatisfied, hs, eq_comm, mul_zero]
  -- `Slice.liftedVal` is `satWeight / totalWeight` when the total weight is positive
  have hvalL :
      Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E) g constr w
        =
      satWeight (n := n) (V := V) (Label := Label) (E := E) g constr w / (Slice.UniqueTester.totalWeight (E := E) w : ℝ) := by
    simp [Slice.liftedVal, hposW]
  rw [hvalL]
  unfold satWeight edgeConstraintSatisfied Probability.avg
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  simp [hOuterVal, hOuterSat, Finset.mul_sum, div_eq_mul_inv,
    mul_assoc, mul_left_comm, mul_comm]
  -- Exchange the sums over edges `e` and coordinates `i`
  let F : E → Fin n → ℝ :=
    fun e i =>
      (w e : ℝ) *
        ((n : ℝ)⁻¹ *
          (coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g (constr e) i *
            (Slice.UniqueTester.totalWeight (E := E) w : ℝ)⁻¹))
  have hcomm :
      (Finset.univ.sum fun e : E => Finset.univ.sum fun i : Fin n => F e i)
        =
      (Finset.univ.sum fun i : Fin n => Finset.univ.sum fun e : E => F e i) := by
    simpa [F] using
      (Finset.sum_comm (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset (Fin n)))
        (f := fun e i => F e i))
  simpa [F] using hcomm

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
/-- **Choosing a coordinate.** For `0 < r ≤ n` and positive total weight, some coordinate `i`
gives an outer labeling `coordLabeling g i` whose value is at least the lifted value of `g`. -/
theorem _root_.Slice.UniqueTester.exists_coord_outerUG_val_ge_newTester_val
    (hr : 0 < r) (hrn : r ≤ n)
    (g : V → Fin n → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    ∃ i : Fin n,
      (outerUG (constr := constr) (w := w)).val
          (coordLabeling (n := n) (V := V) (Label := Label) g i)
        ≥
      Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E) g constr w := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le hr hrn
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hEq :=
    newTester_val_eq_avg_outerUG_val_coordLabeling (n := n) (r := r) (V := V) (Label := Label) (E := E)
      hr hrn g constr w hposW
  have hEx : ∃ i : Fin n, avg (fun i : Fin n =>
      (outerUG (constr := constr) (w := w)).val
        (coordLabeling (n := n) (V := V) (Label := Label) g i)) ≤
      (outerUG (constr := constr) (w := w)).val
        (coordLabeling (n := n) (V := V) (Label := Label) g i) :=
    exists_ge_avg (α := Fin n) (f := fun i : Fin n =>
      (outerUG (constr := constr) (w := w)).val
        (coordLabeling (n := n) (V := V) (Label := Label) g i))
  rcases hEx with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  simpa [hEq, ge_iff_le] using hi

end

end

end
end Slice
