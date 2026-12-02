import Slice.Agreement.UniqueGame
import Games.Unique.ConstraintList
open Finset

/-!
# From local decoding error to Unique Games value (weighted constraints)

This file connects the per-constraint union bound in `Slice/Agreement/UniqueGame.lean` to a
weighted Unique Games instance value (`Games/Unique/ConstraintList.lean`, structure `UG`).

It intentionally stays abstract about how the verifier samples an edge: we take an
arbitrary finite edge type `E` with weights `w : E → NNReal` and constraints
`constr : E → Games.Unique.Constraint (Fin n) Label`.

The main lemma says:

If we decode a global labeling `g` and define the per-edge acceptance probability
as `ugConstraintAcceptProb A (constr e)`, then the UG value of `g` is at least

`acceptAvg - errorAvg`,

where `errorAvg` is the weighted average of endpoint decoding errors.
-/

namespace Slice.UniqueTester
open Probability

open BigOperators Real
open scoped BigOperators

noncomputable section

section

variable {n r : ℕ} {Label : Type*} [DecidableEq Label]
variable {E : Type*} [Fintype E]

/-! ## Packaging constraints as a `UniqueGames.UG` instance -/

def constraintUG (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal) :
    Games.Unique.UG (Fin n) Label E :=
  ⟨fun e => (constr e).u, fun e => (constr e).v, fun e => (constr e).π, w⟩

omit [DecidableEq Label] [Fintype E] in
lemma constraintUG_sat_iff_satisfied
    (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal)
    (g : Fin n → Label) (e : E) :
    (constraintUG (n := n) (Label := Label) constr w).sat g e
      ↔ Games.Unique.satisfied g (constr e) := by
  -- `UG.sat` uses `g v = π (g u)`, while `satisfied` uses `π (g u) = g v`.
  simp [constraintUG, Games.Unique.UG.sat, Games.Unique.satisfied, eq_comm]

/-! ## Weighted averages of per-edge acceptance and endpoint error -/

noncomputable def ugAcceptWeight
    (A : Labeling n r Label) (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal) :
    ℝ :=
  ∑ e : E, (w e : ℝ) * ugConstraintAcceptProb (n := n) (r := r) (Label := Label) A (constr e)

noncomputable def ugErrorWeight
    (A : Labeling n r Label) (g : Fin n → Label)
    (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal) : ℝ :=
  ∑ e : E, (w e : ℝ)
    * (coordError (n := n) (r := r) (Label := Label) A g (constr e).u
        + coordError (n := n) (r := r) (Label := Label) A g (constr e).v)

noncomputable def ugAcceptAvg
    (A : Labeling n r Label) (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal) :
    ℝ :=
  let G := constraintUG (n := n) (Label := Label) constr w
  if _hpos : (0 : ℝ) < (G.tot : ℝ) then ugAcceptWeight (n := n) (r := r) (Label := Label) A constr w / (G.tot : ℝ) else 0

noncomputable def ugErrorAvg
    (A : Labeling n r Label) (g : Fin n → Label)
    (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal) : ℝ :=
  let G := constraintUG (n := n) (Label := Label) constr w
  if _hpos : (0 : ℝ) < (G.tot : ℝ) then ugErrorWeight (n := n) (r := r) (Label := Label) A g constr w / (G.tot : ℝ) else 0

/-! ## Main value bound -/

lemma constraintUG_satWeight_eq_sum_satisfied
    (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal) (g : Fin n → Label) :
    ((constraintUG (n := n) (Label := Label) constr w).satWeight g : ℝ)
      =
      ∑ e : E, (if Games.Unique.satisfied g (constr e) then (w e : ℝ) else 0) := by
  classical
  -- `satWeight` is defined from `UG.sat`; unfold both and rewrite satisfaction.
  simp [constraintUG, Games.Unique.UG.satWeight, Games.Unique.UG.sat, Games.Unique.satisfied, eq_comm]
  -- Push the coercion through the `if` termwise.
  refine Fintype.sum_congr _ _ ?_
  intro e
  by_cases h : g (constr e).v = (constr e).π (g (constr e).u) <;> simp [h]

omit [Fintype E] in
/-- Local acceptance is an average of indicators and is at most one. -/
lemma ugConstraintAcceptProb_le_one (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) (c : Games.Unique.Constraint (Fin n) Label) :
    ugConstraintAcceptProb A c ≤ 1 := by
  classical
  let pairs := (slicesContaining n r c.u).product (slicesContaining n r c.v)
  let accept : Slice n r × Slice n r → ℝ :=
    fun p => if ugLocalAccept A c p.1 p.2 then 1 else 0
  have hcard : pairs.card ≠ 0 := by
    change ((slicesContaining n r c.u).product (slicesContaining n r c.v)).card ≠ 0
    rw [Finset.product_eq_sprod, Finset.card_product]
    exact Nat.mul_ne_zero (slicesContaining_card_ne_zero hr hrn c.u)
      (slicesContaining_card_ne_zero hr hrn c.v)
  have hpositive : 0 < (pairs.card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hcard
  change avgOn pairs accept ≤ 1
  rw [avgOn_eq_sum_div hcard]
  apply (div_le_one hpositive).2
  calc
    pairs.sum accept ≤ pairs.sum (fun _ => (1 : ℝ)) :=
      Finset.sum_le_sum (fun p _ => by
        change (if ugLocalAccept A c p.1 p.2 then (1 : ℝ) else 0) ≤ 1
        split <;> norm_num)
    _ = pairs.card := by simp

omit [Fintype E] in
/-- Coordinate decoding error is nonnegative. -/
lemma coordError_nonneg (A : Labeling n r Label) (g : Fin n → Label) (i : Fin n) :
    0 ≤ coordError A g i := by
  unfold coordError
  apply avgOn_nonneg_of_nonneg
  intro S _
  split <;> norm_num

omit [Fintype E] in
/-- Acceptance on one constraint is bounded by satisfaction and the two endpoint errors. -/
lemma ugConstraintAcceptProb_le_satisfaction_add_error (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) (g : Fin n → Label) (c : Games.Unique.Constraint (Fin n) Label)
    [Decidable (Games.Unique.satisfied g c)] :
    ugConstraintAcceptProb A c ≤
      (if Games.Unique.satisfied g c then (1 : ℝ) else 0) +
        (coordError A g c.u + coordError A g c.v) := by
  by_cases hsat : Games.Unique.satisfied g c
  · rw [ite_eq_left hsat]
    exact (ugConstraintAcceptProb_le_one hr hrn A c).trans
      (le_add_of_nonneg_right (add_nonneg (coordError_nonneg A g c.u) (coordError_nonneg A g c.v)))
  · rw [ite_eq_right hsat, zero_add]
    exact ugConstraintAcceptProb_le_coordError_add_of_not_satisfied hr hrn A g c hsat

/-- Summing the local bound gives a comparison of acceptance, satisfaction, and error masses. -/
lemma ugAcceptWeight_le_satWeight_add_errorWeight (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) (g : Fin n → Label)
    (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal) :
    ugAcceptWeight A constr w ≤
      ((constraintUG constr w).satWeight g : ℝ) + ugErrorWeight A g constr w := by
  classical
  rw [constraintUG_satWeight_eq_sum_satisfied]
  unfold ugAcceptWeight ugErrorWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have he := mul_le_mul_of_nonneg_left
    (ugConstraintAcceptProb_le_satisfaction_add_error hr hrn A g (constr e))
    (NNReal.coe_nonneg (w e))
  rw [mul_add] at he
  simpa only [mul_ite, mul_one, mul_zero] using he

theorem ug_val_ge_acceptAvg_sub_errorAvg
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) (g : Fin n → Label)
    (constr : E → Games.Unique.Constraint (Fin n) Label) (w : E → NNReal) :
    (constraintUG (n := n) (Label := Label) constr w).val g
      ≥
      ugAcceptAvg (n := n) (r := r) (Label := Label) A constr w
        - ugErrorAvg (n := n) (r := r) (Label := Label) A g constr w := by
  classical
  let G := constraintUG constr w
  change ugAcceptAvg A constr w - ugErrorAvg A g constr w ≤ G.val g
  unfold ugAcceptAvg ugErrorAvg
  change
    (if 0 < (G.tot : ℝ) then ugAcceptWeight A constr w / (G.tot : ℝ) else 0) -
      (if 0 < (G.tot : ℝ) then ugErrorWeight A g constr w / (G.tot : ℝ) else 0) ≤ G.val g
  by_cases hpos : 0 < (G.tot : ℝ)
  · rw [ite_eq_left hpos, ite_eq_left hpos, ← sub_div, Games.Unique.UG.val_eq_div_of_tot_pos G g hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact sub_le_iff_le_add.mpr (ugAcceptWeight_le_satWeight_add_errorWeight hr hrn A g constr w)
  · rw [ite_eq_right hpos, ite_eq_right hpos, sub_zero]
    simp [Games.Unique.UG.val, hpos]

end

end

end Slice.UniqueTester
