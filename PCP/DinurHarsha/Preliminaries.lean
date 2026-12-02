import Probability.Events.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Preliminaries from Dinur–Harsha (Section 2.1)

This file formalises the notational preliminaries from Section 2.1 of
Dinur–Harsha, *Composition of low-error 2-query PCPs using decodable PCPs* (pairwise
agreement `agrPair`, column sets `colSet`, string-vs-set agreement `agrSet`), together with
Fact 2.1 (`fact_2_1`): an agreement lower bound used throughout the composition theorem
(Section 4).

Probabilities are those of `Probability.Events.Basic`: `Pr_i[…]` is
`Probability.eventProb` over the uniform distribution on the index type `ι`.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

variable {ι α : Type*}

/--
**Section 2.1 — Pairwise agreement.**

The relative agreement between two strings `x, y : ι → α`,
`agr(x, y) = Pr_i[x_i = y_i]`, with `i` drawn uniformly over `ι`.
-/
def agrPair [Fintype ι] (x y : ι → α) : ℝ :=
  Probability.eventProb fun i : ι => x i = y i

/--
**Section 2.1 — Column restriction `L_i`.**

For a finite set of strings `L ⊆ ι → α` and a coordinate `i ∈ ι`,
`colSet L i = { w_i : w ∈ L }` is the projection to coordinate `i`.
-/
def colSet [DecidableEq α] (L : Finset (ι → α)) (i : ι) : Finset α :=
  L.image (fun w => w i)

/--
**Section 2.1 — String-vs-set agreement.**

`agrSet x L = max_{w ∈ L} agr(x, w)` for nonempty `L`, with the
convention `agrSet x ∅ = 0`.
-/
def agrSet [Fintype ι] (x : ι → α) (L : Finset (ι → α)) : ℝ := by
  classical
  exact if h : L.Nonempty then
    (L.image (agrPair x)).max' (Finset.image_nonempty.mpr h)
  else 0

/-- Pairwise agreement is nonnegative. -/
theorem agrPair_nonneg [Fintype ι] (x y : ι → α) : 0 ≤ agrPair x y :=
  Probability.eventProb_nonneg _

/-- Pairwise agreement is at most one when the index set is nonempty. -/
theorem agrPair_le_one [Fintype ι] [Nonempty ι] (x y : ι → α) :
    agrPair x y ≤ 1 := by
  classical
  unfold agrPair Probability.eventProb Probability.avg
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  have hpt : ∀ i : ι, (if x i = y i then (1 : ℝ) else 0) ≤ 1 := by
    intro i
    by_cases h : x i = y i <;> simp [h]
  calc (∑ i : ι, if x i = y i then (1 : ℝ) else 0)
      ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hpt i)
    _ = (Fintype.card ι : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]

/-- For `w ∈ L`, the pairwise agreement is at most the set agreement. -/
theorem agrPair_le_agrSet [Fintype ι] (x : ι → α)
    {L : Finset (ι → α)} {w : ι → α} (hw : w ∈ L) :
    agrPair x w ≤ agrSet x L := by
  classical
  have hne : L.Nonempty := ⟨w, hw⟩
  unfold agrSet
  rw [dite_eq_left hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)

/-- Set agreement is nonnegative. -/
theorem agrSet_nonneg [Fintype ι] (x : ι → α) (L : Finset (ι → α)) :
    0 ≤ agrSet x L := by
  classical
  by_cases hL : L.Nonempty
  · rcases hL with ⟨w, hw⟩
    exact (agrPair_nonneg x w).trans (agrPair_le_agrSet x hw)
  · unfold agrSet
    rw [dite_eq_right hL]

/-- Membership in the column set is exactly existential witnessing. -/
theorem mem_colSet_iff [DecidableEq α] {L : Finset (ι → α)} {i : ι} {a : α} :
    a ∈ colSet L i ↔ ∃ w ∈ L, w i = a := by
  simp [colSet]

/--
**Fact 2.1 (Dinur–Harsha, p. 7).** For any string `x : ι → α` and any
finite set `L ⊆ ι → α`,
`Pr_i[x_i ∈ L_i] ≤ |L| · agr(x, L)`.

This is the multiplicative form of the displayed inequality
`agr(s, L) ≥ |L|⁻¹ · Pr_i[s_i ∈ L_i]` used in the soundness analysis of
the composition theorem (Section 4).
-/
theorem fact_2_1 [Fintype ι] [DecidableEq α]
    (x : ι → α) (L : Finset (ι → α)) :
    Probability.eventProb (fun i : ι => x i ∈ colSet L i)
      ≤ (L.card : ℝ) * agrSet x L := by
  classical
  -- Write the event `x i ∈ colSet L i` as an existential over the subtype `{w // w ∈ L}`,
  -- so that the union bound applies.
  have hpred :
      (fun i : ι => x i ∈ colSet L i) =
        (fun i : ι => ∃ w : {w // w ∈ L}, x i = w.val i) := by
    funext i
    apply propext
    constructor
    · intro hi
      rcases (mem_colSet_iff.mp hi) with ⟨w, hwL, hxw⟩
      exact ⟨⟨w, hwL⟩, hxw.symm⟩
    · rintro ⟨⟨w, hwL⟩, hi⟩
      exact mem_colSet_iff.mpr ⟨w, hwL, hi.symm⟩
  rw [hpred]
  -- Union bound over `{w // w ∈ L}`.
  have hub :
      Probability.eventProb (fun i : ι => ∃ w : {w // w ∈ L}, x i = w.val i)
        ≤ ∑ w : {w // w ∈ L}, Probability.eventProb (fun i : ι => x i = w.val i) :=
    Probability.eventProb_exists_le_sum
      (Ω := ι) (ι := {w // w ∈ L}) (fun w i => x i = w.val i)
  -- Sum-over-subtype equals sum-over-Finset of `agrPair`.
  have hsum :
      (∑ w : {w // w ∈ L}, Probability.eventProb (fun i : ι => x i = w.val i)) =
        ∑ w ∈ L, agrPair x w := by
    rw [← Finset.sum_attach L (fun w : ι → α => agrPair x w)]
    rfl
  -- Bound the per-`w` term by `agrSet x L`.
  have hbound :
      (∑ w ∈ L, agrPair x w) ≤ (L.card : ℝ) * agrSet x L := by
    calc (∑ w ∈ L, agrPair x w)
        ≤ ∑ _w ∈ L, agrSet x L :=
          Finset.sum_le_sum (fun w hw => agrPair_le_agrSet x hw)
      _ = (L.card : ℝ) * agrSet x L := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc Probability.eventProb (fun i : ι => ∃ w : {w // w ∈ L}, x i = w.val i)
      ≤ ∑ w : {w // w ∈ L}, Probability.eventProb (fun i : ι => x i = w.val i) := hub
    _ = ∑ w ∈ L, agrPair x w := hsum
    _ ≤ (L.card : ℝ) * agrSet x L := hbound

end

end
end PCP.DinurHarsha
