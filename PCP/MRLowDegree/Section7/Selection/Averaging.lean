import Probability.Events.ThresholdDensity
import Probability.Events.Card
import Probability.Events.Product

/-!
# Averaging step of the large-clique argument

Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
starts with a large clique of hyperplanes and first extracts parallel families containing many
clique members. The finite-probability step is the following: if the average slice density is
larger than `θ + β` (with `0 ≤ θ`), then the set of directions whose slice density is larger than
`θ` has probability larger than `β`; in particular, when `β ≥ 0`, such a direction exists.

This file applies the threshold bounds from `Probability.Events.ThresholdDensity` to product
fibers and finite sets, and concludes that a subset of `Direction × Slice` of density greater
than `n / |Slice| + 1 / |Direction|` contains two distinct directions with `n + 1` selected
slices each. In the geometric application `Direction` indexes direction hyperplanes and `Slice`
affine offsets.
-/

namespace PCP.MRLowDegree
section
open Probability


noncomputable section

open scoped BigOperators
open Probability

variable {Ω Direction Slice : Type*}

/-- Positive event probability implies that the event is nonempty. -/
theorem exists_of_eventProb_pos [Fintype Ω] {E : Ω → Prop}
    (hprob : 0 < eventProb E) :
    ∃ ω : Ω, E ω := by
  by_contra hnone
  have heq :
      E = fun _ω : Ω => False := by
    funext ω
    apply propext
    constructor
    · intro hω
      exact False.elim (hnone ⟨ω, hω⟩)
    · intro hfalse
      exact False.elim hfalse
  rw [heq, eventProb_false] at hprob
  linarith

/--
If an event has probability larger than a nonnegative number, then it is
nonempty.
-/
theorem exists_of_eventProb_gt_nonneg [Fintype Ω] {E : Ω → Prop} {β : ℝ}
    (hβ_nonneg : 0 ≤ β) (hprob : β < eventProb E) :
    ∃ ω : Ω, E ω :=
  exists_of_eventProb_pos (hβ_nonneg.trans_lt hprob)

/--
Product/fiber form of the averaging step. If `0 ≤ θ` and a subset of
`Direction × Slice` has density larger than `θ + β`, then the set of
directions whose fiber density exceeds `θ` has density larger than `β`.
-/
theorem eventProb_direction_density_gt_of_product_density_gt
    [Fintype Direction] [Nonempty Direction] [Fintype Slice]
    (Mem : Direction → Slice → Prop) {θ β : ℝ}
    (hθ_nonneg : 0 ≤ θ)
    (havg :
      θ + β < eventProb (fun p : Direction × Slice => Mem p.1 p.2)) :
    β <
      eventProb (fun d : Direction => θ < eventProb (fun s : Slice => Mem d s)) := by
  let density : Direction → ℝ := fun d => eventProb (fun s : Slice => Mem d s)
  have hdensity_le_one : ∀ d : Direction, density d ≤ 1 := by
    intro d
    exact eventProb_le_one (fun s : Slice => Mem d s)
  have hprod :
      eventProb (fun p : Direction × Slice => Mem p.1 p.2) =
        Probability.avg density := by
    rw [eventProb_prod_eq_avg_right]
  rw [hprod] at havg
  exact eventProb_gt_threshold_gt_of_avg_gt
    (Ω := Direction) density hθ_nonneg hdensity_le_one havg

/--
Existential form of the same step: under the same density hypothesis and
`β ≥ 0`, some direction has fiber density larger than `θ`.
-/
theorem exists_direction_density_gt_of_product_density_gt
    [Fintype Direction] [Nonempty Direction] [Fintype Slice]
    (Mem : Direction → Slice → Prop) {θ β : ℝ}
    (hθ_nonneg : 0 ≤ θ) (hβ_nonneg : 0 ≤ β)
    (havg :
      θ + β < eventProb (fun p : Direction × Slice => Mem p.1 p.2)) :
    ∃ d : Direction, θ < eventProb (fun s : Slice => Mem d s) :=
  exists_of_eventProb_gt_nonneg hβ_nonneg
    (eventProb_direction_density_gt_of_product_density_gt
      (Direction := Direction) (Slice := Slice) Mem hθ_nonneg havg)

/-- The finite set of points satisfying an event, using classical decidability internally. -/
noncomputable def eventFinset [Fintype Ω] (E : Ω → Prop) : Finset Ω := by
  classical
  exact (Finset.univ : Finset Ω).filter E

/--
Cardinality extraction from a strict density bound.  If an event in a finite
space has probability greater than `n / |Ω|`, then more than `n` points satisfy
the event.
-/
theorem card_lt_filter_card_of_card_div_lt_eventProb
    [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (E : Ω → Prop) {n : ℕ}
    (hprob : (n : ℝ) / (Fintype.card Ω : ℝ) < eventProb E) :
    n < (eventFinset E).card := by
  classical
  unfold eventProb at hprob
  rw [@Probability.avg_dite_indicator Ω _ _ E (Classical.decPred E)] at hprob
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card Ω)
  have hreal :
      (n : ℝ) <
        ((eventFinset E).card : ℝ) := by
    unfold eventFinset
    exact (div_lt_div_iff_of_pos_right hcard_pos).1 hprob
  exact_mod_cast hreal

/--
If a finite event has probability more than one point's worth of mass, then it
contains two distinct points.  This is the abstract form of the MR statement
that density `> 1/|H|` among direction hyperplanes gives two distinct
directions.
-/
theorem exists_two_distinct_of_eventProb_gt_inv_card
    [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (E : Ω → Prop)
    (hprob : 1 / (Fintype.card Ω : ℝ) < eventProb E) :
    ∃ a b : Ω, a ≠ b ∧ E a ∧ E b := by
  classical
  have hcard :
      1 < (eventFinset E).card := by
    simpa using
      card_lt_filter_card_of_card_div_lt_eventProb
        (Ω := Ω) E (n := 1) (by simpa using hprob)
  let s : Finset Ω := eventFinset E
  have hs_pos : 0 < s.card := Nat.lt_trans Nat.zero_lt_one hcard
  rcases Finset.card_pos.mp hs_pos with ⟨a, ha⟩
  have herase_pos : 0 < (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    exact Nat.sub_pos_of_lt hcard
  rcases Finset.card_pos.mp herase_pos with ⟨b, hb⟩
  have hbmem : b ∈ s := Finset.mem_of_mem_erase hb
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  refine ⟨a, b, ?_, ?_, ?_⟩
  · exact hba.symm
  · exact (by
      unfold s eventFinset at ha
      exact (Finset.mem_filter.mp ha).2)
  · exact (by
      unfold s eventFinset at hbmem
      exact (Finset.mem_filter.mp hbmem).2)

/--
Fiber-count version used after selecting a good direction: if a direction's
fiber density is greater than `n / |Slice|`, then it contains more than `n`
slices.  In MR Lemma 7.3 this turns density `> 2d/|F|` into at least
`2d + 1` clique hyperplanes in the parallel family.
-/
theorem fiber_card_gt_of_density_gt_card_div
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (Mem : Slice → Prop) {n : ℕ}
    (hprob : (n : ℝ) / (Fintype.card Slice : ℝ) < eventProb Mem) :
    n < (eventFinset Mem).card :=
  card_lt_filter_card_of_card_div_lt_eventProb
    (Ω := Slice) Mem hprob

/--
The finite two-family extraction step in MR Lemma 7.3.  If a subset of
`Direction × Slice` has density larger than
`n / |Slice| + 1 / |Direction|`, then there are two distinct directions whose
fibers each contain more than `n` slices.

In the geometric instantiation, `Direction` is the set of `H`-direction
hyperplanes and `Slice` is the affine offset in one parallel family.  Taking
`n = 2d` gives the two rich parallel families used for the interpolation
argument.
-/
theorem exists_two_directions_with_fiber_card_gt_of_product_density_gt
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (Mem : Direction → Slice → Prop) {n : ℕ}
    (havg :
      (n : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        eventProb (fun p : Direction × Slice => Mem p.1 p.2)) :
    ∃ d₁ d₂ : Direction, d₁ ≠ d₂ ∧
      n < (eventFinset (fun s : Slice => Mem d₁ s)).card ∧
        n < (eventFinset (fun s : Slice => Mem d₂ s)).card := by
  classical
  let θ : ℝ := (n : ℝ) / (Fintype.card Slice : ℝ)
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hprob :
      1 / (Fintype.card Direction : ℝ) <
        eventProb
          (fun d : Direction => θ < eventProb (fun s : Slice => Mem d s)) :=
    eventProb_direction_density_gt_of_product_density_gt
      (Direction := Direction) (Slice := Slice) Mem hθ_nonneg (by
        simpa [θ] using havg)
  rcases exists_two_distinct_of_eventProb_gt_inv_card
      (Ω := Direction)
      (E := fun d : Direction => θ < eventProb (fun s : Slice => Mem d s))
      hprob with
    ⟨d₁, d₂, hd_ne, hd₁, hd₂⟩
  refine ⟨d₁, d₂, hd_ne, ?_, ?_⟩
  · exact fiber_card_gt_of_density_gt_card_div
      (Slice := Slice) (Mem := fun s : Slice => Mem d₁ s) (by
        simpa [θ] using hd₁)
  · exact fiber_card_gt_of_density_gt_card_div
      (Slice := Slice) (Mem := fun s : Slice => Mem d₂ s) (by
        simpa [θ] using hd₂)

/--
If a fiber has density greater than `n / |Slice|`, then it contains a finset of
cardinality `n + 1`.
-/
theorem exists_fiber_subfinset_card_eq_succ_of_density_gt_card_div
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (Mem : Slice → Prop) {n : ℕ}
    (hprob : (n : ℝ) / (Fintype.card Slice : ℝ) < eventProb Mem) :
    ∃ T : Finset Slice, T ⊆ eventFinset Mem ∧ T.card = n + 1 := by
  classical
  have hcard : n < (eventFinset Mem).card :=
    fiber_card_gt_of_density_gt_card_div (Slice := Slice) Mem hprob
  exact Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)

/--
Selected two-family form of the MR Lemma 7.3 averaging step.  A set in
`Direction × Slice` with density larger than
`n / |Slice| + 1 / |Direction|` yields two distinct directions and selected
subfamilies of `n + 1` slices in each fiber.
-/
theorem exists_two_directions_with_selected_fibers_of_product_density_gt
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (Mem : Direction → Slice → Prop) {n : ℕ}
    (havg :
      (n : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        eventProb (fun p : Direction × Slice => Mem p.1 p.2)) :
    ∃ d₁ d₂ : Direction, ∃ T₁ T₂ : Finset Slice,
      d₁ ≠ d₂ ∧
        T₁ ⊆ eventFinset (fun s : Slice => Mem d₁ s) ∧
        T₁.card = n + 1 ∧
        T₂ ⊆ eventFinset (fun s : Slice => Mem d₂ s) ∧
        T₂.card = n + 1 := by
  rcases exists_two_directions_with_fiber_card_gt_of_product_density_gt
      (Direction := Direction) (Slice := Slice) Mem havg with
    ⟨d₁, d₂, hd_ne, hd₁, hd₂⟩
  rcases Finset.exists_subset_card_eq (Nat.succ_le_of_lt hd₁) with
    ⟨T₁, hT₁_subset, hT₁_card⟩
  rcases Finset.exists_subset_card_eq (Nat.succ_le_of_lt hd₂) with
    ⟨T₂, hT₂_subset, hT₂_card⟩
  exact ⟨d₁, d₂, T₁, T₂, hd_ne, hT₁_subset, hT₁_card, hT₂_subset, hT₂_card⟩

/--
Cardinality form of the selected two-family extraction step.  This is the
shape used in MR Lemma 7.3: a large subset `U` of the product parameter space
has density greater than `n / |Slice| + 1 / |Direction|`, hence two distinct
directions have selected fibers of size `n + 1`.
-/
theorem exists_two_directions_with_selected_fibers_of_finset_density_gt
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (U : Finset (Direction × Slice)) {n : ℕ}
    (havg :
      (n : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        (U.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ)) :
    ∃ d₁ d₂ : Direction, ∃ T₁ T₂ : Finset Slice,
      d₁ ≠ d₂ ∧
        T₁ ⊆ eventFinset (fun s : Slice => (d₁, s) ∈ U) ∧
        T₁.card = n + 1 ∧
        T₂ ⊆ eventFinset (fun s : Slice => (d₂, s) ∈ U) ∧
        T₂.card = n + 1 := by
  classical
  have hevent :
      eventProb (fun p : Direction × Slice => (p.1, p.2) ∈ U) =
        (U.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ) := by
    have hpred :
        (fun p : Direction × Slice => (p.1, p.2) ∈ U) =
          fun p : Direction × Slice => p ∈ U := by
      funext p
      cases p
      rfl
    rw [hpred, eventProb_mem_finset]
  apply exists_two_directions_with_selected_fibers_of_product_density_gt
    (Direction := Direction) (Slice := Slice)
    (Mem := fun d s => (d, s) ∈ U)
  rwa [hevent]

end

end
end PCP.MRLowDegree
