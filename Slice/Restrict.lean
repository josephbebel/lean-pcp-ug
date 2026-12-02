import Probability.Average.Basic
import Slice.Basic
import Slice.Walk
import Slice.Compression.Step
import Slice.Fiber.PairDecomposition
import Slice.BlockBump
import Slice.BlockBump.AvgMinTail
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean  -- for `fiberMember`
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

/-!
# Restriction to coordinate cylinders

This file restricts functions and families on `Slice n r` to the cylinders `{S : i ∈ S}` and
`{S : i ∉ S}` cut out by one coordinate. The main operation restricts an indicator `1_U` to the
slices containing a fixed coordinate `i` and views the result as a function on the
`(r-1)`-slices avoiding `i`.

## Main definitions

* `FiberAvoid n r i`: the `(r-1)`-slices avoiding coordinate `i`.
* `FiberAvoid_equiv_Slice`: `FiberAvoid n r i ≃ Slice (n-1) (r-1)`, by reindexing coordinates.
* `SliceAvoid n r i`: the `r`-slices avoiding coordinate `i`.
* `indicatorRestrictAt`: the indicator restricted to the cylinder `{S : i ∈ S}`.
* `restrictFnAt`: the restriction of a function to `{S : i ∈ S}`.
* `restrictOutFnAt`: the restriction of a function to `{S : i ∉ S}`.
* `condEnergy`: the energy of a function conditioned on a predicate.

## Main results

* `mean_indicator_restrictAt_eq_conditionalMean`: the mean of the restricted indicator is the
  conditional mean `E[1_U | i ∈ S]`.
* `one_step_density_increment`: if `E[1_U | i ∈ S] ≥ μ + Δ`, the restricted family has density
  at least `μ + Δ`.
* `mean_restrictFnAt_eq_conditionalAvg`, `mean_restrictOutFnAt_eq_conditionalAvg_notIn`: the
  means of the two restrictions of a general function.
* `energy_decomposition_by_coordinate`: `E(f) = θ·E_in + (1-θ)·E_out` with `θ = r/n`.

Conditioning on `i ∈ S` and deleting `i` turns a family on `Slice n r` into a family on
`Slice (n-1) (r-1)` (identified with `FiberAvoid n r i`) whose density is the conditional mean;
this is the step of a density-increment argument.
-/

open BigOperators

namespace Slice
open Probability Slice.UniqueTester

variable {n r : ℕ} [DecidableEq (Fin n)]

/-! ### The density `θ = r/n`

Positivity of `θ = r/n` and `1 - θ`, and `1 - θ = (n-r)/n`, used in particular in
`energy_decomposition_by_coordinate`.
-/

omit [DecidableEq (Fin n)] in
/-- r/n is strictly positive when 0 < r ≤ n. -/
private lemma theta_pos' (hr : 0 < r) (hrn : r ≤ n) : 0 < (r : ℝ) / (n : ℝ) :=
  div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hr hrn))

omit [DecidableEq (Fin n)] in
/-- r/n < 1 when r < n. -/
private lemma theta_lt_one' (hrn : r < n) : (r : ℝ) / (n : ℝ) < 1 := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrn)
  exact (div_lt_one hnpos).mpr (Nat.cast_lt.mpr hrn)

omit [DecidableEq (Fin n)] in
/-- 1 - r/n > 0 when r < n. -/
private lemma one_minus_theta_pos' (hrn : r < n) : 0 < 1 - (r : ℝ) / (n : ℝ) :=
  sub_pos.mpr (theta_lt_one' hrn)

omit [DecidableEq (Fin n)] in
/-- r/n ≠ 0 when 0 < r ≤ n. -/
private lemma theta_ne_zero' (hr : 0 < r) (hrn : r ≤ n) : (r : ℝ) / (n : ℝ) ≠ 0 :=
  ne_of_gt (theta_pos' hr hrn)

omit [DecidableEq (Fin n)] in
/-- 1 - r/n ≠ 0 when r < n. -/
private lemma one_minus_theta_ne_zero' (hrn : r < n) : 1 - (r : ℝ) / (n : ℝ) ≠ 0 :=
  ne_of_gt (one_minus_theta_pos' hrn)

omit [DecidableEq (Fin n)] in
/-- Algebraic identity: 1 - r/n = (n-r)/n. -/
private lemma one_sub_theta_eq' (hr : 0 < r) (hrn : r ≤ n) :
    1 - (r : ℝ) / (n : ℝ) = ((n - r : ℕ) : ℝ) / (n : ℝ) := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hr hrn)
  rw [Nat.cast_sub hrn]
  field_simp [hnpos.ne']

/-- **Fiber subtype avoiding a coordinate.**

The type of `(r-1)`-slices that do not contain coordinate `i`. These correspond
to fibers in the restriction operation. -/
@[reducible] def FiberAvoid (n r : ℕ) (i : Fin n) : Type :=
  { F : Slice n (r - 1) // i ∉ (F : Slice n (r - 1)).1 }

@[reducible] instance (priority := low) instFintypeFiberAvoid (n r : ℕ) (i : Fin n) :
  Fintype (FiberAvoid n r i) :=
  inferInstanceAs (Fintype { F : Slice n (r - 1) // i ∉ F.1 })

/-! ### Reindexing: `FiberAvoid n r i ≃ Slice (n-1) (r-1)`

The equivalence between `FiberAvoid n r i` (subsets of `Fin n` of size `r-1` avoiding `i`) and
`Slice (n-1) (r-1)` (subsets of `Fin (n-1)` of size `r-1`) reindexes coordinates:
- forward: `j < i ↦ j`, `j > i ↦ j-1`;
- backward: `j < i ↦ j`, `j ≥ i ↦ j+1`.

It lets a function on `FiberAvoid n r i` be read as a function on the smaller slice.
-/

section TypeTransport

variable (hn : 1 ≤ n) (i : Fin n)

/-- Embed Fin (n-1) into Fin n, skipping coordinate i.
    j < i ↦ j, j ≥ i ↦ j+1 -/
def embedSkip (j : Fin (n - 1)) : Fin n :=
  if h : j.val < i.val then
    ⟨j.val, by have := j.isLt; omega⟩
  else
    ⟨j.val + 1, by have := j.isLt; have := i.isLt; omega⟩

/-- Extract from Fin n \ {i} to Fin (n-1).
    j < i ↦ j, j > i ↦ j-1 -/
def extractSkip (j : Fin n) (hj : j ≠ i) : Fin (n - 1) :=
  if h : j.val < i.val then
    ⟨j.val, by have := i.isLt; omega⟩
  else
    ⟨j.val - 1, by
      have hgt : j.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (Fin.val_ne_of_ne hj).symm
      have := j.isLt
      omega⟩

omit [DecidableEq (Fin n)] in
/-- embedSkip never hits i. -/
lemma embedSkip_ne (j : Fin (n - 1)) : embedSkip hn i j ≠ i := by
  unfold embedSkip
  split_ifs with h
  · intro heq
    simp only [Fin.ext_iff] at heq
    omega
  · intro heq
    simp only [Fin.ext_iff] at heq
    omega

omit [DecidableEq (Fin n)] in
/-- embedSkip is injective. -/
lemma embedSkip_injective : Function.Injective (embedSkip hn i) := by
  intro a b hab
  unfold embedSkip at hab
  by_cases ha : a.val < i.val <;> by_cases hb : b.val < i.val
  · simp only [ha, ↓reduceDIte, Fin.mk.injEq, hb] at hab; exact Fin.ext hab
  · simp only [ha, ↓reduceDIte, hb, Fin.mk.injEq] at hab
    have := a.isLt; have := b.isLt; omega
  · simp only [ha, ↓reduceDIte, hb, Fin.mk.injEq] at hab
    have := a.isLt; have := b.isLt; omega
  · simp only [ha, ↓reduceDIte, hb, Fin.mk.injEq] at hab; exact Fin.ext (by omega)

omit [DecidableEq (Fin n)] in
/-- extractSkip ∘ embedSkip = id. -/
lemma extractSkip_embedSkip (j : Fin (n - 1)) :
    extractSkip hn i (embedSkip hn i j) (embedSkip_ne hn i j) = j := by
  unfold embedSkip extractSkip
  by_cases h : j.val < i.val
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte, Nat.add_sub_cancel]
    have := j.isLt
    have hi := i.isLt
    split_ifs with h2
    · omega
    · rfl

/-- embedSkip ∘ extractSkip = id. -/
lemma embedSkip_extractSkip (j : Fin n) (hj : j ≠ i) :
    embedSkip hn i (extractSkip hn i j hj) = j := by
  unfold embedSkip extractSkip
  by_cases h : j.val < i.val
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have hne := Fin.val_ne_of_ne hj
    have := j.isLt
    split_ifs with h2
    · omega
    · simp only [Nat.sub_add_cancel (by omega : 1 ≤ j.val)]

end TypeTransport

section ReindexFinset

variable (hn : 1 ≤ n) (i : Fin n)

/-- Reindex a Finset from `Fin n` (avoiding i) to `Fin (n-1)`. -/
def reindexAvoid (F : Finset (Fin n)) (hF : i ∉ F) :
    Finset (Fin (n - 1)) :=
  F.attach.image fun ⟨j, hj⟩ =>
    extractSkip hn i j (fun heq => hF (heq ▸ hj))

/-- Reindex a Finset from `Fin (n-1)` to `Fin n` (avoiding i). -/
def reindexInsert (T : Finset (Fin (n - 1))) :
    Finset (Fin n) :=
  T.image (embedSkip hn i)

/-- The reindexed set avoids i. -/
lemma reindexInsert_avoids (T : Finset (Fin (n - 1))) :
    i ∉ reindexInsert hn i T := by
  unfold reindexInsert
  simp only [Finset.mem_image, not_exists, not_and]
  intro j _
  exact embedSkip_ne hn i j

/-- Cardinality is preserved by reindexInsert. -/
lemma card_reindexInsert (T : Finset (Fin (n - 1))) :
    (reindexInsert hn i T).card = T.card := by
  unfold reindexInsert
  exact Finset.card_image_of_injective _ (embedSkip_injective hn i)

/-- Cardinality is preserved by reindexAvoid. -/
lemma card_reindexAvoid (F : Finset (Fin n)) (hF : i ∉ F) :
    (reindexAvoid hn i F hF).card = F.card := by
  unfold reindexAvoid
  rw [Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have ha_ne : a ≠ i := fun h => hF (h ▸ ha)
    have hb_ne : b ≠ i := fun h => hF (h ▸ hb)
    have heq : extractSkip hn i a ha_ne = extractSkip hn i b hb_ne := hab
    have h1 : embedSkip hn i (extractSkip hn i a ha_ne) = a := embedSkip_extractSkip hn i a ha_ne
    have h2 : embedSkip hn i (extractSkip hn i b hb_ne) = b := embedSkip_extractSkip hn i b hb_ne
    rw [heq, h2] at h1
    simp only [Subtype.mk.injEq]
    exact h1.symm

end ReindexFinset

section FiberAvoidEquiv

variable (hn : 1 ≤ n) (i : Fin n)

/-- The equivalence between FiberAvoid and Slice (n-1) (r-1).

Maps an (r-1)-subset of {0,...,n-1} avoiding coordinate i to an (r-1)-subset
of {0,...,n-2} by reindexing: j < i stays j, j > i becomes j-1. -/
def FiberAvoid_equiv_Slice :
    FiberAvoid n r i ≃ Slice (n - 1) (r - 1) where
  toFun := fun ⟨F, hF⟩ =>
    ⟨reindexAvoid hn i F.1 hF, by
      rw [card_reindexAvoid]
      exact F.2⟩
  invFun := fun T =>
    ⟨⟨reindexInsert hn i T.1, by
        rw [card_reindexInsert]
        exact T.2⟩,
     reindexInsert_avoids hn i T.1⟩
  left_inv := fun ⟨F, hF⟩ => by
    simp only
    apply Subtype.ext
    apply Subtype.ext
    ext x
    simp only [reindexInsert, reindexAvoid, Finset.mem_image, Finset.mem_attach,
               true_and, Subtype.exists]
    constructor
    · -- forward: `x ∈ reindexInsert (reindexAvoid F) → x ∈ F`
      rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
      -- `x = embedSkip (extractSkip z) = z`
      have hz_ne : z ≠ i := fun h => hF (h ▸ hz)
      rw [← hzy] at hyx
      rw [embedSkip_extractSkip hn i z hz_ne] at hyx
      rw [← hyx]
      exact hz
    · -- backward
      intro hx
      have hx_ne : x ≠ i := fun h => hF (h ▸ hx)
      refine ⟨extractSkip hn i x hx_ne, ⟨x, hx, rfl⟩, ?_⟩
      exact embedSkip_extractSkip hn i x hx_ne
  right_inv := fun T => by
    simp only
    apply Subtype.ext
    ext x
    simp only [reindexAvoid, reindexInsert, Finset.mem_image, Finset.mem_attach,
               true_and, Subtype.exists]
    constructor
    · -- forward: `x ∈ reindexAvoid (reindexInsert T) → x ∈ T`
      rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
      -- `x = extractSkip (embedSkip z) = z`
      have key : extractSkip hn i (embedSkip hn i z) (embedSkip_ne hn i z) = z :=
        extractSkip_embedSkip hn i z
      simp only [← hzy, key] at hyx
      rw [← hyx]
      exact hz
    · -- backward
      intro hx
      refine ⟨embedSkip hn i x, ⟨x, hx, rfl⟩, ?_⟩
      exact extractSkip_embedSkip hn i x

/-- The cardinality of FiberAvoid equals the cardinality of Slice (n-1) (r-1). -/
lemma card_FiberAvoid_eq_card_Slice (hn' : 1 ≤ n) (i' : Fin n) :
    Fintype.card (FiberAvoid n r i') = Fintype.card (Slice (n - 1) (r - 1)) :=
  Fintype.card_congr (FiberAvoid_equiv_Slice hn' i')

/-- Mean is preserved under the FiberAvoid ≃ Slice equivalence.

If f : FiberAvoid → ℝ and g : Slice (n-1) (r-1) → ℝ are related by the equivalence
(i.e., g = f ∘ equiv.symm), then avg f = avg g. -/
lemma avg_FiberAvoid_eq_avg_Slice (hn' : 1 ≤ n) (i' : Fin n)
    (f : FiberAvoid n r i' → ℝ) :
    avg f = avg (f ∘ (FiberAvoid_equiv_Slice hn' i').symm) := by
  unfold avg
  rw [card_FiberAvoid_eq_card_Slice hn' i']
  congr 1
  rw [← Equiv.sum_comp (FiberAvoid_equiv_Slice hn' i')]
  congr 1
  ext x
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end FiberAvoidEquiv

/-- **Restricted indicator on fibers.**

The indicator of `U` restricted to slices containing `i`, viewed as a function
on `(r-1)`-fibers avoiding `i`. Concretely, `indicatorRestrictAt U i F = 1_U(F ∪ {i})`. -/
def indicatorRestrictAt (hr : 0 < r)
    (U : Finset (Slice n r)) (i : Fin n) :
    FiberAvoid n r i → ℝ :=
  fun F0 =>
    let F := F0.val
    have hi : i ∉ F.1 := F0.property
    -- `fiberMember` puts `i` back
    indicator U (fiberMember hr F i hi)

/-- **Indicator sum equals filter cardinality.** Sum of 0/1 indicators = |filter|. -/
lemma sum_indicator_eq_card_filter {α : Type*} [Fintype α]
    (Q : α → Prop) [DecidablePred Q] :
  (∑ x : α, (if Q x then (1 : ℝ) else 0)) =
  (Finset.card (Finset.univ.filter Q) : ℝ) := by
  classical
  have : (Finset.univ : Finset α).sum (fun x => (if Q x then (1 : ℝ) else 0))
      =
      (Finset.card ((Finset.univ : Finset α).filter Q) : ℝ) := by
    classical
    simp
  simp

/-- Filter swap: {x | Q x ∧ x ∈ U} on univ equals U.filter Q. -/
lemma filter_univ_and_mem_eq_filter_subset {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (Q : α → Prop) [DecidablePred Q] :
  ((Finset.univ : Finset α).filter (fun x => Q x ∧ x ∈ U)) = U.filter Q := by
  ext x
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨_, hPU⟩
    exact Finset.mem_filter.mpr ⟨(And.right hPU), (And.left hPU)⟩
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hU, hQ⟩
    have : x ∈ (Finset.univ : Finset α) := Finset.mem_univ _
    exact Finset.mem_filter.mpr ⟨this, And.intro hQ hU⟩

/-- Cardinality of a subtype equals cardinality of the filtered base type. -/
lemma card_subtype_eq_card_filter {α : Type*} [Fintype α]
    (Q : α → Prop) [DecidablePred Q] :
  (Fintype.card {x : α // Q x} : ℝ) =
  (Finset.card (Finset.univ.filter Q) : ℝ) := by
  classical
  let E :
    {x : α // Q x} ≃
    {x : α // x ∈ (Finset.univ : Finset α).filter Q} :=
  { toFun := fun x =>
      ⟨ x.val,
        by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩ ⟩
  , invFun := fun y =>
      ⟨ y.val,
        by
          have := (Finset.mem_filter.mp y.property).2
          exact this ⟩
  , left_inv := by
      intro x; cases x; rfl
  , right_inv := by
      intro y; cases y with
      | mk x hx =>
        have : x ∈ (Finset.univ : Finset α) ∧ Q x :=
          Finset.mem_filter.mp hx
        simp }
  have hcard :=
    (Fintype.card_congr E : Fintype.card {x : α // Q x}
       = Fintype.card {x : α // x ∈ (Finset.univ : Finset α).filter Q})
  have subtype_card : Fintype.card {x : α // x ∈ (Finset.univ : Finset α).filter Q} =
            (Finset.univ.filter Q).card := by
    classical
    simpa using (Finset.card_subtype (s := (Finset.univ : Finset α)) (p := Q))
  have h_eq : (Fintype.card {x : α // Q x} : ℝ) =
              (Finset.card (Finset.univ.filter Q) : ℝ) := by
    have : (Fintype.card {x : α // Q x} : Nat) = (Finset.univ.filter Q).card :=
      hcard.trans subtype_card
    exact congrArg Nat.cast this
  exact h_eq

/-- Sum of 0/1 indicators for coordinate membership equals cardinality of filtered slices. -/
lemma sum_indicator_coord_in_slices_eq_card_filter (i : Fin n) :
  (∑ S : Slice n r, (if i ∈ S.1 then (1 : ℝ) else 0)) =
  (Finset.card ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)) : ℝ) := by
  -- a sum of 0/1 indicators is the cardinality of the filtered set
  have h_eq : ∀ S : Slice n r, (if i ∈ S.1 then (1 : ℝ) else 0) =
                                (if S ∈ (Finset.univ.filter fun x => i ∈ x.1) then 1 else 0) := by
    intro S
    by_cases h : i ∈ S.1
    · simp only [h, ite_true]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ite_true]
    · simp only [h, ite_false]
      have : S ∉ (Finset.univ.filter fun x => i ∈ x.1) := by
        simp [Finset.mem_filter, h]
      simp [this]
  classical
  apply sum_indicator_eq_card_filter

/-- Card of r-slices containing i equals (r/n) times total number of r-slices. -/
lemma card_slices_with_coord_eq_prob_times_total
    (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
  (Finset.card
    ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∈ S.1)) : ℝ)
  = ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := by
  classical
  have hprob := prob_coord_present hr hrn i
  unfold avg at hprob
  have h_sum_eq_card := sum_indicator_coord_in_slices_eq_card_filter (n := n) (r := r) i
  have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
    norm_cast
    exact card_slice_pos hrn
  rw [← h_sum_eq_card]
  have h_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := ne_of_gt h_card_pos
  have h_eq : (∑ S : Slice n r, (if i ∈ S.1 then (1 : ℝ) else 0)) =
              ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := by
    rw [show ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) = ↑(Fintype.card (Slice n r)) * ↑r / ↑n by ring]
    field_simp [h_ne] at hprob ⊢
    convert hprob
  exact h_eq

/-- Sum over a subtype equals conditional sum over the full type. -/
lemma sum_subtype_eq_sum_dite {α : Type*} [Fintype α]
    (Q : α → Prop) [DecidablePred Q]
    (f : {x : α // Q x} → ℝ) :
  (∑ x : {a // Q a}, f x) =
  (∑ a : α, if h : Q a then f ⟨a, h⟩ else 0) := by
  classical
  simp only [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  have hs : ∀ x : α, x ∈ Finset.univ.filter Q ↔ Q x := by simp
  let e : {a : α // Q a} ≃ {a : α // a ∈ Finset.univ.filter Q} :=
    ⟨fun ⟨a, ha⟩ => ⟨a, (hs a).mpr ha⟩,
     fun ⟨a, ha⟩ => ⟨a, (hs a).mp ha⟩,
     fun ⟨a, ha⟩ => by simp,
     fun ⟨a, ha⟩ => by simp⟩
  exact Fintype.sum_equiv e
    (fun x => f x)
    (fun (x : {a : α // a ∈ Finset.univ.filter Q}) => f ⟨x.val, (hs x.val).mp x.property⟩)
    (fun _ => rfl)

/-- Sum of fiberMember indicators equals cardinality of filtered slices containing i. -/
lemma sum_fiberMember_in_U_eq_card_filter
    (hr : 0 < r) (U : Finset (Slice n r)) (i : Fin n) :
  (∑ F : Slice n (r - 1),
    (if h : i ∉ F.1
     then (if fiberMember hr F i h ∈ U then (1 : ℝ) else 0)
     else 0))
  =
  (Finset.card
    ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1 ∧ S ∈ U)) : ℝ) := by
  -- `{S | i ∈ S ∧ S ∈ U} = U.filter (i ∈ ·)`; then count through the `(r-1)`-fibers
  have hswap :
      ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1 ∧ S ∈ U))
    =
      U.filter (fun S : Slice n r => i ∈ S.1) :=
    filter_univ_and_mem_eq_filter_subset U (fun S => i ∈ S.1)
  have hbase :=
    (card_filter_coord_via_fibers hr U i)
  have := hbase.symm
  simpa [hswap] using this

/-- Card of (r-1)-fibers avoiding i equals (r/n) times total r-slices. -/
lemma card_fibers_avoiding_coord_eq_prob_times_total
    (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
  (Finset.card
    ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.1)) : ℝ)
  =
  ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := by
  classical
  -- `card_filter_coord_all_via_fibers` counts the `r`-slices containing `i` by the
  -- `(r-1)`-fibers avoiding `i`; `card_slices_with_coord_eq_prob_times_total` counts the same
  -- slices as `(r/n) * |Slice n r|`.
  have hAll :
    (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∈ S.1)) : ℝ)
    =
    (∑ F : Slice n (r - 1), if i ∉ F.1 then (1 : ℝ) else 0) :=
    (card_filter_coord_all_via_fibers hr i)
  have hprob :
    avg (fun S : Slice n r => if i ∈ S.1 then (1 : ℝ) else 0) = (r : ℝ) / (n : ℝ) := by
    convert prob_coord_present hr hrn i
  have hNumEq :
    (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∈ S.1)) : ℝ)
    = ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) :=
    card_slices_with_coord_eq_prob_times_total hr hrn i
  classical
  have hsum1 :
    (∑ F : Slice n (r - 1), (if i ∉ F.1 then (1 : ℝ) else 0))
    =
    (Finset.card
      ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.1)) : ℝ) :=
    sum_indicator_eq_card_filter (fun (F : Slice n (r - 1)) => i ∉ F.1)
  have : (Finset.card
            ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.1)) : ℝ)
         =
          (∑ F : Slice n (r - 1), (if i ∉ F.1 then (1 : ℝ) else 0)) := by
    simpa using hsum1.symm
  calc
    (Finset.card
      ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.1)) : ℝ)
        = (∑ F : Slice n (r - 1), (if i ∉ F.1 then (1 : ℝ) else 0)) := this
    _ = (Finset.card
           ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∈ S.1)) : ℝ)
          := hAll.symm
    _ = ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := hNumEq

/-- **Restricted mean equals conditional mean.**

The average of the restricted indicator over fibers equals the conditional mean
`E[1_U | i in S]`. This is the key identity connecting fiber averages to
conditional expectations. -/
lemma mean_indicator_restrictAt_eq_conditionalMean
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
  avg (indicatorRestrictAt hr U i)
  =
  conditionalMean (indicator U) i := by
  classical

  -- numerator: the sum over `FiberAvoid n r i` as a guarded sum over all `(r-1)`-slices
  have hsum_to_count :
      (∑ F0 : FiberAvoid n r i,
         indicatorRestrictAt hr U i F0)
    =
      (∑ F : Slice n (r - 1),
        (if h : i ∉ F.1
         then (if fiberMember hr F i h ∈ U then (1 : ℝ) else 0)
         else 0)) := by
    classical
    unfold FiberAvoid indicatorRestrictAt indicator
    conv_lhs => arg 2; ext F0; simp only []
    convert sum_subtype_eq_sum_dite
      (Q := fun F : Slice n (r - 1) => i ∉ F.1)
      (f := fun F0 => if fiberMember hr F0.val i F0.property ∈ U then 1 else 0)

  have hsum_expand :
      (∑ F0 : FiberAvoid n r i,
         indicatorRestrictAt hr U i F0)
    =
      (∑ F : Slice n (r - 1),
         (if h : i ∉ F.1
          then indicator U (fiberMember hr F i h)
          else 0)) := by
    unfold indicator
    exact hsum_to_count

  -- the guarded sum counts `{S ∈ U | i ∈ S}`
  have h_card_fiber :
      (∑ F : Slice n (r - 1),
        (if h : i ∉ F.1
         then (if fiberMember hr F i h ∈ U then (1 : ℝ) else 0)
         else 0))
    =
      (Finset.card
        ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1 ∧ S ∈ U)) : ℝ) := by
    convert sum_fiberMember_in_U_eq_card_filter hr U i

  -- denominator: `|FiberAvoid n r i|` is the number of `(r-1)`-slices avoiding `i`
  have hden_as_filter :
      (Fintype.card (FiberAvoid n r i) : ℝ)
    =
      (Finset.card
        ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.1)) : ℝ) := by
    have e : FiberAvoid n r i ≃ { F : Slice n (r - 1) // i ∉ F.1 } :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    rw [show
      (Fintype.card (FiberAvoid n r i) : ℝ) =
        (Fintype.card { F : Slice n (r - 1) // i ∉ F.1 } : ℝ) by
        exact_mod_cast Fintype.card_congr e]
    exact card_subtype_eq_card_filter (fun F : Slice n (r - 1) => i ∉ F.1)

  -- `#{F : i ∉ F} = (r/n) · |Slice n r|`
  have hDenomMatch :
      (Finset.card
        ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.1)) : ℝ)
    =
      ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := by
    convert card_fibers_avoiding_coord_eq_prob_times_total hr hrn i

  have hL :
    avg (indicatorRestrictAt hr U i)
    =
    (∑ F0 : FiberAvoid n r i,
       indicatorRestrictAt hr U i F0)
    / (Fintype.card (FiberAvoid n r i) : ℝ) := by
    rfl

  have hL' :
    avg (indicatorRestrictAt hr U i)
    =
    ( (Finset.card
        ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1 ∧ S ∈ U)) : ℝ) )
    /
    ( (Finset.card
        ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.1)) : ℝ) ) := by
    calc
      avg (indicatorRestrictAt hr U i)
          = (∑ F0 : FiberAvoid n r i,
               indicatorRestrictAt hr U i F0)
            / (Fintype.card (FiberAvoid n r i) : ℝ) := hL
      _ = ( (∑ F : Slice n (r - 1),
               (if h : i ∉ F.1
                then (if fiberMember hr F i h ∈ U
                      then (1 : ℝ) else 0)
                else 0)) )
            / (Fintype.card (FiberAvoid n r i) : ℝ) := by
              simp [hsum_to_count]
      _ = ( (Finset.card
               ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1 ∧ S ∈ U)) : ℝ) )
            / (Fintype.card (FiberAvoid n r i) : ℝ) := by
              congr 1
      _ = ( (Finset.card
               ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1 ∧ S ∈ U)) : ℝ) )
            / ( (Finset.card
                   ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.1)) : ℝ) ) := by
              rw [hden_as_filter]

  have hL'' :
    avg (indicatorRestrictAt hr U i)
    =
    ( (Finset.card
         ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1 ∧ S ∈ U)) : ℝ) )
    /
    ( ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) ) := by
    simpa [hDenomMatch] using hL'

  -- the same quotient for `conditionalMean` (`conditionalMean_indicator_count`)
  have hR :
    conditionalMean (indicator U) i
    =
    ( (Finset.card
         ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1 ∧ S ∈ U)) : ℝ) )
    /
    ( ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) ) := by
    have hcount := conditionalMean_indicator_count hr hrn U i
    have hswap := filter_univ_and_mem_eq_filter_subset U (fun S : Slice n r => i ∈ S.1)
    simp only [hswap]
    convert hcount

  simpa [hR] using hL''

/-- **Density increment from a bump.**

If coordinate `i` has conditional mean `alpha_i >= mu + Delta`, then the restricted
family has mean at least `mu + Delta`. This is the mechanism converting bumps
into density increments. -/
lemma one_step_density_increment
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (i : Fin n)
    (μ Δ : ℝ)
    (hBump : conditionalMean (indicator U) i ≥ μ + Δ) :
  avg (indicatorRestrictAt hr U i) ≥ μ + Δ := by
  classical
  have h := mean_indicator_restrictAt_eq_conditionalMean hr hrn U i
  exact h.symm ▸ hBump

/-!
## General function restriction

This section extends the indicator restriction to arbitrary functions `f : Slice n r → ℝ`.
-/

/-- **Restriction of a function to a coordinate cylinder.**

The restriction of `f : Slice n r → ℝ` to the cylinder `{S : i ∈ S}`, viewed as a
function on `(r-1)`-slices avoiding `i`: `restrictFnAt f i F = f(F ∪ {i})`. -/
def restrictFnAt (hr : 0 < r)
    (f : Slice n r → ℝ) (i : Fin n) :
    FiberAvoid n r i → ℝ :=
  fun Fno =>
    let F : Slice n (r - 1) := Fno.val
    let hFi : i ∉ (F : Slice n (r - 1)).1 := Fno.property
    f (fiberMember hr F i hFi)

lemma restrictFnAt_apply (hr : 0 < r)
    (f : Slice n r → ℝ) (i : Fin n)
    (Fno : FiberAvoid n r i) :
    restrictFnAt hr f i Fno
    =
    f (fiberMember hr Fno.val i Fno.property) := rfl

/-- `indicatorRestrictAt` is `restrictFnAt` specialized to indicators.
    This allows reusing general `restrictFnAt` lemmas for indicators. -/
lemma indicatorRestrictAt_eq_restrictFnAt (hr : 0 < r)
    (U : Finset (Slice n r)) (i : Fin n) :
    indicatorRestrictAt hr U i = restrictFnAt hr (indicator U) i := rfl

/-- **Fiber-slice bijection.**

The types `{F : (r-1)-slice | i ∉ F}` and `{S : r-slice | i ∈ S}` are in bijection via
`F ↦ F ∪ {i}` and `S ↦ S \ {i}`. The restriction sum identities transport sums along it. -/
def noIn_presentIn_equiv (hr : 0 < r) (i : Fin n) :
  {F : Slice n (r - 1) // i ∉ (F : Slice n (r - 1)).1}
    ≃ {S : Slice n r // i ∈ (S : Slice n r).1} :=
  { toFun := fun Fno =>
      let S := fiberMember hr Fno.val i Fno.property
      ⟨S, by
        -- `i ∈ S` since `S = F ∪ {i}`
        show i ∈ S.1
        show i ∈ (fiberMember hr Fno.val i Fno.property).1
        change i ∈ insert i Fno.val.1
        exact Finset.mem_insert_self i Fno.val.1⟩
  , invFun := fun Sno =>
      -- the `(r-1)`-slice `S \ {i}`
      ⟨⟨Sno.val.1.erase i, by
        -- `|S \ {i}| = r - 1`
        have h1 : Sno.val.1.card = r := Sno.val.2
        have h2 : (Sno.val.1.erase i).card + 1 = Sno.val.1.card :=
          Finset.card_erase_add_one Sno.property
        omega⟩,
       by
        simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true]⟩
  , left_inv := fun Fno => by
      -- `(F ∪ {i}) \ {i} = F` because `i ∉ F`
      apply Subtype.ext
      ext x
      have hi : i ∉ Fno.val.1 := Fno.property
      show x ∈ (insert i Fno.val.1).erase i ↔ x ∈ Fno.val.1
      rw [Finset.erase_insert hi]
  , right_inv := fun Sno => by
      apply Subtype.ext
      ext x
      -- `(S \ {i}) ∪ {i} = S` because `i ∈ S`
      have hi : i ∈ Sno.val.1 := Sno.property
      show x ∈ insert i ((Sno.val.1.erase i)) ↔ x ∈ Sno.val.1
      rw [Finset.insert_erase hi] }

/-- **Sum identity for restrictions.**
    Summing `f(F ∪ {i})` over all `(r-1)`-slices `F` avoiding `i`
    equals the sum of `f(S)` over all `r`-slices containing `i`. -/
lemma sum_restrictFnAt_to_filtered
    (hr : 0 < r) (f : Slice n r → ℝ) (i : Fin n) :
  (∑ Fno : FiberAvoid n r i, restrictFnAt hr f i Fno)
  =
  (∑ S : Slice n r, if i ∈ (S : Slice n r).1 then f S else 0) := by
  classical
  -- transport the sum along the bijection between the two subtypes
  let e := noIn_presentIn_equiv hr i
  have h1 : (∑ Fno : FiberAvoid n r i, restrictFnAt hr f i Fno)
       = (∑ Sno : {S : Slice n r // i ∈ S.1}, f Sno.val) := by
    simp only [restrictFnAt, FiberAvoid]
    -- `convert` absorbs an instance mismatch
    convert Fintype.sum_equiv e
      (fun Fno => f (fiberMember hr Fno.val i Fno.property))
      (fun Sno => f Sno.val)
      (fun Sno => rfl)
  have h2 : (∑ Sno : {S : Slice n r // i ∈ S.1}, f Sno.val)
         = (∑ S : Slice n r, if i ∈ (S : Slice n r).1 then f S else 0) := by
    exact sum_subtype_eq_sum_dite
      (Q := fun (S : Slice n r) => i ∈ (S : Slice n r).1)
      (f := fun Sno => (f Sno.val))
  exact h1.trans h2

/-- `x / (p·c) = (x/c) / p`. -/
lemma div_mul_card_eq_div_card_div (x : ℝ) (p : ℝ) (c : ℝ) :
    x / (p * c) = (x / c) / p := by
  rw [mul_comm, div_mul_eq_div_div]

/-- For `0 < r ≤ n`, the number of `(r-1)`-slices avoiding `i` is `(r/n)·|Slice n r|`. -/
lemma card_sliceNo_eq_prob_times_card (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
    (Fintype.card {F : Slice n (r - 1) // i ∉ F.1} : ℝ)
    = ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := by
  rw [card_subtype_eq_card_filter (fun F : Slice n (r - 1) => i ∉ F.1)]
  exact card_fibers_avoiding_coord_eq_prob_times_total hr hrn i

lemma card_FiberAvoid_eq_filter
  {n r : ℕ} [DecidableEq (Fin n)] (i : Fin n) :
  (Fintype.card (FiberAvoid n r i) : ℝ)
  =
  (Finset.card
    ((Finset.univ : Finset (Slice n (r - 1))).filter
      (fun F : Slice n (r - 1) => i ∉ F.1)) : ℝ) := by
  classical
  simpa [FiberAvoid] using
    (card_subtype_eq_card_filter
      (α := Slice n (r - 1))
      (Q := fun F : Slice n (r - 1) => i ∉ F.1))

/-- For `0 < r ≤ n`, the mean of `f` over the cylinder `{S : i ∈ S}` is
`E[1_{i∈S}·f] / P[i ∈ S]` with `P[i ∈ S] = r/n`. -/
lemma mean_restrictFnAt_eq_conditionalAvg
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r ≤ n)
    (f : Slice n r → ℝ) (i : Fin n) :
  avg (restrictFnAt hr f i)
  =
  avg (fun S : Slice n r => if i ∈ S.1 then f S else 0) / ((r : ℝ) / (n : ℝ)) := by
  classical
  -- numerator: the subtype sum as a guarded sum over all slices
  have hnum :
    (∑ Fno : FiberAvoid n r i, restrictFnAt hr f i Fno)
      =
    ∑ S : Slice n r, if i ∈ S.1 then f S else 0 := by
    simpa using (sum_restrictFnAt_to_filtered hr f i)

  -- denominator: `|FiberAvoid n r i| = #{F : i ∉ F}`
  have hden_subtype_to_filter :
    (Fintype.card (FiberAvoid n r i) : ℝ)
      =
    (Finset.card
      ((Finset.univ : Finset (Slice n (r - 1))).filter
        (fun F : Slice n (r - 1) => i ∉ F.1)) : ℝ) := by
    simpa [FiberAvoid] using
      (card_subtype_eq_card_filter
        (α := Slice n (r - 1))
        (Q := fun F : Slice n (r - 1) => i ∉ F.1))

  -- and `#{F : i ∉ F} = (r/n) · |Slice n r|`
  have hfilter_mass :
    (Finset.card
      ((Finset.univ : Finset (Slice n (r - 1))).filter
        (fun F : Slice n (r - 1) => i ∉ F.1)) : ℝ)
      =
    ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := by
    simpa using
      (card_fibers_avoiding_coord_eq_prob_times_total
        (hr:=hr) (hrn:=hrn) i)

  have hden :
    (Fintype.card (FiberAvoid n r i) : ℝ)
      = ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) :=
    hden_subtype_to_filter.trans hfilter_mass

  have havg :
    avg (fun S : Slice n r => if i ∈ S.1 then f S else 0)
      =
    (∑ S : Slice n r, if i ∈ S.1 then f S else 0)
      / (Fintype.card (Slice n r) : ℝ) := rfl

  -- `((∑ filtered) / |Ω|) / (r/n) = (∑ filtered) / ((r/n) · |Ω|)`
  simp only [avg]
  rw [hnum, hden, div_div]
  congr 1
  ring

/-- **Specialization to indicators.** For an indicator `1_U`, the general identity
    `mean_restrictFnAt_eq_conditionalAvg` recovers
    `mean_indicator_restrictAt_eq_conditionalMean`. -/
lemma mean_restrictFnAt_indicator_eq_conditionalMean
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
  avg (restrictFnAt hr (indicator U) i)
  =
  conditionalMean (indicator U) i := by
  classical
  have hcond :
    conditionalMean (indicator U) i
      =
    avg (fun S : Slice n r =>
            if i ∈ S.1 then indicator U S else 0)
      / ((r : ℝ) / (n : ℝ)) := by
    -- `conditionalMean f i = avg (1_{i∈S} f) · (n/r)`
    have h := conditionalMean_wellDefined hr
                (indicator U) i
    -- `x · (n/r) = x / (r/n)`
    have h_r_ne : (r : ℝ) ≠ 0 := by
      norm_cast
      exact Nat.pos_iff_ne_zero.mp hr
    have h_n_ne : (n : ℝ) ≠ 0 := by
      norm_cast
      exact Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le hr hrn)
    show conditionalMean (indicator U) i
      = avg (fun S : Slice n r =>
            if i ∈ S.1 then indicator U S else 0) / ((r : ℝ) / (n : ℝ))
    rw [h]
    rw [div_div_eq_mul_div, mul_comm]
    ring_nf
  simpa [hcond] using
    (mean_restrictFnAt_eq_conditionalAvg
      hr hrn (indicator U) i)

/-!
## Outer restriction and energy decomposition

This section restricts to the complement cylinder `{S : i ∉ S}` and decomposes the energy by
conditioning on whether `i ∈ S`.
-/

/-- **Slice subtype avoiding a coordinate.**

The type of `r`-slices that do not contain coordinate `i`. -/
@[reducible] def SliceAvoid (n r : ℕ) (i : Fin n) : Type :=
  { S : Slice n r // i ∉ (S : Slice n r).1 }

@[reducible] instance (priority := low) instFintypeSliceAvoid (n r : ℕ) (i : Fin n) :
  Fintype (SliceAvoid n r i) :=
  inferInstanceAs (Fintype { S : Slice n r // i ∉ (S : Slice n r).1 })

/-- **Outer restriction to the complement cylinder.**

The restriction of `f` to the slices avoiding `i`: it reads `f` on the underlying slice. -/
def restrictOutFnAt (f : Slice n r → ℝ) (i : Fin n) :
    SliceAvoid n r i → ℝ :=
  fun Savo => f Savo.val

omit [DecidableEq (Fin n)] in
lemma restrictOutFnAt_apply
    (f : Slice n r → ℝ) (i : Fin n) (Savo : SliceAvoid n r i) :
    restrictOutFnAt f i Savo = f Savo.val := rfl

/-- Cardinality of r-slices *without* a fixed coordinate, as a fraction of the total:
    `= ((n-r)/n) * |Ω(n,r)|` (in ℝ). -/
lemma card_slices_without_coord_eq_prob_times_total
    (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
  (Finset.card
     ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∉ S.1)) : ℝ)
  = (((n - r) : ℕ) : ℝ) / (n : ℝ) * (Fintype.card (Slice n r) : ℝ) := by
  classical
  -- `avg 1_{i∉S} = 1 - avg 1_{i∈S}` and `avg 1_{i∈S} = r/n`
  have h_with :
    (avg (fun S : Slice n r => if i ∈ S.1 then (1 : ℝ) else 0))
    = (r : ℝ) / (n : ℝ) := by
    convert prob_coord_present (hr:=hr) (hrn:=hrn) i using 1
    congr 1
    ext S
    simp
  have h_without :
    avg (fun S : Slice n r => if i ∉ S.1 then (1 : ℝ) else 0)
    = 1 - (r : ℝ) / (n : ℝ) := by
    -- pointwise `1_{i∉S} = 1 - 1_{i∈S}`
    have point :
      ∀ S : Slice n r,
        (if i ∉ S.1 then (1 : ℝ) else 0)
        = (1 : ℝ) - (if i ∈ S.1 then (1 : ℝ) else 0) := by
      intro S; by_cases h : i ∈ S.1 <;> simp [h]
    unfold avg
    conv_lhs => arg 1; arg 2; ext S; rw [point S]
    rw [Finset.sum_sub_distrib]
    have hcard : (Fintype.card (Slice n r)) ≠ 0 := by
      have : 0 < Fintype.card (Slice n r) :=
        card_slice_pos (hrn:=hrn)
      exact ne_of_gt this
    have hsum1 :
      ((∑ _S : Slice n r, (1 : ℝ)) / (Fintype.card (Slice n r) : ℝ)) = 1 := by
      exact sum_const_div_fintype_card (α := Slice n r) (c := (1 : ℝ)) hcard
    rw [sub_div, hsum1]
    unfold avg at h_with
    rw [h_with]
  -- `avg 1_{i∉S} = #{S : i ∉ S} / |Ω|`
  have h_avg_to_card :
    avg (fun S : Slice n r => if i ∉ S.1 then (1 : ℝ) else 0)
    =
    (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∉ S.1)) : ℝ)
    / (Fintype.card (Slice n r) : ℝ) :=
    by
      simpa using
        (@avg_dite_indicator (Slice n r) _ _ (fun S : Slice n r => i ∉ S.1) _)
  have heq_avg : (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∉ S.1)) : ℝ)
      / (Fintype.card (Slice n r) : ℝ)
      = 1 - (r : ℝ) / (n : ℝ) := by
    rw [← h_avg_to_card]
    exact h_without
  -- `1 - r/n = (n-r)/n`
  have hΩ : (Fintype.card (Slice n r) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (card_slice_pos (hrn := hrn)))
  calc (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∉ S.1)) : ℝ)
      = (1 - (r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := by
        rw [← heq_avg]; field_simp [hΩ]
      _ = (((n - r) : ℕ) : ℝ) / (n : ℝ) * (Fintype.card (Slice n r) : ℝ) := by
        rw [one_sub_theta_eq' hr hrn]

/-- **Mean identity for the outer restriction** (general `f`). For `0 < r < n`, the average
    of `f` on the cylinder `i ∉ S` equals the conditional average
    `E[1_{i∉S}·f] / P[i ∉ S]` with `P[i ∉ S] = (n-r)/n`. -/
lemma mean_restrictOutFnAt_eq_conditionalAvg_notIn
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (i : Fin n) :
  avg (restrictOutFnAt f i)
  =
  avg (fun S : Slice n r => if i ∉ S.1 then f S else 0)
    / ((((n - r) : ℕ) : ℝ) / (n : ℝ)) := by
  classical
  have hL :
    avg (restrictOutFnAt f i)
    =
    (∑ Savo : SliceAvoid n r i, restrictOutFnAt f i Savo)
    / (Fintype.card (SliceAvoid n r i) : ℝ) := rfl
  -- numerator: the subtype sum as a guarded sum over all slices
  have hnum :
    (∑ Savo : SliceAvoid n r i, restrictOutFnAt f i Savo)
    =
    (∑ S : Slice n r, if i ∉ S.1 then f S else 0) := by
    unfold SliceAvoid restrictOutFnAt
    let e : SliceAvoid n r i ≃ { S : Slice n r // i ∉ S.1 } :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    trans ∑ Savo : { S : Slice n r // i ∉ S.1 }, f Savo.val
    · exact Fintype.sum_equiv e (fun Savo : SliceAvoid n r i => f Savo.val)
        (fun Savo : { S : Slice n r // i ∉ S.1 } => f Savo.val)
        (by intro Savo; simp [e])
    trans ∑ S : Slice n r, if h : i ∉ S.1 then f (⟨S, h⟩ : { S : Slice n r // i ∉ S.1 }).val else 0
    · convert sum_subtype_eq_sum_dite (Q := fun (S : Slice n r) => i ∉ S.1)
        (f := fun Savo => f Savo.val)
    · apply Finset.sum_congr rfl
      intro S _hS
      by_cases h : i ∉ S.1
      · simp [h]
      · simp [h]
  -- denominator: `|SliceAvoid n r i| = #{S : i ∉ S}`
  have hden :
    (Fintype.card (SliceAvoid n r i) : ℝ)
    =
    (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∉ S.1)) : ℝ) := by
    unfold SliceAvoid
    have := card_subtype_eq_card_filter
        (α := Slice n r) (Q := fun S : Slice n r => i ∉ S.1)
    simpa using this
  have hR :
    avg (fun S : Slice n r => if i ∉ S.1 then f S else 0)
    =
    (∑ S : Slice n r, if i ∉ S.1 then f S else 0)
    / (Fintype.card (Slice n r) : ℝ) := rfl
  -- `#{S : i ∉ S} = ((n-r)/n) · |Slice n r|`
  have hmass :
    (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r => i ∉ S.1)) : ℝ)
    = (((n - r) : ℕ) : ℝ) / (n : ℝ) * (Fintype.card (Slice n r) : ℝ) :=
    card_slices_without_coord_eq_prob_times_total hr (le_of_lt hrn) i
  calc avg (restrictOutFnAt f i)
      = (∑ S, if i ∉ S.1 then f S else 0) / (Fintype.card (SliceAvoid n r i) : ℝ) := by rw [hL, hnum]
    _ = (∑ S, if i ∉ S.1 then f S else 0) / ((((n - r) : ℕ) : ℝ) / (n : ℝ) * (Fintype.card (Slice n r) : ℝ)) := by rw [hden, hmass]
    _ = avg (fun S => if i ∉ S.1 then f S else 0) / ((((n - r) : ℕ) : ℝ) / (n : ℝ)) := by
        rw [hR]
        have hnrpos : 0 < ((n - r) : ℕ) := Nat.sub_pos_of_lt hrn
        have hnpos : 0 < (n : ℕ) := Nat.zero_lt_of_lt hrn
        field_simp [Nat.cast_pos.mpr hnrpos, Nat.cast_pos.mpr hnpos]

/-- **Conditional edge sum.**

The sum over the states `S` satisfying `Q` of `∑_{(a,b)} (f(S) - f(S'))²` over the walk
transitions `S → S'` from `S`. -/
def condEdgeSum
    (f : Slice n r → ℝ) (Q : Slice n r → Prop) [DecidablePred Q] : ℝ :=
  (Finset.univ : Finset (Slice n r)).sum (fun S =>
    if Q S then
      ((transitions S).attach.sum (fun ab =>
        let hmem :
          (ab.1.1, ab.1.2) ∈ transitions S :=
          ab.2
        (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2))
    else 0)

/-- **Conditional energy on a cylinder.**

The energy of `f` restricted to the states satisfying `Q`, with the transition law of the
Johnson walk: `condEdgeSum f Q / (2 · |{S : Q S}| · r(n-r))`. -/
noncomputable def condEnergy
    (f : Slice n r → ℝ) (Q : Slice n r → Prop) [DecidablePred Q] : ℝ :=
  let cP : ℝ :=
    (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S => Q S)) : ℝ)
  (condEdgeSum f Q) /
    ((2 : ℝ) * cP * (r * (n - r) : ℝ))

/-- **Energy decomposition by coordinate conditioning.**

For `0 < r < n`, let `θ = r/n` be the probability that coordinate `i` belongs to a random
slice, and let `E_in = condEnergy f (i ∈ S)` and `E_out = condEnergy f (i ∉ S)`. Then
```
E(f) = θ * E_in + (1 - θ) * E_out
```

This is the law of total expectation applied to the quadratic form defining the energy: each
state contributes to exactly one of the two conditional terms. -/
lemma energy_decomposition_by_coordinate
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (i : Fin n) :
  let θ : ℝ := (r : ℝ) / (n : ℝ)
  let Ein : ℝ := condEnergy f (fun S => i ∈ S.1)
  let Eout : ℝ := condEnergy f (fun S => i ∉ S.1)
  energy f = θ * Ein + (1 - θ) * Eout := by
  classical
  set θ : ℝ := (r : ℝ) / (n : ℝ) with hθ
  set Ein : ℝ := condEnergy f (fun S => i ∈ S.1) with hEin
  set Eout : ℝ := condEnergy f (fun S => i ∉ S.1) with hEout
  let Ω : ℝ := (Fintype.card (Slice n r) : ℝ)
  let m : ℝ := (r * (n - r) : ℝ)
  have hΩpos : 0 < Ω := by
    have : 0 < Fintype.card (Slice n r) :=
      card_slice_pos (hrn := le_of_lt hrn)
    simp only [Ω]
    have : 0 < (Fintype.card (Slice n r) : ℝ) := by exact_mod_cast this
    simpa [Slice.card] using this
  have hmpos : 0 < m := by
    simp only [m]
    have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    have hnrpos : 0 < (n : ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hrn)
    exact mul_pos hrpos hnrpos
  -- Expand `energy f` as a single quotient with `edgeSum`
  have hE : energy f = edgeSum f / ((2 : ℝ) * Ω * m) := by
    have hden : (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ))) ≠ 0 := by
      have := energy_denom_pos hr hrn
      positivity
    have : edgeSum f / (2 * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ))))
          = edgeSum f / (2 * Ω * m) := by congr 1
    rw [← this]
    exact energy_eq_of_denom_ne_zero f hden
  -- Split `edgeSum` into the two cylinders by `i∈S` or `i∉S`
  let g : Slice n r → ℝ :=
    fun S =>
      ((transitions S).attach.sum (fun ab =>
        let hmem :
          (ab.1.1, ab.1.2) ∈ transitions S :=
          ab.2
        (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2))
  have hsplit :
    edgeSum f
    =
    (∑ S : Slice n r, if i ∈ S.1 then g S else 0)
    + (∑ S : Slice n r, if i ∉ S.1 then g S else 0) := by
    have point :
      ∀ S, g S = (if i ∈ S.1 then g S else 0) + (if i ∉ S.1 then g S else 0) := by
      intro S; by_cases h : i ∈ S.1
      · simp [h]
      · simp [h]
    show (∑ S, g S) = (∑ S, if i ∈ S.1 then g S else 0) + (∑ S, if i ∉ S.1 then g S else 0)
    conv_lhs => arg 2; ext S; rw [point S]
    rw [Finset.sum_add_distrib]
  let Ωin : ℝ :=
    (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)) : ℝ)
  let Ωout : ℝ :=
    (Finset.card
      ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∉ S.1)) : ℝ)
  -- `Ωin = θ Ω` and `Ωout = (1-θ) Ω`
  have hΩin :
    Ωin = θ * Ω := by
    have hwith :
      (avg (fun S : Slice n r => if i ∈ S.1 then (1 : ℝ) else 0))
      = θ := by
      convert prob_coord_present (hr:=hr) (hrn:=le_of_lt hrn) i using 1
      · congr 1; ext S; simp
    have hcard :
      avg (fun S : Slice n r => if i ∈ S.1 then (1 : ℝ) else 0)
      = Ωin / Ω := by
      have := @avg_dite_indicator (Slice n r) _ _ (fun S : Slice n r => i ∈ S.1) _
      convert this using 1
    have : Ωin / Ω = θ := by rw [← hcard]; exact hwith
    have hΩne : Ω ≠ 0 := (ne_of_gt hΩpos)
    field_simp [hΩne] at this ⊢
    exact this
  have hΩout : Ωout = (1 - θ) * Ω := by
    have hmass := card_slices_without_coord_eq_prob_times_total (hr := hr) (hrn := le_of_lt hrn) i
    -- `(n-r)/n = 1 - θ`
    have h1 : (((n - r) : ℕ) : ℝ) / (n : ℝ) = 1 - θ := (one_sub_theta_eq' hr (le_of_lt hrn)).symm
    calc Ωout
        = (((n - r) : ℕ) : ℝ) / (n : ℝ) * Ω := by simpa only [Ω] using hmass
      _ = (1 - θ) * Ω := by rw [h1]
  -- Express `Ein` and `Eout` in terms of the two filtered sums
  have Ein_def :
    Ein =
      ( (∑ S : Slice n r, if i ∈ S.1 then g S else 0)
        / ((2 : ℝ) * Ωin * m) ) := by
    show condEnergy f (fun S => i ∈ S.1) = _
    show condEdgeSum f (fun S => i ∈ S.1) / (2 * Ωin * m) = _
    congr 1
  have Eout_def :
    Eout =
      ( (∑ S : Slice n r, if i ∉ S.1 then g S else 0)
        / ((2 : ℝ) * Ωout * m) ) := by
    show condEnergy f (fun S => i ∉ S.1) = _
    show condEdgeSum f (fun S => i ∉ S.1) / (2 * Ωout * m) = _
    congr 1
  -- energy f = (present + absent) / (2 Ω m)
  --          = (Ωin/Ω) * (present / (2 Ωin m)) + (Ωout/Ω) * (absent / (2 Ωout m))
  --          = θ * Ein + (1-θ) * Eout.
  have hden_ne : ((2 : ℝ) * Ω * m) ≠ 0 := by positivity
  have θpos : 0 < θ := hθ ▸ theta_pos' hr (le_of_lt hrn)
  have hΩin_ne : Ωin ≠ 0 := ne_of_gt (hΩin ▸ mul_pos θpos hΩpos)
  have θlt1 : θ < 1 := hθ ▸ theta_lt_one' hrn
  have hΩout_ne : Ωout ≠ 0 := ne_of_gt (hΩout ▸ mul_pos (sub_pos.mpr θlt1) hΩpos)
  show energy f = θ * Ein + (1 - θ) * Eout
  rw [hE, hsplit, Ein_def, Eout_def, hΩin, hΩout]
  have hΩne : Ω ≠ 0 := ne_of_gt hΩpos
  have hmne : m ≠ 0 := ne_of_gt hmpos
  have hθne : θ ≠ 0 := ne_of_gt θpos
  have h1mθne : 1 - θ ≠ 0 := (sub_pos.mpr θlt1).ne'
  field_simp [hΩne, hmne, hθne, h1mθne, hΩin_ne, hΩout_ne]

end Slice
