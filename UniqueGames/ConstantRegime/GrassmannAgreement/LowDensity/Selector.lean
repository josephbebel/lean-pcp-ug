import UniqueGames.ConstantRegime.CompressedQary.Core.GreedyCover
import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.FinitePrimitives

/-!
# Bounded-list selector reduction

This file proves the finite selector step used by the zoom/list route.  Bounded local lists are
represented by a common index set `Fin M`; this corresponds to padding shorter lists before
running the independent random selector argument.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/-- Pair agreement of a deterministic indexed selector on a finite edge set. -/
def indexedSelectorPairAgreement
    {Vertex Edge : Type*} [Fintype Edge]
    {M : ℕ}
    (src dst : Edge → Vertex)
    (R : Edge → Fin M → Fin M → Prop) [∀ e i j, Decidable (R e i j)]
    (selector : Vertex → Fin M) : ℝ :=
  Probability.avg fun e : Edge =>
    if R e (selector (src e)) (selector (dst e)) then (1 : ℝ) else 0

/-- Existential edge agreement for indexed bounded lists. -/
def indexedListAgreementMass
    {Edge : Type*} [Fintype Edge]
    {M : ℕ}
    (R : Edge → Fin M → Fin M → Prop) [∀ e i j, Decidable (R e i j)] : ℝ :=
  Probability.avg fun e : Edge => if ∃ i j : Fin M, R e i j then (1 : ℝ) else 0

/--
Split a selector into two distinguished coordinates and all remaining coordinates.

This is the finite-product equivalence behind the `1 / M^2` selector probability.
-/
def selectorTwoRestEquiv
    {Vertex : Type*} [DecidableEq Vertex] {M : ℕ}
    (u v : Vertex) (huv : u ≠ v) :
    (Vertex → Fin M) ≃
      Fin M × (Fin M × ({w : Vertex // w ≠ u ∧ w ≠ v} → Fin M)) where
  toFun selector :=
    (selector u, (selector v, fun w => selector w.1))
  invFun data w :=
    if hwu : w = u then data.1
    else if hwv : w = v then data.2.1
    else data.2.2 ⟨w, hwu, hwv⟩
  left_inv selector := by
    funext w
    dsimp
    split_ifs with hwu hwv
    · rw [hwu]
    · rw [hwv]
    · rfl
  right_inv data := by
    rcases data with ⟨a, b, rest⟩
    apply Prod.ext
    · simp
    · apply Prod.ext
      · have hvu : ¬ v = u := fun h => huv h.symm
        simp [hvu]
      · funext z
        simp [z.2.1, z.2.2]

/-- A uniformly random indexed selector hits fixed values at two distinct vertices with mass
exactly `1 / M^2`. -/
theorem indexedSelector_pairValueMass_eq_inv_sq
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    {M : ℕ} [NeZero M]
    {u v : Vertex} (huv : u ≠ v) (i j : Fin M) :
    Probability.avg (fun selector : Vertex → Fin M =>
      if selector u = i ∧ selector v = j then (1 : ℝ) else 0) =
        1 / ((M : ℝ) ^ 2) := by
  classical
  let Rest := {w : Vertex // w ≠ u ∧ w ≠ v} → Fin M
  let e := selectorTwoRestEquiv (M := M) u v huv
  have hsum :
      (∑ selector : Vertex → Fin M,
        if selector u = i ∧ selector v = j then (1 : ℝ) else 0) =
          Fintype.card Rest := by
    calc
      (∑ selector : Vertex → Fin M,
        if selector u = i ∧ selector v = j then (1 : ℝ) else 0)
          =
        ∑ data : Fin M × (Fin M × Rest),
          if data.1 = i ∧ data.2.1 = j then (1 : ℝ) else 0 := by
            exact Fintype.sum_equiv e
              (fun selector : Vertex → Fin M =>
                if selector u = i ∧ selector v = j then (1 : ℝ) else 0)
              (fun data : Fin M × (Fin M × Rest) =>
                if data.1 = i ∧ data.2.1 = j then (1 : ℝ) else 0)
              (by
                intro selector
                rfl)
      _ = ∑ a : Fin M, ∑ b : Fin M, ∑ _r : Rest,
          if a = i ∧ b = j then (1 : ℝ) else 0 := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro a _
            rw [Fintype.sum_prod_type]
      _ = Fintype.card Rest := by
            have hcollapse :
                (∑ a : Fin M, ∑ b : Fin M, ∑ _r : Rest,
                  if a = i ∧ b = j then (1 : ℝ) else 0) =
                    ∑ a : Fin M, ∑ b : Fin M,
                      if a = i ∧ b = j then (Fintype.card Rest : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              by_cases hab : a = i ∧ b = j
              · simp [hab]
              · simp [hab]
            rw [hcollapse]
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro b _ hb
                simp [hb]
              · intro hnot
                exact (hnot (Finset.mem_univ j)).elim
            · intro a _ ha
              simp [ha]
            · intro hnot
              exact (hnot (Finset.mem_univ i)).elim
  have hcard :
      Fintype.card (Vertex → Fin M) = M * (M * Fintype.card Rest) := by
    calc
      Fintype.card (Vertex → Fin M)
          = Fintype.card (Fin M × (Fin M × Rest)) :=
            Fintype.card_congr e
      _ = M * (M * Fintype.card Rest) := by
            simp [Fintype.card_prod, Fintype.card_fin]
  have hMpos : 0 < (M : ℝ) := by
    exact_mod_cast Nat.pos_of_neZero M
  have hRest_pos : 0 < (Fintype.card Rest : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Rest))
  unfold Probability.avg
  rw [hsum, hcard, Nat.cast_mul, Nat.cast_mul]
  field_simp [ne_of_gt hMpos, ne_of_gt hRest_pos]

/-- Finite averages commute over two nonempty finite spaces. -/
theorem finiteAvg_comm
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → ℝ) :
    Probability.avg (fun a : α => Probability.avg (fun b : β => f a b)) =
      Probability.avg (fun b : β => Probability.avg (fun a : α => f a b)) := by
  classical
  have hα : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := β))
  have hleft :
      (∑ a : α, (∑ b : β, f a b) / (Fintype.card β : ℝ)) =
        (∑ a : α, ∑ b : β, f a b) / (Fintype.card β : ℝ) := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have hright :
      (∑ b : β, (∑ a : α, f a b) / (Fintype.card α : ℝ)) =
        (∑ b : β, ∑ a : α, f a b) / (Fintype.card α : ℝ) := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  unfold Probability.avg
  rw [hleft, hright, Finset.sum_comm]
  field_simp [hα, hβ]

/--
Existential bounded-list agreement yields a deterministic selector losing at most `M^2`.

The theorem is stated for padded lists indexed by `Fin M`, and assumes every edge has distinct
endpoints so the two selected indices are independent under a random selector.
-/
theorem exists_selector_pairAgreement_ge_listAgreement_div_sq
    {Vertex Edge : Type*} [Fintype Vertex] [DecidableEq Vertex]
    [Fintype Edge] [Nonempty Edge]
    {M : ℕ} [NeZero M]
    (src dst : Edge → Vertex)
    (hdistinct : ∀ e : Edge, src e ≠ dst e)
    (R : Edge → Fin M → Fin M → Prop) [∀ e i j, Decidable (R e i j)] :
    ∃ selector : Vertex → Fin M,
      indexedListAgreementMass R / ((M : ℝ) ^ 2) ≤
        indexedSelectorPairAgreement src dst R selector := by
  classical
  let Selector := Vertex → Fin M
  have hselector_nonempty : Nonempty Selector := inferInstance
  have hMpos : 0 < (M : ℝ) := by
    exact_mod_cast Nat.pos_of_neZero M
  have hedge_point :
      ∀ e : Edge,
        (if ∃ i j : Fin M, R e i j then (1 : ℝ) else 0) / ((M : ℝ) ^ 2) ≤
          Probability.avg (fun selector : Selector =>
            if R e (selector (src e)) (selector (dst e)) then (1 : ℝ) else 0) := by
    intro e
    by_cases hgood : ∃ i j : Fin M, R e i j
    · have hgood_witness := hgood
      rcases hgood with ⟨i, j, hij⟩
      have hpair_le :
          Probability.avg (fun selector : Selector =>
            if selector (src e) = i ∧ selector (dst e) = j then (1 : ℝ) else 0) ≤
            Probability.avg (fun selector : Selector =>
              if R e (selector (src e)) (selector (dst e)) then (1 : ℝ) else 0) := by
        apply finiteAvg_le_of_forall_le
        intro selector
        by_cases hp : selector (src e) = i ∧ selector (dst e) = j
        · have hR : R e (selector (src e)) (selector (dst e)) := by
            rw [hp.1, hp.2]
            exact hij
          simp [hp, hij]
        · by_cases hR : R e (selector (src e)) (selector (dst e)) <;> simp [hp, hR]
      have hmass :=
        indexedSelector_pairValueMass_eq_inv_sq
          (M := M) (hdistinct e) i j
      rw [hmass] at hpair_le
      simpa [hgood_witness] using hpair_le
    · have hnonneg :
          0 ≤ Probability.avg (fun selector : Selector =>
            if R e (selector (src e)) (selector (dst e)) then (1 : ℝ) else 0) :=
        finiteAvg_indicator_nonneg
          (fun selector : Selector => R e (selector (src e)) (selector (dst e)))
      simpa [hgood, sq_pos_of_pos hMpos] using hnonneg
  have havg_edges :
      indexedListAgreementMass R / ((M : ℝ) ^ 2) ≤
        Probability.avg (fun e : Edge =>
          Probability.avg (fun selector : Selector =>
            if R e (selector (src e)) (selector (dst e)) then (1 : ℝ) else 0)) := by
    unfold indexedListAgreementMass
    calc
      Probability.avg (fun e : Edge => if ∃ i j : Fin M, R e i j then (1 : ℝ) else 0) /
          ((M : ℝ) ^ 2)
          =
        Probability.avg (fun e : Edge =>
          (if ∃ i j : Fin M, R e i j then (1 : ℝ) else 0) / ((M : ℝ) ^ 2)) := by
            unfold Probability.avg
            simp only [div_eq_mul_inv]
            rw [← Finset.sum_mul]
            ring
      _ ≤ Probability.avg (fun e : Edge =>
          Probability.avg (fun selector : Selector =>
            if R e (selector (src e)) (selector (dst e)) then (1 : ℝ) else 0)) :=
            finiteAvg_le_of_forall_le hedge_point
  have havg_selectors :
      indexedListAgreementMass R / ((M : ℝ) ^ 2) ≤
        Probability.avg (fun selector : Selector =>
          indexedSelectorPairAgreement src dst R selector) := by
    refine havg_edges.trans_eq ?_
    unfold indexedSelectorPairAgreement
    exact finiteAvg_comm
      (fun e : Edge => fun selector : Selector =>
        if R e (selector (src e)) (selector (dst e)) then (1 : ℝ) else 0)
  rcases exists_avg_le_value
      (fun selector : Selector => indexedSelectorPairAgreement src dst R selector) with
    ⟨selector, hselector⟩
  exact ⟨selector, havg_selectors.trans hselector⟩

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
