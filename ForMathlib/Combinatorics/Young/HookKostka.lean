import ForMathlib.Combinatorics.Young.HookTableau
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Kostka numbers of hooks

For a multiset of labels of the appropriate size, the corner of a
semistandard hook tableau is its least label. The leg consists of distinct
labels chosen from the rest of the support. After removing those leg
entries from the multiset, the top row is forced to be the sorted remainder.
-/

namespace SemistandardYoungTableau

open YoungDiagram

/-- Semistandard tableaux of a given shape and content. -/
abbrev WithContent (μ : YoungDiagram) (w : Multiset ℕ) :=
  {T : SemistandardYoungTableau μ // T.content = w}

variable {r s : ℕ} {w : Multiset ℕ} {m : ℕ}

/-- The set of labels strictly below the corner, as a subset of the support
with the minimum removed. -/
def hookLegLabels (hm : m ∈ w) (hmin : ∀ a ∈ w, m ≤ a)
    (T : WithContent (hookShape r s) w) :
    ↥((w.toFinset.erase m).powersetCard s) := by
  refine ⟨T.val.hookLegEntries.toFinset, Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩
  have hcorner : T.val 0 0 = m := by
    apply le_antisymm
    · apply T.val.corner_le_of_mem_content
      rwa [T.property]
    · apply hmin
      exact (congrArg (fun c => T.val 0 0 ∈ c) T.property).mp T.val.corner_mem_content
  · intro a ha
    have ha' : a ∈ T.val.hookLegEntries := List.mem_toFinset.1 ha
    have hlt := T.val.corner_lt_of_mem_hookLegEntries ha'
    rw [hcorner] at hlt
    apply Finset.mem_erase.2
    refine ⟨hlt.ne', Multiset.mem_toFinset.2 ?_⟩
    rw [← T.property, content_hookShape, Multiset.mem_add]
    exact Or.inr (Multiset.mem_coe.2 ha')
  · rw [List.toFinset_card_of_nodup T.val.hookLegEntries_sorted.nodup]
    exact List.length_ofFn

theorem hookLegLabels_injective (hm : m ∈ w) (hmin : ∀ a ∈ w, m ≤ a) :
    Function.Injective (hookLegLabels (r := r) (s := s) hm hmin) := by
  intro T U h
  have hleg : (T.val.hookLegEntries : Multiset ℕ) = U.val.hookLegEntries := by
    have hv := congrArg Finset.val (congrArg Subtype.val h)
    change T.val.hookLegEntries.toFinset.val = U.val.hookLegEntries.toFinset.val at hv
    simpa only [List.toFinset_val, List.dedup_eq_self.2 T.val.hookLegEntries_sorted.nodup,
      List.dedup_eq_self.2 U.val.hookLegEntries_sorted.nodup] using hv
  have htop : (T.val.hookTopEntries : Multiset ℕ) = U.val.hookTopEntries := by
    have heq := T.property.trans U.property.symm
    rw [content_hookShape, content_hookShape, hleg] at heq
    exact add_right_cancel heq
  apply Subtype.ext
  exact hookEntries_injective
    ((Multiset.coe_eq_coe.1 htop).eq_of_sortedLE T.val.hookTopEntries_sorted
      U.val.hookTopEntries_sorted)
    ((Multiset.coe_eq_coe.1 hleg).eq_of_sortedLE T.val.hookLegEntries_sorted.sortedLE
      U.val.hookLegEntries_sorted.sortedLE)

theorem hookLegLabels_surjective (hm : m ∈ w) (hmin : ∀ a ∈ w, m ≤ a)
    (hcard : w.card = r + s + 1) :
    Function.Surjective (hookLegLabels (r := r) (s := s) hm hmin) := by
  intro D
  obtain ⟨hsubset, hDcard⟩ := Finset.mem_powersetCard.1 D.property
  have hle : D.val.val ≤ w := (Multiset.le_iff_subset D.val.nodup).2 fun _ ha =>
    Multiset.mem_toFinset.1 ((Finset.mem_erase.1 (hsubset ha)).2)
  let top := (w - D.val.val).sort (· ≤ ·)
  let leg := D.val.sort (· ≤ ·)
  have htop : top.length = r + 1 := by
    rw [show top.length = (w - D.val.val).card from Multiset.length_sort _, Multiset.card_sub hle,
      hcard, ← Finset.card_def, hDcard]
    omega
  have hleg : leg.length = s := (Finset.length_sort _).trans hDcard
  have htopSorted : top.SortedLE := (Multiset.pairwise_sort _ _).sortedLE
  have hlegSorted : leg.SortedLT := D.val.sortedLT_sort
  have hcontent : w - D.val.val + D.val.val = w := tsub_add_cancel_of_le hle
  have hmtop : m ∈ top := by
    apply (Multiset.mem_sort _).2
    rw [← hcontent, Multiset.mem_add] at hm
    exact hm.resolve_right fun h => (Finset.mem_erase.1 (hsubset h)).1 rfl
  have hcorner : ∀ a ∈ leg, top.getD 0 0 < a := by
    intro a ha
    have ha' := Finset.mem_erase.1 (hsubset ((Finset.mem_sort _).1 ha))
    obtain ⟨i, hi, hentry⟩ := List.mem_iff_getElem.1 hmtop
    rw [List.getD_eq_getElem _ _ (by omega : 0 < top.length)]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (hmin _ (Multiset.mem_toFinset.1 ha'.2)) ha'.1.symm)
    exact (htopSorted.getElem_le_getElem_of_le (Nat.zero_le i)).trans_eq hentry
  let T := ofHookEntries top leg htop hleg htopSorted hlegSorted hcorner
  have hT : T.content = w := by
    rw [content_hookShape]
    simp only [T, hookTopEntries_ofHookEntries, hookLegEntries_ofHookEntries, top, leg,
      Multiset.sort_eq, Finset.sort_eq, hcontent]
  refine ⟨⟨T, hT⟩, Subtype.ext ?_⟩
  change T.hookLegEntries.toFinset = D.val
  simp [T, leg]

/-- A hook tableau of prescribed content is equivalent to an unordered choice
of its distinct leg labels from the support with the least label removed. -/
noncomputable def hookTableauxEquiv (hm : m ∈ w) (hmin : ∀ a ∈ w, m ≤ a)
    (hcard : w.card = r + s + 1) :
    WithContent (hookShape r s) w ≃ ↥((w.toFinset.erase m).powersetCard s) :=
  Equiv.ofBijective (hookLegLabels hm hmin)
    ⟨hookLegLabels_injective hm hmin, hookLegLabels_surjective hm hmin hcard⟩

/-- A hook Kostka number depends only on the number of distinct labels. -/
theorem card_withContent_hookShape (hm : m ∈ w) (hmin : ∀ a ∈ w, m ≤ a)
    (hcard : w.card = r + s + 1) :
    Nat.card (WithContent (hookShape r s) w) = (w.toFinset.card - 1).choose s := by
  rw [Nat.card_congr (hookTableauxEquiv hm hmin hcard), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Multiset.mem_toFinset.2 hm)]

/-- For a hook with a single cell below the corner, any label except the minimum
can fill that cell. -/
theorem card_withContent_hookShape_leg_one (hm : m ∈ w) (hmin : ∀ a ∈ w, m ≤ a)
    (hcard : w.card = r + 2) :
    Nat.card (WithContent (hookShape r 1) w) = w.toFinset.card - 1 := by
  simpa only [Nat.choose_one_right] using card_withContent_hookShape hm hmin hcard

/-- A standard tableau of hook shape is determined by choosing the leg labels
from the labels other than zero. -/
theorem card_withContent_hookShape_range (r s : ℕ) :
    Nat.card (WithContent (hookShape r s) (Multiset.range (r + s + 1))) = (r + s).choose s := by
  rw [card_withContent_hookShape (m := 0) (by simp only [Multiset.mem_range]; omega)
    (fun a _ => Nat.zero_le a) (by simp)]
  simp

end SemistandardYoungTableau
