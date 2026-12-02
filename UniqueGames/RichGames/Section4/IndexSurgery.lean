import UniqueGames.RichGames.Section4.RestrictInfluence

/-!
# Deleting a prescribed fibre from a 2-to-1 map (Lemma 4.9)

In the proof of Lemma 4.9 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), the
paper passes from maps in `S_{2n,n}` conditioned on `π(i) = π(i') = j` to maps in
`S_{2(n-1),n-1}` by deleting the prescribed source pair and target.  This file formalizes the
index bookkeeping of that operation: the deletion (`condMapRemove`), the inverse insertion
(`condMapInsert`) and the resulting identity of averages (`condMaps_average_reindex`).

It also records that rough balance of a pull-back `π⁻¹(x)` does not depend on the 2-to-1 map `π`
(`isRoughlyBalanced_pullback_invariant`): the symbol multiplicities of `π⁻¹(x)` are twice those
of `x`. This is why the balance indicator can be dropped once `x` (or a shifted `x`) is fixed.
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators

noncomputable section

/-! ## The balance indicator is constant on a pullback fibre -/

/-- Rough balance of a two-to-one pullback depends only on the word being pulled back, not on the
map.  This is the paper's justification for dropping the `1_E` factor after fixing `x` and a shift.
-/
theorem isRoughlyBalanced_pullback_invariant {m n : ℕ} [NeZero m]
    {K : ℝ} (π ρ : TwoToOne (Fin (2 * n)) (Fin n))
    (x : LongCodePoint m n) :
    IsRoughlyBalanced m n K (pullback π.1 x) ↔
      IsRoughlyBalanced m n K (pullback ρ.1 x) := by
  rw [isRoughlyBalanced_iff, isRoughlyBalanced_iff]
  constructor
  · intro h s
    have hs := h s
    rw [symbolCount_pullback π x s] at hs
    rw [symbolCount_pullback ρ x s]
    exact hs
  · intro h s
    have hs := h s
    rw [symbolCount_pullback ρ x s] at hs
    rw [symbolCount_pullback π x s]
    exact hs

/-! ## Removing the prescribed pair -/

/-- The source indices left after deleting `i` and `i'`. -/
def condSourceSet {n : ℕ} (i i' : Fin (2 * n)) : Finset (Fin (2 * n)) :=
  (univ.erase i).erase i'

/-- The target indices left after deleting `j`. -/
def condTargetSet {n : ℕ} (j : Fin n) : Finset (Fin n) :=
  univ.erase j

theorem condSourceSet_card {n : ℕ} {i i' : Fin (2 * n)} (hii' : i ≠ i') :
    (condSourceSet i i').card = 2 * (n - 1) := by
  have hi'mem : i' ∈ (univ : Finset (Fin (2 * n))).erase i := by
    rw [mem_erase]
    exact ⟨Ne.symm hii', mem_univ _⟩
  rw [condSourceSet, card_erase_of_mem hi'mem,
    card_erase_of_mem (mem_univ i), card_univ]
  simp only [Fintype.card_fin]
  omega

theorem condTargetSet_card {n : ℕ} (j : Fin n) :
    (condTargetSet j).card = n - 1 := by
  rw [condTargetSet, card_erase_of_mem (mem_univ j), card_univ]
  simp only [Fintype.card_fin]

/-- An equivalence `Fin (2(n-1)) ≃ condSourceSet i i'`, chosen from the equality of
cardinalities. -/
def condSourceEquiv {n : ℕ} {i i' : Fin (2 * n)} (hii' : i ≠ i') :
    Fin (2 * (n - 1)) ≃ condSourceSet i i' :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_coe, condSourceSet_card hii'])

/-- An equivalence `Fin (n-1) ≃ condTargetSet j`, chosen from the equality of cardinalities. -/
def condTargetEquiv {n : ℕ} (j : Fin n) : Fin (n - 1) ≃ condTargetSet j :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_coe, condTargetSet_card])

/-- Restriction of a conditioned map to the two complements, before changing their finite index
types. -/
def condRemoveMapSub {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (π : TwoToOne (Fin (2 * n)) (Fin n)) (hii' : i ≠ i')
    (hi : π.1 i = j) (hi' : π.1 i' = j) :
    condSourceSet i i' → condTargetSet j := fun a =>
  ⟨π.1 a.1, by
    refine mem_erase.2 ⟨?_, mem_univ _⟩
    intro hπ
    have hcases := (twoToOne_mem_fiber_iff π.1 π.2 hii' hi hi' a.1).1 hπ
    rcases hcases with h | h
    · exact (mem_erase.1 (mem_erase.1 a.2).2).1 h
    · exact (mem_erase.1 a.2).1 h⟩

/-- The complement restriction remains 2-to-1.  This is the finite-fibre part of the paper's
`Fin (2n) \ {i,i'} ≃ Fin (2(n−1))` surgery. -/
theorem condRemoveMapSub_isDToOne {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (π : TwoToOne (Fin (2 * n)) (Fin n)) (hii' : i ≠ i')
    (hi : π.1 i = j) (hi' : π.1 i' = j) :
    IsDToOne 2 (condRemoveMapSub π hii' hi hi') := by
  intro b
  let inv : (l : Fin (2 * n)) → l ∈ (univ.filter fun l => π.1 l = b.1) →
      condSourceSet i i' := fun l hl => ⟨l, by
    refine mem_erase.2 ⟨?_, ?_⟩
    · intro hli'
      subst hli'
      have hb : b.1 = j := (mem_filter.1 hl).2.symm.trans hi'
      exact (mem_erase.1 b.2).1 hb
    · refine mem_erase.2 ⟨?_, mem_univ _⟩
      intro hli
      subst hli
      have hb : b.1 = j := (mem_filter.1 hl).2.symm.trans hi
      exact (mem_erase.1 b.2).1 hb⟩
  calc
    (univ.filter fun a : condSourceSet i i' => condRemoveMapSub π hii' hi hi' a = b).card =
        (univ.filter fun l : Fin (2 * n) => π.1 l = b.1).card := by
      refine Finset.card_bij' (fun a ha => a.1) (fun l hl => inv l hl) ?_ ?_ ?_ ?_
      · intro a ha
        have heq := congrArg Subtype.val (show condRemoveMapSub π hii' hi hi' a = b from
          (mem_filter.1 ha).2)
        exact mem_filter.2 ⟨mem_univ _, heq⟩
      · intro l hl
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        apply Subtype.ext
        exact (mem_filter.1 hl).2
      · intro a ha
        apply Subtype.ext
        rfl
      · intro l hl
        rfl
    _ = 2 := π.2 b.1

/-- The complement restriction with its source and target indices recoded as `Fin`s. -/
def condRemoveMap {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (π : TwoToOne (Fin (2 * n)) (Fin n)) (hii' : i ≠ i')
    (hi : π.1 i = j) (hi' : π.1 i' = j) :
    Fin (2 * (n - 1)) → Fin (n - 1) :=
  (condTargetEquiv j).symm ∘ condRemoveMapSub π hii' hi hi' ∘ condSourceEquiv hii'

/-- The recoded complement restriction is a 2-to-1 map on `Fin (2(n−1)) → Fin (n−1)`. -/
theorem condRemoveMap_isDToOne {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (π : TwoToOne (Fin (2 * n)) (Fin n)) (hii' : i ≠ i')
    (hi : π.1 i = j) (hi' : π.1 i' = j) :
    IsDToOne 2 (condRemoveMap π hii' hi hi') := by
  have hsub := condRemoveMapSub_isDToOne π hii' hi hi'
  have hpre := isDToOne_comp (condSourceEquiv hii').bijective hsub
  have hpost := isDToOne_postcomp (condTargetEquiv j).symm.bijective hpre
  simpa [condRemoveMap, Function.comp_def] using hpost

/-! ## Inserting the prescribed pair -/

/-- An element of the source complement, built from an ambient source index known not to be in the
prescribed pair. -/
def condSourcePoint {n : ℕ} {i i' : Fin (2 * n)} (l : Fin (2 * n))
    (hli : l ≠ i) (hli' : l ≠ i') : condSourceSet i i' :=
  ⟨l, mem_erase.2 ⟨hli', mem_erase.2 ⟨hli, mem_univ _⟩⟩⟩

/-- A reduced map `ρ : Fin (2(n-1)) → Fin (n-1)` read as a map
`condSourceSet i i' → condTargetSet j` through `condSourceEquiv` and `condTargetEquiv`. -/
def condInsertMapSub {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) (hii' : i ≠ i') :
    condSourceSet i i' → condTargetSet j :=
  condTargetEquiv j ∘ ρ.1 ∘ (condSourceEquiv hii').symm

theorem condInsertMapSub_isDToOne {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) (hii' : i ≠ i') :
    IsDToOne 2 (condInsertMapSub (j := j) ρ hii') := by
  have hpre := isDToOne_comp (condSourceEquiv hii').symm.bijective ρ.2
  have hpost := isDToOne_postcomp (condTargetEquiv j).bijective hpre
  simpa [condInsertMapSub, Function.comp_def] using hpost

/-- Insert the prescribed fibre `{i,i'} ↦ j` into a reduced 2-to-1 map. -/
def condInsertMap {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) (hii' : i ≠ i') :
    Fin (2 * n) → Fin n := fun l =>
  if hli : l = i then j else
    if hli' : l = i' then j else
      (condInsertMapSub (j := j) ρ hii'
        (condSourcePoint l hli hli')).1

theorem condInsertMap_isDToOne {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) (hii' : i ≠ i') :
    IsDToOne 2 (condInsertMap (j := j) ρ hii') := by
  intro b
  by_cases hb : b = j
  · subst b
    have hset :
        (univ.filter fun l : Fin (2 * n) => condInsertMap (j := j) ρ hii' l = j) = {i, i'} := by
      ext l
      by_cases hli : l = i
      · subst l
        simp [condInsertMap]
      · by_cases hli' : l = i'
        · subst l
          simp [condInsertMap]
        · simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
            hli, hli', or_false]
          simp only [condInsertMap, dite_eq_right hli, dite_eq_right hli']
          constructor
          · intro h
            exact (mem_erase.1 (condInsertMapSub (j := j) ρ hii'
              (condSourcePoint l hli hli')).2).1 h
          · intro h
            exact False.elim h
    rw [hset]
    simp [hii']
  · let b' : condTargetSet j := ⟨b, mem_erase.2 ⟨hb, mem_univ _⟩⟩
    have hli_of_mem : ∀ (l : Fin (2 * n)),
        l ∈ (univ.filter fun l : Fin (2 * n) => condInsertMap (j := j) ρ hii' l = b) →
          l ≠ i := by
      intro l hl hli
      subst hli
      have hval : j = b := by
        simpa [condInsertMap] using (mem_filter.1 hl).2
      exact hb hval.symm
    have hli'_of_mem : ∀ (l : Fin (2 * n)),
        l ∈ (univ.filter fun l : Fin (2 * n) => condInsertMap (j := j) ρ hii' l = b) →
          l ≠ i' := by
      intro l hl hli'
      subst hli'
      have hval : j = b := by
        simpa [condInsertMap] using (mem_filter.1 hl).2
      exact hb hval.symm
    calc
      (univ.filter fun l : Fin (2 * n) => condInsertMap (j := j) ρ hii' l = b).card =
          (univ.filter fun a : condSourceSet i i' =>
            condInsertMapSub (j := j) ρ hii' a = b').card := by
        refine Finset.card_bij' (fun l hl => condSourcePoint l (hli_of_mem l hl)
            (hli'_of_mem l hl)) (fun a ha => a.1) ?_ ?_ ?_ ?_
        · intro l hl
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          apply Subtype.ext
          simpa [condInsertMap, b', hli_of_mem l hl, hli'_of_mem l hl] using
            (mem_filter.1 hl).2
        · intro a ha
          have hli : a.1 ≠ i := (mem_erase.1 (mem_erase.1 a.2).2).1
          have hli' : a.1 ≠ i' := (mem_erase.1 a.2).1
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          simp only [condInsertMap, dite_eq_right hli, dite_eq_right hli']
          have haeq : condSourcePoint a.1 hli hli' = a := by
            apply Subtype.ext
            rfl
          rw [haeq]
          exact congrArg Subtype.val (mem_filter.1 ha).2
        · intro l hl
          rfl
        · intro a ha
          apply Subtype.ext
          rfl
      _ = 2 := condInsertMapSub_isDToOne (j := j) ρ hii' b'

/-! ## The conditioned map equivalence -/

/-- Remove the prescribed fibre from a member of `condMaps`. -/
def condMapRemove {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i')
    (p : condMaps n i i' j) : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) :=
  let hp : p.1.1 i = j ∧ p.1.1 i' = j := by
    simpa [condMaps] using (mem_filter.1 p.2).2
  ⟨condRemoveMap p.1 hii' hp.1 hp.2,
    condRemoveMap_isDToOne p.1 hii' hp.1 hp.2⟩

/-- Insert the prescribed fibre into a reduced 2-to-1 map, giving a member of `condMaps`. -/
def condMapInsert {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) (hii' : i ≠ i') :
    condMaps n i i' j :=
  ⟨⟨condInsertMap (j := j) ρ hii', condInsertMap_isDToOne (j := j) ρ hii'⟩, by
    simp [condMaps, condInsertMap]
  ⟩

theorem condMapRemove_insert {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) (hii' : i ≠ i') :
    condMapRemove (j := j) hii' (condMapInsert (j := j) ρ hii') = ρ := by
  apply Subtype.ext
  funext a
  simp only [condMapRemove, condMapInsert]
  let s : condSourceSet i i' := condSourceEquiv hii' a
  have hsi : s.1 ≠ i := (mem_erase.1 (mem_erase.1 s.2).2).1
  have hsi' : s.1 ≠ i' := (mem_erase.1 s.2).1
  have hsp : condSourcePoint s.1 hsi hsi' = s := by
    apply Subtype.ext
    rfl
  have hmap : condInsertMap (j := j) ρ hii' s.1 =
      (condInsertMapSub (j := j) ρ hii' s).1 := by
    simp only [condInsertMap, dite_eq_right hsi, dite_eq_right hsi']
    rw [hsp]
  have hiins : condInsertMap (j := j) ρ hii' i = j := by
    simp [condInsertMap]
  have hi'ins : condInsertMap (j := j) ρ hii' i' = j := by
    simp [condInsertMap, Ne.symm hii']
  have hsubmap :
      condRemoveMapSub (j := j)
          (⟨condInsertMap (j := j) ρ hii', condInsertMap_isDToOne (j := j) ρ hii'⟩ :
            TwoToOne (Fin (2 * n)) (Fin n)) hii' hiins hi'ins s =
        condInsertMapSub (j := j) ρ hii' s := by
    apply Subtype.ext
    exact hmap
  simp only [condRemoveMap, Function.comp_apply]
  rw [show condSourceEquiv hii' a = s from rfl, hsubmap]
  simp [condInsertMapSub, s]

theorem condMapInsert_remove {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (p : condMaps n i i' j) :
    condMapInsert (j := j) (condMapRemove (j := j) hii' p) hii' = p := by
  apply Subtype.ext
  apply Subtype.ext
  funext l
  have hp : p.1.1 i = j ∧ p.1.1 i' = j := by
    simpa [condMaps] using (mem_filter.1 p.2).2
  by_cases hli : l = i
  · subst l
    simp [condMapInsert, condInsertMap, hp.1]
  · by_cases hli' : l = i'
    · subst l
      simp [condMapInsert, condInsertMap, hp.2]
    · simp [condMapInsert, condInsertMap, condMapRemove, condRemoveMap,
        condRemoveMapSub, condInsertMapSub, condSourcePoint, hli, hli']

/-- For `i ≠ i'`, the average of `H` over the 2-to-1 maps sending `i` and `i'` to `j` equals the
average over `ρ ∈ S_{2(n-1),n-1}` of `H` at the map obtained by inserting the fibre
`{i, i'} ↦ j` into `ρ`.

This is the averaging step in the proof of Lemma 4.9: after fixing the fibre `{i, i'} ↦ j`,
delete it, average over the resulting `S_{2(n-1),n-1}`, and insert it back when evaluating the
integrand. -/
theorem condMaps_average_reindex {n : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (H : TwoToOne (Fin (2 * n)) (Fin n) → ℝ) :
    (∑ π ∈ condMaps n i i' j, H π)
        / ((condMaps n i i' j).card : ℝ)
      = (∑ ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)),
          H (condMapInsert (j := j) ρ hii').1)
        / (Fintype.card (TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) : ℝ) := by
  classical
  let e : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) ≃
      condMaps n i i' j :=
    { toFun := fun ρ => condMapInsert (j := j) ρ hii'
      invFun := condMapRemove (j := j) hii'
      left_inv := fun ρ => condMapRemove_insert (j := j) ρ hii'
      right_inv := fun p => condMapInsert_remove (j := j) hii' p }
  have hsum : (∑ π ∈ condMaps n i i' j, H π)
      = ∑ ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)),
          H (condMapInsert (j := j) ρ hii').1 := by
    calc
      (∑ π ∈ condMaps n i i' j, H π) =
          ∑ p : condMaps n i i' j, H p.1 :=
        Finset.sum_subtype (condMaps n i i' j) (fun _ => Iff.rfl) H
      _ = ∑ ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)),
          H (condMapInsert (j := j) ρ hii').1 := by
        exact (Fintype.sum_equiv e
          (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
            H (condMapInsert (j := j) ρ hii').1)
          (fun p : condMaps n i i' j => H p.1) (fun ρ => rfl)).symm
  have hcard : (condMaps n i i' j).card =
      Fintype.card (TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) := by
    simpa [e] using Fintype.card_congr e.symm
  rw [hsum, hcard]

end

end UniqueGames.RichGames
