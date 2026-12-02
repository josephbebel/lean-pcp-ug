import UniqueGames.ConstantRegime.FilteredDiagonal.General.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Basic

Finite-field folded-support combinatorics for the general filtered-diagonal note.

This file works at the level of coefficient vectors on the standard codebook basis. It formalizes
the part of the note saying:

* in characteristic `2`, every folded non-singleton coefficient vector has support size at least
  `3`;
* for `q > 2`, there exist folded support-`2` impostors.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Support of a coefficient vector on the standard `m`-label codebook basis. -/
def filteredDiagCoeffSupport {q m : ℕ} (c : Fin m → ZMod q) : Finset (Fin m) :=
  Finset.univ.filter fun i => c i ≠ 0

/-- The folded affine hyperplane condition on codebook coefficients. -/
def filteredDiagFoldedCoeff {q m : ℕ} (c : Fin m → ZMod q) : Prop :=
  (∑ i, c i) = 1

/-- The singleton dictator coefficient vector. -/
def filteredDiagSingletonCoeff {q m : ℕ} (i : Fin m) : Fin m → ZMod q :=
  fun j => if j = i then 1 else 0

/-- A canonical support-`2` folded coefficient vector for `q > 2`. -/
@[reducible] def filteredDiagPairCoeff {q m : ℕ}
    (i j : Fin m) : Fin m → ZMod q :=
  fun k => if k = i then 2 else if k = j then -1 else 0

theorem mem_filteredDiagCoeffSupport_iff
    {q m : ℕ} {c : Fin m → ZMod q} {i : Fin m} :
    i ∈ filteredDiagCoeffSupport c ↔ c i ≠ 0 := by
  simp [filteredDiagCoeffSupport]

theorem filteredDiagFoldedCoeff_singleton
    {q m : ℕ} (i : Fin m) :
    filteredDiagFoldedCoeff (filteredDiagSingletonCoeff (q := q) (m := m) i) := by
  unfold filteredDiagFoldedCoeff filteredDiagSingletonCoeff
  classical
  simp

theorem filteredDiagCoeffSupport_singleton
    {q m : ℕ} [Fact (1 < q)] (i : Fin m) :
    filteredDiagCoeffSupport (filteredDiagSingletonCoeff (q := q) (m := m) i) = {i} := by
  ext j
  by_cases h : j = i
  · subst h
    simp [filteredDiagCoeffSupport, filteredDiagSingletonCoeff]
  · simp [filteredDiagCoeffSupport, filteredDiagSingletonCoeff, h]

theorem sum_eq_card_filteredDiagCoeffSupport_zmod2
    {m : ℕ} (c : Fin m → ZMod 2) :
    (∑ i, c i) = (filteredDiagCoeffSupport c).card := by
  classical
  have hpoint :
      ∀ i : Fin m, c i = if i ∈ filteredDiagCoeffSupport c then (1 : ZMod 2) else 0 := by
    intro i
    by_cases hci : c i = 0
    · simp [filteredDiagCoeffSupport, hci]
    · have h1 : c i = 1 := by
        obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (c i)
        rw [← hn]
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · have : (n : ZMod 2) = 0 := by
            rw [show ((n : ZMod 2) : ZMod 2) = (n % 2 : ℕ) by simp]
            simp [h0]
          have hzero : c i = 0 := by simpa [hn] using this
          exact (hci hzero).elim
        · have : (n : ZMod 2) = 1 := by
            rw [show ((n : ZMod 2) : ZMod 2) = (n % 2 : ℕ) by simp]
            simp [h1]
          simpa [hn] using this
      simp [filteredDiagCoeffSupport, h1]
  calc
    (∑ i, c i) = ∑ i, (if i ∈ filteredDiagCoeffSupport c then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact hpoint i
    _ = (filteredDiagCoeffSupport c).card := by
      simp

theorem odd_card_filteredDiagCoeffSupport_of_folded_zmod2
    {m : ℕ} {c : Fin m → ZMod 2}
    (hfold : filteredDiagFoldedCoeff c) :
    Odd (filteredDiagCoeffSupport c).card := by
  unfold filteredDiagFoldedCoeff at hfold
  rw [sum_eq_card_filteredDiagCoeffSupport_zmod2] at hfold
  exact (ZMod.natCast_eq_one_iff_odd).mp hfold

theorem three_le_card_filteredDiagCoeffSupport_of_folded_zmod2
    {m : ℕ} {c : Fin m → ZMod 2}
    (hfold : filteredDiagFoldedCoeff c)
    (hnot1 : (filteredDiagCoeffSupport c).card ≠ 1) :
    3 ≤ (filteredDiagCoeffSupport c).card := by
  have hodd : Odd (filteredDiagCoeffSupport c).card :=
    odd_card_filteredDiagCoeffSupport_of_folded_zmod2 hfold
  rcases hodd with ⟨k, hk⟩
  omega

theorem filteredDiagPairCoeff_folded
    {q m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    filteredDiagFoldedCoeff (filteredDiagPairCoeff (q := q) (m := m) i j) := by
  unfold filteredDiagFoldedCoeff filteredDiagPairCoeff
  classical
  have hi : i ∈ (Finset.univ : Finset (Fin m)) := by simp
  rw [← Finset.insert_erase hi, Finset.sum_insert (by simp)]
  rw [Finset.sum_eq_single j]
  · simp
    have hji : j ≠ i := by
      intro h
      exact hij h.symm
    simp [hji]
    change (2 + (-1 : ZMod q)) = 1
    norm_num
  · intro k hk hkj
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [hki, hkj]
  · intro hj
    have hji : j ≠ i := by
      intro h
      exact hij h.symm
    have : j ∈ Finset.erase (Finset.univ : Finset (Fin m)) i := by
      simp [hji]
    exact False.elim (hj this)

theorem filteredDiagCoeffSupport_pair
    {q m : ℕ} (hq : 3 ≤ q) {i j : Fin m} (hij : i ≠ j) :
    filteredDiagCoeffSupport (filteredDiagPairCoeff (q := q) (m := m) i j) = {i, j} := by
  classical
  let : Fact (1 < q) := ⟨lt_of_lt_of_le (by norm_num) hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hzero
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hzero
    have hqle : q ≤ 2 := Nat.le_of_dvd (by omega) this
    omega
  have hone : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hneg : (-1 : ZMod q) ≠ 0 := by
    exact neg_ne_zero.mpr hone
  ext k
  by_cases hki : k = i
  · subst hki
    simp [filteredDiagCoeffSupport, filteredDiagPairCoeff, hij, htwo]
  · by_cases hkj : k = j
    · subst hkj
      simp [filteredDiagCoeffSupport, filteredDiagPairCoeff, hki, hneg]
    · simp [filteredDiagCoeffSupport, filteredDiagPairCoeff, hki, hkj]

theorem exists_foldedCoeffSupport_card_eq_two_of_three_le_q
    {q m : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m) :
    ∃ c : Fin m → ZMod q,
      filteredDiagFoldedCoeff c ∧ (filteredDiagCoeffSupport c).card = 2 := by
  classical
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have : (0 : ℕ) = 1 := by simpa [i, j] using congrArg Fin.val h
    omega
  refine ⟨filteredDiagPairCoeff (q := q) (m := m) i j, filteredDiagPairCoeff_folded hij, ?_⟩
  rw [filteredDiagCoeffSupport_pair hq hij]
  simp [hij]

end

end UniqueGames.ConstantRegime
