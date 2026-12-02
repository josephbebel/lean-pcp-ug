import Slice.Harmonic.Polynomial.Restrict

/-!
# Splitting a slice along the last coordinate

A point of `Slice (m + 1) r` either omits the last coordinate, giving a point of `Slice m r`,
or contains it, giving a point of `Slice m (r - 1)` after erasing it. This file defines both
maps (`dropLastSlice`, `dropLastSliceEraseLast`) and the cardinality facts behind them.
-/

open Slice.MultilinearPoly
open Finset

noncomputable section

namespace Slice

open scoped BigOperators

namespace SliceSplit

/-- Drop the last coordinate from a finset of `Fin (m+1)` by taking the preimage of `castSucc`. -/
def dropLast {m : ℕ} (U : Finset (Fin (m + 1))) : Finset (Fin m) :=
  U.preimage Fin.castSucc (Fin.castSucc_injective m).injOn

lemma map_castSucc_dropLast_eraseLast {m : ℕ} (U : Finset (Fin (m + 1))) :
    (dropLast (m := m) U).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ =
      U.erase (Fin.last m) := by
  classical
  ext j
  constructor
  · intro hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    have : Fin.castSucc i ∈ U := by
      simpa [dropLast] using (Finset.mem_preimage.mp hi)
    have hne : (Fin.castSucc i : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
    exact Finset.mem_erase.mpr ⟨hne, this⟩
  · intro hj
    rcases Finset.mem_erase.mp hj with ⟨hne, hjU⟩
    have hjlt : j < Fin.last m := Fin.lt_last_iff_ne_last.mpr hne
    let i : Fin m := j.castPred hjlt.ne
    have hij : Fin.castSucc i = j := by simp [i]
    refine Finset.mem_map.mpr ?_
    refine ⟨i, ?_, hij⟩
    have hiU : Fin.castSucc i ∈ U := by simpa [hij] using hjU
    simpa [dropLast] using hiU

lemma card_dropLast_of_not_mem_last {m : ℕ} (U : Finset (Fin (m + 1)))
    (h : Fin.last m ∉ U) :
    (dropLast (m := m) U).card = U.card := by
  classical
  have hmap : (dropLast (m := m) U).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ = U := by
    simpa [Finset.erase_eq_of_notMem h] using map_castSucc_dropLast_eraseLast (m := m) U
  have hcard_map :
      ((dropLast (m := m) U).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩).card =
        (dropLast (m := m) U).card := by
    simp
  have this : ((dropLast (m := m) U).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩).card = U.card :=
    congrArg Finset.card hmap
  exact hcard_map.symm.trans this

lemma card_dropLast_eraseLast_of_mem {m : ℕ} (U : Finset (Fin (m + 1)))
    (h : Fin.last m ∈ U) :
    (dropLast (m := m) (U.erase (Fin.last m))).card = U.card - 1 := by
  classical
  have hnot : Fin.last m ∉ U.erase (Fin.last m) := by simp
  have hcard := card_dropLast_of_not_mem_last (m := m) (U := U.erase (Fin.last m)) hnot
  simpa [Finset.card_erase_of_mem h] using hcard

/-- A point `S` of `Slice (m+1) r` not containing the last coordinate, as a point of `Slice m r`. -/
def dropLastSlice {m r : ℕ} (S : Slice (m + 1) r) (h : Fin.last m ∉ S.1) : Slice m r :=
  ⟨dropLast (m := m) S.1, by
    simpa [S.2] using (card_dropLast_of_not_mem_last (m := m) (U := S.1) h)⟩

/-- A point `S` of `Slice (m+1) r` containing the last coordinate, with it erased, as a point of
`Slice m (r-1)`. -/
def dropLastSliceEraseLast {m r : ℕ} (S : Slice (m + 1) r) (h : Fin.last m ∈ S.1) :
    Slice m (r - 1) :=
  ⟨dropLast (m := m) (S.1.erase (Fin.last m)), by
    have hcard := card_dropLast_eraseLast_of_mem (m := m) (U := S.1) h
    simpa [S.2] using hcard⟩

end SliceSplit

end Slice
