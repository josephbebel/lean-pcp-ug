import Slice.Harmonic.Dunkl.LastTwoCoeff
import Slice.PermAction
import Slice.Influence.Coordinate

/-!
# Lifting slices to the last two coordinates

Facts about `liftSliceLast` and `liftSliceSecondLast`, which embed `Slice n (r - 1)` into
`Slice (n + 2) r` by adding `last n` or `secondLast n`: membership of the two extra coordinates,
injectivity, surjectivity onto the sets containing exactly one of them, and the fact that swapping
the two coordinates exchanges the two lifts.
-/

open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW

open BigOperators

section SwapLift

variable {n r : ℕ} [DecidableEq (Fin (n + 2))]

lemma swap_liftSliceLast_eq_liftSliceSecondLast (hr : 0 < r) (T : Slice n (r - 1)) :
    Slice.swap (liftSliceLast (n := n) (r := r) hr T)
      (last n) (by
        simp [liftSliceLast]) (secondLast n) (by
        simp [liftSliceLast, secondLast_not_mem_castSucc2Finset, secondLast_ne_last]) =
      liftSliceSecondLast (n := n) (r := r) hr T := by
  classical
  apply Subtype.ext
  simp [Slice.swap_val, liftSliceLast, liftSliceSecondLast, last_not_mem_castSucc2Finset]

lemma swap_liftSliceSecondLast_eq_liftSliceLast (hr : 0 < r) (T : Slice n (r - 1)) :
    Slice.swap (liftSliceSecondLast (n := n) (r := r) hr T)
      (secondLast n) (by
        simp [liftSliceSecondLast]) (last n) (by
        have hne : last n ≠ secondLast n := by
          intro h
          exact secondLast_ne_last n h.symm
        simp [liftSliceSecondLast, last_not_mem_castSucc2Finset, hne]) =
      liftSliceLast (n := n) (r := r) hr T := by
  classical
  apply Subtype.ext
  simp [Slice.swap_val, liftSliceLast, liftSliceSecondLast, secondLast_not_mem_castSucc2Finset]

end SwapLift

section PairwiseLastTwo

variable {n r : ℕ} [DecidableEq (Fin (n + 2))]

lemma liftSliceLast_last_mem (hr : 0 < r) (T : Slice n (r - 1)) :
    last n ∈ (liftSliceLast (n := n) (r := r) hr T).1 := by
  simp [liftSliceLast]

lemma liftSliceLast_secondLast_not_mem (hr : 0 < r) (T : Slice n (r - 1)) :
    secondLast n ∉ (liftSliceLast (n := n) (r := r) hr T).1 := by
  have hne : secondLast n ≠ last n := secondLast_ne_last n
  simp [liftSliceLast, secondLast_not_mem_castSucc2Finset, hne]

lemma liftSliceSecondLast_secondLast_mem (hr : 0 < r) (T : Slice n (r - 1)) :
    secondLast n ∈ (liftSliceSecondLast (n := n) (r := r) hr T).1 := by
  simp [liftSliceSecondLast]

lemma liftSliceSecondLast_last_not_mem (hr : 0 < r) (T : Slice n (r - 1)) :
    last n ∉ (liftSliceSecondLast (n := n) (r := r) hr T).1 := by
  have hne : last n ≠ secondLast n := by
    intro h
    exact secondLast_ne_last n h.symm
  simp [liftSliceSecondLast, last_not_mem_castSucc2Finset, hne]

lemma liftSliceLast_injective (hr : 0 < r) :
    Function.Injective (liftSliceLast (n := n) (r := r) hr) := by
  intro T₁ T₂ h
  apply Subtype.ext
  have h' :
      (liftSliceLast (n := n) (r := r) hr T₁).1 =
        (liftSliceLast (n := n) (r := r) hr T₂).1 := by
    simpa using congrArg Subtype.val h
  have hbase :
      castSucc2Finset n T₁.1 = castSucc2Finset n T₂.1 := by
    have h1 :
        (liftSliceLast (n := n) (r := r) hr T₁).1.erase (last n) =
          castSucc2Finset n T₁.1 := by
      simp [liftSliceLast, last_not_mem_castSucc2Finset]
    have h2 :
        (liftSliceLast (n := n) (r := r) hr T₂).1.erase (last n) =
          castSucc2Finset n T₂.1 := by
      simp [liftSliceLast, last_not_mem_castSucc2Finset]
    simpa [h1, h2] using congrArg (fun s => s.erase (last n)) h'
  ext i
  have hmem :
      castSucc2Emb n i ∈ castSucc2Finset n T₁.1 ↔
        castSucc2Emb n i ∈ castSucc2Finset n T₂.1 := by
    simp [hbase]
  exact
    (castSucc2Emb_mem_castSucc2Finset_iff n T₁.1 i).symm.trans
      (hmem.trans (castSucc2Emb_mem_castSucc2Finset_iff n T₂.1 i))

lemma liftSliceSecondLast_injective (hr : 0 < r) :
    Function.Injective (liftSliceSecondLast (n := n) (r := r) hr) := by
  intro T₁ T₂ h
  apply Subtype.ext
  have h' :
      (liftSliceSecondLast (n := n) (r := r) hr T₁).1 =
        (liftSliceSecondLast (n := n) (r := r) hr T₂).1 := by
    simpa using congrArg Subtype.val h
  have hbase :
      castSucc2Finset n T₁.1 = castSucc2Finset n T₂.1 := by
    have h1 :
        (liftSliceSecondLast (n := n) (r := r) hr T₁).1.erase (secondLast n) =
          castSucc2Finset n T₁.1 := by
      simp [liftSliceSecondLast, secondLast_not_mem_castSucc2Finset]
    have h2 :
        (liftSliceSecondLast (n := n) (r := r) hr T₂).1.erase (secondLast n) =
          castSucc2Finset n T₂.1 := by
      simp [liftSliceSecondLast, secondLast_not_mem_castSucc2Finset]
    simpa [h1, h2] using congrArg (fun s => s.erase (secondLast n)) h'
  ext i
  have hmem :
      castSucc2Emb n i ∈ castSucc2Finset n T₁.1 ↔
        castSucc2Emb n i ∈ castSucc2Finset n T₂.1 := by
    simp [hbase]
  exact
    (castSucc2Emb_mem_castSucc2Finset_iff n T₁.1 i).symm.trans
      (hmem.trans (castSucc2Emb_mem_castSucc2Finset_iff n T₂.1 i))

lemma exists_liftSliceLast_of_last_mem_not_secondLast (hr : 0 < r)
    (S : Slice (n + 2) r)
    (hlast : last n ∈ S.1) (hsecond : secondLast n ∉ S.1) :
    ∃ T : Slice n (r - 1), liftSliceLast (n := n) (r := r) hr T = S := by
  classical
  let base : Finset (Fin (n + 2)) := S.1.erase (last n)
  have hbase_sub : base ⊆ castSucc2Finset n (Finset.univ : Finset (Fin n)) := by
    intro x hx
    have hx_not_last : x ≠ last n := (Finset.mem_erase.mp hx).1
    have hx_mem : x ∈ S.1 := (Finset.mem_erase.mp hx).2
    have hx_not_second : x ≠ secondLast n := by
      intro h
      subst h
      exact hsecond hx_mem
    exact (mem_castSucc2Finset_univ_iff (n := n) (x := x)).2 ⟨hx_not_second, hx_not_last⟩
  let Tset : Finset (Fin n) := dropCastSucc2 n base
  have hbase_eq : castSucc2Finset n Tset = base :=
    castSucc2Finset_dropCastSucc2_eq_of_subset (n := n) (T := (Finset.univ : Finset (Fin n)))
      (U := base) hbase_sub
  have hcard_base : base.card = r - 1 := by
    have hS : S.1.card = r := S.property
    simpa [base, hS] using (Finset.card_erase_of_mem hlast)
  have hcard_Tset : Tset.card = r - 1 := by
    have hcard : (castSucc2Finset n Tset).card = Tset.card := by
      simpa using (card_castSucc2Finset (n := n) Tset)
    have hcard' : Tset.card = (castSucc2Finset n Tset).card := hcard.symm
    have hcard'' : (castSucc2Finset n Tset).card = base.card := by
      simp [hbase_eq]
    exact hcard'.trans (hcard''.trans hcard_base)
  refine ⟨⟨Tset, hcard_Tset⟩, ?_⟩
  apply Subtype.ext
  calc
    (liftSliceLast (n := n) (r := r) hr ⟨Tset, hcard_Tset⟩).1
        = insert (last n) (castSucc2Finset n Tset) := by
            simp [liftSliceLast]
    _ = insert (last n) base := by simp [hbase_eq]
    _ = S.1 := by
          simpa [base] using (Finset.insert_erase hlast)

lemma exists_liftSliceSecondLast_of_secondLast_mem_not_last (hr : 0 < r)
    (S : Slice (n + 2) r)
    (hsecond : secondLast n ∈ S.1) (hlast : last n ∉ S.1) :
    ∃ T : Slice n (r - 1), liftSliceSecondLast (n := n) (r := r) hr T = S := by
  classical
  let base : Finset (Fin (n + 2)) := S.1.erase (secondLast n)
  have hbase_sub : base ⊆ castSucc2Finset n (Finset.univ : Finset (Fin n)) := by
    intro x hx
    have hx_not_second : x ≠ secondLast n := (Finset.mem_erase.mp hx).1
    have hx_mem : x ∈ S.1 := (Finset.mem_erase.mp hx).2
    have hx_not_last : x ≠ last n := by
      intro h
      subst h
      exact hlast hx_mem
    exact (mem_castSucc2Finset_univ_iff (n := n) (x := x)).2 ⟨hx_not_second, hx_not_last⟩
  let Tset : Finset (Fin n) := dropCastSucc2 n base
  have hbase_eq : castSucc2Finset n Tset = base :=
    castSucc2Finset_dropCastSucc2_eq_of_subset (n := n) (T := (Finset.univ : Finset (Fin n)))
      (U := base) hbase_sub
  have hcard_base : base.card = r - 1 := by
    have hS : S.1.card = r := S.property
    simpa [base, hS] using (Finset.card_erase_of_mem hsecond)
  have hcard_Tset : Tset.card = r - 1 := by
    have hcard : (castSucc2Finset n Tset).card = Tset.card := by
      simpa using (card_castSucc2Finset (n := n) Tset)
    have hcard' : Tset.card = (castSucc2Finset n Tset).card := hcard.symm
    have hcard'' : (castSucc2Finset n Tset).card = base.card := by
      simp [hbase_eq]
    exact hcard'.trans (hcard''.trans hcard_base)
  refine ⟨⟨Tset, hcard_Tset⟩, ?_⟩
  apply Subtype.ext
  calc
    (liftSliceSecondLast (n := n) (r := r) hr ⟨Tset, hcard_Tset⟩).1
        = insert (secondLast n) (castSucc2Finset n Tset) := by
            simp [liftSliceSecondLast]
    _ = insert (secondLast n) base := by simp [hbase_eq]
    _ = S.1 := by
          simpa [base] using (Finset.insert_erase hsecond)

end PairwiseLastTwo

end Invariance.FKMW
