import PCP.HarshaSudan.Inner.ComposedVerifier

/-!
# The folding anchor of the composed `B` oracle

The folded `B` oracle of the composed verifier (Harsha–Sudan, *Small PCPs with low query
complexity*, §4) decides between a query and its negation using the first satisfying full answer
tuple in the `Encodable` order of the answer space. `queryFlip_B_firstSat` states this for the
correction bit `queryFlip` of each of the seven `B` queries.
-/

namespace PCP.HarshaSudan
section

open PCP PCP.HarshaSudan.Inner

/-- Restricting a finite `Encodable` type to the elements satisfying `P` preserves the
`Encodable` order: `sortedUniv` of the subtype is the filter of `sortedUniv`. -/
theorem sortedUniv_subtype_filter {α : Type*} [Fintype α] [Encodable α]
    (P : α → Prop) [DecidablePred P] :
    (Encodable.sortedUniv {x : α // P x}).map Subtype.val =
      (Encodable.sortedUniv α).filter P := by
  let : LinearOrder α :=
    LinearOrder.lift' (Encodable.encode' α) (Encodable.encode' α).injective
  let : LinearOrder {x : α // P x} := inferInstance
  have hmap : (Encodable.sortedUniv {x : α // P x}).map Subtype.val =
      ((Finset.univ.filter P) : Finset α).sort := by
    change ((Finset.univ : Finset {x : α // P x}).sort).map Subtype.val =
      ((Finset.univ.filter P) : Finset α).sort
    have h := Finset.map_sort (Function.Embedding.subtype P)
      (Finset.univ : Finset {x : α // P x}) (· ≤ ·) (· ≤ ·) (by simp)
    have hfin : (Finset.univ : Finset {x : α // P x}).map
        (Function.Embedding.subtype P) = Finset.univ.filter P := by
      ext x
      simp
    rw [hfin] at h
    exact h
  rw [hmap]
  apply List.SortedLT.eq_of_mem_iff
  · exact Finset.sortedLT_sort _
  · exact (List.Pairwise.filter _ (Finset.sortedLT_sort _).pairwise).sortedLT
  · intro x
    simp

/-- `canonFlip f` is `f` at the first element of `sortedUniv`, or `false` for an empty
type. -/
theorem canonFlip_eq_sortedHead {I : Type*} [Fintype I] [Encodable I]
    (f : I → Bool) :
    canonFlip f = ((Encodable.sortedUniv I).head?.map f).getD false := by
  by_cases h : Fintype.card I = 0
  · have he : Encodable.sortedUniv I = [] := by
      apply List.length_eq_zero_iff.mp
      simp [Encodable.length_sortedUniv, h]
    simp [canonFlip, h, he]
  · have hl : 0 < (Encodable.sortedUniv I).length := by
      rw [Encodable.length_sortedUniv]
      omega
    cases hlist : Encodable.sortedUniv I with
    | nil => simp [hlist] at hl
    | cons x xs =>
        simp [canonFlip, h, Encodable.fintypeEquivFin, hlist, Equiv.cast]
        rw [← Fin.cast_eq_cast (Encodable.length_sortedUniv I).symm]
        simp

/-- Harsha–Sudan §4, Steps 4–5: the correction bit of the `k`-th `B` query is that query's value at
the first satisfying full answer tuple, in the `Encodable` order of `Fin p → Answer a`, and
`false` if no tuple satisfies the outer circuit. -/
theorem queryFlip_B_firstSat {p r a : ℕ} {Stmt Question : Type*}
    [Fintype Question] (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r + innerBits p a)) (k : Fin 7) :
    queryFlip V φ R (Sum.inr k) =
      (((Encodable.sortedUniv (Fin p → Answer a)).filter
          (fun x => outerCircuit V φ (outerRand R) x = true)).head?.map
        (fun x => if h : outerCircuit V φ (outerRand R) x = true then
          bQueries _ (innerRandOf V φ R) k ⟨x, h⟩ else false)).getD false := by
  change canonFlip (bQueries _ (innerRandOf V φ R) k) = _
  rw [canonFlip_eq_sortedHead]
  rw [← sortedUniv_subtype_filter
    (fun x : Fin p → Answer a => outerCircuit V φ (outerRand R) x = true)]
  cases hlist : Encodable.sortedUniv
      (SatSet (outerCircuit V φ (outerRand R))) with
  | nil => simp
  | cons x xs => simp [x.property]

end
end PCP.HarshaSudan
