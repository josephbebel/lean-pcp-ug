import PCP.HarshaSudan.Encoded.FrontierBRows
import PCP.HarshaSudan.Inner.ComposedFoldingAnchor
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Selecting the B-query folding correction

In the composed verifier of Harsha–Sudan, *Small PCPs with low query complexity*, §4, the folding
correction of a `B` query is the query's bit at the first answer tuple accepted by the outer
circuit (`queryFlip_B_firstSat`). `composedFirstSatBit` uses the Frontier selector on two
rows indexed by the answer tuples in their `Encodable` order: the predicate row (whether the outer
circuit accepts each tuple) and the row of query bits. `composedFirstSatBit_queryFlip_B` shows that
on the correct rows it returns `queryFlip V φ R (Sum.inr k)`. Computing the two rows from the
source data is done separately (`PCP.HarshaSudan.Encoded.ComposedPredicate`,
`PCP.HarshaSudan.Encoded.ComposedRows`).
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS


/-- Read the B-query bit at the first accepting tuple in the packed predicate row. -/
def composedFirstSatBit (z : List Bool) : List Bool :=
  [frontierComposedFirstSatBit (wirePairPrefix z) (wirePairSuffix z)]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem composedFirstSatBit_computableInPolyTime :
    ComputableInPolyTime composedFirstSatBit encBits encBits := by
  have h := frontierComposedFirstSatBit_computableInPolyTime.comp
    (wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime)
  exact bitsCons h (const [])

theorem composedFirstSatBit_wireValue (flags bits : List Bool) :
    composedFirstSatBit (wirePair flags bits) =
      if flags.getD (flags.findIdx id) false then
        [bits.getD (flags.findIdx id) false] else [false] := by
  have hi : flags.idxOf true = flags.findIdx id := by
    induction flags with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [List.findIdx_cons, ih]
  simp only [composedFirstSatBit, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierComposedFirstSatBit, hi]
  cases flags.getD (flags.findIdx id) false <;> rfl

theorem composedFirstSatBit_wirePair (flags bits : List Bool) :
    [frontierComposedFirstSatBit flags bits] = composedFirstSatBit (wirePair flags bits) := by
  simp only [composedFirstSatBit, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem composedFirstSatBit_zip (flags bits : List Bool) :
    composedFirstSatBit (wirePair flags bits) =
      [((flags.zip bits).find? (fun x => x.1)).map Prod.snd |>.getD false] := by
  rw [composedFirstSatBit_wireValue]
  simp only [List.getD_eq_getElem?_getD]
  induction flags generalizing bits with
  | nil => simp
  | cons b flags ih =>
      cases bits with
      | nil => cases b <;> simp [List.findIdx_cons]
      | cons c bits =>
          cases b <;> simp [List.findIdx_cons, ih]

theorem composedFirstSatBit_map {α : Type*} (xs : List α)
    (P B : α → Bool) :
    composedFirstSatBit (wirePair (xs.map P) (xs.map B)) =
      [((xs.filter P).head?.map B).getD false] := by
  rw [composedFirstSatBit_zip, List.zip_map']
  simp [List.find?_map, List.head?_filter, Function.comp_def]

/-- On the predicate row of the outer circuit and the row of the `k`-th B query, both listed over
the answer tuples in `Encodable` order, `composedFirstSatBit` returns the folding correction
`queryFlip V φ R (Sum.inr k)` of that query. -/
theorem composedFirstSatBit_queryFlip_B {p r a : ℕ}
    {Stmt Question : Type*} [Fintype Question]
    (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r + innerBits p a)) (k : Fin 7) :
    let xs := Encodable.sortedUniv (Fin p → Answer a)
    let C := outerCircuit V φ (outerRand R)
    let g := bQueries C (innerRandOf V φ R) k
    composedFirstSatBit (wirePair
      (xs.map (fun x => decide (C x = true)))
      (xs.map (fun x => if h : C x = true then g ⟨x, h⟩ else false))) =
      [queryFlip V φ R (Sum.inr k)] := by
  dsimp only
  rw [composedFirstSatBit_map, queryFlip_B_firstSat]

end
end PCP.HarshaSudan
