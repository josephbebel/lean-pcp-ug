import PCP.BGHSV05.EccStar.Program.FrontierRadix
import PCP.BGHSV05.Machine.Radix.FrontierKey
import PCP.BGHSV05.Machine.Radix.FrontierMap

/-! The stable Frontier sorter agrees with the evaluator's raw-record sort. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem radixKey_getD {W k : ℕ} {r : List Bool} (hr : r.length = W) (hk : k < W) :
    r.reverse.getD k false = r.getD (W - (k + 1)) false := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega)]
  congr 2
  omega

/-- Every pass makes exactly the same stable partition when it reads a reversed key. -/
theorem frontierRadixSort_raw {W : ℕ} (rs : List (List Bool))
    (hwidth : ∀ r ∈ rs, r.length = W) (k : ℕ) (hk : k ≤ W) :
    frontierRadixSort (k, rs.map (fun r => (r.reverse, r))) =
      (radixPasses W k rs).map (fun r => (r.reverse, r)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [frontierRadixSort_succ, ih (by omega), radixPasses_succ]
    let prev := radixPasses W k rs
    have hbit (r : List Bool) (hr : r ∈ prev) :
        r.reverse.getD k false = r.getD (W - (k + 1)) false :=
      radixKey_getD (hwidth r ((perm_radixPasses W k rs).mem_iff.mp hr)) (by omega)
    simp only [frontierRadixPass, frontierRadixBucket, bitPass, List.filter_map, List.map_append]
    congr 1 <;> apply congrArg (List.map (fun r : List Bool => (r.reverse, r))) <;>
      apply List.filter_congr <;> intro r hr <;> simp only [Function.comp_apply, hbit r hr] <;> rfl

/-- Sorting decorated records and stripping the keys gives the existing raw sort. -/
theorem frontierRadixSort_eq_radixSortList {W : ℕ} (hW : 0 < W) (bits : List Bool) :
    ((frontierRadixSort (W, (chunkRecords W bits).map (fun r => (r.reverse, r)))).map
      Prod.snd).flatten = radixSortList W bits := by
  rw [frontierRadixSort_raw _ (length_of_mem_chunkRecords W bits hW) W le_rfl, radixSortList]
  simp [Function.comp_def]

/-- The evaluator's sort reads raw records and returns raw records in sorted order. -/
def sortRawRecords (q : ℕ × List (List Bool)) : List (List Bool) :=
  (frontierRadixSort (q.1, q.2.map (fun r => (r.reverse, r)))).map Prod.snd

theorem sortRawRecords_eq_radixPasses {w : ℕ} (rs : List (List Bool))
    (hwidth : ∀ r ∈ rs, r.length = w) :
    sortRawRecords (w, rs) = radixPasses w w rs := by
  simp [sortRawRecords, frontierRadixSort_raw rs hwidth w le_rfl, Function.comp_def]

/-- The native sort includes streaming conversions at both ends of the radix loop. -/
def sortRawRecordsBudget (decorate sort strip : ℕ) (q : ℕ × List (List Bool)) : ℕ :=
  let tagged := (q.1, q.2.map fun r => (r.reverse, r))
  let inputLength := (encPair encNat (encList encBits) q).length
  inputLength + (inputLength + recordMapBudget encBits decorate q.2) +
    frontierRadixSortBudget encBits sort tagged +
    recordMapBudget (frontierRadixRecordEncoding encBits) strip (frontierRadixSort tagged)

theorem computableInO_sortRawRecords :
    ∃ decorate sort strip : ℕ, ComputableInO sortRawRecords
      (encPair encNat (encList encBits)) (encList encBits)
      (sortRawRecordsBudget decorate sort strip) (sortRawRecordsBudget decorate sort strip) := by
  have hkey := computableInO_radixKeyRecord.computableInDegree .self .self le_rfl
  obtain ⟨decorate, hdecorate⟩ := computableInO_mapRecords hkey.computableInPolyTime
  obtain ⟨sort, hsort⟩ := computableInO_frontierRadixSort encBits
  obtain ⟨strip, hstrip⟩ := computableInO_mapRecords (ComputableInPolyTime.snd encBits encBits)
  have hpack := (ComputableInO.fst encNat (encList encBits)).prod
    (hdecorate.comp' (ComputableInO.snd encNat (encList encBits)))
  have h := hstrip.comp' (hsort.comp' hpack)
  exact ⟨decorate, sort, strip, h⟩

end PCP.BGHSV05
