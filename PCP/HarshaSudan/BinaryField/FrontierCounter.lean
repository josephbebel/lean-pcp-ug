import ForMathlib.Complexity.BigEndianCounter
import PCP.HarshaSudan.BinaryField.ModulusSelector
import CslibFrontier.Foundations.Data.BitString.Counter

/-! Fixed-width binary candidate enumeration for the Frontier modulus search. -/

namespace PCP.HarshaSudan

export ForMathlib (frontierCandidateNextWord frontierCandidateNextWord_length
  frontierCandidateNextWord_computableInPolyTime)

theorem primitiveModulusCandidate_lowBits (e : ℕ) (i : Fin (2 ^ e)) :
    (Cslib.BitString.lowBits e i.val).reverse = List.ofFn ((boolFunIndex e).symm i) := by
  let word := List.ofFn ((boolFunIndex e).symm i)
  have hv : Cslib.BitString.binaryValue word = i.val := by
    rw [← boolFunIndex_val_eq_binaryValue, Equiv.apply_symm_apply]
  have h := Cslib.BitString.lowBits_lsbValue word.reverse
  simp only [Cslib.BitString.lsbValue_eq_binaryValue_reverse, List.reverse_reverse,
    List.length_reverse, show word.length = e from List.length_ofFn, hv] at h
  exact (congrArg List.reverse h).trans (List.reverse_reverse _)

theorem frontierCandidateNextWord_index (e : ℕ) (i j : Fin (2 ^ e))
    (hij : j.val = i.val + 1) :
    frontierCandidateNextWord (List.ofFn ((boolFunIndex e).symm i)) =
      List.ofFn ((boolFunIndex e).symm j) := by
  simp only [frontierCandidateNextWord, List.length_ofFn, ← boolFunIndex_val_eq_binaryValue,
    Equiv.apply_symm_apply, ← hij]
  exact primitiveModulusCandidate_lowBits e j

theorem frontierCandidate_zero (e : ℕ) :
    List.replicate e false =
      List.ofFn ((boolFunIndex e).symm ⟨0, pow_pos (by decide) e⟩) := by
  rw [← primitiveModulusCandidate_lowBits]
  have h := Cslib.BitString.lowBits_lsbValue (List.replicate e false)
  simp only [List.length_replicate, Cslib.BitString.lsbValue_replicate_false] at h
  rw [h, List.reverse_replicate]

/-- Instantiate the counter scan on the binary coefficient words used by the field searches. -/
theorem frontierCandidateScan_eq_find?_take (e : ℕ) (test : List Bool → Bool)
    (i : ℕ) (hi : i ≤ 2 ^ e) :
    (ForMathlib.frontierWordScanStep test)^[i] (false, List.replicate e false) =
      (((primitiveModulusWords e).take i).find? (fun bits => test (List.ofFn bits))).elim
        (false, (Cslib.BitString.lowBits e i).reverse) (fun bits => (true, List.ofFn bits)) := by
  refine ForMathlib.iterate_frontierWordScan_eq_find?_take e (primitiveModulusWords e)
    List.ofFn test ?_ i (by rwa [primitiveModulusWords_length])
  intro j hj
  have hj' : j < 2 ^ e := by rwa [primitiveModulusWords_length] at hj
  simpa only [primitiveModulusWords, List.getElem_map, List.getElem_finRange, Fin.cast_mk] using
    (primitiveModulusCandidate_lowBits e ⟨j, hj'⟩).symm

end PCP.HarshaSudan
