import PCP.HarshaSudan.BinaryField.FrontierCounter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace PCP.HarshaSudan

/-- Enumerate a fixed-width word in the same order as the selected point digits. -/
def frontierPointWord (width index : ℕ) : List Bool :=
  (frontierCandidateNextWord^[index]) (List.replicate width false)

open Cslib.BitString in
theorem frontierPointWord_eq_lowBits (width index : ℕ) :
    frontierPointWord width index = (lowBits width index).reverse := by
  induction index with
  | zero =>
    have hz := lowBits_lsbValue (List.replicate width false)
    simp only [List.length_replicate, lsbValue_replicate_false] at hz
    simp [frontierPointWord, hz]
  | succ index ih =>
    rw [frontierPointWord, Function.iterate_succ_apply']
    change frontierCandidateNextWord (frontierPointWord width index) = _
    rw [ih]
    have hv : binaryValue (lowBits width index).reverse = index % 2 ^ width := by
      rw [← lsbValue_eq_binaryValue_reverse, ← lowBits_mod_two_pow]
      exact lsbValue_lowBits (Nat.mod_lt _ (by positivity))
    simp only [frontierCandidateNextWord, List.length_reverse, length_lowBits, hv]
    rw [← lowBits_mod_two_pow width (index % 2 ^ width + 1),
      Nat.mod_add_mod, lowBits_mod_two_pow]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPointWord_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {width index : α → ℕ} (hw : ComputableInPolyTime width enc encUnary)
    (hi : ComputableInPolyTime index enc encUnary) :
    ComputableInPolyTime (fun a => frontierPointWord (width a) (index a)) enc encBits :=
  (bitsReverse.comp (bitsLow hw (unary_to_binary.comp hi))).of_enc_eq
    (fun a => congrArg (fun w => encBits w) (frontierPointWord_eq_lowBits (width a) (index a)))

/-- The coordinates of a ranked point, using the capped field cardinality as the radix. -/
def frontierPointVector (width radix rank dimension : ℕ) : List Bool :=
  (List.range dimension).flatMap fun i => frontierPointWord width (rank / radix ^ i % radix)

@[simp] theorem frontierPointWord_length (width index : ℕ) :
    (frontierPointWord width index).length = width := by
  induction index with
  | zero => simp [frontierPointWord]
  | succ index ih =>
    rw [frontierPointWord, Function.iterate_succ_apply', frontierCandidateNextWord_length]
    exact ih

@[simp] theorem frontierPointVector_length (width radix rank dimension : ℕ) :
    (frontierPointVector width radix rank dimension).length = dimension * width := by
  simp [frontierPointVector, List.length_flatMap, List.map_const']

theorem frontierPointVector_coordinate (width radix rank dimension i : ℕ) (hi : i < dimension) :
    ((frontierPointVector width radix rank dimension).drop (i * width)).take width =
      frontierPointWord width (rank / radix ^ i % radix) := by
  induction dimension with
  | zero => omega
  | succ d ih =>
    have happ : frontierPointVector width radix rank (d + 1) =
        frontierPointVector width radix rank d ++
          frontierPointWord width (rank / radix ^ d % radix) := by
      simp [frontierPointVector, List.range_succ]
    rw [happ]
    by_cases h : i < d
    · have hm := Nat.mul_le_mul_right width (Nat.succ_le_of_lt h)
      rw [List.drop_append_of_le_length (by simpa using Nat.mul_le_mul_right width h.le),
        List.take_append_of_le_length (by
          simp only [List.length_drop, frontierPointVector_length]
          rw [Nat.succ_mul] at hm
          omega)]
      exact ih h
    · have heq : i = d := by omega
      subst d
      rw [← frontierPointVector_length width radix rank i, List.drop_append_length]
      simp

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPointVector_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {width radix rank dimension : α → ℕ}
    (hw : ComputableInPolyTime width enc encUnary) (hq : ComputableInPolyTime radix enc encUnary)
    (hr : ComputableInPolyTime rank enc encUnary) (hd : ComputableInPolyTime dimension enc encUnary) :
    ComputableInPolyTime (fun a => frontierPointVector (width a) (radix a) (rank a) (dimension a))
      enc encBits := by
  have ha := fst enc encUnary
  have hi := snd enc encUnary
  have hbase := unary_to_binary.comp (hq.comp ha)
  have hsize := hr.comp ha
  have hquot := binary_div' (unary_to_binary.comp hsize) (binary_pow' hbase hi)
  have hindex : ComputableInPolyTime (fun p : α × ℕ => rank p.1 / radix p.1 ^ p.2 % radix p.1)
      (encPair enc encUnary) encUnary :=
    (binary_min_unary' hsize (binary_mod' hquot hbase)).of_enc_eq fun _ => by
      simp [Function.comp_def, min_eq_right ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))]
  exact flatMapToBitsWithInput (range.comp hd) (frontierPointWord_computableInPolyTime (hw.comp ha) hindex)

end PCP.HarshaSudan
