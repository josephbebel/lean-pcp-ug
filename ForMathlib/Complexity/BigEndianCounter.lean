import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import ForMathlib.Combinatorics.FirstMatchScan

/-!
# Fixed-width big-endian binary counters

The next word keeps the input width and advances the numeric value
modulo the number of words of that width.
-/

namespace ForMathlib

/-- Increment a fixed-width big-endian candidate word. -/
def frontierCandidateNextWord (word : List Bool) : List Bool :=
  (Cslib.BitString.lowBits word.length (Cslib.BitString.binaryValue word + 1)).reverse

@[simp] theorem frontierCandidateNextWord_length (word : List Bool) :
    (frontierCandidateNextWord word).length = word.length := by
  simp [frontierCandidateNextWord, Cslib.BitString.lowBits]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCandidateNextWord_computableInPolyTime :
    ComputableInPolyTime frontierCandidateNextWord encBits encBits := by
  exact bitsReverse.comp (bitsLow length_bits (binary_add' bitsBinaryValue (const 1)))

/-- Advancing the fixed-width representation of a natural number gives the representation of
its successor, including at the wraparound. -/
theorem frontierCandidateNextWord_lowBits_succ (width i : ℕ) :
    frontierCandidateNextWord (Cslib.BitString.lowBits width i).reverse =
      (Cslib.BitString.lowBits width (i + 1)).reverse := by
  have hvalue : Cslib.BitString.binaryValue (Cslib.BitString.lowBits width i).reverse =
      i % 2 ^ width := by
    rw [← Cslib.BitString.lsbValue_eq_binaryValue_reverse, ← Cslib.BitString.lowBits_mod_two_pow,
      Cslib.BitString.lsbValue_lowBits (Nat.mod_lt _ (Nat.two_pow_pos _))]
  unfold frontierCandidateNextWord
  simp only [List.length_reverse, Cslib.BitString.length_lowBits, hvalue]
  rw [← Cslib.BitString.lowBits_mod_two_pow width (i % 2 ^ width + 1),
    Nat.mod_add_mod, Cslib.BitString.lowBits_mod_two_pow]

/-- Retain a found word, or test and advance the current word. -/
def frontierWordScanStep (test : List Bool → Bool) (state : Bool × List Bool) :
    Bool × List Bool :=
  let found := state.1 || test state.2
  (found, if found then state.2 else frontierCandidateNextWord state.2)

/-- Search an enumeration indexed by the fixed-width counter. On a miss, the word holds
the next index modulo the number of words of that width. -/
theorem iterate_frontierWordScan_eq_find?_take {α : Type*}
    (width : ℕ) (candidates : List α) (encode : α → List Bool) (test : List Bool → Bool)
    (hencode : ∀ j (hj : j < candidates.length),
      encode candidates[j] = (Cslib.BitString.lowBits width j).reverse)
    (i : ℕ) (hi : i ≤ candidates.length) :
    (frontierWordScanStep test)^[i] (false, List.replicate width false) =
      ((candidates.take i).find? (test ∘ encode)).elim
        (false, (Cslib.BitString.lowBits width i).reverse) (fun a => (true, encode a)) := by
  let scan (j : ℕ) := (frontierWordScanStep test)^[j] (false, List.replicate width false)
  let pending (j : ℕ) := (false, (Cslib.BitString.lowBits width j).reverse)
  let found (a : α) := (true, encode a)
  have scan_succ (j : ℕ) : scan (j + 1) = frontierWordScanStep test (scan j) :=
    Function.iterate_succ_apply' _ _ _
  refine firstMatchScan_eq_find?_take candidates (test ∘ encode) scan pending found ?_ ?_ ?_ i hi
  · have hzero := Cslib.BitString.lowBits_lsbValue (List.replicate width false)
    simp only [List.length_replicate, Cslib.BitString.lsbValue_replicate_false] at hzero
    simp [scan, pending, hzero]
  · intro j _ a hprev
    rw [scan_succ, hprev]
    simp [frontierWordScanStep, found]
  · intro j hj hprev
    rw [scan_succ, hprev]
    simp only [frontierWordScanStep, pending, found, Bool.false_or,
      Function.comp_apply, hencode j hj, frontierCandidateNextWord_lowBits_succ]
    cases test (Cslib.BitString.lowBits width j).reverse <;> rfl

end ForMathlib
