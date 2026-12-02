import Hardness.Feige.Theorem211.Codec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Polynomial-time readers for the 3CNF-B input codec

An input word is read as a list of unary run lengths (`Hardness.Feige.runs`), and
`Hardness.Feige.decodeB` reads a 3CNF-B formula from six runs per clause. This file shows that
the fields `runs` and `decodeB` read are computable in polynomial time: the `i`-th run (with an
unterminated final run counted, and `0` beyond the end of the word), the number of runs, and the
number of clauses of the decoded formula.
-/

namespace Hardness.Feige.BaseEncoder

/-- On a nonempty word, `runs` reads the initial run of `true`s and continues after the `false`
that ends it (or after the end of the word, if no `false` follows). -/
theorem runs_scan_step (w : List Bool) (hne : w ≠ []) :
    Feige.runs w = (w.takeWhile id).length ::
      Feige.runs (w.drop ((w.takeWhile id).length + 1)) := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases b with
    | false => simp [Feige.runs, List.takeWhile]
    | true =>
      cases w with
      | nil => simp [Feige.runs, List.takeWhile]
      | cons c w =>
        rw [Feige.runs, ih (by simp)]
        simp [List.takeWhile, Nat.add_assoc]

/-- The word with its first run and the separator after it removed; `runTail [] = []`. -/
def runTail (w : List Bool) : List Bool :=
  w.drop ((w.takeWhile id).length + 1)

theorem runs_runTail (w : List Bool) : runs (runTail w) = (runs w).drop 1 := by
  by_cases h : w = []
  · simp [h, runTail, runs]
  · rw [runs_scan_step w h]
    simp [runTail]

theorem runs_runTail_iterate (w : List Bool) (i : ℕ) :
    runs (runTail^[i] w) = (runs w).drop i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', runs_runTail, ih, List.drop_drop]

theorem runs_head (w : List Bool) :
    (runs w).getD 0 0 = (w.takeWhile id).length := by
  by_cases h : w = []
  · simp [h, runs]
  · rw [runs_scan_step w h]
    rfl

theorem runs_getD (w : List Bool) (i : ℕ) :
    (runs w).getD i 0 = ((runTail^[i] w).takeWhile id).length := by
  have h := runs_head (runTail^[i] w)
  rw [runs_runTail_iterate] at h
  simpa using h

theorem runs_eq_nil (w : List Bool) : runs w = [] ↔ w = [] := by
  constructor
  · intro h
    by_contra hne
    rw [runs_scan_step w hne] at h
    contradiction
  · rintro rfl
    rfl

theorem runs_length_le (w : List Bool) : (runs w).length ≤ w.length := by
  induction w with
  | nil => simp [runs]
  | cons b w ih =>
    cases b with
    | false => simpa [runs] using Nat.succ_le_succ ih
    | true =>
      cases h : runs w with
      | nil => simp [runs, h]
      | cons n ns =>
        simp [runs, h] at ih ⊢
        omega

theorem runTail_iterate_ne_nil (w : List Bool) (i : ℕ) :
    runTail^[i] w ≠ [] ↔ i < (runs w).length := by
  change (¬ runTail^[i] w = []) ↔ _
  rw [← runs_eq_nil, runs_runTail_iterate]
  simp

section Frontier

open Turing.MultiTapeTM

theorem leadingRun_computableInPolyTime :
    ComputableInPolyTime (fun w : List Bool => (w.takeWhile id).length) encBits encUnary := by
  have h := ComputableInPolyTime.findIdxWithInput (pred := fun _ b => !b)
    ComputableInPolyTime.bitsToList
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encBits encBool))
  exact h.of_enc_eq fun w => by simp [List.takeWhile_eq_take_findIdx_not, List.findIdx_le_length]

theorem runTail_computableInPolyTime : ComputableInPolyTime runTail encBits encBits :=
  ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_add' leadingRun_computableInPolyTime
      (ComputableInPolyTime.const 1))

theorem length_iterate_runTail_le (w : List Bool) (i : ℕ) :
    (runTail^[i] w).length ≤ w.length := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (by simp [runTail])

theorem runSuffix_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => runTail^[p.2] p.1)
      (encPair encBits encUnary) encBits := by
  have hw := ComputableInPolyTime.fst encBits encUnary
  exact ComputableInPolyTime.iterate (ComputableInPolyTime.snd encBits encUnary)
    hw runTail_computableInPolyTime hw.polyBounded_length
    (fun p i _ => length_iterate_runTail_le p.1 i)

theorem runField_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => (runs p.1).getD p.2 0)
      (encPair encBits encUnary) encUnary :=
  (leadingRun_computableInPolyTime.comp runSuffix_computableInPolyTime).of_enc_eq
    fun p => congrArg encUnary (runs_getD p.1 p.2)

theorem runCount_computableInPolyTime :
    ComputableInPolyTime (fun w : List Bool => (runs w).length) encBits encUnary := by
  let pred (w : List Bool) (i : ℕ) := (runTail^[i] w).isEmpty
  have hp : ComputableInPolyTime (fun p : List Bool × ℕ => pred p.1 p.2)
      (encPair encBits encUnary) encBool :=
    (ComputableInPolyTime.listIsEmpty' encBool).comp
      (ComputableInPolyTime.bitsToList.comp runSuffix_computableInPolyTime)
  have hlen := ComputableInPolyTime.unary_add' Decoder.unary.computableInPolyTime
    (ComputableInPolyTime.const 1)
  apply (ComputableInPolyTime.findIdxWithInput (pred := pred)
    (ComputableInPolyTime.range.comp hlen) hp).of_enc_eq
  intro w
  congr 1
  change (runs w).length = (List.range (w.length + 1)).findIdx (pred w)
  symm
  apply (List.findIdx_eq (by simpa using Nat.lt_succ_of_le (runs_length_le w))).mpr
  have hpred (i : ℕ) : pred w i = false ↔ i < (runs w).length := by
    unfold pred
    cases h : runTail^[i] w with
    | nil => simpa [h] using runTail_iterate_ne_nil w i
    | cons b rest => simpa [h] using runTail_iterate_ne_nil w i
  constructor
  · simpa using (show pred w (runs w).length = true by
      cases h : pred w (runs w).length with
      | false => exact (Nat.lt_irrefl _ ((hpred _).mp h)).elim
      | true => rfl)
  · intro i hi
    simpa using (hpred i).mpr hi

theorem sourceClauses_computableInPolyTime :
    ComputableInPolyTime (fun w => (decodeB w).numClauses) encBits encUnary :=
  (ComputableInPolyTime.unary_div_const 6).comp runCount_computableInPolyTime

/-- Decode the unary fields to Frontier's framed list encoding. -/
theorem runs_computableInPolyTime :
    ComputableInPolyTime runs encBits (encList encUnary) := by
  have h := ComputableInPolyTime.mapWithInput (f := fun w i => (runs w).getD i 0)
    (ComputableInPolyTime.range.comp runCount_computableInPolyTime) runField_computableInPolyTime
  apply h.of_enc_eq
  intro w
  congr 1
  change runs w = (List.range (runs w).length).map (fun i => (runs w).getD i 0)
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp [List.getD_eq_getElem?_getD, hi]

end Frontier

end Hardness.Feige.BaseEncoder
