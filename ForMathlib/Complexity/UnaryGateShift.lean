import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import Mathlib.Tactic.SplitIfs

/-!
# Offsetting the references of unary-encoded gates

A gate is three header bits followed by two terminated unary references.
The transducer adds an offset to both references and copies the header.
The polynomial-time certificate covers arbitrary input words.
-/

namespace ForMathlib.UnaryGateShift

/-- The transition of the five-state reference-shifting transducer on one input bit. Phases
`0, 1, 2` read the three header bits of a gate, phase `3` the first reference and phase `4` the
second. The bit is copied to the output, and `width` extra ones are emitted at the start of each
reference (after the third header bit and after the terminator of the first reference). -/
def gateShiftNext (width : ℕ) (state : ℕ × List Bool) (b : Bool) : ℕ × List Bool :=
  let phase := state.1
  let next := if phase = 0 then 1 else if phase = 1 then 2 else
    if phase = 2 then 3 else if phase = 3 then (if b then 3 else 4)
    else (if b then 4 else 0)
  let extra := if phase = 2 then List.replicate width true else
    if phase = 3 ∧ b = false then List.replicate width true else []
  (next, state.2 ++ [b] ++ extra)

/-- Shift every reference in an unframed gate stream. -/
def gateShiftWord (width : ℕ) (bits : List Bool) : List Bool :=
  (bits.foldl (gateShiftNext width) (0, [])).2

theorem gateShiftNext_bounds (width : ℕ) (state : ℕ × List Bool) (b : Bool) :
    (gateShiftNext width state b).1 ≤ 4 ∧
      (gateShiftNext width state b).2.length ≤ state.2.length + 1 + width := by
  cases b <;> dsimp only [gateShiftNext] <;>
    split_ifs <;> simp_all <;> omega

/-- Each input bit contributes at most one copied bit and `width` offset bits. -/
theorem gateShiftFold_length_le (width : ℕ) (bits : List Bool) (state : ℕ × List Bool) :
    (bits.foldl (gateShiftNext width) state).2.length ≤
      state.2.length + (width + 1) * bits.length := by
  induction bits generalizing state with
  | nil => simp
  | cons b bs ih =>
    have hstep := (gateShiftNext_bounds width state b).2
    have htail := ih (gateShiftNext width state b)
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
    omega

theorem gateShiftWord_length_le (width : ℕ) (bits : List Bool) :
    (gateShiftWord width bits).length ≤ (width + 1) * bits.length := by
  simpa only [gateShiftWord, List.length_nil, Nat.zero_add] using
    gateShiftFold_length_le width bits (0, [])

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem gateShiftWord_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => gateShiftWord p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let unary := Turing.MultiTapeTM.encUnary
  let state := Turing.MultiTapeTM.encPair unary encBits
  have hstate := fst (Turing.MultiTapeTM.encPair unary state) encBool
  have hb := snd (Turing.MultiTapeTM.encPair unary state) encBool
  have hphase := hstate.snd'.fst'
  have heq (n : ℕ) := decide_eq' hphase (const n)
  have hn := ComputableInPolyTime.ite' (heq 0) (const (encOut := unary) 1)
    (ComputableInPolyTime.ite' (heq 1) (const 2)
      (ComputableInPolyTime.ite' (heq 2) (const 3)
        (ComputableInPolyTime.ite' (heq 3) (ComputableInPolyTime.ite' hb (const 3) (const 4))
          (ComputableInPolyTime.ite' hb (const 4) (const 0)))))
  have hpad := ComputableInPolyTime.ite'
    (bool_or.comp ((heq 2).prod (bool_and' (heq 3) (bool_not.comp hb))))
    ((bitsReplicate true).comp hstate.fst') (const [])
  have hbit := ComputableInPolyTime.ite' hb (const (encOut := encBits) [true]) (const [false])
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × List Bool)) × Bool => gateShiftNext p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair unary state) encBool) state := by
    apply (hn.prod (bitsAppend (bitsAppend hstate.snd'.snd' hbit) hpad)).of_enc_eq
    rintro ⟨⟨w, phase, out⟩, b⟩
    cases b <;> simp [gateShiftNext, state, Turing.MultiTapeTM.encPair_apply, ← ite_or]
  have hw := fst unary encBits
  have hs := bitsToList.comp (snd unary encBits)
  have hg := unary_add' hw (const 9)
  have hfold := foldlWith_of_bounded_growth hw hs (const (encOut := state) (0, []))
    (step := gateShiftNext) hstep hg.polyBounded (by
      intro a s b _
      have hbnd := gateShiftNext_bounds a.1 s b
      simp only [state, unary, Turing.MultiTapeTM.length_encPair, encBits_apply,
        Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
      omega)
  exact (snd unary encBits).comp hfold

theorem gateShiftFold_ones (width phase n : ℕ) (hphase : phase = 3 ∨ phase = 4)
    (out : List Bool) :
    (List.replicate n true).foldl (gateShiftNext width) (phase, out) =
      (phase, out ++ List.replicate n true) := by
  rcases hphase with rfl | rfl <;>
    induction n generalizing out <;>
      simp [List.replicate_succ, gateShiftNext, *, List.append_assoc]

/-- Shift both terminated unary references while preserving the three gate header bits. -/
theorem gateShiftFold_gate (width : ℕ) (b0 b1 b2 : Bool) (x y : ℕ) (out : List Bool) :
    ([b0, b1, b2] ++ (List.replicate x true ++ [false]) ++
      (List.replicate y true ++ [false])).foldl (gateShiftNext width) (0, out) =
      (0, out ++ ([b0, b1, b2] ++ (List.replicate (width + x) true ++ [false]) ++
        (List.replicate (width + y) true ++ [false]))) := by
  have hhead : [b0, b1, b2].foldl (gateShiftNext width) (0, out) =
      (3, out ++ [b0, b1, b2] ++ List.replicate width true) := by
    simp [gateShiftNext, List.append_assoc]
  have hsep (acc : List Bool) : gateShiftNext width (3, acc) false =
      (4, acc ++ [false] ++ List.replicate width true) := by simp [gateShiftNext]
  have hend (acc : List Bool) : gateShiftNext width (4, acc) false =
      (0, acc ++ [false]) := by simp [gateShiftNext]
  simp only [List.foldl_append, hhead, List.foldl_cons, List.foldl_nil]
  rw [gateShiftFold_ones width 3 _ (Or.inl rfl), hsep,
    gateShiftFold_ones width 4 _ (Or.inr rfl), hend]
  simp only [List.replicate_add, List.append_assoc]

end ForMathlib.UnaryGateShift
