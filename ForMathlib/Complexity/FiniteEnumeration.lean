import ForMathlib.Combinatorics.FiniteEnumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Polynomial-time enumeration at fixed depth

Each level scans a computed list of choices. For fixed depth, the
Frontier list compiler composes the state update and the bit writer.
-/

namespace ForMathlib

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem enumerateAfterSteps_computableInPolyTime {X S A : Type}
    {input : X ↪ List Bool} {encS : S ↪ List Bool} {encA : A ↪ List Bool}
    {choices : X → List A} {step : X → S → A → S} {emit : X → S → List Bool}
    (hchoices : ComputableInPolyTime choices input (encList encA))
    (hstep : ComputableInPolyTime (fun p : (X × S) × A => step p.1.1 p.1.2 p.2)
      (encPair (encPair input encS) encA) encS)
    (hemit : ComputableInPolyTime (fun p : X × S => emit p.1 p.2) (encPair input encS) encBits)
    (depth : ℕ) :
    ComputableInPolyTime
      (fun p : X × S => enumerateAfterSteps (choices p.1) (step p.1) (emit p.1) depth p.2)
      (encPair input encS) encBits := by
  induction depth with
  | zero => exact hemit
  | succ d ih =>
    let f (p : X × S) (a : A) :=
      enumerateAfterSteps (choices p.1) (step p.1) (emit p.1) d (step p.1 p.2 a)
    have hf : ComputableInPolyTime (fun p : (X × S) × A => f p.1 p.2)
        (encPair (encPair input encS) encA) encBits :=
      ih.comp (((fst (encPair input encS) encA).fst').prod hstep)
    exact flatMapToBitsWithInput (hchoices.comp (fst input encS)) hf

end ForMathlib
