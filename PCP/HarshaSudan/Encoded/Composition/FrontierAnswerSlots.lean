import PCP.HarshaSudan.VerifierSizes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Fixed-width answer slots for the Frontier compression verifier. -/

namespace PCP.HarshaSudan

open AroraSudan

/-- The width of one encoded prover answer, `composedAnswerBitBudget` with `⌈log₂ (max 2 q)⌉`
bits per coefficient. -/
def primeAnswerWidthValue (q d D : ℕ) : ℕ :=
  composedAnswerBitBudget (Nat.clog 2 (max 2 q)) d D

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeAnswerWidthValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q d D : α → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hd : ComputableInPolyTime d enc Turing.MultiTapeTM.encUnary)
    (hD : ComputableInPolyTime D enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun x => primeAnswerWidthValue (q x) (d x) (D x))
      enc Turing.MultiTapeTM.encUnary := by
  have hf := binary_clog_two.comp (unary_to_binary.comp (unary_max' (const 2) hq))
  have hcoef := unary_max' (const 1)
    (unary_max' ((unary_pow 2).comp (unary_add' hd (const 1))) (unary_add' hD (const 1)))
  exact unary_add' (const 2) (unary_mul' hcoef hf)

/-- The `i`-th fixed-width block of the concatenated answer word. -/
def primeAnswerAt (q d D : ℕ) (answers : List Bool) (i : ℕ) : List Bool :=
  let width := primeAnswerWidthValue q d D
  (answers.drop (i*width)).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeAnswerAt_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q d D i : α → ℕ} {answers : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hd : ComputableInPolyTime d enc Turing.MultiTapeTM.encUnary)
    (hD : ComputableInPolyTime D enc Turing.MultiTapeTM.encUnary)
    (hi : ComputableInPolyTime i enc Turing.MultiTapeTM.encUnary)
    (ha : ComputableInPolyTime answers enc encBits) :
    ComputableInPolyTime (fun x => primeAnswerAt (q x) (d x) (D x) (answers x) (i x)) enc encBits := by
  have hw := primeAnswerWidthValue_computableInPolyTime hq hd hD
  exact bitsTakeWithInput (bitsDropWithInput ha (unary_mul' hi hw)) hw

end PCP.HarshaSudan
