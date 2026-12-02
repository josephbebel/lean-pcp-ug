import PCP.HarshaSudan.Encoded.VerifierSource.AQuery
import PCP.HarshaSudan.Encoded.InnerDecision

/-!
# Folding corrections and the local acceptance test

Each of the ten queries of the composed verifier (three A queries and seven B queries) carries a
folding bit. `sourceHSCorrectionRowProgram` lists these ten bits in the order of
`finSumFinEquiv`, and `sourceHSDecisionProgram` pairs this row with the ten answer bits read from
the proof and runs the acceptance test of Harsha–Sudan's Lemma 6 (`EncodedInnerDecision.program`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open UniqueGames.DKKMS

/-- Evaluate the composed acceptance test using the Frontier folding bits. -/
def frontierHSDecision (C scale u : ℕ) (source tape answers : List Bool) : Bool :=
  let bit (i : Fin 10) := Bool.xor (frontierHSQuery C scale u (finSumFinEquiv.symm i) source tape).2
    (answers.getD i.val false)
  let shared := Bool.xor (bit 3) (Bool.xor (bit 0) (Bool.xor (bit 1) (bit 2)))
  let first := Bool.xor (bit 4 && bit 5) (bit 8)
  let second := Bool.xor (bit 6 && bit 7) (bit 9)
  !(Bool.xor shared first) && !(Bool.xor shared second)

attribute [local irreducible] frontierHSQuery

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSDecision_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool × List Bool =>
      frontierHSDecision C scale u x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)) encBool := by
  let rest := Turing.MultiTapeTM.encPair encBits encBits
  have hs := fst encBits rest
  have ht := (snd encBits rest).fst'
  have ha := (snd encBits rest).snd'
  have bit (i : Fin 10) := bool_xor.comp
    ((((frontierHSQuery_computableInPolyTime C scale u (finSumFinEquiv.symm i)).comp
      (hs.prod ht)).snd').prod (bitsGetDWithInput ha (const i.val) false))
  have hshared := bool_xor.comp ((bit 3).prod
    (bool_xor.comp ((bit 0).prod (bool_xor.comp ((bit 1).prod (bit 2))))))
  have hfirst := bool_xor.comp ((bool_and' (bit 4) (bit 5)).prod (bit 8))
  have hsecond := bool_xor.comp ((bool_and' (bit 6) (bit 7)).prod (bit 9))
  unfold frontierHSDecision
  simpa only [Function.comp_def] using bool_and'
    (bool_not.comp (bool_xor.comp (hshared.prod hfirst)))
    (bool_not.comp (bool_xor.comp (hshared.prod hsecond)))

theorem frontierHSDecision_reflect (C scale u : ℕ) (source tape answers : List Bool) :
    frontierHSDecision C scale u source tape answers = true ↔
      innerAcceptCond (fun slot : Fin 3 ⊕ Fin 7 =>
        Bool.xor (frontierHSQuery C scale u slot source tape).2
          (answers.getD (finSumFinEquiv slot).val false)) := by
  let bit (i : Fin 10) := Bool.xor (frontierHSQuery C scale u (finSumFinEquiv.symm i) source tape).2
    (answers.getD i.val false)
  have hbit (slot : Fin 3 ⊕ Fin 7) :
      Bool.xor (frontierHSQuery C scale u slot source tape).2
        (answers.getD (finSumFinEquiv slot).val false) = bit (finSumFinEquiv slot) := by
    simp only [bit, Equiv.symm_apply_apply]
  simp only [innerAcceptCond, hbit, xorProd]
  let shared := Bool.xor (bit 3) (Bool.xor (bit 0) (Bool.xor (bit 1) (bit 2)))
  let first := Bool.xor (bit 4 && bit 5) (bit 8)
  let second := Bool.xor (bit 6 && bit 7) (bit 9)
  have htest (a b : Bool) : (!(Bool.xor a b)) = true ↔ a = b := by
    cases a <;> cases b <;> decide
  have hfold : (List.finRange 3).foldr
      (fun i acc => Bool.xor (bit ((finSumFinEquiv : Fin 3 ⊕ Fin 7 ≃ Fin 10) (Sum.inl i))) acc) false =
      Bool.xor (bit 0) (Bool.xor (bit 1) (bit 2)) := by
    change Bool.xor (bit 0) (Bool.xor (bit 1) (Bool.xor (bit 2) false)) = _
    rw [Bool.xor_false]
  rw [hfold]
  change (!(Bool.xor shared first) && !(Bool.xor shared second)) = true ↔
    shared = first ∧ shared = second
  simp only [Bool.and_eq_true, htest]

attribute [local irreducible] sourceHSQuestionKeyProgram sourceHSOuterRandomRuler
  sourceHSAnswerWidthProgram composedARowProgram sourceHSPredicateRowProgram
  sourceHSBRowProgram EncodedInnerDecision.program

theorem sourceHSQueryProgram_correction_flag (C scale u : ℕ)
    (slot : Fin 3 ⊕ Fin 7) (z : List Bool) :
    wirePairSuffix (sourceHSQueryProgram C scale u slot z) =
      [(wirePairSuffix (sourceHSQueryProgram C scale u slot z)).headD false] := by
  cases slot with
  | inl i =>
    simp only [sourceHSQueryProgram, sourceHSAQueryProgram, composedSourceAQueryProgram,
      frontierComposedAQuery, wirePairSuffix_wirePair, List.headD_cons]
  | inr k =>
    simp only [sourceHSQueryProgram, sourceHSBFoldBitProgram, composedSourceBFoldProgram,
      wirePairSuffix_wirePair, List.headD_cons]


attribute [local irreducible] sourceHSQueryProgram

/-- The ten folding bits of the queries on input `pair source tape`: the three A bits followed by
the seven B bits, in the order of `finSumFinEquiv`. -/
noncomputable def sourceHSCorrectionRowProgram (C scale u : ℕ)
    (z : List Bool) : List Bool :=
  ((List.finRange 10).map (fun j =>
    (finSumFinEquiv : Fin 3 ⊕ Fin 7 ≃ Fin 10).symm j)).flatMap
    fun slot => wirePairSuffix (sourceHSQueryProgram C scale u slot z)

theorem sourceHSCorrectionRowProgram_reflect (C scale u : ℕ) (z : List Bool) :
    sourceHSCorrectionRowProgram C scale u z =
      List.ofFn (fun j : Fin 10 =>
        (wirePairSuffix (sourceHSQueryProgram C scale u (finSumFinEquiv.symm j) z)).headD false) := by
  simp only [sourceHSCorrectionRowProgram, List.flatMap_map]
  conv_lhs =>
    arg 1
    intro j
    rw [sourceHSQueryProgram_correction_flag]
  have hflat {α β : Type} (xs : List α) (f : α → β) :
      xs.flatMap (fun x => [f x]) = xs.map f := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hflat, ← List.ofFn_eq_map]

attribute [local irreducible] sourceHSCorrectionRowProgram

/-- The local acceptance test on `pair (pair source tape) answers`, where `answers` are the ten
bits read from the proof: `EncodedInnerDecision.program 3` applied to the folding bits
`sourceHSCorrectionRowProgram` and the answers. -/
noncomputable def sourceHSDecisionProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  EncodedInnerDecision.program 3 (wirePair
    (sourceHSCorrectionRowProgram C scale u (wirePairPrefix z))
    (wirePairSuffix z))

end BinaryPolynomial
end
end PCP.HarshaSudan
