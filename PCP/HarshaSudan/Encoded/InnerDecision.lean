import PCP.HarshaSudan.Inner.ComposedVerifier
import UniqueGames.DKKMS.WirePairReader

/-!
# Encoded acceptance test of the composed verifier (Harsha–Sudan, Lemma 6)

The accept condition of the inner verifier (step 5 of §4 of Harsha–Sudan, *Small PCPs with low
query complexity*), as a polynomial-time program on Boolean words. The input pairs the
folding-correction bits with the answer bits read from the proof. The program is polynomial-time
in Frontier and computes the acceptance predicate of the composed verifier.
-/

namespace PCP.HarshaSudan
section
namespace EncodedInnerDecision

open UniqueGames.DKKMS

/-- The XOR of the `i`-th correction and answer bits. Missing bits default to false. -/
def correctedBit (z : List Bool) (i : ℕ) : Bool :=
  Bool.xor ((wirePairPrefix z).getD i false) ((wirePairSuffix z).getD i false)

/-- The inner verifier's accept condition on the `p + 7` corrected bits. -/
def program (p : ℕ) (z : List Bool) : List Bool :=
  let shared := Bool.xor (correctedBit z p)
    (((List.finRange p).map Fin.val).foldr (fun i acc => Bool.xor (correctedBit z i) acc) false)
  let first := Bool.xor (correctedBit z (p+1) && correctedBit z (p+2)) (correctedBit z (p+5))
  let second := Bool.xor (correctedBit z (p+3) && correctedBit z (p+4)) (correctedBit z (p+6))
  [!Bool.xor shared first && !Bool.xor shared second]
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem program_computableInPolyTime (p : ℕ) :
    ComputableInPolyTime (program p) encBits encBits := by
  have hxor {f g : List Bool → Bool} (hf : ComputableInPolyTime f encBits encBool)
      (hg : ComputableInPolyTime g encBits encBool) :
      ComputableInPolyTime (fun w => Bool.xor (f w) (g w)) encBits encBool :=
    bool_xor.comp (hf.prod hg)
  have hcorrected (i : ℕ) :
      ComputableInPolyTime (fun w => correctedBit w i) encBits encBool := by
    exact hxor (bitsGetDWithInput wirePairPrefix_computableInPolyTime (const i) false)
      (bitsGetDWithInput wirePairSuffix_computableInPolyTime (const i) false)
  have hparity (indices : List ℕ) : ComputableInPolyTime
      (fun w => indices.foldr (fun i acc => Bool.xor (correctedBit w i) acc) false)
      encBits encBool := by
    induction indices with
    | nil => exact const false
    | cons i rest ih => exact hxor (hcorrected i) ih
  have hs := hxor (hcorrected p) (hparity ((List.finRange p).map Fin.val))
  have hf := hxor (bool_and' (hcorrected (p+1)) (hcorrected (p+2))) (hcorrected (p+5))
  have ht := hxor (bool_and' (hcorrected (p+3)) (hcorrected (p+4))) (hcorrected (p+6))
  have hflag : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (ComputableInPolyTime.id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  have h := hflag.comp (bool_and' (bool_not.comp (hxor hs hf)) (bool_not.comp (hxor hs ht)))
  apply h.of_enc_eq
  intro w
  rfl

theorem program_eq_true_iff (p : ℕ) (z : List Bool) :
    program p z = [true] ↔
      innerAcceptCond (Sum.elim (fun i : Fin p => correctedBit z i.val)
        (fun k : Fin 7 => correctedBit z (p + k.val))) := by
  have heq (a b : Bool) : (!Bool.xor a b) = true ↔ a = b := by
    cases a <;> cases b <;> decide
  simp only [program, List.cons.injEq, Bool.and_eq_true, heq, innerAcceptCond,
    xorProd, List.foldr_map, Sum.elim_inl, Sum.elim_inr, and_true]
  rfl

/-- The program decides local acceptance on a random tape with its folding corrections and answers,
when its folding corrections are the verifier's `queryFlip`s and its answer bits are `answers`. -/
theorem program_composedVerifier_iff
    {p r a : ℕ} {Stmt Question : Type*} [Fintype Question]
    (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r + innerBits p a))
    (answers : Fin (p + 7) → Fin (2 ^ 1)) :
    program p (wirePair
      (List.ofFn (fun j : Fin (p + 7) => queryFlip V φ R (finSumFinEquiv.symm j)))
      (List.ofFn (fun j : Fin (p + 7) => finTwoEquiv (answers j)))) = [true] ↔
      (composedVerifier V).acceptLocal φ R answers := by
  have hread {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
      (List.ofFn b).getD i.val false = b i := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [program_eq_true_iff]
  have hdecode :
      Sum.elim
        (fun i : Fin p => correctedBit (wirePair
          (List.ofFn (fun j : Fin (p + 7) => queryFlip V φ R (finSumFinEquiv.symm j)))
          (List.ofFn (fun j : Fin (p + 7) => finTwoEquiv (answers j)))) i.val)
        (fun k : Fin 7 => correctedBit (wirePair
          (List.ofFn (fun j : Fin (p + 7) => queryFlip V φ R (finSumFinEquiv.symm j)))
          (List.ofFn (fun j : Fin (p + 7) => finTwoEquiv (answers j)))) (p + k.val)) =
        (fun s => Bool.xor (queryFlip V φ R s)
          (finTwoEquiv (answers (finSumFinEquiv s)))) := by
    funext s
    cases s with
    | inl i =>
      change correctedBit _ ((finSumFinEquiv (Sum.inl i) : Fin (p + 7))).val = _
      simp only [correctedBit, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      rw [hread _ ((finSumFinEquiv (Sum.inl i) : Fin (p + 7))), hread _ ((finSumFinEquiv (Sum.inl i) : Fin (p + 7)))]
      simp
    | inr k =>
      change correctedBit _ ((finSumFinEquiv (Sum.inr k) : Fin (p + 7))).val = _
      simp only [correctedBit, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      rw [hread _ ((finSumFinEquiv (Sum.inr k) : Fin (p + 7))), hread _ ((finSumFinEquiv (Sum.inr k) : Fin (p + 7)))]
      simp
  rw [hdecode]
  rfl

end EncodedInnerDecision
end
end PCP.HarshaSudan
