import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import PCP.HarshaSudan.BinaryField.Irreducibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

namespace PCP.HarshaSudan.BinaryPolynomial

open Polynomial

theorem hasProperMonicDivisor_word_iff (lower : List Bool) :
    hasProperMonicDivisor lower.length (List.get lower) = true ↔
      ∃ d, 0 < d ∧ d < lower.length ∧
        ∃ word : List Bool,
          word.length = d ∧
            isZero (remainder word (lower ++ [true])) = true := by
  have htarget : primitiveModulusWord lower.length (List.get lower) =
      lower ++ [true] := by
    simp [primitiveModulusWord, List.ofFn_get]
  rw [hasProperMonicDivisor_eq_true_iff]
  constructor
  · rintro ⟨d, hdpos, hdlt, bits, _, htest⟩
    exact ⟨d, hdpos, hdlt, List.ofFn bits, by simp,
      by simpa [htarget] using htest⟩
  · rintro ⟨d, hdpos, hdlt, word, hlength, htest⟩
    subst d
    refine ⟨word.length, hdpos, hdlt, List.get word,
      mem_primitiveModulusWords word.length (List.get word), ?_⟩
    simpa [htarget, List.ofFn_get] using htest

open Cslib.AffineDisperser.Li in
/-- Look for a monic divisor of the specified positive degree. -/
def frontierHasMonicDivisor (lower : List Bool) (cap degree : ℕ) : Bool :=
  (List.range (min cap (2 ^ degree))).any fun i =>
    (polyMod (lower ++ [true]) (Cslib.BitString.lowBits degree i ++ [true])).isEmpty

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHasMonicDivisor_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ => frontierHasMonicDivisor p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary)) encBool := by
  let params := Turing.MultiTapeTM.encPair encUnary encUnary
  let input := Turing.MultiTapeTM.encPair encBits params
  have hp := snd encBits params
  have hn := binary_min_unary' hp.fst' (binary_pow' (const 2) hp.snd')
  have hx := fst input encUnary
  have hi := unary_to_binary.comp (snd input encUnary)
  have hd := bitsLow hx.snd'.snd' hi
  have hrem := frontierPolyMod_computableInPolyTime.comp
    ((bitsAppend hx.fst' (const [true])).prod (bitsAppend hd (const [true])))
  exact anyWithInput (test := fun (p : List Bool × ℕ × ℕ) i =>
    (Cslib.AffineDisperser.Li.polyMod (p.1 ++ [true])
      (Cslib.BitString.lowBits p.2.2 i ++ [true])).isEmpty)
    (range.comp hn) (bitsIsEmpty.comp hrem)

/-- Test a monic word for proper positive-degree divisors within the candidate cap. -/
def frontierIrreducible (lower : List Bool) (cap : ℕ) : Bool :=
  !lower.isEmpty && !((List.range (lower.length - 1)).any fun d =>
    frontierHasMonicDivisor lower cap (d + 1))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierIrreducible_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierIrreducible p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encBool := by
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  have hx := fst input encUnary
  have hd := unary_add' (snd input encUnary) (const 1)
  have hn := unary_sub' (length_bits.comp (fst encBits encUnary)) (const 1)
  have htest := frontierHasMonicDivisor_computableInPolyTime.comp
    (hx.fst'.prod (hx.snd'.prod hd))
  have h := anyWithInput (test := fun (p : List Bool × ℕ) d => frontierHasMonicDivisor p.1 p.2 (d + 1))
    (range.comp hn) htest
  exact bool_and' (bool_not.comp (bitsIsEmpty.comp (fst encBits encUnary))) (bool_not.comp h)

open Cslib Cslib.AffineDisperser.Li in
theorem frontierIrreducible_reflect (lower : List Bool) (cap : ℕ)
    (hcap : 2 ^ lower.length ≤ cap) :
    frontierIrreducible lower cap = irreducibleWord lower.length (List.get lower) := by
  have hm (w : List Bool) : polyOfBits (w ++ [true]) = modulus w := by
    rw [frontierPolyOfBits_eq_decode, decode_append]
    simp [modulus, decode, bit, add_comm]
  have htest (w : List Bool) :
      (polyMod (lower ++ [true]) (w ++ [true])).isEmpty = true ↔
        isZero (remainder w (lower ++ [true])) = true := by
    rw [List.isEmpty_iff, ← polyOfBits_polyMod_dvd_iff, hm, hm, isZero_eq_true_iff,
      decode_remainder, ← hm lower, frontierPolyOfBits_eq_decode,
      Polynomial.modByMonic_eq_zero_iff_dvd (modulus_monic w)]
  have hscan :
      ((List.range (lower.length - 1)).any fun d =>
        frontierHasMonicDivisor lower cap (d + 1)) =
        hasProperMonicDivisor lower.length (List.get lower) := by
    apply Bool.eq_iff_iff.mpr
    rw [hasProperMonicDivisor_word_iff, List.any_eq_true]
    simp only [List.mem_range, frontierHasMonicDivisor, List.any_eq_true]
    constructor
    · rintro ⟨d, hd, i, _, hi⟩
      exact ⟨d + 1, by omega, by omega, Cslib.BitString.lowBits (d + 1) i,
        by simp [Cslib.BitString.lowBits], (htest _).mp hi⟩
    · rintro ⟨d, hd, hdl, w, hw, ht⟩
      have hdc : 2 ^ d ≤ cap :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hdl.le).trans hcap
      have he : d - 1 + 1 = d := by omega
      refine ⟨d - 1, by omega, Cslib.BitString.lsbValue w, ?_, ?_⟩
      · rw [he, min_eq_right hdc, ← hw]
        rw [← Turing.MultiTapeTM.ofBits_eq_lsbValue]
        exact Turing.MultiTapeTM.ofBits_lt_two_pow w
      · rw [he, ← hw, Cslib.BitString.lowBits_lsbValue]
        exact (htest w).mpr ht
  rw [frontierIrreducible, hscan]
  cases lower <;> rfl

end PCP.HarshaSudan.BinaryPolynomial
