import PCP.HarshaSudan.Encoded.MIP.CanonicalGrid
import PCP.HarshaSudan.Encoded.MIP.FrontierGridDigit
import UniqueGames.DKKMS.WirePairReader
import PCP.HarshaSudan.BinaryField.FrontierCounter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
# Polynomial-time coordinates of the canonical grid embedding

The `j`-th constraint of the MIP verifier is placed at the grid point
`node (canonicalGridTupleEmbedding …) j`, whose `i`-th coordinate is the field element of
coefficient rank `⌊j / N^i⌋ mod N`. `gridDigitProgram i` computes the coefficient word of this
coordinate from `N` and `j` in unary in polynomial time, and
`gridDigitProgram_canonicalGridTupleEmbedding` identifies its output with the coordinate of the grid
point.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

open UniqueGames.DKKMS in
/-- Unary division on a packet containing the divisor followed by the dividend. -/
def nativeUnaryDiv (z : List Bool) : List Bool :=
  List.replicate ((wirePairSuffix z).length / (wirePairPrefix z).length) true

open UniqueGames.DKKMS in
/-- Unary remainder on a packet containing the divisor followed by the dividend. -/
def nativeUnaryMod (z : List Bool) : List Bool :=
  List.replicate ((wirePairSuffix z).length % (wirePairPrefix z).length) true

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem nativeUnaryDiv_computableInPolyTime :
    ComputableInPolyTime nativeUnaryDiv encBits encBits :=
  (bitsReplicate true).comp (unary_div' (length_bits.comp wirePairSuffix_computableInPolyTime)
    (length_bits.comp wirePairPrefix_computableInPolyTime))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem nativeUnaryMod_computableInPolyTime :
    ComputableInPolyTime nativeUnaryMod encBits encBits :=
  (bitsReplicate true).comp (unary_mod' (length_bits.comp wirePairSuffix_computableInPolyTime)
    (length_bits.comp wirePairPrefix_computableInPolyTime))

theorem nativeUnaryDiv_eq (b s : List Bool) :
    nativeUnaryDiv (wirePair b s) = List.replicate (s.length / b.length) true := by
  simp only [nativeUnaryDiv, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem nativeUnaryMod_eq (b s : List Bool) :
    nativeUnaryMod (wirePair b s) = List.replicate (s.length % b.length) true := by
  simp only [nativeUnaryMod, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

/-- The coefficient word of the field element whose rank is the `i`-th base-`N` digit
`⌊j / N^i⌋ mod N` of `j`, on input `wirePair lower (wirePair N j)` with `N` and `j` in unary; `|lower|` is
the word width. -/
def gridDigitProgram (i : ℕ) (z : List Bool) : List Bool :=
  let lower := UniqueGames.DKKMS.wirePairPrefix z
  let N := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix z)
  let j := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z)
  frontierHSNodeDigit lower.length N.length j.length i

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gridDigitProgram_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (gridDigitProgram i) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have h := (frontierHSNodeDigit_computableInPolyTime i).comp
    ((length_bits.comp head).prod
      ((length_bits.comp (head.comp tail)).prod (length_bits.comp (tail.comp tail))))
  exact h.of_enc_eq fun _ => rfl

/-- For `0 < N ≤ 2^|lower|`, `gridDigitProgram i` outputs the word of rank `⌊|j| / N^i⌋ mod N` in
the order of `boolFunIndex`. -/
theorem gridDigitProgram_reflect (lower N j : List Bool) (i : ℕ)
    (hN : 0 < N.length) (hcap : N.length ≤ 2 ^ lower.length) :
    gridDigitProgram i (wirePair lower (wirePair N j)) =
      List.ofFn ((boolFunIndex lower.length).symm
        ⟨j.length / N.length ^ i % N.length,
          (Nat.mod_lt _ hN).trans_le hcap⟩) := by
  simp only [gridDigitProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hlt : j.length / N.length ^ i % N.length < 2 ^ lower.length :=
    (Nat.mod_lt _ hN).trans_le hcap
  exact primitiveModulusCandidate_lowBits lower.length ⟨_, hlt⟩

/-- `gridDigitProgram i` on `N` and the index `j` in unary outputs the coefficient word of the
`i`-th coordinate of the grid point `node (canonicalGridTupleEmbedding fieldBits hcap hk) j`. -/
theorem gridDigitProgram_canonicalGridTupleEmbedding
    {F : Type*} [DecidableEq F] (lower : List Bool) {N k r : ℕ}
    (fieldBits : (Fin lower.length → Bool) ≃ F)
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length) (hk : k ≤ N ^ r)
    (j : Fin k) (i : Fin r) :
    gridDigitProgram i.val
        (wirePair lower (wirePair (List.replicate N true) (List.replicate j.val true))) =
      List.ofFn (fieldBits.symm
        (node (canonicalGridTupleEmbedding fieldBits hcap hk) j i)) := by
  rw [gridDigitProgram_reflect lower (List.replicate N true)
    (List.replicate j.val true) i.val (by simpa using hN) (by simpa using hcap)]
  simp only [List.length_replicate]
  change List.ofFn ((boolFunIndex lower.length).symm
      ⟨j.val / N ^ i.val % N, (Nat.mod_lt _ hN).trans_le hcap⟩) =
    List.ofFn (fieldBits.symm
      (fieldBits ((boolFunIndex lower.length).symm
        (Fin.castLE hcap ((finFunctionFinEquiv.symm (Fin.castLE hk j)) i)))))
  simp only [Equiv.symm_apply_apply]
  congr 1

end
end PCP.HarshaSudan
