import PCP.HarshaSudan.Encoded.MIP.PointIndex
import PCP.HarshaSudan.BinaryField.ModulusCounter
import UniqueGames.DKKMS.WirePair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Point coordinates with the coordinate index as input

`gridDigitProgram i` computes coordinate `i` of a point for a fixed `i`. `uniformPointDigitProgram`
takes `i` as part of its input: on `N`, `i` and `j` in unary it outputs the coefficient word of rank
`⌊j / N^i⌋ mod N` using arithmetic on the decoded lengths.
`uniformPointDigitProgram_selectedPoint_coordinate` identifies its output, for `N = 2^E`, with
coordinate `i` of the point `(selectedPointEquiv fieldBits hcard).symm j`.
-/

namespace PCP.HarshaSudan
section

open Polynomial UniqueGames.DKKMS

/-- On input `wirePair N (wirePair j i)` with unary fields, output `⌊|j| / |N|^|i|⌋` in unary. -/
def unaryQuotientByPowerProgram (z : List Bool) : List Bool :=
  let N := UniqueGames.DKKMS.wirePairPrefix z
  let rest := UniqueGames.DKKMS.wirePairSuffix z
  let j := UniqueGames.DKKMS.wirePairPrefix rest
  let i := UniqueGames.DKKMS.wirePairSuffix rest
  List.replicate (j.length / N.length ^ i.length) true

theorem unaryQuotientByPowerProgram_reflect (N j i : List Bool) :
    unaryQuotientByPowerProgram (wirePair N (wirePair j i)) =
      List.replicate (j.length / N.length ^ i.length) true := by
  change unaryQuotientByPowerProgram
    (UniqueGames.DKKMS.wirePair N (UniqueGames.DKKMS.wirePair j i)) = _
  simp only [unaryQuotientByPowerProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair]

/-- On input `wirePair lower (wirePair N (wirePair i j))` (with `N`, `i`, `j` in unary), the coefficient word
of width `|lower|` of rank `⌊|j| / |N|^|i|⌋ mod |N|`, the `i`-th base-`N` digit of `j`. -/
def uniformPointDigitProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let rest := wirePairSuffix z
  let N := wirePairPrefix rest
  let indices := wirePairSuffix rest
  let i := wirePairPrefix indices
  let j := wirePairSuffix indices
  let digit := j.length / N.length ^ i.length % N.length
  (Cslib.BitString.lowBits lower.length digit).reverse

theorem uniformPointDigitProgram_wirePair (lower N i j : List Bool) :
    uniformPointDigitProgram (wirePair lower (wirePair N (wirePair i j))) =
      (Cslib.BitString.lowBits lower.length (j.length / N.length ^ i.length % N.length)).reverse := by
  simp only [uniformPointDigitProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem reversedLowBits_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {width count : α → ℕ}
    (hw : ComputableInPolyTime width enc Turing.MultiTapeTM.encUnary)
    (hn : ComputableInPolyTime count enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun a => (Cslib.BitString.lowBits (width a) (count a)).reverse)
      enc encBits :=
  bitsReverse.comp (bitsLow hw (unary_to_binary.comp hn))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem uniformPointDigitProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {lower N i j : α → List Bool} (hl : ComputableInPolyTime lower enc encBits)
    (hN : ComputableInPolyTime N enc encBits) (hi : ComputableInPolyTime i enc encBits)
    (hj : ComputableInPolyTime j enc encBits) :
    ComputableInPolyTime (fun a => uniformPointDigitProgram
      (wirePair (lower a) (wirePair (N a) (wirePair (i a) (j a))))) enc encBits := by
  have hbase := unary_to_binary.comp (length_bits.comp hN)
  have hrank := length_bits.comp hj
  have hdiv := binary_div' (unary_to_binary.comp hrank)
    (binary_pow' hbase (length_bits.comp hi))
  have h := reversedLowBits_computableInPolyTime (length_bits.comp hl)
    (binary_min_unary' hrank (binary_mod' hdiv hbase))
  apply h.of_enc_eq
  intro a
  simp only [uniformPointDigitProgram_wirePair, Function.comp_def,
    min_eq_right ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))]

theorem uniformPointDigitProgram_reflect (lower N i j : List Bool)
    (hN : 0 < N.length) (hcap : N.length ≤ 2 ^ lower.length) :
    uniformPointDigitProgram (wirePair lower (wirePair N (wirePair i j))) =
      List.ofFn ((boolFunIndex lower.length).symm
        ⟨j.length / N.length ^ i.length % N.length,
          (Nat.mod_lt _ hN).trans_le hcap⟩) := by
  rw [uniformPointDigitProgram_wirePair]
  have hlt : j.length / N.length ^ i.length % N.length < 2 ^ lower.length :=
    (Nat.mod_lt _ hN).trans_le hcap
  exact primitiveModulusCandidate_lowBits lower.length ⟨_, hlt⟩

/-- With `N = 2^E`, `uniformPointDigitProgram` on `i` and `j` in unary outputs the coefficient word
of coordinate `i` of the point `(selectedPointEquiv fieldBits hcard).symm j`. -/
theorem uniformPointDigitProgram_selectedPoint_coordinate
    {F : Type*} [Fintype F] {E m : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F)
    (hcard : Fintype.card F = 2 ^ E)
    (lower : List Bool) (hlower : lower.length = E)
    (j : Fin (Fintype.card F ^ m)) (i : Fin m) :
    uniformPointDigitProgram
      (wirePair lower (wirePair (List.replicate (2 ^ E) true)
        (wirePair (List.replicate i.val false) (List.replicate j.val true)))) =
      List.ofFn (fieldBits.symm
        ((selectedPointEquiv fieldBits hcard).symm j i)) := by
  cases hlower
  have heq : ((boolFunIndex lower.length).symm
      ⟨j.val / (2 ^ lower.length) ^ i.val % (2 ^ lower.length),
        Nat.mod_lt _ (pow_pos (by omega) _)⟩) =
        fieldBits.symm ((selectedPointEquiv fieldBits hcard).symm j i) := by
    apply (boolFunIndex lower.length).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    exact (selectedPointEquiv_digit fieldBits hcard j i).symm
  rw [uniformPointDigitProgram_reflect lower
    (List.replicate (2 ^ lower.length) true)
    (List.replicate i.val false) (List.replicate j.val true)
    (by simp) (by simp)]
  simpa using heq

end
end PCP.HarshaSudan
