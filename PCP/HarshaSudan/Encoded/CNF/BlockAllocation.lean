import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import UniqueGames.DKKMS.WirePair
import PCP.HarshaSudan.Encoded.CNF.FrontierAllocation
import PCP.HarshaSudan.Encoded.SourceParameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Block sizes of the source layout

In the Ben-Sasson–Sudan CNF layout of the source formula of the Harsha–Sudan reduction, block `i`
has size `2 ^ bexpFun φ i` (`PCP.BenSassonSudan.CnfAlloc.bexpFun`), variable blocks first. This
file gives polynomial-time programs, all in unary: `roundedBlockDemand` rounds a length up to a
power of two, `sourceBlockDemand` computes the size of each block, and `alignedBlockRuler` rounds
a position up to a multiple of a block size. The `_reflect` lemmas identify their outputs.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS


/-- Rounds the length `d` of a unary word up to a power of two: the result is `2 ^ ⌈log₂ d⌉` ones,
obtained by `⌈log₂ d⌉` doublings of `[true]`. The empty word gives the one-point block. -/
def roundedBlockDemand (z : List Bool) : List Bool :=
  ((fun w : List Bool => w ++ w)^[(clogRuler z).length]) [true]

theorem doublingRuler_iter (i : ℕ) :
    ((fun w : List Bool => w ++ w)^[i]) [true] = List.replicate (2 ^ i) true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_append_replicate, pow_succ]
    congr 1
    omega

theorem roundedBlockDemand_reflect (z : List Bool) :
    roundedBlockDemand z = List.replicate (2 ^ Nat.clog 2 (max z.length 1)) true := by
  rw [roundedBlockDemand, length_clogRuler, doublingRuler_iter]
  by_cases hz : z.length = 0
  · simp [hz]
  · rw [max_eq_left (by omega)]

/-- Round the Frontier block demand up to a power of two and return it in unary. -/
def sourceBlockDemand (z : List Bool) : List Bool :=
  List.replicate (2 ^ Nat.clog 2 (frontierBlockDemand (UniqueGames.DKKMS.wirePairPrefix z)
    (UniqueGames.DKKMS.wirePairSuffix z).length)) true

theorem sourceBlockDemand_reflect (source : List Bool) (i : ℕ) :
    sourceBlockDemand (wirePair source (List.replicate i true)) =
      List.replicate (2 ^ PCP.BenSassonSudan.CnfAlloc.bexpFun
        (frontierLayoutCNF source) i) true := by
  simp only [sourceBlockDemand, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    frontierBlockDemand_clog_eq_layout]

/-- Rounds a unary position up to a multiple of a block size. On input `wirePair (1^x) (1^b)` it appends
`b - x % b` ones, unless `b` divides `x`; for `b = 2 ^ a` the result is `alignUp x a`
(`alignedBlockRuler_reflect`). -/
noncomputable def alignedBlockRuler (z : List Bool) : List Bool :=
  let position := wirePairPrefix z
  let block := wirePairSuffix z
  let remainder := position.length % block.length
  if remainder = 0 then position else position ++ block.drop remainder

theorem alignedBlockRuler_reflect (x a : ℕ) :
    alignedBlockRuler (wirePair (List.replicate x true) (List.replicate (2 ^ a) true)) =
      List.replicate (PCP.BenSassonSudan.alignUp x a) true := by
  simp only [alignedBlockRuler, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  by_cases hz : x % 2 ^ a = 0
  · simp [PCP.BenSassonSudan.alignUp, hz]
  · simp only [if_neg hz, List.drop_replicate, List.replicate_append_replicate,
      PCP.BenSassonSudan.alignUp]
    congr 1
    have hm := Nat.mod_lt x (Nat.two_pow_pos a)
    have hd := Nat.mod_add_div x (2 ^ a)
    rw [Nat.mul_comm (2 ^ a) (x / 2 ^ a)] at hd
    rw [Nat.add_mul, Nat.one_mul]
    omega

end
end PCP.HarshaSudan
