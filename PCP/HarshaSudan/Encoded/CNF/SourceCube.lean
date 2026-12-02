import PCP.HarshaSudan.Encoded.CNF.SourceInverse
import PCP.HarshaSudan.Encoded.CNF.FrontierCube
import PCP.DHK.FrontierThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# The routing cube of the source

For an encoded 3SAT instance `source` of size `n`, let `L = ⌈log₂ (C n)⌉`,
`m = L / (scale · ⌈log₂ L⌉)` and `e = ⌈L / m⌉`. `sourceCubeDimension` computes the routing
dimension `k = m · e` (in unary) and `sourceCubeProgram` the Frontier cube size `2 ^ k`.
`routeCube_of_parameters` shows `2 ^ k ≤ 4 (C n)² + 1`, so the cube size is polynomial.
`sourceRoutingProgram` and `sourceInverseProgram` then compute the source routing permutation
`CnfAlloc.src` and its inverse `CnfAlloc.srcInv` on this cube. All are in `FP`, with `_reflect`
correctness lemmas.
-/

namespace PCP.HarshaSudan
section

/-- The routing dimension `k = m · e` of the source, in unary (a word of `false`s), computed
from the size of the decoded 3SAT instance. -/
def sourceCubeDimension (C scale : ℕ) (z : List Bool) : List Bool :=
  List.replicate (frontierSourceCubeDimension C scale z) false

theorem sourceCubeDimension_bound (C scale : ℕ) (z : List Bool) :
    2 ^ (sourceCubeDimension C scale z).length ≤
      4 * (C * (2 * z.length + 3)) ^ 2 + 1 := by
  have h := routeCube_of_parameters
    (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) scale
  have hs := PCP.DHK.EncodedThreeSAT.decode_size_le z
  have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_left C hs) 2
  simp only [sourceCubeDimension, List.length_replicate, frontierSourceCubeDimension,
    frontierTotalSourceSize_eq_decode]
  exact h.trans (by omega)

theorem frontierCubeDimension_eq_legacy (C scale : ℕ) (z : List Bool) :
    frontierCubeDimension C scale (PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) =
      (sourceCubeDimension C scale z).length := by
  simp only [sourceCubeDimension, List.length_replicate, frontierSourceCubeDimension,
    frontierTotalSourceSize_eq_decode]

theorem frontierSourceCubeDimension_eq_length (C scale : ℕ) (z : List Bool) :
    frontierSourceCubeDimension C scale z = (sourceCubeDimension C scale z).length := by
  simp only [sourceCubeDimension, List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceCubeDimension_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun z => (sourceCubeDimension C scale z).length) encBits encUnary :=
  (frontierSourceCubeDimension_computableInPolyTime C scale).of_enc_eq fun z =>
    congrArg Turing.MultiTapeTM.encUnary (frontierSourceCubeDimension_eq_length C scale z).symm

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceCubeCount_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun z => 2 ^ (sourceCubeDimension C scale z).length) encBits encUnary := by
  simpa only [sourceCubeDimension, List.length_replicate] using
    frontierSourceCubeCount_computableInPolyTime C scale


/-- The cube size `2 ^ k` of the source, in unary. -/
def sourceCubeProgram (C scale : ℕ) (z : List Bool) : List Bool :=
  List.replicate (2 ^ frontierSourceCubeDimension C scale z) true

theorem sourceCubeProgram_reflect (C scale : ℕ) (z : List Bool) :
    sourceCubeProgram C scale z =
      List.replicate (2 ^ (sourceCubeDimension C scale z).length) true := by
  rw [sourceCubeProgram, frontierSourceCubeDimension_eq_length]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceCubeProgram_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (sourceCubeProgram C scale) encBits encBits :=
  (bitsReplicate true).comp (frontierSourceCubeCount_computableInPolyTime C scale)

/-- The source routing permutation `CnfAlloc.src` on the cube of dimension
`sourceCubeDimension`, on input `pair source n` (`n` in unary); the cube size is computed from
the source. -/
def sourceRoutingProgram (C scale : ℕ) (z : List Bool) : List Bool :=
  List.replicate (frontierSourcePermutation C scale (UniqueGames.DKKMS.wirePairPrefix z)
    (UniqueGames.DKKMS.wirePairSuffix z).length) true

/-- The inverse source routing permutation `CnfAlloc.srcInv`, on input `pair source m`, with
the cube size computed from the source. -/
def sourceInverseProgram (C scale : ℕ) (z : List Bool) : List Bool :=
  List.replicate (frontierSourceInverse C scale (UniqueGames.DKKMS.wirePairPrefix z)
    (UniqueGames.DKKMS.wirePairSuffix z).length) true

open UniqueGames.DKKMS PCP.BenSassonSudan in
theorem sourceRoutingProgram_reflect (C scale : ℕ) (source : List Bool) (n : ℕ) :
    sourceRoutingProgram C scale (wirePair source (List.replicate n true)) =
      List.replicate (CnfAlloc.src (frontierLayoutCNF source)
        (frontierSourceCubeDimension C scale source) n) true := by
  simp only [sourceRoutingProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierSourcePermutation_eq_layout]

open UniqueGames.DKKMS PCP.BenSassonSudan in
theorem sourceInverseProgram_reflect (C scale : ℕ) (source : List Bool) (m : ℕ) :
    sourceInverseProgram C scale (wirePair source (List.replicate m true)) =
      List.replicate (CnfAlloc.srcInv (frontierLayoutCNF source)
        (frontierSourceCubeDimension C scale source) m) true := by
  simp only [sourceInverseProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierSourceInverse_eq_layout]

end
end PCP.HarshaSudan
