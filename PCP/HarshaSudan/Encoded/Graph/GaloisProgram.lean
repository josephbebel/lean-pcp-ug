import PCP.HarshaSudan.Encoded.Graph.FrontierVector
import PCP.HarshaSudan.Encoded.Graph.GaloisVertex
import PCP.HarshaSudan.AP.GaloisGraph
import UniqueGames.DKKMS.WirePair
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic

/-! The packed entry point for homogeneous Galois graph coordinates. -/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial UniqueGames.DKKMS

theorem frontierInterleaveBlock_reflect {m k : ℕ} (x : Fin (m * k) → Bool) (j : Fin m) :
    frontierInterleaveBlock m j.val k (List.ofFn x) = List.ofFn (deBruijnBlock x j) := by
  unfold frontierInterleaveBlock
  apply List.ext_getElem
  · simp
  · intro t ht ht'
    have htlt : t < k := by simpa only [List.length_map, List.length_range] using ht
    have ha := (interleaveIdx m k j ⟨t, htlt⟩).isLt
    change j.val + m * t < m * k at ha
    simp [List.getD, ha, deBruijnBlock, interleaveIdx]

/-- Read the modulus, block parameters, layer, and vertex bits from the control word. -/
def homogeneousCoordinateProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let m := wirePairPrefix (wirePairSuffix z)
  let index := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let layer := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let bits := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  frontierHomogeneousCoordinate lower m.length index.length layer.length bits

theorem homogeneousCoordinateProgram_reflect (lower : List Bool) (m : ℕ)
    (v : ExtendedDeBruijnVertex (m * lower.length)) (i : Fin (m + 1)) :
    AdjoinRoot.mk (modulus lower) (decode (homogeneousCoordinateProgram
      (wirePair lower (wirePair (List.replicate m false)
        (wirePair (List.replicate i.val false)
          (wirePair (List.replicate v.2.val false) (List.ofFn v.1))))))) =
      homogeneousExtendedEncode (modulus lower) m lower.length v i := by
  have hroot := frontierRootPowerWord_reflect lower v.2.val
  induction i using Fin.lastCases with
  | last =>
    simp [homogeneousCoordinateProgram, frontierHomogeneousCoordinate, homogeneousExtendedEncode,
      homogeneousBlockPoint, hroot]
  | cast i =>
    have hblock := frontierInterleaveBlock_reflect v.1 i
    simp [homogeneousCoordinateProgram, frontierHomogeneousCoordinate, Nat.not_le.mpr i.isLt,
      homogeneousExtendedEncode, homogeneousBlockPoint, hblock, frontierGraphModularMul_reflect,
      hroot, galoisBlockEncode]
    exact congrArg (fun a => AdjoinRoot.root (modulus lower) ^ v.2.val * a)
      (galoisPhiWord_reflect lower (deBruijnBlock v.1 i))

theorem homogeneousCoordinateProgram_length_le (z : List Bool) :
    (homogeneousCoordinateProgram z).length ≤ (wirePairPrefix z).length := by
  simp only [homogeneousCoordinateProgram, frontierHomogeneousCoordinate]
  split
  · exact frontierRemainder_length_le _ _
  · exact frontierGraphModularMul_length_le _ _ _

theorem frontierHomogeneousCoordinate_decode (lower : List Bool) (m i layer : ℕ)
    (word : List Bool) :
    decode (frontierHomogeneousCoordinate lower m i layer word) =
      decode (homogeneousCoordinateProgram (wirePair lower (wirePair (List.replicate m false)
        (wirePair (List.replicate i false) (wirePair (List.replicate layer false) word))))) := by
  simp only [homogeneousCoordinateProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

/-- The words of the homogeneous coordinates of the extended de Bruijn vertex `v`, one per
`i : Fin (m + 1)`, each computed by `homogeneousCoordinateProgram`. -/
def homogeneousVertexWord (lower : List Bool) (m : ℕ)
    (v : ExtendedDeBruijnVertex (m * lower.length)) : Fin (m + 1) → List Bool :=
  fun i => homogeneousCoordinateProgram (wirePair lower
    (wirePair (List.replicate m false) (wirePair (List.replicate i.val false)
      (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))

theorem homogeneousVertexWord_reflect (lower : List Bool) (m : ℕ)
    (v : ExtendedDeBruijnVertex (m * lower.length)) (i : Fin (m + 1)) :
    AdjoinRoot.mk (modulus lower) (decode (homogeneousVertexWord lower m v i)) =
      homogeneousExtendedEncode (modulus lower) m lower.length v i := by
  exact homogeneousCoordinateProgram_reflect lower m v i

theorem homogeneousVertexWord_length_le (lower : List Bool) (m : ℕ)
    (v : ExtendedDeBruijnVertex (m * lower.length)) (i : Fin (m + 1)) :
    (homogeneousVertexWord lower m v i).length ≤ lower.length := by
  have h := homogeneousCoordinateProgram_length_le (wirePair lower
    (wirePair (List.replicate m false) (wirePair (List.replicate i.val false)
      (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))
  simp only [wirePairPrefix_wirePair] at h
  exact h

end BinaryPolynomial
end
end PCP.HarshaSudan
