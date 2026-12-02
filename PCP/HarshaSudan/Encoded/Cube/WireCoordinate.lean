import PCP.HarshaSudan.Encoded.Cube.FrontierLiteral
import PCP.HarshaSudan.Encoded.Cube.PrimeGrid
import PCP.HarshaSudan.Encoded.Cube.WireLocation
import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Coordinate `i` of the cube address of wire `v`. The input is
`wirePair (wirePair p aa) (wirePair k (wirePair wire coordinate))`, all in unary. Coordinate `0` is the tag: the
prover `v / aa` for an input wire (`v < p · aa`) and `p` otherwise. Coordinate `i + 1` is digit
`i` in base `k` of `v % aa` for an input wire and of `v` otherwise
(`cubeWireCoordinateProgram_wirePair`). -/
def cubeWireCoordinateProgram (z : List Bool) : List Bool :=
  let params := wirePairPrefix z
  let rest := wirePairSuffix z
  let input := wirePairSuffix rest
  frontierCubeWireCoordinate (wirePairPrefix params) (wirePairSuffix params)
    (wirePairPrefix rest) (wirePairPrefix input) (wirePairSuffix input)

theorem cubeWireCoordinateProgram_wirePair (p aa k wire coord : List Bool) :
    cubeWireCoordinateProgram (wirePair (wirePair p aa) (wirePair k (wirePair wire coord))) =
      List.replicate (if coord.length = 0 then
        (if wire.length < p.length*aa.length then wire.length/aa.length else p.length)
        else ((if wire.length < p.length*aa.length then wire.length%aa.length
          else wire.length) / k.length^(coord.length-1)) % k.length) true := by
  simp only [cubeWireCoordinateProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierCubeWireCoordinate]

/-- Over the grid `primeCubeGrid q k`, `cubeWireCoordinateProgram` outputs, in unary, the residue
of coordinate `i` of `cubeWireLocation v`. -/
theorem cubeWireCoordinateProgram_wirePair_primeLocation {q k u T p aa : ℕ}
    (hcap : k ≤ q) (hp : p < k) (haa : aa ≤ k^u) (hT : T ≤ k^u)
    (v : Fin T) (i : Fin (u+1)) :
    cubeWireCoordinateProgram (wirePair (wirePair (List.replicate p false) (List.replicate aa false))
        (wirePair (List.replicate k false)
          (wirePair (List.replicate v.val true) (List.replicate i.val false)))) =
      List.replicate ((cubeWireLocation (primeCubeGridEquiv q k hcap)
        hp haa hT v i).val).val true := by
  rw [cubeWireCoordinateProgram_wirePair]
  simp only [List.length_replicate]
  rw [← cubeWireLocation_digit (primeCubeGridEquiv q k hcap) hp haa hT v i]
  rfl

open BinaryPolynomial Cslib.Circuits Cslib.Circuits.Boolean AroraSafra in
theorem frontierNativeCubeLiteralCoordinate_primeLocation {q k u p aa : ℕ}
    [NeZero (p * aa)] (c : Circuit signature (p * aa) 1)
    (hcap : k ≤ q) (hp : p < k) (haa : aa ≤ k ^ u)
    (hW : p * aa + c.code.1.length ≤ k ^ u) (rank : ℕ) (j : Fin 3) (i : Fin (u + 1)) :
    let formula := frontierCircuitThreeCNF c
    let cl := frontierCircuitCNFClauseAtRank c rank
    let params := wirePair (List.replicate p false) (List.replicate aa false)
    frontierCubeLiteralCoordinate j params (List.replicate k false)
        (frontierCircuitBits (p * aa, c.code)) (List.replicate rank true)
        (List.replicate i.val false) (frontierNativeCubeLiteral j) =
      wirePair (List.replicate ((cubeWireLocation (primeCubeGridEquiv q k hcap)
        hp haa hW (formula.lit j cl) i).val).val true) [formula.pol j cl] := by
  dsimp only
  simp only [frontierCubeLiteralCoordinate, frontierNativeCubeLiteral_code,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hloc := cubeWireCoordinateProgram_wirePair_primeLocation hcap hp haa hW
    ((frontierCircuitThreeCNF c).lit j (frontierCircuitCNFClauseAtRank c rank)) i
  simp only [cubeWireCoordinateProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hloc
  rw [hloc]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem cubeWireCoordinateProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {p aa k wire coord : α → List Bool}
    (hp : ComputableInPolyTime p enc encBits) (haa : ComputableInPolyTime aa enc encBits)
    (hk : ComputableInPolyTime k enc encBits) (hw : ComputableInPolyTime wire enc encBits)
    (hi : ComputableInPolyTime coord enc encBits) :
    ComputableInPolyTime (fun a => cubeWireCoordinateProgram
      (wirePair (wirePair (p a) (aa a)) (wirePair (k a) (wirePair (wire a) (coord a))))) enc encBits := by
  exact (frontierCubeWireCoordinate_computableInPolyTime hp haa hk hw hi).of_enc_eq fun a => by
    rw [cubeWireCoordinateProgram_wirePair]
    rfl

end PCP.HarshaSudan
