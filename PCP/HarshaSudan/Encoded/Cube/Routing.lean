import PCP.HarshaSudan.Encoded.Cube.WireCoordinate

/-!
# Routing cube literals

The list programs read a literal and its polarity at a cube rank, then compute a coordinate of
the literal's wire address.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS (wirePairPrefix wirePairSuffix)

/-- Literal `j` of the Tseitin clause carried by the cube address of rank `rank`: the clause
numbered `rank % (3 · |c| + 1)`, read from the circuit code by `frontierTseitinQuery`. The
input is `wirePair (wirePair p aa) (wirePair circuitCode rank)`, with `rank` in unary. -/
def cubeTseitinLiteralProgram (j : Fin 3) (z : List Bool) : List Bool :=
  frontierCubeLiteral j z

open UniqueGames.DKKMS in
theorem frontierCubeLiteral_eq_program (j : Fin 3) (bits : List Bool) :
    frontierCubeLiteral j bits = cubeTseitinLiteralProgram j bits := by
  rfl

/-- Coordinate `i` of the address of literal `j` at a cube address, paired with the literal's
polarity. The input is `pair (pair p aa) (pair k (pair circuitCode (pair rank coordinate)))`. -/
def cubeLiteralCoordinateProgram (j : Fin 3) (z : List Bool) : List Bool :=
  let rest := wirePairSuffix z
  let work := wirePairSuffix rest
  let index := wirePairSuffix work
  frontierCubeLiteralCoordinate j (wirePairPrefix z) (wirePairPrefix rest)
    (wirePairPrefix work) (wirePairPrefix index) (wirePairSuffix index)

attribute [local irreducible] cubeTseitinLiteralProgram

open UniqueGames.DKKMS in
theorem frontierCubeLiteralCoordinate_eq_program (j : Fin 3)
    (params k code rank coord : List Bool) :
    frontierCubeLiteralCoordinate j params k code rank coord =
      cubeLiteralCoordinateProgram j (wirePair params (wirePair k (wirePair code (wirePair rank coord)))) := by
  simp only [cubeLiteralCoordinateProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair]

end PCP.HarshaSudan
