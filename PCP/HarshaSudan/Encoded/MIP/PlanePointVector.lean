import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.Encoded.MIP.FrontierPlanePoint
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import UniqueGames.DKKMS.WirePair

/-!
# The plane-point query read from the MIP random tape

The random tape of the MIP verifier holds a plane `a + t₀ b + t₁ c` in `F^m` and the parameters
`(t₀, t₁)` as consecutive field slots. `planePointVectorProgram` computes the `m` coordinates of the
point of the plane at those parameters, in coordinate order, as fixed-width coefficient words.
`planePointVectorProgram_reflect` identifies each block with the corresponding
coordinate of `pointAt` under the coefficient decoding of the tape (`fullMIPCoeffTapeEquiv`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial


open Cslib.AffineDisperser.Li Polynomial in
theorem frontierPlanePointCoordinate_reflect (lower tape : List Bool) (m i : ℕ) :
    let phi := AdjoinRoot.mk (modulus lower)
    let slot := fun j => phi (decode (frontierFieldSlot lower.length tape j))
    phi (decode (frontierPlanePointCoordinate lower tape m i)) =
      slot i + slot (3 * m) * slot (m + i) + slot (3 * m + 1) * slot (2 * m + i) := by
  let phi := AdjoinRoot.mk (modulus lower)
  have hadd (a b : List Bool) : phi (decode (polyAdd a b)) = phi (decode a) + phi (decode b) := by
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, map_add,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  have hmul (a b : List Bool) :
      phi (decode (frontierGraphModularMul lower a b)) = phi (decode a) * phi (decode b) := by
    unfold frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode,
      polyOfBits_polyMul, map_mul, frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  let slot := frontierFieldSlot lower.length tape
  let a := polyAdd (polyAdd (slot i) (frontierGraphModularMul lower (slot (3 * m)) (slot (m + i))))
    (frontierGraphModularMul lower (slot (3 * m + 1)) (slot (2 * m + i)))
  change phi (decode ((polyMod a (lower ++ [true]) ++
    List.replicate lower.length false).take lower.length)) = _
  rw [List.take_append, List.take_of_length_le (frontierRemainder_length_le lower a),
    List.take_replicate, Nat.min_eq_left (Nat.sub_le _ _), decode_append, decode_zero_run,
    mul_zero, add_zero, frontierRemainder_decode]
  change AdjoinRoot.mk (modulus lower) (decode a %ₘ modulus lower) = _
  rw [mk_mod]
  change phi (decode a) = _
  simp only [a, hadd, hmul]
  rfl

open PCP.HarshaSudan Polynomial


open UniqueGames.DKKMS
/-- The coordinates of the plane point concatenated as fixed-width field words. -/
def planePointVectorProgram (z : List Bool) : List Bool :=
  let rest := wirePairSuffix z
  frontierPlanePointVector (wirePairPrefix z) (wirePairSuffix rest) (wirePairPrefix rest).length


theorem planePointVectorProgram_length (lower : List Bool) (m : ℕ)
    (tape : List Bool) :
    (planePointVectorProgram (wirePair lower
      (wirePair (List.replicate m false) tape))).length = m * lower.length := by
  simp [planePointVectorProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, frontierPlanePointVector,
    List.length_flatten, List.map_map, Function.comp_def, frontierPlanePointCoordinate]

theorem frontierPlanePointVector_eq_packed (lower tape m : List Bool) :
    frontierPlanePointVector lower tape m.length =
      planePointVectorProgram (wirePair lower (wirePair m tape)) := by
  simp only [planePointVectorProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair]

theorem frontierPlanePointVector_eq_program (lower tape : List Bool) (m : ℕ) :
    frontierPlanePointVector lower tape m =
      planePointVectorProgram (wirePair lower (wirePair (List.replicate m false) tape)) := by
  simpa only [List.length_replicate] using
    frontierPlanePointVector_eq_packed lower tape (List.replicate m false)

theorem planePointVectorProgram_block (lower : List Bool) (m : ℕ)
    (tape : List Bool) (i : Fin m) :
    frontierFieldSlot lower.length (planePointVectorProgram (wirePair lower
      (wirePair (List.replicate m false) tape))) i.val =
      frontierPlanePointCoordinate lower tape m i.val := by
  rw [← frontierPlanePointVector_eq_program]
  let rows := (List.range m).map (frontierPlanePointCoordinate lower tape m)
  have hwidth : ∀ word ∈ rows, word.length = lower.length := by
    intro word hword
    rcases List.mem_map.mp hword with ⟨j, _, rfl⟩
    simp [frontierPlanePointCoordinate]
  have hi : i.val < rows.length := by simp [rows]
  simpa only [rows, frontierPlanePointVector, frontierFieldSlot, Nat.mul_comm lower.length,
    List.getElem_map,
    List.getElem_range] using
    take_drop_flatten_of_length lower.length rows hwidth i.val hi

/-- Block `i` of `planePointVectorProgram` decodes to coordinate `i` of the plane point
`pointAt` of the plane and parameters encoded by the tape `R`. -/
theorem planePointVectorProgram_reflect (lower : List Bool) (m r : ℕ)
    [Fact (Irreducible (modulus lower))]
    (R : RandTape (lower.length * (3 * m + 2 + r))) (i : Fin m) :
    AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length
      (planePointVectorProgram (wirePair lower
        (wirePair (List.replicate m false) (List.ofFn R)))) i.val)) =
      ((fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
        (modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).1.1).pointAt
          ((fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
            (modulus_monic lower)
            (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).1.2) i := by
  let v : Fin (3 * m + 2 + r) → AdjoinRoot (modulus lower) := fun j =>
    quotientCoeffEquiv (modulus lower) lower.length (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
      (mipTapeSlots lower.length (3 * m + 2 + r) R j)
  change _ = (fullMIPCoordinateEquiv (AdjoinRoot (modulus lower)) m r v).1.1.pointAt
    (fullMIPCoordinateEquiv (AdjoinRoot (modulus lower)) m r v).1.2 i
  rw [planePointVectorProgram_block, frontierPlanePointCoordinate_reflect]
  dsimp only
  rw [frontierFieldSlot_reflect R ⟨i.val, by omega⟩,
    frontierFieldSlot_reflect R ⟨m + i.val, by omega⟩,
    frontierFieldSlot_reflect R ⟨2 * m + i.val, by omega⟩,
    frontierFieldSlot_reflect R ⟨3 * m, by omega⟩,
    frontierFieldSlot_reflect R ⟨3 * m + 1, by omega⟩]
  simp only [HSPlane.pointAt,
    fullMIPCoordinateEquiv_a, fullMIPCoordinateEquiv_b,
    fullMIPCoordinateEquiv_c, fullMIPCoordinateEquiv_t]
  rfl

end BinaryPolynomial
end
end PCP.HarshaSudan
