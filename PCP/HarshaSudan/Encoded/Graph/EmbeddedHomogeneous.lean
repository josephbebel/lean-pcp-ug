import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import PCP.HarshaSudan.Encoded.Graph.FrontierVector
import PCP.HarshaSudan.Encoded.FrontierField.Eval

/-!
# Coordinates of an embedded homogeneous Galois-graph vertex

`embeddedHomogeneousCoordinateProgram` computes one homogeneous coordinate of a vertex of the
extended de Bruijn graph under its Galois-graph embedding (`homogeneousExtendedEncode`), mapped
into the outer binary field by the embedding that sends the inner root to `beta`. Its output is
no longer than the outer modulus word
(`embeddedHomogeneousCoordinateProgram_length_le`), and
`embeddedHomogeneousCoordinateProgram_reflect` identifies its value in the outer field.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial UniqueGames.DKKMS

/-- On input `wirePair outer (wirePair beta control)`, the inner-field coordinate computed by
`homogeneousCoordinateProgram control`, evaluated at `beta` modulo the outer modulus: its image
in the outer field. -/
def embeddedHomogeneousCoordinateProgram (z : List Bool) : List Bool :=
  frontierEval (wirePairPrefix z) (wirePairPrefix (wirePairSuffix z))
    (homogeneousCoordinateProgram (wirePairSuffix (wirePairSuffix z)))

theorem frontierEmbeddedHomogeneousCoordinate_eq_program (outer beta inner : List Bool)
    (m i layer : ℕ) (word : List Bool) :
    frontierEmbeddedHomogeneousCoordinate outer beta inner m i layer word =
      padCoefficientWord outer.length (embeddedHomogeneousCoordinateProgram (wirePair outer (wirePair beta (wirePair inner
        (wirePair (List.replicate m false) (wirePair (List.replicate i false)
          (wirePair (List.replicate layer false) word))))))) := by
  simp only [embeddedHomogeneousCoordinateProgram, frontierEmbeddedHomogeneousCoordinate,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [padCoefficientWord, List.take_of_length_le (frontierEval_length_le _ _ _)]
  apply padded_eq_of_mk_decode_eq (frontierEval_length_le _ _ _)
    (frontierEval_length_le _ _ _)
  rw [frontierEval_reflect, frontierEval_reflect,
    frontierHomogeneousCoordinate_decode inner m i layer word]

theorem embeddedHomogeneousCoordinateProgram_length_le (z : List Bool) :
    (embeddedHomogeneousCoordinateProgram z).length ≤ (wirePairPrefix z).length := by
  exact frontierEval_length_le _ _ _

theorem embeddedHomogeneousCoordinateProgram_reflect (outer beta inner : List Bool)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (m : ℕ) (v : ExtendedDeBruijnVertex (m * inner.length)) (i : Fin (m + 1)) :
    AdjoinRoot.mk (modulus outer) (decode (embeddedHomogeneousCoordinateProgram
      (wirePair outer (wirePair beta (wirePair inner (wirePair (List.replicate m false)
        (wirePair (List.replicate i.val false)
          (wirePair (List.replicate v.2.val false) (List.ofFn v.1))))))))) =
      AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot
        (homogeneousExtendedEncode (modulus inner) m inner.length v i) := by
  rw [← homogeneousCoordinateProgram_reflect inner m v i]
  simp only [embeddedHomogeneousCoordinateProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierEval_reflect, aeval_def]
  rfl

end BinaryPolynomial
end
end PCP.HarshaSudan
