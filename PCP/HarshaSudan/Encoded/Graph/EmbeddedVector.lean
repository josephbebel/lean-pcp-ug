import PCP.HarshaSudan.Encoded.Graph.EmbeddedHomogeneous
import PCP.HarshaSudan.Encoded.Graph.FrontierVector

/-!
# Embedded Galois graph vectors

`embeddedVectorProgram` computes all coordinates of the embedded image of a Galois graph vertex in
the outer field, one fixed-width block per coordinate. The `_eq`, `_block` and
`_reflect` lemmas describe its output.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial UniqueGames.DKKMS

/-- The concatenation of the first `n` padded coordinates of the embedded vertex described by
`control`. -/
def embeddedVectorWords (control : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => embeddedVectorWords control n ++ padCoefficientWord (wirePairPrefix control).length
      (embeddedHomogeneousCoordinateProgram (wirePair (wirePairPrefix control)
        (wirePair (wirePairPrefix (wirePairSuffix control))
          (wirePair (wirePairPrefix (wirePairSuffix (wirePairSuffix control)))
            (wirePair (wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix control))))
              (wirePair (List.replicate n false)
                (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix control))))))))))

theorem frontierEmbeddedVector_prefix_eq (outer beta inner : List Bool)
    (m layer : ℕ) (word : List Bool) (n : ℕ) :
    (List.range n).flatMap (fun i => frontierEmbeddedHomogeneousCoordinate outer beta inner m i layer word) =
      embeddedVectorWords (wirePair outer (wirePair beta (wirePair inner (wirePair (List.replicate m false)
        (wirePair (List.replicate layer false) word))))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      embeddedVectorWords, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    rw [frontierEmbeddedHomogeneousCoordinate_eq_program]

theorem embeddedVectorWords_length (control : List Bool) (n : ℕ) :
    (embeddedVectorWords control n).length = n * (wirePairPrefix control).length := by
  induction n with
  | zero => simp [embeddedVectorWords]
  | succ n ih => simp [embeddedVectorWords, ih, Nat.add_mul]

/-- Concatenate the padded coordinates of the graph vector. -/
def embeddedVectorProgram (control : List Bool) : List Bool :=
  embeddedVectorWords control ((wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix control)))).length + 1)

theorem embeddedVectorProgram_eq (control : List Bool) :
    embeddedVectorProgram control =
      embeddedVectorWords control ((wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix control)))).length + 1) :=
  rfl

theorem embeddedVectorWords_eq_flatten (control : List Bool) (n : ℕ) :
    embeddedVectorWords control n = ((List.range n).map (fun j =>
      padCoefficientWord (wirePairPrefix control).length (embeddedHomogeneousCoordinateProgram (wirePair (wirePairPrefix control)
        (wirePair (wirePairPrefix (wirePairSuffix control))
          (wirePair (wirePairPrefix (wirePairSuffix (wirePairSuffix control)))
            (wirePair (wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix control))))
              (wirePair (List.replicate j false)
                (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix control)))))))))))).flatten := by
  induction n with
  | zero => simp [embeddedVectorWords]
  | succ n ih =>
    simp [embeddedVectorWords, List.range_succ, ih]

theorem embeddedVectorProgram_block (outer beta inner : List Bool) (m : ℕ)
    (v : ExtendedDeBruijnVertex (m * inner.length)) (i : Fin (m + 1)) :
    let control := wirePair outer (wirePair beta (wirePair inner (wirePair (List.replicate m false)
      (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))
    ((embeddedVectorProgram control).drop (i.val * outer.length)).take outer.length =
      padCoefficientWord outer.length (embeddedHomogeneousCoordinateProgram (wirePair outer (wirePair beta
        (wirePair inner (wirePair (List.replicate m false) (wirePair (List.replicate i.val false)
          (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))))) := by
  dsimp only
  rw [embeddedVectorProgram_eq, embeddedVectorWords_eq_flatten]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  let bs := (List.range (m + 1)).map (fun j => padCoefficientWord outer.length
    (embeddedHomogeneousCoordinateProgram (wirePair outer (wirePair beta
      (wirePair inner (wirePair (List.replicate m false) (wirePair (List.replicate j false)
        (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))))))
  have hwidth : ∀ b ∈ bs, b.length = outer.length := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    simp
  have hi : i.val < bs.length := by
    simp only [bs, List.length_map, List.length_range]
    exact i.isLt
  have hblock := take_drop_flatten_of_length outer.length bs hwidth i.val hi
  simp only [bs, List.getElem_map, List.getElem_range] at hblock
  exact hblock

theorem embeddedVectorProgram_length (outer beta inner : List Bool) (m : ℕ)
    (layer bits : List Bool) :
    (embeddedVectorProgram (wirePair outer (wirePair beta (wirePair inner
      (wirePair (List.replicate m false) (wirePair layer bits)))))).length =
        (m + 1) * outer.length := by
  rw [embeddedVectorProgram_eq, embeddedVectorWords_length]
  simp

/-- Coordinate `i` of `embeddedVectorProgram` decodes to the image of coordinate `i` of the
homogeneous extended encoding of `v` under the embedding of the inner field into the outer field
that sends the root to `beta`. -/
theorem embeddedVectorProgram_reflect (outer beta inner : List Bool)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (m : ℕ) (v : ExtendedDeBruijnVertex (m * inner.length)) (i : Fin (m + 1)) :
    let control := wirePair outer (wirePair beta (wirePair inner (wirePair (List.replicate m false)
      (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))
    AdjoinRoot.mk (modulus outer) (decode
      (((embeddedVectorProgram control).drop (i.val * outer.length)).take outer.length)) =
      AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot
        (homogeneousExtendedEncode (modulus inner) m inner.length v i) := by
  dsimp only
  rw [embeddedVectorProgram_block, decode_padCoefficientWord]
  · exact embeddedHomogeneousCoordinateProgram_reflect outer beta inner hroot m v i
  · have h := embeddedHomogeneousCoordinateProgram_length_le (wirePair outer (wirePair beta
      (wirePair inner (wirePair (List.replicate m false) (wirePair (List.replicate i.val false)
        (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))))
    simp only [wirePairPrefix_wirePair] at h
    exact h

end BinaryPolynomial
end
end PCP.HarshaSudan
