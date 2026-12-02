import PCP.HarshaSudan.Encoded.MIP.HomogeneousRow

/-!
# Homogeneous successor vectors as flat coefficient words

For each of the two successors `b : Bool` of the homogeneous Galois graph
(`homogeneousBlockSucc`), `homogeneousMatrixVectorProgram b` computes the image of a vector of
`m + 1` field elements, followed by a zero coordinate, as `m + 2` fixed-width coefficient words.
These are the linear maps of the problem `APPrime` (the paper's `AP'`) of Harsha–Sudan, *Small PCPs
with low query complexity*. The theorem `homogeneousMatrixVectorProgram_reflect`
describes its output.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial UniqueGames.DKKMS

/-- The concatenation of the first `n` padded rows of the image described by `control`. -/
def homogeneousMatrixVectorWords (b : Bool) (control : List Bool) (n : ℕ) : List Bool :=
  let lower := wirePairPrefix control
  let alpha := wirePairPrefix (wirePairSuffix control)
  let m := wirePairPrefix (wirePairSuffix (wirePairSuffix control))
  let flat := wirePairSuffix (wirePairSuffix (wirePairSuffix control))
  (List.range n).flatMap fun j =>
    padCoefficientWord lower.length (homogeneousRowWordProgram b
      (wirePair lower (wirePair alpha (wirePair m (wirePair (List.replicate j false) flat)))))

/-- The padded rows of the homogeneous successor, concatenated in row order. -/
def homogeneousMatrixVectorProgram (b : Bool) (control : List Bool) : List Bool :=
  homogeneousMatrixVectorWords b control ((wirePairPrefix (wirePairSuffix (wirePairSuffix control))).length + 2)

theorem homogeneousMatrixVectorProgram_eq (b : Bool) (control : List Bool) :
    homogeneousMatrixVectorProgram b control =
      homogeneousMatrixVectorWords b control
        ((wirePairPrefix (wirePairSuffix (wirePairSuffix control))).length + 2) :=
  rfl

theorem homogeneousMatrixVectorWords_eq_flatten (b : Bool)
    (control : List Bool) (n : ℕ) :
    homogeneousMatrixVectorWords b control n = ((List.range n).map (fun j =>
      padCoefficientWord (wirePairPrefix control).length (homogeneousRowWordProgram b
        (wirePair (wirePairPrefix control) (wirePair (wirePairPrefix (wirePairSuffix control))
          (wirePair (wirePairPrefix (wirePairSuffix (wirePairSuffix control)))
            (wirePair (List.replicate j false)
              (wirePairSuffix (wirePairSuffix (wirePairSuffix control)))))))))).flatten := by
  simp only [homogeneousMatrixVectorWords, List.flatMap_def]

theorem homogeneousMatrixVectorWords_length (b : Bool) (control : List Bool) (n : ℕ) :
    (homogeneousMatrixVectorWords b control n).length =
      n * (wirePairPrefix control).length := by
  simp [homogeneousMatrixVectorWords_eq_flatten, List.length_flatten, Function.comp_def]


theorem homogeneousMatrixVectorProgram_length (b : Bool)
    (lower alpha flat : List Bool) (m : ℕ) :
    (homogeneousMatrixVectorProgram b
      (wirePair lower (wirePair alpha (wirePair (List.replicate m false) flat)))).length =
        (m + 2) * lower.length := by
  rw [homogeneousMatrixVectorProgram_eq, homogeneousMatrixVectorWords_length]
  simp

theorem homogeneousMatrixVectorProgram_block (b : Bool)
    (lower alpha flat : List Bool) (m : ℕ) (i : Fin (m + 2)) :
    frontierFieldSlot lower.length (homogeneousMatrixVectorProgram b
      (wirePair lower (wirePair alpha (wirePair (List.replicate m false) flat)))) i.val =
      padCoefficientWord lower.length (homogeneousRowWordProgram b
        (wirePair lower (wirePair alpha
          (wirePair (List.replicate m false) (wirePair (List.replicate i.val false) flat))))) := by
  rw [homogeneousMatrixVectorProgram_eq, homogeneousMatrixVectorWords_eq_flatten]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  let bs := (List.range (m + 2)).map (fun j => padCoefficientWord lower.length
    (homogeneousRowWordProgram b
      (wirePair lower (wirePair alpha (wirePair (List.replicate m false)
        (wirePair (List.replicate j false) flat))))))
  have hwidth : ∀ w ∈ bs, w.length = lower.length := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
    simp
  have hi : i.val < bs.length := by
    simp only [bs, List.length_map, List.length_range]
    exact i.isLt
  simpa only [frontierFieldSlot, Nat.mul_comm lower.length, bs, List.getElem_map,
    List.getElem_range] using take_drop_flatten_of_length lower.length bs hwidth i.val hi

/-- Row `i` of `homogeneousMatrixVectorProgram b` decodes to coordinate `i` of
`homogeneousBlockSucc α x b` extended by a final `0`, where `x` is the vector of field elements
stored in `flat`. -/
theorem homogeneousMatrixVectorProgram_reflect (b : Bool)
    (lower alpha flat : List Bool) (m : ℕ) [NeZero m] (i : Fin (m + 2)) :
    let x : Fin (m + 1) → AdjoinRoot (modulus lower) := fun j =>
      AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length flat j.val))
    AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length
      (homogeneousMatrixVectorProgram b
        (wirePair lower (wirePair alpha (wirePair (List.replicate m false) flat)))) i.val)) =
      Fin.snoc (n := m + 1) (α := fun _ => AdjoinRoot (modulus lower))
        (homogeneousBlockSucc
          (AdjoinRoot.mk (modulus lower) (decode alpha)) x b) 0 i := by
  rw [homogeneousMatrixVectorProgram_block,
    decode_padCoefficientWord lower.length _
      (homogeneousRowWordProgram_length_le b lower alpha _ _ flat)]
  exact homogeneousRowWordProgram_reflect b lower alpha flat m i

end BinaryPolynomial
end
end PCP.HarshaSudan
