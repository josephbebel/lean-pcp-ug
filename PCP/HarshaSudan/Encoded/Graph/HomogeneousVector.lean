import PCP.HarshaSudan.Encoded.Graph.GaloisProgram

/-!
# Homogeneous Galois graph vectors

`homogeneousVectorProgram` computes all homogeneous coordinates of a Galois graph vertex over the
inner field, one block per coordinate. The `_eq`, `_block` and `_reflect`
lemmas describe its output.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial UniqueGames.DKKMS
/-- Fit a coefficient word to a fixed-width slot, padding on the high end with zeros. -/
def padCoefficientWord (width : ℕ) (word : List Bool) : List Bool :=
  word.take width ++ List.replicate (width - word.length) false

@[simp] theorem padCoefficientWord_length (width : ℕ) (word : List Bool) :
    (padCoefficientWord width word).length = width := by
  simp [padCoefficientWord]
  omega

theorem padCoefficientWord_eq_take_append (width : ℕ) (word : List Bool) :
    padCoefficientWord width word = (word ++ List.replicate width false).take width := by
  rw [padCoefficientWord, List.take_append, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le _ _)]

theorem padCoefficientWord_eq_append (width : ℕ) (word : List Bool)
    (h : word.length ≤ width) :
    padCoefficientWord width word = word ++ List.replicate (width - word.length) false := by
  rw [padCoefficientWord, List.take_of_length_le h]

theorem decode_padCoefficientWord (width : ℕ) (word : List Bool)
    (h : word.length ≤ width) : decode (padCoefficientWord width word) = decode word := by
  rw [padCoefficientWord_eq_append width word h, decode_append, decode_zero_run]
  simp

theorem take_drop_flatten_of_length {α : Type*} (width : ℕ) (blocks : List (List α))
    (h : ∀ b ∈ blocks, b.length = width) (i : ℕ) (hi : i < blocks.length) :
    ((blocks.flatten.drop (i * width)).take width) = blocks[i] := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons b blocks ih =>
    have hb := h b (by simp)
    cases i with
    | zero => simp [← hb]
    | succ i =>
      simp only [List.flatten_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [Nat.add_comm (i * width) width, ← hb, ← List.drop_drop, List.drop_left, hb]
      exact ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) i (by simpa using hi)


/-- The concatenation of the first `n` padded homogeneous coordinates of the vertex described by
`control`. -/
def homogeneousVectorWords (control : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => homogeneousVectorWords control n ++ padCoefficientWord (wirePairPrefix control).length
      (homogeneousCoordinateProgram (wirePair (wirePairPrefix control)
        (wirePair (wirePairPrefix (wirePairSuffix control))
          (wirePair (List.replicate n false) (wirePairSuffix (wirePairSuffix control))))))

theorem homogeneousVectorWords_length (control : List Bool) (n : ℕ) :
    (homogeneousVectorWords control n).length = n * (wirePairPrefix control).length := by
  induction n with
  | zero => simp [homogeneousVectorWords]
  | succ n ih => simp [homogeneousVectorWords, ih, Nat.add_mul]

/-- Concatenate the padded coordinates of the graph vector. -/
def homogeneousVectorProgram (control : List Bool) : List Bool :=
  homogeneousVectorWords control ((wirePairPrefix (wirePairSuffix control)).length + 1)

theorem homogeneousVectorProgram_eq (control : List Bool) :
    homogeneousVectorProgram control =
      homogeneousVectorWords control ((wirePairPrefix (wirePairSuffix control)).length + 1) :=
  rfl

theorem homogeneousVectorWords_eq_flatten (control : List Bool) (n : ℕ) :
    homogeneousVectorWords control n = ((List.range n).map (fun j =>
      padCoefficientWord (wirePairPrefix control).length (homogeneousCoordinateProgram (wirePair (wirePairPrefix control)
        (wirePair (wirePairPrefix (wirePairSuffix control))
          (wirePair (List.replicate j false) (wirePairSuffix (wirePairSuffix control)))))))).flatten := by
  induction n with
  | zero => simp [homogeneousVectorWords]
  | succ n ih =>
    simp [homogeneousVectorWords, List.range_succ, ih]

theorem homogeneousVectorProgram_block (lower : List Bool) (m : ℕ)
    (v : ExtendedDeBruijnVertex (m * lower.length)) (i : Fin (m + 1)) :
    (List.drop (i.val * lower.length) (homogeneousVectorProgram (wirePair lower
      (wirePair (List.replicate m false) (wirePair (List.replicate v.2.val false)
        (List.ofFn v.1)))))).take lower.length =
      padCoefficientWord lower.length (homogeneousVertexWord lower m v i) := by
  rw [homogeneousVectorProgram_eq, homogeneousVectorWords_eq_flatten]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  let bs := (List.range (m + 1)).map (fun j => padCoefficientWord lower.length
    (homogeneousCoordinateProgram (wirePair lower (wirePair (List.replicate m false)
      (wirePair (List.replicate j false) (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))))
  have hwidth : ∀ b ∈ bs, b.length = lower.length := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    simp
  have hi : i.val < bs.length := by
    simp only [bs, List.length_map, List.length_range]
    exact i.isLt
  have hblock := take_drop_flatten_of_length lower.length bs hwidth i.val hi
  simp only [bs, List.getElem_map, List.getElem_range] at hblock
  exact hblock

theorem homogeneousVectorProgram_length (lower : List Bool) (m : ℕ)
    (layer bits : List Bool) :
    (homogeneousVectorProgram (wirePair lower (wirePair (List.replicate m false)
      (wirePair layer bits)))).length = (m + 1) * lower.length := by
  rw [homogeneousVectorProgram_eq, homogeneousVectorWords_length]
  simp

/-- Coordinate `i` of `homogeneousVectorProgram` decodes to coordinate `i` of the homogeneous
extended encoding `homogeneousExtendedEncode` of `v`. -/
theorem homogeneousVectorProgram_reflect (lower : List Bool) (m : ℕ)
    (v : ExtendedDeBruijnVertex (m * lower.length)) (i : Fin (m + 1)) :
    AdjoinRoot.mk (modulus lower) (decode
      ((List.drop (i.val * lower.length) (homogeneousVectorProgram (wirePair lower
        (wirePair (List.replicate m false) (wirePair (List.replicate v.2.val false)
          (List.ofFn v.1)))))).take lower.length)) =
      homogeneousExtendedEncode (modulus lower) m lower.length v i := by
  rw [homogeneousVectorProgram_block,
    decode_padCoefficientWord lower.length _ (homogeneousVertexWord_length_le lower m v i)]
  exact homogeneousVertexWord_reflect lower m v i

end BinaryPolynomial
end
end PCP.HarshaSudan
