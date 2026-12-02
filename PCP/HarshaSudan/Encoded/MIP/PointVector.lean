import PCP.HarshaSudan.Encoded.MIP.UniformPointDigit
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic

/-!
# Coefficient words of a selected constraint point

A point of `F^m`, for `F` a field with `2^E` elements, is selected by an index `j < |F|^m` whose
base-`2^E` digits are its coordinates (`selectedPointEquiv`). `selectedPointVectorProgram` computes
the `m` coordinates as consecutive `E`-bit words. It is in `FP`, and
`selectedPointVectorProgram_reflect` identifies the blocks with the coordinates of the point.
The `APPrime` node queries (`PCP.HarshaSudan.Encoded.APPrime.NodeQuery`) use it to write out the
point selected by an index.
-/

namespace PCP.HarshaSudan
section

open Polynomial BinaryPolynomial UniqueGames.DKKMS

/-- The concatenation of the first `n` padded coordinates of the selected point. -/
def selectedPointVectorWords (control : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let lower := wirePairPrefix control
    let rest := wirePairSuffix control
    selectedPointVectorWords control n ++ padCoefficientWord lower.length
      (uniformPointDigitProgram (wirePair lower (wirePair (wirePairPrefix rest)
        (wirePair (List.replicate n false) (wirePairSuffix rest)))))

theorem selectedPointVectorWords_length (control : List Bool) (n : ℕ) :
    (selectedPointVectorWords control n).length = n * (wirePairPrefix control).length := by
  induction n with
  | zero => simp [selectedPointVectorWords]
  | succ n ih =>
    simp [selectedPointVectorWords, ih, Nat.add_mul]

/-- The coordinates of the point selected by `j`: on `pair (pair lower (pair unaryQ unaryJ))
unaryM` it outputs `unaryM.length` consecutive field words, the base-`|q|` digits of `j`. -/
def selectedPointVectorProgram (z : List Bool) : List Bool :=
  selectedPointVectorWords (UniqueGames.DKKMS.wirePairPrefix z)
    (UniqueGames.DKKMS.wirePairSuffix z).length

theorem selectedPointVectorProgram_eq (control m : List Bool) :
    selectedPointVectorProgram (wirePair control m) =
      selectedPointVectorWords control m.length := by
  simp only [selectedPointVectorProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair]

theorem selectedPointVectorWords_eq_flatten (control : List Bool) (n : ℕ) :
    selectedPointVectorWords control n = ((List.range n).map (fun j =>
      padCoefficientWord (wirePairPrefix control).length (uniformPointDigitProgram
        (wirePair (wirePairPrefix control) (wirePair (wirePairPrefix (wirePairSuffix control))
          (wirePair (List.replicate j false) (wirePairSuffix (wirePairSuffix control)))))))).flatten := by
  induction n with
  | zero => simp [selectedPointVectorWords]
  | succ n ih =>
    simp [selectedPointVectorWords, List.range_succ, ih]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem selectedPointVectorProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {lower q rank dimension : α → List Bool}
    (hl : ComputableInPolyTime lower enc encBits) (hq : ComputableInPolyTime q enc encBits)
    (hr : ComputableInPolyTime rank enc encBits) (hm : ComputableInPolyTime dimension enc encBits) :
    ComputableInPolyTime (fun a => selectedPointVectorProgram
      (wirePair (wirePair (lower a) (wirePair (q a) (rank a))) (dimension a))) enc encBits := by
  have ha := fst enc Turing.MultiTapeTM.encUnary
  have hi := (bitsReplicate false).comp (snd enc Turing.MultiTapeTM.encUnary)
  have hd := uniformPointDigitProgram_computableInPolyTime (hl.comp ha) (hq.comp ha) hi (hr.comp ha)
  have hw := length_bits.comp (hl.comp ha)
  have hpad := bitsTakeWithInput (bitsAppend hd ((bitsReplicate false).comp hw)) hw
  have h := flatMapToBitsWithInput
    (f := fun a i => padCoefficientWord (lower a).length (uniformPointDigitProgram
      (UniqueGames.DKKMS.wirePair (lower a)
        (UniqueGames.DKKMS.wirePair (q a)
          (UniqueGames.DKKMS.wirePair (List.replicate i false) (rank a))))))
    (unary_range' (length_bits.comp hm)) (by simpa only [padCoefficientWord_eq_take_append, Function.comp_def] using hpad)
  apply h.of_enc_eq
  intro a
  simp only [selectedPointVectorProgram_eq, selectedPointVectorWords_eq_flatten,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, Function.comp_def, List.flatMap_def]

theorem selectedPointVectorProgram_length_wire (lower q j : List Bool) (m : ℕ) :
    (selectedPointVectorProgram (wirePair (wirePair lower (wirePair q j))
      (List.replicate m false))).length = m * lower.length := by
  simp only [selectedPointVectorProgram_eq, selectedPointVectorWords_length,
    wirePairPrefix_wirePair, List.length_replicate]

theorem selectedPointVectorProgram_block_wire (lower q j : List Bool) (m : ℕ)
    (i : Fin m) :
    frontierFieldSlot lower.length (selectedPointVectorProgram
      (wirePair (wirePair lower (wirePair q j)) (List.replicate m false))) i.val =
      padCoefficientWord lower.length (uniformPointDigitProgram
        (wirePair lower (wirePair q (wirePair (List.replicate i.val false) j)))) := by
  rw [selectedPointVectorProgram_eq]
  simp only [selectedPointVectorWords_eq_flatten,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  let bs := (List.range m).map (fun n => padCoefficientWord lower.length
    (uniformPointDigitProgram
      (wirePair lower (wirePair q (wirePair (List.replicate n false) j)))))
  have hwidth : ∀ b ∈ bs, b.length = lower.length := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨n, _, rfl⟩
    simp
  have hi : i.val < bs.length := by
    simp only [bs, List.length_map, List.length_range]
    exact i.isLt
  simpa only [frontierFieldSlot, Nat.mul_comm lower.length, bs, List.getElem_map,
    List.getElem_range] using take_drop_flatten_of_length lower.length bs hwidth i.val hi

/-- Block `i` of `selectedPointVectorProgram` is the bit word of coordinate `i` of the point
`(selectedPointEquiv fieldBits hcard).symm j`. -/
theorem selectedPointVectorProgram_reflect_wire {F : Type*} [Fintype F]
    {E m : ℕ} (fieldBits : (Fin E → Bool) ≃ F)
    (hcard : Fintype.card F = 2 ^ E)
    (lower q : List Bool) (hlower : lower.length = E)
    (hq : q.length = 2 ^ E)
    (j : Fin (Fintype.card F ^ m)) (i : Fin m) :
    frontierFieldSlot lower.length (selectedPointVectorProgram
      (wirePair (wirePair lower (wirePair q
        (List.replicate j.val true))) (List.replicate m false))) i.val =
      List.ofFn (fieldBits.symm
        ((selectedPointEquiv fieldBits hcard).symm j i)) := by
  cases hlower
  rw [selectedPointVectorProgram_block_wire]
  have heq : ((boolFunIndex lower.length).symm
      ⟨j.val / (2 ^ lower.length) ^ i.val % (2 ^ lower.length),
        Nat.mod_lt _ (pow_pos (by omega) _)⟩) =
      fieldBits.symm ((selectedPointEquiv fieldBits hcard).symm j i) := by
    apply (boolFunIndex lower.length).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    exact (selectedPointEquiv_digit fieldBits hcard j i).symm
  rw [uniformPointDigitProgram_reflect lower q
    (List.replicate i.val false) (List.replicate j.val true)
    (by rw [hq]; exact pow_pos (by decide) _)
    (by rw [hq])]
  simp only [List.length_replicate, hq]
  rw [heq]
  simp [padCoefficientWord]

end
end PCP.HarshaSudan
