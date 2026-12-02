import PCP.HarshaSudan.Encoded.Verifier.FrontierAlphaVector
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import PCP.HarshaSudan.Encoded.Graph.EmbeddedVector
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.APPrime.Amplification

/-!
# The anchoring correction vector

`hsAlphaCorrectionProgram` computes the scalar correction `(a - v) / Z` of the Harsha–Sudan
anchoring equation over the binary field `𝔽₂[X]/(modulus lower)`, and `hsAlphaVectorProgram` the
whole correction vector, one fixed-width block per coordinate. Both are in `FP`, with `_reflect`
correctness lemmas.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS Polynomial Cslib.AffineDisperser.Li


/-- The scalar correction `(a - v) / Z` of the Harsha–Sudan anchoring equation, on input
`wirePair lower (wirePair a (wirePair v Z))`, computed in characteristic two as `(a + v) * Z⁻¹` modulo
`modulus lower`. -/
def hsAlphaCorrectionProgram (ctrl : List Bool) : List Bool :=
  let lower := wirePairPrefix ctrl
  let a := wirePairPrefix (wirePairSuffix ctrl)
  let v := wirePairPrefix (wirePairSuffix (wirePairSuffix ctrl))
  let Z := wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))
  frontierGraphModularMul lower (polyAdd a v) (frontierModularInverse lower Z)

attribute [local irreducible] frontierGraphModularMul frontierModularInverse

theorem hsAlphaCorrectionProgram_length_le (lower a v Z : List Bool) :
    (hsAlphaCorrectionProgram (wirePair lower (wirePair a (wirePair v Z)))).length ≤
      lower.length := by
  simp only [hsAlphaCorrectionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact frontierGraphModularMul_length_le lower _ _

theorem hsAlphaCorrectionProgram_reflect (lower a v Z : List Bool)
    [Fact (Irreducible (modulus lower))]
    (hdegree : 0 < lower.length)
    (hZ : AdjoinRoot.mk (modulus lower) (decode Z) ≠ 0) :
    AdjoinRoot.mk (modulus lower)
      (decode (hsAlphaCorrectionProgram (wirePair lower (wirePair a (wirePair v Z))))) =
      (AdjoinRoot.mk (modulus lower) (decode a) -
        AdjoinRoot.mk (modulus lower) (decode v)) /
        AdjoinRoot.mk (modulus lower) (decode Z) := by
  let : CharP (AdjoinRoot (modulus lower)) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective') 2
  simp only [hsAlphaCorrectionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierGraphModularMul_reflect, frontierModularInverse_reflect lower Z hdegree hZ,
    div_eq_mul_inv, CharTwo.sub_eq_add]
  rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_add]

/-- Coordinate `cursor` of the correction vector: read coordinate `cursor` (in unary) of the
anchoring point `aFlat` and of the interpolant values `vFlat`, and compute the correction, padded
to the field width. The control word is `wirePair lower (wirePair M (wirePair aFlat (wirePair vFlat Z)))`. -/
def hsAlphaVectorCoordinate (ctrl cursor : List Bool) : List Bool :=
  let lower := wirePairPrefix ctrl
  let rest := wirePairSuffix (wirePairSuffix ctrl)
  let aFlat := wirePairPrefix rest
  let vFlat := wirePairPrefix (wirePairSuffix rest)
  let Z := wirePairSuffix (wirePairSuffix rest)
  let width := List.replicate lower.length false
  let a := tapeFieldSlotProgram (wirePair width
    (wirePair cursor aFlat))
  let v := tapeFieldSlotProgram (wirePair width
    (wirePair cursor vFlat))
  padCoefficientWord lower.length (hsAlphaCorrectionProgram (wirePair lower (wirePair a (wirePair v Z))))

/-- One step of the loop of `hsAlphaVectorProgram`: append the next coordinate of the correction
vector to the output and advance the cursor. -/
def hsAlphaVectorStep (state : List Bool) : List Bool :=
  let ctrl := wirePairPrefix state
  let cursor := wirePairPrefix (wirePairSuffix state)
  let output := wirePairSuffix (wirePairSuffix state)
  wirePair ctrl (wirePair (cursor ++ [true])
    (output ++ hsAlphaVectorCoordinate ctrl cursor))

/-- The correction vector: the `M` coordinates of `hsAlphaVectorCoordinate`, in order, each a
block of the field width. -/
def hsAlphaVectorProgram (ctrl : List Bool) : List Bool :=
  let M := wirePairPrefix (wirePairSuffix ctrl)
  wirePairSuffix (wirePairSuffix ((hsAlphaVectorStep)^[M.length]
    (wirePair ctrl (wirePair [] []))))

attribute [local irreducible] hsAlphaCorrectionProgram tapeFieldSlotProgram

theorem hsAlphaVectorCoordinate_length (ctrl cursor : List Bool) :
    (hsAlphaVectorCoordinate ctrl cursor).length = (wirePairPrefix ctrl).length := by
  simp [hsAlphaVectorCoordinate]

open Cslib.AffineDisperser.Li in
theorem frontierHSAlphaCorrection_pad_eq_legacy (lower a v Z Z' : List Bool)
    (hZ : decode Z = decode Z') :
    padCoefficientWord lower.length (frontierGraphModularMul lower (polyAdd a v) (frontierModularInverse lower Z)) =
      padCoefficientWord lower.length (hsAlphaCorrectionProgram (wirePair lower (wirePair a (wirePair v Z')))) := by
  let lhs := frontierGraphModularMul lower (polyAdd a v) (frontierModularInverse lower Z)
  let rhs := hsAlphaCorrectionProgram (wirePair lower (wirePair a (wirePair v Z')))
  have hl : lhs.length ≤ lower.length := by
    unfold lhs frontierGraphModularMul
    exact frontierRemainder_length_le lower _
  have hr := hsAlphaCorrectionProgram_length_le lower a v Z'
  have hq : AdjoinRoot.mk (modulus lower) (decode lhs) =
      AdjoinRoot.mk (modulus lower) (decode rhs) := by
    simp only [lhs, rhs, hsAlphaCorrectionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      frontierGraphModularMul_reflect, frontierModularInverse_pow, hZ]
  have hd : decode (padCoefficientWord lower.length lhs) = decode (padCoefficientWord lower.length rhs) := by
    rw [decode_padCoefficientWord lower.length lhs hl, decode_padCoefficientWord lower.length rhs hr]
    exact decode_eq_of_mk_eq_of_length hl hr hq
  change padCoefficientWord lower.length lhs = padCoefficientWord lower.length rhs
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) hd
  rw [decode_coeff, decode_coeff, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  cases hleft : (padCoefficientWord lower.length lhs)[i] <;> cases hright : (padCoefficientWord lower.length rhs)[i] <;> simp_all [bit]

theorem hsAlphaVectorIter_value (n : Nat) (ctrl : List Bool) :
    (hsAlphaVectorStep)^[n] (wirePair ctrl (wirePair [] [])) =
      wirePair ctrl (wirePair (List.replicate n true)
        ((List.range n).map (fun i =>
          hsAlphaVectorCoordinate ctrl (List.replicate i true))).flatten) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [hsAlphaVectorStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.range_succ, List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, List.replicate_succ']

theorem frontierHSAlphaVector_eq_legacy (lower a v Z Z' : List Bool) (m : ℕ)
    (hZ : decode Z = decode Z') :
    frontierHSAlphaVector lower a v Z m =
      hsAlphaVectorProgram (wirePair lower (wirePair (List.replicate m false) (wirePair a (wirePair v Z')))) := by
  simp only [frontierHSAlphaVector, hsAlphaVectorProgram, hsAlphaVectorIter_value, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, List.length_replicate, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i _
  have hslot (tape : List Bool) :
      tapeFieldSlotProgram (wirePair (List.replicate lower.length false)
        (wirePair (List.replicate i true) tape)) =
        frontierFieldSlot lower.length tape i := by
    simp only [tapeFieldSlotProgram_eq_wire, wirePairPrefix_wirePair,
      wirePairSuffix_wirePair, List.length_replicate, frontierFieldSlot,
      Nat.mul_comm]
  simp only [hsAlphaVectorCoordinate, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hslot]
  rw [← padCoefficientWord_eq_take_append]
  exact frontierHSAlphaCorrection_pad_eq_legacy lower _ _ Z Z' hZ

theorem hsAlphaVectorProgram_length (ctrl : List Bool) :
    (hsAlphaVectorProgram ctrl).length =
      (wirePairPrefix (wirePairSuffix ctrl)).length * (wirePairPrefix ctrl).length := by
  simp only [hsAlphaVectorProgram, hsAlphaVectorIter_value, wirePairSuffix_wirePair,
    List.length_flatten, List.map_map]
  simp [Function.comp_def, hsAlphaVectorCoordinate_length]

theorem hsAlphaVectorProgram_row (ctrl : List Bool)
    (i : Fin (wirePairPrefix (wirePairSuffix ctrl)).length) :
    frontierFieldSlot (wirePairPrefix ctrl).length
      (hsAlphaVectorProgram ctrl) i.val =
        hsAlphaVectorCoordinate ctrl (List.replicate i.val true) := by
  simp only [hsAlphaVectorProgram, hsAlphaVectorIter_value, wirePairSuffix_wirePair]
  let row := fun j : Nat => hsAlphaVectorCoordinate ctrl (List.replicate j true)
  let bs := (List.range (wirePairPrefix (wirePairSuffix ctrl)).length).map row
  have hw : ∀ b ∈ bs, b.length = (wirePairPrefix ctrl).length := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact hsAlphaVectorCoordinate_length _ _
  have hi : i.val < bs.length := by simp [bs]
  have hb := take_drop_flatten_of_length (wirePairPrefix ctrl).length bs hw i.val hi
  simp only [bs, List.getElem_map, List.getElem_range] at hb
  simpa only [frontierFieldSlot, Nat.mul_comm] using hb

theorem hsAlphaVectorProgram_row_reflect (lower M aFlat vFlat Z : List Bool)
    (i : Fin M.length) [Fact (Irreducible (modulus lower))]
    (hdegree : 0 < lower.length)
    (hZ : AdjoinRoot.mk (modulus lower) (decode Z) ≠ 0) :
    let width := List.replicate lower.length false
    let a := tapeFieldSlotProgram (wirePair width
      (wirePair (List.replicate i.val true) aFlat))
    let v := tapeFieldSlotProgram (wirePair width
      (wirePair (List.replicate i.val true) vFlat))
    AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length
      (hsAlphaVectorProgram (wirePair lower (wirePair M (wirePair aFlat (wirePair vFlat Z)))))
      i.val)) =
      (AdjoinRoot.mk (modulus lower) (decode a) -
        AdjoinRoot.mk (modulus lower) (decode v)) /
          AdjoinRoot.mk (modulus lower) (decode Z) := by
  dsimp only
  have hr := hsAlphaVectorProgram_row
    (wirePair lower (wirePair M (wirePair aFlat (wirePair vFlat Z))))
    (show Fin (wirePairPrefix (wirePairSuffix
      (wirePair lower (wirePair M (wirePair aFlat (wirePair vFlat Z)))))).length from
        ⟨i.val, by simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]; exact i.isLt⟩)
  simp only [wirePairPrefix_wirePair] at hr
  rw [hr]
  simp only [hsAlphaVectorCoordinate, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [decode_padCoefficientWord lower.length _ (hsAlphaCorrectionProgram_length_le lower _ _ Z)]
  exact hsAlphaCorrectionProgram_reflect lower _ _ Z hdegree hZ

end BinaryPolynomial
end
end PCP.HarshaSudan
