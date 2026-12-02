import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.MIP.PlanePointVector
import PCP.HarshaSudan.Encoded.Verifier.FrontierSampleCoordinates
import UniqueGames.DKKMS.WirePair

/-!
# Reading the consistency coordinates from the random tape

The random tape of the Harsha–Sudan verifier consists of `3 * m + 2 + r` field slots of width
`lower.length`. `hsSampleCoordinatesProgram` reads the two plane coordinates (slots `3m`, `3m + 1`)
and the `r` variety coordinates (slots `3m + 2, …`) used by the point–polynomial consistency check.
It runs in polynomial time, and the `_reflect` lemmas identify its output blocks with the corresponding
components of `fullMIPCoeffTapeEquiv`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open UniqueGames.DKKMS

/-- On input `wirePair lower (wirePair m tape)`, the wirePair of tape segments holding the two plane
coordinates and the `r` variety coordinates, which start after the first `3 * m.length` field
slots of `tape`. -/
def hsSampleCoordinatesProgram (r : ℕ) (z : List Bool) : List Bool :=
  let lower := UniqueGames.DKKMS.wirePairPrefix z
  let m := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix z)
  let tape := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z)
  let start := 3 * m.length * lower.length
  UniqueGames.DKKMS.wirePair ((tape.drop start).take (2 * lower.length))
    ((tape.drop (start + 2 * lower.length)).take (r * lower.length))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem hsSampleCoordinatesProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (r : ℕ) {lower m tape : α → List Bool}
    (hl : ComputableInPolyTime lower enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime (fun a => hsSampleCoordinatesProgram r
      (wirePair (lower a) (wirePair (m a) (tape a)))) enc encBits := by
  have hw := length_bits.comp hl
  have hstart := unary_mul' (unary_mul' (const 3) (length_bits.comp hm)) hw
  have htwo := unary_mul' (const 2) hw
  have hplane := bitsTakeWithInput (bitsDropWithInput ht hstart) htwo
  have hvariety := bitsTakeWithInput (bitsDropWithInput ht (unary_add' hstart htwo))
    (unary_mul' (const r) hw)
  simpa only [hsSampleCoordinatesProgram, Function.comp_def, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair] using wirePair_computableInPolyTime.comp (hplane.prod hvariety)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
/-- Read the consistency coordinates directly from the encoded random tape packet. -/
theorem hsSampleCoordinatesWire_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (hsSampleCoordinatesProgram r) encBits encBits := by
  exact (frontierHSSampleCoordinatesWire_computableInPolyTime r).of_enc_eq fun _ => rfl

theorem hsSampleCoordinatesProgram_plane_block (lower : List Bool) (m r : ℕ)
    (R : RandTape (lower.length * (3 * m + 2 + r))) (i : Fin 2) :
    frontierFieldSlot lower.length
      (wirePairPrefix (hsSampleCoordinatesProgram r
        (wirePair lower (wirePair (List.replicate m false) (List.ofFn R))))) i.val =
      List.ofFn (mipTapeSlots lower.length (3 * m + 2 + r) R
        ⟨3 * m + i.val, by omega⟩) := by
  simp only [hsSampleCoordinatesProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]
  rw [frontierSampleRange_slot lower.length (List.ofFn R) (3 * m) 2 i.val i.isLt]
  have hslot := tapeFieldSlotProgram_reflect_wire R ⟨3 * m + i.val, by omega⟩
  simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair,
    List.length_replicate] at hslot
  exact hslot

theorem hsSampleCoordinatesProgram_variety_block (lower : List Bool) (m r : ℕ)
    (R : RandTape (lower.length * (3 * m + 2 + r))) (i : Fin r) :
    frontierFieldSlot lower.length
      (wirePairSuffix (hsSampleCoordinatesProgram r
        (wirePair lower (wirePair (List.replicate m false) (List.ofFn R))))) i.val =
      List.ofFn (mipTapeSlots lower.length (3 * m + 2 + r) R
        ⟨3 * m + 2 + i.val, by omega⟩) := by
  simp only [hsSampleCoordinatesProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]
  have hstart : 3 * m * lower.length + 2 * lower.length =
      (3 * m + 2) * lower.length := by ring
  rw [hstart, frontierSampleRange_slot lower.length (List.ofFn R) (3 * m + 2) r i.val i.isLt]
  have hslot := tapeFieldSlotProgram_reflect_wire R ⟨3 * m + 2 + i.val, by omega⟩
  simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair,
    List.length_replicate] at hslot
  exact hslot


/-- Block `i` of the plane part of `hsSampleCoordinatesProgram` decodes to plane coordinate `i`
of the random tape. -/
theorem hsSampleCoordinatesProgram_plane_reflect (lower : List Bool) (m r : ℕ)
    [Fact (Irreducible (modulus lower))]
    (R : RandTape (lower.length * (3 * m + 2 + r))) (i : Fin 2) :
    AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length
      (wirePairPrefix (hsSampleCoordinatesProgram r
        (wirePair lower (wirePair (List.replicate m false) (List.ofFn R))))) i.val)) =
      (fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
        (modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).1.2 i := by
  let v : Fin (3 * m + 2 + r) → AdjoinRoot (modulus lower) := fun j =>
    quotientCoeffEquiv (modulus lower) lower.length (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
      (mipTapeSlots lower.length (3 * m + 2 + r) R j)
  change AdjoinRoot.mk (modulus lower) (decode _) =
    (fullMIPCoordinateEquiv (AdjoinRoot (modulus lower)) m r v).1.2 i
  rw [hsSampleCoordinatesProgram_plane_block, fullMIPCoordinateEquiv_t]
  rfl

/-- Block `i` of the variety part of `hsSampleCoordinatesProgram` decodes to variety coordinate
`i` of the random tape. -/
theorem hsSampleCoordinatesProgram_variety_reflect (lower : List Bool) (m r : ℕ)
    [Fact (Irreducible (modulus lower))]
    (R : RandTape (lower.length * (3 * m + 2 + r))) (i : Fin r) :
    AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length
      (wirePairSuffix (hsSampleCoordinatesProgram r
        (wirePair lower (wirePair (List.replicate m false) (List.ofFn R))))) i.val)) =
      (fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
        (modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).2 i := by
  let v : Fin (3 * m + 2 + r) → AdjoinRoot (modulus lower) := fun j =>
    quotientCoeffEquiv (modulus lower) lower.length (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
      (mipTapeSlots lower.length (3 * m + 2 + r) R j)
  change AdjoinRoot.mk (modulus lower) (decode _) =
    (fullMIPCoordinateEquiv (AdjoinRoot (modulus lower)) m r v).2 i
  rw [hsSampleCoordinatesProgram_variety_block, fullMIPCoordinateEquiv_z]
  rfl

theorem hsSampleCoordinatesProgram_length (lower : List Bool) (m r : ℕ)
    (R : RandTape (lower.length * (3 * m + 2 + r))) :
    let output := hsSampleCoordinatesProgram r
      (wirePair lower (wirePair (List.replicate m false) (List.ofFn R)))
    (wirePairPrefix output).length = 2 * lower.length ∧
      (wirePairSuffix output).length = r * lower.length := by
  simp only [hsSampleCoordinatesProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, List.length_take, List.length_drop, List.length_ofFn]
  have htotal : lower.length * (3 * m + 2 + r) =
      3 * m * lower.length + 2 * lower.length + r * lower.length := by ring
  rw [htotal]
  constructor <;> omega

theorem frontierSampleSlots_flatten (width : ℕ) (output : List Bool) (n : ℕ)
    (hlen : output.length = n * width) :
    (List.ofFn (fun j : Fin n => frontierFieldSlot width output j.val)).flatten = output := by
  let tape : RandTape (width * n) := fun i => output.getD i.val false
  have hlen' : output.length = width * n := by rw [hlen, Nat.mul_comm]
  have hrepr : List.ofFn tape = output := by
    apply List.ext_getElem
    · simp [hlen']
    · intro i hi hi'
      simp [tape, List.getD, hi']
  have hslot (j : Fin n) :
      List.ofFn (mipTapeSlots width n tape j) = frontierFieldSlot width output j.val := by
    have h := tapeFieldSlotProgram_reflect_wire tape j
    rw [hrepr] at h
    simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
      UniqueGames.DKKMS.wirePairSuffix_wirePair,
      List.length_replicate] at h
    simpa only [frontierFieldSlot, Nat.mul_comm width j.val] using h.symm
  have hflat : List.ofFn tape =
      (List.ofFn (fun j : Fin n => List.ofFn (mipTapeSlots width n tape j))).flatten := by
    rw [List.ofFn_mul']
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    apply congrArg List.ofFn
    funext i
    rw [mipTapeSlots_apply]
    congr 1
    apply Fin.ext
    simp [Nat.mul_comm]
  rw [hrepr] at hflat
  simp only [hslot] at hflat
  exact hflat.symm

end BinaryPolynomial
end
end PCP.HarshaSudan
