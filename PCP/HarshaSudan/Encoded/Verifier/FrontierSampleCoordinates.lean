import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import UniqueGames.DKKMS.WirePairReader
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Read the plane and variety coordinates from the consecutive tape slots after the prefix. -/
def frontierHSSampleCoordinates (r width m : ℕ) (tape : List Bool) : List Bool × List Bool :=
  let start := 3 * m * width
  ((tape.drop start).take (2 * width), (tape.drop (start + 2 * width)).take (r * width))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSSampleCoordinates_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ × List Bool =>
      frontierHSSampleCoordinates r p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encBits))
      (Turing.MultiTapeTM.encPair encBits encBits) := by
  have hw := fst encUnary (Turing.MultiTapeTM.encPair encUnary encBits)
  have hrest := snd encUnary (Turing.MultiTapeTM.encPair encUnary encBits)
  have hm := hrest.fst'
  have ht := hrest.snd'
  have hs := unary_mul' (unary_mul' (const 3) hm) hw
  have htwo := unary_mul' (const 2) hw
  exact (bitsTakeWithInput (bitsDropWithInput ht hs) htwo).prod
    (bitsTakeWithInput (bitsDropWithInput ht (unary_add' hs htwo))
      (unary_mul' (const r) hw))

open UniqueGames.DKKMS in
/-- Read the consistency coordinates from the packed random tape input. -/
def frontierHSSampleCoordinatesWire (r : ℕ) (input : List Bool) : List Bool :=
  let rest := wirePairSuffix input
  let samples := frontierHSSampleCoordinates r (wirePairPrefix input).length
    (wirePairPrefix rest).length (wirePairSuffix rest)
  wirePair samples.1 samples.2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierHSSampleCoordinatesWire_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (frontierHSSampleCoordinatesWire r) encBits encBits := by
  have hl := wirePairPrefix_computableInPolyTime
  have hm := wirePairPrefix_computableInPolyTime.comp wirePairSuffix_computableInPolyTime
  have ht := wirePairSuffix_computableInPolyTime.comp wirePairSuffix_computableInPolyTime
  have samples := (frontierHSSampleCoordinates_computableInPolyTime r).comp
    ((length_bits.comp hl).prod ((length_bits.comp hm).prod ht))
  exact wirePair_computableInPolyTime.comp samples

theorem frontierSampleRange_slot (width : ℕ) (bits : List Bool) (base n j : ℕ) (hj : j < n) :
    frontierFieldSlot width ((bits.drop (base * width)).take (n * width)) j =
      (bits.drop ((base + j) * width)).take width := by
  have hcap : width ≤ n * width - j * width := by
    have h : (j + 1) * width ≤ n * width :=
      Nat.mul_le_mul_right width hj
    rw [Nat.add_mul, one_mul] at h
    omega
  simp only [frontierFieldSlot, Nat.mul_comm width j, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left hcap]
  rw [show base * width + j * width =
    (base + j) * width by ring]

end PCP.HarshaSudan.BinaryPolynomial
