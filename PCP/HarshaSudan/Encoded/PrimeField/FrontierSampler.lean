import PCP.HarshaSudan.Encoded.PrimeField.FrontierInterpolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

namespace PCP.HarshaSudan

/-- The number of sample points, `max 1 (min ((max 2 q)^m) cap)`. The cap bounds it on every
input; when `q` is prime and `q^m ≤ cap` it equals `q^m`. -/
def primeSampleCount (q m cap : ℕ) : ℕ := max 1 (min ((max 2 q)^m) cap)

/-- The sampled rank: the little-endian value of the tape, capped at `2^t * 2^⌈log₂ n⌉`, reduced
modulo the number `n = primeSampleCount q m cap` of sample points. -/
def primeSamplerRankValue (t q m cap : ℕ) (tape : List Bool) : ℕ :=
  let n := primeSampleCount q m cap
  let M := 2^t*2^(Nat.clog 2 n)
  min (tape.foldr Nat.bit 0) M % n

/-- The code of the point of `(ZMod q)^m` with rank `rank`: its `i`-th entry is the `i`-th base-`q`
digit of `rank`, written with `frontierPrimeEncodeValue`. -/
def frontierPrimeRankVectorBits (q m rank : ℕ) : List Bool :=
  (List.range m).flatMap fun i =>
    frontierPrimeEncodeValue q (primeQuotientValue (max 2 q) rank i % max 2 q)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeRankVectorBits_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q m rank : α → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime rank enc encNat) :
    ComputableInPolyTime (fun x => frontierPrimeRankVectorBits (q x) (m x) (rank x)) enc encBits := by
  have hx := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hq' := hq.comp hx
  have hQ := unary_to_binary.comp (unary_max' (const 2) hq')
  have hdigit := binary_mod' (binary_div' (hr.comp hx) (binary_pow' hQ hi)) hQ
  have h := flatMapToBitsWithInput
    (f := fun x i => frontierPrimeEncodeValue (q x) ((rank x / (max 2 (q x)) ^ i) % max 2 (q x)))
    (unary_range' hm) (frontierPrimeEncodeValue_computableInPolyTime hq' hdigit)
  simpa only [frontierPrimeRankVectorBits, primeQuotientValue_eq] using h

/-- Sample the encoded point at the tape's rank in the capped grid. -/
def frontierPrimePointSampler (t : ℕ) (q m cap tape : List Bool) : List Bool :=
  frontierPrimeRankVectorBits q.length m.length
    (primeSamplerRankValue t q.length m.length cap.length tape)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimePointSampler_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (t : ℕ) {q m cap tape : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits)
    (hm : ComputableInPolyTime m enc encBits)
    (hc : ComputableInPolyTime cap enc encBits)
    (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime (fun x => frontierPrimePointSampler t
      (q x) (m x) (cap x) (tape x)) enc encBits := by
  have hfield := length_bits.comp hq
  have hdim := length_bits.comp hm
  have hQ := unary_to_binary.comp (unary_max' (const 2) hfield)
  have hn := unary_to_binary.comp (unary_max' (const 1)
    (binary_min_unary' (length_bits.comp hc) (binary_pow' hQ hdim)))
  have hbound := binary_mul' (const (2 ^ t)) (binary_pow' (const 2) (binary_clog_two.comp hn))
  have hr := binary_mod' (binary_min' (bitsToNat.comp ht) hbound) hn
  simpa only [frontierPrimePointSampler, frontierPrimeRankVectorBits, primeSamplerRankValue,
    primeSampleCount, Function.comp_def, min_comm,
    Turing.MultiTapeTM.ofBits] using frontierPrimeRankVectorBits_computableInPolyTime hfield hdim hr

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeSamplerRandomnessWidth_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (t : ℕ) {q m cap : α → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hc : ComputableInPolyTime cap enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun x => Nat.clog 2 (primeSampleCount (q x) (m x) (cap x)) + t)
      enc Turing.MultiTapeTM.encUnary := by
  have hQ := unary_to_binary.comp (unary_max' (const 2) hq)
  have hn := unary_max' (const 1) (binary_min_unary' hc (binary_pow' hQ hm))
  simpa only [primeSampleCount, Function.comp_def, min_comm] using
    unary_add' (binary_clog_two.comp (unary_to_binary.comp hn)) (const t)

end PCP.HarshaSudan
