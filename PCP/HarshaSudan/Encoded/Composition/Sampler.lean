import PCP.HarshaSudan.Encoded.Composition.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

/-!
# The composed sampler as a word program

`primeComposedSamplerProgram` reads a random tape of length `⌈log₂ N⌉ + t`, where `N` is the
number of composed samples, reduces the tape's value modulo `N` and decodes the resulting rank with
`frontierComposedDecode`. It is computable in polynomial time in Frontier. On valid parameters its output is the code of the sample
drawn by `primeComposedSampler` (`primeComposedSamplerProgram_eq`), so every event has probability
at most its probability under the uniform sample plus `1/2^t`
(`primeComposedSamplerProgram_eventProb`). `primeComposedRandomnessProgram` computes the tape
length `⌈log₂ N⌉ + t` in unary.
-/

namespace PCP.HarshaSudan
open AroraSudan
open UniqueGames.DKKMS


theorem primeComposedRankValue_tape {q m r r₂ p a₂ cap : ℕ} [Fact q.Prime]
    (hk : a₂+p < q) (hc : primeComposedSampleCount q m r r₂ p a₂ ≤ cap) (t : ℕ)
    (R : RandTape (Nat.clog 2 (primeComposedSampleCount q m r r₂ p a₂)+t)) :
    primeComposedRankValue p a₂ t q m r r₂ cap (List.ofFn R) =
      (primeTapeRankEquiv _ R).val%primeComposedSampleCount q m r r₂ p a₂ := by
  have hM : 2^t*2^(Nat.clog 2 (primeComposedSampleCount q m r r₂ p a₂)) =
      2^(Nat.clog 2 (primeComposedSampleCount q m r r₂ p a₂)+t) := by
    rw [pow_add, Nat.mul_comm]
  have hbits : (List.ofFn R).foldr Nat.bit 0 <
      2^(Nat.clog 2 (primeComposedSampleCount q m r r₂ p a₂)+t) := by
    simpa only [List.length_ofFn] using Nat.foldr_bit_lt (List.ofFn R)
  simp only [primeComposedRankValue, primeComposedCountValue_eq hk hc,
    hM, min_eq_left hbits.le]
  rw [primeTapeRankEquiv_val]

/-- The composed sampler on `wirePair config tape`, where
`config = wirePair qword (wirePair mword (wirePair outerWidth (wirePair innerWidth cap)))` gives in unary the field
size, the dimension, the two random-string lengths and a cap on the number of samples. It decodes
the rank `primeComposedRankValue` of the tape into the code of a composed sample. -/
def primeComposedSamplerProgram (p a₂ t : ℕ) (bits : List Bool) : List Bool :=
  frontierComposedSampler p a₂ t (wirePairPrefix bits) (wirePairSuffix bits)

open UniqueGames.DKKMS in
theorem frontierComposedSampler_eq_program (p a₂ t : ℕ) (config tape : List Bool) :
    frontierComposedSampler p a₂ t config tape =
      primeComposedSamplerProgram p a₂ t (wirePair config tape) := by
  simp only [primeComposedSamplerProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem primeComposedSamplerProgram_computableInPolyTime (p a₂ t : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      primeComposedSamplerProgram p a₂ t (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits :=
  (frontierComposedSampler_computableInPolyTime p a₂ t).of_enc_eq fun x =>
    congrArg encBits (frontierComposedSampler_eq_program p a₂ t x.1 x.2).symm


theorem primeComposedSamplerProgram_eq {q m r r₂ p a₂ : ℕ} [Fact q.Prime]
    (hk : a₂+p < q) (t : ℕ) (qword mword rword r₂word cap : List Bool)
    (hq : qword.length = q) (hm : mword.length = m) (hr : rword.length = r)
    (hr₂ : r₂word.length = r₂) (hc : primeComposedSampleCount q m r r₂ p a₂ ≤ cap.length)
    (R : RandTape (Nat.clog 2 (primeComposedSampleCount q m r r₂ p a₂)+t)) :
    primeComposedSamplerProgram p a₂ t
        (wirePair (wirePair qword (wirePair mword (wirePair rword (wirePair r₂word cap)))) (List.ofFn R)) =
      primeComposedSampleBits (primeComposedSampler q m r r₂ p a₂ t hk R) := by
  simp only [primeComposedSamplerProgram, frontierComposedSampler,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, hq, hm, hr, hr₂]
  rw [primeComposedRankValue_tape hk hc t]
  have hN : 0 < primeComposedSampleCount q m r r₂ p a₂ :=
    (Nat.two_pow_pos r).trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans
      (primeComposedPower_le_count q m r r₂ p a₂ hk)))
  exact primeComposedDecodeValue_eq hk hc
    ⟨(primeTapeRankEquiv _ R).val%primeComposedSampleCount q m r r₂ p a₂, Nat.mod_lt _ hN⟩

theorem primeComposedSamplerProgram_eventProb {q m r r₂ p a₂ : ℕ} [Fact q.Prime]
    (hk : a₂+p < q) (t : ℕ) (qword mword rword r₂word cap : List Bool)
    (hq : qword.length = q) (hm : mword.length = m) (hr : rword.length = r)
    (hr₂ : r₂word.length = r₂) (hc : primeComposedSampleCount q m r r₂ p a₂ ≤ cap.length)
    (E : List Bool → Prop) :
    Probability.eventProb (fun R : RandTape
        (Nat.clog 2 (primeComposedSampleCount q m r r₂ p a₂)+t) =>
      E (primeComposedSamplerProgram p a₂ t
        (wirePair (wirePair qword (wirePair mword (wirePair rword (wirePair r₂word cap)))) (List.ofFn R)))) ≤
      Probability.eventProb (fun s : ComposedSample (ZMod q) m r r₂ p a₂ =>
        E (primeComposedSampleBits s))+(1 : ℝ)/2^t := by
  simp_rw [primeComposedSamplerProgram_eq hk t qword mword rword r₂word cap hq hm hr hr₂ hc]
  exact primeComposedSampler_eventProb q m r r₂ p a₂ t hk (fun s => E (primeComposedSampleBits s))

/-- The tape length `⌈log₂ N⌉ + t` of the composed sampler, in unary, computed from the same
`config` word, where `N` is the capped sample count. -/
def primeComposedRandomnessProgram (p a₂ t : ℕ) (config : List Bool) : List Bool :=
  List.replicate (frontierComposedRandomnessWidth p a₂ t config) false


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem primeComposedRandomnessProgram_length_computableInPolyTime (p a₂ t : ℕ) :
    ComputableInPolyTime (fun config => (primeComposedRandomnessProgram p a₂ t config).length)
      encBits Turing.MultiTapeTM.encUnary :=
  (frontierComposedRandomnessWidth_computableInPolyTime p a₂ t).of_enc_eq fun _ => by
    simp only [primeComposedRandomnessProgram, List.length_replicate]


theorem primeComposedRandomnessProgram_length {q m r r₂ p a₂ : ℕ} [Fact q.Prime]
    (hk : a₂+p < q) (t : ℕ) (qword mword rword r₂word cap : List Bool)
    (hq : qword.length = q) (hm : mword.length = m) (hr : rword.length = r)
    (hr₂ : r₂word.length = r₂) (hc : primeComposedSampleCount q m r r₂ p a₂ ≤ cap.length) :
    (primeComposedRandomnessProgram p a₂ t
      (wirePair qword (wirePair mword (wirePair rword (wirePair r₂word cap))))).length =
        Nat.clog 2 (primeComposedSampleCount q m r r₂ p a₂)+t := by
  simp only [primeComposedRandomnessProgram, frontierComposedRandomnessWidth,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, hq, hm, hr, hr₂,
    List.length_replicate, primeComposedCountValue_eq hk hc]

end PCP.HarshaSudan
