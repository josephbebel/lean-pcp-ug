import PCP.HarshaSudan.Encoded.PrimeField.Indicator
import UniqueGames.DKKMS.WirePair
import PCP.HarshaSudan.Encoded.PrimeField.FrontierSampler
import PCP.HarshaSudan.AroraSafra.PointSampler
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-!
# A polynomial-time uniform point sampler for `(ZMod q)^m`

`primePointSamplerProgram` reads a random tape of `⌈log₂ q^m⌉ + t` bits, takes its
little-endian value modulo `q^m`, and outputs the point of `(ZMod q)^m` whose base-`q` digits
are that rank, as fixed-width field words. The `t` extra bits keep the deviation from uniform
small. On well-formed input this is exactly `primePointSampler` (`primePointSamplerProgram_zmod`).
The program also takes a cap `cap ≥ q^m` in unary, which bounds the running time on all inputs.
-/

namespace PCP.HarshaSudan
open AroraSudan UniqueGames.DKKMS




theorem primeSamplerRankValue_tape {q m cap : ℕ} [Fact q.Prime] (t : ℕ)
    (hcap : q^m ≤ cap) (R : RandTape (Nat.clog 2 (q^m)+t)) :
    primeSamplerRankValue t q m cap (List.ofFn R) =
      (primeTapeRankEquiv _ R).val%(q^m) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hn : 1 ≤ q^m := by have hh : 0 < q^m := pow_pos (by omega) m; omega
  have hcount : primeSampleCount q m cap = q^m := by
    simp only [primeSampleCount, max_eq_right hq, min_eq_left hcap, max_eq_right hn]
  have hM : 2^t*2^(Nat.clog 2 (q^m)) = 2^(Nat.clog 2 (q^m)+t) := by
    rw [pow_add, Nat.mul_comm]
  have hbits : (List.ofFn R).foldr Nat.bit 0 < 2^(Nat.clog 2 (q^m)+t) := by
    simpa only [List.length_ofFn] using Nat.foldr_bit_lt (List.ofFn R)
  simp only [primeSamplerRankValue, hcount, hM, min_eq_left hbits.le]
  rw [primeTapeRankEquiv_val]

/-- The randomness length `⌈log₂ n⌉ + t` (in unary) for `n = primeSampleCount q m cap`, from the
input `wirePair q (wirePair m cap)`. -/
def primeSamplerRandomnessProgram (t : ℕ) (z : List Bool) : List Bool :=
  let n := primeSampleCount (wirePairPrefix z).length
    (wirePairPrefix (wirePairSuffix z)).length (wirePairSuffix (wirePairSuffix z)).length
  List.replicate (Nat.clog 2 n+t) false



theorem primeSamplerRandomnessProgram_length {q m : ℕ} [Fact q.Prime] (t : ℕ)
    (qword mword cap : List Bool) (hq : qword.length = q) (hm : mword.length = m)
    (hcap : q^m ≤ cap.length) :
    (primeSamplerRandomnessProgram t (wirePair qword (wirePair mword cap))).length = Nat.clog 2 (q^m)+t := by
  have hn : 1 ≤ q^m := by have hh : 0 < q^m := pow_pos (NeZero.pos q) m; omega
  simp only [primeSamplerRandomnessProgram, primeSampleCount, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, hq, hm, max_eq_right (Fact.out : q.Prime).two_le,
    min_eq_left hcap, max_eq_right hn]

/-- The point sampler. Its input is `wirePair modulus (wirePair pointDimension (wirePair cardinalityCap tape))`;
the output is one fixed-width field word per coordinate of the sampled point, coordinate `i`
being digit `i` of the base-`q` expansion of the sampled rank. -/
def primePointSamplerProgram (t : ℕ) (z : List Bool) : List Bool :=
  let q := wirePairPrefix z
  let m := wirePairPrefix (wirePairSuffix z)
  let cap := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let tape := wirePairSuffix (wirePairSuffix (wirePairSuffix z))
  frontierPrimePointSampler t q m cap tape


theorem primePointSamplerProgram_zmod {q m : ℕ} [Fact q.Prime] (t : ℕ)
    (qword mword cap : List Bool) (hq : qword.length = q) (hm : mword.length = m)
    (hcap : q^m ≤ cap.length) (R : RandTape (Nat.clog 2 (q^m)+t)) :
    primePointSamplerProgram t (wirePair qword (wirePair mword (wirePair cap (List.ofFn R)))) =
      primeVectorBits (primePointSampler q m t R) := by
  have hrows : (List.range m).map (fun i => primeEncodeValue q
      (primeQuotientValue (max 2 q) (primeSamplerRankValue t q m cap.length (List.ofFn R)) i % max 2 q)) =
      List.ofFn (fun i : Fin m => primeEncodeValue q (primePointSampler q m t R i).val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [primeSamplerRankValue_tape t hcap, primeQuotientValue_eq,
        max_eq_right (Fact.out : q.Prime).two_le]
      congr 1
      exact (primePointRankEquiv_symm_val q m
        ⟨(primeTapeRankEquiv _ R).val%(q^m), Nat.mod_lt _ (pow_pos (NeZero.pos q) m)⟩
          ⟨i,by simpa using hi'⟩).symm
  simp only [primePointSamplerProgram, frontierPrimePointSampler, frontierPrimeRankVectorBits,
    frontierPrimeEncodeValue_eq, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hq, hm, primeVectorBits,
    List.flatMap_def]
  convert congrArg List.flatten hrows using 1

theorem primePointSamplerProgram_length (t : ℕ) (z : List Bool) :
    (primePointSamplerProgram t z).length =
      (wirePairPrefix (wirePairSuffix z)).length*Nat.clog 2 (max 2 (wirePairPrefix z).length) := by
  simp [primePointSamplerProgram, frontierPrimePointSampler, frontierPrimeRankVectorBits,
    frontierPrimeEncodeValue_eq, List.length_flatMap, primeEncodeValue_length]


end PCP.HarshaSudan
