import PCP.MRTwoQuery.Encoded.FrontierExpander
import PCP.Verifier.AsymptoticScale
import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Expander-walk visits of the 3SAT seed verifier

Seed tapes of length `r` are numbered by `Fin (2^r)`. The Frontier visit function follows
the dyadic rotation map and serializes the resulting vertex back into a seed tape.
-/

namespace PCP.MRTwoQuery
theorem seedRandomness_le_clog (r : ℕ → ℕ)
    (hbound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n) :
    ∃ M : ℕ, ∀ n, r n ≤ M+7*Nat.clog 2 (max n 2) := by
  obtain ⟨N,hN⟩ := hbound
  let M := (Finset.range N).sup r
  have hlog (n : ℕ) : PCP.logInputSize n ≤ (Nat.clog 2 (max n 2):ℝ) := by
    change Real.logb 2 (max n 2:ℕ) ≤ (Nat.clog 2 (max n 2):ℝ)
    rw [← Real.natCeil_logb_natCast]
    exact Nat.le_ceil _
  refine ⟨M, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hcast := (hN n hn).trans (mul_le_mul_of_nonneg_left (hlog n) (by norm_num))
    have hh : r n ≤ 7*Nat.clog 2 (max n 2) := by exact_mod_cast hcast
    omega
  · have hh : r n ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega

theorem seedTapeCount_le (r : ℕ → ℕ) (M n : ℕ)
    (hcap : r n ≤ M+7*Nat.clog 2 (max n 2)) :
    2^(r n) ≤ 2^M*(2^Nat.clog 2 (max n 2))^7 := by
  calc
    2^(r n) ≤ 2^(M+7*Nat.clog 2 (max n 2)) := Nat.pow_le_pow_right (by decide) hcap
    _ = 2^M*(2^Nat.clog 2 (max n 2))^7 := by rw [pow_add]; congr 1; ring

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Enumerating all seed tapes has a polynomial-time unary size bound. -/
theorem seedTapeCount_computableInPolyTime (r : ℕ → ℕ)
    (hr : ComputableInPolyTime r encUnary encUnary)
    (hbound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n) :
    ComputableInPolyTime (fun source : List Bool => 2^(r source.length)) encBits encUnary := by
  obtain ⟨M,hcap⟩ := seedRandomness_le_clog r hbound
  have hp := unary_pow_clog_const (unary_max' length_bits (const 2)) 2 2
  have hsize := unary_mul' (const (2^M)) ((unary_pow 7).comp hp)
  exact binary_to_unary_bounded (binary_two_pow.comp (hr.comp length_bits)) hsize
    (fun source => seedTapeCount_le r M source.length (hcap source.length))

open Turing.MultiTapeTM in
/-- Read the start vertex from the seed-width prefix, then follow the remaining coins. -/
noncomputable def frontierSeedWalkVisit (r : ℕ → ℕ) (k : ℕ)
    (p : List Bool × List Bool) : List Bool :=
  let width := r p.1.length
  Cslib.BitString.lowBits width (frontierDyadicWalkVertex k
    (2^width, ofBits (p.2.take width), p.2.drop width))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSeedWalkVisit_runtime_computableInPolyTime (r : ℕ → ℕ)
    (hr : ComputableInPolyTime r encUnary encUnary)
    (hbound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n)
    :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => frontierSeedWalkVisit r p.2 p.1)
      (encPair (encPair encBits encBits) encUnary) encBits := by
  have hdata := fst (encPair encBits encBits) encUnary
  have hk := snd (encPair encBits encBits) encUnary
  have hsource := hdata.fst'
  have htape := hdata.snd'
  have hwidth := hr.comp (length_bits.comp hsource)
  have hsize := (seedTapeCount_computableInPolyTime r hr hbound).comp hsource
  have hprefix := bitsTakeWithInput htape hwidth
  have hstart := binary_to_unary_bounded (bitsToNat.comp hprefix) hsize (fun p =>
    (ofBits_lt_two_pow _).le.trans (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)))
  have hrest := bitsDropWithInput htape hwidth
  have hvertex := frontierDyadicWalkVertex_runtime_computableInPolyTime.comp
    ((hsize.prod (hstart.prod hrest)).prod hk)
  exact bitsLow hwidth (unary_to_binary.comp hvertex)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSeedWalkVisit_computableInPolyTime (r : ℕ → ℕ)
    (hr : ComputableInPolyTime r encUnary encUnary)
    (hbound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n) (k : ℕ) :
    ComputableInPolyTime (frontierSeedWalkVisit r k) (encPair encBits encBits) encBits :=
  (frontierSeedWalkVisit_runtime_computableInPolyTime r hr hbound).comp (id'.prod (const k))

open Turing.MultiTapeTM in
theorem frontierSeedWalkVisit_eq (r : ℕ → ℕ) (source tape : List Bool) (steps k : ℕ)
    (hk : k ≤ steps) :
    let width := r source.length
    let start : Fin (2 ^ width) := ⟨ofBits (tape.take width),
      (ofBits_lt_two_pow _).trans_le
        (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))⟩
    let choices := fun i : Fin steps => frontierDyadicDecode
      (((tape.drop width).drop (i.val * arithmeticCoinWidth)).take arithmeticCoinWidth)
    frontierSeedWalkVisit r k (source,tape) =
      Cslib.BitString.lowBits width ((frontierDyadicExpander (2 ^ width)).walkAt (start, choices) k).val := by
  intro width start choices
  exact congrArg (Cslib.BitString.lowBits width)
    (frontierDyadicWalkVertex_eq (2 ^ width) start (tape.drop width) steps k hk)

theorem frontierSeedWalkVisit_length (r : ℕ → ℕ) (source tape : List Bool) (k : ℕ) :
    (frontierSeedWalkVisit r k (source,tape)).length = r source.length := by
  simp only [frontierSeedWalkVisit, Cslib.BitString.length_lowBits]

end PCP.MRTwoQuery
