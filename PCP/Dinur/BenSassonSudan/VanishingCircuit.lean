import PCP.Dinur.BenSassonSudan.AmplifiedAssignmentCircuit
import PCP.BenSassonSudan.SharedSeedChildren

/-!
# Circuits for the Ben-Sasson–Sudan vanishing-RS verifier

Lemma 7 of Ben-Sasson–Sudan tests proximity to the Reed–Solomon code of polynomials vanishing
on `H` by testing a quotient table with a Reed–Solomon verifier and checking the quotient
equation at one point. At a fixed seed the quotient equation is `ZMod 2`-linear in the answer
bits, so its residual has an XOR circuit, and the acceptance circuit conjoins the zero test
with the circuit of the quotient verifier (`exists_vanishingSeedAccept_polynomialCircuit`).
For the recursive RS family, balanced maps from a common seed and amplification on the same
randomness give the half-rejection verifier of Corollary 8 with polynomial-size circuits
(`exists_amplifiedVanishingRS_polynomialCircuit`). Any basis of the field over `ZMod 2` may be
used.
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
open PCP.BGHSV05 Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
noncomputable section

/-- **Circuits for Lemma 7's predicate.** If each acceptance predicate of the RS verifier `V`
has a circuit of size at most `B` on bit-encoded answers, then for every seed the predicate
`vanishingSeedAccept S H V pR pS r` on `q + 2` answers has a circuit of size at most
`B + (q + 2) f² + 2f + 2`. -/
theorem _root_.PCP.BenSassonSudan.exists_vanishingSeedAccept_polynomialCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    {ProofIndex Rand Seed : Type*} [Fintype ProofIndex] [Fintype Rand]
    {q d B : ℕ} {s : ℝ → ℝ} (S H : Finset F)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d) s)
    (pR : Seed → Rand) (pS : Seed → S)
    (hbase : ∀ r, ∃ C : SharedBinaryEncoderCircuit (q * f) 1,
      (∀ a : Fin q → F, C.evalOutputs
        (fun p => fieldBasisBitsEquiv basis
          (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
        0 = true ↔ V.accept r a) ∧ C.size ≤ B) :
    ∀ r, ∃ C : SharedBinaryEncoderCircuit ((q + 2) * f) 1,
      (∀ a : Fin (q + 2) → F, C.evalOutputs
        (fun p => fieldBasisBitsEquiv basis
          (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
        0 = true ↔ vanishingSeedAccept S H V pR pS r a) ∧
      C.size ≤ B + (q + 2) * f ^ 2 + 2 * f + 2 := by
  classical
  intro r
  obtain ⟨base, hbase, hsize⟩ := hbase (pR r)
  let enc := fieldBasisBitsEquiv basis
  let c := (vanishingPolynomial H).eval (pS r : F)
  let decode (x : Fin ((q + 2) * f) → Bool) (i : Fin (q + 2)) :=
    enc.symm (fun b => x (finProdFinEquiv (i, b)))
  have hdecode0 : decode (fun _ => false) = fun _ => (0 : F) := by
    funext i
    apply enc.injective
    funext b
    simp [decode, enc, fieldBasisBitsEquiv_zero]
  have hdecodeXor (x y : Fin ((q + 2) * f) → Bool) (i) :
      decode (fun p => x p ^^ y p) i = decode x i + decode y i := by
    apply enc.injective
    funext b
    simp [decode, enc, fieldBasisBitsEquiv_add]
  let residual (x : Fin ((q + 2) * f) → Bool) : Fin f → Bool :=
    enc (decode x (inputCheckSlot q) + c * decode x (quotientCheckSlot q))
  have hzero : residual (fun _ => false) = fun _ => false := by
    funext b
    simp [residual, hdecode0, enc, fieldBasisBitsEquiv_zero]
  have hxor : ∀ x y, residual (fun p => x p ^^ y p) =
      fun b => residual x b ^^ residual y b := by
    intro x y
    funext b
    simp only [residual, hdecodeXor, mul_add]
    rw [show decode x (inputCheckSlot q) + decode y (inputCheckSlot q) +
        (c * decode x (quotientCheckSlot q) + c * decode y (quotientCheckSlot q)) =
        (decode x (inputCheckSlot q) + c * decode x (quotientCheckSlot q)) +
        (decode y (inputCheckSlot q) + c * decode y (quotientCheckSlot q)) by ring]
    exact fieldBasisBitsEquiv_add basis _ _ b
  let eqTest := compose (xorHomSharedCircuit residual)
    (indexedAllFalseDecisionSharedCircuit (id : Fin f → Fin f))
  have heq (a : Fin (q + 2) → F) :
      eqTest.evalOutputs (fun p => enc (a (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2) 0 = true ↔
      a (inputCheckSlot q) = c * a (quotientCheckSlot q) := by
    rw [compose_evalOutputs, indexedAllFalseDecisionSharedCircuit_eval_eq_true_iff,
      xorHomSharedCircuit_eval residual hzero hxor]
    have hdecode : decode (fun p => enc (a (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2) = a := by
      funext i
      simp only [decode, Equiv.symm_apply_apply]
    simp only [residual, hdecode, id_eq]
    constructor
    · intro h
      have hz : a (inputCheckSlot q) + c * a (quotientCheckSlot q) = 0 := by
        apply enc.injective
        funext b
        rw [h b]
        exact (fieldBasisBitsEquiv_zero basis b).symm
      have := congrArg (fun z => z + c * a (quotientCheckSlot q)) hz
      simp [add_assoc, CharTwo.add_self_eq_zero] at this
      exact this
    · intro h b
      rw [h, CharTwo.add_self_eq_zero]
      exact fieldBasisBitsEquiv_zero basis b
  let baseTest := compose
    (wireCircuit (fun p : Fin (q * f) =>
      finProdFinEquiv (Fin.castAdd 2 (finProdFinEquiv.symm p).1,
        (finProdFinEquiv.symm p).2))) base
  refine ⟨compose (parallel baseTest eqTest) andGateSharedCircuit, ?_, ?_⟩
  · intro a
    rw [compose_evalOutputs, andGateSharedCircuit_eval, parallel_evalOutputs]
    have h0 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
    have h1 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
    simp only [h0, h1, Fin.append_left, Fin.append_right, Bool.and_eq_true]
    rw [heq]
    simp only [baseTest, compose_evalOutputs, wireCircuit_evalOutputs,
      Equiv.symm_apply_apply]
    rw [hbase (fun i => a (Fin.castAdd 2 i))]
    rfl
  · have hlin := xorHomSharedCircuit_size_le residual
    have he := indexedAllFalseDecisionSharedCircuit_size_le (id : Fin f → Fin f)
    simp only [compose_size, parallel_size, andGateSharedCircuit_size,
      baseTest, eqTest, wireCircuit_size, zero_add]
    nlinarith

/-- **The Lemma 7 / Corollary 8 verifier for the recursive RS family.** For `d ≥ 3`, with
`e = max (rsRandomnessBitsBound d + 1) d ≤ d + 6 (log₂(d+1) + 1) + 1`, there are a
repetition count `k` (bounded polynomially in `d`) and a PCPP verifier on `2^e` random strings
with `66k` queries for the code of degree `|H| + |L|/8` vanishing on `H`, with soundness `1/2`
at distance `1/100`, whose acceptance predicates have circuits of size at most
`k (4162 f² + 130 f + 6) + 1`. -/
theorem _root_.PCP.BenSassonSudan.exists_amplifiedVanishingRS_polynomialCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (d : ℕ) (hd : 3 ≤ d) (L : AddSubgroup F) [Fintype L]
    (hcard : Fintype.card L = 2 ^ d) (H : Finset F) :
    let family := rsVerifierFamily d L hcard
    letI := family.proofFintype
    let e := max (rsRandomnessBitsBound d + 1) d
    e ≤ d + 6 * (Nat.log 2 (d + 1) + 1) + 1 ∧
    ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + 281600 * ((d : ℝ) + 1) ^ 10) ^ PCP.DinurReingold.hitterDegExp ∧
      ∃ V : PCPPVerifier (Index := parentCoordinates L)
          (ProofIndex := parentCoordinates L ⊕ family.ProofIndex)
          (k * 66) (Fin (2 ^ e))
          (vanishingReedSolomonCode (parentCoordinates L) H
            (H.card + Fintype.card L / 8))
          (fun δ => if δ = 1 / 100 then (1 / 2 : ℝ) else 0),
        ∀ r, ∃ C : SharedBinaryEncoderCircuit ((k * 66) * f) 1,
          (∀ a : Fin (k * 66) → F, C.evalOutputs
            (fun p => fieldBasisBitsEquiv basis
              (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
            0 = true ↔ V.accept r a) ∧
          C.size ≤ k * (4162 * f ^ 2 + 130 * f + 6) + 1 := by
  classical
  dsimp only
  let family := rsVerifierFamily d L hcard
  let := family.proofFintype
  let e := max (rsRandomnessBitsBound d + 1) d
  constructor
  · have h := rsRandomnessBitsBound_le_add_six_log_of_le d d le_rfl
    omega
  have hpos : 0 < Fintype.card L / 8 := by
    rw [hcard]
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd
    omega
  have hHd : H.card < H.card + Fintype.card L / 8 := by omega
  have hS : (parentCoordinates L).Nonempty :=
    ⟨parentCoordinateEquiv L (0 : L), (parentCoordinateEquiv L (0 : L)).property⟩
  have hcardPts : Fintype.card (parentCoordinates L) = 2 ^ d := by
    rw [Fintype.card_coe, parentCoordinates_card, hcard]
  obtain ⟨pR, hpR⟩ := PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := e)
    (structuredRecursiveBitTape_card (rsRandomnessBitsBound d)) (le_max_left _ _)
  obtain ⟨pS, hpS⟩ := PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := e)
    hcardPts (le_max_right _ _)
  let Vtype (cutoff : ℕ) := PCPPVerifier (Index := parentCoordinates L)
    (ProofIndex := family.ProofIndex) 64
    (structuredRecursiveBitTape (rsRandomnessBitsBound d))
    (reedSolomonCode (parentCoordinates L) cutoff) (rsFamilySoundness d)
  have hcut : Fintype.card L / 8 = H.card + Fintype.card L / 8 - H.card := by omega
  let quotientV : Vtype (H.card + Fintype.card L / 8 - H.card) :=
    Eq.mp (congrArg Vtype hcut) family.verifier
  have hbase :
      ∀ r, ∃ C : SharedBinaryEncoderCircuit (64 * f) 1,
        (∀ a : Fin 64 → F, C.evalOutputs
          (fun p => fieldBasisBitsEquiv basis
            (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
          0 = true ↔ quotientV.accept r a) ∧
        C.size ≤ 4096 * f ^ 2 + 128 * f + 1 := by
    apply (bssVerifierParameter_cast_iff
      (A := Vtype)
      (fun _ V => ∀ r, ∃ C : SharedBinaryEncoderCircuit (64 * f) 1,
        (∀ a : Fin 64 → F, C.evalOutputs
          (fun p => fieldBasisBitsEquiv basis
            (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
          0 = true ↔ V.accept r a) ∧
        C.size ≤ 4096 * f ^ 2 + 128 * f + 1)
      hcut (congrArg Vtype hcut) family.verifier).mpr
    exact exists_rsVerifierFamily_polynomialCircuit basis d L hcard
  let V := vanishingSeedPCPPVerifier (parentCoordinates L) H
    (H.card + Fintype.card L / 8) hHd hS pR pS hpR hpS quotientV
  have hcircuits : ∀ r, ∃ C : SharedBinaryEncoderCircuit (66 * f) 1,
      (∀ a : Fin 66 → F, C.evalOutputs
        (fun p => fieldBasisBitsEquiv basis
          (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
        0 = true ↔ V.accept r a) ∧ C.size ≤ 4162 * f ^ 2 + 130 * f + 3 := by
    intro r
    obtain ⟨C, hC, hsize⟩ := exists_vanishingSeedAccept_polynomialCircuit
      basis (parentCoordinates L) H quotientV pR pS hbase r
    refine ⟨C, hC, ?_⟩
    nlinarith
  have hsval :
      min (rsFamilySoundness d ((1 / 100) / 2)) ((1 / 100) / 2) =
        1 / (200 * (704 : ℝ) ^ rsRecursionDepth d) := by
    have hpow : (1 : ℝ) ≤ 704 ^ rsRecursionDepth d :=
      one_le_pow₀ (by norm_num)
    unfold rsFamilySoundness
    norm_num
    rw [min_eq_left (by
      apply div_le_self (by norm_num) hpow)]
    field_simp
  have hs : 0 < min (rsFamilySoundness d ((1 / 100) / 2)) ((1 / 100) / 2) := by
    rw [hsval]
    positivity
  obtain ⟨k, hk, hkbound, _, ⟨sampler⟩⟩ :=
    exists_amplifiedPCPPAt_sameRandom (1 / 100) V hs
  refine ⟨k, hk, ?_, amplifiedPCPPAt (1 / 100) V sampler, ?_⟩
  · apply hkbound.trans
    rw [hsval]
    have hinv : 1 / (1 / (200 * (704 : ℝ) ^ rsRecursionDepth d) * (1 / 2)) =
        400 * (704 : ℝ) ^ rsRecursionDepth d := by field_simp; norm_num
    rw [hinv]
    have hpow := pow_704_rsRecursionDepth_le_real d
    have hbound : 1 + 400 * (704 : ℝ) ^ rsRecursionDepth d ≤
        1 + 281600 * ((d : ℝ) + 1) ^ 10 := by nlinarith only [hpow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound _)
      (Nat.cast_nonneg _)
  · intro r
    obtain ⟨C, hC, hsize⟩ := exists_amplifiedAccept_polynomialCircuit
      (fieldBasisBitsEquiv basis) V sampler hcircuits r
    refine ⟨C, hC, ?_⟩
    omega

end
end
end PCP.Dinur

