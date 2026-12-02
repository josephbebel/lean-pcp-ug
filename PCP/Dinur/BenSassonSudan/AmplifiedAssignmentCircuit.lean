import PCP.Dinur.BenSassonSudan.RSRecursiveCircuit
import PCP.BenSassonSudan.Amplification
import PCP.BGHSV05.Theorem25.ConstantSoundness

/-!
# Circuits for the amplified Ben-Sasson–Sudan verifier

The soundness amplification of Corollary 6 of Ben-Sasson–Sudan (*Simple PCPs with poly-log
rate and query complexity*) runs `k` base tests on randomness drawn from an oblivious sampler
and accepts iff all of them accept. This file shows that the amplified acceptance predicate has
a small Boolean circuit: each sampled base predicate is compiled on its own answer block and the
`k` decisions are conjoined (`exists_amplifiedAccept_polynomialCircuit`). For the recursive
Reed–Solomon verifier family the base circuit bound is the one proved in
`PCP.Dinur.BenSassonSudan.RSRecursiveCircuit`, which gives an explicit sampler with a
polynomial number of samples (`exists_amplifiedRSAssignment_polynomialCircuit`).
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
open PCP.BGHSV05 Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
noncomputable section

/-- If each base acceptance predicate `V.accept r` is computed, on the bit-encoded answers, by a
shared binary-encoder circuit of size at most `B`, then for every seed the amplified predicate
`amplifiedAccept` (the conjunction of the `k` sampled base tests) is computed on the `k · q`
bit-encoded answers by a circuit of size at most `k · (B + 3) + 1`. -/
theorem _root_.PCP.BenSassonSudan.exists_amplifiedAccept_polynomialCircuit
    {Index ProofIndex F Rand Seed : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype F] [DecidableEq F] [Fintype Rand] [Fintype Seed]
    {q k f B : ℕ} {code : Set (Word Index F)} {s : ℝ → ℝ} {ε : ℝ}
    (enc : F → Fin f → Bool)
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) q Rand code s)
    (sampler : ObliviousSampler Rand Seed k ε)
    (hbase : ∀ r, ∃ C : SharedBinaryEncoderCircuit (q * f) 1,
      (∀ a : Fin q → F, C.evalOutputs
        (fun p => enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
        0 = true ↔ V.accept r a) ∧ C.size ≤ B) :
    ∀ seed, ∃ C : SharedBinaryEncoderCircuit ((k * q) * f) 1,
      (∀ a : Fin (k * q) → F, C.evalOutputs
        (fun p => enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
        0 = true ↔ amplifiedAccept q k V sampler seed a) ∧
      C.size ≤ k * (B + 3) + 1 := by
  classical
  intro seed
  choose C hC hsize using hbase
  let index (j : Fin k) (p : Fin (q * f)) : Fin ((k * q) * f) :=
    finProdFinEquiv (finProdFinEquiv (j, (finProdFinEquiv.symm p).1),
      (finProdFinEquiv.symm p).2)
  let run (j : Fin k) : SharedBinaryEncoderCircuit ((k * q) * f) 1 :=
    compose (compose (wireCircuit (index j)) (C (sampler.sample seed j)))
      notGateSharedCircuit
  let allFalse := indexedAllFalseDecisionSharedCircuit
    (fun j : Fin k => parallelFixedOutputIndex j (0 : Fin 1))
  refine ⟨compose (parallelFixedOutput run) allFalse, ?_, ?_⟩
  · intro a
    rw [compose_evalOutputs, indexedAllFalseDecisionSharedCircuit_eval_eq_true_iff]
    simp only [parallelFixedOutput_evalOutputs_apply, run, compose_evalOutputs,
      notGateSharedCircuit_eval, wireCircuit_evalOutputs]
    simp only [Bool.not_eq_false']
    change (∀ j : Fin k, (C (sampler.sample seed j)).evalOutputs
      (fun p => enc
        (a (finProdFinEquiv.symm (index j p)).1)
        (finProdFinEquiv.symm (index j p)).2) 0 = true) ↔ _
    simp only [index, Equiv.symm_apply_apply]
    exact forall_congr' (fun j => hC (sampler.sample seed j)
      (fun i => a (finProdFinEquiv (j, i))))
  · have hrun : ∀ j, (run j).size ≤ B + 1 := by
      intro j
      simp only [run, compose_size, wireCircuit_size, zero_add,
        notGateSharedCircuit_size]
      exact Nat.add_le_add_right (hsize _) 1
    have hp := parallelFixedOutput_size_le run (B + 1) hrun
    have ha := indexedAllFalseDecisionSharedCircuit_size_le
      (fun j : Fin k => parallelFixedOutputIndex j (0 : Fin 1))
    rw [compose_size]
    change (parallelFixedOutput run).size + allFalse.size ≤ _
    calc
      _ ≤ k * (B + 1) + (2 * k + 1) := Nat.add_le_add hp ha
      _ = k * (B + 3) + 1 := by ring

/-- **Corollary 6 for the recursive RS verifier family.** For `rsVerifierFamily d L` there are a
sample count `0 < k ≤ hitterDegBase · (1 + 140800 (d+1)¹⁰)^hitterDegExp` and an oblivious
sampler of that size, such that every acceptance predicate of the amplified verifier
`amplifiedPCPPAt (1/100) family.verifier sampler` is computed, on the answers encoded in the
basis `basis`, by a circuit of size at most `k · ((4096 f² + 128 f + 1) + 3) + 1`. -/
theorem _root_.PCP.BenSassonSudan.exists_amplifiedRSAssignment_polynomialCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (d : ℕ) (L : AddSubgroup F) [Fintype L] (hcard : Fintype.card L = 2 ^ d) :
    let family := rsVerifierFamily d L hcard
    letI := family.proofFintype
    ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + 140800 * ((d : ℝ) + 1) ^ 10) ^ PCP.DinurReingold.hitterDegExp ∧
      ∃ sampler : ObliviousSampler
          (structuredRecursiveBitTape (rsRandomnessBitsBound d))
          (structuredRecursiveBitTape (rsRandomnessBitsBound d))
          k (rsFamilySoundness d (1 / 100)),
        ∀ r, ∃ C : SharedBinaryEncoderCircuit ((k * 64) * f) 1,
          (∀ a : Fin (k * 64) → F, C.evalOutputs
            (fun p => fieldBasisBitsEquiv basis
              (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
            0 = true ↔
            (amplifiedPCPPAt (1 / 100) family.verifier sampler).accept r a) ∧
          C.size ≤ k * ((4096 * f ^ 2 + 128 * f + 1) + 3) + 1 := by
  classical
  dsimp only
  let family := rsVerifierFamily d L hcard
  let := family.proofFintype
  have hs : 0 < rsFamilySoundness d (1 / 100) := by
    unfold rsFamilySoundness
    norm_num
  obtain ⟨k, hk, hkbound, _, ⟨sampler⟩⟩ :=
    exists_amplifiedPCPPAt_sameRandom (1 / 100) family.verifier hs
  refine ⟨k, hk, ?_, sampler, ?_⟩
  · apply hkbound.trans
    have hpow := pow_704_rsRecursionDepth_le_real d
    have hinv :
        1 / (rsFamilySoundness d (1 / 100) * (1 / 2)) =
          200 * (704 : ℝ) ^ rsRecursionDepth d := by
      unfold rsFamilySoundness
      norm_num
      field_simp
      norm_num
    rw [hinv]
    have hbound : 1 + 200 * (704 : ℝ) ^ rsRecursionDepth d ≤
        1 + 140800 * ((d : ℝ) + 1) ^ 10 := by
      nlinarith only [hpow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound _)
      (Nat.cast_nonneg _)
  · exact exists_amplifiedAccept_polynomialCircuit (fieldBasisBitsEquiv basis)
      family.verifier sampler (exists_rsVerifierFamily_polynomialCircuit basis d L hcard)

end
end
end PCP.Dinur

