import PCP.BGHSV04.Binary.ECC

/-!
# From a mixed PCPP verifier to a binary one

A mixed PCPP verifier queries either the implicit input, with alphabet `Fin 2`, or a proof with
`a`-bit symbols. `binaryPCPPVerifier_of_mixed` turns it into an ordinary PCPP verifier over a
`Bool` implicit input and a binary proof, in which each proof symbol is replaced by its Spielman
encoding (the construction `binaryProofQueryVerifier` of `PCP.BGHSV04`), with the same proximity
parameter `δ` and soundness error `s`.
-/



namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

/-- Relabeling `Fin 2` as `Bool` preserves Hamming distance: the distance from the relabeled `u`
to `v` equals the distance from `u` to the relabeled `v`. -/
theorem eccHammingDistance_eq {K : ℕ} (u : Fin K → Fin 2) (v : Fin K → Bool) :
    RobustLTC.hammingDistance (fun i => eccFinTwoToBool (u i)) v =
      RobustLTC.hammingDistance u (fun i => eccBoolToFinTwo (v i)) := by
  unfold RobustLTC.hammingDistance
  congr 1
  apply Finset.filter_congr
  intro i hi
  constructor
  · intro h hEq
    apply h
    simp [hEq]
  · intro h hEq
    apply h
    have hEq' := congrArg eccBoolToFinTwo hEq
    simpa using hEq'

theorem eccRelativeDistance_eq {K : ℕ} (u : Fin K → Fin 2) (v : Fin K → Bool) :
    RobustLTC.relativeDistance (fun i => eccFinTwoToBool (u i)) v =
      RobustLTC.relativeDistance u (fun i => eccBoolToFinTwo (v i)) := by
  unfold RobustLTC.relativeDistance
  rw [eccHammingDistance_eq]

/-- The binary PCPP verifier obtained from a mixed PCPP verifier `V` by Spielman-encoding its
proof symbols, at the same parameters `δ` and `s`. For completeness, the proof is
`augmentedBinaryProof` of an honest proof of `V` (each symbol followed by its Spielman encoding);
for soundness, the input is read off an arbitrary binary oracle and the distance hypothesis is
transported back to `V` through `eccRelativeDistance_eq`. -/
noncomputable def binaryPCPPVerifier_of_mixed
    {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand]
    {L : BinaryPairLanguage X K} {δ s : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hA : 0 < a) :
    PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) δ s := by
  refine
    { toQueryVerifier := binaryProofQueryVerifier V.toQueryVerifier hA
      completeness := ?_
      soundness := ?_ }
  · intro x y hy
    let yBool : Fin K → Bool := fun i => eccFinTwoToBool (y i)
    have hyBool : L x yBool := by
      simpa [yBool] using hy
    obtain ⟨π, hπ⟩ := V.completeness x yBool hyBool
    refine ⟨augmentedBinaryProof a proofLen π, ?_⟩
    intro R
    have hacc :=
      (binaryProofQueryVerifier_accepts_augmented_iff V.toQueryVerifier hA x yBool π R).2
        (hπ R)
    simpa [combineProof, binaryAugmentedOracle, yBool] using hacc
  · intro x y hfar π
    let z : Fin (K + binaryProofLength a proofLen) → Fin 2 := combineProof y π
    have hfarBool :
        ∀ y' : Fin K → Bool, L x y' →
          δ ≤ RobustLTC.relativeDistance (binaryExtractInput z) y' := by
      intro y' hy'
      let y'Fin : Fin K → Fin 2 := fun i => eccBoolToFinTwo (y' i)
      have hy'Encoded : L x (fun i => eccFinTwoToBool (y'Fin i)) := by
        simpa [y'Fin] using hy'
      have hdist := hfar y'Fin hy'Encoded
      have hz : binaryExtractInput z = fun i => eccFinTwoToBool (y i) := by
        funext i
        simp [z, binaryExtractInput, combineProof]
      calc
        δ ≤ RobustLTC.relativeDistance y y'Fin := hdist
        _ = RobustLTC.relativeDistance (fun i => eccFinTwoToBool (y i)) y' := by
          symm
          exact eccRelativeDistance_eq y y'
        _ = RobustLTC.relativeDistance (binaryExtractInput z) y' := by
          rw [hz]
    simpa [z] using MixedPCPPVerifier.binary_soundness V hA x z hfarBool

end

end
end PCP.BGHSV05
