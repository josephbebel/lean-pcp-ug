import PCP.GoldreichSudan.Lemma56.SameWitness.OracleUniqueness

/-!
# Lemma 5.6: padding of accepted answers

In the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), every answer is a vector of length `ℓ''` over
`K`; input and point answers use only the first coordinate and line answers only the first `d`.
This file proves that acceptance forces the unused coordinates of the decoded answers to be zero.
-/

universe u v

namespace PCP.GoldreichSudan
section

noncomputable section

/-- If the regular ALMSS verifier accepts `X` on `R`, the decoded answers are zero-padded: each
input answer and the point answer vanish in every coordinate `t ≠ 0`, and the line answer vanishes
in every coordinate `t ≥ d`. -/
theorem almssRegularSupportedVerifierData_accepts_padding
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let value := almssResponseDecode b (V.view L X R)
    (∀ i : Fin p, ∀ t : Fin (ellPP h m), (t : ℕ) ≠ 0 →
      value (finSumFinEquiv (Sum.inl i)) t = 0) ∧
    (∀ t : Fin (ellPP h m), dParam h m ≤ (t : ℕ) →
      value (finSumFinEquiv (Sum.inr (1 : Fin 3))) t = 0) ∧
    (∀ t : Fin (ellPP h m), (t : ℕ) ≠ 0 →
      value (finSumFinEquiv (Sum.inr (0 : Fin 3))) t = 0) := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let w := V.view L X R
  let value := almssResponseDecode b w
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b value = w := by
    exact almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch.1
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i))))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssRegularSupportedVerifierData] using haccept
  exact almssCombined_sat_padding enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    value (by simpa [hbits] using hmatrix)

end

end
end PCP.GoldreichSudan
