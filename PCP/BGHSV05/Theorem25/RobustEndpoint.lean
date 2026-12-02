import PCP.BGHSV05.Theorem25.ConstantSoundness
import PCP.BGHSV05.Theorem25.MixedRobust

/-!
# The Section 5 verifier is robustly sound, at a constant

Part of the proof of Theorem 2.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. The module `PCP.BGHSV05.Theorem25.MixedRobust` shows that
robustness survives the passage mixed → binary → amplified verifier once the mixed verifier has
nonempty sets of accepting, query-compatible views, and `PCP.BGHSV05.FieldCSP.AcceptNonempty`
proves those sets nonempty for the §6.1 local predicate. This file combines the two for the
verifier built by `exists_uniAlgCSP_mixedPCPPVerifier_logRandom`.

## The robustness constant

The constant is `PCP.BGHSV04.spielmanRobustFactorLowerBound * (lower / 153)`. The `153` is
`FieldCSP.fieldCSPQueryCount 65 66 18`, the *mixed* query count, an absolute constant, because the
baseline is applied at the mixed verifier and both transports down are lossless in the parameters
that grow (see the module docstring of `PCP.BGHSV05.Theorem25.MixedRobust`). Nothing here
decays with the field width, the proof length, or the amplification factor.

It is *not* an absolute constant overall: `lower = section5Lower P K δ (section5Eta P K δ)` is the
Section 5 aggregate, which is `1/polylog` and never a constant
(`section5Lower_lt_inputRatio_div_normalization`). Constant robustness at the §6.2 endpoint comes
from the amplification, which is what
`hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_of_nonempty_acceptingViews` handles;
this file supplies its mixed-verifier input.

## The two `extract` hypotheses

`UniAlgCSP.extract : 𝔽 → Option Bool` is an unconstrained structure field, and
`FieldCSP.fullFieldInputCondition` demands `extract value = some bit` in one case and
`extract value = none` in another, so the accepting-view clause is *false* at the generality of
`UniAlgCSP` without `hsome` and `hnone`. They are properties of the input CSP, not of the
verifier built from it. For the CSP used in Theorem 2.5 they hold: that `P` is produced by
`exists_inputGuardedUniAlgCSP_width (multiL47Coloring Mhat)` with extraction map
`PCP.BGHSV05.multiL47Extract` (module `PCP.BGHSV05.MultiTape.Coloring`), where the `some` case
is proved.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

/-- **The §6.2 mixed verifier, its binary lift, and a robust soundness for the lift.**

There exist a proof length, a randomness exponent and a mixed PCPP verifier `V` with everything
`exists_uniAlgCSP_mixedPCPPVerifier_logRandom` gives (the randomness and proof-length bounds),
such that `binaryPCPPVerifier_of_mixed V` is robustly sound with parameter
`spielmanRobustFactorLowerBound * (section5Lower P K δ (section5Eta P K δ) / 153)`. `hδ0` is
needed only to know the Section 5 aggregate is positive, which makes the mixed soundness error
`1 - lower` at most `1`; without that the baseline `(1 - s)/queryCount` is negative and the
Spielman factor reverses the inequality (see
`binaryPCPPVerifier_of_mixed_robustSoundness_of_nonempty_acceptingViews`). -/
theorem exists_uniAlgCSP_binaryPCPPVerifier_logRandom_robustSoundness
    {t : ℕ} (P : UniAlgCSP t 18) {K : ℕ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (δ : ℝ) (hδ0 : 0 < δ)
    (hinput :
      ∀ (A : Polynomial P.𝔽),
        A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
          ∃ z, P.inputConsistency K hK z (fun u => Polynomial.eval u A))
    (haff : ∀ i : Fin 18, P.slope i ≠ 0)
    (hdegreeSmall :
      ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
        (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6))
    (hsome : ∃ (v : P.𝔽) (b : Bool), P.extract v = some b)
    (hnone : ∃ v : P.𝔽, P.extract v = none) :
    ∃ (proofLen randomExponent : ℕ)
      (V : @PCP.BGHSV04.MixedPCPPVerifier Unit K proofLen (Module.finrank P.𝔹 P.𝔽)
        (FieldCSP.fieldCSPQueryCount 65 66 18)
        (Fin (2 ^ randomExponent)) inferInstance
        (fun _ y => P.Accepts' K hK y) δ
        (1 - section5Lower P K δ (section5Eta P K δ))),
      randomExponent ≤ Module.finrank P.𝔹 P.𝔽 +
          12 * (Nat.log 2 (Module.finrank P.𝔹 P.𝔽 + 1) + 1) ∧
      proofLen ≤ 262144 * 2 ^ Module.finrank P.𝔹 P.𝔽 *
          (Module.finrank P.𝔹 P.𝔽 + 1) ^ 4 ∧
      (binaryPCPPVerifier_of_mixed V Module.finrank_pos).RobustSoundness
        (PCP.BGHSV04.spielmanRobustFactorLowerBound *
          (section5Lower P K δ (section5Eta P K δ) / 153)) := by
  classical
  obtain ⟨proofLen, randomExponent, V, hrand, hproofLen, hVacc⟩ :=
    exists_uniAlgCSP_mixedPCPPVerifier_logRandom P cBits hcBits hslack ht hK hKpos δ
      (section5Eta P K δ) hinput haff hdegreeSmall
  have : Nonempty (Fin (2 ^ randomExponent)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  refine ⟨proofLen, randomExponent, V, hrand, hproofLen, ?_⟩
  have hlower := section5Lower_pos_section5Eta P cBits hcBits hslack ht hKpos hδ0
  have hs1 : (1 : ℝ) - section5Lower P K δ (section5Eta P K δ) ≤ 1 := by linarith
  have hQ : 0 < FieldCSP.fieldCSPQueryCount 65 66 18 := by norm_num
  have hrobust :=
    binaryPCPPVerifier_of_mixed_robustSoundness_of_nonempty_acceptingViews
      V Module.finrank_pos hQ hs1 (hVacc hsome hnone)
  -- The two robustness parameters agree after unfolding `section5Lower` and evaluating
  -- `fieldCSPQueryCount 65 66 18 = 153`.
  have hq : ((FieldCSP.fieldCSPQueryCount 65 66 18 : ℕ) : ℝ) = 153 := by norm_num
  intro x y hfar π
  refine le_trans (le_of_eq ?_) (hrobust x y hfar π)
  rw [hq]
  simp only [section5Lower]
  ring

end

end
end PCP.BGHSV05
