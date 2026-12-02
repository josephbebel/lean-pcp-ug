import PCP.BGHSV05.Theorem25.MixedRobust
import PCP.BGHSV05.Theorem25.RobustEndpoint
import PCP.DinurReingold.BranchEnumerationDeviation

/-!
# Robust soundness amplification via the arbitrary-target hitter

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. The level-0 verifier of
`PCP.BGHSV05.exists_theorem26_basicVerifierData` must be robustly sound. This file shows that
robust soundness of the §6.2 verifier survives sampler amplification.

`PCP.BGHSV05.hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_of_nonempty_acceptingViews`
shows that robust soundness passes from a mixed verifier to its binary lift and then to
`PCPPVerifier.hitterRepeat`, given an arbitrary `H : PCP.HitterSampler Rand Sample t s ε`
together with an averaging-deviation bound `havg` for `H.queries`.
`PCP.BGHSV04.exists_amplified_pcppVerifier_const`, the amplification used for §6.2, builds its `H`
from the arbitrary-target neighbourhood hitter of `PCP.DinurReingold.HittingSetFamily`. The
robustness transfer additionally requires an averaging-deviation estimate for the branch
enumeration of one expander walk.

The two ingredients are supplied by the following results:

* `PCP.DinurReingold.branchEnumeration_deviation_eventProb_le` and
  `PCP.DinurReingold.hittingSample_deviation_eventProb_le` give the `havg` bound, from the same
  spectral decay step `normalizedAdj_pow_perp_norm_le` that the proof of `HittingSetFamily.hit`
  uses.
* `PCP.DinurReingold.exists_neighborHitterFamily_target_deg_witness` exhibits the graph `G`, its
  regularity `hreg`, the walk data `W` and the walk length `r` (for `2 ≤ N`, the only case in which
  the fixed spectral witness is defined) that `hittingSample_deviation_eventProb_le` needs,
  together with the relation `(lam/D)^(2r)/μ ≤ β` between deviation and target from which the
  construction picks the *least* qualifying `r`.

`PCP.DinurReingold.exists_hittingSample_deviation_eventProb_le_of_target_deg` combines these into a
single `havg` bound for the family that `exists_amplified_pcppVerifier_const` uses. This file
instantiates
`hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_of_nonempty_acceptingViews` at that
family, giving a robust-soundness amplification theorem parallel to the plain soundness statement
`exists_amplified_pcppVerifier_const`.

The verifier obtained here is for the *implicit* word. Reaching the source pair language `L` needs
the repeated-input transport (`PCP.BGHSV05.repeatedInputPCPPVerifier_of_complete`) and the
error-correcting-code frame of module `PCP.BGHSV05.Spec.ECC`; neither is part of this file.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04 PCP.DinurReingold

noncomputable section

/-- **Robust soundness for the sampler-amplified §6.2 verifier, via the arbitrary-target
neighbourhood hitter with an explicit degree bound.**

The robust analogue of `exists_amplified_pcppVerifier_const`. For a mixed verifier `V` with
soundness error `s < 1` whose sets of accepting, query-compatible views are nonempty, and a target
`β ∈ (0,1)`, there are a walk length `r` and a hitting-set family `Fam` with degree
`hitterDegBase ^ r ≤ hitterDegBase * (1 + 1/(β(1-s))) ^ hitterDegExp` such that the amplified
verifier `(binaryPCPPVerifier_of_mixed V hA).hitterRepeat H` (for `H` the sampler of `Fam`)
satisfies `RobustSoundnessProb` with robustness
`spielmanRobustFactorLowerBound * ((1-s)/queryCount) - √(1-s)` and error probability `β`. The
`√(1-s)` loss comes from deriving the `havg` deviation bound from the same target `(μ,β) = (1-s,β)`
as the covering property of the hitting-set family, rather than from an independent parameter. -/
theorem hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_target_deg
    {X : Type*} {K proofLen a queryCount : ℕ} {Rand : Type} [Fintype Rand] [Nonempty Rand]
    (hN2 : 2 ≤ Fintype.card Rand)
    {L : PCP.BGHSV04.BinaryPairLanguage X K} {δ s β : ℝ}
    (V : PCP.BGHSV04.MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hA : 0 < a) (hQ : 0 < queryCount) (hs1 : s < 1)
    (haccept : ∀ (x : X) (R : Rand),
      Set.Nonempty {w : Fin queryCount → PCP.BGHSV04.MixedQueryAnswer a |
        V.toQueryVerifier.acceptLocal x R w ∧ V.toQueryVerifier.queryCompatible x R w})
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (r : ℕ) (Fam : PCP.DinurReingold.HittingSetFamily (Fintype.card Rand) (Fintype.card Rand)
        (PCP.DinurReingold.hitterDegBase ^ r) (1 - s) β),
      ((PCP.DinurReingold.hitterDegBase ^ r : ℕ) : ℝ) ≤
        (PCP.DinurReingold.hitterDegBase : ℝ) * (1 + 1 / (β * (1 - s))) ^ PCP.DinurReingold.hitterDegExp ∧
      (PCP.BGHSV04.PCPPVerifier.hitterRepeat (binaryPCPPVerifier_of_mixed V hA)
          ((PCP.BGHSV04.ObliviousSampler.ofHittingSetFamily Fam).toHitterSampler
            (le_refl (1 - s)))).RobustSoundnessProb
        (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - s) / (queryCount : ℝ)) -
          Real.sqrt (1 - s)) β := by
  classical
  have hμ : (0 : ℝ) < 1 - s := by linarith
  obtain ⟨r, lam, Fam, hkbound, hbound', -, hdev⟩ :=
    PCP.DinurReingold.exists_hittingSample_deviation_eventProb_le_of_target_deg hN2 hμ hβ0 hβ1
  refine ⟨r, Fam, hkbound, ?_⟩
  have hγpos : (0 : ℝ) < Real.sqrt (1 - s) := Real.sqrt_pos.mpr hμ
  have hγsq : (Real.sqrt (1 - s)) ^ 2 = 1 - s := Real.sq_sqrt hμ.le
  set H := (PCP.BGHSV04.ObliviousSampler.ofHittingSetFamily Fam).toHitterSampler (le_refl (1 - s))
    with hHdef
  have hHq : H.queries = PCP.BGHSV04.ObliviousSampler.hittingSample Fam := rfl
  have hHavg : ∀ f : Rand → ℝ, (∀ R, 0 ≤ f R ∧ f R ≤ 1) →
      Probability.eventProb (fun ω : Rand =>
        Real.sqrt (1 - s) ≤ |Probability.avg (fun j : Fin (PCP.DinurReingold.hitterDegBase ^ r) =>
          f (H.queries ω j)) - Probability.avg f|) ≤ β := by
    intro f hf
    have hraw := hdev f hf hγpos
    rw [hγsq] at hraw
    rw [hHq]
    exact hraw.trans hbound'
  exact hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_of_nonempty_acceptingViews
    V hA hQ hs1.le haccept (pow_pos PCP.DinurReingold.hitterDegBase_pos r) H hγpos.le hHavg

/-! ## Robust soundness of the amplified §6.2 verifier

`exists_uniAlgCSP_binaryPCPPVerifier_logRandom_robustSoundness` builds the §6.1 mixed verifier and
proves `RobustSoundness` of its binary lift before amplification. The theorem below extends this
to `RobustSoundnessProb` after amplification, combining
`exists_uniAlgCSP_mixedPCPPVerifier_logRandom_ge` (which gives `f ≤ randomExponent`, needed for
`2 ≤ Fintype.card Rand`) with
`hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_target_deg` above. -/

/-- **The §6.2 mixed verifier, its binary lift, sampler-amplified, with a robust soundness
probability for the amplified lift.** For any target `β ∈ (0,1)` there exist a mixed verifier `V`
(with the randomness and proof-length bounds of
`exists_uniAlgCSP_binaryPCPPVerifier_logRandom_robustSoundness`), a walk length `r` and a
hitting-set family of degree `hitterDegBase ^ r ≤ hitterDegBase * (1 + 1/(β · lower)) ^
hitterDegExp`, such that the amplified verifier `(binaryPCPPVerifier_of_mixed V _).hitterRepeat H`
satisfies `RobustSoundnessProb (spielmanRobustFactorLowerBound * (lower/153) - √lower) β`. Here
`lower = section5Lower P K δ (section5Eta P K δ)` is the Section 5 aggregate (inverse-polylog,
never constant). The robustness matches that of
`exists_uniAlgCSP_binaryPCPPVerifier_logRandom_robustSoundness`, since the `(1-s)/queryCount`
baseline is applied at the mixed verifier, where `queryCount = 153` is absolute. -/
theorem exists_uniAlgCSP_binaryPCPPVerifier_logRandom_robustSoundnessProb_amplified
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
    (hnone : ∃ v : P.𝔽, P.extract v = none)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (proofLen randomExponent r : ℕ)
      (V : @PCP.BGHSV04.MixedPCPPVerifier Unit K proofLen (Module.finrank P.𝔹 P.𝔽)
        (FieldCSP.fieldCSPQueryCount 65 66 18)
        (Fin (2 ^ randomExponent)) inferInstance
        (fun _ y => P.Accepts' K hK y) δ
        (1 - section5Lower P K δ (section5Eta P K δ)))
      (_Fam : PCP.DinurReingold.HittingSetFamily (Fintype.card (Fin (2 ^ randomExponent)))
        (Fintype.card (Fin (2 ^ randomExponent))) (PCP.DinurReingold.hitterDegBase ^ r)
        (1 - (1 - section5Lower P K δ (section5Eta P K δ))) β),
      randomExponent ≤ Module.finrank P.𝔹 P.𝔽 +
          12 * (Nat.log 2 (Module.finrank P.𝔹 P.𝔽 + 1) + 1) ∧
      proofLen ≤ 262144 * 2 ^ Module.finrank P.𝔹 P.𝔽 *
          (Module.finrank P.𝔹 P.𝔽 + 1) ^ 4 ∧
      ((PCP.DinurReingold.hitterDegBase ^ r : ℕ) : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + 1 / (β * (1 - (1 - section5Lower P K δ (section5Eta P K δ))))) ^
          PCP.DinurReingold.hitterDegExp ∧
      (PCP.BGHSV04.PCPPVerifier.hitterRepeat (binaryPCPPVerifier_of_mixed V Module.finrank_pos)
          ((PCP.BGHSV04.ObliviousSampler.ofHittingSetFamily _Fam).toHitterSampler
            (le_refl (1 - (1 - section5Lower P K δ (section5Eta P K δ)))))).RobustSoundnessProb
        (PCP.BGHSV04.spielmanRobustFactorLowerBound *
            ((1 - (1 - section5Lower P K δ (section5Eta P K δ))) / 153) -
          Real.sqrt (1 - (1 - section5Lower P K δ (section5Eta P K δ)))) β := by
  classical
  obtain ⟨proofLen, randomExponent, V, hfle, hrand, hproofLen, hVacc⟩ :=
    exists_uniAlgCSP_mixedPCPPVerifier_logRandom_ge P cBits hcBits hslack ht hK hKpos δ
      (section5Eta P K δ) hinput haff hdegreeSmall
  have : Nonempty (Fin (2 ^ randomExponent)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have hlower := section5Lower_pos_section5Eta P cBits hcBits hslack ht hKpos hδ0
  have hs1 : (1 : ℝ) - section5Lower P K δ (section5Eta P K δ) < 1 := by linarith
  have hQ : 0 < FieldCSP.fieldCSPQueryCount 65 66 18 := by norm_num
  have hf1 : 1 ≤ Module.finrank P.𝔹 P.𝔽 := Module.finrank_pos
  have hN2 : 2 ≤ Fintype.card (Fin (2 ^ randomExponent)) := by
    rw [Fintype.card_fin]
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ randomExponent := Nat.pow_le_pow_right (by norm_num) (le_trans hf1 hfle)
  obtain ⟨r, Fam, hkbound, hrobust⟩ :=
    hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_target_deg hN2 V
      Module.finrank_pos hQ hs1 (hVacc hsome hnone) hβ0 hβ1
  exact ⟨proofLen, randomExponent, r, V, Fam, hrand, hproofLen, hkbound, hrobust⟩

end

end
end PCP.BGHSV05
