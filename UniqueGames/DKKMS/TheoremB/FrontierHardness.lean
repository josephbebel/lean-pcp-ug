import UniqueGames.DKKMS.TheoremB.Frontier
import Hardness.ThreeLin.Regular.ArithmeticFrontier
import PCP.Dinur.Encoded.FrontierHardness

/-! # NP-hardness of the weighted Unique Games and Max-Cut-Gain promises -/

namespace UniqueGames.DKKMS.TheoremB

open Cslib.Complexity Turing.MultiTapeTM Hardness.ThreeLin

/-- A polynomial reduction from the regular ThreeLin gap gives NP-hardness
for a target promise in its bit-string encoding. -/
theorem npHard_of_encodedRegularThreeLinReduction {T : Type} {E : InstanceEncoding T}
    {target : PromiseProblem T} {ε : ℝ} (hε : 0 < ε)
    (hred : EncodedGapReducesPoly bundledThreeLinEncoding E (Gap3LinYes ε)
      (Gap3LinNo (regularizationSoundness frontierArithmeticRegularizer))
      (fun x => x ∈ target.yes) (fun x => x ∈ target.no)) :
    PromiseProblem.NPHard encBits (PCP.Dinur.encodePromise E.embedding target) := by
  let s := regularizationSoundness frontierArithmeticRegularizer
  have hs : s < 1 := regularizationSoundness_lt_one _
  let e := min ε ((1 - s) / 2)
  have he : 0 < e := lt_min hε (by linarith)
  have hgap : s < 1 - e := by
    have hb : e ≤ (1 - s) / 2 := min_le_right _ _
    linarith
  obtain ⟨f, hf, hy, hn⟩ := hred
  apply (PCP.Dinur.encodePromise_npHard (regularThreeLinGap_npHard he hgap)).trans
  refine ⟨f, hf, ?_, ?_⟩
  · rintro _ ⟨I, ⟨_, a, ha⟩, rfl⟩
    have htol : e ≤ ε := min_le_left _ _
    obtain ⟨G, hG, hyes⟩ := hy I ⟨a, by linarith⟩
    exact ⟨G, hyes, hG.symm⟩
  · rintro _ ⟨I, ⟨_, hI⟩, rfl⟩
    obtain ⟨G, hG, hno⟩ := hn I hI
    exact ⟨G, hno, hG.symm⟩

/-- The weighted Unique Games gap with the same alphabet size on both sides. -/
def fixedAlphabetUniqueGameGap (K : ℕ) (γ : ℝ) (hsep : γ < 1 / 2) :
    PromiseProblem MultWeightedGame where
  yes := {Q | Q.sA = K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2)}
  no := {Q | Q.sA = K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.No γ}
  disjoint := by
    apply Set.disjoint_left.mpr
    rintro Q ⟨_, _, c, hc⟩ ⟨_, _, hn⟩
    exact (not_le_of_gt hsep) (hc.trans (hn c))

/-- Theorem B gives an NP-hard weighted Unique Games gap for every fixed
soundness strictly between zero and one half. -/
theorem fixedAlphabetUniqueGameGap_npHard (γ : ℝ) (hγ : 0 < γ) (hsep : γ < 1 / 2) :
    ∃ K : ℕ, 0 < K ∧ PromiseProblem.NPHard encBits
      (PCP.Dinur.encodePromise multWeightedGameEncoding.embedding
        (fixedAlphabetUniqueGameGap K γ hsep)) := by
  obtain ⟨ε, hε, K, hK, hred⟩ :=
    exists_encodedUGHalfPolyAt_fixedAlphabet_of_lt_one
      (regularizationSoundness frontierArithmeticRegularizer)
      (regularizationSoundness_lt_one _) γ hγ
  exact ⟨K, hK, npHard_of_encodedRegularThreeLinReduction hε hred⟩

/-- The separated Max-Cut-Gain promise in the small-gain regime. -/
def maxCutGainGap (ε : ℝ) (hε : 0 < ε) (hle : ε ≤ maxCutGainEpsMax) :
    PromiseProblem BundledGraph where
  yes := {G | ∃ t, 1 / 2 + ε ≤ G.cutFraction t}
  no := {G | ∀ t, G.cutFraction t ≤ 1 / 2 + maxCutGainC1Sharp * ε / Real.log (1 / ε)}
  disjoint := Set.disjoint_left.mpr fun G hy hn => maxCutGainSharp_separated hε hle G ⟨hy, hn⟩

/-- The separated Max-Cut-Gain promise is NP-hard under the concrete graph encoding. -/
theorem maxCutGainGap_npHard (ε : ℝ) (hε : 0 < ε) (hle : ε ≤ maxCutGainEpsMax) :
    PromiseProblem.NPHard encBits
      (PCP.Dinur.encodePromise Hardness.bundledGraphEncoding.embedding
        (maxCutGainGap ε hε hle)) := by
  let s := regularizationSoundness frontierArithmeticRegularizer
  have hs0 : 0 ≤ s := (show (0 : ℝ) ≤ 24 / 25 by norm_num).trans (le_max_left _ _)
  obtain ⟨ε₀, hε₀, hred⟩ :=
    maxCutGainSharp_frontierAt s hs0 (regularizationSoundness_lt_one _) ε hε hle
  exact npHard_of_encodedRegularThreeLinReduction hε₀ hred

end UniqueGames.DKKMS.TheoremB
