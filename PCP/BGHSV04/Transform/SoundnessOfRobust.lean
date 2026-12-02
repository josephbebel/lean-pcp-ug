import PCP.BGHSV04.Basic
import PCP.Composition.PaperSoundness

/-!
# Expected robustness implies soundness

If a PCPP verifier has expected robustness `rho` (the expected distance of its local view from
the accepting set is at least `rho` on inputs far from the language), then it accepts such inputs
with probability at most `1 - rho`, because the local distance is at most `1` and vanishes on
accepting views.  `PCPPVerifier.soundness_of_robustSoundness` states this.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.RobustLTC

noncomputable section

namespace PCPPVerifier

variable {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  {L : PairLanguage X K answerBits} {δ s : ℝ}

/-- Expected robustness `rho` implies soundness error `1 - rho`: if the expected distance of the
local view from the accepting set is at least `rho` on every input `δ`-far from the language, then
the verifier accepts every such input, with every proof, with probability at most `1 - rho`. -/
theorem soundness_of_robustSoundness
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {rho : ℝ} (hrobust : V.RobustSoundness rho) :
    ∀ x y, IsFarFromLanguage L x y δ → ∀ π : Fin proofLen → Fin (2 ^ answerBits),
      V.toQueryVerifier.acceptanceProb x (combineProof y π) ≤ 1 - rho := by
  classical
  intro x y hfar π
  let A : Rand → Prop := fun R =>
    V.toQueryVerifier.accepts x (combineProof y π) R
  let d : Rand → ℝ := fun R =>
    V.localDistToAccept x (combineProof y π) R
  have hpoint : ∀ R, d R ≤ if A R then (0 : ℝ) else 1 := by
    intro R
    by_cases hR : A R
    · have hR' : V.toQueryVerifier.acceptLocal x R
          (V.toQueryVerifier.localView x (combineProof y π) R) := by
        change V.toQueryVerifier.acceptLocal x R
          (V.toQueryVerifier.localView x (combineProof y π) R) at hR
        exact hR
      have hle : d R ≤ 0 := by
        unfold d localDistToAccept
        calc
          _ ≤ RobustLTC.relativeDistance
              (V.toQueryVerifier.localView x (combineProof y π) R)
              (V.toQueryVerifier.localView x (combineProof y π) R) :=
            RobustLTC.distanceToCode_le hR'
          _ = 0 := by simp [RobustLTC.relativeDistance]
      have hnonneg : 0 ≤ d R := by
        exact RobustLTC.distanceToCode_nonneg _ _
      have hzero : d R = 0 := le_antisymm hle hnonneg
      simp [A, hR, hzero]
    · have hle : d R ≤ 1 := V.localDistToAccept_le_one x
        (combineProof y π) R
      simp [A, hR]
      exact hle
  have havg : Probability.avg d ≤ Probability.eventProb (fun R => ¬ A R) := by
    calc
      Probability.avg d ≤ Probability.avg (fun R => if A R then (0 : ℝ) else 1) :=
        Probability.avg_le_avg hpoint
      _ = Probability.eventProb (fun R => ¬ A R) := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext R
        by_cases hR : A R <;> simp [hR]
  have hcomp : Probability.eventProb (fun R => ¬ A R) = 1 - Probability.eventProb A :=
    Probability.eventProb_not_eq_one_sub A
  have hρ : rho ≤ 1 - Probability.eventProb A := by
    calc
      rho ≤ Probability.avg d := by simpa [d] using hrobust x y hfar π
      _ ≤ Probability.eventProb (fun R => ¬ A R) := havg
      _ = 1 - Probability.eventProb A := hcomp
  have hρ' : rho ≤ 1 -
      V.toQueryVerifier.acceptanceProb x (combineProof y π) := by
    simpa [A, PCP.QueryPCPVerifier.acceptanceProb] using hρ
  linarith

end PCPPVerifier

end
end
end PCP.BGHSV04
