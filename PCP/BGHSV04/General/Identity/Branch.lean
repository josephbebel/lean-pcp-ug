import PCP.BGHSV04.General.BranchProjection
import PCP.BGHSV04.General.Identity.Claim82

/-!
# Claim 8.2 for the Identity test at general ambient dimension

Claim 8.2 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, at general
ambient dimension is `identity_avg_tapeFiberDistance_ge_claim82`, stated for an arbitrary
terminal-stage table read along the verifier's last-coordinate fiber. The Identity test of the
bundled verifier reads the whole bundled symbol `Π(lastCoordinateFiberPoint r.identityFiber t)`,
and `bundledPhysicalAlgebraicIdentityDistance_ge_componentDistance` says its distance to the
accepting code is at least the distance to zero of any one component `(i, b)`. The Identity test
is the same at dimension one and at general dimension, so that theorem applies here.

This file combines the two: the component-`(i, b)` readout along the fiber is the table
`x ↦ Π(x)(constraintSlot i (Fin.last (n+1)) b)`, for an arbitrary proof oracle `Π`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

set_option maxHeartbeats 1200000 in
/-- Claim 8.2 for the Identity test at general ambient dimension.

If, at some component `(i, b)`, the terminal-stage table of the proof oracle is `8ε`-close to a
nonzero polynomial of total degree at most `D`, with `D / |F| ≤ ε`, then the Identity test's view
has expected distance at least `1 - 9ε` from its accepting code, the expectation being over the
verifier's random tape. -/
theorem bundledPhysicalGeneralIdentityBranch_avg_distance_ge_claim82
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h D : ℕ} {ε : ℝ} (hl : 0 < l)
    (pivot : Y → Fin (n + 1))
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (i : Fin l) (b : Fin 2)
    (P : MvPolynomial (Fin (n + 1)) F)
    (hdeg : P.totalDegree ≤ D)
    (hclose : relativeDistance
      (fun x : Fin (n + 1) → F => oracle x (constraintSlot i (Fin.last (n + 1)) b))
      (fun x : Fin (n + 1) → F => MvPolynomial.eval x P) ≤ 8 * ε)
    (hnonzero : P ≠ 0)
    (hroot : (D : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    1 - 9 * ε ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
          (fun t : F => oracle (lastCoordinateFiberPoint r.identityFiber t))) := by
  classical
  have hclaim := identity_avg_tapeFiberDistance_ge_claim82 (Y := Y) (l := l) (h := h) (D := D)
    hl pivot
    (fun x : Fin (n + 1) → F => oracle x (constraintSlot i (Fin.last (n + 1)) b))
    P hdeg hclose hnonzero hroot
  refine hclaim.trans (Probability.avg_le_avg ?_)
  intro r
  exact bundledPhysicalAlgebraicIdentityDistance_ge_componentDistance i b
    (fun t : F => oracle (lastCoordinateFiberPoint r.identityFiber t))

end

end
end PCP.BGHSV04
