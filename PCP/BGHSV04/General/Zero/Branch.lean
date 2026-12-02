import PCP.BGHSV04.General.BranchProjection
import PCP.BGHSV04.General.Zero.Claim84

/-!
# Claim 8.4 for the Zero-Propagation queries of the general-`m` verifier

This file is part of the formalization of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust
PCPs of Proximity*.  `zeroPropagation_avg_axisLineDistance_ge_claim84` is Claim 8.4 in general
ambient dimension: two consecutive stage tables that are `8ε`-close to polynomials violating
Equation (4) have expected distance at least `(1 - 19ε)/2` (relative to the two lines the test
reads) from acceptance by the Zero Propagation Test, over a uniformly random axis-parallel line.

`bundledPhysicalGeneralZeroDistance_ge_componentDistance` says that the distance of the verifier's
Zero-Propagation queries is at least the distance of any fixed component and stage.

This file composes the two.  What has to be checked is that the verifier's queries are the view
of Claim 8.4: the verifier reads side `1` at the sampled first-axis line `L`, side `0` at
`S^{-1}(L)` (`bundledPhysicalGeneralPoint`), and the interpolation nodes on `L`, which is
`zeroPropagationAxisLineView` for the two stage tables `x ↦ Π(x)(constraintSlot i c b)` and
`x ↦ Π(S^{-1} x)(constraintSlot i (c+1) b)`.  This is
`bundledPhysicalGeneralZeroProjection_eq_axisLineView`, and it holds for an arbitrary proof oracle
`Π`, as a soundness argument needs.

The result, `bundledPhysicalGeneralZeroBranch_avg_distance_ge_claim84`: the Zero-Propagation part of
the general-`m` verifier's local view has expected distance `Θ(1)` whenever some stage pair is close
to polynomials violating Equation (4).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- **The Zero-Propagation queries of the general-`m` verifier form an axis-parallel two-line
view.**

At a fixed component `(i, b)` and stage `c`, the Zero-Propagation queries at the line base
`zeroBase` (side `1`, side `0` and the interpolation nodes) read exactly
`zeroPropagationAxisLineView 0 nodes` of the two stage tables
`x ↦ oracle (bundledPhysicalZeroLinePoint 1 x) (constraintSlot i c.castSucc b)` and
`x ↦ oracle (bundledPhysicalZeroLinePoint 0 x) (constraintSlot i c.succ b)`.  This holds for an
arbitrary proof oracle. -/
theorem bundledPhysicalGeneralZeroProjection_eq_axisLineView
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (c : Fin (n + 1)) (i : Fin l) (b : Fin 2) :
    (fun q => oracle (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
        (Sum.inr (Sum.inr (Sum.inl q))))
        (bundledPhysicalGeneralZeroComponentCoordinate c i b q)) =
      zeroPropagationAxisLineView (0 : Fin (n + 1)) nodes
        (fun x => oracle (bundledPhysicalZeroLinePoint (1 : Fin 2) x)
          (constraintSlot i c.castSucc b))
        (fun x => oracle (bundledPhysicalZeroLinePoint (0 : Fin 2) x)
          (constraintSlot i c.succ b))
        zeroBase := by
  funext q
  cases q with
  | inl q =>
      obtain ⟨side, t⟩ := q
      fin_cases side <;> rfl
  | inr k => rfl

set_option maxHeartbeats 1200000 in
/-- **Claim 8.4 for the general-`m` verifier's Zero-Propagation queries.**

If, at some component `(i, b)` and stage `c`, the two stage tables of
`bundledPhysicalGeneralZeroProjection_eq_axisLineView` are `8ε`-close to polynomials `Pprev`,
`Pcurr` of total degree at most `correctedDegree` with `Pcurr ≠ mvZeroPropagationInterpolant 0
nodes Pprev` (Equation (4) fails as polynomials), `lineDegree ≤ correctedDegree` and
`(correctedDegree + h)/|F| ≤ ε`, then the Zero-Propagation view has expected distance at least
`(|Fin 2 × F| / |zeroPropagationQueryIndex F h|)·(1 - 19ε)/2` from
`bundledPhysicalGeneralZeroAcceptingCode lineDegree nodes`, the expectation being over the
first-axis line base. -/
theorem bundledPhysicalGeneralZeroBranch_avg_distance_ge_claim84
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h lineDegree correctedDegree : ℕ} {ε : ℝ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (c : Fin (n + 1)) (i : Fin l) (b : Fin 2)
    (Pprev Pcurr : MvPolynomial (Fin (n + 1)) F)
    (hdegPrev : Pprev.totalDegree ≤ correctedDegree)
    (hdegCurr : Pcurr.totalDegree ≤ correctedDegree)
    (hlineDegree : lineDegree ≤ correctedDegree)
    (hclosePrev : relativeDistance
      (fun x => oracle (bundledPhysicalZeroLinePoint (1 : Fin 2) x)
        (constraintSlot i c.castSucc b))
      (fun x => MvPolynomial.eval x Pprev) ≤ 8 * ε)
    (hcloseCurr : relativeDistance
      (fun x => oracle (bundledPhysicalZeroLinePoint (0 : Fin 2) x)
        (constraintSlot i c.succ b))
      (fun x => MvPolynomial.eval x Pcurr) ≤ 8 * ε)
    (hviolate : Pcurr ≠
      mvZeroPropagationInterpolant (0 : Fin (n + 1)) nodes Pprev)
    (hroot : ((correctedDegree + h : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) * ((1 - 19 * ε) / 2) ≤
      Probability.avg (fun zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)) =>
        distanceToCode
          (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) lineDegree nodes)
          (fun q => oracle (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
            (Sum.inr (Sum.inr (Sum.inl q)))))) := by
  classical
  have hclaim := zeroPropagation_avg_axisLineDistance_ge_claim84
    (F := F) (d := n + 1) (h := h) (lineDegree := lineDegree)
    (correctedDegree := correctedDegree) (ε := ε)
    (0 : Fin (n + 1)) nodes
    (fun x => oracle (bundledPhysicalZeroLinePoint (1 : Fin 2) x)
      (constraintSlot i c.castSucc b))
    (fun x => oracle (bundledPhysicalZeroLinePoint (0 : Fin 2) x)
      (constraintSlot i c.succ b))
    Pprev Pcurr hdegPrev hdegCurr hlineDegree hclosePrev hcloseCurr hviolate hroot
  refine hclaim.trans (Probability.avg_le_avg ?_)
  intro zeroBase
  have hproj := bundledPhysicalGeneralZeroProjection_eq_axisLineView
    direction pivot nodes r zeroBase oracle c i b
  rw [← hproj]
  exact bundledPhysicalGeneralZeroDistance_ge_componentDistance
    lineDegree nodes c i b
    (fun q => oracle (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
      (Sum.inr (Sum.inr (Sum.inl q)))))

end

end
end PCP.BGHSV04
