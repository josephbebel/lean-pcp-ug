import Invariance.Mossel.CJ.ScalarTaylorMomentMatching

/-!
# One-coordinate replacement step for the zeta smoother

This file proves the one-coordinate replacement step of the invariance principle (Theorem 4.1 of
Mossel, "Gaussian bounds for noise correlation of functions") for the explicit zeta smoother.
On a common outside fiber, if the source and target active coordinates have the same moments up
to degree two, then the second-order Taylor terms cancel, and the third-derivative bound of the
zeta smoother together with `L³/L²` hypercontractivity bounds on the increments bounds the
difference of the two expectations.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- The `j`-th linear increment `∑ₐ coeff j b a · basis a ω` at the point `z = (b, ω)`, where `b`
fixes the outside coordinates and `ω` is the active coordinate. -/
def fiberLinearIncrement {Β Ω : Type*} {m k : ℕ}
    (basis : Fin (m + 1) → Ω → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ)
    (j : Fin k) (z : Β × Ω) : ℝ :=
  basisLinearEval basis (coeff j z.1) z.2

namespace FiniteProbabilityMass

variable {Β ΩR ΩS : Type*} [Fintype Β] [Fintype ΩR] [Fintype ΩS]

/--
One-coordinate replacement estimate for the explicit zeta smoother. If the two laws `PR`, `PS`
of the active coordinate match moments through degree two, the increments satisfy
`‖·‖₃ ≤ η^{-d} ‖·‖₂` and have second moment at most `I`, then the expectations of
`truncSmoothApprox λ (base + increment)` under the two laws differ by at most
`2 (40/λ)/6 · k³ / η^{3d} · I^{3/2}`.
-/
theorem abs_avg_truncSmoothApprox_linearFiber_twoMass_le_eta_of_momentMatch
    {m k d : ℕ}
    (PB : FiniteProbabilityMass Β)
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {basisR : Fin (m + 1) → ΩR → ℝ}
    {basisS : Fin (m + 1) → ΩS → ℝ}
    (Hmatch : DegreeTwoMomentMatch PR PS basisR basisS)
    {lam η I : ℝ} (hlam : 0 < lam) (hη : 0 < η) (hI : 0 ≤ I)
    (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ)
    (hR_l3_l2 : ∀ j : Fin k,
      ((PB.prod PR).thirdAbsMoment
          (fiberLinearIncrement basisR coeff j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) *
          Real.sqrt
            ((PB.prod PR).secondMoment
              (fiberLinearIncrement basisR coeff j)))
    (hS_l3_l2 : ∀ j : Fin k,
      ((PB.prod PS).thirdAbsMoment
          (fiberLinearIncrement basisS coeff j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) *
          Real.sqrt
            ((PB.prod PS).secondMoment
              (fiberLinearIncrement basisS coeff j)))
    (hR_second : ∀ j : Fin k,
      (PB.prod PR).secondMoment (fiberLinearIncrement basisR coeff j) ≤ I)
    (hS_second : ∀ j : Fin k,
      (PB.prod PS).secondMoment (fiberLinearIncrement basisS coeff j) ≤ I) :
    |(PB.prod PR).avg
        (fun z : Β × ΩR =>
          truncSmoothApprox lam
            (fun j : Fin k => base z.1 j + fiberLinearIncrement basisR coeff j z)) -
      (PB.prod PS).avg
        (fun z : Β × ΩS =>
          truncSmoothApprox lam
            (fun j : Fin k => base z.1 j + fiberLinearIncrement basisS coeff j z))|
      ≤
    2 * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
      (I * Real.sqrt I) := by
  let lowR : Unit → ℝ := fun _ =>
    (PB.prod PR).avg
      (fun z : Β × ΩR =>
        scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base z.1)
          (fun j : Fin k => fiberLinearIncrement basisR coeff j z))
  let lowS : Unit → ℝ := fun _ =>
    (PB.prod PS).avg
      (fun z : Β × ΩS =>
        scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base z.1)
          (fun j : Fin k => fiberLinearIncrement basisS coeff j z))
  have hlow_total :
      lowR () = lowS () := by
    exact avg_prod_scalarTaylor2Sum_linearBasis_eq_of_momentMatch
      PB Hmatch (UniqueGames.mooExplicitZeta lam) base coeff
  have hlow : ∀ u : Unit, lowR u = lowS u := by
    intro u
    cases u
    exact hlow_total
  have hB : 0 ≤ (40 / lam) / 6 := by
    positivity
  have hR_taylor_raw :=
    Invariance.Mossel.FiniteProbabilityMass.abs_avg_truncSmoothApprox_add_sub_avg_scalarTaylor_le_orderedTriple
      (PB.prod PR)
      hlam
      (fun z : Β × ΩR => base z.1)
      (fun z : Β × ΩR => fun j : Fin k => fiberLinearIncrement basisR coeff j z)
  have hS_taylor_raw :=
    Invariance.Mossel.FiniteProbabilityMass.abs_avg_truncSmoothApprox_add_sub_avg_scalarTaylor_le_orderedTriple
      (PB.prod PS)
      hlam
      (fun z : Β × ΩS => base z.1)
      (fun z : Β × ΩS => fun j : Fin k => fiberLinearIncrement basisS coeff j z)
  have hR_taylor :
      |(PB.prod PR).avg
          (fun z : Β × ΩR =>
            truncSmoothApprox lam
              (fun j : Fin k => base z.1 j + fiberLinearIncrement basisR coeff j z)) -
          ∑ u : Unit, lowR u|
        ≤
      (40 / lam) / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (PB.prod PR).avg
            (fun z : Β × ΩR =>
              |fiberLinearIncrement basisR coeff a z *
                fiberLinearIncrement basisR coeff b z *
                fiberLinearIncrement basisR coeff c z|)) := by
    simpa [lowR, fiberLinearIncrement] using hR_taylor_raw
  have hS_taylor :
      |(PB.prod PS).avg
          (fun z : Β × ΩS =>
            truncSmoothApprox lam
              (fun j : Fin k => base z.1 j + fiberLinearIncrement basisS coeff j z)) -
          ∑ u : Unit, lowS u|
        ≤
      (40 / lam) / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (PB.prod PS).avg
            (fun z : Β × ΩS =>
              |fiberLinearIncrement basisS coeff a z *
                fiberLinearIncrement basisS coeff b z *
                fiberLinearIncrement basisS coeff c z|)) := by
    simpa [lowS, fiberLinearIncrement] using hS_taylor_raw
  exact
    cjOneCoordinateExpectationDifference_le_eta_of_taylor_twoMass
      (PB.prod PR) (PB.prod PS)
      (fun j : Fin k => fiberLinearIncrement basisR coeff j)
      (fun j : Fin k => fiberLinearIncrement basisS coeff j)
      ((PB.prod PR).avg
        (fun z : Β × ΩR =>
          truncSmoothApprox lam
            (fun j : Fin k => base z.1 j + fiberLinearIncrement basisR coeff j z)))
      ((PB.prod PS).avg
        (fun z : Β × ΩS =>
          truncSmoothApprox lam
            (fun j : Fin k => base z.1 j + fiberLinearIncrement basisS coeff j z)))
      lowR lowS hB hη hI hlow hR_taylor hS_taylor
      hR_l3_l2 hS_l3_l2 hR_second hS_second

end FiniteProbabilityMass

end

end Invariance.Mossel
