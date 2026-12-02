import Invariance.Mossel.CJ.TwoMass
import Invariance.Mossel.CJ.MomentMatching

/-!
# Two-mass Taylor data from degree-two moment matching

This file supplies the algebraic step in the proof of Theorem 4.1 of Mossel, *Gaussian bounds
for noise correlation of functions* (the invariance principle, called CJ in Lean names): after
the one-coordinate Taylor expansion, every term of degree `< 3` is a degree-at-most-two
expression in the active one-coordinate ensemble, with coefficients depending on the outside
fiber. Degree-two moment matching therefore identifies the source and target low Taylor sums.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/--
Expectation over `PB × P` of a fiber-dependent degree-at-most-two expression
`basisDegreeTwoEval basis (c0 β) (c1 β) (c2 β) ω`.

The finite type `Β` is the outside fiber and `Ω` is the active one-coordinate space. This is the
shape of the low-order Taylor terms in the proof of Theorem 4.1 of Mossel.
-/
def degreeTwoFiberLowExpectation
    {Β Ω : Type*} [Fintype Β] [Fintype Ω] {m : ℕ}
    (PB : FiniteProbabilityMass Β) (P : FiniteProbabilityMass Ω)
    (basis : Fin (m + 1) → Ω → ℝ)
    (c0 : Β → ℝ)
    (c1 : Β → Fin (m + 1) → ℝ)
    (c2 : Β → Fin (m + 1) → Fin (m + 1) → ℝ) : ℝ :=
  (PB.prod P).avg
    (fun z : Β × Ω =>
      basisDegreeTwoEval basis (c0 z.1) (c1 z.1) (c2 z.1) z.2)

/--
Degree-two moment matching identifies every fiber-dependent low Taylor term.
-/
theorem degreeTwoFiberLowExpectation_eq_of_momentMatch
    {Β ΩR ΩS : Type*} [Fintype Β] [Fintype ΩR] [Fintype ΩS] {m : ℕ}
    (PB : FiniteProbabilityMass Β)
    {PR : FiniteProbabilityMass ΩR} {PS : FiniteProbabilityMass ΩS}
    {basisR : Fin (m + 1) → ΩR → ℝ}
    {basisS : Fin (m + 1) → ΩS → ℝ}
    (H : DegreeTwoMomentMatch PR PS basisR basisS)
    (c0 : Β → ℝ)
    (c1 : Β → Fin (m + 1) → ℝ)
    (c2 : Β → Fin (m + 1) → Fin (m + 1) → ℝ) :
    degreeTwoFiberLowExpectation PB PR basisR c0 c1 c2 =
      degreeTwoFiberLowExpectation PB PS basisS c0 c1 c2 := by
  simpa [degreeTwoFiberLowExpectation] using
    H.avg_prod_basisDegreeTwoEval_eq PB c0 c1 c2

namespace CJCoordinateTwoMassRawTaylorData

variable {Β ΩR ΩS ι : Type*} [Fintype Β] [Fintype ΩR] [Fintype ΩS] [Fintype ι]

/--
Construct `CJCoordinateTwoMassRawTaylorData` from fiberwise degree-two low Taylor coefficients
and degree-two moment matching.

The Taylor remainder, centering, and second-moment estimates remain hypotheses; this constructor
discharges only the cancellation of the low Taylor terms.
-/
def ofFiberDegreeTwoMomentMatching
    {m k d : ℕ}
    (PB : FiniteProbabilityMass Β)
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (basisR : Fin (m + 1) → ΩR → ℝ)
    (basisS : Fin (m + 1) → ΩS → ℝ)
    (H : DegreeTwoMomentMatch PR PS basisR basisS)
    {B I ER ES : ℝ}
    (R : Fin k → Β × ΩR → ℝ)
    (S : Fin k → Β × ΩS → ℝ)
    (c0 : ι → Β → ℝ)
    (c1 : ι → Β → Fin (m + 1) → ℝ)
    (c2 : ι → Β → Fin (m + 1) → Fin (m + 1) → ℝ)
    (hR_taylor :
      |ER - ∑ a : ι,
          degreeTwoFiberLowExpectation PB PR basisR (c0 a) (c1 a) (c2 a)| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (PB.prod PR).avg (fun ω : Β × ΩR => |R a ω * R b ω * R c ω|)))
    (hS_taylor :
      |ES - ∑ a : ι,
          degreeTwoFiberLowExpectation PB PS basisS (c0 a) (c1 a) (c2 a)| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (PB.prod PS).avg (fun ω : Β × ΩS => |S a ω * S b ω * S c ω|)))
    (hR_mean : ∀ j : Fin k, (PB.prod PR).avg (R j) = 0)
    (hS_mean : ∀ j : Fin k, (PB.prod PS).avg (S j) = 0)
    (hR_second : ∀ j : Fin k, (PB.prod PR).secondMoment (R j) ≤ I)
    (hS_second : ∀ j : Fin k, (PB.prod PS).secondMoment (S j) ≤ I) :
    CJCoordinateTwoMassRawTaylorData
      (ΩR := Β × ΩR) (ΩS := Β × ΩS) (ι := ι)
      (PB.prod PR) (PB.prod PS) k d B I ER ES where
  R := R
  S := S
  lowR := fun a : ι =>
    degreeTwoFiberLowExpectation PB PR basisR (c0 a) (c1 a) (c2 a)
  lowS := fun a : ι =>
    degreeTwoFiberLowExpectation PB PS basisS (c0 a) (c1 a) (c2 a)
  low_match := by
    intro a
    exact degreeTwoFiberLowExpectation_eq_of_momentMatch
      PB H (c0 a) (c1 a) (c2 a)
  R_taylor := hR_taylor
  S_taylor := hS_taylor
  R_mean := hR_mean
  S_mean := hS_mean
  R_second := hR_second
  S_second := hS_second

end CJCoordinateTwoMassRawTaylorData

end

end Invariance.Mossel
