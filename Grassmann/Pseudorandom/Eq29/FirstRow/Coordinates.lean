import Grassmann.Pseudorandom.Eq29.CoefficientMaps.FourthFactorInjectiveMap
import Grassmann.Pseudorandom.Eq30.StaticPQ.Shear

/-!
# First-row coordinates of equation (26)

This file defines the index map `firstInputRowCleanKTarget` from the complete first-row display
of equation (26) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), with its eight static and seven live blocks, into the
Section 7 split index `CleanKAmbientSplitIndex` (static coordinates, held fixed, followed by the
live `K` coordinates that §7 Fourier-expands, with the `σ(·)` shifts removed), and its restriction
`firstInputRowOfK1` to the seven live `K₁` rows; both are injective.  Naming every first-row
coordinate lets the construction change all first-row basis vectors at once, rather than only
the seven live `K₁` rows completed by an arbitrary basis extension.
-/

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

/-- The fourwise-intersection `g` coordinate in the clean static index. -/
def cleanKStaticGIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin g) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inl i))))))))

/-- The first-three-intersection `r(1)` coordinate in the clean static index. -/
def cleanKStaticRRowsIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin rRows) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inr i))))))))

/-- The interactive-core `v` coordinate in the clean static index. -/
def cleanKStaticVIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin v) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inr i)))))))

/-- The `u_Γ` coordinate in the clean static index. -/
def cleanKStaticGammaIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin gamma) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))

/-- The `u_Γ̄` coordinate in the clean static index. -/
def cleanKStaticGammaBarIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin gammaBar) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inr i))

/--
The complete equation-(26) first-row display as a map into the clean split index.

The eight static blocks are `g,r(1),v,p_Δtail,p_Ω₁,p_Ω₂,u_Γ,u_Γ̄`; the seven
live blocks are the `K₁` coordinates
`p_Δ₀',p_Δ₀'',p_Δ₁,y_Φ₁,y_Φ₂,y_Φ₅,y_Φ₆` of `eq29ClearedK1Target`.
-/
def firstInputRowCleanKTarget
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    FirstInputRowsIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar sigma1 sigma2 phi5 phi6 →
      CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 d0Left d0Right delta1
  | Sum.inr i =>
      Sum.inr (eq29ClearedK1Target
        (sigma3 := sigma3) (sigma4 := sigma4) (eq29ClearedK1_Y6 i))
  | Sum.inl (Sum.inr i) =>
      Sum.inr (eq29ClearedK1Target
        (sigma3 := sigma3) (sigma4 := sigma4) (eq29ClearedK1_Y5 i))
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      Sum.inr (eq29ClearedK1Target
        (sigma3 := sigma3) (sigma4 := sigma4) (eq29ClearedK1_Y2 i))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      Sum.inr (eq29ClearedK1Target
        (sigma3 := sigma3) (sigma4 := sigma4) (eq29ClearedK1_Y1 i))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
      Sum.inl (cleanKStaticGammaBarIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) =>
      Sum.inl (cleanKStaticGammaIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))) =>
      Sum.inl (cleanKStaticOmega2PIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inr i))))))) =>
      Sum.inl (cleanKStaticOmega1PIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr i)))))))) =>
      Sum.inl (cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))))) =>
      Sum.inr (eq29ClearedK1Target
        (sigma3 := sigma3) (sigma4 := sigma4) (eq29ClearedK1_P1 i))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))))))) =>
      Sum.inr (eq29ClearedK1Target
        (sigma3 := sigma3) (sigma4 := sigma4) (eq29ClearedK1_P0pp i))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))))))) =>
      Sum.inr (eq29ClearedK1Target
        (sigma3 := sigma3) (sigma4 := sigma4) (eq29ClearedK1_P0 i))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr i)))))))))))) =>
      Sum.inl (cleanKStaticVIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr i))))))))))))) =>
      Sum.inl (cleanKStaticRRowsIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl i))))))))))))) =>
      Sum.inl (cleanKStaticGIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i)

/-- The embedding of the seven live `K₁` rows into the complete equation-(26) first-row
display.  This is the row-side counterpart of `eq29ClearedK1Target`. -/
def firstInputRowOfK1
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar
      sigma1 sigma2 phi5 phi6 : ℕ} :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 d0Left d0Right delta1 →
      FirstInputRowsIndex g rRows v d0Left d0Right delta1 deltaTail omega1
        omega2 gamma gammaBar sigma1 sigma2 phi5 phi6
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      Sum.inl (Sum.inl (Sum.inr i))
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (Sum.inr i)
  | Sum.inl (Sum.inr i) => Sum.inr i
  | Sum.inr (Sum.inl (Sum.inl i)) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))))))))
  | Sum.inr (Sum.inl (Sum.inr i)) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))))))
  | Sum.inr (Sum.inr i) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))))))

/-- The complete first-row target restricted to the live `K₁` rows is the `K₁` target map
`eq29ClearedK1Target`. -/
@[simp] theorem firstInputRowCleanKTarget_firstInputRowOfK1
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ)
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 d0Left d0Right
      delta1) :
    firstInputRowCleanKTarget g rRows v d0Left d0Right delta1 deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6
        (firstInputRowOfK1 k) =
      Sum.inr (eq29ClearedK1Target (sigma3 := sigma3)
        (sigma4 := sigma4) k) := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k) <;> rfl

/-- Distinct `K₁` blocks remain distinct after embedding into the complete
first-row display. -/
theorem firstInputRowOfK1_injective
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar
      sigma1 sigma2 phi5 phi6 : ℕ) :
    Function.Injective
      (firstInputRowOfK1 (g := g) (rRows := rRows) (v := v)
        (d0Left := d0Left) (d0Right := d0Right) (delta1 := delta1)
        (deltaTail := deltaTail) (omega1 := omega1) (omega2 := omega2)
        (gamma := gamma) (gammaBar := gammaBar) (sigma1 := sigma1)
        (sigma2 := sigma2) (phi5 := phi5) (phi6 := phi6)) := by
  intro a b h
  rcases a with (((a | a) | a) | a) | ((a | a) | a) <;>
    rcases b with (((b | b) | b) | b) | ((b | b) | b) <;>
      simp [firstInputRowOfK1] at h ⊢ <;>
      assumption

/-- The complete first-row target display `firstInputRowCleanKTarget` is injective. -/
theorem firstInputRowCleanKTarget_injective
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Function.Injective
      (firstInputRowCleanKTarget g rRows v d0Left d0Right delta1 deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6) := by
  intro x y h
  rcases x with ((((((((((((((x | x) | x) | x) | x) | x) | x) | x) | x) | x) |
    x) | x) | x) | x) | x) <;>
    rcases y with ((((((((((((((y | y) | y) | y) | y) | y) | y) | y) | y) | y) |
      y) | y) | y) | y) | y) <;>
    simp [firstInputRowCleanKTarget, cleanKStaticGIndex, cleanKStaticRRowsIndex,
      cleanKStaticVIndex, cleanKStaticGammaIndex, cleanKStaticGammaBarIndex,
      cleanKStaticDeltaTailPIndex, cleanKStaticOmega1PIndex,
      cleanKStaticOmega2PIndex, eq29ClearedK1_Y1,
      eq29ClearedK1_Y2, eq29ClearedK1_Y5,
      eq29ClearedK1_Y6, eq29ClearedK1_P0,
      eq29ClearedK1_P0pp, eq29ClearedK1_P1,
      eq29ClearedK1Target, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
      cleanKAYZ_Y5Index, cleanKAYZ_Y6Index, cleanKPQ_P0Index,
      cleanKPQ_P0ppIndex, cleanKPQ_P1Index] at h ⊢ <;>
    assumption

end Grassmann.Pseudorandom
