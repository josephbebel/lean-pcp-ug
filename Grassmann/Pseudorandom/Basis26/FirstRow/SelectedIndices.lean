import Grassmann.Pseudorandom.Eq29.FirstRow.Layout

/-!
# Basis-(26) indices for the selected first-row family

Index bookkeeping for the selected first-row family of the basis (26) (Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006, §5.5): the
`K₁` index at the numeric equation-(26) counts is identified with the `K₁` index at the counts of
the basis-(26) source, and the five private `Qt` blocks other than `Γ̄` are sent injectively to
static coordinates of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

/-- The `K₁` index `Eq29.ClearedK1Index` at one list of block counts, identified with the one at
equal counts, block by block (`finCongr`). -/
def Basis26.firstSelectedK1IndexEquiv
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1
      targetSigma1 targetSigma2 targetPhi5 targetPhi6 targetPsi7a
      targetD0Right targetDelta1 : ℕ}
    (hsigma1 : sigma1 = targetSigma1)
    (hsigma2 : sigma2 = targetSigma2)
    (hphi5 : phi5 = targetPhi5)
    (hphi6 : phi6 = targetPhi6)
    (hpsi7a : psi7a = targetPsi7a)
    (hd0Right : d0Right = targetD0Right)
    (hdelta1 : delta1 = targetDelta1) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 ≃
      Eq29.ClearedK1Index targetSigma1 targetSigma2 targetPhi5 targetPhi6
        targetPsi7a targetD0Right targetDelta1 :=
  Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.sumCongr
          (finCongr hsigma1)
          (finCongr hsigma2))
        (finCongr hphi5))
      (finCongr hphi6))
    (Equiv.sumCongr
      (Equiv.sumCongr
        (finCongr hpsi7a)
        (finCongr hd0Right))
      (finCongr hdelta1))

/-- The basis-(26) static coordinate selected by a private `Qt` coordinate other than `Γ̄`: an
`rRows` coordinate (shifted by `n0 + n1`), a `ΔTail`, `Ω₁` or `Ω₂` coordinate of the `P` copy,
or a common `v` coordinate. -/
def Basis26.firstSelectedPrivateStaticIndex
    {n0 n1 n2 n3 v deltaTail omega1 omega2
      targetG targetRRows targetV targetDeltaTail targetOmega1 targetOmega2
      targetGamma targetGammaBar targetW targetPsi7b : ℕ}
    (hrRows : n0 + n1 + n2 + n3 = targetRRows)
    (hv : v = targetV)
    (hdeltaTail : deltaTail = targetDeltaTail)
    (homega1 : omega1 = targetOmega1)
    (homega2 : omega2 = targetOmega2) :
    ((((Fin n2 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) ⊕ Fin v) →
      CleanKAmbientStaticIndex targetG targetRRows targetV targetDeltaTail
        targetOmega1 targetOmega2 targetGamma targetGammaBar targetW targetPsi7b
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl row))) =>
      cleanKStaticRRowsIndex targetG targetRRows targetV targetDeltaTail
        targetOmega1 targetOmega2 targetGamma targetGammaBar targetW targetPsi7b
        (Fin.cast hrRows
          ⟨n0 + n1 + row, by
            have hrow := row.isLt
            omega⟩)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr deltaTail))) =>
      cleanKStaticDeltaTailPIndex targetG targetRRows targetV targetDeltaTail
        targetOmega1 targetOmega2 targetGamma targetGammaBar targetW targetPsi7b
        (Fin.cast hdeltaTail deltaTail)
  | Sum.inl (Sum.inl (Sum.inr omega1)) =>
      cleanKStaticOmega1PIndex targetG targetRRows targetV targetDeltaTail
        targetOmega1 targetOmega2 targetGamma targetGammaBar targetW targetPsi7b
        (Fin.cast homega1 omega1)
  | Sum.inl (Sum.inr omega2) =>
      cleanKStaticOmega2PIndex targetG targetRRows targetV targetDeltaTail
        targetOmega1 targetOmega2 targetGamma targetGammaBar targetW targetPsi7b
        (Fin.cast homega2 omega2)
  | Sum.inr v =>
      cleanKStaticVIndex targetG targetRRows targetV targetDeltaTail
        targetOmega1 targetOmega2 targetGamma targetGammaBar targetW targetPsi7b
        (Fin.cast hv v)

/-- `firstSelectedPrivateStaticIndex` is injective: the five private `Qt` blocks other than `Γ̄`
select pairwise distinct basis-(26) static coordinates. -/
theorem Basis26.firstSelectedPrivateStaticIndex_injective
    {n0 n1 n2 n3 v deltaTail omega1 omega2
      targetG targetRRows targetV targetDeltaTail targetOmega1 targetOmega2
      targetGamma targetGammaBar targetW targetPsi7b : ℕ}
    (hrRows : n0 + n1 + n2 + n3 = targetRRows)
    (hv : v = targetV)
    (hdeltaTail : deltaTail = targetDeltaTail)
    (homega1 : omega1 = targetOmega1)
    (homega2 : omega2 = targetOmega2) :
    Function.Injective
      (Basis26.firstSelectedPrivateStaticIndex (targetG := targetG)
        (targetGamma := targetGamma) (targetGammaBar := targetGammaBar)
        (targetW := targetW) (targetPsi7b := targetPsi7b)
        hrRows hv hdeltaTail homega1 homega2) := by
  intro a b h
  rcases a with (((a | a) | a) | a) | a <;> rcases b with (((b | b) | b) | b) | b <;>
    simp only [Basis26.firstSelectedPrivateStaticIndex, cleanKStaticRRowsIndex,
      cleanKStaticVIndex, cleanKStaticDeltaTailPIndex, cleanKStaticOmega1PIndex,
      cleanKStaticOmega2PIndex, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h ⊢ <;>
    first
      | exact h.elim
      | (apply Fin.ext
         have hval := congrArg Fin.val h
         simp only [Fin.val_cast] at hval
         omega)

end Grassmann.Pseudorandom
