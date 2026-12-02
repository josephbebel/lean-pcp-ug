import Grassmann.Pseudorandom.Eq30.FirstThird.PrivateInvariance
import Grassmann.Pseudorandom.Eq30.Third.VFinalBatches

/-!
# The `M₁` invariance in final static batch coordinates

Part of the bound of `Term₁` (Lemma 7.2, pairing `M₁` with `M₃`) in equation (30) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). `MainTheorem.Eq30.firstRowFiber_thirdPrivate_invariant` shows that the `M₁` fiber does
not depend on the static `w` block or on any private `Q` static slot (a `q`-copy static
coordinate read only by the `M₃` factor), in the semantic batch coordinates, i.e. before the
Step 3 change of basis of §5.5. This file restates it in the final batch
coordinates and then in the outer split of Lemma 7.2
(`firstSplitRowFourierCoeff_termOneOuter_thirdPrivate_invariant`), as
`Grassmann.Pseudorandom.Eq30.Third.VFinalBatches` does for the `M₃` statement about `v`.

The transport `(data.semanticOuterGammaBarEquivFinal V).symm` is built from
`cleanKStaticOuterGammaBarSeparateEquiv` and changes only the `Gamma`/`GammaBar` pair, so the
pure-right `w` block and both halves of `Ω` are unchanged
(`semanticOuterGammaBarEquivFinal_symm_core_w`, `…_symm_omegaP`, `…_symm_omegaQ`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v w

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- **The `M₁` invariance, final coordinates.** If two final outer batches agree on the `P`
copy of `Ω` and on every core coordinate outside the pure-right `w` block, the `M₁` split-row
Fourier coefficients at the corresponding static assignments are equal. So the coefficient
does not depend on the `w` block or on the `Q` copy of `Ω`. -/
theorem MainTheorem.Eq30.firstSplitRowFourierCoeff_finalBatches_thirdPrivate_invariant
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (outer outer' : MainTheorem.Eq30.FinalStaticOuter data V)
    (homegaP : outer.1.2 = outer'.1.2)
    (hcore : ∀ c,
      (∀ j : Fin (NormalForm.BlockCounts.pureRightCount A), c ≠ Sum.inr j) →
        outer.1.1 c = outer'.1.1 c)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 0
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar
          psi deltaP deltaQ) liveFrequency =
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 0
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer' gammaBar
          psi deltaP deltaQ) liveFrequency := by
  classical
  have hgamma : (fun g => outer.1.1 (Sum.inl (Sum.inr g))) =
      (fun g => outer'.1.1 (Sum.inl (Sum.inr g))) := by
    funext g
    exact hcore _ (by intro j; simp)
  have hgammaBar :
      ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2 =
        ((data.semanticOuterGammaBarEquivFinal V).symm (outer', gammaBar)).2 := by
    rw [Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_gammaBar_eq,
      Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_gammaBar_eq,
      hgamma]
  have hcoreOld : ∀ c,
      (∀ j : Fin (NormalForm.BlockCounts.pureRightCount A), c ≠ Sum.inr j) →
      ((data.semanticOuterGammaBarEquivFinal V).symm
          (outer, gammaBar)).1.1.1 c =
        ((data.semanticOuterGammaBarEquivFinal V).symm
          (outer', gammaBar)).1.1.1 c := by
    intro c hc
    rcases c with (b | g) | wj
    · rw [Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_base,
        Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_base]
      exact hcore _ (by intro j; simp)
    · rw [Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_gamma,
        Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_gamma,
        hgamma]
    · exact absurd rfl (hc wj)
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_coreSplit,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_coreSplit,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 0,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 0,
    homegaP, hgammaBar]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  exact MainTheorem.Eq30.firstRowFiber_thirdPrivate_invariant data hnormal B F
    (data.paperRows hnormal) (fun _ => rfl) _ _ hcoreOld _ _ _ _ psi deltaP
    deltaQ
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data
      (data.paperRows hnormal) 0)
    liveFrequency

/-! ## The M3-private block under the paper's outer split -/

/-- Changing the M3-private block leaves every coordinate of the reconstructed final static
core outside the `w` block unchanged: the `g`, `Γ` and `v` coordinates read `common` or
`first`, and the `rRows` coordinate reads `common` or the `r13` block of `first`. This is the
`w` analogue of `termOneStaticOuterEquiv_symm_core_nonV`. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_core_nonW
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third third' : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (c : CleanKStaticCoreIndex
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
        A data.source.finePartition)
      (NormalForm.BlockCounts.pureRightCount A))
    (hc : ∀ j : Fin (NormalForm.BlockCounts.pureRightCount A),
      c ≠ Sum.inr j) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first), third)).1.1 c =
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first), third')).1.1 c := by
  rcases c with (((g | row) | j) | gm) | wj
  · rfl
  · -- the `rRows` block: either a common coordinate or the `r13` block of `first`;
    -- the M3-private change touches neither
    have key : ∀ t : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V,
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, first), t)).1.1
              (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) =
          Sum.elim (Sum.elim common (fun i => first (Sum.inl i)))
            (fun i => t (Sum.inl i))
            (MainTheorem.Eq30.termOneStaticCoreEquiv data
              (Sum.inl (Sum.inl (Sum.inl (Sum.inr
                (finCongr data.countsMatch.rRows_eq.symm row)))))) :=
      fun _ => rfl
    rw [key third, key third', MainTheorem.Eq30.termOneStaticCoreEquiv_rRows]
    rcases hsplit : MainTheorem.Eq30.termOneRemovedRowEquiv data
        (finCongr data.countsMatch.rRows_eq.symm row) with cm | i
    · rfl
    · rfl
  · rfl
  · rfl
  · exact absurd rfl (hc wj)

/-- The `P` copy of `Ω` does not change when the M3-private block changes. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP_of_third
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third third' : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first), third)).1.2 =
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first), third')).1.2 := by
  rw [MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP,
    MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP]

/-- **The `M₁` split-row Fourier coefficient at the outer split of Lemma 7.2 does not depend
on the M3-private block.**

This is the paper's statement "λ₁ does not depend on `q_{Ω₁∪Ω₂}` and `w`" in the final static
coordinates. -/
theorem MainTheorem.Eq30.firstSplitRowFourierCoeff_termOneOuter_thirdPrivate_invariant
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third third' : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 0
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, first), third)) gammaBar psi deltaP deltaQ)
        liveFrequency =
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 0
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, first), third')) gammaBar psi deltaP deltaQ)
        liveFrequency :=
  MainTheorem.Eq30.firstSplitRowFourierCoeff_finalBatches_thirdPrivate_invariant
    data hnormal B hB F _ _
    (MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP_of_third data V
      common first third third')
    (MainTheorem.Eq30.termOneStaticOuterEquiv_symm_core_nonW data V
      common first third third')
    gammaBar psi deltaP deltaQ liveFrequency

end Grassmann.Pseudorandom
