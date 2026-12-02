import Grassmann.Pseudorandom.Eq30.Third.VInvariance
import Grassmann.Pseudorandom.Eq30.Third.OmegaFinalBatches

/-!
# The `v` invariance in final static batch coordinates

`Eq30.Third.VInvariance` proves that the `M₃` fiber in equation (30) of the proof of Lemma 7.2 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), does not depend on the static `v` block (the form-(18) variables `v` shared by `M₁` and
`M₂`, held fixed in the §7 Fourier expansion), in the static batch coordinates before Step 3 of §5.5
(`thirdRowFiber_v_invariant`). Step 3 changes the basis of the `u` variables, moving a part of `A₁₁`
into `A₁₂` and so enlarging `Γ` (the `A₁₂` pivots) and shrinking `Γ̄` (`GammaBar`). This file
transfers that statement to the final batch coordinates after Step 3
(`thirdSplitRowFourierCoeff_finalBatches_v_invariant`), as `Eq30.Third.OmegaFinalBatches` does for
the `Ω` sum law, and then to the split of the final outer assignment into common, `M₁`-private and
`M₃`-private blocks (`thirdSplitRowFourierCoeff_termOneOuter_v_invariant`).

The transfer needs no geometry: `(data.semanticOuterGammaBarEquivFinal V).symm` is built from
`cleanKStaticOuterGammaBarSeparateEquiv` on both sides, and that equivalence keeps the block
`Base := (Fin g ⊕ Fin rRows) ⊕ Fin v`, including the `v` block, in a factor on which the pure-left
`Gamma`/`GammaBar` basis change acts as the identity.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v w

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The `Base` block (`g`, `rRows`, `v`) of the static core reconstructed by the inverse Step-3
transport equals the `Base` block of the final static core. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_base
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (b : (Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).1.1.1
        (Sum.inl (Sum.inl b)) = outer.1.1 (Sum.inl (Sum.inl b)) := rfl

/-- The pure-right `w` block of the static core reconstructed by the inverse Step-3 transport equals
the `w` block of the final static core. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_w
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).1.1.1
        (Sum.inr j) = outer.1.1 (Sum.inr j) := rfl

/-- The `Gamma` block reconstructed by the inverse Step-3 transport is obtained by the inverse
pure-left pair change from the final `Gamma` block and the final `GammaBar` batch alone. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_gamma
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (j : Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)) :
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).1.1.1
        (Sum.inl (Sum.inr j)) =
      ((data.semanticPureLeftPairEquivFinal V).symm
        ((fun g => outer.1.1 (Sum.inl (Sum.inr g))), gammaBar)).1 j := rfl

/-- The `GammaBar` batch reconstructed by the inverse Step-3 transport is obtained by the inverse
pure-left pair change from the final `Gamma` block and the final `GammaBar` batch alone. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_gammaBar_eq
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2 =
      ((data.semanticPureLeftPairEquivFinal V).symm
        ((fun g => outer.1.1 (Sum.inl (Sum.inr g))), gammaBar)).2 := rfl

/-- A final static batch is the static assignment, in the coordinates before Step 3, whose outer
assignment consists of the reconstructed static core and the two `Ω` halves of the final outer
assignment, and whose `GammaBar` batch is the reconstructed one. This is the analogue of
`MainTheorem.Eq30.semanticStaticOfFinalBatches_omegaSplit` with the core, rather than the `Ω`
halves, made explicit. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_coreSplit
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ =
      MainTheorem.Eq30.staticAssignmentOfBatches data V
        (((((data.semanticOuterGammaBarEquivFinal V).symm
              (outer, gammaBar)).1.1.1, outer.1.2), outer.2))
        (((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2)
        psi deltaP deltaQ := by
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticBatches]
  have hfst : ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer, gammaBar)).1 =
      ((((data.semanticOuterGammaBarEquivFinal V).symm
        (outer, gammaBar)).1.1.1, outer.1.2), outer.2) := rfl
  exact congrArg (fun o => MainTheorem.Eq30.staticAssignmentOfBatches data V o
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2
    psi deltaP deltaQ) hfst

/-- For an orthogonal pairing `B`, the `M₃` split-row Fourier coefficient at a final static batch is
unchanged when the outer assignment is changed only on the `v` block of its static core (with both
`Ω` halves kept). -/
theorem MainTheorem.Eq30.thirdSplitRowFourierCoeff_finalBatches_v_invariant
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (outer outer' : MainTheorem.Eq30.FinalStaticOuter data V)
    (homegaP : outer.1.2 = outer'.1.2) (homegaQ : outer.2 = outer'.2)
    (hcore : ∀ c, (∀ j : Fin (NormalForm.BlockCounts.coreIntersectionCount A),
        c ≠ Sum.inl (Sum.inl (Sum.inr j))) → outer.1.1 c = outer'.1.1 c)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar
          psi deltaP deltaQ) liveFrequency =
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2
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
      (∀ j : Fin (NormalForm.BlockCounts.coreIntersectionCount A),
        c ≠ Sum.inl (Sum.inl (Sum.inr j))) →
      ((data.semanticOuterGammaBarEquivFinal V).symm
          (outer, gammaBar)).1.1.1 c =
        ((data.semanticOuterGammaBarEquivFinal V).symm
          (outer', gammaBar)).1.1.1 c := by
    intro c hc
    rcases c with (b | g) | w
    · rcases b with b | j
      · rw [Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_base,
          Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_base]
        exact hcore _ (by intro j; simp)
      · exact absurd rfl (hc j)
    · rw [Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_gamma,
        Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_gamma,
        hgamma]
    · rw [Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_w,
        Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_w]
      exact hcore _ (by intro j; simp)
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_coreSplit,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_coreSplit,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 2,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 2,
    homegaP, homegaQ, hgammaBar]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  exact MainTheorem.Eq30.thirdRowFiber_v_invariant data hnormal B F
    (data.paperRows hnormal) (fun _ => rfl) _ _ hcoreOld _ _ _ psi deltaP deltaQ
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data
      (data.paperRows hnormal) 2) liveFrequency

/-! ## The `v` block under the split into common and private outer blocks -/

/-- The core reindex `termOneStaticCoreEquiv` at a removed-row (`rRows`) coordinate, split by
`termOneRemovedRowEquiv` into a common coordinate or an `M₁`-private coordinate. -/
theorem MainTheorem.Eq30.termOneStaticCoreEquiv_rRows
    (data : Basis26.NormalForm A) (row : Fin data.HN.carriers.rRows) :
    MainTheorem.Eq30.termOneStaticCoreEquiv data
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) =
      Sum.elim (fun cm => Sum.inl (Sum.inl (Sum.inl (Sum.inr cm))))
        (fun i => Sum.inl (Sum.inr (Sum.inl i)))
        (MainTheorem.Eq30.termOneRemovedRowEquiv data row) := by
  rcases h : MainTheorem.Eq30.termOneRemovedRowEquiv data row with cm | i <;>
    simp [MainTheorem.Eq30.termOneStaticCoreEquiv, h]

/-- The `v` analogue of `termOneStaticOuterEquiv_symm_omega_replace`: changing the `M₁`-private
block only on its `v` part leaves every coordinate outside the `v` block of the reconstructed final
static core unchanged. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_core_nonV
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first first' : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (hfirst : ∀ x, (∀ i : Fin data.HN.carriers.v, x ≠ Sum.inl (Sum.inr i)) →
      first x = first' x)
    (c : CleanKStaticCoreIndex
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
        A data.source.finePartition)
      (NormalForm.BlockCounts.pureRightCount A))
    (hc : ∀ j : Fin (NormalForm.BlockCounts.coreIntersectionCount A),
      c ≠ Sum.inl (Sum.inl (Sum.inr j))) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first), third)).1.1 c =
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first'), third)).1.1 c := by
  rcases c with (((g | row) | j) | gm) | wj
  · rfl
  · -- the `rRows` block: either a common coordinate or the hoisted `r13`
    -- block, and the `M₁`-private change touches neither
    have key : ∀ f : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V,
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, f), third)).1.1
              (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) =
          Sum.elim (Sum.elim common (fun i => f (Sum.inl i)))
            (fun i => third (Sum.inl i))
            (MainTheorem.Eq30.termOneStaticCoreEquiv data
              (Sum.inl (Sum.inl (Sum.inl (Sum.inr
                (finCongr data.countsMatch.rRows_eq.symm row)))))) :=
      fun _ => rfl
    rw [key first, key first', MainTheorem.Eq30.termOneStaticCoreEquiv_rRows]
    rcases hsplit : MainTheorem.Eq30.termOneRemovedRowEquiv data
        (finCongr data.countsMatch.rRows_eq.symm row) with cm | i
    · rfl
    · exact hfirst _ (by intro i; simp)
  · exact absurd rfl (hc j)
  · rfl
  · rfl

/-- Changing the `M₁`-private block only on its `v` part leaves the `P` half of `Ω` of the
reconstructed final outer assignment unchanged. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP_of_nonV
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first first' : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (hfirst : ∀ x, (∀ i : Fin data.HN.carriers.v, x ≠ Sum.inl (Sum.inr i)) →
      first x = first' x) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first), third)).1.2 =
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first'), third)).1.2 := by
  rw [MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP,
    MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP]
  funext o
  exact hfirst _ (by intro i; simp)

/-- For an orthogonal pairing `B`, the `M₃` split-row Fourier coefficient at the split outer
assignment does not depend on the `v` part of the `M₁`-private block.

This is the statement "λ₃ does not depend on `v, r(1)\r(3)`" in the proof of Lemma 7.2 of TR18-006,
in the final static coordinates; the paper's `r(1)\r(3) = r₁₂₄` lies inside the same `v` block. -/
theorem MainTheorem.Eq30.thirdSplitRowFourierCoeff_termOneOuter_v_invariant
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first first' : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (hfirst : ∀ x, (∀ i : Fin data.HN.carriers.v, x ≠ Sum.inl (Sum.inr i)) →
      first x = first' x)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, first), third)) gammaBar psi deltaP deltaQ)
        liveFrequency =
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, first'), third)) gammaBar psi deltaP deltaQ)
        liveFrequency :=
  MainTheorem.Eq30.thirdSplitRowFourierCoeff_finalBatches_v_invariant
    data hnormal B hB F _ _
    (MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP_of_nonV data V
      common first first' third hfirst)
    rfl
    (MainTheorem.Eq30.termOneStaticOuterEquiv_symm_core_nonV data V
      common first first' third hfirst)
    gammaBar psi deltaP deltaQ liveFrequency

end Grassmann.Pseudorandom
