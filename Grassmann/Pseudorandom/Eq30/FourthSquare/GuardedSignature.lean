import Grassmann.Pseudorandom.Eq30.FourthSource.FrequencySignature

/-!
# Fourth-frequency signature on source pairs with equal live and `Psi7b` frequencies

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The ordered pairs of fourth
sources that survive in the `M₄` square (the square of `λ̂₄` in the Term₂ Cauchy–Schwarz) have
equal live and `Psi7b` frequencies (`Psi7b`: the `z_{Ψ₇b}` coordinates of the rows `A₇b` of the
§5.5 Step 2 split of `A₇`). Their characteristic-two sum therefore satisfies the complete
fourth-frequency signature of `Grassmann.Pseudorandom.Eq30.FourthSource.Signature`: its private
P-tail (the static `p_{Δ[2:m]}` coordinates) is the Lemma A.3 tail shear of its private Q-tail
(`q_{Δ[2:m]}`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Equal live and `Psi7b` frequencies on two complete fourth sources force
the private-tail shear relation on their characteristic-two sum. -/
theorem Basis26.Source.fourthPairPrivateDeltaFrequency_p_eq_tailShear_q
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (first second : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → V)
    (hlive :
      source.fourthLiveFrequency A hnormal hUsup first =
        source.fourthLiveFrequency A hnormal hUsup second)
    (hpsi :
      source.fourthPsiFrequency A hnormal hUsup first =
        source.fourthPsiFrequency A hnormal hUsup second) :
    (fun j : source.finePartition.deltaTail =>
      source.fourthPrivateDeltaFrequency A hnormal hUsup (first + second)
        (Sum.inl (source.deltaTailIndexEquiv j))) =
      source.fourthTailShearFrequency
        (fun j : source.finePartition.deltaTail =>
          source.fourthPrivateDeltaFrequency A hnormal hUsup (first + second)
            (Sum.inr (source.deltaTailIndexEquiv j))) := by
  classical
  apply source.fourthPrivateDeltaFrequency_p_eq_tailShear_q
    A hnormal hUsup
  · unfold Basis26.Source.fourthLiveFrequency
    change dualFrequencyAction
      (source.fourthSourceLiveMap A hnormal hUsup)
        (fun input => first input + second input) = 0
    rw [dualFrequencyAction_add]
    funext output
    have hliveApply := congrFun hlive output
    unfold Basis26.Source.fourthLiveFrequency at hliveApply
    rw [hliveApply]
    exact add_self_eq_zero_of_f2 _
  · funext psi
    unfold Basis26.Source.fourthPsiFrequency
    change dualFrequencyAction
      (LinearMap.pi (fun _ : Unit =>
        source.fourthSourcePsiReadout A hnormal hUsup psi))
        (fun input => first input + second input) () = 0
    rw [dualFrequencyAction_add]
    change
      dualFrequencyAction
          (LinearMap.pi (fun _ : Unit =>
            source.fourthSourcePsiReadout A hnormal hUsup psi)) first () +
        dualFrequencyAction
          (LinearMap.pi (fun _ : Unit =>
            source.fourthSourcePsiReadout A hnormal hUsup psi)) second () = 0
    have hpsiApply := congrFun hpsi psi
    unfold Basis26.Source.fourthPsiFrequency at hpsiApply
    rw [hpsiApply]
    exact add_self_eq_zero_of_f2 _

end Grassmann.Pseudorandom
