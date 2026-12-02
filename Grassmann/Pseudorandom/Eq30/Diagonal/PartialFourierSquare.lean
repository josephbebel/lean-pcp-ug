import Grassmann.Pseudorandom.Eq30.StaticBatch.IndexTransport

/-!
# Squares of fixed-static Fourier coefficients

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`; the *static*
coordinates are the others, and a fixed-static Fourier coefficient is one taken in the live
variables with the static values fixed. For a fixed live frequency, the square of the fixed-static
Fourier coefficient of a row factor, averaged over the static values, is by Parseval the sum of the
squared form-(18) Fourier coefficients over all frequencies with that live part
(`MainTheorem.Eq30.avg_paperSplitRowFourierCoeff_sq_eq_form18FiberMass`). This is the kind of mass
bounded in Lemma 7.2.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

/-- The square of the fixed-static Fourier coefficient of a row factor at `liveFrequency` is the
average over two live assignments `firstLive`, `secondLive` of the product of the two row factor
values and the character of `liveFrequency` at `firstLive + secondLive`. -/
theorem MainTheorem.Eq30.paperSplitRowFourierCoeff_sq_eq_livePairAverage
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff
          data B F rows s static liveFrequency ^ 2 =
      Probability.avg (fun firstLive : HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun secondLive : HVertex data.source.simultaneousLiveIndex V =>
          MainTheorem.Eq30.paperSplitRowFactor
                data F rows s static firstLive *
              MainTheorem.Eq30.paperSplitRowFactor
                data F rows s static secondLive *
            hCharacter B liveFrequency (firstLive + secondLive))) := by
  unfold MainTheorem.Eq30.paperSplitRowFourierCoeff fourierCoeff
  rw [pow_two, ← avg_avg_mul_separable]
  apply Probability.avg_eq_of_const
  intro firstLive
  apply Probability.avg_eq_of_const
  intro secondLive
  change
    _ =
      MainTheorem.Eq30.paperSplitRowFactor data F rows s static firstLive *
          MainTheorem.Eq30.paperSplitRowFactor data F rows s static secondLive *
        hCharacter B liveFrequency
          (fun i => firstLive i + secondLive i)
  rw [hCharacter_add_right B liveFrequency firstLive secondLive]
  ring

/-- For an orthogonal pairing `B` and a fixed live frequency, the average over static values of
the squared fixed-static Fourier coefficient of the `s`-th row of `paperRows` equals the sum, over
static frequencies, of the squared Fourier coefficient of the form-(18) row factor at the
frequency `Sum.elim staticFrequency liveFrequency` transported back by
`form18ToBasis26CoordinateEquiv`. -/
theorem MainTheorem.Eq30.avg_paperSplitRowFourierCoeff_sq_eq_form18FiberMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          (data.paperRows hnormal) s static liveFrequency ^ 2) =
      ∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
        fourierCoeff B
            (CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) s)
            (dualFrequencyAction
              (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
              (Sum.elim staticFrequency liveFrequency)) ^ 2 := by
  classical
  let coordinateEquiv := data.form18ToBasis26CoordinateEquiv hnormal
  have hinverse (frequency : data.source.simultaneousSplitIndex A → V) :
      dualFrequencyAction coordinateEquiv.toLinearMap
          (dualFrequencyAction coordinateEquiv.symm.toLinearMap frequency) =
        frequency := by
    rw [dualFrequencyAction_comp]
    have hcomp :
        coordinateEquiv.toLinearMap.comp coordinateEquiv.symm.toLinearMap =
          (LinearMap.id :
            (data.source.simultaneousSplitIndex A → F2) →ₗ[F2]
              (data.source.simultaneousSplitIndex A → F2)) := by
      apply LinearMap.ext
      intro assignment
      exact coordinateEquiv.apply_symm_apply assignment
    rw [hcomp, dualFrequencyAction_id]
  change
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      fourierCoeff B
          (fun live =>
            MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s
              (Sum.elim static live))
          liveFrequency ^ 2) = _
  rw [avg_fourierCoeff_restrict_fixedStatic_sum_sq B hB
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s)
    liveFrequency]
  apply Finset.sum_congr rfl
  intro staticFrequency _
  apply congrArg (fun coefficient : ℝ => coefficient ^ 2)
  rw [← MainTheorem.Eq30.paperSemanticRowFourierCoeff_eq_form18
    data hnormal B F s
    (dualFrequencyAction coordinateEquiv.symm.toLinearMap
      (Sum.elim staticFrequency liveFrequency))]
  rw [hinverse]

end Grassmann.Pseudorandom
