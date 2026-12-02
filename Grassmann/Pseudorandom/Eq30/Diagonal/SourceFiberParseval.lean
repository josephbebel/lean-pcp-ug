import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierSquare

/-!
# Source-fiber Parseval for equation (30)

Part of the proof of equation (30) (§7) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). For one row `s` (the matrix `M_s`), averaging
the square of the Fourier coefficient at a fixed static assignment, at a live frequency `target`,
over all static assignments leaves the sum of the squared zoom-level coefficients whose live
source frequency is `target` (`avg_paperSplitRowFourierCoeff_sq_eq_sourceFiberMass`); here the
*live* coordinates are the `K_s` variables and the *static* ones the rest. This uses
orthogonality of the static characters and injectivity of the dual action of a full-row-rank
map. Summing over all live frequencies gives Parseval's identity for the zoom-level table
(`sum_avg_paperSplitRowFourierCoeff_sq_eq_zoomAvgSq`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

/-- For orthogonal `B`, the static average of the squared fixed-static coefficient of row `s` at
the live frequency `target` equals the sum of
`fourierCoeff B (theorem213ZoomLevelTable F idx) χ ^ 2` over the source frequencies `χ` whose live
part `paperRowSourceLiveFrequency data rows s χ` is `target`. -/
theorem MainTheorem.Eq30.avg_paperSplitRowFourierCoeff_sq_eq_sourceFiberMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (target : data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          rows s static target ^ 2) =
      ∑ sourceFrequency : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency ^ 2 *
          (if MainTheorem.Eq30.paperRowSourceLiveFrequency data
              rows s sourceFrequency = target
            then 1 else 0) := by
  classical
  let coeff : (Fin idx.1 → V) → ℝ := fun sourceFrequency =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency
  let staticFrequency : (Fin idx.1 → V) →
      data.source.simultaneousStaticIndex A → V := fun sourceFrequency =>
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      rows s sourceFrequency
  let liveFrequency : (Fin idx.1 → V) →
      data.source.simultaneousLiveIndex → V := fun sourceFrequency =>
    MainTheorem.Eq30.paperRowSourceLiveFrequency data
      rows s sourceFrequency
  have hsourceFull (sourceFrequency : Fin idx.1 → V) :
      dualFrequencyAction
          ((rows s :
            FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
            (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))
          sourceFrequency =
        fun paperCoord =>
          Sum.elim (staticFrequency sourceFrequency)
            (liveFrequency sourceFrequency) (data.paperSplit paperCoord) := by
    funext paperCoord
    generalize hcoord : data.paperSplit paperCoord = coord
    rcases coord with static | live
    · have hpaperCoord : paperCoord = data.paperSplit.symm (Sum.inl static) := by
        apply data.paperSplit.injective
        rw [hcoord, data.paperSplit.apply_symm_apply]
      rw [hpaperCoord]
      rfl
    · have hpaperCoord : paperCoord = data.paperSplit.symm (Sum.inr live) := by
        apply data.paperSplit.injective
        rw [hcoord, data.paperSplit.apply_symm_apply]
      rw [hpaperCoord]
      change _ = liveFrequency sourceFrequency live
      unfold liveFrequency MainTheorem.Eq30.paperRowSourceLiveFrequency
      rw [data.dualFrequencyAction_paperLiveMap]
  have hsourceInjective {first second : Fin idx.1 → V}
      (hstatic : staticFrequency first = staticFrequency second)
      (hlive : liveFrequency first = liveFrequency second) : first = second := by
    apply dualFrequencyAction_fullRowRank_injective
      (V := V) (rows s)
    rw [hsourceFull first, hsourceFull second]
    funext paperCoord
    rcases data.paperSplit paperCoord with static | live
    · exact congrFun hstatic static
    · exact congrFun hlive live
  simp_rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F rows s]
  unfold MainTheorem.Eq30.paperRowSourceFiber deltaFiberValue
    MainTheorem.Eq30.paperRowSourceAmplitude
  change
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      (∑ sourceFrequency : Fin idx.1 → V,
        if liveFrequency sourceFrequency = target then
          coeff sourceFrequency *
            hCharacter B (staticFrequency sourceFrequency) static
        else 0) ^ 2) = _
  calc
    _ = Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
        (if liveFrequency first = target then
            coeff first * hCharacter B (staticFrequency first) static else 0) *
          (if liveFrequency second = target then
            coeff second * hCharacter B (staticFrequency second) static else 0)) := by
          apply Probability.avg_eq_of_const
          intro static
          rw [sq, Finset.sum_mul_sum]
    _ = ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
        Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
            (if liveFrequency first = target then
                coeff first * hCharacter B (staticFrequency first) static else 0) *
              (if liveFrequency second = target then
                coeff second * hCharacter B (staticFrequency second) static else 0)) := by
          rw [Probability.avg_sum_comm]
          apply Finset.sum_congr rfl
          intro first _
          rw [Probability.avg_sum_comm]
    _ = ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
        if liveFrequency first = target ∧ liveFrequency second = target ∧
            staticFrequency first = staticFrequency second
          then coeff first * coeff second else 0 := by
          apply Finset.sum_congr rfl
          intro first _
          apply Finset.sum_congr rfl
          intro second _
          by_cases hfirst : liveFrequency first = target
          · by_cases hsecond : liveFrequency second = target
            · simp only [hfirst, hsecond, ite_true]
              rw [show (fun static =>
                  coeff first * hCharacter B (staticFrequency first) static *
                    (coeff second * hCharacter B (staticFrequency second) static)) =
                  (fun static => coeff first * coeff second *
                    (hCharacter B (staticFrequency first) static *
                      hCharacter B (staticFrequency second) static)) by
                    funext static
                    ring]
              rw [Probability.avg_mul_left, avg_hCharacter_mul_eq_if_eq B hB]
              by_cases hstatic : staticFrequency first = staticFrequency second
              · simp [hstatic]
              · simp [hstatic]
            · simp [hsecond, Probability.avg]
          · simp [hfirst, Probability.avg]
    _ = ∑ sourceFrequency : Fin idx.1 → V,
        coeff sourceFrequency ^ 2 *
          (if liveFrequency sourceFrequency = target then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro first _
          by_cases hfirst : liveFrequency first = target
          · rw [Finset.sum_eq_single first]
            · simp [hfirst, pow_two]
            · intro second _ hne
              rw [ite_eq_right]
              intro hall
              exact hne (hsourceInjective hall.2.2.symm
                (hall.2.1.trans hall.1.symm))
            · intro hnot
              exact False.elim (hnot (Finset.mem_univ first))
          · simp [hfirst]

/-- For orthogonal `B`, the sum over live frequencies of the static average of the squared
fixed-static coefficient of row `s` equals the mean square of the zoom-level table
`theorem213ZoomLevelTable F idx`. This is the Parseval step used for the `M₃` factor in
Lemma 7.2. -/
theorem MainTheorem.Eq30.sum_avg_paperSplitRowFourierCoeff_sq_eq_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4) :
    (∑ liveFrequency : data.source.simultaneousLiveIndex → V,
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
            rows s static liveFrequency ^ 2)) =
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        theorem213ZoomLevelTable F idx z ^ 2) := by
  classical
  calc
    _ = Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        ∑ liveFrequency : data.source.simultaneousLiveIndex → V,
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
            rows s static liveFrequency ^ 2) := by
      rw [Probability.avg_sum_comm]
    _ = Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        Probability.avg (fun live : HVertex data.source.simultaneousLiveIndex V =>
          MainTheorem.Eq30.paperSplitRowFactor data F rows s static live ^ 2)) := by
      apply congrArg Probability.avg
      funext static
      exact sum_fourierCoeff_sq_eq_avg_sq B hB
        (MainTheorem.Eq30.paperSplitRowFactor data F rows s static)
    _ = Probability.avg (fun assignment : HVertex (Fin data.paperDimension) V =>
          CommonAmbient.Factor.commonAmbientFactor F idx rows s assignment ^ 2) := by
      let integrand :
          HVertex
            (data.source.simultaneousStaticIndex A ⊕
              data.source.simultaneousLiveIndex) V → ℝ :=
        fun assignment =>
          CommonAmbient.Factor.commonAmbientFactor F idx rows s
            (fun coordinate => assignment (data.paperSplit coordinate)) ^ 2
      calc
        _ = Probability.avg integrand := by
          exact (Fourier.NormalForm.avg_sumElim_eq_avg_avg
            (G := integrand)).symm
        _ = _ := by
          rw [← avg_comp_equiv
            (Equiv.arrowCongr data.paperSplit (Equiv.refl V)) integrand]
          apply Probability.avg_eq_of_const
          intro assignment
          simp [integrand, Equiv.arrowCongr_apply]
    _ = _ := MainTheorem.Boundary.commonAmbientFactor_sq_avg_eq F idx rows s

end Grassmann.Pseudorandom
