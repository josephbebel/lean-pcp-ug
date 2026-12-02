import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.GammaCauchy
import Grassmann.Pseudorandom.Eq29.Fourier.KernelInverse
import Grassmann.Pseudorandom.Eq29.Fourier.Reindex

/-!
# Equation (29) kernel presentations of the equation-(30) masses

The eleven displayed frequencies in equation (29) are exactly the zero-sum
kernel of the four clean source maps.  This file records Term1 and Term2 on
that kernel and proves the exact reindex to the paper-frequency definitions.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- A three-frequency sum supported on the K4 range reindexes exactly onto
the eleven equation-(29) roles.

This is the support-preserving finite reindex required before the final
equation-(30) Cauchy--Schwarz step.  In particular, the K2 source remains part
of the zero-sum kernel instead of becoming a free multiplicity in Term1. -/
theorem MainTheorem.Eq30.sum_threeSources_eq_paperRoles_of_fourth_support
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (weight :
      (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V) →
        (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V) →
          (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
              delta1 → V) →
            (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1 → V) → ℝ)
    (hsupport : ∀ first second third target,
      (¬ ∃ fourth :
          Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              delta1 → V,
        dualFrequencyAction
            (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1) fourth = target) →
        weight first second third target = 0) :
    (∑ third :
        Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
            delta1 → V,
      ∑ second :
          Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V,
        ∑ first :
            Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
                delta1 → V,
          weight first second third
            (dualFrequencyAction
                (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                  psi7a d0Right delta1) first +
              dualFrequencyAction
                  (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                    psi7a d0Right delta1) second +
                dualFrequencyAction
                  (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                    psi7a d0Right delta1) third)) =
      ∑ paper : Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1,
        let source := Eq29.PaperFrequency.kSourceFourOfProduct paper
        weight source.1 source.2.1 source.2.2.1
          (dualFrequencyAction
            (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1) source.2.2.2) := by
  classical
  let firstMap :=
    dualFrequencyAction
      (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1) (V := V)
  let secondMap :=
    dualFrequencyAction
      (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1) (V := V)
  let thirdMap :=
    dualFrequencyAction
      (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1) (V := V)
  let fourthMap :=
    dualFrequencyAction
      (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1) (V := V)
  let sourceWeight := fun source :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 =>
    weight source.1 source.2.1 source.2.2.1 (fourthMap source.2.2.2)
  have hcollapse (first) (second) (third) :
      weight first second third
          (firstMap first + secondMap second + thirdMap third) =
        ∑ fourth, sourceWeight (first, second, third, fourth) *
          if fourthMap fourth =
              firstMap first + secondMap second + thirdMap third
            then 1 else 0 := by
    let target := firstMap first + secondMap second + thirdMap third
    by_cases hrange : ∃ fourth, fourthMap fourth = target
    · obtain ⟨fourth, hfourth⟩ := hrange
      rw [Finset.sum_eq_single fourth]
      · simp [sourceWeight, hfourth, target]
      · intro other _ hne
        have hmap : fourthMap other ≠ target := by
          intro hother
          apply hne
          exact dualFrequencyAction_eq29ClearedK4Map_injective
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
              (hother.trans hfourth.symm)
        rw [ite_eq_right hmap, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ fourth))
    · rw [hsupport first second third target hrange]
      symm
      apply Finset.sum_eq_zero
      intro fourth _
      rw [ite_eq_right]
      · simp
      · intro hfourth
        exact hrange ⟨fourth, hfourth⟩
  calc
    (∑ third, ∑ second, ∑ first,
        weight first second third
          (firstMap first + secondMap second + thirdMap third)) =
        ∑ third, ∑ second, ∑ first, ∑ fourth,
          sourceWeight (first, second, third, fourth) *
            if fourthMap fourth =
                firstMap first + secondMap second + thirdMap third
              then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      exact hcollapse first second third
    _ = ∑ source :
          Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1,
        sourceWeight source * Eq29.constraintIndicator 0 source := by
      have hUniv :
          (Finset.univ : Finset
            (Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1)) =
            Finset.univ.product
              (Finset.univ.product (Finset.univ.product Finset.univ)) := by
        ext source
        simp
      rw [hUniv]
      let sourceSummand := fun source :
          Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1 =>
        sourceWeight source * Eq29.constraintIndicator 0 source
      have hsourceSum :
          (∑ source ∈ Finset.univ.product
              (Finset.univ.product (Finset.univ.product Finset.univ)),
            sourceSummand source) =
            ∑ first, ∑ second, ∑ third, ∑ fourth,
              sourceSummand (first, second, third, fourth) := by
        calc
          _ = ∑ first, ∑ rest ∈
                Finset.univ.product (Finset.univ.product Finset.univ),
              sourceSummand (first, rest) :=
            Finset.sum_product _ _ sourceSummand
          _ = _ := by
            apply Finset.sum_congr rfl
            intro first _
            calc
              _ = ∑ second, ∑ rest ∈ Finset.univ.product Finset.univ,
                    sourceSummand (first, second, rest) :=
                Finset.sum_product _ _
                  (fun pair => sourceSummand (first, pair))
              _ = _ := by
                apply Finset.sum_congr rfl
                intro second _
                exact Finset.sum_product _ _
                  (fun pair => sourceSummand (first, second, pair))
      rw [hsourceSum]
      calc
        (∑ third, ∑ second, ∑ first, ∑ fourth,
            sourceWeight (first, second, third, fourth) *
              if fourthMap fourth =
                  firstMap first + secondMap second + thirdMap third
                then 1 else 0) =
            ∑ second, ∑ third, ∑ first, ∑ fourth,
              sourceWeight (first, second, third, fourth) *
                if fourthMap fourth =
                    firstMap first + secondMap second + thirdMap third
                  then 1 else 0 :=
          Finset.sum_comm
        _ = ∑ second, ∑ first, ∑ third, ∑ fourth,
              sourceWeight (first, second, third, fourth) *
                if fourthMap fourth =
                    firstMap first + secondMap second + thirdMap third
                  then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro second _
          exact Finset.sum_comm
        _ = ∑ first, ∑ second, ∑ third, ∑ fourth,
              sourceWeight (first, second, third, fourth) *
                if fourthMap fourth =
                    firstMap first + secondMap second + thirdMap third
                  then 1 else 0 :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro first _
          apply Finset.sum_congr rfl
          intro second _
          apply Finset.sum_congr rfl
          intro third _
          apply Finset.sum_congr rfl
          intro fourth _
          apply congrArg (sourceWeight (first, second, third, fourth) * ·)
          unfold Eq29.constraintIndicator
          apply if_congr
          · rw [Eq29.fourSourceFrequency_zeroResidual]
            constructor
            · intro hfourth i
              change
                firstMap first i + secondMap second i + thirdMap third i +
                    fourthMap fourth i = 0
              rw [congrFun hfourth i]
              exact add_self_eq_zero_of_f2 _
            · intro hzero
              funext i
              have hzeroAt := hzero i
              change
                firstMap first i + secondMap second i + thirdMap third i +
                    fourthMap fourth i = 0 at hzeroAt
              calc
                fourthMap fourth i = fourthMap fourth i + 0 := (add_zero _).symm
                _ = fourthMap fourth i +
                    (firstMap first i + secondMap second i + thirdMap third i +
                      fourthMap fourth i) := by rw [hzeroAt]
                _ = firstMap first i + secondMap second i +
                    thirdMap third i := by
                  calc
                    fourthMap fourth i +
                        (firstMap first i + secondMap second i +
                          thirdMap third i + fourthMap fourth i) =
                        (fourthMap fourth i + fourthMap fourth i) +
                          (firstMap first i + secondMap second i +
                            thirdMap third i) := by
                      ac_rfl
                    _ = _ := by
                      rw [add_self_eq_zero_of_f2, zero_add]
          · rfl
          · rfl
    _ = _ := Eq29.cleanConstraint_reindex B hB sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1 sourceWeight

/-- The M1/M3 square mass on the clean four-source zero-sum kernel. -/
noncomputable def MainTheorem.Eq30.kernelFirstThirdMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ source : Eq29.PaperSourceKernel V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP 0 0
              (dualFrequencyAction
                (Basis26.FirstRow.k1Map data) source.1.1) 0 ^ 2)) *
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues 0 deltaQ 2
              (dualFrequencyAction
                (Basis26.ThirdRow.k3Map data) source.1.2.2.1) 0 ^ 2)))

/-- The M4/M2 square mass on the clean four-source zero-sum kernel. -/
noncomputable def MainTheorem.Eq30.kernelFourthSecondMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ source : Eq29.PaperSourceKernel V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F
              (data.paperRows hnormal) outer 0 0 deltaQ 3
              (dualFrequencyAction
                (data.source.clearedFourthMap A) source.1.2.2.2)
              psiValues ^ 2)) *
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              0 0 deltaQ 1
              (dualFrequencyAction
                (Basis26.SecondRow.k2Map data) source.1.2.1)
              psiValues ^ 2)))

-- TODO(orphan-sweep): `kernelFirstThirdMass_eq_batchMass` and
-- `kernelFourthSecondMass_eq_batchMass` were retired here.
-- `kernelFirstThirdMass`/`kernelFourthSecondMass` read the K1/K2/K3
-- frequencies at the RAW kernel source (e.g. `source.1.1`), while
-- `firstThirdBatchMass`/`fourthSecondBatchMass` read them at
-- `paperRoleTranslatedSource`, which applies `Eq29.residualTranslation` and
-- shifts the first/second/third components by `residualShift{1,2,3}` of the
-- (generally nonzero) fourth residual (`Fourier/Eq29/FirstThreeSection.lean`
-- lines 200-215) -- only the fourth component is fixed by that translation.
-- These readouts are not `rfl`-equal; the original proof's `change`/`exact`
-- against `sum_eq29PaperKSourceKernel_eq_sum_product` timed out at `whnf`
-- (200000 heartbeats) trying to force that non-defeq through, rather than
-- failing outright. Closing this would need the real K1/K2/K3
-- shift-invariance content that
-- `MainTheorem/Lemma72/FirstResidualRoleSupport.lean`'s
-- `firstResidualLiveShift_termOneRoles_eq` proves for the *live* Term1 chain
-- (`dualFrequencyAction k1Map` of the shift is tracked, not assumed zero, as
-- `firstResidualRoleShift`), reworked for this kernel-source statement.
-- Neither this module nor its only consumer
-- (`MainTheorem/Eq30/GammaDiagonalReindex.lean`) is reachable from
-- `Paper.Root`/`Grassmann.Pseudorandom.All`.

end Grassmann.Pseudorandom
