import Grassmann.Pseudorandom.Lemma72.Hoisted.TermOne
import Grassmann.Pseudorandom.Lemma72.FinalTermOneFormation
import Grassmann.Pseudorandom.Eq30.FirstThird.PrivateFinalBatches

/-!
# The first term of equation (30) at the hoisted key

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*. This file proves

```text
MainTheorem.Eq30.finalFirstThirdRoleMass = MainTheorem.Eq30.paperNativeTermOneHoisted
```

(`finalFirstThirdRoleMass_eq_paperNativeTermOneHoisted`). The left side is the first term of
equation (30) after the Cauchy–Schwarz step, in the coordinates after the basis change of step 3.
The right side is the paper's form of the first term as an average over the key `(common, ρ)` of
a product of a first-row (`M1`) and a third-row (`M3`) conditional mass; the key contains the
`Fin r13` block `ρ`. The proof uses:

1. finite Fubini and regrouping of the roles: the `left` roles belong to the first-row factor and
   the `residual` roles to the third-row factor, so the double role sum is a product of two
   single role sums (`finalFirstThirdRoleMass_eq_avg_outer_massProduct`);
2. the third-row law at the hoisted key, `avg_thirdSquareFinal_recombine_eq_thirdHoisted`: after
   the complete third-row average, the private first-row variables other than `ρ` drop out;
3. the first-row law `firstSquareFinal_thirdPrivate_invariant`: the first-row square does not
   depend on the third-row private block (`w` and the `Q` copy of `Ω₁ ⊕ Ω₂`). This is the paper's
   remark that "λ₁ does not depend on `q_{Ω₁∪Ω₂}` and `w`".

The identity holds for every `F`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- **The first-row square ignores the third-row private block.** For orthogonal `B`, in final
coordinates the first-row coefficient square at the outer assignment `(common, first, third)`
equals its value at `(common, first, 0)`.

This is the paper's remark that "λ₁ does not depend on `q_{Ω₁∪Ω₂}` and `w`": the third-row private
block is `Fin w ⊕ (Fin ω₁ ⊕ Fin ω₂)`, whose `Ω` part is the `Q` copy of the duplicated private
blocks. The statement is pointwise, unlike its third-row counterpart: `M₃` reads the `P` and `Q`
copies equally (`Basis26.Source.thirdRow_privateP_eq_privateQ`), so the third-row law holds only
after the `Q` copy is averaged, whereas `M₁` reads only the `P` copy.

The proof is `firstSplitRowFourierCoeff_termOneOuter_thirdPrivate_invariant`, which rests on two
facts about the row space of `M₁`: its vectors have zero basis-(26) coordinate on the `Q` copy of
every private static slot (`Basis26.Source.firstRow_privateQ_eq_zero`) and on the pure-right `w`
block (`Basis26.Source.firstRow_w_eq_zero`). The analogous statement for the `P` copy is false:
the `p` axis is a private `P`-static basis atom (`privatePStaticBasis_eq_pAxisVector`). -/
theorem MainTheorem.Eq30.firstSquareFinal_thirdPrivate_invariant
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (delta : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
        data hnormal B F shared left
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first), third)) gammaBar delta =
      MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
        data hnormal B F shared left
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first), 0)) gammaBar delta := by
  unfold MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
  exact congrArg (fun r : ℝ => r ^ 2)
    (MainTheorem.Eq30.firstSplitRowFourierCoeff_termOneOuter_thirdPrivate_invariant
      data hnormal B hB F common first third 0 gammaBar 0 delta 0 _)

/-! ## The two per-outer role masses -/

/-- The first-row mass at one final static outer assignment and one shared frequency: the
squared first-row coefficient summed over the `left = (Q, N, P, T)` roles and averaged over the
two private first-row batches. -/
noncomputable def MainTheorem.Eq30.finalOuterFirstMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V) : ℝ :=
  Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
    Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6,
        MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
          data hnormal B F shared left outer gammaBar delta))

/-- The third-row mass at one final static outer assignment and one shared frequency: the
squared third-row coefficient summed over the `residual = (Z, B, S, X)` roles and averaged over
the two private third-row batches. -/
noncomputable def MainTheorem.Eq30.finalOuterThirdMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V) : ℝ :=
  Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
    Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1,
        MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
          data hnormal B F shared residual outer gammaBar delta))

/-- **Regrouping the roles.** The `left` roles belong to the first-row factor and the
`residual` roles to the third-row factor, so `finalFirstThirdRoleMass` is the average over outer
assignments of the sum over shared frequencies of `finalOuterFirstMass * finalOuterThirdMass`.
The proof is finite Fubini (`Probability.avg_sum_comm`, `Finset.sum_mul_sum`). -/
theorem MainTheorem.Eq30.finalFirstThirdRoleMass_eq_avg_outer_massProduct
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.finalFirstThirdRoleMass data hnormal B F =
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared outer *
            MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
              outer) := by
  classical
  unfold MainTheorem.Eq30.finalFirstThirdRoleMass
    MainTheorem.Eq30.finalOuterFirstMass MainTheorem.Eq30.finalOuterThirdMass
  refine congrArg Probability.avg (funext fun outer => ?_)
  refine Finset.sum_congr rfl fun shared _ => ?_
  have hfirst :
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
          ∑ left : Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6,
            MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
              data hnormal B F shared left outer gammaBar delta)) =
        ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6,
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
                data hnormal B F shared left outer gammaBar delta)) := by
    rw [show
        (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
            ∑ left : Eq29.ClearedFrequency.TermOneLeft V
                data.HN.carriers.psi7a data.HN.carriers.delta1
                data.HN.carriers.phi5 data.HN.carriers.phi6,
              MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
                data hnormal B F shared left outer gammaBar delta)) =
        (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ left : Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6,
            Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
                data hnormal B F shared left outer gammaBar delta))
        from funext fun gammaBar => Probability.avg_sum_comm _]
    exact Probability.avg_sum_comm _
  have hthird :
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F shared residual outer gammaBar delta)) =
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual outer gammaBar delta)) := by
    rw [show
        (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual outer gammaBar delta)) =
        (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual outer gammaBar delta))
        from funext fun gammaBar => Probability.avg_sum_comm _]
    exact Probability.avg_sum_comm _
  rw [hfirst, hthird, Finset.sum_mul_sum]

/-! ## The formation equality -/

/-- **The two conditional factors at one hoisted key.** At a fixed key `(common, ρ)` and
shared frequency, the average over the private first-row variables other than `ρ` and over the
third-row private block of the product of the two outer masses is the product of the two hoisted
conditional masses.

The first-row factor loses its `third` argument by `firstSquareFinal_thirdPrivate_invariant`
(pointwise); the third-row factor loses its `rest` argument after the `third` average, by
`avg_thirdSquareFinal_recombine_eq_thirdHoisted`. -/
theorem MainTheorem.Eq30.avg_rest_avg_third_massProduct_eq_hoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    Probability.avg (fun rest :
        MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), third)) *
          MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), third)))) =
      MainTheorem.Eq30.firstHoistedConditionalSquareMass
          data hnormal B F common rho shared *
        MainTheorem.Eq30.thirdHoistedConditionalSquareMass
          data hnormal B F common rho shared := by
  classical
  have hM1 : ∀ (rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V)
      (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V),
      MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common,
                MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest),
              third)) =
        MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common,
                MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest),
              0)) := by
    intro rest third
    unfold MainTheorem.Eq30.finalOuterFirstMass
    refine congrArg Probability.avg (funext fun gammaBar => ?_)
    refine congrArg Probability.avg (funext fun delta => ?_)
    refine Finset.sum_congr rfl fun left _ => ?_
    exact MainTheorem.Eq30.firstSquareFinal_thirdPrivate_invariant
      data hnormal B hB F shared left common
      (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest) third
      gammaBar delta
  have hM3 : ∀ rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V,
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common,
                MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest),
              third))) =
        MainTheorem.Eq30.thirdHoistedConditionalSquareMass
          data hnormal B F common rho shared := by
    intro rest
    rw [← MainTheorem.Eq30.avg_thirdSquareFinal_recombine_eq_thirdHoisted
      data hnormal B hB F common rho shared rest]
    unfold MainTheorem.Eq30.finalOuterThirdMass
    exact congrArg Probability.avg (funext fun third => Probability.avg_avg_comm _)
  have hstep : ∀ rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V,
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), third)) *
          MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), third))) =
        MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), 0)) *
          MainTheorem.Eq30.thirdHoistedConditionalSquareMass
            data hnormal B F common rho shared := by
    intro rest
    rw [show
        (fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common,
                    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                      rest), third)) *
            MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common,
                    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                      rest), third))) =
        (fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common,
                    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                      rest), 0)) *
            MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common,
                    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                      rest), third)))
        from funext fun third => by rw [hM1 rest third]]
    rw [Probability.avg_mul_left, hM3 rest]
  rw [congrArg Probability.avg (funext hstep), avg_mul_right]
  refine congrArg (fun x : ℝ => x *
    MainTheorem.Eq30.thirdHoistedConditionalSquareMass
      data hnormal B F common rho shared) ?_
  unfold MainTheorem.Eq30.firstHoistedConditionalSquareMass
    MainTheorem.Eq30.finalOuterFirstMass
  exact congrArg Probability.avg (funext fun rest => Probability.avg_avg_comm _)

/-- **The first term at the hoisted key.** For orthogonal `B` and every `F`, the first term of
equation (30) after the Cauchy–Schwarz step, `finalFirstThirdRoleMass`, equals the paper's form
`paperNativeTermOneHoisted` of the first term, in which the `Fin r13` block is part of the key
`(common, ρ)`. -/
theorem MainTheorem.Eq30.finalFirstThirdRoleMass_eq_paperNativeTermOneHoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.finalFirstThirdRoleMass data hnormal B F =
      MainTheorem.Eq30.paperNativeTermOneHoisted data hnormal B F := by
  classical
  have : Nonempty V := ⟨0⟩
  rw [MainTheorem.Eq30.finalFirstThirdRoleMass_eq_avg_outer_massProduct
    data hnormal B F]
  rw [MainTheorem.Eq30.avg_termOneStaticOuter_eq_common_first_third data
    (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
        MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared outer *
          MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared outer)]
  unfold MainTheorem.Eq30.paperNativeTermOneHoisted
  refine congrArg Probability.avg (funext fun common => ?_)
  have hrefoliate :
      Probability.avg (fun first :
          MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          ∑ shared : Eq29.ClearedFrequency.TermOneShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.d0Right,
            MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common, first), third)) *
              MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common, first), third)))) =
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          Probability.avg (fun rest :
              MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
            Probability.avg (fun third :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              ∑ shared : Eq29.ClearedFrequency.TermOneShared V
                  data.HN.carriers.sigma1 data.HN.carriers.sigma2
                  data.HN.carriers.d0Right,
                MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
                    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                      ((common,
                          MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                            rho rest), third)) *
                  MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
                    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                      ((common,
                          MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                            rho rest), third))))) := by
    rw [← Probability.avg_prod_eq_avg_avg
      (fun rho : Fin data.HN.carriers.r13 → V =>
        fun rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
          Probability.avg (fun third :
              MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
            ∑ shared : Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
              MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
                  ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                    ((common,
                        MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                          rho rest), third)) *
                MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
                  ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                    ((common,
                        MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                          rho rest), third))))]
    exact (avg_comp_equiv
      (MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V)
      (fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          ∑ shared : Eq29.ClearedFrequency.TermOneShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.d0Right,
            MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common, first), third)) *
              MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common, first), third))))).symm
  rw [hrefoliate]
  refine congrArg Probability.avg (funext fun rho => ?_)
  rw [show
      (fun rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
        Probability.avg (fun third :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          ∑ shared : Eq29.ClearedFrequency.TermOneShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.d0Right,
            MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                        rest), third)) *
              MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                        rest), third)))) =
      (fun rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          Probability.avg (fun third :
              MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
            MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                        rest), third)) *
              MainTheorem.Eq30.finalOuterThirdMass data hnormal B F shared
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                        rest), third))))
      from funext fun rest => Probability.avg_sum_comm _]
  rw [Probability.avg_sum_comm]
  refine Finset.sum_congr rfl fun shared _ => ?_
  exact MainTheorem.Eq30.avg_rest_avg_third_massProduct_eq_hoisted
    data hnormal B hB F common rho shared

end Grassmann.Pseudorandom
