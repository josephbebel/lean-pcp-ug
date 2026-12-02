import Grassmann.Pseudorandom.Lemma72.TradedThirdFamily

/-!
# Lemma 7.2 pair bound for the traded Term₁

In the proof of Lemma 7.2 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), which bounds Term₁ of equation (30) (the term pairing
the `M₁` and `M₃` Fourier coefficients),
`MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass` identifies the
equation-(30) Term₁ batch mass with `MainTheorem.Eq30.finalFirstThirdTradedRoleMass`, the role
mass whose `M₃` factor is evaluated at the traded shared role (the shared frequency blocks
`(W, Y, D)` translated by a shift that depends on the residual blocks). This file proves the
Lemma 7.2 bound for it, with the same numerical constant as for the untraded mass, along the
same chain

```text
finalFirstThirdRoleMass = paperNativeTermOneHoisted ≤ lemma320FinalBound · zoom ≤ pairTermBound
```

with the `M₃` factor generalized as in `Grassmann.Pseudorandom.Lemma72.TradedThirdFamily`. Here
the *hoisted* form of Term₁ conditions on the key `(common, ρ)`, where `common` are the static
coordinates read by both factors and `ρ` is the `Fin r13` block moved out of the `M₁`-private
variables into the key; a *live* frequency is a
frequency on the live coordinates of basis (26), the variables of the `K` blocks that §7
Fourier-expands. The `M₁` factor does not involve the traded role, so the `M₁` bound
`firstHoistedConditionalSquareMass_le_final` applies unchanged. The `M₃` Bessel bound needs only
injectivity of the `M₃` live-frequency family, and the traded family is still injective.

Everything is stated for an arbitrary family

```text
G : TermOneShared … → TermOneResidual … → TermOneShared …
```

whose induced live-frequency family is injective. The Lemma 7.2 trade is the instance
`G shared residual = tradedSharedRoleEquiv … residual shared`, whose injectivity is
`m3RoleEquivFamilyLiveFrequency_injective`. The final result is
`FourWiseCorrelation.Equation30.finalFirstThirdTradedRoleMass_le_pairBound`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

namespace MainTheorem.Eq30

/-! ### Injectivity of a residual-dependent shared reindex -/

/-- For a residual-indexed family `e` of bijections of the shared role, the map
`(shared, residual) ↦ (e residual shared, residual)` is injective. This generalizes
`MainTheorem.Eq30.sharedRoleTradeMap_injective` from translations to arbitrary equivalences; the
Lemma 7.2 trade at the normal-form counts, a translation conjugated by `sharedCountEquiv`, is of
this form. -/
theorem sharedRoleEquivFamily_injective
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (e : Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 →
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ≃
        Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)) :
    Function.Injective
      (fun p : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 =>
        (e p.2 p.1, p.2)) := by
  rintro ⟨shared, residual⟩ ⟨shared', residual'⟩ h
  have hres : residual = residual' := congrArg Prod.snd h
  subst hres
  exact Prod.ext ((e residual).injective (congrArg Prod.fst h)) rfl

/-- For a residual-indexed family `e` of bijections of the shared role, the `M₃` live-frequency
family `(shared, residual) ↦ m3RoleLiveFrequency data (e residual shared) residual` is injective.

It is `m3RoleLiveFrequency` precomposed with the injection of `sharedRoleEquivFamily_injective`.
Since the `M₃` Bessel bound needs only injectivity, the trade does not change the pair bound. -/
theorem m3RoleEquivFamilyLiveFrequency_injective
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (e : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      (Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right ≃
        Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right)) :
    Function.Injective
      (fun p : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1 =>
        MainTheorem.Eq30.m3RoleLiveFrequency data (e p.2 p.1) p.2) := by
  intro p q h
  have hpair : (e p.2 p.1, p.2) = (e q.2 q.1, q.2) :=
    MainTheorem.Eq30.m3RoleLiveFrequency_injective data hnormal h
  exact sharedRoleEquivFamily_injective e hpair

/-! ### The family Term₁ and its two hoisted factors -/

/-- The `M₃` mass at one final static outer assignment for a residual-indexed family `g` of shared
roles: the average over `gammaBar` and `delta` of the sum over residual roles of the final `M₃`
coefficient square at `(g residual, residual)`. The family version of
`MainTheorem.Eq30.finalOuterThirdMass`. -/
def finalOuterFamilyThirdMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (g : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V) : ℝ :=
  Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
    Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1,
        MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
          data hnormal B F (g residual) residual outer gammaBar delta))

/-- The final-coordinate Term₁ role mass for a shared-role family `G`: the `M₁` coefficient square
is evaluated at `shared` and the `M₃` coefficient square at `G shared residual`.
`finalFirstThirdRoleMass` corresponds to `G shared residual = shared`, and the Lemma 7.2 traded
mass `finalFirstThirdTradedRoleMass` to `G shared residual = tradedSharedRoleEquiv … residual
shared`. -/
def finalFirstThirdFamilyRoleMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (G : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right →
      Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
    ∑ shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right,
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6,
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun gammaBarValues :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
                data hnormal B F shared left outer gammaBarValues delta)) *
            Probability.avg (fun gammaBarValues :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F (G shared residual) residual outer
                  gammaBarValues delta)))

/-- The Lemma 7.2 traded Term₁ is the family Term₁ at the trade (by definition). -/
theorem finalFirstThirdTradedRoleMass_eq_familyRoleMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.finalFirstThirdTradedRoleMass data hnormal B F =
      MainTheorem.Eq30.finalFirstThirdFamilyRoleMass data hnormal B F
        (fun shared residual =>
          MainTheorem.Eq30.tradedSharedRoleEquiv data hnormal residual
            shared) := rfl

/-- The paper's Term₁ at the hoisted key `(common, ρ)`, for a shared-role family `G`: the average
over the key of the sum over shared roles of the `M₁` conditional square mass times the `M₃` family
mass `thirdHoistedFamilyMass` along `G shared`. The family version of
`MainTheorem.Eq30.paperNativeTermOneHoisted`. -/
def paperNativeTermOneFamilyHoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (G : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right →
      Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right) : ℝ :=
  Probability.avg (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
    Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
        MainTheorem.Eq30.firstHoistedConditionalSquareMass
            data hnormal B F common rho shared *
          MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
            (fun residual => G shared residual) common rho))

/-! ### Regrouping the family Term₁ at the hoisted key -/

/-- The role regrouping for a family; the family version of
`MainTheorem.Eq30.finalFirstThirdRoleMass_eq_avg_outer_massProduct`. -/
theorem finalFirstThirdFamilyRoleMass_eq_avg_outer_massProduct
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (G : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right →
      Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right) :
    MainTheorem.Eq30.finalFirstThirdFamilyRoleMass data hnormal B F G =
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared outer *
            MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F
              (fun residual => G shared residual) outer) := by
  classical
  unfold MainTheorem.Eq30.finalFirstThirdFamilyRoleMass
    MainTheorem.Eq30.finalOuterFirstMass
    MainTheorem.Eq30.finalOuterFamilyThirdMass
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
              data hnormal B F (G shared residual) residual outer gammaBar
              delta)) =
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F (G shared residual) residual outer gammaBar
                delta)) := by
    rw [show
        (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F (G shared residual) residual outer gammaBar
                delta)) =
        (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F (G shared residual) residual outer gammaBar
                delta))
        from funext fun gammaBar => Probability.avg_sum_comm _]
    exact Probability.avg_sum_comm _
  rw [hfirst, hthird, Finset.sum_mul_sum]

/-- The two conditional factors at one hoisted key, for a family; the family version of
`MainTheorem.Eq30.avg_rest_avg_third_massProduct_eq_hoisted`. -/
theorem avg_rest_avg_third_familyMassProduct_eq_hoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (g : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right)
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
          MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F g
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), third)))) =
      MainTheorem.Eq30.firstHoistedConditionalSquareMass
          data hnormal B F common rho shared *
        MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common
          rho := by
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
        MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F g
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common,
                MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest),
              third))) =
        MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common
          rho := by
    intro rest
    rw [←
      MainTheorem.Eq30.avg_thirdSquareFinalFamily_recombine_eq_thirdHoistedFamily
      data hnormal B hB F g common rho rest]
    unfold MainTheorem.Eq30.finalOuterFamilyThirdMass
    exact congrArg Probability.avg (funext fun third => Probability.avg_avg_comm _)
  have hstep : ∀ rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V,
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), third)) *
          MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F g
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), third))) =
        MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), 0)) *
          MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common
            rho := by
    intro rest
    rw [show
        (fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common,
                    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                      rest), third)) *
            MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F g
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
            MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F g
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common,
                    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                      rest), third)))
        from funext fun third => by rw [hM1 rest third]]
    rw [Probability.avg_mul_left, hM3 rest]
  rw [congrArg Probability.avg (funext hstep), avg_mul_right]
  refine congrArg (fun x : ℝ => x *
    MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common rho) ?_
  unfold MainTheorem.Eq30.firstHoistedConditionalSquareMass
    MainTheorem.Eq30.finalOuterFirstMass
  exact congrArg Probability.avg (funext fun rest => Probability.avg_avg_comm _)

/-- The family Term₁ equals the paper's Term₁ at the hoisted key; the family version of
`MainTheorem.Eq30.finalFirstThirdRoleMass_eq_paperNativeTermOneHoisted`. -/
theorem finalFirstThirdFamilyRoleMass_eq_paperNativeTermOneFamilyHoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (G : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right →
      Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right) :
    MainTheorem.Eq30.finalFirstThirdFamilyRoleMass data hnormal B F G =
      MainTheorem.Eq30.paperNativeTermOneFamilyHoisted data hnormal B F G := by
  classical
  have : Nonempty V := ⟨0⟩
  rw [MainTheorem.Eq30.finalFirstThirdFamilyRoleMass_eq_avg_outer_massProduct
    data hnormal B F G]
  rw [MainTheorem.Eq30.avg_termOneStaticOuter_eq_common_first_third data
    (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
        MainTheorem.Eq30.finalOuterFirstMass data hnormal B F shared outer *
          MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F
            (fun residual => G shared residual) outer)]
  unfold MainTheorem.Eq30.paperNativeTermOneFamilyHoisted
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
              MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F
                (fun residual => G shared residual)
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
                  MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F
                    (fun residual => G shared residual)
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
                MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F
                  (fun residual => G shared residual)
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
              MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F
                (fun residual => G shared residual)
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
              MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F
                (fun residual => G shared residual)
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
              MainTheorem.Eq30.finalOuterFamilyThirdMass data hnormal B F
                (fun residual => G shared residual)
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                        rest), third))))
      from funext fun rest => Probability.avg_sum_comm _]
  rw [Probability.avg_sum_comm]
  refine Finset.sum_congr rfl fun shared _ => ?_
  exact MainTheorem.Eq30.avg_rest_avg_third_familyMassProduct_eq_hoisted
    data hnormal B hB F (fun residual => G shared residual) common rho shared

/-! ### Appendix A.5 and the pair bound, for a family -/

/-- The hoisted family Term₁ as a single average over the product key. -/
theorem paperNativeTermOneFamilyHoisted_eq_avg_prodKey
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (G : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right →
      Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right) :
    MainTheorem.Eq30.paperNativeTermOneFamilyHoisted data hnormal B F G =
      Probability.avg (fun key :
          (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
            (Fin data.HN.carriers.r13 → V) =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.firstHoistedConditionalSquareMass
              data hnormal B F key.1 key.2 shared *
            MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
              (fun residual => G shared residual) key.1 key.2) := by
  classical
  have : Nonempty V := ⟨0⟩
  unfold MainTheorem.Eq30.paperNativeTermOneFamilyHoisted
  rw [Probability.avg_prod_eq_avg_avg
    (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      fun rho : Fin data.HN.carriers.r13 → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.firstHoistedConditionalSquareMass
              data hnormal B F common rho shared *
            MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
              (fun residual => G shared residual) common rho)]

/-- Appendix A.5 at the hoisted key, for a family. Let `B` be an orthogonal pairing, let
`hb : data.form18Basis = data.migratedForm18Basis`, and let `0 ≤ eps`. If `F` is basis-invariant,
`{0,1}`-valued and `eps`-pseudorandom at level `idx.1 < l`, and the live-frequency family induced
by `G` is injective, then `paperNativeTermOneFamilyHoisted` is at most
`lemma320FinalBound idx.1 (termOneDim … * l) eps` times the average of the squared zoom level
table `theorem213ZoomLevelTable F idx`. -/
theorem paperNativeTermOneFamilyHoisted_le_bound_mul_zoomAvgSq
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l)
    (G : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right →
      Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right)
    (hinj : Function.Injective
      (fun p : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1 =>
        MainTheorem.Eq30.m3RoleLiveFrequency data (G p.1 p.2) p.2)) :
    MainTheorem.Eq30.paperNativeTermOneFamilyHoisted data hnormal B F G ≤
      lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim 0
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.v
            data.HN.carriers.gammaBar data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps *
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  have : Nonempty V := ⟨0⟩
  rw [MainTheorem.Eq30.paperNativeTermOneFamilyHoisted_eq_avg_prodKey
    data hnormal B F G]
  refine le_trans
    (avg_sum_mul_le_const_mul_avg_sum
      (fun key : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
          (Fin data.HN.carriers.r13 → V) =>
        fun shared => MainTheorem.Eq30.firstHoistedConditionalSquareMass
          data hnormal B F key.1 key.2 shared)
      (fun key : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
          (Fin data.HN.carriers.r13 → V) =>
        fun shared => MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
          (fun residual => G shared residual) key.1 key.2)
      _
      (fun key shared =>
        MainTheorem.Eq30.firstHoistedConditionalSquareMass_le_final
          data hnormal hb B hB F hBasis h01 hpr hidxlt key.1 key.2 shared)
      (fun key shared =>
        MainTheorem.Eq30.thirdHoistedFamilyMass_nonneg
          data hnormal B F (fun residual => G shared residual) key.1 key.2))
    ?_
  refine mul_le_mul_of_nonneg_left ?_ (lemma320FinalBound_nonneg _ _ heps)
  rw [Probability.avg_prod_eq_avg_avg
    (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      fun rho : Fin data.HN.carriers.r13 → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
            (fun residual => G shared residual) common rho)]
  exact MainTheorem.Eq30.avg_avg_sum_thirdHoistedFamilyMass_le_zoomAvgSq
    data hnormal B hB F G hinj

end MainTheorem.Eq30

namespace FourWiseCorrelation.Equation30

/-- Lemma 7.2 of Khot–Minzer–Safra for the hoisted family Term₁. Under the hypotheses of
`paperNativeTermOneFamilyHoisted_le_bound_mul_zoomAvgSq` (in particular injectivity of the
live-frequency family induced by `G`), `paperNativeTermOneFamilyHoisted` is at most
`pairTermBound idx.1 (termOneDim …) l (fourierLevelSqMass B F idx) eps`. -/
theorem paperNativeTermOneFamilyHoisted_le_pairBound
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l)
    (G : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right →
      Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right)
    (hinj : Function.Injective
      (fun p : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1 =>
        MainTheorem.Eq30.m3RoleLiveFrequency data (G p.1 p.2) p.2)) :
    MainTheorem.Eq30.paperNativeTermOneFamilyHoisted data hnormal B F G ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim 0
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
        l (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  classical
  let finalBound :=
    lemma320FinalBound idx.1
      (FourWiseGeneral.termOneDim 0
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right
        data.HN.carriers.psi7a data.HN.carriers.delta1
        data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps
  let zoomMass :=
    Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2)
  apply FourCorrelation.termOneBound
    (Shared := Unit) (Right := Unit) B hB hBasis idx
    (MainTheorem.Eq30.paperNativeTermOneFamilyHoisted data hnormal B F G)
    (fun _ : Unit => finalBound) (fun _ _ : Unit => zoomMass) heps
  · exact le_rfl
  · intro _
    unfold finalBound
    exact lemma320FinalBound_nonneg _ _ heps
  · intro _ _
    unfold zoomMass
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  · calc
      MainTheorem.Eq30.paperNativeTermOneFamilyHoisted data hnormal B F G ≤
          finalBound * zoomMass :=
        MainTheorem.Eq30.paperNativeTermOneFamilyHoisted_le_bound_mul_zoomAvgSq
          data hnormal hb B hB F hBasis h01 heps hpr hidxlt G hinj
      _ = Probability.avg (fun _ : Unit =>
          finalBound * Probability.avg (fun _ : Unit => zoomMass)) := by
        rw [Probability.avg_const, Probability.avg_const]
  · intro _
    exact le_rfl
  · rw [Probability.avg_const]

/-- Lemma 7.2 of Khot–Minzer–Safra for the traded Term₁. Let `B` be an orthogonal pairing, let
`hb : data.form18Basis = data.migratedForm18Basis`, and let `0 ≤ eps`. If `F` is basis-invariant,
`{0,1}`-valued and `eps`-pseudorandom at level `idx.1 < l`, then `finalFirstThirdTradedRoleMass`
is at most `pairTermBound idx.1 (termOneDim …) l (fourierLevelSqMass B F idx) eps`: the same
bound, at the same `d₁`, as for the untraded Term₁.

Together with `MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass`, this
bounds the equation-(30) Term₁ batch mass. -/
theorem finalFirstThirdTradedRoleMass_le_pairBound
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l) :
    MainTheorem.Eq30.finalFirstThirdTradedRoleMass data hnormal B F ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim 0
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
        l (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  rw [MainTheorem.Eq30.finalFirstThirdTradedRoleMass_eq_familyRoleMass
    data hnormal B F,
    MainTheorem.Eq30.finalFirstThirdFamilyRoleMass_eq_paperNativeTermOneFamilyHoisted
      data hnormal B hB F _]
  exact paperNativeTermOneFamilyHoisted_le_pairBound
    data hnormal hb B hB F hBasis h01 heps hpr hidxlt _
    (MainTheorem.Eq30.m3RoleEquivFamilyLiveFrequency_injective data hnormal
      (fun residual =>
        MainTheorem.Eq30.tradedSharedRoleEquiv data hnormal residual))

end FourWiseCorrelation.Equation30

end Grassmann.Pseudorandom
