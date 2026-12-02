import Grassmann.Pseudorandom.Lemma72.Hoisted.PairBound
import Grassmann.Pseudorandom.Lemma72.TradedTermOneIdentification

/-!
# Lemma 7.2: the `M₃` hoisted chain for a residual-indexed family of shared roles

In the proof of Lemma 7.2 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), which bounds Term₁ of equation (30) (the term pairing
the `M₁` and `M₃` Fourier coefficients), after the shared-role trade
(`MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass`) the `M₃` factor of
Term₁ is evaluated not at the shared role `shared` (the frequency blocks `(W, Y, D)` read by both
factors) but at the traded role `tradedSharedRoleEquiv … residual shared`, which depends on the
residual role being summed. Every step of the `M₃` chain at the hoisted key `(common, ρ)` (the
static coordinates read by both factors, together with the `Fin r13` block; module
`Grassmann.Pseudorandom.Lemma72.Hoisted.TermOne`) takes place inside the residual sum at a fixed
`(shared, residual)` pair, so the chain holds verbatim for an arbitrary family

```text
g : TermOneResidual … → TermOneShared …
```

read as "at residual `r`, use the shared role `g r`". The constant family `g = fun _ => shared`
gives back the original objects, by `rfl`.

The last step of the `M₃` bound `avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq` is
`sum_comp_injective_le_sum_univ`, a Bessel bound over distinct frequencies rather than a Parseval
identity. The traded family is the original one precomposed with a bijection of the index, hence
still injective, so the same bound holds with the same constant:
`avg_avg_sum_thirdHoistedFamilyMass_le_zoomAvgSq`, which takes the injectivity as a hypothesis.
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

/-- The `M₃` conditional square mass at the hoisted key, for a residual-indexed
family of shared roles.

This is `MainTheorem.Eq30.thirdHoistedConditionalSquareMass` with the fixed
shared role `shared` replaced by `g residual` inside the residual sum. -/
def thirdHoistedFamilyMass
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
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V) : ℝ :=
  Probability.avg (fun thirdPrivate :
      MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
            data hnormal B F (g residual) residual
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho 0),
                thirdPrivate))
            gammaBar deltaQ)))

/-- The constant family recovers the original hoisted `M₃` mass. -/
theorem thirdHoistedFamilyMass_const
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
        (fun _ => shared) common rho =
      MainTheorem.Eq30.thirdHoistedConditionalSquareMass
        data hnormal B F common rho shared := rfl

/-- The hoisted `M₃` family mass is nonnegative: it is an average of sums of squares. -/
theorem thirdHoistedFamilyMass_nonneg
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
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V) :
    0 ≤ MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common rho := by
  unfold MainTheorem.Eq30.thirdHoistedFamilyMass
    MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
  exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ =>
    Probability.avg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### The `Ω` clear and the `M₃` dependency law, for a family -/

/-- After averaging uniformly over the `M₃`-private block, the `Ω` part of the `M₁`-private block is
a translation of it and drops out. Family version of
`MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_clear_firstOmega`; the proof applies
`thirdSquareFinal_termOneOuter_privatePQ_sum` for each residual, at the shared role assigned to
that residual. -/
theorem avg_thirdPrivate_thirdSquareFinalFamily_clear_firstOmega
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
    (firstPrivate : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) :
    Probability.avg (fun thirdPrivate :
        MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F (g residual) residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, firstPrivate), thirdPrivate))
              gammaBar deltaQ))) =
      Probability.avg (fun thirdPrivate :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F (g residual) residual
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      Sum.elim (fun i => firstPrivate (Sum.inl i)) 0),
                    thirdPrivate))
                gammaBar deltaQ))) := by
  classical
  set G : (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) → ℝ :=
    fun t =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F (g residual) residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, Sum.elim (fun i => firstPrivate (Sum.inl i)) 0), t))
              gammaBar deltaQ)) with hG
  have hpoint : ∀ thirdPrivate :
      MainTheorem.Eq30.TermOneThirdPrivateIndex data → V,
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F (g residual) residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, firstPrivate), thirdPrivate))
              gammaBar deltaQ)) =
        G ((Sum.elim 0 (fun o => firstPrivate (Sum.inr o)) :
              MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) +
            thirdPrivate) := by
    intro thirdPrivate
    rw [hG]
    simp only
    rw [← MainTheorem.Eq30.termOneThirdPrivate_omega_translate data V
      firstPrivate thirdPrivate]
    refine congrArg Probability.avg (funext fun deltaQ => ?_)
    refine congrArg Probability.avg (funext fun gammaBar => ?_)
    refine Finset.sum_congr rfl (fun residual _ => ?_)
    exact MainTheorem.Eq30.thirdSquareFinal_termOneOuter_privatePQ_sum
      data hnormal B hB F (g residual) residual common firstPrivate
      thirdPrivate gammaBar deltaQ
  rw [congrArg Probability.avg (funext hpoint), avg_add_left_eq_avg]

/-- At a fixed hoisted key `(common, ρ)`, the complete `M₃` average for a family of shared roles
does not depend on the remaining `M₁`-private variables. Family version of
`MainTheorem.Eq30.avg_thirdSquareFinal_recombine_eq_thirdHoisted`. -/
theorem avg_thirdSquareFinalFamily_recombine_eq_thirdHoistedFamily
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
    (rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V) :
    Probability.avg (fun thirdPrivate :
        MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F (g residual) residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common,
                    MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                      rho rest), thirdPrivate))
              gammaBar deltaQ))) =
      MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common rho := by
  classical
  rw [MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinalFamily_clear_firstOmega
    data hnormal B hB F g common
    (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest)]
  unfold MainTheorem.Eq30.thirdHoistedFamilyMass
  refine congrArg Probability.avg (funext fun thirdPrivate => ?_)
  refine congrArg Probability.avg (funext fun deltaQ => ?_)
  refine congrArg Probability.avg (funext fun gammaBar => ?_)
  refine Finset.sum_congr rfl (fun residual _ => ?_)
  refine MainTheorem.Eq30.thirdSquareFinal_v_invariant
    data hnormal B hB F (g residual) residual common _ _ ?_ thirdPrivate
    gammaBar deltaQ
  rintro (x | x) hx
  · rcases x with x | x
    · rfl
    · exact absurd rfl (hx x)
  · rfl

/-- The hoisted `M₃` family mass equals the same average with the remaining `M₁`-private
variables averaged instead of set to zero. Family version of
`MainTheorem.Eq30.thirdHoistedConditionalSquareMass_eq_avg_rest`. -/
theorem thirdHoistedFamilyMass_eq_avg_rest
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
    (rho : Fin data.HN.carriers.r13 → V) :
    MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common rho =
      Probability.avg (fun rest :
          MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
        Probability.avg (fun thirdPrivate :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun gammaBar :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.psi7a data.HN.carriers.delta1,
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F (g residual) residual
                  ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                    ((common,
                        MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                          rho rest), thirdPrivate))
                  gammaBar deltaQ)))) := by
  classical
  have hpoint : ∀ rest :
      MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V,
      Probability.avg (fun thirdPrivate :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F (g residual) residual
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                        rho rest), thirdPrivate))
                gammaBar deltaQ))) =
        MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common rho :=
    fun rest =>
      MainTheorem.Eq30.avg_thirdSquareFinalFamily_recombine_eq_thirdHoistedFamily
        data hnormal B hB F g common rho rest
  rw [show (fun rest :
        MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
      Probability.avg (fun thirdPrivate :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F (g residual) residual
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                        rho rest), thirdPrivate))
                gammaBar deltaQ))) ) = _ from funext hpoint,
    Probability.avg_const]

/-- The `M₃` family marginal over the hoisted key `(common, ρ)` is a single average over the
final static outer assignments. Family version of
`MainTheorem.Eq30.avg_avg_thirdHoistedConditionalSquareMass_eq_avg_outer`. -/
theorem avg_avg_thirdHoistedFamilyMass_eq_avg_outer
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
        data.HN.carriers.d0Right) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common
          rho)) =
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F (g residual) residual outer gammaBar
                deltaQ))) := by
  classical
  let G : MainTheorem.Eq30.FinalStaticOuter data V → ℝ := fun outer =>
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
            data hnormal B F (g residual) residual outer gammaBar deltaQ))
  let H : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) →
      (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) → ℝ :=
    fun common first =>
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first), third)))
  have hmass : ∀ (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
      (rho : Fin data.HN.carriers.r13 → V),
      MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common rho =
        Probability.avg (fun rest :
            MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
          H common
            (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest)) :=
    fun common rho =>
      MainTheorem.Eq30.thirdHoistedFamilyMass_eq_avg_rest
        data hnormal B hB F g common rho
  have hrho : ∀ common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V,
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common
          rho) =
        Probability.avg (H common) := by
    intro common
    rw [show (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common
            rho) =
        (fun rho : Fin data.HN.carriers.r13 → V =>
          Probability.avg (fun rest :
              MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
            H common
              (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest)))
        from funext fun rho => hmass common rho]
    rw [← Probability.avg_prod_eq_avg_avg
      (fun rho : Fin data.HN.carriers.r13 → V =>
        fun rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
          H common
            (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest))]
    exact avg_comp_equiv
      (MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V) (H common)
  calc
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common
            rho)) =
        Probability.avg (fun common :
            MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
          Probability.avg (fun first :
              MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
            Probability.avg (fun third :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, first), third))))) :=
      congrArg Probability.avg (funext hrho)
    _ = Probability.avg (fun pair :
            ((MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
              (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)) ×
            (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) =>
          G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm pair)) := by
      rw [Probability.avg_prod_eq_avg_avg
        (fun p : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
            (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) =>
          fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
            G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              (p, third)))]
      rw [Probability.avg_prod_eq_avg_avg
        (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
          fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
            Probability.avg (fun third :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, first), third))))]
    _ = Probability.avg G :=
      avg_comp_equiv (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm G

/-- The `M₃` family marginal over the hoisted key, written as a sum over residual roles of
complete static averages. Family version of
`MainTheorem.Eq30.avg_avg_thirdHoistedConditionalSquareMass_eq_sum_residual`. -/
theorem avg_avg_thirdHoistedFamilyMass_eq_sum_residual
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
        data.HN.carriers.d0Right) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F g common
          rho)) =
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1,
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 2 static
              (MainTheorem.Eq30.m3RoleLiveFrequency data (g residual)
                residual) ^ 2) := by
  classical
  rw [MainTheorem.Eq30.avg_avg_thirdHoistedFamilyMass_eq_avg_outer
    data hnormal B hB F g]
  have h1 :
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F (g residual) residual outer gammaBar
                deltaQ))) =
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
            Probability.avg (fun deltaQ :
                MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun gammaBar :
                  MainTheorem.Eq30.FinalStaticGammaBar data V =>
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F (g residual) residual outer gammaBar
                  deltaQ))) := by
    rw [show (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun gammaBar :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.psi7a data.HN.carriers.delta1,
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F (g residual) residual outer gammaBar
                  deltaQ))) =
        (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            Probability.avg (fun deltaQ :
                MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun gammaBar :
                  MainTheorem.Eq30.FinalStaticGammaBar data V =>
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F (g residual) residual outer gammaBar
                  deltaQ)))
        from ?_]
    · exact Probability.avg_sum_comm _
    · funext outer
      rw [← Probability.avg_sum_comm]
      exact congrArg Probability.avg (funext fun deltaQ => Probability.avg_sum_comm _)
  rw [h1]
  exact Finset.sum_congr rfl fun residual _ =>
    MainTheorem.Eq30.avg_thirdSquareFinal_batches_eq_avg_static
      data hnormal B hB F (g residual) residual

/-- The `M₃` bound at the hoisted key for a family of shared roles. If the live-frequency family
`(shared, residual) ↦ m3RoleLiveFrequency data (G shared residual) residual` is injective, the
average over the hoisted key `(common, ρ)` of the sum over shared roles of
`thirdHoistedFamilyMass` along `G shared` is at most the average of the squared zoom level table
`theorem213ZoomLevelTable F idx`.

This is `MainTheorem.Eq30.avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq` with the
injectivity as a hypothesis; the last step is the Bessel bound
`sum_comp_injective_le_sum_univ`. For the Lemma 7.2 trade, `hinj` is supplied by
`MainTheorem.Eq30.m3RoleEquivFamilyLiveFrequency_injective`. -/
theorem avg_avg_sum_thirdHoistedFamilyMass_le_zoomAvgSq
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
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
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
            (fun residual => G shared residual) common rho)) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  rw [show (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          ∑ shared : Eq29.ClearedFrequency.TermOneShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.d0Right,
            MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
              (fun residual => G shared residual) common rho)) =
      (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
            MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
              (fun residual => G shared residual) common rho))
      from funext fun common => Probability.avg_sum_comm _]
  rw [Probability.avg_sum_comm]
  have hrow : ∀ shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right,
      Probability.avg (fun common :
          MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
            (fun residual => G shared residual) common rho)) =
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun static :
              HVertex (data.source.simultaneousStaticIndex A) V =>
            MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                (data.paperRows hnormal) 2 static
                (MainTheorem.Eq30.m3RoleLiveFrequency data
                  (G shared residual) residual) ^ 2) := fun shared =>
    MainTheorem.Eq30.avg_avg_thirdHoistedFamilyMass_eq_sum_residual
      data hnormal B hB F (fun residual => G shared residual)
  rw [show (fun shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right =>
      Probability.avg (fun common :
          MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.thirdHoistedFamilyMass data hnormal B F
            (fun residual => G shared residual) common rho))) = _
      from funext hrow]
  rw [← MainTheorem.Eq30.sum_avg_paperSplitRowFourierCoeff_sq_eq_zoomAvgSq
    data (data.paperRows hnormal) B hB F 2]
  have hprod :
      ∑ p : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 2 static
                (MainTheorem.Eq30.m3RoleLiveFrequency data
                (G p.1 p.2) p.2) ^
            2) =
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            Probability.avg (fun static :
                HVertex (data.source.simultaneousStaticIndex A) V =>
              MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                  (data.paperRows hnormal) 2 static
              (MainTheorem.Eq30.m3RoleLiveFrequency data
                    (G shared residual) residual) ^
                2) :=
    Fintype.sum_prod_type _
  rw [← hprod]
  exact sum_comp_injective_le_sum_univ
    (fun p : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right ×
        Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1 =>
      MainTheorem.Eq30.m3RoleLiveFrequency data (G p.1 p.2) p.2)
    hinj
    (fun liveFrequency =>
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          (data.paperRows hnormal) 2 static liveFrequency ^ 2))
    (fun _ => Probability.avg_nonneg fun _ => sq_nonneg _)

end MainTheorem.Eq30

end Grassmann.Pseudorandom
