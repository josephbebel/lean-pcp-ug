import Grassmann.Pseudorandom.Lemma72.RoleSupport.PaperRolesNormalFormEquiv

/-!
# The equation-(30) Term₁ in final coordinates, and its sheared form

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), the pairing of
the factors for `M₁ = A 0` and `M₃ = A 2`.

`MainTheorem.Eq30.firstThirdRoleMass` (module `Grassmann.Pseudorandom.Eq30.FirstThird.Mass`)
is the `Term₁` produced by the Cauchy–Schwarz step of equation (30) in the initial
pure-left coordinates (the coordinates of the `u` family, split as `u_Γ`, `u_{Γ̄}`), before the
basis change of §5.5 Step 3, which moves a subset `Γ̄₀ ⊆ Γ̄` into `Γ` through `A₁₁`: one shared
`StaticOuter` (carrying the initial `fourthGamma`) and two independent `StaticGammaBar` averages
(each carrying the initial `fourthGammaBar`).

`MainTheorem.Eq30.paperNativeTermOne` is stated in the final coordinates: one
shared `FinalStaticOuter` (carrying the enlarged `finalGammaCount`) and two
independent `FinalStaticGammaBar` averages.

These two index types are not in bijection:

```text
Basis26.NormalForm.semanticSharedGammaTwoGammaBar_count :
  fourthGamma + fourthGammaBar + fourthGammaBar
    = finalGammaCount + finalGammaBarCount + finalGammaBarCount + absorbedCount
```

(module `Grassmann.Pseudorandom.Eq30.StaticBatch.IndexTransport`), so the Step 3 basis
change cannot be transported after the `Γ̄` batch has been duplicated. The `absorbedCount`
directions moved into `Γ` by `A₁₁` are duplicated in the initial-coordinate `Term₁` and shared in
the final one, so an equality of the two aggregates would amount to a decorrelation identity in
the absorbed coordinates, which is not available.

This file therefore defines the `Term₁` obtained by performing the Cauchy–Schwarz step
after the Step 3 basis change, and rewrites it in sheared form:

* `MainTheorem.Eq30.finalFirstThirdRoleMass`: `Term₁` in final coordinates;
* `MainTheorem.Eq30.finalFirstThirdRoleMass_eq_sum_unsheared`: the role sum of the
  unsheared batch correlations, obtained from the outer split
  (`avg_termOneStaticOuter_eq_common_first_third`), the reindexing of the common key, and
  Fubini for the two averages (`avg_avg_avg_doubleAverage_mul_eq_privateBatchAverage`);
* `MainTheorem.Eq30.finalFirstThirdRoleMass_eq_sum_sheared`: the same after the
  simultaneous P/Q shear (which adds the `p`-copy of the private `Ω` and `Δ_{[2:m]}`
  coordinates to the `q`-copy), which keeps the squares intact
  (`paperFixedRolesFinalUnshearedBatchCorrelation_eq_sheared`).

## Implementation notes

The common key is reindexed to `HVertex (Fin (termOneD1PrefixLength data)) V`
by `termOneCommonOuterEquivPrefix` only as a bijection of finite index types for Fubini;
it is never passed to `termOneD1PrefixFirstFactor`, so it is a common key and
not a prefix.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- **The equation-(30) `Term₁` in final coordinates.**

The analogue of `MainTheorem.Eq30.firstThirdRoleMass` with the pure-left
Cauchy–Schwarz taken *after* the Step 3 basis change: one shared
`FinalStaticOuter` (the enlarged final `Γ` included) and two independent
`FinalStaticGammaBar`/`FinalStaticDelta` pairs, one per row.

The role sum is displayed as the paper's three separate role blocks of eq. (29): `shared =
(W,Y,D)` is common to both factors, `left = (Q,N,P,T)` occurs only in `M₁`, and
`residual = (Z,B,S,X)` only in `M₃`, the same regrouping that
`firstThirdRoleMass_eq_sharedRoleProduct` performs on the pre-Step-3 object. -/
noncomputable def MainTheorem.Eq30.finalFirstThirdRoleMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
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
                  data hnormal B F shared residual outer gammaBarValues delta)))

/-- One role block of the final `Term₁`: the outer average splits into the
common key and the two private blocks, and the two `Γ̄`/`Δ_{[2:m]}`
double averages separate into the paper's four independent private batches.

No coefficient square is expanded; both remain intact. -/
theorem MainTheorem.Eq30.avg_finalRoleProduct_eq_unshearedBatchCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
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
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
          MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
            data hnormal B F shared left outer gammaBarValues delta)) *
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F shared residual outer gammaBarValues delta))) =
      MainTheorem.Eq30.paperFixedRolesFinalUnshearedBatchCorrelation
        data hnormal B F shared left residual := by
  classical
  -- First split the outer average into common / `M₁`-private / `M₃`-private.
  rw [MainTheorem.Eq30.avg_termOneStaticOuter_eq_common_first_third data
    (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
          MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
            data hnormal B F shared left outer gammaBarValues delta)) *
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F shared residual outer gammaBarValues delta)))]
  -- Then rename the common index as the common key. This is a
  -- bijection of index types; the key is never passed to a prefix factor.
  rw [← avg_comp_equiv
    (MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm
    (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      Probability.avg (fun first :
          MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun gammaBarValues :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
                data hnormal B F shared left
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common, first), third))
                gammaBarValues delta)) *
            Probability.avg (fun gammaBarValues :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual
                  ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                    ((common, first), third))
                  gammaBarValues delta)))))]
  -- Finally separate the two `Γ̄`/`Δ_{[2:m]}` double averages into the four
  -- independent private batches.
  rw [avg_avg_avg_doubleAverage_mul_eq_privateBatchAverage
    (fun (common : HVertex (Fin (termOneD1PrefixLength data)) V)
        (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
        (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
        (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
        (delta : MainTheorem.Eq30.FinalStaticDelta data V) =>
      MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
        data hnormal B F shared left
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm common,
            first), third))
        gammaBarValues delta)
    (fun (common : HVertex (Fin (termOneD1PrefixLength data)) V)
        (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
        (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
        (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
        (delta : MainTheorem.Eq30.FinalStaticDelta data V) =>
      MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
        data hnormal B F shared residual
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm common,
            first), third))
        gammaBarValues delta)]
  rfl

/-- **The final-coordinate `Term₁` before the P/Q shear**: `finalFirstThirdRoleMass` is the
sum over shared, left and residual roles of
`paperFixedRolesFinalUnshearedBatchCorrelation`. -/
theorem MainTheorem.Eq30.finalFirstThirdRoleMass_eq_sum_unsheared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.finalFirstThirdRoleMass data hnormal B F =
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
        ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesFinalUnshearedBatchCorrelation
              data hnormal B F shared left residual := by
  classical
  unfold MainTheorem.Eq30.finalFirstThirdRoleMass
  simp_rw [Probability.avg_sum_comm]
  refine Finset.sum_congr rfl fun shared _ => ?_
  refine Finset.sum_congr rfl fun left _ => ?_
  refine Finset.sum_congr rfl fun residual _ => ?_
  exact MainTheorem.Eq30.avg_finalRoleProduct_eq_unshearedBatchCorrelation
    data hnormal B F shared left residual

/-- **The final-coordinate `Term₁` after the paper's simultaneous P/Q shear.**

This is the complete role sum of `paperFixedRolesShearedPhysicalCorrelation`, with both
partial Fourier squares still intact; it is the starting point of the `Term₁`
factorization. -/
theorem MainTheorem.Eq30.finalFirstThirdRoleMass_eq_sum_sheared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.finalFirstThirdRoleMass data hnormal B F =
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
        ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesShearedPhysicalCorrelation
              data hnormal B F shared left residual := by
  classical
  rw [MainTheorem.Eq30.finalFirstThirdRoleMass_eq_sum_unsheared
    data hnormal B F]
  refine Finset.sum_congr rfl fun shared _ => ?_
  refine Finset.sum_congr rfl fun left _ => ?_
  refine Finset.sum_congr rfl fun residual _ => ?_
  exact MainTheorem.Eq30.paperFixedRolesFinalUnshearedBatchCorrelation_eq_sheared
    data hnormal B F shared left residual

end Grassmann.Pseudorandom
