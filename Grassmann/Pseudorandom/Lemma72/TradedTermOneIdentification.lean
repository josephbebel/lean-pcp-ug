import Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidual

/-!
# Lemma 7.2: identifying Term₁ by a shared-role change of variables

In the proof of Lemma 7.2 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), which bounds Term₁ of equation (30) (the `M₁`/`M₃`
term), the frequency blocks of equation (29) are grouped into roles: *shared* `(W, Y, D)`, read
by both factors, *private-left* `(Q, N, P, T)`, read only by `M₁`, and *residual* `(Z, B, S, X)`.
The residual-dependent `K1` shift (a translation of the frequency on the cleared input block
`K₁` of `λ₁`) is moved across the joint role sum onto the shared role of the `M₃` factor.
`termOneRoleShiftTrade_dualFrequencyAction` performs this change of variables on the whole sum,
before the summands are identified one by one.

The main result, `MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass`,
identifies the final-coordinate Term₁ batch mass with `finalFirstThirdTradedRoleMass`, which
evaluates the `M₃` factor at `tradedSharedRoleEquiv … residual shared`. The resulting frequency
family is still injective (`m3TradedRoleLiveFrequency_injective`), so the Bessel bound gives the
same numerical bound.

The change of variables uses `firstResidualK1SourceShift_termOneRoles_eq`: the shift depends only
on the residual role. A pointwise translation of each summand would instead need
`firstResidualLiveShift = 0`, which fails in general, since the shift includes the `σ(y)` tail of
the `M₄` rows at the `Y1, Y2, Y5` targets (the `K₁` coordinates `y_{Φ₁}, y_{Φ₂}, y_{Φ₅}`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

namespace MainTheorem.Eq30

/-! ### The traded shared role -/

/-- The Lemma 7.2 shared-role trade at the normal-form counts: the translation
`sharedRoleTranslateEquiv` by the K1 shift of `residual`, conjugated by `sharedCountEquiv` (the
residual is read through `residualCountEquiv`).

`MainTheorem.Eq30.sharedRoleTranslateEquiv` acts on the equation-(29) source counts
`data.source.*`, while the Term₁ role masses are indexed by the normal-form counts
`data.HN.carriers.*`; conjugating makes the two count reindexings cancel by
`Equiv.symm_apply_apply`, without cast lemmas. Each translation is an involution over `F₂`, and
the resulting `Equiv` is what `m3TradedRoleLiveFrequency_injective` needs. -/
def tradedSharedRoleEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right ≃
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right :=
  ((MainTheorem.Eq30.sharedCountEquiv data V).symm.trans
      (MainTheorem.Eq30.sharedRoleTranslateEquiv
        (MainTheorem.Eq30.sharedOfK1Shift
          (MainTheorem.Eq30.firstResidualRoleShift data hnormal
            ((MainTheorem.Eq30.residualCountEquiv data V).symm
              residual))))).trans
    (MainTheorem.Eq30.sharedCountEquiv data V)

/-- Read back on the equation-(29) source counts, the traded shared role is the translation
`sharedRoleTranslateEquiv` (by the shared part of the K1 shift of `residual`) of the source-count
shared role. -/
theorem sharedCountEquiv_symm_tradedSharedRoleEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    (MainTheorem.Eq30.sharedCountEquiv data V).symm
        (MainTheorem.Eq30.tradedSharedRoleEquiv data hnormal residual shared) =
      MainTheorem.Eq30.sharedRoleTranslateEquiv
        (MainTheorem.Eq30.sharedOfK1Shift
          (MainTheorem.Eq30.firstResidualRoleShift data hnormal
            ((MainTheorem.Eq30.residualCountEquiv data V).symm residual)))
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared) :=
  (MainTheorem.Eq30.sharedCountEquiv data V).symm_apply_apply _

/-! ### The traded Term₁ role mass -/

/-- The final-coordinate Term₁ role mass after the shared-role trade.

It is `MainTheorem.Eq30.finalFirstThirdRoleMass` with the shared role of the `M₃` factor replaced by
`tradedSharedRoleEquiv … residual shared`. It equals the Term₁ batch mass
(`finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass`) and satisfies the same pair bound
(`finalFirstThirdTradedRoleMass_le_pairBound`). -/
def finalFirstThirdTradedRoleMass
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
                  data hnormal B F
                  (MainTheorem.Eq30.tradedSharedRoleEquiv data hnormal residual
                    shared)
                  residual outer gammaBarValues delta)))

/-! ### Identification of the Term₁ batch mass -/

/-- The final-coordinate Term₁ batch mass equals the traded Lemma 7.2 role mass
`finalFirstThirdTradedRoleMass`.

Proof outline:

1. the role reindex `Eq29.PaperFrequency.productEquivTermOneRoles`;
2. the trade `termOneRoleShiftTrade_dualFrequencyAction` at the K1 shift
   `firstResidualRoleShift`, applied to the whole role sum;
3. the simultaneous count reindex `sharedCountEquiv`/`leftCountEquiv`/`residualCountEquiv`;
4. row-representative transport at the final static batches, via
   `finalPaperBatchFourierCoeff_eq_of_rowSpace_eq`;
5. for `M₃`, `paperRoleTranslatedSource_third_eq` (the `M₃` shift is identically zero);
6. the `(shared, left, residual)` regrouping, by `termOneK1SourceOfRoles_residual_irrel` and
   `termOneK3SourceOfRoles_roleTranslate`.

No live frequency is translated pointwise: the shift is moved across the role sum and ends up on the
`M₃` shared role, where the Bessel bound still applies (`m3TradedRoleLiveFrequency_injective`). -/
theorem finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    MainTheorem.Eq30.finalFirstThirdBatchMass data hnormal B F rows =
      MainTheorem.Eq30.finalFirstThirdTradedRoleMass data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.finalFirstThirdBatchMass
    MainTheorem.Eq30.finalFirstThirdTradedRoleMass
  apply congrArg Probability.avg
  funext outer
  -- Row-representative transport, once per row, at the final static batches.
  have hrow0 :
      ∀ (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
        (deltaP : MainTheorem.Eq30.FinalStaticDelta data V)
        (frequency : data.source.simultaneousLiveIndex → V),
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP 0 0 frequency 0 =
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
            (data.paperRows hnormal) 0
            (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
              gammaBarValues 0 deltaP 0)
            frequency := by
    intro gammaBarValues deltaP frequency
    rw [MainTheorem.Eq30.finalPaperBatchFourierCoeff_eq_of_rowSpace_eq
      data B F hBasis rows (data.paperRows hnormal) 0 (hrows 0).symm]
    rfl
  have hrow2 :
      ∀ (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
        (deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
        (frequency : data.source.simultaneousLiveIndex → V),
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
            gammaBarValues 0 deltaQ 2 frequency 0 =
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
            (data.paperRows hnormal) 2
            (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
              gammaBarValues 0 0 deltaQ)
            frequency := by
    intro gammaBarValues deltaQ frequency
    rw [MainTheorem.Eq30.finalPaperBatchFourierCoeff_eq_of_rowSpace_eq
      data B F hBasis rows (data.paperRows hnormal) 2 (hrows 2).symm]
    rfl
  refine Eq.trans ?_ (Eq.trans
    (MainTheorem.Eq30.termOneRoleShiftTrade_dualFrequencyAction (V := V)
      (Basis26.FirstRow.k1Map data)
      (fun t : data.source.simultaneousLiveIndex → V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
            MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP 0 0 t 0 ^ 2)))
      (fun s : Eq29.ClearedK3Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
                gammaBarValues 0 deltaQ 2
                (dualFrequencyAction (Basis26.ThirdRow.k3Map data) s)
                0 ^ 2)))
      (fun residual : Eq29.PaperFrequency.TermOneResidual V
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.delta1Count =>
        MainTheorem.Eq30.firstResidualRoleShift data hnormal residual)) ?_)
  · -- The role reindex; then the K1 source becomes the residual-only shift
    -- and the K3 source is unchanged.
    rw [← Equiv.sum_comp
      (Eq29.PaperFrequency.productEquivTermOneRoles V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count).symm]
    refine Finset.sum_congr rfl ?_
    rintro ⟨shared, left, residual⟩ -
    have hfirst :
        dualFrequencyAction (Basis26.FirstRow.k1Map data)
            (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
              ((Eq29.PaperFrequency.productEquivTermOneRoles V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count).symm (shared, left, residual))).1 =
          fun i =>
            dualFrequencyAction (Basis26.FirstRow.k1Map data)
              (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left
                residual) i +
            dualFrequencyAction (Basis26.FirstRow.k1Map data)
              (MainTheorem.Eq30.firstResidualRoleShift data hnormal
                residual) i := by
      rw [MainTheorem.Eq30.dualFrequencyAction_k1Map_paperRoleTranslatedSource_first
        data hnormal _,
        MainTheorem.Eq30.firstResidualLiveShift_termOneRoles_eq data hnormal
          shared left residual]
      rfl
    have hthird :
        (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
            ((Eq29.PaperFrequency.productEquivTermOneRoles V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count).symm
              (shared, left, residual))).2.2.1 =
          Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual :=
      MainTheorem.Eq30.paperRoleTranslatedSource_third_eq data hnormal _
    simp only [hfirst, hthird]
  · -- The count reindex, then the two role identifications.
    rw [← Equiv.sum_comp
      (((MainTheorem.Eq30.sharedCountEquiv data V).prodCongr
        ((MainTheorem.Eq30.leftCountEquiv data V).prodCongr
          (MainTheorem.Eq30.residualCountEquiv data V))).symm)]
    simp only [Fintype.sum_prod_type, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply]
    refine Finset.sum_congr rfl ?_
    intro shared _
    refine Finset.sum_congr rfl ?_
    intro left _
    refine Finset.sum_congr rfl ?_
    intro residual _
    set shared' := (MainTheorem.Eq30.sharedCountEquiv data V).symm shared
      with hshared'
    set left' := (MainTheorem.Eq30.leftCountEquiv data V).symm left with hleft'
    set residual' :=
      (MainTheorem.Eq30.residualCountEquiv data V).symm residual
      with hresidual'
    refine congrArg₂ (· * ·) ?_ ?_
    · -- `M₁`: row transport, then the residual irrelevance.
      unfold MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
      simp_rw [hrow0]
      rw [Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel shared'
        left' residual'
        ({ Z := 0, B := 0, S := 0, X := 0 } :
          Eq29.PaperFrequency.TermOneResidual V
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.a7Rank data.source.delta1Count)]
    · -- `M₃`: row transport, then the traded shared role.
      unfold MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
      simp_rw [hrow2]
      rw [MainTheorem.Eq30.sharedCountEquiv_symm_tradedSharedRoleEquiv data
        hnormal shared residual]
      rw [MainTheorem.Eq30.termOneK3SourceOfRoles_roleTranslate
        (MainTheorem.Eq30.firstResidualRoleShift data hnormal residual')
        shared' left'
        ({ Q := 0, N := 0, P := 0, T := 0 } :
          Eq29.ClearedFrequency.TermOneLeft V
            data.source.a7Rank data.source.delta1Count
            data.source.sharedA2.n5 data.source.sharedA2.n6)
        residual']

end MainTheorem.Eq30

end Grassmann.Pseudorandom
