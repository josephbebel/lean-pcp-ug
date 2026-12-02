import Grassmann.Pseudorandom.Basis26.FourthRowQt.StaticReadout
import Grassmann.Pseudorandom.FinePartition.Step3.A11Basis

/-!
# The `Γ` diagonal block of the row-4 readout matrix

This file is part of the construction of basis (26) (§§5.5 and 7, using the Lemmas of
Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006): the static rows of `M₄` (Lean index `3`) used in Lemma 7.3. A
*readout* is the linear map that reads off chosen coordinates of a vector; the row-4 readouts
read the static coordinates of a vector of `rowspan(M₄)`.

The coefficient basis `Basis26.FourthRow.liveStaticCoefficientBasis` of the fourth row splits
into a live half and a static half. On the static half, the selected row-4 readouts computed in
`Grassmann.Pseudorandom.Basis26.FourthRowQt.StaticReadout` form a matrix that is lower
triangular in the row order `Ψ₇b < Δtail < Ω < Γ` against the column order
`A7K < A₉ < A₁₀ < {A₁₂, A₁₁}`, where `A7K` is the kernel part `A₇b` of `A₇` from Step 2 of
§5.5 and `Δtail = Δ_{[2:m]}`. Its `Γ` diagonal entry is not a scalar `1`: the `Γ` index type is
`FinePartition.A11.FinalPureLeftBasis.FinalGammaIndex = InitialGammaIndex ⊕
AbsorbedGammaIndex` (the original `Γ` of `A₁₂`, and the indices `Γ̄₀` that Step 3 moves from
`A₁₁` into `A₁₂`), the `A₁₂` column covers only the initial half, and the absorbed half is
reached through the `A₁₁` column. So the `Γ` diagonal is a block, and what has to be proved is
that the block is surjective.

This file proves that, inside the kernel `NormalForm.BlockCount.fourthA2Kernel A hPairDis`
left after Lemma A.2. The window

    gammaKernelWindow A H
      = span {A₁₁ lifts} ⊔ FinePartition.FourthRowRank.fourthAfterPQ A hPairDis

is the joint `{A₁₁} ∪ {A₁₂, A₁₃}` column space, and we show

* every earlier row annihilates it (`corePRead` is identically `0` on it, and its `coreQRead`
  has no `Δtail` coordinate); this is triangularity;
* its pure-left readout hits every final `Γ` basis vector
  (`Basis26.FourthRow.exists_mem_gammaKernelWindow_pureLeft`); this is block surjectivity.

`FinePartition.PureLeftPullback` has no `A₁₁` summand, so the `A₁₁` case is not the mirror
image of the `A₁₂` case. `A₁₁` enters only through the fine core-`P`/`Q` lift, and the absorbed
pivots are reached by `FinePartition.A11.FinalA11Basis.clearedA11LiftMap` (an `A₁₁` lift with
its `A₁₂` component subtracted), whose `A₁₂` correction term is itself a member of the window
(it lies in `fourthAfterPQ`).

`coe_mem_of_mem_gammaKernelWindow` is stated against an arbitrary target submodule `V`; it is
instantiated at `Basis26.FourthRow.staticCoefficientSubmodule`, which is defined in
`Grassmann.Pseudorandom.Basis26.FourthRowQt.ForwardSubstitution`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- The `Γ` column window: the span, inside the fourth-row kernel left after Lemma A.2, of
the `A₁₁` lifts together with the whole pure-left residual `fourthAfterPQ` (the `A₁₂ ⊕ A₁₃`
column space). -/
def Basis26.FourthRow.gammaKernelWindow
    (H : Basis26.FinePartition A hPairDis) :
    Submodule F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
  Submodule.span F2
      (Set.range fun j : H.omega2 =>
        FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr j)) ⊔
    FinePartition.FourthRowRank.fourthAfterPQ A hPairDis

/-- Each `A₁₁` lift is in the window. -/
theorem Basis26.FourthRow.fineCorePQLift_a11_mem_gammaKernelWindow
    (H : Basis26.FinePartition A hPairDis) (j : H.omega2) :
    FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr j) ∈
      Basis26.FourthRow.gammaKernelWindow A H :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)

/-- The whole `A₁₂ ⊕ A₁₃` residual is in the window. -/
theorem Basis26.FourthRow.fourthAfterPQ_le_gammaKernelWindow
    (H : Basis26.FinePartition A hPairDis) :
    FinePartition.FourthRowRank.fourthAfterPQ A hPairDis ≤
      Basis26.FourthRow.gammaKernelWindow A H :=
  le_sup_right

/-! ### The window lies in the static coefficient submodule -/

/-- Every member of `gammaKernelWindow` lies in any submodule `V` that contains the static
columns of `Basis26.FourthRow.liveStaticCoefficientBasis` at the `A₁₁` and pure-left indices.
These columns are the `A₁₁` lifts (`liveStaticCoefficientBasis_apply_a11`) and the pure-left
residual basis (`liveStaticCoefficientBasis_apply_pureLeft`), which generate the window. -/
theorem Basis26.FourthRow.coe_mem_of_mem_gammaKernelWindow
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    {V : Submodule F2
      (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)}
    (h11 : ∀ t : H.omega2,
      Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr t)))) ∈ V)
    (hpureLeft : ∀ s : FinePartition.PureLeftPullback.PureLeftPullbackIndex A
        (hPairDis := hPairDis),
      Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inr (Sum.inr (Sum.inr s))) ∈ V)
    {w : NormalForm.BlockCount.fourthA2Kernel A hPairDis}
    (hw : w ∈ Basis26.FourthRow.gammaKernelWindow A H) :
    (w : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis) ∈ V := by
  classical
  have hle :
      Basis26.FourthRow.gammaKernelWindow A H ≤
        Submodule.comap
          (NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype V := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht := h11 t
      rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a11 S H t,
        Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine A H
          (Sum.inr t)] at ht
      exact ht
    · rw [← Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_span A
        (hPairDis := hPairDis), Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      have hs := hpureLeft s
      rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_pureLeft S H s,
        Basis26.FourthKernelBasis.fourthKernelBasis_apply_residual A H s] at hs
      exact hs
  exact hle hw

/-! ### Triangularity: the three earlier rows annihilate the window -/

/-- `(Ω, window) = 0`: `corePRead` vanishes on the window. The `A₁₁` lift has a vanishing
core-`p` row (`FinePartition.a11PCoordinate_repr`) and the pure-left residual is the kernel of
the whole core `(p,q)` projection. -/
theorem Basis26.FourthRow.corePRead_eq_zero_of_mem_gammaKernelWindow
    (H : Basis26.FinePartition A hPairDis)
    {w : NormalForm.BlockCount.fourthA2Kernel A hPairDis}
    (hw : w ∈ Basis26.FourthRow.gammaKernelWindow A H) :
    FinePartition.A8.corePRead A (hPairDis := hPairDis) w = 0 := by
  classical
  have hle :
      Basis26.FourthRow.gammaKernelWindow A H ≤
        LinearMap.ker (FinePartition.A8.corePRead A (hPairDis := hPairDis)) := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      refine H.pBasis.repr.injective ?_
      rw [FinePartition.A8.pBasis_repr_corePRead_a11Lift A H t, map_zero]
    · intro x hx
      simp only [LinearMap.mem_ker]
      show
        ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis x :
          NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).1 = 0
      rw [LinearMap.mem_ker.mp hx]
      rfl
  exact LinearMap.mem_ker.mp (hle hw)

/-- `(Δtail, window) = 0`: the `Δtail` coordinates of `coreQRead` vanish on the window. The
`A₁₁` lift's core-`q` row is its own `Ω₂` singleton, which misses every `Δtail` index; the
pure-left residual has no core-`q` row at all. -/
theorem Basis26.FourthRow.coreQRead_deltaTail_eq_zero_of_mem_gammaKernelWindow
    (H : Basis26.FinePartition A hPairDis)
    {w : NormalForm.BlockCount.fourthA2Kernel A hPairDis}
    (hw : w ∈ Basis26.FourthRow.gammaKernelWindow A H)
    (j : H.deltaTail) :
    H.qBasis.repr (FinePartition.A8.coreQRead A (hPairDis := hPairDis) w)
        (FinePartition.deltaTailQIndex H j) = 0 := by
  classical
  have hle :
      Basis26.FourthRow.gammaKernelWindow A H ≤
        LinearMap.ker
          ((Finsupp.lapply (FinePartition.deltaTailQIndex H j)).comp
            ((H.qBasis.repr : NormalForm.BlockCount.CoreQ A ≃ₗ[F2] _).toLinearMap.comp
              (FinePartition.A8.coreQRead A (hPairDis := hPairDis)))) := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Finsupp.lapply_apply]
      exact FinePartition.A8.qBasis_repr_coreQRead_a11Lift_deltaTail A H t j
    · intro x hx
      simp only [LinearMap.mem_ker, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Finsupp.lapply_apply]
      have hzero : FinePartition.A8.coreQRead A (hPairDis := hPairDis) x = 0 := by
        show
          ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis x :
            NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).2 = 0
        rw [LinearMap.mem_ker.mp hx]
        rfl
      rw [hzero, map_zero, Finsupp.zero_apply]
  have := LinearMap.mem_ker.mp (hle hw)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
    using this

/-! ### The block surjectivity

Both halves of `FinalGammaIndex` are attained from inside the window.  The
initial half is the `A₁₂` column itself; the absorbed half is the *cleared* `A₁₁`
combination `FinePartition.A11.FinalA11Basis.clearedA11LiftMap`, whose `A₁₂`
correction is again a member of the window. -/

/-- The `Γ` diagonal block is surjective: every final `Γ` pure-left basis vector is the
pure-left readout of some member of the `{A₁₁, A₁₂, A₁₃}` window. -/
theorem Basis26.FourthRow.exists_mem_gammaKernelWindow_pureLeft
    (H : Basis26.FinePartition A hPairDis)
    (gIdx : FinePartition.A11.FinalPureLeftBasis.FinalGammaIndex A
      (hPairDis := hPairDis) H) :
    ∃ w ∈ Basis26.FourthRow.gammaKernelWindow A H,
      FinePartition.FourthRowRank.pureLeftProj A U
          ((w : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
              A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
              A U →₀ F2) =
        FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis A H
          (Sum.inl gIdx) := by
  classical
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  have hbasis :
      FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis A H (Sum.inl gIdx) =
        FinePartition.A11.FinalPureLeftBasis.finalGammaFamily A H gIdx :=
    FinePartition.sumExtend_inl_eq
      (FinePartition.A11.FinalPureLeftBasis.finalGammaFamily_linearIndependent
        A H) gIdx
  rcases gIdx with j | index
  · refine ⟨Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
        (hPairDis := hPairDis) (Sum.inl j),
      Basis26.FourthRow.fourthAfterPQ_le_gammaKernelWindow A H
        (FinePartition.PureLeftPullback.pureLeftPullbackBasis A
          (Sum.inl j)).2, ?_⟩
    rw [hbasis]
    change FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
        (FinePartition.PureLeftPullback.pureLeftPullbackBasis A (Sum.inl j)) = _
    rw [FinePartition.PureLeftPullback.pureLeftPullbackBasis_apply_a12 A j]
    exact FinePartition.PureLeftPullback.pureLeftProjOnA12Lift A j
  · refine ⟨FinePartition.A11.FinalA11Basis.clearedA11LiftMap A H
        (FinePartition.A11.FinalA11Basis.normalizedA11Basis A H
          (Sum.inl index)), ?_, ?_⟩
    · have hsplit :
          FinePartition.A11.FinalA11Basis.clearedA11LiftMap A H
              (FinePartition.A11.FinalA11Basis.normalizedA11Basis A H
                (Sum.inl index)) =
            FinePartition.A11.ResidualGraph.a11LiftMap A H
                (FinePartition.A11.FinalA11Basis.normalizedA11Basis A H
                  (Sum.inl index)) -
              ((FinePartition.A11.FinalA11Basis.initialGammaLift A
                  (FinePartition.A11.FinalA11Basis.initialGammaComponent A H
                    (FinePartition.A11.FinalA11Basis.normalizedA11Basis A H
                      (Sum.inl index))) :
                  FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :
                NormalForm.BlockCount.fourthA2Kernel A hPairDis) := rfl
      rw [hsplit]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left ?_)
        (Submodule.mem_sup_right
          (FinePartition.A11.FinalA11Basis.initialGammaLift A
            (FinePartition.A11.FinalA11Basis.initialGammaComponent A H
              (FinePartition.A11.FinalA11Basis.normalizedA11Basis A H
                (Sum.inl index)))).2)
      rw [← Finsupp.range_linearCombination]
      exact ⟨_, rfl⟩
    · rw [hbasis,
        FinePartition.A11.FinalA11Basis.pureLeftProjOnClearedA11LiftMap A H
          (FinePartition.A11.FinalA11Basis.normalizedA11Basis A H
            (Sum.inl index))]
      exact
        FinePartition.A11.FinalA11Basis.clearedPureLeftMap_normalizedA11Basis_image
          A H index

end

end Grassmann.Pseudorandom
