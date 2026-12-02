import Grassmann.Pseudorandom.Basis26.FourthRowQt.StaticReadout

/-!
# Core `(p,q)` support of the fourth-row static-rest columns

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The fourth-row static index splits as
`Ψ7b ⊕ rest` (`Ψ₇b` indexes the kernel rows `A₇b` of the §5.5 Step 2 split of
`A₇`), where `rest` is the paper's `A₉`--`A₁₃` family: the `Δ_{[2:m]}` (`A₉`),
`Ω₁ ⊕ Ω₂` (`A₁₀`), `Ω₂` (`A₁₁`) and pure-left (`A₁₂`/`A₁₃`) generators.  This file proves that
both core readouts of a static-rest column are supported on the *late* matched indices
`Δ_{[2:m]} ⊕ Ω₁ ⊕ Ω₂`, never on `Δ₀` or `Δ₁`
(`Basis26.FourthRow.staticRest_corePRead_repr_eq_zero` and
`Basis26.FourthRow.staticRest_coreQRead_repr_eq_zero`). The matched-head vanishing statements of
`Grassmann.Pseudorandom.Eq30.FourthSource.LiveImageVanishing` use these facts.

The `A₁₀` case of the `q`-side statement needs `FinePartition.a10QSupported`, which is not a
field of `FinePartition.TriangularPartition` but is the second component of the
`Basis26.Source.terminalQ` field. The `q`-side statement therefore takes it as the hypothesis
`hsupport`, supplied as `source.terminalQ.2`.

The `p`-side statement uses only `TriangularPartition` fields (`a9_fst_mem_tailOmega`,
`a10_fst`, `a11_fst`). It is specific to these generators: the live `A₈` atom also lies in
`NormalForm.BlockCount.fourthA2Kernel` and has a nonzero `Δ₁` `p`-row, so the statement does not
extend to the whole post-A2 kernel (the span of the lifts of `A₈ … A₁₃`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-! ### The `p`-mirror of `coreQRead_a9Lift` -/

namespace FinePartition.A8

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (H : FourthPartition A hPairDis)

/-- The `A₉` lift's `p`-row is the paper's triangular tail correction
`σ(p_{Δ[s+1:m]})`.  This is the `p`-mirror of `coreQRead_a9Lift`. -/
theorem corePRead_a9Lift (j : H.deltaTail) :
    corePRead A (hPairDis := hPairDis)
        (FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inr j)))) =
      FinePartition.a9PCorrection H j := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H
        (Sum.inl (Sum.inl (Sum.inr j)))) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).1 = _
  rw [FinePartition.CorePQLift.corePQProjOnFineCorePQLift]
  rfl

end FinePartition.A8

/-! ### The live matched indices avoid the late triangular indices -/

namespace FinePartition

variable {K : Type*} {P : Type*} {Q : Type*}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The late `A₉`/`A₁₀`/`A₁₁` indices `tailOmegaPIndex H s` are all images under
`H.partition.symm`. -/
theorem tailOmegaPIndex_eq_partitionSymm
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition (K := K) hPQ W)
    (s : H.deltaTail ⊕ (H.omega1 ⊕ H.omega2)) :
    tailOmegaPIndex H s =
      H.partition.symm
        (Sum.elim
          (fun j => Sum.inl (Sum.inl (Sum.inr j)))
          (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o)) s) := by
  rcases s with j | (o | o) <;> rfl

/-- A matched `Δ₀` index is never one of the late `A₉`/`A₁₀`/`A₁₁` indices. -/
theorem delta0Index_notMem_range_tailOmegaPIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition (K := K) hPQ W)
    (d : H.delta0) :
    H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))) ∉
      Set.range (tailOmegaPIndex H) := by
  rintro ⟨s, hs⟩
  rw [tailOmegaPIndex_eq_partitionSymm] at hs
  have h := H.partition.symm.injective hs
  rcases s with j | (o | o) <;> simp at h

/-- A matched `Δ₁` (`A₈`) index is never one of the late indices either. -/
theorem delta1PIndex_notMem_range_tailOmegaPIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition (K := K) hPQ W)
    (d : H.delta1) :
    delta1PIndex H d ∉ Set.range (tailOmegaPIndex H) := by
  rintro ⟨s, hs⟩
  rw [tailOmegaPIndex_eq_partitionSymm, delta1PIndex] at hs
  have h := H.partition.symm.injective hs
  rcases s with j | (o | o) <;> simp at h

end FinePartition

/-! ### The static-rest columns' core rows -/

section StaticRest

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (S : FinePartition.SevenBlockData A hPairDis)
  (H : Basis26.FinePartition A hPairDis)

/-- **The `p`-row of every `A₉`--`A₁₃` column is late.**  The `A₉` column
contributes its triangular `σ(p_{Δ[s+1:m]})` tail (`a9_fst_mem_tailOmega`), the
`A₁₀` column its `Ω` pivot (`a10_fst`), the `A₁₁` column nothing (`a11_fst`), and
the pure-left columns lie in the kernel of the core projection. -/
theorem Basis26.FourthRow.staticRest_corePRead_repr_eq_zero
    (rest :
      (((H.deltaTail ⊕ (H.omega1 ⊕ H.omega2)) ⊕ H.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)))
    (k : H.ι) (hk : k ∉ Set.range (FinePartition.tailOmegaPIndex H)) :
    H.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr rest)))) k = 0 := by
  rcases rest with ((tail | omega) | terminal) | pureLeft
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a9 S H tail,
      NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel,
      Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine,
      FinePartition.A8.corePRead_a9Lift A H tail]
    exact FinePartition.a9PCorrection_repr_eq_zero_of_not_tailOmega H tail k hk
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a10 S H omega,
      NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel,
      Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine,
      FinePartition.A8.corePRead_a10Lift A H omega,
      FinePartition.a10PCoordinate_repr]
    refine Finsupp.single_eq_of_ne (fun h => hk ⟨Sum.inr omega, ?_⟩)
    rw [← FinePartition.A8.a10PIndex_eq_tailOmegaPIndex A H omega]
    exact h.symm
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a11 S H terminal,
      NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel,
      Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine,
      FinePartition.A8.corePRead_a11Lift A H terminal,
      FinePartition.a11PCoordinate_repr]
    rfl
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_pureLeft S H pureLeft,
      NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel,
      Basis26.FourthKernelBasis.fourthKernelBasis_apply_residual,
      FinePartition.A8.corePRead_pureLeftResidualBasisInclusion A pureLeft,
      map_zero]
    rfl

/-- **The `q`-row of every `A₉`--`A₁₃` column is late.**  `A₉` is its own
`Δ_{[2:m]}` pivot (`a9_snd`), `A₁₁` its own `Ω₂` pivot (`a11_snd`), the pure-left
columns vanish, and the `A₁₀` correction is supported on `Ω₁` by `hsupport`
(supplied as `source.terminalQ.2`). -/
theorem Basis26.FourthRow.staticRest_coreQRead_repr_eq_zero
    (hsupport : FinePartition.a10QSupported H)
    (rest :
      (((H.deltaTail ⊕ (H.omega1 ⊕ H.omega2)) ⊕ H.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)))
    (k : H.ι) (hk : k ∉ Set.range (FinePartition.tailOmegaPIndex H)) :
    H.qBasis.repr
        (NormalForm.BlockCount.coreQProjOnFourth A hPairDis
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr rest)))) k = 0 := by
  rcases rest with ((tail | omega) | terminal) | pureLeft
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a9 S H tail,
      NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel,
      Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine,
      FinePartition.A8.coreQRead_a9Lift A H tail,
      FinePartition.a9QCoordinate_repr]
    refine Finsupp.single_eq_of_ne (fun h => hk ⟨Sum.inl tail, ?_⟩)
    exact h.symm
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a10 S H omega,
      NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel,
      Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine,
      FinePartition.A8.coreQRead_a10Lift A H omega]
    refine FinePartition.a10QCorrection_repr_eq_zero_of_not_omega1 H hsupport
      omega k ?_
    rintro ⟨o, ho⟩
    exact hk ⟨Sum.inr (Sum.inl o), ho⟩
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a11 S H terminal,
      NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel,
      Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine,
      FinePartition.A8.coreQRead_a11Lift A H terminal,
      FinePartition.a11QCoordinate_repr]
    refine Finsupp.single_eq_of_ne (fun h => hk ⟨Sum.inr (Sum.inr terminal), ?_⟩)
    exact h.symm
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_pureLeft S H pureLeft,
      NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel,
      Basis26.FourthKernelBasis.fourthKernelBasis_apply_residual,
      FinePartition.A8.coreQRead_pureLeftResidualBasisInclusion A pureLeft,
      map_zero]
    rfl

end StaticRest

end Grassmann.Pseudorandom
