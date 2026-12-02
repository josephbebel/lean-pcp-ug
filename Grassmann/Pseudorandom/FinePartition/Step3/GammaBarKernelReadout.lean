import Grassmann.Pseudorandom.FinePartition.Step3.GammaBarVanishing

/-!
# The final `GammaBar` readout on the post-Lemma-A.2 fourth-row kernel

This file is part of the formalization of Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006): clearing the `GammaBar`
coordinates (`u_{Γ̄}`, the pure-left `u` variables that are not `A₁₂` pivots) of the fourth row
`M₄` in equation (30).  It treats the readout; the vanishing of the coordinates themselves is in
`Grassmann.Pseudorandom.FinePartition.Step3.GammaBarVanishing`.

The post-Lemma-A.2 fourth-row kernel `NormalForm.BlockCount.fourthA2Kernel` is the space of
fourth-row coefficient vectors left after the seven Lemma A.2 blocks `A₁, …, A₇` of basis (19)
are removed. `FinePartition.A11.FinalPureLeftBasis.finalGammaBarKernelReadout` is the analogue,
in the final basis, of `Basis26.Source.fourthSourceGammaBarReadout`: it
reads the pure-left (`u`) block of a vector of this kernel in the
basis `finalPureLeftBasis`, at a `GammaBar` index.

Two vanishing statements are proved for it, one per summand of
`Basis26.FourthKernelBasis.fourthKernelBasis`:

* **A₁₂/A₁₃.**  It kills `FinePartition.FourthRowRank.fourthAfterPQ` (the vectors of the kernel
  with no core `(p,q)` component), because
  that summand's pure-left image is `A11.ResidualGraph.InitialGammaRange`,
  which is spanned by the initial part of the final `Gamma` family
  (`initialGammaRange_le_span_finalPureLeftBasis_inl_inl`).
* **A₁₁.**  It kills every combination of the lifts of `A₁₁ = {q_j + σ(·) : j ∈ Ω₂}`
  (`A11.ResidualGraph.a11LiftMap`), because Step 3 absorbs exactly their
  pure-left content into `Gamma`: modulo `InitialGammaRange` their pure-left
  readout lands in the range of `A11.ResidualGraph.residualProjection`, whose
  chosen representatives are the absorbed part of the final `Gamma` family.

Consequently the readout factors through
`FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel` and, on top of that,
annihilates the A₁₁ part of that core `(p,q)` image.  What is left is
the A₈/A₉/A₁₀ lifts; in §5.4 of the paper,
`A₉ = B_s = {q_j + σ(p_{Δ[s+1:m]}) + σ(v,u)}` keeps its `u` term.  So the `GammaBar`
coordinates depend only on the §5.4 normalization of the A₈/A₉/A₁₀ row lifts, and not on the
choice of lift: `FinePartition.CorePQLift.fineCorePQLift` is a `Classical.choose` whose
only specified property is its core-`(p,q)` image, and
`finalGammaBarKernelReadout_lift_eq_of_corePQProj_eq` shows that this property determines the
readout.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Pure-left `u`-coordinate readout on the whole post-Lemma-A.2 fourth-row kernel.
This is `FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ` without the
restriction to the post-`p,q` residual. -/
def FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A :=
  (FinePartition.FourthRowRank.pureLeftProj A U).comp
    ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).subtype.comp
      (NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype)

/-- On the post-`p,q` residual the kernel-level pure-left readout is the
A₁₂/A₁₃ readout. -/
theorem FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel_coe_fourthAfterPQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (x : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :
    FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel A hPairDis
        (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) =
      FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis x :=
  rfl

namespace FinePartition.A11.FinalPureLeftBasis

open Grassmann.Pseudorandom.FinePartition.A11.ResidualGraph Boolean

/-- The pure-left subspace spanned by the final `Gamma` family, i.e. by
the initial A₁₂ pivots together with the A₁₁ representatives absorbed by Step 3. -/
def finalGammaSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Submodule F2 (FinePartition.FourthRowRank.PureLeftCoeff A) :=
  Submodule.span F2
    (Set.range (fun index : FinalGammaIndex A (hPairDis := hPairDis) H =>
      finalPureLeftBasis A H (Sum.inl index)))

/-- **The final `GammaBar` coordinates vanish on the final `Gamma` span**: a vector of
`finalGammaSpan` has zero `finalPureLeftBasis` coordinate at every `GammaBar` index. -/
theorem finalPureLeftBasis_repr_gammaBar_eq_zero_of_mem_finalGammaSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (v : FinePartition.FourthRowRank.PureLeftCoeff A)
    (hv : v ∈ finalGammaSpan A H)
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    (finalPureLeftBasis A H).repr v (Sum.inr gammaBar) = 0 := by
  classical
  let W : Submodule F2 (FinePartition.FourthRowRank.PureLeftCoeff A) :=
    { carrier :=
        {x | ∀ j : FinalGammaBarIndex A (hPairDis := hPairDis) H,
          (finalPureLeftBasis A H).repr x (Sum.inr j) = 0}
      add_mem' := by
        intro x y hx hy j
        simp [hx j, hy j]
      zero_mem' := by
        intro j
        simp
      smul_mem' := by
        intro c x hx j
        simp [hx j] }
  have hgen :
      Set.range (fun index : FinalGammaIndex A (hPairDis := hPairDis) H =>
        finalPureLeftBasis A H (Sum.inl index)) ⊆ (W : Set _) := by
    rintro x ⟨index, rfl⟩
    intro j
    rw [(finalPureLeftBasis A H).repr_self]
    exact Finsupp.single_eq_of_ne (by simp)
  have hspan :
      Submodule.span F2
        (Set.range (fun index : FinalGammaIndex A (hPairDis := hPairDis) H =>
          finalPureLeftBasis A H (Sum.inl index))) ≤ W :=
    Submodule.span_le.mpr hgen
  exact hspan hv gammaBar

/-- The initial A₁₂/`Gamma` range sits inside the final `Gamma` span. -/
theorem initialGammaRange_le_finalGammaSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    InitialGammaRange A (hPairDis := hPairDis) ≤ finalGammaSpan A H := by
  refine le_trans (initialGammaRange_le_span_finalPureLeftBasis_inl_inl A H) ?_
  refine Submodule.span_le.mpr ?_
  rintro x ⟨index, rfl⟩
  exact Submodule.subset_span ⟨Sum.inl index, rfl⟩

/-- The absorbed part of the final `Gamma` family is the chosen
representative of the corresponding basis vector of the range of the residual graph. -/
theorem finalPureLeftBasis_inl_inr
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (index : AbsorbedGammaIndex H) :
    finalPureLeftBasis A H (Sum.inl (Sum.inr index)) =
      residualSection A
        (linearMapRangeFinBasis (residualProjection A H) index :
          ResidualPureLeft A (hPairDis := hPairDis)) := by
  exact Grassmann.Pseudorandom.FinePartition.sumExtend_inl_eq
    (finalGammaFamily_linearIndependent A H) (Sum.inr index)

/-- **Step 3 absorbs the A₁₁ pure-left content into `Gamma`.**  Every
combination of the original A₁₁ row lifts has its pure-left readout inside the
final `Gamma` span. -/
theorem a11PureLeftMap_mem_finalGammaSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (c : A11Coordinates H) :
    a11PureLeftMap A H c ∈ finalGammaSpan A H := by
  classical
  set R := InitialGammaRange A (hPairDis := hPairDis) with hR
  set G := finalGammaSpan A H with hG
  have hle : R ≤ G := initialGammaRange_le_finalGammaSpan A H
  -- the absorbed part generates the range of the residual graph
  have hgen :
      Set.range (fun index : AbsorbedGammaIndex H =>
          (linearMapRangeFinBasis (residualProjection A H) index :
            ResidualPureLeft A (hPairDis := hPairDis))) ⊆
        (Submodule.map R.mkQ G : Set _) := by
    rintro _ ⟨index, rfl⟩
    refine ⟨finalPureLeftBasis A H (Sum.inl (Sum.inr index)), ?_, ?_⟩
    · exact Submodule.subset_span ⟨Sum.inr index, rfl⟩
    · rw [finalPureLeftBasis_inl_inr A H index]
      exact residualSection_rightInverse A
        (linearMapRangeFinBasis (residualProjection A H) index :
          ResidualPureLeft A (hPairDis := hPairDis))
  have hrange :
      LinearMap.range (residualProjection A H) ≤ Submodule.map R.mkQ G := by
    have hspan :
        Submodule.span F2
            (Set.range (fun index : AbsorbedGammaIndex H =>
              (linearMapRangeFinBasis (residualProjection A H) index :
                ResidualPureLeft A (hPairDis := hPairDis)))) =
          LinearMap.range (residualProjection A H) :=
      submodule_span_subtype_basis_eq _ _
    rw [← hspan]
    exact Submodule.span_le.mpr hgen
  have hmem : R.mkQ (a11PureLeftMap A H c) ∈ Submodule.map R.mkQ G := by
    refine hrange ?_
    exact ⟨c, rfl⟩
  have hcomap : a11PureLeftMap A H c ∈ Submodule.comap R.mkQ (Submodule.map R.mkQ G) :=
    hmem
  rwa [Submodule.comap_map_eq_self (by rw [Submodule.ker_mkQ]; exact hle)] at hcomap

/-- **The `GammaBar` readout on the post-Lemma-A.2 fourth-row kernel**: the
`finalPureLeftBasis` coordinate, at the index `gammaBar`, of the pure-left readout of a kernel
vector.  This is the final-basis analogue of `Basis26.Source.fourthSourceGammaBarReadout`. -/
def finalGammaBarKernelReadout
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2] F2 :=
  (Finsupp.lapply
      (Sum.inr gammaBar :
        FinalGammaIndex A (hPairDis := hPairDis) H ⊕
          FinalGammaBarIndex A (hPairDis := hPairDis) H)).comp
    (((finalPureLeftBasis A H).repr.toLinearMap).comp
      (FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel A hPairDis))

theorem finalGammaBarKernelReadout_apply
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    finalGammaBarKernelReadout A H gammaBar x =
      (finalPureLeftBasis A H).repr
        (FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel A hPairDis x)
        (Sum.inr gammaBar) :=
  rfl

/-- The readout vanishes on any kernel vector whose pure-left image lies in the
final `Gamma` span. -/
theorem finalGammaBarKernelReadout_eq_zero_of_pureLeft_mem_finalGammaSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (hx :
      FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel A hPairDis x ∈
        finalGammaSpan A H) :
    finalGammaBarKernelReadout A H gammaBar x = 0 := by
  rw [finalGammaBarKernelReadout_apply]
  exact finalPureLeftBasis_repr_gammaBar_eq_zero_of_mem_finalGammaSpan A H _ hx gammaBar

/-- **A₁₂/A₁₃ summand.**  The readout kills the whole post-`p,q` residual. -/
theorem finalGammaBarKernelReadout_fourthAfterPQ_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (x : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :
    finalGammaBarKernelReadout A H gammaBar
        (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) = 0 := by
  rw [finalGammaBarKernelReadout_apply,
    FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel_coe_fourthAfterPQ]
  exact finalPureLeftBasis_repr_gammaBar_pureLeftProjOnFourthAfterPQ_eq_zero A H x gammaBar

/-- **A₁₁ summand.**  The readout kills every combination of the A₁₁ row
lifts. -/
theorem finalGammaBarKernelReadout_a11LiftMap_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (c : A11Coordinates H) :
    finalGammaBarKernelReadout A H gammaBar (a11LiftMap A H c) = 0 := by
  refine finalGammaBarKernelReadout_eq_zero_of_pureLeft_mem_finalGammaSpan
    A H gammaBar _ ?_
  have hpure :
      FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel A hPairDis
          (a11LiftMap A H c) =
        a11PureLeftMap A H c := rfl
  rw [hpure]
  exact a11PureLeftMap_mem_finalGammaSpan A H c

/-- **The readout is a function of the core `(p,q)` coordinates alone.**  Two
post-Lemma-A.2 kernel vectors with the same mixed `p,q` readout have the same final
`GammaBar` readout. -/
theorem finalGammaBarKernelReadout_eq_of_corePQProj_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (x y : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (h :
      FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis x =
        FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis y) :
    finalGammaBarKernelReadout A H gammaBar x =
      finalGammaBarKernelReadout A H gammaBar y := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  have hmem : x - y ∈ FinePartition.FourthRowRank.fourthAfterPQ A hPairDis := by
    have : FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis (x - y) = 0 := by
      rw [map_sub, h, sub_self]
    exact this
  have hzero :
      finalGammaBarKernelReadout A H gammaBar
        ((⟨x - y, hmem⟩ : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :
          NormalForm.BlockCount.fourthA2Kernel A hPairDis) = 0 :=
    finalGammaBarKernelReadout_fourthAfterPQ_eq_zero A H gammaBar ⟨x - y, hmem⟩
  have hsub : finalGammaBarKernelReadout A H gammaBar (x - y) = 0 := hzero
  rw [map_sub] at hsub
  exact sub_eq_zero.mp hsub

/-- **The final `GammaBar` readout factors through the core `(p,q)`
projection.**  Together with `finalGammaBarKernelReadout_a11LiftMap_eq_zero`
this shows that the `GammaBar` coordinates of `M₄` in equation (30) depend only on the
A₈/A₉/A₁₀ lift normalization of §5.4. -/
theorem finalGammaBarKernelReadout_factorsThrough_corePQProj
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    ∃ g :
        (NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A) →ₗ[F2] F2,
      finalGammaBarKernelReadout A H gammaBar =
        g.comp (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis) := by
  classical
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  set f := FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis with hf
  have hker : LinearMap.ker f ≤ LinearMap.ker (finalGammaBarKernelReadout A H gammaBar) := by
    intro x hx
    have hmem : x ∈ FinePartition.FourthRowRank.fourthAfterPQ A hPairDis := hx
    exact finalGammaBarKernelReadout_fourthAfterPQ_eq_zero A H gammaBar ⟨x, hmem⟩
  let lifted :
      (NormalForm.BlockCount.fourthA2Kernel A hPairDis ⧸ LinearMap.ker f) →ₗ[F2] F2 :=
    (LinearMap.ker f).liftQ (finalGammaBarKernelReadout A H gammaBar) hker
  let onRange : LinearMap.range f →ₗ[F2] F2 :=
    lifted.comp (f.quotKerEquivRange.symm.toLinearMap)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend onRange
  refine ⟨g, ?_⟩
  ext x
  have hstep : g ((LinearMap.range f).subtype (f.rangeRestrict x)) =
      onRange (f.rangeRestrict x) := by
    exact congrArg (fun (t : LinearMap.range f →ₗ[F2] F2) => t (f.rangeRestrict x)) hg
  have hquot :
      f.quotKerEquivRange.symm (f.rangeRestrict x) =
        (LinearMap.ker f).mkQ x := by
    apply f.quotKerEquivRange.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  calc
    finalGammaBarKernelReadout A H gammaBar x
        = lifted ((LinearMap.ker f).mkQ x) := rfl
    _ = lifted (f.quotKerEquivRange.symm (f.rangeRestrict x)) := by rw [hquot]
    _ = onRange (f.rangeRestrict x) := rfl
    _ = g ((LinearMap.range f).subtype (f.rangeRestrict x)) := hstep.symm
    _ = g.comp f x := rfl

/-- **Re-choosing the A₈/A₉/A₁₀ row lifts cannot change their final `GammaBar`
readout**: two lifts with the same core `(p,q)` image have the same readout.

Two lifts of the same Lemma A.3 core row differ by an element of
`FinePartition.FourthRowRank.fourthAfterPQ`, whose pure-left image is
`A11.ResidualGraph.InitialGammaRange`, and those directions have no
final `GammaBar` coordinate.  So the final `GammaBar` readout of a lift
is an invariant of its core `(p,q)` row, and the §5.4 normalization "`A₁₀` has no `u`"
cannot be obtained by choosing the lifts `FinePartition.CorePQLift.fineCorePQLift`
differently, as `FinePartition.A11.ResidualGraph` does for A₁₁.

This matches the paper: in §5.5 Step 1, `u` is removed from
`A₈`/`A₁₀` by the ambient absorption "`u`-variables can be absorbed into the
pivot `p`-variables", i.e. by a change of the ambient variable basis
`p_i ↦ p_i + σ(u)` (`FinePartition.Step1.step1AmbientShear`), not by a row operation inside
`rowspan(M₄)`.  Step 3 for A₁₁, by contrast, is a row operation inside `rowspan(M₄)`, adding
`A₁₂` vectors, and is what `A11.ResidualGraph` formalizes. -/
theorem finalGammaBarKernelReadout_lift_eq_of_corePQProj_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (j : FinePartition.CorePQLift.FineCorePQIndex H)
    (lift : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (hlift :
      FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis lift =
        H.wBasis j) :
    finalGammaBarKernelReadout A H gammaBar lift =
      finalGammaBarKernelReadout A H gammaBar
        (FinePartition.CorePQLift.fineCorePQLift A H j) := by
  refine finalGammaBarKernelReadout_eq_of_corePQProj_eq A H gammaBar _ _ ?_
  rw [hlift, FinePartition.CorePQLift.corePQProjOnFineCorePQLift]

end FinePartition.A11.FinalPureLeftBasis

end Grassmann.Pseudorandom
