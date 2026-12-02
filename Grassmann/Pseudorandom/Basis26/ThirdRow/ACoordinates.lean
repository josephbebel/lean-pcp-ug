import Grassmann.Pseudorandom.Basis26.SecondRowZ.Transport
import Grassmann.Pseudorandom.Basis26.ThirdRow.Routing
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# Third-row `a` coordinates in basis (26)

The vectors `a₁, a₂, a₃, a₄` of the Lemma A.2 decomposition in Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), that is the
`a` pivots of the families `A₁ … A₄`, become, in the Lemma A.2 coordinates, exactly their clean
coordinates `A1 = a_{Σ₁}, …, A4 = a_{Σ₄}` (the `a` copies of the live index, with the `σ(·)`
shifts cleared) (`FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_apply_aFamily_left`
and `…_apply_a4`). Only the fourth row of the seven-block family, `a₄ + σ₄`, carries the
triangular `sigma4` term. Since every Step-1 shear fixes the `a` axis, the first three blocks
reach exactly the corresponding live coordinates of the equation-(26) `K₃` map
(`Basis26.Source.cleanAAtomCoordinates`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The form-(18) `a` coordinate as an index of the full variable index. -/
def Basis26.FullAIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (a : NormalForm.BlockCount.AIndex U) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inl a

/-- The linear embedding of `a` coefficient vectors into the form-(18) ambient, along
`Basis26.FullAIndex`. -/
def Basis26.fullAAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    (NormalForm.BlockCount.AIndex U →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (Basis26.FullAIndex A U)

section Step1ZAxis

namespace FinePartition.Step1

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (S : FinePartition.SevenBlockData A hPairDis)
  (H : Basis26.FinePartition A hPairDis)

/-- The `a` axis has no retained `Z` coordinate. -/
theorem threeWayZ_a2Projection_fullAAxisMap
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    threeWayZ (R := F2)
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Basis26.fullAAxisMap A U a))) = 0 := by
  classical
  ext k
  change (Finsupp.mapDomain (Basis26.FullAIndex A U) a)
      (Sum.inr (Sum.inr (Sum.inr k))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨aIndex, haIndex⟩
  simp [Basis26.FullAIndex] at haIndex

/-- The Step-1 `z`-pivot shear fixes the `a` axis. -/
theorem step1ZAmbientShear_apply_aAxis
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        (Basis26.fullAAxisMap A U a) =
      Basis26.fullAAxisMap A U a :=
  step1ZAmbientShear_eq_self_of_threeWayZ_eq_zero S H _
    (threeWayZ_a2Projection_fullAAxisMap a)

/-- The `a` axis has no core-`p` coordinate. -/
theorem corePProj_fullAAxisMap
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    NormalForm.BlockCount.corePProj A U (Basis26.fullAAxisMap A U a) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  change (Finsupp.mapDomain (Basis26.FullAIndex A U) a)
      (Sum.inr (Sum.inl
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A s))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨aIndex, haIndex⟩
  simp [Basis26.FullAIndex] at haIndex

/-- The Step-1 `p`-pivot shear fixes the `a` axis. -/
theorem step1AmbientShear_apply_aAxis
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    step1AmbientShear A H (Basis26.fullAAxisMap A U a) =
      Basis26.fullAAxisMap A U a :=
  step1AmbientShear_eq_self_of_corePProj_eq_zero A H _
    (corePProj_fullAAxisMap (U := U) a)

end FinePartition.Step1

end Step1ZAxis

/-- The `A₁₁` shear fixes the `a` axis, because the `a` axis has no pure-left coordinate. -/
theorem Basis26.ambientShear_apply_aAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H
        (Basis26.fullAAxisMap A U a) =
      Basis26.fullAAxisMap A U a := by
  apply FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_of_pureLeftProj_eq_zero
  ext u
  change
    (Finsupp.mapDomain (Basis26.FullAIndex A U) a)
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨aIndex, haIndex⟩
  simp [Basis26.FullAIndex,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at haIndex

/-- The Step-1 `Y`-pivot shear fixes the `a` axis, because the `a` axis has zero `Y`
coordinate. -/
theorem FinePartition.Step1.step1YAmbientShear_apply_aAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H)
        (Basis26.fullAAxisMap A U a) =
      Basis26.fullAAxisMap A U a := by
  apply FinePartition.Step1.step1YAmbientShear_eq_self_of_threeWayY_eq_zero S H
  ext y
  change
    (Finsupp.mapDomain (Basis26.FullAIndex A U) a)
        (Sum.inr (Sum.inr (Sum.inl y))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨aIndex, haIndex⟩
  simp [Basis26.FullAIndex] at haIndex

/-- The four-block reassociation sends an A singleton to the A component and
sets the core, Y, and Z components to zero. -/
theorem Basis26.reassociateCoreThreeWayFinsuppEquiv_single_a
    {alpha beta gamma delta : Type*} (j : alpha) (c : F2) :
    (Basis26.reassociateCoreThreeWayFinsuppEquiv
        (β := beta) (γ := gamma) (δ := delta))
        (Finsupp.single (Sum.inl j) c) =
      (0, ((Finsupp.single j c, 0), 0)) := by
  apply Prod.ext
  · ext k
    simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
  · apply Prod.ext
    · apply Prod.ext
      · ext k
        simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
      · ext k
        simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
    · ext k
      simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]

/-- Reassociating the form-(18) ambient sends the `a` axis to the `A` component of the Lemma A.2
coordinate triple. -/
theorem Basis26.fullVariableCoreThreeWayEquiv_apply_aAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Basis26.fullAAxisMap A U a) =
      (0, ((a, 0), 0)) := by
  induction a using Finsupp.induction with
  | zero =>
      rw [map_zero, map_zero]
      rfl
  | single_add j c a hj hc ih =>
      rw [map_add, map_add, ih]
      rw [show Basis26.fullAAxisMap A U (Finsupp.single j c) =
          Finsupp.single (Basis26.FullAIndex A U j) c by
        simp [Basis26.fullAAxisMap]]
      change
        Basis26.reassociateCoreThreeWayFinsuppEquiv
            (Finsupp.single (Sum.inl j) c) +
          (0, ((a, 0), 0)) = _
      rw [Basis26.reassociateCoreThreeWayFinsuppEquiv_single_a]
      rfl

/-- The clean Lemma A.2 coordinate (`A1`, `A2`, `A3` or `A4`) of each vector of the four `a`
blocks. -/
def FinePartition.SevenBlockData.a2ACleanIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    ((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4)) →
      CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6
  | Sum.inl (Sum.inl (Sum.inl a1)) => cleanKAYZ_A1Index a1
  | Sum.inl (Sum.inl (Sum.inr a2)) => cleanKAYZ_A2Index a2
  | Sum.inl (Sum.inr a3) => cleanKAYZ_A3Index a3
  | Sum.inr a4 => cleanKAYZ_A4Index a4

/-- The Lemma A.2 coordinate change sends each vector of the first three `a` blocks to its clean
coordinate. -/
theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_apply_aFamily_left
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (j : ((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3)) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        ((AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j), 0), 0) =
      Finsupp.single (Sum.inl (S.a2ACleanIndex (Sum.inl j))) 1 := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [S.a2ClearingShear_apply_self A hnormal hUsup]
  rw [LinearEquiv.trans_apply,
    S.threeWayCoordinateEquiv_apply A hnormal hUsup,
    S.aCoordinateBasis_repr_family A hnormal hUsup]
  simp only [map_zero, Finsupp.sumElim_single_zero,
    Finsupp.domLCongr_single]
  rcases j with (a1 | a2) | a3 <;> rfl

/-- The Lemma A.2 coordinate change sends the fourth-block vector `a₄ j` to its clean `A4`
coordinate, with no `y` part. The `σ(y_{Φ₁,Φ₅})` term sits in the fourth row `a₄ + σ₄` of the
seven-block family instead (`FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_block4`).
This is why the third Fourier factor `λ̂₃(W, Y, Z, B, S, D, X)` of equation (29) has no `σ(·)`
term and why the equation-(26) block `M3Block = {a, p, q, u, w}` is preserved by the Lemma A.2
coordinate change. -/
theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_apply_a4
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis) (j : Fin S.n4) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup ((S.a4 j, 0), 0) =
      Finsupp.single (Sum.inl (cleanKAYZ_A4Index j)) 1 :=
  S.a2DisplayedCoordinateEquiv_pureA4 A hnormal hUsup j

/-- A vector of one of the first three `a` blocks of Lemma A.2 is sent by the full
basis-(26) coordinate change to exactly its live `K₃` coordinate. -/
theorem Basis26.Source.cleanAAtomCoordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (j : ((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
      Fin source.sharedA2.n3)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              (Basis26.fullAAxisMap A U
                (AppendixA2.aFamily source.sharedA2.a1 source.sharedA2.a2
                  source.sharedA2.a3 source.sharedA2.a4 (Sum.inl j)))))) =
      Finsupp.single
        (Sum.inr (Sum.inl (source.sharedA2.a2ACleanIndex (Sum.inl j)))) 1 := by
  let S := source.sharedA2
  let H := source.finePartition
  have hdisplayed :
      S.fullA2DisplayedCoordinateEquiv A hnormal hUsup
          (Basis26.fullAAxisMap A U
            (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j))) =
        Finsupp.single (Sum.inr (Sum.inl (S.a2ACleanIndex (Sum.inl j)))) 1 := by
    rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv,
      LinearEquiv.trans_apply,
      Basis26.fullVariableCoreThreeWayEquiv_apply_aAxis]
    rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      S.a2DisplayedCoordinateEquiv_apply_aFamily_left A hnormal hUsup]
    exact Basis26.sumFinsuppEquiv_symm_single_right _ _
  have ha2 :
      S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
          (Basis26.fullAAxisMap A U
            (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j))) =
        Finsupp.single (Sum.inr (Sum.inl (S.a2ACleanIndex (Sum.inl j)))) 1 := by
    rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
      LinearEquiv.trans_apply, hdisplayed,
      LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_right,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, map_zero,
      LinearEquiv.refl_apply, Basis26.sumFinsuppEquiv_symm_single_right]
  have hclean := S.fullA7SimultaneousCoordinateEquiv_clean H
    (Finsupp.single (S.a2ACleanIndex (Sum.inl j)) 1)
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hclean
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (S.fullA7SimultaneousCoordinateEquiv H
            (S.fullBasis26CoordinateEquiv A hnormal hUsup H
              (Basis26.fullAAxisMap A U
                (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j)))))) = _
  have hstep :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)
          (Basis26.fullAAxisMap A U
            (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j))) =
        Basis26.fullAAxisMap A U
          (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j)) := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_correction_eq_zero
    have hY :
        threeWayY (R := F2)
            (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
              (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
                (Basis26.fullAAxisMap A U
                  (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j))))) = 0 := by
      ext y
      change (Finsupp.mapDomain (Basis26.FullAIndex A U)
          (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j)))
            (Sum.inr (Sum.inr (Sum.inl y))) = 0
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨aIndex, haIndex⟩
      simp [Basis26.FullAIndex] at haIndex
    simp [FinePartition.Step1.step1YSupportedCorrection, hY]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_aAxis H _,
    LinearEquiv.trans_apply, hstep, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_aAxis S H _,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_aAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply, ha2, hclean]
  rw [Finsupp.mapDomain_single,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  rfl

end Grassmann.Pseudorandom
