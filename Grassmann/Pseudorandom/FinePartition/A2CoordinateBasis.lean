import Grassmann.Pseudorandom.FinePartition.SevenBlockData

/-!
# Lemma A.2 coordinate bases

Lemma A.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), decomposes `W ⊆ A ⊕ Y ⊕ Z` into the seven blocks A₁, …, A₇ of basis
(19) (§5.3); "A2" in Lean names refers to that lemma. Its matched families are linear bases, not
merely equinumerous index partitions. This file turns the `a`, `y` and `z` pivot families of the
seven blocks (the `a_{Σ₁…Σ₄}`, `y_{Φ₁,Φ₂,Φ₅,Φ₆}` and `z_{Ψ₁,Ψ₃,Ψ₅,Ψ₇}` vectors) into bases of the
full `a`, `y` and `z` coordinate spaces and records their single-coordinate readout. These bases
are the first factor of the coordinate change from form (18) to basis (26) (§§5.5, 7). The file
also defines the Step-1 ambient map `a2ClearingShear`, which is the identity, and a stronger
shear `a2ClearingShearStrong` that is not used for basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v

/-- The basis whose vectors are a given linearly independent family spanning the whole space. -/
noncomputable def basisOfLinearIndependentSpanTop
    {K : Type u} {V : Type v} {ι : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (f : ι → V) (hf : LinearIndependent K f)
    (hspan : Submodule.span K (Set.range f) = ⊤) :
    Module.Basis ι K V :=
  (linearIndependentSpanBasis f hf).map
    (LinearEquiv.ofTop (Submodule.span K (Set.range f)) hspan)

@[simp] theorem basisOfLinearIndependentSpanTop_apply
    {K : Type u} {V : Type v} {ι : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (f : ι → V) (hf : LinearIndependent K f)
    (hspan : Submodule.span K (Set.range f) = ⊤) (i : ι) :
    basisOfLinearIndependentSpanTop f hf hspan i = f i := by
  rw [basisOfLinearIndependentSpanTop, Module.Basis.map_apply]
  exact linearIndependentSpanBasis_coe_apply f hf i

@[simp] theorem basisOfLinearIndependentSpanTop_repr_apply
    {K : Type u} {V : Type v} {ι : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (f : ι → V) (hf : LinearIndependent K f)
    (hspan : Submodule.span K (Set.range f) = ⊤) (i : ι) :
    (basisOfLinearIndependentSpanTop f hf hspan).repr (f i) =
      Finsupp.single i 1 := by
  rw [← basisOfLinearIndependentSpanTop_apply f hf hspan i]
  exact (basisOfLinearIndependentSpanTop f hf hspan).repr_self i

/-- The `a` vectors of the Lemma A.2 blocks A₁, …, A₄ (`AppendixA2.aFamily`) span the whole `a`
coordinate space. -/
theorem FinePartition.SevenBlockData.aFamily_span_eq_top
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    Submodule.span F2
        (Set.range (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4)) = ⊤ := by
  have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayA
    (R := F2) S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4
      S.y5 S.z5 S.y6 S.z7
  rw [S.hspan] at hmap
  rw [hmap.symm]
  exact
    NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayAImage_eq_top
      A hnormal hPairDis hUsup

/-- The basis of the full `a` coefficient space formed by the Lemma A.2 `a` vectors. -/
noncomputable def FinePartition.SevenBlockData.aCoordinateBasis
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    Module.Basis ((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4)) F2
      (NormalForm.BlockCount.AIndex U →₀ F2) :=
  basisOfLinearIndependentSpanTop
    (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4) S.hA
    (S.aFamily_span_eq_top A hnormal hUsup)

@[simp] theorem FinePartition.SevenBlockData.aCoordinateBasis_repr_family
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
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4)) :
    (S.aCoordinateBasis A hnormal hUsup).repr
        (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j) =
      Finsupp.single j 1 := by
  exact basisOfLinearIndependentSpanTop_repr_apply _ _ _ j

/-- The `y` vectors of the Lemma A.2 blocks (`AppendixA2.yFamily`) span the whole `y` coordinate
space. -/
theorem FinePartition.SevenBlockData.yFamily_span_eq_top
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    Submodule.span F2
        (Set.range (AppendixA2.yFamily S.y1 S.y2 S.y5 S.y6)) = ⊤ := by
  have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayY_of_sigma_mem
    (R := F2) S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4
      S.y5 S.z5 S.y6 S.z7 S.sigma4_mem
  rw [S.hspan] at hmap
  rw [hmap.symm]
  exact
    NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayYImage_eq_top
      A hnormal hPairDis hUsup

/-- The basis of the full `y` coefficient space formed by the Lemma A.2 `y` vectors. -/
noncomputable def FinePartition.SevenBlockData.yCoordinateBasis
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    Module.Basis ((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) F2
      (NormalForm.BlockCount.YIndex A →₀ F2) :=
  basisOfLinearIndependentSpanTop
    (AppendixA2.yFamily S.y1 S.y2 S.y5 S.y6) S.hY
    (S.yFamily_span_eq_top A hnormal hUsup)

@[simp] theorem FinePartition.SevenBlockData.yCoordinateBasis_repr_family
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
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) :
    (S.yCoordinateBasis A hnormal hUsup).repr
        (AppendixA2.yFamily S.y1 S.y2 S.y5 S.y6 j) =
      Finsupp.single j 1 := by
  exact basisOfLinearIndependentSpanTop_repr_apply _ _ _ j

/-- The `z` vectors of the Lemma A.2 blocks (`AppendixA2.zFamily`) span the whole `z` coordinate
space. -/
theorem FinePartition.SevenBlockData.zFamily_span_eq_top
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    Submodule.span F2
        (Set.range (AppendixA2.zFamily S.z1 S.z3 S.z5 S.z7)) = ⊤ := by
  have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayZ
    (R := F2) S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4
      S.y5 S.z5 S.y6 S.z7
  rw [S.hspan] at hmap
  rw [hmap.symm]
  exact
    NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayZImage_eq_top
      A hnormal hPairDis hUsup

/-- The basis of the full `z` coefficient space formed by the Lemma A.2 `z` vectors. -/
noncomputable def FinePartition.SevenBlockData.zCoordinateBasis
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    Module.Basis ((((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7)) F2
      (NormalForm.BlockCount.ZIndex A →₀ F2) :=
  basisOfLinearIndependentSpanTop
    (AppendixA2.zFamily S.z1 S.z3 S.z5 S.z7) S.hZ
    (S.zFamily_span_eq_top A hnormal hUsup)

@[simp] theorem FinePartition.SevenBlockData.zCoordinateBasis_repr_family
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
    (j : (((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7)) :
    (S.zCoordinateBasis A hnormal hUsup).repr
        (AppendixA2.zFamily S.z1 S.z3 S.z5 S.z7 j) =
      Finsupp.single j 1 := by
  exact basisOfLinearIndependentSpanTop_repr_apply _ _ _ j

/-- The Lemma A.2 change of coordinates on the complete three-way coefficient
space.  It applies the three family bases simultaneously and combines their
Finsupp coordinates on the sum of the `a`, `y`, and `z` block indices. -/
noncomputable def FinePartition.SevenBlockData.threeWayCoordinateEquiv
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    ThreeWayProduct
        (NormalForm.BlockCount.AIndex U →₀ F2)
        (NormalForm.BlockCount.YIndex A →₀ F2)
        (NormalForm.BlockCount.ZIndex A →₀ F2) ≃ₗ[F2]
      ((((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4) ⊕
          (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) ⊕
        (((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7)) →₀ F2) := by
  let aRepr := (S.aCoordinateBasis A hnormal hUsup).repr
  let yRepr := (S.yCoordinateBasis A hnormal hUsup).repr
  let zRepr := (S.zCoordinateBasis A hnormal hUsup).repr
  let combineAY :
      (((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4) →₀ F2) ×
          ((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6) →₀ F2)) ≃ₗ[F2]
        (((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4) ⊕
          (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  let combineAYZ :
      ((((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4) →₀ F2) ×
          ((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6) →₀ F2)) ×
        ((((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7) →₀ F2)) ≃ₗ[F2]
        ((((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4) ⊕
            (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) ⊕
          (((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7)) →₀ F2) :=
    (combineAY.prodCongr (LinearEquiv.refl F2 _)).trans
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  exact ((aRepr.prodCongr yRepr).prodCongr zRepr).trans combineAYZ

@[simp] theorem FinePartition.SevenBlockData.threeWayCoordinateEquiv_apply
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
    (a : NormalForm.BlockCount.AIndex U →₀ F2)
    (y : NormalForm.BlockCount.YIndex A →₀ F2)
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    S.threeWayCoordinateEquiv A hnormal hUsup ((a, y), z) =
      (((S.aCoordinateBasis A hnormal hUsup).repr a).sumElim
          ((S.yCoordinateBasis A hnormal hUsup).repr y)).sumElim
        ((S.zCoordinateBasis A hnormal hUsup).repr z) := by
  rfl

/-- Reassociate the three basis-index groups and apply the matched `a`/`y`/`z` block permutation,
leaving the A₇ index `z7` (`z_{Ψ₇}`) as the input to the Step 2 change of basis. -/
def FinePartition.SevenBlockData.threeWayIndexEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    (((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4) ⊕
        (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) ⊕
      (((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7)) ≃
      (CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) :=
  (Equiv.sumAssoc _ _ _).symm |>.trans
    (Equiv.sumCongr
      (cleanKAYZMatchedSourceToCopiesEquiv
        S.n1 S.n2 S.n3 S.n4 S.n5 S.n6)
      (Equiv.refl (Fin S.n7)))

/-- The Lemma A.2 triangular noise assignment: it vanishes on the `a`-basis blocks of A₁, A₂, A₃
and sends the block of A₄ to the displayed `sigma4` vector. -/
def FinePartition.SevenBlockData.a4NoiseFamily
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    ((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4)) →
      (NormalForm.BlockCount.YIndex A →₀ F2) :=
  Sum.elim (fun _ => 0) S.sigma4

/-- The linear `a`-to-`y` noise map of A₄, defined on the Lemma A.2 `a` basis by
`a4NoiseFamily`. -/
noncomputable def FinePartition.SevenBlockData.a4NoiseLinearMap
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    (NormalForm.BlockCount.AIndex U →₀ F2) →ₗ[F2]
      (NormalForm.BlockCount.YIndex A →₀ F2) :=
  (Finsupp.linearCombination F2 S.a4NoiseFamily).comp
    ((S.aCoordinateBasis A hnormal hUsup).repr :
      (NormalForm.BlockCount.AIndex U →₀ F2) →ₗ[F2]
        ((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4) →₀ F2))

@[simp] theorem FinePartition.SevenBlockData.a4NoiseLinearMap_family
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
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4)) :
    S.a4NoiseLinearMap A hnormal hUsup
        (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j) =
      S.a4NoiseFamily j := by
  rw [FinePartition.SevenBlockData.a4NoiseLinearMap,
    LinearMap.comp_apply]
  change
    (Finsupp.linearCombination F2 S.a4NoiseFamily)
        ((S.aCoordinateBasis A hnormal hUsup).repr
          (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j)) =
      S.a4NoiseFamily j
  rw [S.aCoordinateBasis_repr_family A hnormal hUsup,
    Finsupp.linearCombination_single]
  simp

@[simp] theorem FinePartition.SevenBlockData.a4NoiseLinearMap_left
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
    S.a4NoiseLinearMap A hnormal hUsup
        (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inl j)) = 0 := by
  rw [S.a4NoiseLinearMap_family A hnormal hUsup]
  rfl

@[simp] theorem FinePartition.SevenBlockData.a4NoiseLinearMap_right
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
    S.a4NoiseLinearMap A hnormal hUsup
        (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inr j)) =
      S.sigma4 j := by
  rw [S.a4NoiseLinearMap_family A hnormal hUsup]
  rfl

/-- A stronger Lemma A.2 triangular coordinate shear, not used for basis (26): it clears `sigma4`
from the fourth displayed row and fixes the independent `z` coordinate.

TR18-006 §5.5 Step 1 absorbs `(v, p, u)` into the `y` pivots, `(v, q, w)` into the `z` pivots,
`u` into the `p` pivots and `w` into the `q` pivots, and nothing into the `a` pivots; in
eq. (19) and in both restatements of eq. (20) the fourth block keeps its tail,
`A₄ = {a_i + σ(v,p,u,q,w) + σ(y_{Φ₁,Φ₅}) | i ∈ Σ₄}`.  Absorbing that tail
moves `a` mass into the `y` family, which breaks the eq.-(26) `M₃` block
`{a, p, q, u, w}`; see `Grassmann.Pseudorandom.FinePartition.A2BlockSupport`.  The Step-1
map of the paper is `a2ClearingShear` below, the identity. -/
noncomputable def FinePartition.SevenBlockData.a2ClearingShearStrong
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    ThreeWayProduct
        (NormalForm.BlockCount.AIndex U →₀ F2)
        (NormalForm.BlockCount.YIndex A →₀ F2)
        (NormalForm.BlockCount.ZIndex A →₀ F2) ≃ₗ[F2]
      ThreeWayProduct
        (NormalForm.BlockCount.AIndex U →₀ F2)
        (NormalForm.BlockCount.YIndex A →₀ F2)
        (NormalForm.BlockCount.ZIndex A →₀ F2) :=
  (FinePartition.GraphSplits.pivotAbsorbShear
      (S.a4NoiseLinearMap A hnormal hUsup)).prodCongr
    (LinearEquiv.refl F2 _)

@[simp] theorem FinePartition.SevenBlockData.a2ClearingShearStrong_family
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
    (j : AppendixA2.SevenBlockIndex
      (Fin S.n1) (Fin S.n2) (Fin S.n3) (Fin S.n4)
      (Fin S.n5) (Fin S.n6) (Fin S.n7)) :
    S.a2ClearingShearStrong A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 j) =
      AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
        S.a4 (fun _ => 0) S.y5 S.z5 S.y6 S.z7 j := by
  have h1 (k : Fin S.n1) :
      S.a4NoiseLinearMap A hnormal hUsup (S.a1 k) = 0 := by
    change
      S.a4NoiseLinearMap A hnormal hUsup
          (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4
            (Sum.inl (Sum.inl (Sum.inl k)))) = 0
    exact S.a4NoiseLinearMap_left A hnormal hUsup _
  have h2 (k : Fin S.n2) :
      S.a4NoiseLinearMap A hnormal hUsup (S.a2 k) = 0 := by
    change
      S.a4NoiseLinearMap A hnormal hUsup
          (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4
            (Sum.inl (Sum.inl (Sum.inr k)))) = 0
    exact S.a4NoiseLinearMap_left A hnormal hUsup _
  have h3 (k : Fin S.n3) :
      S.a4NoiseLinearMap A hnormal hUsup (S.a3 k) = 0 := by
    change
      S.a4NoiseLinearMap A hnormal hUsup
          (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4
            (Sum.inl (Sum.inr k))) = 0
    exact S.a4NoiseLinearMap_left A hnormal hUsup _
  have h4 (k : Fin S.n4) :
      S.a4NoiseLinearMap A hnormal hUsup (S.a4 k) = S.sigma4 k := by
    change
      S.a4NoiseLinearMap A hnormal hUsup
          (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inr k)) =
        S.sigma4 k
    exact S.a4NoiseLinearMap_right A hnormal hUsup k
  rcases j with (((j | j) | j) | j) | ((j | j) | j) <;>
    simp [FinePartition.SevenBlockData.a2ClearingShearStrong,
      AppendixA2.sevenBlockFamily, AppendixA2.leftFamily,
      AppendixA2.tailFamily, h1, h2, h3, h4]

set_option linter.unusedVariables false in
/--
The Lemma A.2 ambient step of TR18-006 §5.5 Step 1, which is the identity.

Step 1 lists exactly what may be absorbed into which pivot: `(v, p, u)` into
the `y` pivots, `(v, q, w)` into the `z` pivots, `u` into the `p` pivots and
`w` into the `q` pivots.  Nothing is absorbed into the `a` pivots: in
eq. (19), in Step 1's simplified forms, and in eq. (20) after Step 2 the fourth
block always reads

```text
A₄ = { a_i + σ(v, p, u, q, w) + σ(y_{Φ₁, Φ₅}) | i ∈ Σ₄ }.
```

So this step performs no ambient operation that crosses form-(18)
variable families, and the ambient map of Step 1 is the identity.  It is written
in the `id + N` shape of `a2ClearingShearStrong` (with `N = 0`), so statements about
it have the same form as those about the absorbing shear.

`Grassmann.Pseudorandom.FinePartition.A2BlockSupport` shows that the absorbing shear
`a2ClearingShearStrong` breaks the eq.-(26) `M₃` block. -/
noncomputable def FinePartition.SevenBlockData.a2ClearingShear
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    ThreeWayProduct
        (NormalForm.BlockCount.AIndex U →₀ F2)
        (NormalForm.BlockCount.YIndex A →₀ F2)
        (NormalForm.BlockCount.ZIndex A →₀ F2) ≃ₗ[F2]
      ThreeWayProduct
        (NormalForm.BlockCount.AIndex U →₀ F2)
        (NormalForm.BlockCount.YIndex A →₀ F2)
        (NormalForm.BlockCount.ZIndex A →₀ F2) :=
  (FinePartition.GraphSplits.pivotAbsorbShear
      (0 : (NormalForm.BlockCount.AIndex U →₀ F2) →ₗ[F2]
        (NormalForm.BlockCount.YIndex A →₀ F2))).prodCongr
    (LinearEquiv.refl F2 _)

/-- The Lemma A.2 ambient step of Step 1 is the identity. -/
@[simp] theorem FinePartition.SevenBlockData.a2ClearingShear_apply_self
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
    (x : ThreeWayProduct
        (NormalForm.BlockCount.AIndex U →₀ F2)
        (NormalForm.BlockCount.YIndex A →₀ F2)
        (NormalForm.BlockCount.ZIndex A →₀ F2)) :
    S.a2ClearingShear A hnormal hUsup x = x := by
  obtain ⟨⟨α, β⟩, γ⟩ := x
  rw [FinePartition.SevenBlockData.a2ClearingShear]
  simp

/-- **The Lemma A.2 family law away from `Σ₄`.**  At each of the six
blocks other than A₄ the `sigma4` argument of `sevenBlockFamily` is unused,
so the Step-1 ambient map still takes the displayed family to its `sigma4`-free
form.  At the `Σ₄` block the tail is retained; see
`a2DisplayedCoordinateEquiv_block4` for its display in the paper's form. -/
theorem FinePartition.SevenBlockData.a2ClearingShear_family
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
    (j : AppendixA2.SevenBlockIndex
      (Fin S.n1) (Fin S.n2) (Fin S.n3) (Fin S.n4)
      (Fin S.n5) (Fin S.n6) (Fin S.n7))
    (hj : ∀ k : Fin S.n4, j ≠ Sum.inl (Sum.inr k)) :
    S.a2ClearingShear A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 j) =
      AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
        S.a4 (fun _ => 0) S.y5 S.z5 S.y6 S.z7 j := by
  rw [S.a2ClearingShear_apply_self A hnormal hUsup]
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  · rfl
  · rfl
  · rfl
  · exact absurd rfl (hj j)
  · rfl
  · rfl
  · rfl

/-- The Lemma A.2 coordinate equivalence, with the blocks in their displayed order and A₇ not yet
split by Step 2. -/
noncomputable def FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    ThreeWayProduct
        (NormalForm.BlockCount.AIndex U →₀ F2)
        (NormalForm.BlockCount.YIndex A →₀ F2)
        (NormalForm.BlockCount.ZIndex A →₀ F2) ≃ₗ[F2]
      ((CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) →₀ F2) :=
  (S.a2ClearingShear A hnormal hUsup).trans
    ((S.threeWayCoordinateEquiv A hnormal hUsup).trans
      (Finsupp.domLCongr S.threeWayIndexEquiv))

@[simp] theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_block1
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
    (S : FinePartition.SevenBlockData A hPairDis) (j : Fin S.n1) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))) =
      Finsupp.single (Sum.inl (cleanKAYZ_A1Index j)) 1 +
        Finsupp.single (Sum.inl (cleanKAYZ_Y1Index j)) 1 +
          Finsupp.single (Sum.inl (cleanKAYZ_Z1Index j)) 1 := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, S.a2ClearingShear_apply_self A hnormal hUsup]
  have ha :
      (S.aCoordinateBasis A hnormal hUsup).repr (S.a1 j) =
        Finsupp.single (Sum.inl (Sum.inl (Sum.inl j))) 1 := by
    simpa [AppendixA2.aFamily] using
      S.aCoordinateBasis_repr_family A hnormal hUsup
        (Sum.inl (Sum.inl (Sum.inl j)))
  have hy :
      (S.yCoordinateBasis A hnormal hUsup).repr (S.y1 j) =
        Finsupp.single (Sum.inl (Sum.inl (Sum.inl j))) 1 := by
    simpa [AppendixA2.yFamily] using
      S.yCoordinateBasis_repr_family A hnormal hUsup
        (Sum.inl (Sum.inl (Sum.inl j)))
  have hz :
      (S.zCoordinateBasis A hnormal hUsup).repr (S.z1 j) =
        Finsupp.single (Sum.inl (Sum.inl (Sum.inl j))) 1 := by
    simpa [AppendixA2.zFamily] using
      S.zCoordinateBasis_repr_family A hnormal hUsup
        (Sum.inl (Sum.inl (Sum.inl j)))
  simp [FinePartition.SevenBlockData.threeWayCoordinateEquiv,
    FinePartition.SevenBlockData.threeWayIndexEquiv,
    AppendixA2.sevenBlockFamily, AppendixA2.leftFamily,
    cleanKAYZMatchedSourceToCopiesEquiv, ha, hy, hz]
  ext x
  rcases x with x | x
  · rcases x with (((((((x | x) | x) | (x | x)) | (x | x)) | x) | (x | x)) | x) <;>
      simp [Finsupp.equivMapDomain_apply,
        cleanKAYZ_A1Index, cleanKAYZ_Y1Index, cleanKAYZ_Z1Index]
    all_goals
      by_cases h : j = x
      · subst x
        simp
      · simp [h]
  · simp [Finsupp.equivMapDomain_apply,
      cleanKAYZ_A1Index, cleanKAYZ_Y1Index, cleanKAYZ_Z1Index]

@[simp] theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_block2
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
    (S : FinePartition.SevenBlockData A hPairDis) (j : Fin S.n2) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7
          (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) =
      Finsupp.single (Sum.inl (cleanKAYZ_A2Index j)) 1 +
        Finsupp.single (Sum.inl (cleanKAYZ_Y2Index j)) 1 := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, S.a2ClearingShear_apply_self A hnormal hUsup]
  have ha :
      (S.aCoordinateBasis A hnormal hUsup).repr (S.a2 j) =
        Finsupp.single (Sum.inl (Sum.inl (Sum.inr j))) 1 := by
    simpa [AppendixA2.aFamily] using
      S.aCoordinateBasis_repr_family A hnormal hUsup
        (Sum.inl (Sum.inl (Sum.inr j)))
  have hy :
      (S.yCoordinateBasis A hnormal hUsup).repr (S.y2 j) =
        Finsupp.single (Sum.inl (Sum.inl (Sum.inr j))) 1 := by
    simpa [AppendixA2.yFamily] using
      S.yCoordinateBasis_repr_family A hnormal hUsup
        (Sum.inl (Sum.inl (Sum.inr j)))
  have hcoord :
      S.threeWayCoordinateEquiv A hnormal hUsup ((S.a2 j, S.y2 j), 0) =
        Finsupp.single
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) 1 +
          Finsupp.single
            (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr j))))) 1 := by
    simp [FinePartition.SevenBlockData.threeWayCoordinateEquiv, ha, hy,
      Finsupp.sumElim_eq_add, Finsupp.mapDomain_add]
  rw [LinearEquiv.trans_apply]
  change
    (Finsupp.domLCongr S.threeWayIndexEquiv)
        (S.threeWayCoordinateEquiv A hnormal hUsup ((S.a2 j, S.y2 j), 0)) = _
  rw [hcoord, map_add,
    Finsupp.domLCongr_single, Finsupp.domLCongr_single]
  rfl

section RemainingDisplayedBlocks

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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

@[simp] theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_block3
    (j : Fin S.n3) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7
          (Sum.inl (Sum.inl (Sum.inr j)))) =
      Finsupp.single (Sum.inl (cleanKAYZ_A3Index j)) 1 +
        Finsupp.single (Sum.inl (cleanKAYZ_Z3Index j)) 1 := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, S.a2ClearingShear_apply_self A hnormal hUsup,
    LinearEquiv.trans_apply]
  have ha :
      (S.aCoordinateBasis A hnormal hUsup).repr (S.a3 j) =
        Finsupp.single (Sum.inl (Sum.inr j)) 1 := by
    simpa [AppendixA2.aFamily] using
      S.aCoordinateBasis_repr_family A hnormal hUsup (Sum.inl (Sum.inr j))
  have hz :
      (S.zCoordinateBasis A hnormal hUsup).repr (S.z3 j) =
        Finsupp.single (Sum.inl (Sum.inl (Sum.inr j))) 1 := by
    simpa [AppendixA2.zFamily] using
      S.zCoordinateBasis_repr_family A hnormal hUsup
        (Sum.inl (Sum.inl (Sum.inr j)))
  have hcoord :
      S.threeWayCoordinateEquiv A hnormal hUsup ((S.a3 j, 0), S.z3 j) =
        Finsupp.single (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) 1 +
          Finsupp.single (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))) 1 := by
    rw [S.threeWayCoordinateEquiv_apply A hnormal hUsup, ha, hz]
    simp [Finsupp.sumElim_eq_add]
  change
    (Finsupp.domLCongr S.threeWayIndexEquiv)
        (S.threeWayCoordinateEquiv A hnormal hUsup ((S.a3 j, 0), S.z3 j)) = _
  rw [hcoord, map_add, Finsupp.domLCongr_single, Finsupp.domLCongr_single]
  rfl

/-- **The `a` family is untouched by TR18-006 §5.5 Step 1.**  The pure fourth
`a` atom reads as exactly its clean A₄ coordinate, so no `y` mass is created.
This is what makes the eq.-(26) block `M3Block = {a, p, q, u, w}` survive the
Lemma A.2 coordinate change. -/
@[simp] theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_pureA4
    (j : Fin S.n4) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup ((S.a4 j, 0), 0) =
      Finsupp.single (Sum.inl (cleanKAYZ_A4Index j)) 1 := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, S.a2ClearingShear_apply_self A hnormal hUsup,
    LinearEquiv.trans_apply]
  have ha :
      (S.aCoordinateBasis A hnormal hUsup).repr (S.a4 j) =
        Finsupp.single (Sum.inr j) 1 := by
    simpa [AppendixA2.aFamily] using
      S.aCoordinateBasis_repr_family A hnormal hUsup (Sum.inr j)
  have hcoord :
      S.threeWayCoordinateEquiv A hnormal hUsup ((S.a4 j, 0), 0) =
        Finsupp.single (Sum.inl (Sum.inl (Sum.inr j))) 1 := by
    rw [S.threeWayCoordinateEquiv_apply A hnormal hUsup, ha]
    simp
  change
    (Finsupp.domLCongr S.threeWayIndexEquiv)
        (S.threeWayCoordinateEquiv A hnormal hUsup ((S.a4 j, 0), 0)) = _
  rw [hcoord, Finsupp.domLCongr_single]
  rfl

/--
TR18-006 eq. (19)/(20), the A₄ block, in the paper's form.

The fourth displayed row is `a_i + σ(v, p, u, q, w) + σ(y_{Φ₁, Φ₅})` and the
`σ(y_{Φ₁,Φ₅})` tail is never absorbed into the pivot `a_i`.  So in the Lemma A.2
displayed coordinates the row reads as its clean A₄ coordinate plus the
`y`-coordinates of the Lemma A.2 noise `sigma4`.

(The absorbing `a2ClearingShearStrong` clears this tail, which breaks the
eq.-(26) `M₃` block; see `Grassmann.Pseudorandom.FinePartition.A2BlockSupport`.) -/
@[simp] theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_block4
    (j : Fin S.n4) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 (Sum.inl (Sum.inr j))) =
      Finsupp.single (Sum.inl (cleanKAYZ_A4Index j)) 1 +
        S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, S.sigma4 j), 0) := by
  have hsplit :
      (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 (Sum.inl (Sum.inr j)) :
        ThreeWayProduct
          (NormalForm.BlockCount.AIndex U →₀ F2)
          (NormalForm.BlockCount.YIndex A →₀ F2)
          (NormalForm.BlockCount.ZIndex A →₀ F2)) =
        ((S.a4 j, 0), 0) + ((0, S.sigma4 j), 0) := by
    change
      (((S.a4 j, S.sigma4 j), 0) :
        ThreeWayProduct
          (NormalForm.BlockCount.AIndex U →₀ F2)
          (NormalForm.BlockCount.YIndex A →₀ F2)
          (NormalForm.BlockCount.ZIndex A →₀ F2)) = _
    simp
  rw [hsplit, map_add, S.a2DisplayedCoordinateEquiv_pureA4 A hnormal hUsup]

@[simp] theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_block5
    (j : Fin S.n5) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7
          (Sum.inr (Sum.inl (Sum.inl j)))) =
      Finsupp.single (Sum.inl (cleanKAYZ_Y5Index j)) 1 +
        Finsupp.single (Sum.inl (cleanKAYZ_Z5Index j)) 1 := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, S.a2ClearingShear_apply_self A hnormal hUsup,
    LinearEquiv.trans_apply]
  have hy :
      (S.yCoordinateBasis A hnormal hUsup).repr (S.y5 j) =
        Finsupp.single (Sum.inl (Sum.inr j)) 1 := by
    simpa [AppendixA2.yFamily] using
      S.yCoordinateBasis_repr_family A hnormal hUsup (Sum.inl (Sum.inr j))
  have hz :
      (S.zCoordinateBasis A hnormal hUsup).repr (S.z5 j) =
        Finsupp.single (Sum.inl (Sum.inr j)) 1 := by
    simpa [AppendixA2.zFamily] using
      S.zCoordinateBasis_repr_family A hnormal hUsup (Sum.inl (Sum.inr j))
  have hcoord :
      S.threeWayCoordinateEquiv A hnormal hUsup ((0, S.y5 j), S.z5 j) =
        Finsupp.single (Sum.inl (Sum.inr (Sum.inl (Sum.inr j)))) 1 +
          Finsupp.single (Sum.inr (Sum.inl (Sum.inr j))) 1 := by
    rw [S.threeWayCoordinateEquiv_apply A hnormal hUsup, hy, hz]
    simp [Finsupp.sumElim_eq_add]
  change
    (Finsupp.domLCongr S.threeWayIndexEquiv)
        (S.threeWayCoordinateEquiv A hnormal hUsup ((0, S.y5 j), S.z5 j)) = _
  rw [hcoord, map_add, Finsupp.domLCongr_single, Finsupp.domLCongr_single]
  rfl

@[simp] theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_block6
    (j : Fin S.n6) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7
          (Sum.inr (Sum.inl (Sum.inr j)))) =
      Finsupp.single (Sum.inl (cleanKAYZ_Y6Index j)) 1 := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, S.a2ClearingShear_apply_self A hnormal hUsup,
    LinearEquiv.trans_apply]
  have hy :
      (S.yCoordinateBasis A hnormal hUsup).repr (S.y6 j) =
        Finsupp.single (Sum.inr j) 1 := by
    simpa [AppendixA2.yFamily] using
      S.yCoordinateBasis_repr_family A hnormal hUsup (Sum.inr j)
  have hcoord :
      S.threeWayCoordinateEquiv A hnormal hUsup ((0, S.y6 j), 0) =
        Finsupp.single (Sum.inl (Sum.inr (Sum.inr j))) 1 := by
    rw [S.threeWayCoordinateEquiv_apply A hnormal hUsup, hy]
    simp
  change
    (Finsupp.domLCongr S.threeWayIndexEquiv)
        (S.threeWayCoordinateEquiv A hnormal hUsup ((0, S.y6 j), 0)) = _
  rw [hcoord, Finsupp.domLCongr_single]
  rfl

@[simp] theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_block7
    (j : Fin S.n7) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 (Sum.inr (Sum.inr j))) =
      Finsupp.single (Sum.inr j) 1 := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, S.a2ClearingShear_apply_self A hnormal hUsup,
    LinearEquiv.trans_apply]
  have hz :
      (S.zCoordinateBasis A hnormal hUsup).repr (S.z7 j) =
        Finsupp.single (Sum.inr j) 1 := by
    simpa [AppendixA2.zFamily] using
      S.zCoordinateBasis_repr_family A hnormal hUsup (Sum.inr j)
  have hcoord :
      S.threeWayCoordinateEquiv A hnormal hUsup ((0, 0), S.z7 j) =
        Finsupp.single (Sum.inr (Sum.inr j)) 1 := by
    rw [S.threeWayCoordinateEquiv_apply A hnormal hUsup, hz]
    simp
  change
    (Finsupp.domLCongr S.threeWayIndexEquiv)
        (S.threeWayCoordinateEquiv A hnormal hUsup ((0, 0), S.z7 j)) = _
  rw [hcoord, Finsupp.domLCongr_single]
  rfl

end RemainingDisplayedBlocks

end Grassmann.Pseudorandom
