import Grassmann.Pseudorandom.FinePartition.A7.CoefficientShear
import Grassmann.Pseudorandom.FinePartition.A11.ConcreteShear
import Grassmann.Pseudorandom.FinePartition.A11.Support

/-!
# The A₁₁ shear of the complete coefficient space

This file concerns Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). There `A₁₁ = {q_j + σ(v,u,w) : j ∈ Ω₂}` is the family of
basis (19) of `rowspan(M₄)` that comes from Lemma A.3, and Step 3 splits `Span(A₁₁)` into a part
`{u_i + σ(q_{Ω₂}, v) : i ∈ Γ̄₀}`, merged into `A₁₂`, and the part `Span(A₁₁) ∩ Span(q_{Ω₂}, v)`,
kept as the new `A₁₁`. Here `u` is the pure-left family of form (18) (the variables of `M₁` and `M₃`
only), and `Γ̄` ("remaining `u`") indexes the `u` variables that are not `A₁₂` pivots. The *A₁₁
image range* is the projection of `Span(A₁₁)` to the `u` coordinates; a *noisy lift* of an image
vector is an element of `Span(A₁₁)` with that `u` part, carrying its `q_{Ω₂}, v` terms.

Basis (26) is a basis of the complete form-(18) coefficient space, so an A₁₁ normalisation acting
on it has to be a dimension-preserving automorphism of that whole space, not only an image/kernel
split inside the A₁₁ subspace.

The first part of the file (the `…Strong` declarations) constructs such an automorphism.
Choose a projection of the pure-left coordinate space onto the A₁₁ image range.  For such an
image coordinate `r`, subtract the canonical noisy A₁₁ lift and add the pure `u`-axis lift.
The resulting correction has zero pure-left readout, hence its square is zero.  Therefore
`id + correction` is a linear equivalence of the coefficient space.  It sends the A₁₁ image part
to pure `u` coordinates and fixes the retained A₁₁ kernel part. This shear is stronger than the
paper's Step 3 and is not used to build basis (26).

The second part defines the ambient map of the paper's Step 3, which is the identity; the
section header below explains why.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/-- A square-zero linear perturbation of the identity is an automorphism. -/
def linearEquivIdAddOfSquareZero
    {K : Type u} {V : Type v} [Ring K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (hN : N.comp N = 0) : V ≃ₗ[K] V where
  toFun x := x + N x
  invFun x := x - N x
  left_inv x := by
    have hNN : N (N x) = 0 := by
      have h := LinearMap.congr_fun hN x
      simpa using h
    simp [map_add, hNN]
  right_inv x := by
    have hNN : N (N x) = 0 := by
      have h := LinearMap.congr_fun hN x
      simpa using h
    simp [map_sub, hNN]
  map_add' x y := by
    simp only [map_add]
    abel
  map_smul' c x := by
    simp [smul_add]

/-- The span of the `A₁₁` rows before Step 3, as the pair subspace
`FinePartition.A11.ConcreteLift.fineA11Submodule A H` of (pure-left readout, full coefficient
vector) pairs. -/
abbrev FinePartition.A11.AmbientShear.FineA11PairSubmodule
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :=
  FinePartition.A11.ConcreteLift.fineA11Submodule A H

/-- The A₁₁ remaining-`u` image range: the range of the projection of the A₁₁ pair subspace to its
pure-left (`u`) component. -/
abbrev FinePartition.A11.AmbientShear.FineA11PureLeftRange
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :=
  LinearMap.range
    (FinePartition.GraphSplits.a11Projection
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H))

/-- The canonical A₁₁ image lift is a section on every image-basis vector. -/
theorem FinePartition.A11.AmbientShear.projection_apply_canonicalImageLift
    {Z P : Type v} [AddCommGroup Z] [AddCommGroup P]
    [Module F2 Z] [Module F2 P]
    (C : Submodule F2 (Z × P))
    [Module.Finite F2
      (LinearMap.range (FinePartition.GraphSplits.a11Projection C))]
    (j : FinePartition.A11.CoordinateBasis.ImageIndex C) :
    FinePartition.GraphSplits.a11Projection C
        (FinePartition.A11.CoordinateBasis.imageLift C j) =
      FinePartition.A11.CoordinateBasis.imageBasis C j := by
  exact linearMapRangeBasisLift_apply
    (FinePartition.GraphSplits.a11Projection C) j

/-- A chosen complement to the A₁₁ remaining-`u` image range. -/
noncomputable def FinePartition.A11.AmbientShear.fineA11PureLeftComplement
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
  Classical.choose
    (Submodule.exists_isCompl (FinePartition.A11.AmbientShear.FineA11PureLeftRange A H))

/-- The chosen pure-left complement is complementary to the A₁₁ image range. -/
theorem FinePartition.A11.AmbientShear.fineA11PureLeftComplement_isCompl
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
    IsCompl (FinePartition.A11.AmbientShear.FineA11PureLeftRange A H)
      (FinePartition.A11.AmbientShear.fineA11PureLeftComplement A H) :=
  Classical.choose_spec
    (Submodule.exists_isCompl (FinePartition.A11.AmbientShear.FineA11PureLeftRange A H))

/-- Projection of the complete pure-left coordinate space onto the A₁₁ image
range along the chosen complement. -/
noncomputable def FinePartition.A11.AmbientShear.fineA11PureLeftRangeProj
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
    FinePartition.FourthRowRank.PureLeftCoeff A →ₗ[F2]
      FinePartition.A11.AmbientShear.FineA11PureLeftRange A H :=
  (FinePartition.A11.AmbientShear.FineA11PureLeftRange A H).projectionOnto
    (FinePartition.A11.AmbientShear.fineA11PureLeftComplement A H)
    (FinePartition.A11.AmbientShear.fineA11PureLeftComplement_isCompl A H)

/-- Embed pure-left coordinates as the corresponding coordinate axis in the
complete form-(18) coefficient space. -/
def FinePartition.A11.AmbientShear.pureLeftAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    FinePartition.FourthRowRank.PureLeftCoeff A →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (FinePartition.FourthRowRank.pureLeftVariableIncl A U)

/-- Reading a pure-left axis lift returns the original coordinate vector. -/
theorem FinePartition.A11.AmbientShear.pureLeftProj_axisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = x := by
  exact Finsupp.leftInverse_lcomapDomain_mapDomain
    (FinePartition.FourthRowRank.pureLeftVariableIncl A U)
    (FinePartition.FourthRowRank.pureLeftVariableIncl_injective A U) x

/-- The canonical full-coefficient noise section of the A₁₁ image range. -/
noncomputable def FinePartition.A11.AmbientShear.fineA11AmbientNoise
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
    FinePartition.A11.AmbientShear.FineA11PureLeftRange A H →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  FinePartition.A11Shear.projectionSplitNoise
    (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)
    (FinePartition.A11.CoordinateBasis.imageBasis
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H))
    (FinePartition.A11.CoordinateBasis.imageLift
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H))

/-- The canonical A₁₁ noise section has the prescribed remaining-`u` readout. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientNoise_pureLeft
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
    (r : FinePartition.A11.AmbientShear.FineA11PureLeftRange A H) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.A11.AmbientShear.fineA11AmbientNoise A H r) = (r :
          FinePartition.FourthRowRank.PureLeftCoeff A) := by
  let C := FinePartition.A11.AmbientShear.FineA11PairSubmodule A H
  let imageBasis := FinePartition.A11.CoordinateBasis.imageBasis C
  let lift := FinePartition.A11.CoordinateBasis.imageLift C
  let sec := FinePartition.A11Shear.projectionSplitSection C imageBasis lift r
  have hgraph := FinePartition.A11.ConcreteLift.fineA11Submodule_fst_eq_pureLeftProj_snd
    A H sec
  have hlift : ∀ j,
      FinePartition.GraphSplits.a11Projection C (lift j) = imageBasis j := by
    exact FinePartition.A11.AmbientShear.projection_apply_canonicalImageLift C
  have hrange := FinePartition.A11Shear.projectionRangeMap_splitSection
    C imageBasis lift hlift r
  have hrangeVal := congrArg Subtype.val hrange
  change ((sec : C) :
      FinePartition.FourthRowRank.PureLeftCoeff A ×
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)).1 =
      (r : FinePartition.FourthRowRank.PureLeftCoeff A) at hrangeVal
  rw [← hrangeVal]
  rw [hgraph]
  rfl

/-- Replace the noisy A₁₁ image lift by the pure remaining-`u` axis lift. -/
def FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong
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
    FinePartition.A11.AmbientShear.FineA11PureLeftRange A H →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (FinePartition.A11.AmbientShear.pureLeftAxisMap A U).comp
      (FinePartition.A11.AmbientShear.FineA11PureLeftRange A H).subtype -
    FinePartition.A11.AmbientShear.fineA11AmbientNoise A H

/-- The A₁₁ ambient correction has zero pure-left readout. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong_pureLeft_eq_zero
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
    (r : FinePartition.A11.AmbientShear.FineA11PureLeftRange A H) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong A H r) = 0 := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong, LinearMap.sub_apply, map_sub,
    LinearMap.comp_apply, Submodule.coe_subtype,
    FinePartition.A11.AmbientShear.pureLeftProj_axisMap,
    FinePartition.A11.AmbientShear.fineA11AmbientNoise_pureLeft]
  exact sub_self (r : FinePartition.FourthRowRank.PureLeftCoeff A)

/-- The square-zero correction on the complete coefficient ambient. -/
def FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong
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
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong A H).comp
    ((FinePartition.A11.AmbientShear.fineA11PureLeftRangeProj A H).comp
      (FinePartition.FourthRowRank.pureLeftProj A U))

/-- Applying the A₁₁ ambient correction twice is zero. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong_square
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
    (FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H).comp
        (FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong]
  rw [FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong_pureLeft_eq_zero]
  simp

/-- The dimension-preserving A₁₁ shear of the complete form-(18)
coefficient ambient. -/
noncomputable def FinePartition.A11.AmbientShear.fineA11AmbientShearStrong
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
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  linearEquivIdAddOfSquareZero
    (FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H)
    (FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong_square A H)

/-- The A₁₁ clearing shear preserves the complete pure-left coefficient
readout.  Its triangular correction lies in the kernel of `pureLeftProj`, so
the Gamma/GammaBar basis may be applied to the same pure-left
vector before or after this shear. -/
theorem FinePartition.A11.AmbientShear.pureLeftProj_fineA11AmbientShearStrong
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.A11.AmbientShear.fineA11AmbientShearStrong A H x) =
      FinePartition.FourthRowRank.pureLeftProj A U x := by
  change FinePartition.FourthRowRank.pureLeftProj A U
      (x + FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H x) = _
  rw [map_add, FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong,
    LinearMap.comp_apply, LinearMap.comp_apply,
    FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong_pureLeft_eq_zero]
  exact add_zero _

/-- The A₁₁ ambient shear fixes every coefficient vector with zero pure-left
readout. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShearStrong_apply_of_pureLeftProj_eq_zero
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : FinePartition.FourthRowRank.pureLeftProj A U x = 0) :
    FinePartition.A11.AmbientShear.fineA11AmbientShearStrong A H x = x := by
  change x + FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H x = x
  rw [FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong, LinearMap.comp_apply,
    LinearMap.comp_apply, hx]
  simp

/-- Projection onto the A₁₁ pure-left range fixes every vector of that range. -/
theorem FinePartition.A11.AmbientShear.fineA11PureLeftRangeProj_apply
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
    (r : FinePartition.A11.AmbientShear.FineA11PureLeftRange A H) :
    FinePartition.A11.AmbientShear.fineA11PureLeftRangeProj A H
        (r : FinePartition.FourthRowRank.PureLeftCoeff A) = r := by
  exact Submodule.projectionOnto_apply_left
    (FinePartition.A11.AmbientShear.fineA11PureLeftComplement_isCompl A H) r

/-- The complete coefficient component of one canonical A₁₁ image lift. -/
noncomputable def FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient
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
    (j : FinePartition.A11.CoordinateBasis.ImageIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2 :=
  ((FinePartition.A11.CoordinateBasis.imageLift
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H) j :
        FinePartition.A11.AmbientShear.FineA11PairSubmodule A H) :
      FinePartition.FourthRowRank.PureLeftCoeff A ×
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)).2

/-- A canonical A₁₁ image coefficient has exactly its image-basis vector as
pure-left readout. -/
theorem FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient_pureLeft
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
    (j : FinePartition.A11.CoordinateBasis.ImageIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j) =
      ((FinePartition.A11.CoordinateBasis.imageBasis
          (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H) j :
        FinePartition.A11.AmbientShear.FineA11PureLeftRange A H) :
          FinePartition.FourthRowRank.PureLeftCoeff A) := by
  let C := FinePartition.A11.AmbientShear.FineA11PairSubmodule A H
  let c := FinePartition.A11.CoordinateBasis.imageLift C j
  have hgraph := FinePartition.A11.ConcreteLift.fineA11Submodule_fst_eq_pureLeftProj_snd A H c
  have hproj := FinePartition.A11.AmbientShear.projection_apply_canonicalImageLift C j
  change ((c : C) : FinePartition.FourthRowRank.PureLeftCoeff A ×
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)).1 =
    ((FinePartition.A11.CoordinateBasis.imageBasis C j :
      FinePartition.A11.AmbientShear.FineA11PureLeftRange A H) :
        FinePartition.FourthRowRank.PureLeftCoeff A) at hproj
  exact hgraph.symm.trans hproj

/-- On an image-basis vector, the canonical noise section is its complete
coefficient component. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientNoise_apply_imageBasis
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
    (j : FinePartition.A11.CoordinateBasis.ImageIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    FinePartition.A11.AmbientShear.fineA11AmbientNoise A H
        (FinePartition.A11.CoordinateBasis.imageBasis
          (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H) j) =
      FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j := by
  exact FinePartition.A11Shear.projectionSplitNoise_apply_imageBasis
    (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)
    (FinePartition.A11.CoordinateBasis.imageBasis
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H))
    (FinePartition.A11.CoordinateBasis.imageLift
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) j

/-- The ambient A₁₁ correction on an image pivot is pure-axis minus its noisy
coefficient lift. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong_apply_imageBasis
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
    (j : FinePartition.A11.CoordinateBasis.ImageIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong A H
        (FinePartition.A11.CoordinateBasis.imageBasis
          (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H) j) =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          (FinePartition.A11.CoordinateBasis.imageBasis
            (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H) j) -
        FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong, LinearMap.sub_apply,
    LinearMap.comp_apply, Submodule.coe_subtype,
    FinePartition.A11.AmbientShear.fineA11AmbientNoise_apply_imageBasis]

/-- Step 3 image law: the ambient A₁₁ shear turns every canonical noisy image
pivot into the corresponding pure remaining-`u` axis vector. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShearStrong_apply_image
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
    (j : FinePartition.A11.CoordinateBasis.ImageIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    FinePartition.A11.AmbientShear.fineA11AmbientShearStrong A H
        (FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j) =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (FinePartition.A11.CoordinateBasis.imageBasis
          (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H) j) := by
  change FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j +
      FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H
        (FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j) = _
  rw [FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong, LinearMap.comp_apply,
    LinearMap.comp_apply,
    FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient_pureLeft,
    FinePartition.A11.AmbientShear.fineA11PureLeftRangeProj_apply,
    FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong_apply_imageBasis]
  abel

/-- Step 3 kernel law: the ambient shear fixes every retained A₁₁ coefficient. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShearStrong_apply_retained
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
    (k : FinePartition.A11.CoordinateBasis.KernelIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    FinePartition.A11.AmbientShear.fineA11AmbientShearStrong A H
        (FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient A H k) =
      FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient A H k := by
  change FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient A H k +
      FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H
        (FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient A H k) = _
  rw [FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong, LinearMap.comp_apply,
    LinearMap.comp_apply,
    FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient_pureLeft_eq_zero]
  simp

/-!
## The Step-3 ambient map of the paper

The `…Strong` declarations above are stronger than TR18-006 §5.5 Step 3 and are not used to
build basis (26); `Grassmann.Pseudorandom.Basis26.A11BlockObstruction` uses them to show that
they do not preserve its block structure.

The paper's Step 3 reads:

> By a change of basis on `u_{\barΓ}` variables, we can write, for some
> `\barΓ₀ ⊆ \barΓ`,
> `Span(A₁₁) = Span({u_i + σ(q_{Ω₂}, v) | i ∈ \barΓ₀}) ⊕ (Span(A₁₁) ∩ Span(q_{Ω₂}, v))`.
> Out of these two component spaces, we retain only the latter as new `A₁₁` and
> merge the former with `A₁₂` (redefining new `Γ` as `Γ ∪ \barΓ₀`).

So Step 3 consists of exactly two operations, and neither of them shears the
ambient outside the `u` family:

* a change of basis *on the `u` variables only*, realised
  by `FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis`, a basis
  of `FinePartition.FourthRowRank.PureLeftCoeff A` whose `Gamma` block is
  `Γ ∪ \barΓ₀` (`InitialGammaIndex ⊕ AbsorbedGammaIndex`);
* a *row* re-partition of `A₁₁` into an absorbed part (merged into `A₁₂`,
  retaining its `σ(q_{Ω₂}, v)` tails, cf. eq. (20)
  `A₁₂ = {u_i + σ(q_{Ω₂}, v, w) | i ∈ Γ}`) and a retained part inside
  `Span(q_{Ω₂}, v)`, realised by
  `FinePartition.A11.ResidualGraph.residualProjection` together with
  `absorbedCount` / `retainedCount`.

The `…Strong` shear additionally strips those σ tails, turning the absorbed rows into pure `u`
axes. This normalisation is not in the paper and it does not preserve the eq.-(26) block
structure: it moves `q_{Ω₂}` mass onto a `u` axis that is legal for `M₁` and `M₃`, while
`M1Block` contains no `q` variable.

Consequently the ambient map of Step 3 is the identity.  It is defined below with the same
`id + N` shape as the `…Strong` map (with `N = 0`), so that statements phrased through
`fineA11AmbientNilpotent` / `fineA11AmbientShear` have the same form as their `…Strong`
counterparts.
-/

/-- The Step-3 ambient correction, which is zero.  TR18-006 §5.5 Step 3 performs no
ambient change outside the `u` family; the `u`-basis change it does perform is
carried by `FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis`, and the
`A₁₁`/`A₁₂` split it performs is a row operation
(`FinePartition.A11.ResidualGraph.residualProjection`), not an ambient shear. -/
def FinePartition.A11.AmbientShear.fineA11AmbientCorrection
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
    FinePartition.A11.AmbientShear.FineA11PureLeftRange A H →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  0

/-- The Step-3 ambient correction is the zero map. -/
@[simp] theorem FinePartition.A11.AmbientShear.fineA11AmbientCorrection_eq_zero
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
    (r : FinePartition.A11.AmbientShear.FineA11PureLeftRange A H) :
    FinePartition.A11.AmbientShear.fineA11AmbientCorrection A H
        (U := U) (hPairDis := hPairDis) r = 0 := rfl

/-- The Step-3 ambient correction has zero pure-left readout. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientCorrection_pureLeft_eq_zero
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
    (r : FinePartition.A11.AmbientShear.FineA11PureLeftRange A H) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.A11.AmbientShear.fineA11AmbientCorrection A H r) = 0 := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientCorrection_eq_zero, map_zero]

/-- The Step-3 square-zero correction on the complete coefficient space (the zero map). -/
def FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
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
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (FinePartition.A11.AmbientShear.fineA11AmbientCorrection A H).comp
    ((FinePartition.A11.AmbientShear.fineA11PureLeftRangeProj A H).comp
      (FinePartition.FourthRowRank.pureLeftProj A U))

/-- The Step-3 ambient perturbation is zero. -/
@[simp] theorem FinePartition.A11.AmbientShear.fineA11AmbientNilpotent_apply_eq_zero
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H x = 0 := rfl

/-- Applying the Step-3 A₁₁ ambient correction twice is zero. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientNilpotent_square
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
    (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H).comp
        (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H) = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,
    FinePartition.A11.AmbientShear.fineA11AmbientNilpotent_apply_eq_zero]
  simp

/-- The Step-3 ambient map of the complete form-(18)
coefficient space.  It is the identity: §5.5 Step 3 changes only the `u` basis
(carried separately by `finalPureLeftBasis`) and re-partitions the `A₁₁` rows
(carried by `ResidualGraph.residualProjection`).  It keeps the `id + N` shape of
`fineA11AmbientShearStrong`, with `N = fineA11AmbientNilpotent = 0`. -/
noncomputable def FinePartition.A11.AmbientShear.fineA11AmbientShear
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
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  linearEquivIdAddOfSquareZero
    (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H)
    (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent_square A H)

/-- The Step-3 ambient map is the identity. -/
@[simp] theorem FinePartition.A11.AmbientShear.fineA11AmbientShear_apply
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H x = x := by
  change x + FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H x = x
  rw [FinePartition.A11.AmbientShear.fineA11AmbientNilpotent_apply_eq_zero, add_zero]

/-- The Step-3 ambient map preserves the complete pure-left
coefficient readout. -/
theorem FinePartition.A11.AmbientShear.pureLeftProj_fineA11AmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A H x) =
      FinePartition.FourthRowRank.pureLeftProj A U x := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]

/-- The Step-3 ambient map fixes every coefficient vector, in
particular every one with zero pure-left readout. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_of_pureLeftProj_eq_zero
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (_hx : FinePartition.FourthRowRank.pureLeftProj A U x = 0) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H x = x :=
  FinePartition.A11.AmbientShear.fineA11AmbientShear_apply A H x

/-- Step 3 image law in the paper's form (eq. (19)/(20)): the absorbed `A₁₁` part is not
normalised to a pure `u` axis.  Its coefficient vector is unchanged, so
it keeps its `σ(q_{Ω₂}, v)` tail, as eq. (20) prescribes for the rows
merged into `A₁₂`.  Only its pure-left readout is recorded, and that readout is
the `\barΓ₀` direction absorbed into the final `Gamma`. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_image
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
    (j : FinePartition.A11.CoordinateBasis.ImageIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H
        (FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j) =
      FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j :=
  FinePartition.A11.AmbientShear.fineA11AmbientShear_apply A H _

/-- Step 3 kernel law in the paper's form: the retained `A₁₁ ⊆ Span(q_{Ω₂}, v)` part
is untouched. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_retained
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
    (k : FinePartition.A11.CoordinateBasis.KernelIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H
        (FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient A H k) =
      FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient A H k :=
  FinePartition.A11.AmbientShear.fineA11AmbientShear_apply A H _

/-- Support law: the Step-3 ambient map never moves coefficient
mass between form-(18) variable families.  This is the property that makes the
equation-(26) blocks `M1Block = {v, p, u, y}` and `M3Block = {a, p, q, u, w}`
coordinate subspaces in basis (26); the `…Strong` shear violates it (see
`Grassmann.Pseudorandom.Basis26.A11BlockObstruction`). -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShear_support_subset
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (block : Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))
    (hx : ↑x.support ⊆ block) :
    ↑(FinePartition.A11.AmbientShear.fineA11AmbientShear A H x).support ⊆ block := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]
  exact hx

end Grassmann.Pseudorandom
