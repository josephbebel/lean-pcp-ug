import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.AdjacentPairGeometry

/-!
# Concrete off-diagonal hyperplane sampler

This file defines the off-diagonal sampler:
a `k`-patch together with an ordered pair of distinct hyperplane faces.  The sampler maps
canonically to the existing `GrassmannAdjacentPair` type by taking the span to be the sampled
patch.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

section OffDiagSampler

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Ordered distinct codimension-one faces under a fixed Grassmann patch. -/
structure OffDiagFaces (k : ℕ) (W : GrassmannSubspace 𝔽 V k) where
  left : GrassmannFaceUnder 𝔽 V (r := k - 1) W
  right : GrassmannFaceUnder 𝔽 V (r := k - 1) W
  distinct : left ≠ right

/-- Uniform off-diagonal sampler: first choose a patch, then two distinct hyperplane faces. -/
structure GrassmannOffDiagSampler (k : ℕ) where
  patch : GrassmannSubspace 𝔽 V k
  faces : OffDiagFaces (𝔽 := 𝔽) (V := V) k patch

namespace GrassmannOffDiagSampler

/-- The off-diagonal sampler is definitionally a sigma type over patches. -/
def equivSigma (k : ℕ) :
    GrassmannOffDiagSampler (𝔽 := 𝔽) (V := V) k ≃
      Sigma (fun W : GrassmannSubspace 𝔽 V k =>
        OffDiagFaces (𝔽 := 𝔽) (V := V) k W) where
  toFun s := ⟨s.patch, s.faces⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

/-- The adjacent pair associated to an off-diagonal sample. -/
def toAdjacentPair [FiniteDimensional 𝔽 V] {k : ℕ}
    (s : GrassmannOffDiagSampler (𝔽 := 𝔽) (V := V) k) :
    GrassmannAdjacentPair 𝔽 V (k - 1) k :=
  grassmannAdjacentPairOfDistinctHyperplaneFaces
    s.patch s.faces.left s.faces.right s.faces.distinct

@[simp]
theorem toAdjacentPair_left [FiniteDimensional 𝔽 V] {k : ℕ}
    (s : GrassmannOffDiagSampler (𝔽 := 𝔽) (V := V) k) :
    s.toAdjacentPair.left = s.faces.left.1 :=
  rfl

@[simp]
theorem toAdjacentPair_right [FiniteDimensional 𝔽 V] {k : ℕ}
    (s : GrassmannOffDiagSampler (𝔽 := 𝔽) (V := V) k) :
    s.toAdjacentPair.right = s.faces.right.1 :=
  rfl

@[simp]
theorem toAdjacentPair_span [FiniteDimensional 𝔽 V] {k : ℕ}
    (s : GrassmannOffDiagSampler (𝔽 := 𝔽) (V := V) k) :
    s.toAdjacentPair.span = s.patch :=
  rfl

/-- Two good sampled off-diagonal faces induce a good concrete adjacent pair. -/
theorem toAdjacentPair_good_of_good_faces
    [FiniteDimensional 𝔽 V] {k : ℕ}
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V (k - 1), GrassmannFunctional 𝔽 V S)
    (s : GrassmannOffDiagSampler (𝔽 := 𝔽) (V := V) k)
    (hleft :
      grassmannGoodFace 𝔽 V (r := k - 1) (k := k) f g
        s.patch s.faces.left)
    (hright :
      grassmannGoodFace 𝔽 V (r := k - 1) (k := k) f g
        s.patch s.faces.right) :
    grassmannAdjacentPairGood 𝔽 V f g s.toAdjacentPair := by
  exact grassmannAdjacentPairGood_of_good_distinct_hyperplaneFaces
    f g s.patch s.faces.left s.faces.right s.faces.distinct hleft hright

end GrassmannOffDiagSampler

end OffDiagSampler

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
