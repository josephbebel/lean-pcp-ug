import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FiberWeightsF2

/-!
# Concrete same-dual fiber plurality representatives

This file defines the plurality representative on each dual image of a concrete vertex
observation.  The representative is indexed directly by the dual image, rather than by an
observed-fiber record, so it can be used as a `QuotientObservationDualRepresentative`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteFiberPlurality :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteFiberPlurality : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Left concrete patches in a fixed dual-image fiber. -/
abbrev LeftDualImagePatch (u : G.U)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) r) :=
  {p : LeftObservationPatch (G := G) (r := r) u // leftObsDualImage u p = W}

/-- Right concrete patches in a fixed dual-image fiber. -/
abbrev RightDualImagePatch (v : G.V)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r) :=
  {p : RightObservationPatch (G := G) (r := r) v // rightObsDualImage v p = W}

/-- Transport a decoded left patch functional to the explicitly indexed dual image. -/
def leftDualImagePatchFunctional
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) r)
    (p : LeftDualImagePatch (G := G) (r := r) u W) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) W :=
  Eq.ndrec
    (motive := fun W' =>
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) W')
    (leftObsFunctional u decoded p.1) p.2

/-- Transport a decoded right patch functional to the explicitly indexed dual image. -/
def rightDualImagePatchFunctional
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)
    (p : RightDualImagePatch (G := G) (r := r) v W) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) W :=
  Eq.ndrec
    (motive := fun W' =>
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) W')
    (rightObsFunctional v decoded p.1) p.2

/-- Conditional mass of a left local functional inside a fixed same-dual fiber. -/
def leftDualImageFunctionalMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) r)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) W) : NNReal :=
  ∑ p : LeftDualImagePatch (G := G) (r := r) u W,
    if leftDualImagePatchFunctional (G := G) (r := r) u decoded W p = φ then
      uniformObservationWeight p
    else 0

/-- Conditional mass of a right local functional inside a fixed same-dual fiber. -/
def rightDualImageFunctionalMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) W) : NNReal :=
  ∑ p : RightDualImagePatch (G := G) (r := r) v W,
    if rightDualImagePatchFunctional (G := G) (r := r) v decoded W p = φ then
      uniformObservationWeight p
    else 0

theorem leftDualImageFunctionalMass_sum_eq_one
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) r)
    [Nonempty (LeftDualImagePatch (G := G) (r := r) u W)] :
    (∑ φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) W,
      (leftDualImageFunctionalMass (G := G) (r := r) u decoded W φ : ℝ)) = 1 := by
  classical
  rw [← uniformObservationWeight_sum_eq_one
    (Patch := LeftDualImagePatch (G := G) (r := r) u W)]
  unfold leftDualImageFunctionalMass
  simp_rw [NNReal.coe_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [Finset.sum_eq_single
    (leftDualImagePatchFunctional (G := G) (r := r) u decoded W p)]
  · simp
  · intro φ _hφ hφ
    have hf : leftDualImagePatchFunctional (G := G) (r := r) u decoded W p ≠ φ :=
      fun h => hφ h.symm
    simp [hf]
  · intro hmem
    simp at hmem

theorem rightDualImageFunctionalMass_sum_eq_one
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)
    [Nonempty (RightDualImagePatch (G := G) (r := r) v W)] :
    (∑ φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) W,
      (rightDualImageFunctionalMass (G := G) (r := r) v decoded W φ : ℝ)) = 1 := by
  classical
  rw [← uniformObservationWeight_sum_eq_one
    (Patch := RightDualImagePatch (G := G) (r := r) v W)]
  unfold rightDualImageFunctionalMass
  simp_rw [NNReal.coe_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [Finset.sum_eq_single
    (rightDualImagePatchFunctional (G := G) (r := r) v decoded W p)]
  · simp
  · intro φ _hφ hφ
    have hf : rightDualImagePatchFunctional (G := G) (r := r) v decoded W p ≠ φ :=
      fun h => hφ h.symm
    simp [hf]
  · intro hmem
    simp at hmem

/-- The plurality left functional in a fixed dual-image fiber. -/
def leftDualImagePluralityFunctional
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) r) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) W :=
  Classical.choose <|
    Finset.exists_max_image
      (s := (Finset.univ :
        Finset (GrassmannAgreement.GrassmannFunctional F2
          (Module.Dual F2 (AffineLabelSpace 2 G.a)) W)))
      (f := fun φ =>
        (leftDualImageFunctionalMass (G := G) (r := r) u decoded W φ : ℝ))
      (by simp)

/-- The plurality right functional in a fixed dual-image fiber. -/
def rightDualImagePluralityFunctional
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) W :=
  Classical.choose <|
    Finset.exists_max_image
      (s := (Finset.univ :
        Finset (GrassmannAgreement.GrassmannFunctional F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b)) W)))
      (f := fun φ =>
        (rightDualImageFunctionalMass (G := G) (r := r) v decoded W φ : ℝ))
      (by simp)

theorem leftDualImageFunctionalMass_le_plurality
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) r)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) W) :
    leftDualImageFunctionalMass (G := G) (r := r) u decoded W φ ≤
      leftDualImageFunctionalMass (G := G) (r := r) u decoded W
        (leftDualImagePluralityFunctional (G := G) (r := r) u decoded W) := by
  classical
  obtain ⟨_hmem, hmax⟩ :=
    Classical.choose_spec <|
      Finset.exists_max_image
        (s := (Finset.univ :
          Finset (GrassmannAgreement.GrassmannFunctional F2
            (Module.Dual F2 (AffineLabelSpace 2 G.a)) W)))
        (f := fun φ =>
          (leftDualImageFunctionalMass (G := G) (r := r) u decoded W φ : ℝ))
        (by simp)
  exact_mod_cast hmax φ (by simp)

theorem rightDualImageFunctionalMass_le_plurality
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) W) :
    rightDualImageFunctionalMass (G := G) (r := r) v decoded W φ ≤
      rightDualImageFunctionalMass (G := G) (r := r) v decoded W
        (rightDualImagePluralityFunctional (G := G) (r := r) v decoded W) := by
  classical
  obtain ⟨_hmem, hmax⟩ :=
    Classical.choose_spec <|
      Finset.exists_max_image
        (s := (Finset.univ :
          Finset (GrassmannAgreement.GrassmannFunctional F2
            (Module.Dual F2 (AffineLabelSpace 2 G.b)) W)))
        (f := fun φ =>
          (rightDualImageFunctionalMass (G := G) (r := r) v decoded W φ : ℝ))
        (by simp)
  exact_mod_cast hmax φ (by simp)

/-- The left representative obtained by plurality in every dual-image fiber. -/
def leftFiberPluralityRepresentative
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    QuotientObservationDualRepresentative G.a r :=
  fun W => leftDualImagePluralityFunctional (G := G) (r := r) u decoded W

/-- The right representative obtained by plurality in every dual-image fiber. -/
def rightFiberPluralityRepresentative
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    QuotientObservationDualRepresentative G.b r :=
  fun W => rightDualImagePluralityFunctional (G := G) (r := r) v decoded W

/-- Same-dual left fiber agreement expressed as the squared functional masses in each fiber. -/
def leftFiberPluralityPairAgreement
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) : ℝ :=
  ∑ W : LeftDualFiber (G := G) (r := r) u,
    (leftDualFiberWeight (G := G) (r := r) W : ℝ) *
      ∑ φ : GrassmannAgreement.GrassmannFunctional F2
          (Module.Dual F2 (AffineLabelSpace 2 G.a)) W.W,
        (leftDualImageFunctionalMass (G := G) (r := r) u decoded W.W φ : ℝ) ^ 2

/-- Same-dual right fiber agreement expressed as the squared functional masses in each fiber. -/
def rightFiberPluralityPairAgreement
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) : ℝ :=
  ∑ W : RightDualFiber (G := G) (r := r) v,
    (rightDualFiberWeight (G := G) (r := r) W : ℝ) *
      ∑ φ : GrassmannAgreement.GrassmannFunctional F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b)) W.W,
        (rightDualImageFunctionalMass (G := G) (r := r) v decoded W.W φ : ℝ) ^ 2

/-- Averaged left plurality coherence mass over observed dual-image fibers. -/
def leftFiberPluralityCoherenceMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) : ℝ :=
  ∑ W : LeftDualFiber (G := G) (r := r) u,
    (leftDualFiberWeight (G := G) (r := r) W : ℝ) *
      (leftDualImageFunctionalMass (G := G) (r := r) u decoded W.W
        (leftDualImagePluralityFunctional (G := G) (r := r) u decoded W.W) : ℝ)

/-- Averaged right plurality coherence mass over observed dual-image fibers. -/
def rightFiberPluralityCoherenceMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) : ℝ :=
  ∑ W : RightDualFiber (G := G) (r := r) v,
    (rightDualFiberWeight (G := G) (r := r) W : ℝ) *
      (rightDualImageFunctionalMass (G := G) (r := r) v decoded W.W
        (rightDualImagePluralityFunctional (G := G) (r := r) v decoded W.W) : ℝ)

theorem leftFiberPluralityPairAgreement_le_coherenceMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPluralityPairAgreement (G := G) (r := r) u decoded ≤
      leftFiberPluralityCoherenceMass (G := G) (r := r) u decoded := by
  classical
  unfold leftFiberPluralityPairAgreement leftFiberPluralityCoherenceMass
  exact fiberPlurality_coherenceMass_ge_fiberPairAgreement
    (Image := LeftDualFiber (G := G) (r := r) u)
    (FiberLabel := fun W =>
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) W.W)
    (imageWeight := leftDualFiberWeight (G := G) (r := r))
    (fiberProb := fun W =>
      leftDualImageFunctionalMass (G := G) (r := r) u decoded W.W)
    (plurality := fun W =>
      leftDualImagePluralityFunctional (G := G) (r := r) u decoded W.W)
    (by
      intro W
      have : Nonempty (LeftDualImagePatch (G := G) (r := r) u W.W) :=
        W.nonemptyFiber
      exact leftDualImageFunctionalMass_sum_eq_one (G := G) (r := r) u decoded W.W)
    (by
      intro W φ
      exact leftDualImageFunctionalMass_le_plurality
        (G := G) (r := r) u decoded W.W φ)

theorem rightFiberPluralityPairAgreement_le_coherenceMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPluralityPairAgreement (G := G) (r := r) v decoded ≤
      rightFiberPluralityCoherenceMass (G := G) (r := r) v decoded := by
  classical
  unfold rightFiberPluralityPairAgreement rightFiberPluralityCoherenceMass
  exact fiberPlurality_coherenceMass_ge_fiberPairAgreement
    (Image := RightDualFiber (G := G) (r := r) v)
    (FiberLabel := fun W =>
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) W.W)
    (imageWeight := rightDualFiberWeight (G := G) (r := r))
    (fiberProb := fun W =>
      rightDualImageFunctionalMass (G := G) (r := r) v decoded W.W)
    (plurality := fun W =>
      rightDualImagePluralityFunctional (G := G) (r := r) v decoded W.W)
    (by
      intro W
      have : Nonempty (RightDualImagePatch (G := G) (r := r) v W.W) :=
        W.nonemptyFiber
      exact rightDualImageFunctionalMass_sum_eq_one (G := G) (r := r) v decoded W.W)
    (by
      intro W φ
      exact rightDualImageFunctionalMass_le_plurality
        (G := G) (r := r) v decoded W.W φ)

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
