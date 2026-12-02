import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.SamplersF2
import UniqueGames.GrassmannAgreement.Concrete.FiniteFunctionals

/-!
# Concrete same-dual fiber weights for the binary mixed-Grassmann sampler

This file instantiates the dual-first same-fiber distribution for the concrete
mixed-Grassmann sampler.
For a fixed vertex observation, first choose an observed dual image with its induced observation
mass, then choose two concrete patches independently and uniformly inside that fiber.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteFiberWeights :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteFiberWeights : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

namespace LeftDualFiber
open Boolean

/-- Observed left dual images are a subtype of all dual Grassmann images. -/
def equivSubtype (u : G.U) :
    LeftDualFiber (G := G) (r := r) u ≃
      {W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 G.a)) r //
        Nonempty {p : LeftObservationPatch (G := G) (r := r) u //
          leftObsDualImage u p = W}} where
  toFun W := ⟨W.W, W.nonemptyFiber⟩
  invFun W := ⟨W.1, W.2⟩
  left_inv W := by
    cases W
    rfl
  right_inv W := by
    cases W
    rfl

instance instFintype (u : G.U) :
    Fintype (LeftDualFiber (G := G) (r := r) u) := by
  classical
  exact Fintype.ofEquiv _ (equivSubtype (G := G) (r := r) u).symm

end LeftDualFiber

namespace RightDualFiber
open Boolean

/-- Observed right dual images are a subtype of all dual Grassmann images. -/
def equivSubtype (v : G.V) :
    RightDualFiber (G := G) (r := r) v ≃
      {W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b)) r //
        Nonempty {p : RightObservationPatch (G := G) (r := r) v //
          rightObsDualImage v p = W}} where
  toFun W := ⟨W.W, W.nonemptyFiber⟩
  invFun W := ⟨W.1, W.2⟩
  left_inv W := by
    cases W
    rfl
  right_inv W := by
    cases W
    rfl

instance instFintype (v : G.V) :
    Fintype (RightDualFiber (G := G) (r := r) v) := by
  classical
  exact Fintype.ofEquiv _ (equivSubtype (G := G) (r := r) v).symm

end RightDualFiber

/-- The concrete left patch fiber over an observed dual image. -/
abbrev LeftDualFiberPatch (u : G.U)
    (W : LeftDualFiber (G := G) (r := r) u) :=
  {p : LeftObservationPatch (G := G) (r := r) u // leftObsDualImage u p = W.W}

/-- The concrete right patch fiber over an observed dual image. -/
abbrev RightDualFiberPatch (v : G.V)
    (W : RightDualFiber (G := G) (r := r) v) :=
  {p : RightObservationPatch (G := G) (r := r) v // rightObsDualImage v p = W.W}

instance instNonemptyLeftDualFiberPatch (u : G.U)
    (W : LeftDualFiber (G := G) (r := r) u) :
    Nonempty (LeftDualFiberPatch (G := G) (r := r) u W) :=
  W.nonemptyFiber

instance instNonemptyRightDualFiberPatch (v : G.V)
    (W : RightDualFiber (G := G) (r := r) v) :
    Nonempty (RightDualFiberPatch (G := G) (r := r) v W) :=
  W.nonemptyFiber

namespace LeftFiberPairByDual

/-- Product/sigma representation of dual-first left fiber pairs. -/
def equivSigma (u : G.U) :
    LeftFiberPairByDual (G := G) (r := r) u ≃
      (Σ W : LeftDualFiber (G := G) (r := r) u,
        LeftDualFiberPatch (G := G) (r := r) u W ×
          LeftDualFiberPatch (G := G) (r := r) u W) where
  toFun p := ⟨p.W, (p.p₁, p.p₂)⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    rcases p with ⟨W, p₁, p₂⟩
    rfl

instance instFintype (u : G.U) :
    Fintype (LeftFiberPairByDual (G := G) (r := r) u) := by
  classical
  exact Fintype.ofEquiv _ (equivSigma (G := G) (r := r) u).symm

end LeftFiberPairByDual

namespace RightFiberPairByDual

/-- Product/sigma representation of dual-first right fiber pairs. -/
def equivSigma (v : G.V) :
    RightFiberPairByDual (G := G) (r := r) v ≃
      (Σ W : RightDualFiber (G := G) (r := r) v,
        RightDualFiberPatch (G := G) (r := r) v W ×
          RightDualFiberPatch (G := G) (r := r) v W) where
  toFun p := ⟨p.W, (p.p₁, p.p₂)⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    rcases p with ⟨W, p₁, p₂⟩
    rfl

instance instFintype (v : G.V) :
    Fintype (RightFiberPairByDual (G := G) (r := r) v) := by
  classical
  exact Fintype.ofEquiv _ (equivSigma (G := G) (r := r) v).symm

end RightFiberPairByDual

/-- Decompose a left observation patch by its dual image. -/
def leftObservationPatchEquivSigmaDualFiber (u : G.U) :
    LeftObservationPatch (G := G) (r := r) u ≃
      (Σ W : LeftDualFiber (G := G) (r := r) u,
        LeftDualFiberPatch (G := G) (r := r) u W) where
  toFun p :=
    ⟨⟨leftObsDualImage u p, ⟨⟨p, rfl⟩⟩⟩, ⟨p, rfl⟩⟩
  invFun p := p.2.1
  left_inv p := by
    rfl
  right_inv p := by
    rcases p with ⟨⟨W, hW⟩, ⟨p, hp⟩⟩
    dsimp at hp
    subst W
    rfl

/-- Decompose a right observation patch by its dual image. -/
def rightObservationPatchEquivSigmaDualFiber (v : G.V) :
    RightObservationPatch (G := G) (r := r) v ≃
      (Σ W : RightDualFiber (G := G) (r := r) v,
        RightDualFiberPatch (G := G) (r := r) v W) where
  toFun p :=
    ⟨⟨rightObsDualImage v p, ⟨⟨p, rfl⟩⟩⟩, ⟨p, rfl⟩⟩
  invFun p := p.2.1
  left_inv p := by
    rfl
  right_inv p := by
    rcases p with ⟨⟨W, hW⟩, ⟨p, hp⟩⟩
    dsimp at hp
    subst W
    rfl

/-- Induced mass of a left observed dual image under the uniform observation distribution. -/
def leftDualFiberWeight {u : G.U}
    (W : LeftDualFiber (G := G) (r := r) u) : NNReal :=
  ∑ p : LeftDualFiberPatch (G := G) (r := r) u W,
    uniformObservationWeight
      (⟨W, p⟩ : (Σ W : LeftDualFiber (G := G) (r := r) u,
        LeftDualFiberPatch (G := G) (r := r) u W))

/-- Induced mass of a right observed dual image under the uniform observation distribution. -/
def rightDualFiberWeight {v : G.V}
    (W : RightDualFiber (G := G) (r := r) v) : NNReal :=
  ∑ p : RightDualFiberPatch (G := G) (r := r) v W,
    uniformObservationWeight
      (⟨W, p⟩ : (Σ W : RightDualFiber (G := G) (r := r) v,
        RightDualFiberPatch (G := G) (r := r) v W))

theorem leftDualFiberWeight_sum_eq_one
    (u : G.U) [Nonempty (LeftObservationPatch (G := G) (r := r) u)] :
    (∑ W : LeftDualFiber (G := G) (r := r) u,
        (leftDualFiberWeight (G := G) (r := r) W : ℝ)) = 1 := by
  classical
  have : Nonempty (Σ W : LeftDualFiber (G := G) (r := r) u,
      LeftDualFiberPatch (G := G) (r := r) u W) :=
    ⟨(leftObservationPatchEquivSigmaDualFiber (G := G) (r := r) u)
      (Classical.choice inferInstance)⟩
  have hdecomp :
      (∑ W : LeftDualFiber (G := G) (r := r) u,
          (leftDualFiberWeight (G := G) (r := r) W : ℝ)) =
        ∑ p : (Σ W : LeftDualFiber (G := G) (r := r) u,
          LeftDualFiberPatch (G := G) (r := r) u W),
          (uniformObservationWeight p : ℝ) := by
    simp [leftDualFiberWeight]
    rw [Fintype.sum_sigma]
  rw [hdecomp]
  exact uniformObservationWeight_sum_eq_one

theorem rightDualFiberWeight_sum_eq_one
    (v : G.V) [Nonempty (RightObservationPatch (G := G) (r := r) v)] :
    (∑ W : RightDualFiber (G := G) (r := r) v,
        (rightDualFiberWeight (G := G) (r := r) W : ℝ)) = 1 := by
  classical
  have : Nonempty (Σ W : RightDualFiber (G := G) (r := r) v,
      RightDualFiberPatch (G := G) (r := r) v W) :=
    ⟨(rightObservationPatchEquivSigmaDualFiber (G := G) (r := r) v)
      (Classical.choice inferInstance)⟩
  have hdecomp :
      (∑ W : RightDualFiber (G := G) (r := r) v,
          (rightDualFiberWeight (G := G) (r := r) W : ℝ)) =
        ∑ p : (Σ W : RightDualFiber (G := G) (r := r) v,
          RightDualFiberPatch (G := G) (r := r) v W),
          (uniformObservationWeight p : ℝ) := by
    simp [rightDualFiberWeight]
    rw [Fintype.sum_sigma]
  rw [hdecomp]
  exact uniformObservationWeight_sum_eq_one

/-- Dual-first same-fiber pair weight on left observations. -/
def leftFiberPairByDualWeight {u : G.U}
    (p : LeftFiberPairByDual (G := G) (r := r) u) : NNReal :=
  leftDualFiberWeight (G := G) (r := r) p.W *
    uniformObservationWeight p.p₁ *
      uniformObservationWeight p.p₂

/-- Dual-first same-fiber pair weight on right observations. -/
def rightFiberPairByDualWeight {v : G.V}
    (p : RightFiberPairByDual (G := G) (r := r) v) : NNReal :=
  rightDualFiberWeight (G := G) (r := r) p.W *
    uniformObservationWeight p.p₁ *
      uniformObservationWeight p.p₂

theorem leftFiberPairByDualWeight_sum_eq_one
    (u : G.U) [Nonempty (LeftObservationPatch (G := G) (r := r) u)] :
    (∑ p : LeftFiberPairByDual (G := G) (r := r) u,
        (leftFiberPairByDualWeight (G := G) (r := r) p : ℝ)) = 1 := by
  classical
  have hfiber :
      ∀ W : LeftDualFiber (G := G) (r := r) u,
        (∑ p : LeftDualFiberPatch (G := G) (r := r) u W,
          (uniformObservationWeight p : ℝ)) = 1 := by
    intro W
    exact uniformObservationWeight_sum_eq_one
  have hdecomp :
      (∑ p : LeftFiberPairByDual (G := G) (r := r) u,
          (leftFiberPairByDualWeight (G := G) (r := r) p : ℝ)) =
        ∑ p : (Σ W : LeftDualFiber (G := G) (r := r) u,
          LeftDualFiberPatch (G := G) (r := r) u W ×
            LeftDualFiberPatch (G := G) (r := r) u W),
          (leftDualFiberWeight (G := G) (r := r) p.1 : ℝ) *
            (uniformObservationWeight p.2.1 : ℝ) *
              (uniformObservationWeight p.2.2 : ℝ) := by
    exact Fintype.sum_equiv
      (LeftFiberPairByDual.equivSigma (G := G) (r := r) u)
      (fun p : LeftFiberPairByDual (G := G) (r := r) u =>
        (leftFiberPairByDualWeight (G := G) (r := r) p : ℝ))
      (fun p : (Σ W : LeftDualFiber (G := G) (r := r) u,
        LeftDualFiberPatch (G := G) (r := r) u W ×
          LeftDualFiberPatch (G := G) (r := r) u W) =>
        (leftDualFiberWeight (G := G) (r := r) p.1 : ℝ) *
          (uniformObservationWeight p.2.1 : ℝ) *
            (uniformObservationWeight p.2.2 : ℝ))
      (by intro p; rfl)
  rw [hdecomp, Fintype.sum_sigma]
  conv_rhs => rw [← leftDualFiberWeight_sum_eq_one (G := G) (r := r) u]
  apply Finset.sum_congr rfl
  intro W _hW
  rw [Fintype.sum_prod_type]
  calc
    ∑ x : LeftDualFiberPatch (G := G) (r := r) u W,
        ∑ y : LeftDualFiberPatch (G := G) (r := r) u W,
          (leftDualFiberWeight (G := G) (r := r) W : ℝ) *
            (uniformObservationWeight x : ℝ) * (uniformObservationWeight y : ℝ)
      =
        ∑ x : LeftDualFiberPatch (G := G) (r := r) u W,
          (leftDualFiberWeight (G := G) (r := r) W : ℝ) *
            (uniformObservationWeight x : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [← Finset.mul_sum, hfiber W]
          ring
    _ = (leftDualFiberWeight (G := G) (r := r) W : ℝ) := by
          rw [← Finset.mul_sum, hfiber W]
          ring

theorem rightFiberPairByDualWeight_sum_eq_one
    (v : G.V) [Nonempty (RightObservationPatch (G := G) (r := r) v)] :
    (∑ p : RightFiberPairByDual (G := G) (r := r) v,
        (rightFiberPairByDualWeight (G := G) (r := r) p : ℝ)) = 1 := by
  classical
  have hfiber :
      ∀ W : RightDualFiber (G := G) (r := r) v,
        (∑ p : RightDualFiberPatch (G := G) (r := r) v W,
          (uniformObservationWeight p : ℝ)) = 1 := by
    intro W
    exact uniformObservationWeight_sum_eq_one
  have hdecomp :
      (∑ p : RightFiberPairByDual (G := G) (r := r) v,
          (rightFiberPairByDualWeight (G := G) (r := r) p : ℝ)) =
        ∑ p : (Σ W : RightDualFiber (G := G) (r := r) v,
          RightDualFiberPatch (G := G) (r := r) v W ×
            RightDualFiberPatch (G := G) (r := r) v W),
          (rightDualFiberWeight (G := G) (r := r) p.1 : ℝ) *
            (uniformObservationWeight p.2.1 : ℝ) *
              (uniformObservationWeight p.2.2 : ℝ) := by
    exact Fintype.sum_equiv
      (RightFiberPairByDual.equivSigma (G := G) (r := r) v)
      (fun p : RightFiberPairByDual (G := G) (r := r) v =>
        (rightFiberPairByDualWeight (G := G) (r := r) p : ℝ))
      (fun p : (Σ W : RightDualFiber (G := G) (r := r) v,
        RightDualFiberPatch (G := G) (r := r) v W ×
          RightDualFiberPatch (G := G) (r := r) v W) =>
        (rightDualFiberWeight (G := G) (r := r) p.1 : ℝ) *
          (uniformObservationWeight p.2.1 : ℝ) *
            (uniformObservationWeight p.2.2 : ℝ))
      (by intro p; rfl)
  rw [hdecomp, Fintype.sum_sigma]
  conv_rhs => rw [← rightDualFiberWeight_sum_eq_one (G := G) (r := r) v]
  apply Finset.sum_congr rfl
  intro W _hW
  rw [Fintype.sum_prod_type]
  calc
    ∑ x : RightDualFiberPatch (G := G) (r := r) v W,
        ∑ y : RightDualFiberPatch (G := G) (r := r) v W,
          (rightDualFiberWeight (G := G) (r := r) W : ℝ) *
            (uniformObservationWeight x : ℝ) * (uniformObservationWeight y : ℝ)
      =
        ∑ x : RightDualFiberPatch (G := G) (r := r) v W,
          (rightDualFiberWeight (G := G) (r := r) W : ℝ) *
            (uniformObservationWeight x : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [← Finset.mul_sum, hfiber W]
          ring
    _ = (rightDualFiberWeight (G := G) (r := r) W : ℝ) := by
          rw [← Finset.mul_sum, hfiber W]
          ring

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
