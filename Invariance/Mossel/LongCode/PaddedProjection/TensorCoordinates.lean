import Invariance.Mossel.LongCode.PaddedProjection.MISTBridge
import Invariance.Mossel.Ensemble.CompleteTensorPower

/-!
# Tensor coordinates for padded projection blocks

The common padded projection endpoints are single coordinates of the product space to which Mossel's
theorem is applied, but each is itself a product of `D + 1` q-ary long-code coordinates. This file
gives the equivalences `projectionCommonPaddedBlockRightTensorEquiv` and
`projectionCommonPaddedBlockLeftTensorEquiv` with the tensor power `[q]^(D+1)`, and shows that the
right marginal of a (square-padded or common-padded) projection block is uniform on the true right
coordinate times independent uniform padding.
-/

namespace Invariance.Mossel

open UniqueGames
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

section RightMarginals

variable {X₁ Y₁ X₂ Y₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

/--
The right marginal of a tensor product of pair laws is the product of the
right marginals, in expectation form.
-/
theorem pairTensorMass_rightAvg_pair
    (p : FiniteProbabilityMass (X₁ × Y₁))
    (r : FiniteProbabilityMass (X₂ × Y₂))
    (H : Y₁ × Y₂ → ℝ) :
    (pairTensorMass p r).rightAvg H =
      (marginalRight p).avg
        (fun y₁ : Y₁ => (marginalRight r).avg (fun y₂ : Y₂ => H (y₁, y₂))) := by
  unfold Probability.FiniteProbabilityMass.rightAvg
  rw [pairTensorMass_avg]
  calc
    (p.prod r).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => H (z.1.2, z.2.2))
        =
      p.avg
        (fun z₁ : X₁ × Y₁ =>
          r.avg (fun z₂ : X₂ × Y₂ => H (z₁.2, z₂.2))) := by
        exact Probability.FiniteProbabilityMass.prod_avg p r
          (fun z₁ : X₁ × Y₁ => fun z₂ : X₂ × Y₂ => H (z₁.2, z₂.2))
    _ =
      (marginalRight p).avg
        (fun y₁ : Y₁ => (marginalRight r).avg (fun y₂ : Y₂ => H (y₁, y₂))) := by
        rw [marginalRight_avg]
        refine congrArg (p.avg) ?_
        funext z₁
        rw [marginalRight_avg]

end RightMarginals

/-- The right coordinate of a projection block is uniform. -/
theorem projectionBlockJointMass_rightMarginal_avg_eq_uniform
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (H : LongCodeValue q → ℝ) :
    (marginalRight (projectionBlockJointMass q m ρ hρ)).avg H =
      (uniformMass (LongCodeValue q)).avg H := by
  classical
  unfold marginalRight Probability.FiniteProbabilityMass.avg projectionBlockJointMass uniformMass
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  calc
    (∑ y : LongCodeValue q,
        (∑ x : LongCodePoint q m,
            ((1 : ℝ) / q) *
              longCodeKernel (q := q) (R := m) ρ
                (longCodeConstPoint (q := q) (R := m) y) x) *
          H y)
        =
      ∑ y : LongCodeValue q, ((1 : ℝ) / q) * H y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [← Finset.mul_sum]
        rw [sum_longCodeKernel_eq_one (q := q) (R := m) ρ
          (longCodeConstPoint (q := q) (R := m) y)]
        ring
    _ =
      ∑ y : LongCodeValue q,
        ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) * H y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        simp [LongCodeValue, ZMod.card, one_div]

/--
The right marginal of the square-padded projection block factors as a uniform
true right coordinate times independent uniform right padding.
-/
theorem projectionBlockSquarePadJointMass_rightMarginal_avg_eq_uniformProduct
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (H : ProjectionPaddedBlockRight q D → ℝ) :
    (projectionBlockSquarePadJointMass q m D ρ hρ).rightAvg H =
      (uniformMass (LongCodeValue q)).avg
        (fun y : LongCodeValue q =>
          (uniformMass (LongCodePoint q D)).avg
            (fun pad : LongCodePoint q D => H (y, pad))) := by
  unfold projectionBlockSquarePadJointMass projectionBlockPaddingMass
  rw [pairTensorMass_rightAvg_pair]
  rw [projectionBlockJointMass_rightMarginal_avg_eq_uniform (q := q) (m := m) hρ]
  refine congrArg ((uniformMass (LongCodeValue q)).avg) ?_
  funext y
  unfold Probability.FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro pad _hpad
  rw [marginalRight_independentPairMass_weight]

/--
The common-endpoint reindexing only changes the left side, so the common
square-padded right marginal has the same uniform true-coordinate/padding
factorization.
-/
theorem projectionBlockCommonSquarePadJointMass_rightMarginal_avg_eq_uniformProduct
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hmD : m ≤ D) (H : ProjectionCommonPaddedBlockRight q D → ℝ) :
    (projectionBlockCommonSquarePadJointMass q m D ρ hρ hmD).rightAvg H =
      (uniformMass (LongCodeValue q)).avg
        (fun y : LongCodeValue q =>
          (uniformMass (LongCodePoint q D)).avg
            (fun pad : LongCodePoint q D => H (y, pad))) := by
  unfold projectionBlockCommonSquarePadJointMass
  rw [rightAvg_reindexPairEquiv]
  exact projectionBlockSquarePadJointMass_rightMarginal_avg_eq_uniformProduct
    (q := q) (m := m) (D := D) hρ H

/--
The common padded right block is exactly one true right coordinate followed by
`D` padding coordinates, i.e. a nonempty tensor power of `LongCodeValue q` of
length `D + 1`.
-/
def projectionCommonPaddedBlockRightTensorEquiv
    (q D : ℕ) [NeZero q] :
    ProjectionCommonPaddedBlockRight q D ≃
      NonemptyTensorPowerType (LongCodeValue q) D :=
  (piFinSuccEquiv (fun _ : Fin (D + 1) => LongCodeValue q)).symm.trans
    (nonemptyTensorPowerFinEquiv (LongCodeValue q) D).symm

@[simp]
theorem nonemptyTensorPowerFinEquiv_projectionCommonPaddedBlockRightTensorEquiv
    {q D : ℕ} [NeZero q] (y : ProjectionCommonPaddedBlockRight q D) :
    nonemptyTensorPowerFinEquiv (LongCodeValue q) D
        (projectionCommonPaddedBlockRightTensorEquiv q D y)
      =
    Fin.cons (projectionPaddedBlockRightCore y) y.2 := by
  simp [projectionCommonPaddedBlockRightTensorEquiv, piFinSuccEquiv,
    projectionPaddedBlockRightCore]

@[simp]
theorem projectionCommonPaddedBlockRightTensorEquiv_core
    {q D : ℕ} [NeZero q] (y : ProjectionCommonPaddedBlockRight q D) :
    (nonemptyTensorPowerFinEquiv (LongCodeValue q) D
        (projectionCommonPaddedBlockRightTensorEquiv q D y)) 0 =
      projectionPaddedBlockRightCore y := by
  simp

@[simp]
theorem projectionCommonPaddedBlockRightTensorEquiv_padding
    {q D : ℕ} [NeZero q] (y : ProjectionCommonPaddedBlockRight q D)
    (i : Fin D) :
    (nonemptyTensorPowerFinEquiv (LongCodeValue q) D
        (projectionCommonPaddedBlockRightTensorEquiv q D y)) i.succ =
      y.2 i := by
  simp

/--
The common padded left block is also a `(D+1)`-coordinate tensor power.  The
ignored right-answer padding coordinate is placed first; the `D` left
coordinates occupy the successor indices.
-/
def projectionCommonPaddedBlockLeftTensorEquiv
    (q D : ℕ) [NeZero q] :
    ProjectionCommonPaddedBlockLeft q D ≃
      NonemptyTensorPowerType (LongCodeValue q) D :=
  (Equiv.prodComm (LongCodePoint q D) (LongCodeValue q)).trans
    (projectionCommonPaddedBlockRightTensorEquiv q D)

@[simp]
theorem nonemptyTensorPowerFinEquiv_projectionCommonPaddedBlockLeftTensorEquiv
    {q D : ℕ} [NeZero q] (x : ProjectionCommonPaddedBlockLeft q D) :
    nonemptyTensorPowerFinEquiv (LongCodeValue q) D
        (projectionCommonPaddedBlockLeftTensorEquiv q D x)
      =
    Fin.cons x.2 x.1 := by
  simp [projectionCommonPaddedBlockLeftTensorEquiv, projectionPaddedBlockRightCore]

@[simp]
theorem projectionCommonPaddedBlockLeftTensorEquiv_padding
    {q D : ℕ} [NeZero q] (x : ProjectionCommonPaddedBlockLeft q D) :
    (nonemptyTensorPowerFinEquiv (LongCodeValue q) D
        (projectionCommonPaddedBlockLeftTensorEquiv q D x)) 0 =
      x.2 := by
  simp

@[simp]
theorem projectionCommonPaddedBlockLeftTensorEquiv_core
    {q D : ℕ} [NeZero q] (x : ProjectionCommonPaddedBlockLeft q D)
    (i : Fin D) :
    (nonemptyTensorPowerFinEquiv (LongCodeValue q) D
        (projectionCommonPaddedBlockLeftTensorEquiv q D x)) i.succ =
      x.1 i := by
  simp

end FiniteProbabilityMass

end

end Invariance.Mossel
