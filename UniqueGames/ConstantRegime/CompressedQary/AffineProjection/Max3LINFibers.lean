import Grassmann.BilinearForms.Games.FiberRefinement
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Max3LIN
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterEdgeBridge

/-!
# Binary fiber coordinates for repeated Max-3LIN projection games

The three affine projections in the Max-3LIN outer game have one-dimensional
binary fibers.  This file gives explicit coordinates for those fibers,
assembles them through honest edge parallel repetition, and consumes the
binary fiber-refinement theorem to obtain an exactly two-to-one split view.

This is only the fiber-trivialization part of the repeated-game construction.
The complementary coordinate need not be constant across incidences sharing
a variable, so no coorientation or refined-view completeness claim is made.
-/

namespace UniqueGames.ConstantRegime

open Grassmann.BilinearForms
open Grassmann.BilinearForms
open Games

noncomputable section

namespace Max3LINInstance

/-- Fiber coordinates for the first projection: retain the second input bit. -/
def firstProjFiberEquiv :
    AffineLabelSpace 2 2 ≃ AffineLabelSpace 2 1 × Boolean.F2 where
  toFun x := (firstProj.eval x, x 1)
  invFun az := fun i => if i = 0 then az.1 0 else az.2
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv az := by
    apply Prod.ext
    · ext i
      fin_cases i
      simp
    · simp

/-- Fiber coordinates for the second projection: retain the first input bit. -/
def secondProjFiberEquiv :
    AffineLabelSpace 2 2 ≃ AffineLabelSpace 2 1 × Boolean.F2 where
  toFun x := (secondProj.eval x, x 0)
  invFun az := fun i => if i = 0 then az.2 else az.1 0
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv az := by
    apply Prod.ext
    · ext i
      fin_cases i
      simp
    · simp

/-- Fiber coordinates for the affine third projection: retain the second
input bit and solve uniquely for the first. -/
def thirdProjFiberEquiv (rhs : Boolean.F2) :
    AffineLabelSpace 2 2 ≃ AffineLabelSpace 2 1 × Boolean.F2 where
  toFun x := ((thirdProj rhs).eval x, x 1)
  invFun az := fun i => if i = 0 then az.1 0 - az.2 - rhs else az.2
  left_inv x := by
    funext i
    fin_cases i
    · simp
      ring
    · simp
  right_inv az := by
    apply Prod.ext
    · ext i
      fin_cases i
      simp
      ring
    · simp

/-- Fiber coordinates for the projection carried by a concrete Max-3LIN
incidence. -/
def edgeProjFiberEquiv (I : Max3LINInstance) (e : I.Eq) (k : Fin 3) :
    AffineLabelSpace 2 2 ≃ AffineLabelSpace 2 1 × Boolean.F2 :=
  if k = 0 then firstProjFiberEquiv
  else if k = 1 then secondProjFiberEquiv
  else thirdProjFiberEquiv (I.rhs e)

/-- The first fiber coordinate is exactly the incidence projection. -/
theorem edgeProjFiberEquiv_fst (I : Max3LINInstance)
    (e : I.Eq) (k : Fin 3) (x : AffineLabelSpace 2 2) :
    (edgeProjFiberEquiv I e k x).1 = (I.edgeProj e k).eval x := by
  fin_cases k <;> rfl

/-- On the honest label induced by an assignment, the complementary
coordinate records another variable of the equation.  In particular it is
not determined by the visible variable at a general incidence star. -/
theorem edgeProjFiberEquiv_snd_localLabelOfAssignment
    (I : Max3LINInstance) (sigma : I.Assignment) (e : I.Eq) :
    (edgeProjFiberEquiv I e 0 (I.localLabelOfAssignment sigma e)).2 =
        sigma (I.x1 e) ∧
      (edgeProjFiberEquiv I e 1 (I.localLabelOfAssignment sigma e)).2 =
        sigma (I.x0 e) ∧
      (edgeProjFiberEquiv I e 2 (I.localLabelOfAssignment sigma e)).2 =
        sigma (I.x1 e) := by
  simp [edgeProjFiberEquiv, firstProjFiberEquiv, secondProjFiberEquiv,
    thirdProjFiberEquiv, localLabelOfAssignment]

/-- Coordinatewise fiber coordinates on an honest repeated hidden-edge
sample. -/
def parallelRepeatFiberEquiv (I : Max3LINInstance) {n : ℕ}
    (es : Fin n → I.Eq × Fin 3) :
    (Fin n → AffineLabelSpace 2 2) ≃
      (Fin n → AffineLabelSpace 2 1) × (Fin n → Boolean.F2) where
  toFun xs :=
    (fun i => (edgeProjFiberEquiv I (es i).1 (es i).2 (xs i)).1,
      fun i => (edgeProjFiberEquiv I (es i).1 (es i).2 (xs i)).2)
  invFun az := fun i =>
    (edgeProjFiberEquiv I (es i).1 (es i).2).symm (az.1 i, az.2 i)
  left_inv xs := by
    funext i
    exact (edgeProjFiberEquiv I (es i).1 (es i).2).left_inv (xs i)
  right_inv az := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst
        ((edgeProjFiberEquiv I (es i).1 (es i).2).apply_symm_apply
          (az.1 i, az.2 i))
    · funext i
      exact congrArg Prod.snd
        ((edgeProjFiberEquiv I (es i).1 (es i).2).apply_symm_apply
          (az.1 i, az.2 i))

/-- The first component of the repeated fiber equivalence is exactly the
honest repeated-game projection. -/
theorem parallelRepeatFiberEquiv_fst (I : Max3LINInstance) [Nonempty I.Eq]
    {n : ℕ} (es : Fin n → I.Eq × Fin 3)
    (xs : Fin n → AffineLabelSpace 2 2) :
    ((I.toAffineProjectionOuter.toEdgeProjectionGame.parallelRepeat n).proj es xs) =
      (parallelRepeatFiberEquiv I es xs).1 := by
  funext i
  exact (edgeProjFiberEquiv_fst I (es i).1 (es i).2 (xs i)).symm

/-- **Concrete repeated-game consumer.**  Refining the explicit repeated
Max-3LIN fiber coordinates by any binary affine-line direction gives an
exactly two-to-one projection game. -/
theorem parallelRepeat_refinedSplitView_isTwoToOne
    (I : Max3LINInstance) [Nonempty I.Eq]
    {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (direction :
      (Fin n → I.Eq × Fin 3) → J →
        (Fin n → AffineLabelSpace 2 1) → NonzeroVector n)
    (reference : NonzeroVector n) :
    ((I.toAffineProjectionOuter.toEdgeProjectionGame.parallelRepeat n).refinedSplitView J
      ((Fin n → Boolean.F2) ⧸ (binaryDirectionLine reference).carrier)
      (Grassmann.BilinearForms.BinaryFiberRefinement.refinement
        (I.toAffineProjectionOuter.toEdgeProjectionGame.parallelRepeat n)
        (parallelRepeatFiberEquiv I) direction reference)).IsDToOne 2 := by
  exact Grassmann.BilinearForms.BinaryFiberRefinement.refinedSplitView_isTwoToOne
    (I.toAffineProjectionOuter.toEdgeProjectionGame.parallelRepeat n)
    (parallelRepeatFiberEquiv I)
    (parallelRepeatFiberEquiv_fst I)
    direction reference

end Max3LINInstance

end

end UniqueGames.ConstantRegime
