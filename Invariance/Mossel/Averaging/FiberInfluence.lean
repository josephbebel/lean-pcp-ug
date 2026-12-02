import Invariance.Mossel.MIST.Recursive.ProductInfluence

/-!
# Fiber averaging and coordinate influence

This file proves the exact finite identity used in Lemma 6.7 of Mossel, "Gaussian bounds for
noise correlation of functions" (the averaging lemma): replacing a function on `Base × Fiber` by
its fiber conditional expectation has squared `L2` error equal to the coordinate influence.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base Fiber : Type*}

/--
Fiber conditional expectation, viewed as a replacement on `Base × Fiber`.
For each base point, the replacement is constant along the fiber.
-/
def fiberAverageReplacement [Fintype Fiber]
    (Pfiber : FiniteProbabilityMass Fiber) (f : Base × Fiber → ℝ) :
    Base × Fiber → ℝ :=
  fun z => Pfiber.avg fun a : Fiber => f (z.1, a)

/-- Fiber averaging preserves `[0,1]`-valuedness. -/
theorem fiberAverageReplacement_mem_Icc [Fintype Fiber]
    (Pfiber : FiniteProbabilityMass Fiber) (f : Base × Fiber → ℝ)
    (hf : ∀ z : Base × Fiber, 0 ≤ f z ∧ f z ≤ 1) :
    ∀ z : Base × Fiber,
      0 ≤ fiberAverageReplacement Pfiber f z ∧
        fiberAverageReplacement Pfiber f z ≤ 1 := by
  intro z
  constructor
  · exact Pfiber.avg_nonneg fun a : Fiber => (hf (z.1, a)).1
  · exact avg_le_const_of_pointwise Pfiber fun a : Fiber => (hf (z.1, a)).2

/--
The one-coordinate conditional-expectation replacement error is exactly the
coordinate influence.

This is the step in the proof of Mossel's Lemma 6.7 where `Inf_i(f_j) ≤ ε` gives
`E[(f_j - g_j)^2] ≤ ε` for the function `g_j` averaged over coordinate `i`.
-/
theorem secondMoment_sub_fiberAverageReplacement_eq_coordinateInfluence
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (f : Base × Fiber → ℝ) :
    (productMass Pbase Pfiber).secondMoment
      (fun z : Base × Fiber => f z - fiberAverageReplacement Pfiber f z)
      = coordinateInfluence Pbase Pfiber f := by
  calc
    (productMass Pbase Pfiber).secondMoment
        (fun z : Base × Fiber => f z - fiberAverageReplacement Pfiber f z)
        =
      Pbase.avg fun b : Base =>
        Pfiber.avg fun a : Fiber =>
          (f (b, a) - Pfiber.avg (fun a' : Fiber => f (b, a'))) ^ (2 : ℕ) := by
        rw [Probability.FiniteProbabilityMass.secondMoment, productMass_avg]
        rfl
    _ = Pbase.avg fun b : Base =>
        variance Pfiber (fun a : Fiber => f (b, a)) := by
        refine congrArg Pbase.avg ?_
        funext b
        rw [variance_eq_avg_sq_sub_avg]
    _ = coordinateInfluence Pbase Pfiber f := by
        rfl

/--
If the coordinate influence is at most `ε`, the squared fiber-averaging error is at most `ε`,
as needed in the proof of Mossel's Lemma 6.7.
-/
theorem secondMoment_sub_fiberAverageReplacement_le_of_coordinateInfluence_le
    [Fintype Base] [Fintype Fiber]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber}
    {f : Base × Fiber → ℝ} {η : ℝ}
    (hη : coordinateInfluence Pbase Pfiber f ≤ η) :
    (productMass Pbase Pfiber).secondMoment
      (fun z : Base × Fiber => f z - fiberAverageReplacement Pfiber f z)
      ≤ η := by
  rw [secondMoment_sub_fiberAverageReplacement_eq_coordinateInfluence]
  exact hη

end FiniteProbabilityMass

end

end Invariance.Mossel
