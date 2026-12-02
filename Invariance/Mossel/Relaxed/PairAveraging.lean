import Invariance.Mossel.Relaxed.PaperSelection
import Invariance.Mossel.Truncation.MomentTail

/-!
# One-coordinate left/right averaging for the relaxed Majority Is Stablest bound

The averaging lemmas of `Invariance.Mossel.Averaging.BaseFiber` handle a family of functions
`J → Base × A → ℝ` on a single alphabet `A`. In the two-function Majority Is Stablest setting
the two functions live on possibly different alphabets `X` and `Y`, correlated through a law on
`X × Y`. This file proves the corresponding one-coordinate estimate for two functions on a
product of a base law and one correlated `X × Y` coordinate: if one of the two functions has
coordinate influence at most `η`, averaging that coordinate in both functions changes the
product expectation by at most `√η`. It then specializes this to the head coordinate of a
tensor pair (`abs_pairAvg_pairTensorMass_sub_headAverage_le_sqrt_of_minInfluence`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base X Y : Type*}
variable [Fintype Base] [Fintype X] [Fintype Y]

/-- `FiniteProbabilityMass.prod` and `productMass` have the same averages. -/
theorem prod_avg_eq_productMass_avg
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass X)
    (F : Base × X → ℝ) :
    (Pbase.prod Pfiber).avg F = (productMass Pbase Pfiber).avg F := by
  rfl

/-- Swapping the two coordinates of a product mass preserves expectation. -/
theorem productMass_swap_avg
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass X)
    (F : X × Base → ℝ) :
    (productMass Pfiber Pbase).avg F =
      (productMass Pbase Pfiber).avg (fun z : Base × X => F (z.2, z.1)) := by
  unfold productMass Probability.FiniteProbabilityMass.avg
  calc
    (∑ z : X × Base, Pfiber.weight z.1 * Pbase.weight z.2 * F z)
        =
      ∑ x : X, ∑ b : Base, Pfiber.weight x * Pbase.weight b * F (x, b) := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ b : Base, ∑ x : X, Pbase.weight b * Pfiber.weight x * F (x, b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        refine Finset.sum_congr rfl ?_
        intro x _hx
        ring
    _ =
      ∑ z : Base × X,
        Pbase.weight z.1 * Pfiber.weight z.2 * F (z.2, z.1) := by
        rw [Fintype.sum_prod_type]

/-- Left factor lifted to a base plus correlated `X × Y` coordinate. -/
def pairFiberLeftFactor (f : Base × X → ℝ) :
    Base × (X × Y) → ℝ :=
  fun z => f (z.1, z.2.1)

/-- Right factor lifted to a base plus correlated `X × Y` coordinate. -/
def pairFiberRightFactor (g : Base × Y → ℝ) :
    Base × (X × Y) → ℝ :=
  fun z => g (z.1, z.2.2)

/-- Left factor after averaging the `X` coordinate under the left marginal of `Pxy`. -/
def pairFiberLeftAverageFactor
    (Pxy : FiniteProbabilityMass (X × Y)) (f : Base × X → ℝ) :
    Base × (X × Y) → ℝ :=
  fun z => (marginalLeft Pxy).avg fun x : X => f (z.1, x)

/-- Right factor after averaging the `Y` coordinate under the right marginal of `Pxy`. -/
def pairFiberRightAverageFactor
    (Pxy : FiniteProbabilityMass (X × Y)) (g : Base × Y → ℝ) :
    Base × (X × Y) → ℝ :=
  fun z => (marginalRight Pxy).avg fun y : Y => g (z.1, y)

omit [Fintype Base] in
theorem pairFiberLeftAverageFactor_mem_Icc
    (Pxy : FiniteProbabilityMass (X × Y)) (f : Base × X → ℝ)
    (hf : ∀ z : Base × X, 0 ≤ f z ∧ f z ≤ 1) :
    ∀ z : Base × (X × Y),
      0 ≤ pairFiberLeftAverageFactor Pxy f z ∧
        pairFiberLeftAverageFactor Pxy f z ≤ 1 := by
  intro z
  exact avg_mem_Icc_of_mem_Icc (marginalLeft Pxy)
    (fun x : X => hf (z.1, x))

omit [Fintype Base] in
theorem pairFiberRightAverageFactor_mem_Icc
    (Pxy : FiniteProbabilityMass (X × Y)) (g : Base × Y → ℝ)
    (hg : ∀ z : Base × Y, 0 ≤ g z ∧ g z ≤ 1) :
    ∀ z : Base × (X × Y),
      0 ≤ pairFiberRightAverageFactor Pxy g z ∧
        pairFiberRightAverageFactor Pxy g z ≤ 1 := by
  intro z
  exact avg_mem_Icc_of_mem_Icc (marginalRight Pxy)
    (fun y : Y => hg (z.1, y))

/-- The left fiber-averaging `L²` error is the left coordinate influence. -/
theorem pairFiberLeft_secondMoment_sub_average_eq_coordinateInfluence
    (Pbase : FiniteProbabilityMass Base)
    (Pxy : FiniteProbabilityMass (X × Y))
    (f : Base × X → ℝ) :
    (productMass Pbase Pxy).secondMoment
      (fun z : Base × (X × Y) =>
        pairFiberLeftFactor (Y := Y) f z -
          pairFiberLeftAverageFactor Pxy f z)
      =
    coordinateInfluence Pbase (marginalLeft Pxy) f := by
  rw [Probability.FiniteProbabilityMass.secondMoment, productMass_avg]
  unfold coordinateInfluence fiberVariance
  refine congrArg Pbase.avg ?_
  funext b
  let μ : ℝ := (marginalLeft Pxy).avg fun x : X => f (b, x)
  calc
    Pxy.avg
        (fun a : X × Y =>
          (pairFiberLeftFactor (Y := Y) f (b, a) -
              pairFiberLeftAverageFactor Pxy f (b, a)) ^ (2 : ℕ))
        =
      Pxy.avg (fun a : X × Y => (f (b, a.1) - μ) ^ (2 : ℕ)) := by
        rfl
    _ =
      (marginalLeft Pxy).avg (fun x : X => (f (b, x) - μ) ^ (2 : ℕ)) := by
        rw [marginalLeft_avg]
    _ = variance (marginalLeft Pxy) (fun x : X => f (b, x)) := by
        dsimp [μ]
        rw [variance_eq_avg_sq_sub_avg]

/-- The right fiber-averaging `L²` error is the right coordinate influence. -/
theorem pairFiberRight_secondMoment_sub_average_eq_coordinateInfluence
    (Pbase : FiniteProbabilityMass Base)
    (Pxy : FiniteProbabilityMass (X × Y))
    (g : Base × Y → ℝ) :
    (productMass Pbase Pxy).secondMoment
      (fun z : Base × (X × Y) =>
        pairFiberRightFactor (X := X) g z -
          pairFiberRightAverageFactor Pxy g z)
      =
    coordinateInfluence Pbase (marginalRight Pxy) g := by
  rw [Probability.FiniteProbabilityMass.secondMoment, productMass_avg]
  unfold coordinateInfluence fiberVariance
  refine congrArg Pbase.avg ?_
  funext b
  let μ : ℝ := (marginalRight Pxy).avg fun y : Y => g (b, y)
  calc
    Pxy.avg
        (fun a : X × Y =>
          (pairFiberRightFactor (X := X) g (b, a) -
              pairFiberRightAverageFactor Pxy g (b, a)) ^ (2 : ℕ))
        =
      Pxy.avg (fun a : X × Y => (g (b, a.2) - μ) ^ (2 : ℕ)) := by
        rfl
    _ =
      (marginalRight Pxy).avg (fun y : Y => (g (b, y) - μ) ^ (2 : ℕ)) := by
        rw [marginalRight_avg]
    _ = variance (marginalRight Pxy) (fun y : Y => g (b, y)) := by
        dsimp [μ]
        rw [variance_eq_avg_sq_sub_avg]

theorem avg_pairFiberLeftAverage_mul_right_eq_avg_bothAverage
    (Pbase : FiniteProbabilityMass Base)
    (Pxy : FiniteProbabilityMass (X × Y))
    (f : Base × X → ℝ) (g : Base × Y → ℝ) :
    (productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftAverageFactor Pxy f z *
            pairFiberRightFactor (X := X) g z)
      =
    (productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftAverageFactor Pxy f z *
            pairFiberRightAverageFactor Pxy g z) := by
  rw [productMass_avg, productMass_avg]
  refine congrArg Pbase.avg ?_
  funext b
  let c : ℝ := (marginalLeft Pxy).avg fun x : X => f (b, x)
  let ν : ℝ := (marginalRight Pxy).avg fun y : Y => g (b, y)
  calc
    Pxy.avg
        (fun a : X × Y =>
          pairFiberLeftAverageFactor Pxy f (b, a) *
            pairFiberRightFactor (X := X) g (b, a))
        =
      Pxy.avg (fun a : X × Y => c * g (b, a.2)) := by
        rfl
    _ = c * Pxy.avg (fun a : X × Y => g (b, a.2)) := by
        rw [avg_const_mul_left]
    _ = c * ν := by
        rw [← marginalRight_avg Pxy (fun y : Y => g (b, y))]
    _ =
      Pxy.avg (fun _a : X × Y => c * ν) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
    _ =
      Pxy.avg
        (fun a : X × Y =>
          pairFiberLeftAverageFactor Pxy f (b, a) *
            pairFiberRightAverageFactor Pxy g (b, a)) := by
        rfl

theorem avg_left_mul_pairFiberRightAverage_eq_avg_bothAverage
    (Pbase : FiniteProbabilityMass Base)
    (Pxy : FiniteProbabilityMass (X × Y))
    (f : Base × X → ℝ) (g : Base × Y → ℝ) :
    (productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftFactor (Y := Y) f z *
            pairFiberRightAverageFactor Pxy g z)
      =
    (productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftAverageFactor Pxy f z *
            pairFiberRightAverageFactor Pxy g z) := by
  rw [productMass_avg, productMass_avg]
  refine congrArg Pbase.avg ?_
  funext b
  let μ : ℝ := (marginalLeft Pxy).avg fun x : X => f (b, x)
  let c : ℝ := (marginalRight Pxy).avg fun y : Y => g (b, y)
  calc
    Pxy.avg
        (fun a : X × Y =>
          pairFiberLeftFactor (Y := Y) f (b, a) *
            pairFiberRightAverageFactor Pxy g (b, a))
        =
      Pxy.avg (fun a : X × Y => f (b, a.1) * c) := by
        rfl
    _ = Pxy.avg (fun a : X × Y => f (b, a.1)) * c := by
        rw [avg_mul_const]
    _ = μ * c := by
        rw [← marginalLeft_avg Pxy (fun x : X => f (b, x))]
    _ =
      Pxy.avg (fun _a : X × Y => μ * c) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
    _ =
      Pxy.avg
        (fun a : X × Y =>
          pairFiberLeftAverageFactor Pxy f (b, a) *
            pairFiberRightAverageFactor Pxy g (b, a)) := by
        rfl

/--
One-coordinate averaging for a left/right pair: if `g` is `[0,1]`-valued and the coordinate
influence of `f` is at most `η`, replacing both factors by their coordinate averages changes the
product expectation by at most `√η`.
-/
theorem abs_avg_pairFiberProduct_sub_avg_bothAverage_le_sqrt_of_leftInfluence
    (Pbase : FiniteProbabilityMass Base)
    (Pxy : FiniteProbabilityMass (X × Y))
    (f : Base × X → ℝ) (g : Base × Y → ℝ)
    (hg : ∀ z : Base × Y, 0 ≤ g z ∧ g z ≤ 1)
    {η : ℝ}
    (hη : coordinateInfluence Pbase (marginalLeft Pxy) f ≤ η) :
    |(productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftFactor (Y := Y) f z *
            pairFiberRightFactor (X := X) g z) -
      (productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftAverageFactor Pxy f z *
            pairFiberRightAverageFactor Pxy g z)|
      ≤ Real.sqrt η := by
  let prob := productMass Pbase Pxy
  let left := pairFiberLeftFactor (Y := Y) f
  let leftAvg := pairFiberLeftAverageFactor Pxy f
  let right := pairFiberRightFactor (X := X) g
  let rightAvg := pairFiberRightAverageFactor Pxy g
  have hright_avg :
      prob.avg (fun z : Base × (X × Y) => leftAvg z * right z) =
        prob.avg (fun z : Base × (X × Y) => leftAvg z * rightAvg z) := by
    simpa [prob, leftAvg, right, rightAvg] using
      avg_pairFiberLeftAverage_mul_right_eq_avg_bothAverage Pbase Pxy f g
  have hdiff :
      prob.avg (fun z : Base × (X × Y) => left z * right z) -
          prob.avg (fun z : Base × (X × Y) => leftAvg z * rightAvg z)
        =
      prob.avg (fun z : Base × (X × Y) => (left z - leftAvg z) * right z) := by
    calc
      prob.avg (fun z : Base × (X × Y) => left z * right z) -
          prob.avg (fun z : Base × (X × Y) => leftAvg z * rightAvg z)
          =
        prob.avg (fun z : Base × (X × Y) => left z * right z) -
          prob.avg (fun z : Base × (X × Y) => leftAvg z * right z) := by
          rw [hright_avg]
      _ =
        prob.avg
          (fun z : Base × (X × Y) =>
            left z * right z - leftAvg z * right z) := by
          rw [avg_sub]
      _ =
        prob.avg (fun z : Base × (X × Y) => (left z - leftAvg z) * right z) := by
          congr
          ext z
          ring
  rw [hdiff]
  have habs :=
    abs_avg_le_avg_abs prob
      (fun z : Base × (X × Y) => (left z - leftAvg z) * right z)
  have hpoint :
      ∀ z : Base × (X × Y),
        |(left z - leftAvg z) * right z| ≤ |left z - leftAvg z| := by
    intro z
    have hright_abs : |right z| ≤ 1 := by
      have hz := hg (z.1, z.2.2)
      have hright_nonneg : 0 ≤ right z := by
        simpa [right, pairFiberRightFactor] using hz.1
      have hright_le : right z ≤ 1 := by
        simpa [right, pairFiberRightFactor] using hz.2
      exact abs_le.mpr ⟨by linarith, hright_le⟩
    calc
      |(left z - leftAvg z) * right z|
          = |left z - leftAvg z| * |right z| := by rw [abs_mul]
      _ ≤ |left z - leftAvg z| * 1 :=
          mul_le_mul_of_nonneg_left hright_abs (abs_nonneg _)
      _ = |left z - leftAvg z| := by ring
  have havg_abs :
      prob.avg
          (fun z : Base × (X × Y) => |(left z - leftAvg z) * right z|)
        ≤
      prob.avg (fun z : Base × (X × Y) => |left z - leftAvg z|) :=
    prob.avg_le_of_pointwise hpoint
  have hsqrt :
      prob.avg (fun z : Base × (X × Y) => |left z - leftAvg z|)
        ≤ Real.sqrt η := by
    have hsecond :
        prob.secondMoment (fun z : Base × (X × Y) => left z - leftAvg z)
          ≤ η := by
      rw [show prob.secondMoment
          (fun z : Base × (X × Y) => left z - leftAvg z) =
          coordinateInfluence Pbase (marginalLeft Pxy) f by
        simpa [prob, left, leftAvg] using
          pairFiberLeft_secondMoment_sub_average_eq_coordinateInfluence
            Pbase Pxy f]
      exact hη
    exact
      (avg_abs_le_sqrt_secondMoment prob
        (fun z : Base × (X × Y) => left z - leftAvg z)).trans
        (Real.sqrt_le_sqrt hsecond)
  exact habs.trans (havg_abs.trans hsqrt)

theorem abs_avg_pairFiberProduct_sub_avg_bothAverage_le_sqrt_of_rightInfluence
    (Pbase : FiniteProbabilityMass Base)
    (Pxy : FiniteProbabilityMass (X × Y))
    (f : Base × X → ℝ) (g : Base × Y → ℝ)
    (hf : ∀ z : Base × X, 0 ≤ f z ∧ f z ≤ 1)
    {η : ℝ}
    (hη : coordinateInfluence Pbase (marginalRight Pxy) g ≤ η) :
    |(productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftFactor (Y := Y) f z *
            pairFiberRightFactor (X := X) g z) -
      (productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftAverageFactor Pxy f z *
            pairFiberRightAverageFactor Pxy g z)|
      ≤ Real.sqrt η := by
  let prob := productMass Pbase Pxy
  let left := pairFiberLeftFactor (Y := Y) f
  let leftAvg := pairFiberLeftAverageFactor Pxy f
  let right := pairFiberRightFactor (X := X) g
  let rightAvg := pairFiberRightAverageFactor Pxy g
  have hleft_avg :
      prob.avg (fun z : Base × (X × Y) => left z * rightAvg z) =
        prob.avg (fun z : Base × (X × Y) => leftAvg z * rightAvg z) := by
    simpa [prob, left, leftAvg, rightAvg] using
      avg_left_mul_pairFiberRightAverage_eq_avg_bothAverage Pbase Pxy f g
  have hdiff :
      prob.avg (fun z : Base × (X × Y) => left z * right z) -
          prob.avg (fun z : Base × (X × Y) => leftAvg z * rightAvg z)
        =
      prob.avg (fun z : Base × (X × Y) => left z * (right z - rightAvg z)) := by
    calc
      prob.avg (fun z : Base × (X × Y) => left z * right z) -
          prob.avg (fun z : Base × (X × Y) => leftAvg z * rightAvg z)
          =
        prob.avg (fun z : Base × (X × Y) => left z * right z) -
          prob.avg (fun z : Base × (X × Y) => left z * rightAvg z) := by
          rw [hleft_avg]
      _ =
        prob.avg
          (fun z : Base × (X × Y) =>
            left z * right z - left z * rightAvg z) := by
          rw [avg_sub]
      _ =
        prob.avg (fun z : Base × (X × Y) => left z * (right z - rightAvg z)) := by
          congr
          ext z
          ring
  rw [hdiff]
  have habs :=
    abs_avg_le_avg_abs prob
      (fun z : Base × (X × Y) => left z * (right z - rightAvg z))
  have hpoint :
      ∀ z : Base × (X × Y),
        |left z * (right z - rightAvg z)| ≤ |right z - rightAvg z| := by
    intro z
    have hleft_abs : |left z| ≤ 1 := by
      have hz := hf (z.1, z.2.1)
      have hleft_nonneg : 0 ≤ left z := by
        simpa [left, pairFiberLeftFactor] using hz.1
      have hleft_le : left z ≤ 1 := by
        simpa [left, pairFiberLeftFactor] using hz.2
      exact abs_le.mpr ⟨by linarith, hleft_le⟩
    calc
      |left z * (right z - rightAvg z)|
          = |left z| * |right z - rightAvg z| := by rw [abs_mul]
      _ ≤ 1 * |right z - rightAvg z| :=
          mul_le_mul_of_nonneg_right hleft_abs (abs_nonneg _)
      _ = |right z - rightAvg z| := by ring
  have havg_abs :
      prob.avg
          (fun z : Base × (X × Y) => |left z * (right z - rightAvg z)|)
        ≤
      prob.avg (fun z : Base × (X × Y) => |right z - rightAvg z|) :=
    prob.avg_le_of_pointwise hpoint
  have hsqrt :
      prob.avg (fun z : Base × (X × Y) => |right z - rightAvg z|)
        ≤ Real.sqrt η := by
    have hsecond :
        prob.secondMoment (fun z : Base × (X × Y) => right z - rightAvg z)
          ≤ η := by
      rw [show prob.secondMoment
          (fun z : Base × (X × Y) => right z - rightAvg z) =
          coordinateInfluence Pbase (marginalRight Pxy) g by
        simpa [prob, right, rightAvg] using
          pairFiberRight_secondMoment_sub_average_eq_coordinateInfluence
            Pbase Pxy g]
      exact hη
    exact
      (avg_abs_le_sqrt_secondMoment prob
        (fun z : Base × (X × Y) => right z - rightAvg z)).trans
        (Real.sqrt_le_sqrt hsecond)
  exact habs.trans (havg_abs.trans hsqrt)

/--
Two-sided one-coordinate averaging: if `f, g` are `[0,1]`-valued and the smaller of their two
coordinate influences is at most `η`, averaging the coordinate in both functions changes the
product expectation by at most `√η`.
-/
theorem abs_avg_pairFiberProduct_sub_avg_bothAverage_le_sqrt_of_minInfluence
    (Pbase : FiniteProbabilityMass Base)
    (Pxy : FiniteProbabilityMass (X × Y))
    (f : Base × X → ℝ) (g : Base × Y → ℝ)
    (hf : ∀ z : Base × X, 0 ≤ f z ∧ f z ≤ 1)
    (hg : ∀ z : Base × Y, 0 ≤ g z ∧ g z ≤ 1)
    {η : ℝ}
    (hmin :
      min
          (coordinateInfluence Pbase (marginalLeft Pxy) f)
          (coordinateInfluence Pbase (marginalRight Pxy) g)
        ≤ η) :
    |(productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftFactor (Y := Y) f z *
            pairFiberRightFactor (X := X) g z) -
      (productMass Pbase Pxy).avg
        (fun z : Base × (X × Y) =>
          pairFiberLeftAverageFactor Pxy f z *
            pairFiberRightAverageFactor Pxy g z)|
      ≤ Real.sqrt η := by
  by_cases hleft :
      coordinateInfluence Pbase (marginalLeft Pxy) f ≤ η
  · exact
      abs_avg_pairFiberProduct_sub_avg_bothAverage_le_sqrt_of_leftInfluence
        Pbase Pxy f g hg hleft
  · have hright : coordinateInfluence Pbase (marginalRight Pxy) g ≤ η := by
      by_contra hright_not
      have hleft_lt :
          η < coordinateInfluence Pbase (marginalLeft Pxy) f :=
        lt_of_not_ge hleft
      have hright_lt :
          η < coordinateInfluence Pbase (marginalRight Pxy) g :=
        lt_of_not_ge hright_not
      have hmin_lt :
          η <
            min
              (coordinateInfluence Pbase (marginalLeft Pxy) f)
              (coordinateInfluence Pbase (marginalRight Pxy) g) :=
        lt_min hleft_lt hright_lt
      exact not_lt_of_ge hmin hmin_lt
    exact
      abs_avg_pairFiberProduct_sub_avg_bothAverage_le_sqrt_of_rightInfluence
        Pbase Pxy f g hf hright

section PairTensorHead

variable {TailX TailY : Type*} [Fintype TailX] [Fintype TailY]

/-- The left function `f` with its head coordinate `X` averaged under the left marginal of
`Pxy`. -/
def pairTensorHeadLeftAverage
    (Pxy : FiniteProbabilityMass (X × Y))
    (f : X × TailX → ℝ) :
    X × TailX → ℝ :=
  fun z => (marginalLeft Pxy).avg fun x : X => f (x, z.2)

/-- The right function `g` with its head coordinate `Y` averaged under the right marginal of
`Pxy`. -/
def pairTensorHeadRightAverage
    (Pxy : FiniteProbabilityMass (X × Y))
    (g : Y × TailY → ℝ) :
    Y × TailY → ℝ :=
  fun z => (marginalRight Pxy).avg fun y : Y => g (y, z.2)

omit [Fintype TailX] in
theorem pairTensorHeadLeftAverage_mem_Icc
    (Pxy : FiniteProbabilityMass (X × Y))
    (f : X × TailX → ℝ)
    (hf : ∀ z : X × TailX, 0 ≤ f z ∧ f z ≤ 1) :
    ∀ z : X × TailX,
      0 ≤ pairTensorHeadLeftAverage Pxy f z ∧
        pairTensorHeadLeftAverage Pxy f z ≤ 1 := by
  intro z
  exact avg_mem_Icc_of_mem_Icc (marginalLeft Pxy)
    (fun x : X => hf (x, z.2))

omit [Fintype TailY] in
theorem pairTensorHeadRightAverage_mem_Icc
    (Pxy : FiniteProbabilityMass (X × Y))
    (g : Y × TailY → ℝ)
    (hg : ∀ z : Y × TailY, 0 ≤ g z ∧ g z ≤ 1) :
    ∀ z : Y × TailY,
      0 ≤ pairTensorHeadRightAverage Pxy g z ∧
        pairTensorHeadRightAverage Pxy g z ≤ 1 := by
  intro z
  exact avg_mem_Icc_of_mem_Icc (marginalRight Pxy)
    (fun y : Y => hg (y, z.2))

/-- Left head-coordinate influence of `f`: the coordinate influence with the correlated tail
as base and the left marginal of `Pxy` as fiber. -/
def pairTensorHeadLeftInfluence
    (Pxy : FiniteProbabilityMass (X × Y))
    (Ptail : FiniteProbabilityMass (TailX × TailY))
    (f : X × TailX → ℝ) : ℝ :=
  coordinateInfluence Ptail (marginalLeft Pxy)
    (fun z : (TailX × TailY) × X => f (z.2, z.1.1))

/-- Right head-coordinate influence of `g`: the coordinate influence with the correlated tail
as base and the right marginal of `Pxy` as fiber. -/
def pairTensorHeadRightInfluence
    (Pxy : FiniteProbabilityMass (X × Y))
    (Ptail : FiniteProbabilityMass (TailX × TailY))
    (g : Y × TailY → ℝ) : ℝ :=
  coordinateInfluence Ptail (marginalRight Pxy)
    (fun z : (TailX × TailY) × Y => g (z.2, z.1.2))

/-- Averaging the head coordinate preserves the mean of the left function. -/
theorem pairTensorMass_leftAvg_headLeftAverage
    (Pxy : FiniteProbabilityMass (X × Y))
    (Ptail : FiniteProbabilityMass (TailX × TailY))
    (f : X × TailX → ℝ) :
    (pairTensorMass Pxy Ptail).leftAvg (pairTensorHeadLeftAverage Pxy f) =
      (pairTensorMass Pxy Ptail).leftAvg f := by
  rw [show
    (pairTensorMass Pxy Ptail).leftAvg (pairTensorHeadLeftAverage Pxy f) =
      (productMass Ptail Pxy).avg
        (fun z : (TailX × TailY) × (X × Y) =>
          pairFiberLeftAverageFactor Pxy
            (fun w : (TailX × TailY) × X => f (w.2, w.1.1)) z) by
    unfold Probability.FiniteProbabilityMass.leftAvg
    simp [pairTensorMass_avg, prod_avg_eq_productMass_avg,
      productMass_swap_avg Ptail Pxy, pairTensorHeadLeftAverage,
      pairFiberLeftAverageFactor]]
  rw [show
    (pairTensorMass Pxy Ptail).leftAvg f =
      (productMass Ptail Pxy).avg
        (fun z : (TailX × TailY) × (X × Y) =>
          pairFiberLeftFactor
            (fun w : (TailX × TailY) × X => f (w.2, w.1.1)) z) by
    unfold Probability.FiniteProbabilityMass.leftAvg
    simp [pairTensorMass_avg, prod_avg_eq_productMass_avg,
      productMass_swap_avg Ptail Pxy, pairFiberLeftFactor]]
  rw [productMass_avg, productMass_avg]
  refine congrArg Ptail.avg ?_
  funext b
  rw [show
    Pxy.avg
        (fun a : X × Y =>
          pairFiberLeftAverageFactor Pxy
            (fun w : (TailX × TailY) × X => f (w.2, w.1.1)) (b, a))
      =
    (marginalLeft Pxy).avg (fun x : X => f (x, b.1)) by
      simp [pairFiberLeftAverageFactor,
        Probability.FiniteProbabilityMass.avg_const]]
  rw [show
    Pxy.avg
        (fun a : X × Y =>
          pairFiberLeftFactor
            (fun w : (TailX × TailY) × X => f (w.2, w.1.1)) (b, a))
      =
    (marginalLeft Pxy).avg (fun x : X => f (x, b.1)) by
      rw [marginalLeft_avg]
      rfl]

/-- Averaging the head coordinate preserves the mean of the right function. -/
theorem pairTensorMass_rightAvg_headRightAverage
    (Pxy : FiniteProbabilityMass (X × Y))
    (Ptail : FiniteProbabilityMass (TailX × TailY))
    (g : Y × TailY → ℝ) :
    (pairTensorMass Pxy Ptail).rightAvg (pairTensorHeadRightAverage Pxy g) =
      (pairTensorMass Pxy Ptail).rightAvg g := by
  rw [show
    (pairTensorMass Pxy Ptail).rightAvg (pairTensorHeadRightAverage Pxy g) =
      (productMass Ptail Pxy).avg
        (fun z : (TailX × TailY) × (X × Y) =>
          pairFiberRightAverageFactor Pxy
            (fun w : (TailX × TailY) × Y => g (w.2, w.1.2)) z) by
    unfold Probability.FiniteProbabilityMass.rightAvg
    simp [pairTensorMass_avg, prod_avg_eq_productMass_avg,
      productMass_swap_avg Ptail Pxy, pairTensorHeadRightAverage,
      pairFiberRightAverageFactor]]
  rw [show
    (pairTensorMass Pxy Ptail).rightAvg g =
      (productMass Ptail Pxy).avg
        (fun z : (TailX × TailY) × (X × Y) =>
          pairFiberRightFactor
            (fun w : (TailX × TailY) × Y => g (w.2, w.1.2)) z) by
    unfold Probability.FiniteProbabilityMass.rightAvg
    simp [pairTensorMass_avg, prod_avg_eq_productMass_avg,
      productMass_swap_avg Ptail Pxy, pairFiberRightFactor]]
  rw [productMass_avg, productMass_avg]
  refine congrArg Ptail.avg ?_
  funext b
  rw [show
    Pxy.avg
        (fun a : X × Y =>
          pairFiberRightAverageFactor Pxy
            (fun w : (TailX × TailY) × Y => g (w.2, w.1.2)) (b, a))
      =
    (marginalRight Pxy).avg (fun y : Y => g (y, b.2)) by
      simp [pairFiberRightAverageFactor,
        Probability.FiniteProbabilityMass.avg_const]]
  rw [show
    Pxy.avg
        (fun a : X × Y =>
          pairFiberRightFactor
            (fun w : (TailX × TailY) × Y => g (w.2, w.1.2)) (b, a))
      =
    (marginalRight Pxy).avg (fun y : Y => g (y, b.2)) by
      rw [marginalRight_avg]
      rfl]

/--
Head-coordinate averaging on the tensor-pair law `pairTensorMass Pxy Ptail`: if `f, g` are
`[0,1]`-valued and the smaller of their two head-coordinate influences is at most `η`, averaging
the head coordinate in both functions changes `E[f g]` by at most `√η`. This is the
one-coordinate step that is iterated over the selected coordinates in the proof of Mossel's
Proposition 1.15.
-/
theorem abs_pairAvg_pairTensorMass_sub_headAverage_le_sqrt_of_minInfluence
    (Pxy : FiniteProbabilityMass (X × Y))
    (Ptail : FiniteProbabilityMass (TailX × TailY))
    (f : X × TailX → ℝ) (g : Y × TailY → ℝ)
    (hf : ∀ z : X × TailX, 0 ≤ f z ∧ f z ≤ 1)
    (hg : ∀ z : Y × TailY, 0 ≤ g z ∧ g z ≤ 1)
    {η : ℝ}
    (hmin :
      min
          (pairTensorHeadLeftInfluence Pxy Ptail f)
          (pairTensorHeadRightInfluence Pxy Ptail g)
        ≤ η) :
    |pairAvg (pairTensorMass Pxy Ptail) f g -
      pairAvg (pairTensorMass Pxy Ptail)
        (pairTensorHeadLeftAverage Pxy f)
        (pairTensorHeadRightAverage Pxy g)|
      ≤ Real.sqrt η := by
  let fBase : (TailX × TailY) × X → ℝ :=
    fun z => f (z.2, z.1.1)
  let gBase : (TailX × TailY) × Y → ℝ :=
    fun z => g (z.2, z.1.2)
  have hfBase : ∀ z : (TailX × TailY) × X,
      0 ≤ fBase z ∧ fBase z ≤ 1 := by
    intro z
    exact hf (z.2, z.1.1)
  have hgBase : ∀ z : (TailX × TailY) × Y,
      0 ≤ gBase z ∧ gBase z ≤ 1 := by
    intro z
    exact hg (z.2, z.1.2)
  have hbase :=
    abs_avg_pairFiberProduct_sub_avg_bothAverage_le_sqrt_of_minInfluence
      Ptail Pxy fBase gBase hfBase hgBase
      (by
        simpa [pairTensorHeadLeftInfluence, pairTensorHeadRightInfluence,
          fBase, gBase] using hmin)
  simp [pairAvg, pairTensorMass_avg, prod_avg_eq_productMass_avg]
  rw [productMass_swap_avg Ptail Pxy]
  rw [productMass_swap_avg Ptail Pxy]
  simpa [pairFiberLeftFactor, pairFiberRightFactor,
    pairFiberLeftAverageFactor, pairFiberRightAverageFactor,
    pairTensorHeadLeftAverage, pairTensorHeadRightAverage, fBase, gBase]
    using hbase

end PairTensorHead

end FiniteProbabilityMass

end

end Invariance.Mossel
