import Invariance.Mossel.Averaging.FiberInfluence
import Invariance.Mossel.Averaging.RWiseIndependence

/-!
# Base-integrated one-coordinate averaging

This file proves the one-coordinate step of Lemma 6.7 of Mossel, "Gaussian bounds for noise
correlation of functions" (the averaging lemma), with an explicit base for the outside
coordinates. The fiber law is `r`-wise independent, so the active factors average exactly on each
base fiber; the inactive factors are charged by their global squared replacement errors.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base J A : Type*} [Fintype J] [Fintype A] [DecidableEq J]

/-- Lift a base/fiber observable to the joint fiber sample by reading coordinate `j`. -/
def baseFiberFactor (F : J → Base × A → ℝ) (j : J) :
    Base × (J → A) → ℝ :=
  fun z => F j (z.1, z.2 j)

/-- Coordinate average of a base/fiber observable along the joint fiber law. -/
def baseFiberCoordinateAverage
    (Pfiber : FiniteProbabilityMass (J → A))
    (F : J → Base × A → ℝ) (j : J) (b : Base) : ℝ :=
  coordinateAvg Pfiber j fun a : A => F j (b, a)

/-- The fiber-averaged replacement of the `j`th lifted factor. -/
def baseFiberAverageFactor
    (Pfiber : FiniteProbabilityMass (J → A))
    (F : J → Base × A → ℝ) (j : J) :
    Base × (J → A) → ℝ :=
  fun z => baseFiberCoordinateAverage Pfiber F j z.1

/--
Hybrid factor family for the one-coordinate averaging step: active factors
still read the current fiber, while inactive factors have been averaged along
that fiber.
-/
def baseFiberActiveApprox
    (Pfiber : FiniteProbabilityMass (J → A)) (s : Finset J)
    (F : J → Base × A → ℝ) (j : J) :
    Base × (J → A) → ℝ :=
  if j ∈ s then baseFiberFactor F j else baseFiberAverageFactor Pfiber F j

/-- Product of all coordinate fiber averages at a fixed base point. -/
def baseFiberAveragedProduct
    (Pfiber : FiniteProbabilityMass (J → A))
    (F : J → Base × A → ℝ) :
    Base × (J → A) → ℝ :=
  fun z => ∏ j : J, baseFiberCoordinateAverage Pfiber F j z.1

omit [Fintype J] [Fintype A] [DecidableEq J] in
/-- Lifted factors inherit `[0,1]` bounds from their base/fiber observables. -/
theorem baseFiberFactor_mem_Icc
    (F : J → Base × A → ℝ)
    (hF : ∀ j : J, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1) :
    ∀ j : J, ∀ z : Base × (J → A),
      0 ≤ baseFiberFactor F j z ∧ baseFiberFactor F j z ≤ 1 := by
  intro j z
  exact hF j (z.1, z.2 j)

/-- Fiber averages of `[0,1]` observables remain in `[0,1]`. -/
theorem baseFiberAverageFactor_mem_Icc
    (Pfiber : FiniteProbabilityMass (J → A))
    (F : J → Base × A → ℝ)
    (hF : ∀ j : J, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1) :
    ∀ j : J, ∀ z : Base × (J → A),
      0 ≤ baseFiberAverageFactor Pfiber F j z ∧
        baseFiberAverageFactor Pfiber F j z ≤ 1 := by
  intro j z
  constructor
  · exact Pfiber.avg_nonneg fun x : J → A => (hF j (z.1, x j)).1
  · exact avg_le_const_of_pointwise Pfiber fun x : J → A => (hF j (z.1, x j)).2

/-- The active/inactive hybrid factor family is `[0,1]`-valued. -/
theorem baseFiberActiveApprox_mem_Icc
    (Pfiber : FiniteProbabilityMass (J → A)) (s : Finset J)
    (F : J → Base × A → ℝ)
    (hF : ∀ j : J, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1) :
    ∀ j : J, ∀ z : Base × (J → A),
      0 ≤ baseFiberActiveApprox Pfiber s F j z ∧
        baseFiberActiveApprox Pfiber s F j z ≤ 1 := by
  intro j z
  by_cases hj : j ∈ s
  · simp [baseFiberActiveApprox, hj, baseFiberFactor_mem_Icc F hF j z]
  · simp [baseFiberActiveApprox, hj,
      baseFiberAverageFactor_mem_Icc Pfiber F hF j z]

/--
For a fixed base point, the r-wise active-fiber identity turns the hybrid
product into the product of all coordinate fiber averages.
-/
theorem avg_baseFiberActiveApprox_eq_avg_baseFiberAveragedProduct_of_rWiseIndependent
    [Fintype Base]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hPfiber : rWiseIndependentUpTo Pfiber r)
    {s : Finset J} (hs : s.card ≤ r)
    (F : J → Base × A → ℝ) :
    (productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberActiveApprox Pfiber s F))
      =
    (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F) := by
  rw [productMass_avg, productMass_avg]
  refine congrArg Pbase.avg ?_
  funext b
  have hactive :
      Pfiber.avg
          (fun x : J → A =>
            indexedPointwiseProduct (baseFiberActiveApprox Pfiber s F) (b, x))
        =
      averagedActiveFiberProduct Pfiber s
        (fun j : J => fun a : A => F j (b, a))
        (fun j : J => baseFiberCoordinateAverage Pfiber F j b) := by
    calc
      Pfiber.avg
          (fun x : J → A =>
            indexedPointwiseProduct (baseFiberActiveApprox Pfiber s F) (b, x))
          =
        Pfiber.avg
          (activeFiberProduct s
            (fun j : J => fun a : A => F j (b, a))
            (fun j : J => baseFiberCoordinateAverage Pfiber F j b)) := by
          refine congrArg Pfiber.avg ?_
          funext x
          calc
            indexedPointwiseProduct (baseFiberActiveApprox Pfiber s F) (b, x)
                =
              indexedPointwiseProduct
                (fun j : J => fun x : J → A =>
                  if j ∈ s then F j (b, x j)
                  else baseFiberCoordinateAverage Pfiber F j b) x := by
                unfold indexedPointwiseProduct
                refine Finset.prod_congr rfl ?_
                intro j _hj
                by_cases hjs : j ∈ s
                · simp [baseFiberActiveApprox, baseFiberFactor, hjs]
                · simp [baseFiberActiveApprox, baseFiberAverageFactor, hjs]
            _ =
              activeFiberProduct s
                (fun j : J => fun a : A => F j (b, a))
                (fun j : J => baseFiberCoordinateAverage Pfiber F j b) x :=
                indexedPointwiseProduct_activeFiberFactors
                  s (fun j : J => fun a : A => F j (b, a))
                  (fun j : J => baseFiberCoordinateAverage Pfiber F j b) x
      _ =
        averagedActiveFiberProduct Pfiber s
          (fun j : J => fun a : A => F j (b, a))
          (fun j : J => baseFiberCoordinateAverage Pfiber F j b) :=
          avg_activeFiberProduct_eq_of_rWiseIndependent
            Pfiber hPfiber hs
            (fun j : J => fun a : A => F j (b, a))
            (fun j : J => baseFiberCoordinateAverage Pfiber F j b)
  have hpartition :
      averagedActiveFiberProduct Pfiber s
          (fun j : J => fun a : A => F j (b, a))
          (fun j : J => baseFiberCoordinateAverage Pfiber F j b)
        =
      ∏ j : J, baseFiberCoordinateAverage Pfiber F j b := by
    unfold averagedActiveFiberProduct
    change (∏ j ∈ s, baseFiberCoordinateAverage Pfiber F j b) *
        ∏ j ∈ sᶜ, baseFiberCoordinateAverage Pfiber F j b =
      ∏ j : J, baseFiberCoordinateAverage Pfiber F j b
    have hdisj : Disjoint s sᶜ := by
      simpa using (disjoint_compl_right : Disjoint s sᶜ)
    have hunion : s ∪ sᶜ = (Finset.univ : Finset J) := by
      ext j
      simp
    rw [← Finset.prod_union hdisj]
    rw [hunion]
  calc
    Pfiber.avg
        (fun x : J → A =>
          indexedPointwiseProduct (baseFiberActiveApprox Pfiber s F) (b, x))
        =
      averagedActiveFiberProduct Pfiber s
        (fun j : J => fun a : A => F j (b, a))
        (fun j : J => baseFiberCoordinateAverage Pfiber F j b) := hactive
    _ = ∏ j : J, baseFiberCoordinateAverage Pfiber F j b := hpartition
    _ = Pfiber.avg (fun x : J → A => baseFiberAveragedProduct Pfiber F (b, x)) := by
        symm
        rw [show
          (fun x : J → A => baseFiberAveragedProduct Pfiber F (b, x)) =
            fun _x : J → A => ∏ j : J, baseFiberCoordinateAverage Pfiber F j b by
          funext x
          rfl]
        rw [Probability.FiniteProbabilityMass.avg_const]

/-- Active coordinates have zero replacement error in the hybrid approximation. -/
theorem baseFiberActiveApprox_error_eq_zero_of_mem
    [Fintype Base]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A))
    (s : Finset J) (F : J → Base × A → ℝ)
    {j : J} (hj : j ∈ s) :
    (productMass Pbase Pfiber).secondMoment
      (fun z : Base × (J → A) =>
        baseFiberFactor F j z - baseFiberActiveApprox Pfiber s F j z)
      = 0 := by
  unfold Probability.FiniteProbabilityMass.secondMoment
  have hzero :
      (fun z : Base × (J → A) =>
        (baseFiberFactor F j z - baseFiberActiveApprox Pfiber s F j z) ^ (2 : ℕ))
        =
      fun _z : Base × (J → A) => 0 := by
    funext z
    simp [baseFiberActiveApprox, hj]
  rw [hzero, Probability.FiniteProbabilityMass.avg_const]

/--
Base-integrated one-coordinate averaging: active factors are evaluated exactly
using r-wise independence on each fiber; inactive factors pay their global
`L2` replacement errors.
-/
theorem abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_inactive_sum
    [Fintype Base]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hPfiber : rWiseIndependentUpTo Pfiber r)
    {s : Finset J} (hs : s.card ≤ r)
    (F : J → Base × A → ℝ)
    (hF : ∀ j : J, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1) :
    |(productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberFactor F)) -
      (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F)|
      ≤
    ∑ j ∈ sᶜ,
      Real.sqrt
        ((productMass Pbase Pfiber).secondMoment
          (fun z : Base × (J → A) =>
            baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)) := by
  let Pprod := productMass Pbase Pfiber
  have hpert :=
    abs_avg_indexedPointwiseProduct_sub_le_sum_sqrt_secondMoment_of_mem_Icc
      (P := Pprod)
      (A := baseFiberFactor F)
      (B := baseFiberActiveApprox Pfiber s F)
      (baseFiberFactor_mem_Icc F hF)
      (baseFiberActiveApprox_mem_Icc Pfiber s F hF)
  have hexact :
      Pprod.avg (indexedPointwiseProduct (baseFiberActiveApprox Pfiber s F))
        =
      Pprod.avg (baseFiberAveragedProduct Pfiber F) :=
    avg_baseFiberActiveApprox_eq_avg_baseFiberAveragedProduct_of_rWiseIndependent
      Pbase Pfiber hPfiber hs F
  rw [hexact] at hpert
  have hsum :
      (∑ j : J,
        Real.sqrt
          (Pprod.secondMoment
            (fun z : Base × (J → A) =>
              baseFiberFactor F j z - baseFiberActiveApprox Pfiber s F j z)))
        =
      ∑ j ∈ sᶜ,
        Real.sqrt
          (Pprod.secondMoment
            (fun z : Base × (J → A) =>
              baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)) := by
    calc
      (∑ j : J,
        Real.sqrt
          (Pprod.secondMoment
            (fun z : Base × (J → A) =>
              baseFiberFactor F j z - baseFiberActiveApprox Pfiber s F j z)))
          =
        ∑ j : J,
          if j ∈ s then 0 else
            Real.sqrt
              (Pprod.secondMoment
                (fun z : Base × (J → A) =>
                  baseFiberFactor F j z - baseFiberActiveApprox Pfiber s F j z)) := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          by_cases hjs : j ∈ s
          · rw [ite_eq_left hjs]
            rw [baseFiberActiveApprox_error_eq_zero_of_mem
              Pbase Pfiber s F hjs]
            simp
          · rw [ite_eq_right hjs]
      _ =
        ∑ j ∈ sᶜ,
          Real.sqrt
            (Pprod.secondMoment
              (fun z : Base × (J → A) =>
                baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)) := by
          rw [show sᶜ = (Finset.univ : Finset J).filter (fun j : J => j ∉ s) by
            ext j
            simp]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro j _hj
          by_cases hjs : j ∈ s
          · simp [hjs]
          · simp [hjs, baseFiberActiveApprox]
  rw [hsum] at hpert
  exact hpert

/--
Uniform form of the base-integrated one-coordinate averaging step: if every inactive replacement
has squared error at most `η`, the one-coordinate product expectation changes by at most
`|sᶜ| sqrt η`.
-/
theorem abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_inactive_card_sqrt
    [Fintype Base]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hPfiber : rWiseIndependentUpTo Pfiber r)
    {s : Finset J} (hs : s.card ≤ r)
    (F : J → Base × A → ℝ)
    (hF : ∀ j : J, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1)
    {η : ℝ}
    (hinactive : ∀ j : J, j ∈ sᶜ →
      (productMass Pbase Pfiber).secondMoment
        (fun z : Base × (J → A) =>
          baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)
        ≤ η) :
    |(productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberFactor F)) -
      (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F)|
      ≤ ((sᶜ.card : ℕ) : ℝ) * Real.sqrt η := by
  have hbase :=
    abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_inactive_sum
      Pbase Pfiber hPfiber hs F hF
  have hsum :
      (∑ j ∈ sᶜ,
        Real.sqrt
          ((productMass Pbase Pfiber).secondMoment
            (fun z : Base × (J → A) =>
              baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)))
        ≤ ((sᶜ.card : ℕ) : ℝ) * Real.sqrt η := by
    calc
      (∑ j ∈ sᶜ,
        Real.sqrt
          ((productMass Pbase Pfiber).secondMoment
            (fun z : Base × (J → A) =>
              baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)))
          ≤ ∑ _j ∈ sᶜ, Real.sqrt η := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact Real.sqrt_le_sqrt (hinactive j hj)
      _ = ((sᶜ.card : ℕ) : ℝ) * Real.sqrt η := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact hbase.trans hsum

/--
Coarser `k sqrt η` form of the one-coordinate averaging step, the estimate displayed in
Mossel's Lemma 6.7 for a single coordinate.
-/
theorem abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_card_sqrt
    [Fintype Base]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hPfiber : rWiseIndependentUpTo Pfiber r)
    {s : Finset J} (hs : s.card ≤ r)
    (F : J → Base × A → ℝ)
    (hF : ∀ j : J, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1)
    {η : ℝ}
    (hinactive : ∀ j : J, j ∈ sᶜ →
      (productMass Pbase Pfiber).secondMoment
        (fun z : Base × (J → A) =>
          baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)
        ≤ η) :
    |(productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberFactor F)) -
      (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F)|
      ≤ (Fintype.card J : ℝ) * Real.sqrt η := by
  have hsharp :=
    abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_inactive_card_sqrt
      Pbase Pfiber hPfiber hs F hF hinactive
  have hcard_nat : sᶜ.card ≤ Fintype.card J :=
    Finset.card_le_univ sᶜ
  have hcard : ((sᶜ.card : ℕ) : ℝ) ≤ (Fintype.card J : ℝ) := by
    exact_mod_cast hcard_nat
  exact hsharp.trans
    (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg η))

end FiniteProbabilityMass

end

end Invariance.Mossel
