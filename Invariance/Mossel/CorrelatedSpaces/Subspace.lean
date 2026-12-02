import Invariance.Mossel.CorrelatedSpaces.Basic

/-!
# Subspace form of Mossel maximal correlation

Definition 1.9 of Mossel, "Gaussian bounds for noise correlation of functions", defines the
correlation of two subspaces of `L²(P)`. This file states that definition for finite spaces
(`subspaceCorrelationAtMost`) and shows that the bounds `maxCorrelationAtMost` and
`PairMaximalCorrelationAtMost`, stated for functions on the two coordinate spaces, give it for
the subspaces of functions of the left and of the right coordinate.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω X Y : Type*}

/-- Center a finite random variable by subtracting its mean. -/
def centeredFunction [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (f : Ω → ℝ) : Ω → ℝ :=
  fun ω => f ω - P.avg f

/-- Finite covariance of two real observables. -/
def functionCovariance [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (f g : Ω → ℝ) : ℝ :=
  P.avg fun ω => centeredFunction P f ω * centeredFunction P g ω

/-- Finite variance, written in centered second-moment form. -/
def functionVariance [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (f : Ω → ℝ) : ℝ :=
  P.avg fun ω => (centeredFunction P f ω) ^ (2 : ℕ)

/--
Subspace correlation bound of Mossel's Definition 1.9: every `f ∈ A` and `g ∈ B` with variance
at most `1` have covariance at most `ρ` in absolute value.

The statement uses the normalization `≤ 1` instead of `= 1`, which makes it stable under
rescaling.
-/
def subspaceCorrelationAtMost [Fintype Ω]
    (P : FiniteProbabilityMass Ω)
    (A B : Submodule ℝ (Ω → ℝ)) (ρ : ℝ) : Prop :=
  ∀ f : Ω → ℝ, f ∈ A →
  ∀ g : Ω → ℝ, g ∈ B →
    functionVariance P f ≤ 1 →
    functionVariance P g ≤ 1 →
      |functionCovariance P f g| ≤ ρ

/-- Linear lift of a left-coordinate observable to the joint space. -/
def leftCoordinateLiftLinearMap [Fintype X] [Fintype Y] :
    (X → ℝ) →ₗ[ℝ] (X × Y → ℝ) where
  toFun f := fun xy => f xy.1
  map_add' := by
    intro _ _
    rfl
  map_smul' := by
    intro _ _
    rfl

/-- Linear lift of a right-coordinate observable to the joint space. -/
def rightCoordinateLiftLinearMap [Fintype X] [Fintype Y] :
    (Y → ℝ) →ₗ[ℝ] (X × Y → ℝ) where
  toFun g := fun xy => g xy.2
  map_add' := by
    intro _ _
    rfl
  map_smul' := by
    intro _ _
    rfl

/-- Subspace of joint observables depending only on the left coordinate. -/
def leftCoordinateSubspace [Fintype X] [Fintype Y] :
    Submodule ℝ (X × Y → ℝ) :=
  LinearMap.range (leftCoordinateLiftLinearMap (X := X) (Y := Y))

/-- Subspace of joint observables depending only on the right coordinate. -/
def rightCoordinateSubspace [Fintype X] [Fintype Y] :
    Submodule ℝ (X × Y → ℝ) :=
  LinearMap.range (rightCoordinateLiftLinearMap (X := X) (Y := Y))

theorem functionVariance_leftCoordinateLift
    [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (f : X → ℝ) :
    functionVariance P (leftCoordinateLiftLinearMap (X := X) (Y := Y) f) =
      (marginalLeft P).secondMoment
        (fun x : X => f x - (marginalLeft P).avg f) := by
  unfold functionVariance centeredFunction
  calc
    P.avg
        (fun xy : X × Y =>
          (leftCoordinateLiftLinearMap (X := X) (Y := Y) f xy -
            P.avg (leftCoordinateLiftLinearMap (X := X) (Y := Y) f)) ^
              (2 : ℕ))
        =
      P.avg
        (fun xy : X × Y =>
          (f xy.1 - (marginalLeft P).avg f) ^ (2 : ℕ)) := by
        congr 1
        funext xy
        change (f xy.1 - P.avg (fun p : X × Y => f p.1)) ^ (2 : ℕ) =
          (f xy.1 - (marginalLeft P).avg f) ^ (2 : ℕ)
        rw [← marginalLeft_avg P f]
    _ =
      (marginalLeft P).avg
        (fun x : X => (f x - (marginalLeft P).avg f) ^ (2 : ℕ)) := by
        exact (marginalLeft_avg P
          (fun x : X => (f x - (marginalLeft P).avg f) ^ (2 : ℕ))).symm

theorem functionVariance_rightCoordinateLift
    [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) :
    functionVariance P (rightCoordinateLiftLinearMap (X := X) (Y := Y) g) =
      (marginalRight P).secondMoment
        (fun y : Y => g y - (marginalRight P).avg g) := by
  unfold functionVariance centeredFunction
  calc
    P.avg
        (fun xy : X × Y =>
          (rightCoordinateLiftLinearMap (X := X) (Y := Y) g xy -
            P.avg (rightCoordinateLiftLinearMap (X := X) (Y := Y) g)) ^
              (2 : ℕ))
        =
      P.avg
        (fun xy : X × Y =>
          (g xy.2 - (marginalRight P).avg g) ^ (2 : ℕ)) := by
        congr 1
        funext xy
        change (g xy.2 - P.avg (fun p : X × Y => g p.2)) ^ (2 : ℕ) =
          (g xy.2 - (marginalRight P).avg g) ^ (2 : ℕ)
        rw [← marginalRight_avg P g]
    _ =
      (marginalRight P).avg
        (fun y : Y => (g y - (marginalRight P).avg g) ^ (2 : ℕ)) := by
        exact (marginalRight_avg P
          (fun y : Y => (g y - (marginalRight P).avg g) ^ (2 : ℕ))).symm

theorem functionCovariance_left_right_lifts
    [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (f : X → ℝ) (g : Y → ℝ) :
    functionCovariance P
        (leftCoordinateLiftLinearMap (X := X) (Y := Y) f)
        (rightCoordinateLiftLinearMap (X := X) (Y := Y) g)
      =
    pairAvg P
      (fun x : X => f x - (marginalLeft P).avg f)
      (fun y : Y => g y - (marginalRight P).avg g) := by
  unfold functionCovariance centeredFunction pairAvg
  congr 1
  funext xy
  change
    (f xy.1 - P.avg (fun p : X × Y => f p.1)) *
        (g xy.2 - P.avg (fun p : X × Y => g p.2)) =
      (f xy.1 - (marginalLeft P).avg f) *
        (g xy.2 - (marginalRight P).avg g)
  rw [← marginalLeft_avg P f, ← marginalRight_avg P g]

theorem marginal_avg_centered_left [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (f : X → ℝ) :
    (marginalLeft P).avg (fun x : X => f x - (marginalLeft P).avg f) = 0 := by
  rw [Probability.FiniteProbabilityMass.avg_sub_const]
  ring

theorem marginal_avg_centered_right [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) :
    (marginalRight P).avg (fun y : Y => g y - (marginalRight P).avg g) = 0 := by
  rw [Probability.FiniteProbabilityMass.avg_sub_const]
  ring

/--
The bound `maxCorrelationAtMost` gives the subspace form of Mossel's Definition 1.9 for the
left and right coordinate subspaces.
-/
theorem subspaceCorrelationAtMost_of_maxCorrelationAtMost
    [Fintype X] [Fintype Y]
    {P : FiniteProbabilityMass (X × Y)} {ρ : ℝ}
    (hP : maxCorrelationAtMost P ρ) :
    subspaceCorrelationAtMost P
      (leftCoordinateSubspace (X := X) (Y := Y))
      (rightCoordinateSubspace (X := X) (Y := Y)) ρ := by
  intro F hF G hG hFvar hGvar
  rcases hF with ⟨f, rfl⟩
  rcases hG with ⟨g, rfl⟩
  let fc : X → ℝ := fun x => f x - (marginalLeft P).avg f
  let gc : Y → ℝ := fun y => g y - (marginalRight P).avg g
  have hfc_mean : (marginalLeft P).avg fc = 0 := by
    simpa [fc] using marginal_avg_centered_left P f
  have hgc_mean : (marginalRight P).avg gc = 0 := by
    simpa [gc] using marginal_avg_centered_right P g
  have hfc_second : (marginalLeft P).secondMoment fc ≤ 1 := by
    have h := hFvar
    rw [functionVariance_leftCoordinateLift P f] at h
    simpa [fc] using h
  have hgc_second : (marginalRight P).secondMoment gc ≤ 1 := by
    have h := hGvar
    rw [functionVariance_rightCoordinateLift P g] at h
    simpa [gc] using h
  have hcov :=
    hP fc gc hfc_mean hgc_mean hfc_second hgc_second
  rwa [functionCovariance_left_right_lifts P f g]

/--
The weighted bound `PairMaximalCorrelationAtMost` gives the subspace form of Mossel's
Definition 1.9 for the left and right coordinate subspaces.
-/
theorem subspaceCorrelationAtMost_of_pairMaximalCorrelationAtMost
    [Fintype X] [Fintype Y]
    {P : FiniteProbabilityMass (X × Y)} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hP : P.PairMaximalCorrelationAtMost ρ) :
    subspaceCorrelationAtMost P
      (leftCoordinateSubspace (X := X) (Y := Y))
      (rightCoordinateSubspace (X := X) (Y := Y)) ρ :=
  subspaceCorrelationAtMost_of_maxCorrelationAtMost
    (maxCorrelationAtMost_of_pairMaximalCorrelationAtMost hρ hP)

end FiniteProbabilityMass

end

end Invariance.Mossel
