import Mathlib.Topology.MetricSpace.HausdorffDistance
import Grassmann.BilinearForms.Basic
import Probability.Average.Lemmas

/-!
# Parity-lattice phase uniqueness

This file sets up the parity lattices `theta + 2 * ℤ` (`theta ∈ F₂`) used by the phase-type lemma
(`phaseTypeLemma`) and proves phase uniqueness. The even and odd lattices are one unit apart, so
the squared distances from any real number to the two lattices sum to at least `1 / 2`. Hence a
function has at most one parity phase with mean squared error at most `4 * eta ^ 2` when
`0 ≤ eta < 1 / 4` (`parityPhase_unique_of_avg_sq_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Interpret a binary phase as the real number zero or one. -/
def phaseBitReal (theta : F2) : ℝ :=
  if theta = 0 then 0 else 1

@[simp] theorem phaseBitReal_zero : phaseBitReal 0 = 0 := by
  simp [phaseBitReal]

@[simp] theorem phaseBitReal_one : phaseBitReal 1 = 1 := by
  norm_num [phaseBitReal]

/-- The parity lattice `theta + 2 * ℤ`. -/
def parityLattice (theta : F2) : Set ℝ :=
  {r | ∃ k : ℤ, r = phaseBitReal theta + 2 * (k : ℝ)}

/-- Every parity lattice is nonempty. -/
theorem parityLattice_nonempty (theta : F2) : (parityLattice theta).Nonempty := by
  refine ⟨phaseBitReal theta, 0, ?_⟩
  norm_num

/-- An even integer and an odd integer are at distance at least one. -/
theorem one_le_dist_of_mem_parityLattice_zero_one {x y : ℝ}
    (hx : x ∈ parityLattice 0) (hy : y ∈ parityLattice 1) :
    1 ≤ dist x y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  let z : ℤ := 2 * k - (1 + 2 * l)
  have hz : z ≠ 0 := by
    dsimp [z]
    omega
  have hcast : x - y = (z : ℝ) := by
    rw [hk, hl]
    simp only [phaseBitReal_zero, phaseBitReal_one]
    dsimp [z]
    push_cast
    ring
  have hzCases : z ≤ -1 ∨ 1 ≤ z := by
    omega
  rw [Real.dist_eq, hcast]
  rcases hzCases with hzNeg | hzPos
  · have hzNegReal : (z : ℝ) ≤ -1 := by exact_mod_cast hzNeg
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hzPosReal : (1 : ℝ) ≤ z := by exact_mod_cast hzPos
    rw [abs_of_nonneg (by linarith)]
    exact hzPosReal

/-- Distinct parity lattices are one unit apart. -/
theorem one_le_dist_of_mem_parityLattice_of_ne {theta theta' : F2} {x y : ℝ}
    (hne : theta ≠ theta') (hx : x ∈ parityLattice theta)
    (hy : y ∈ parityLattice theta') :
    1 ≤ dist x y := by
  rcases f2_eq_zero_or_one theta with rfl | rfl <;>
    rcases f2_eq_zero_or_one theta' with rfl | rfl
  · exact False.elim (hne rfl)
  · exact one_le_dist_of_mem_parityLattice_zero_one hx hy
  · rw [dist_comm]
    exact one_le_dist_of_mem_parityLattice_zero_one hy hx
  · exact False.elim (hne rfl)

/-- If two nonempty sets are pairwise at distance at least one, then the sum of their
distances from any point is at least one. -/
theorem one_le_infDist_add_infDist_of_one_le_dist {alpha : Type*} [PseudoMetricSpace alpha]
    (s t : Set alpha) (hs : s.Nonempty) (ht : t.Nonempty)
    (hseparated : ∀ y ∈ s, ∀ z ∈ t, 1 ≤ dist y z) (x : alpha) :
    1 ≤ Metric.infDist x s + Metric.infDist x t := by
  by_contra hnot
  have hsum : Metric.infDist x s + Metric.infDist x t < 1 := lt_of_not_ge hnot
  let epsilon := (1 - (Metric.infDist x s + Metric.infDist x t)) / 3
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  have hsClose : Metric.infDist x s < Metric.infDist x s + epsilon := by
    linarith
  have htClose : Metric.infDist x t < Metric.infDist x t + epsilon := by
    linarith
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hs).mp hsClose
  obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff ht).mp htClose
  have hyx : dist y x < Metric.infDist x s + epsilon := by
    rw [dist_comm]
    exact hxy
  have hcontra : (1 : ℝ) < 1 := by
    calc
      1 ≤ dist y z := hseparated y hy z hz
      _ ≤ dist y x + dist x z := dist_triangle _ _ _
      _ < (Metric.infDist x s + epsilon) +
          (Metric.infDist x t + epsilon) := add_lt_add hyx hxz
      _ < 1 := by
        dsimp [epsilon]
        linarith
  exact (lt_irrefl 1) hcontra

/-- Distance from a real number to the parity lattice of `theta`. -/
def parityLatticeDistance (theta : F2) (r : ℝ) : ℝ :=
  Metric.infDist r (parityLattice theta)

/-- Distances to distinct parity lattices sum to at least one. -/
theorem one_le_parityLatticeDistance_add_of_ne (theta theta' : F2)
    (hne : theta ≠ theta') (r : ℝ) :
    1 ≤ parityLatticeDistance theta r + parityLatticeDistance theta' r := by
  exact one_le_infDist_add_infDist_of_one_le_dist
    (parityLattice theta) (parityLattice theta')
    (parityLattice_nonempty theta) (parityLattice_nonempty theta')
    (fun y hy z hz ↦ one_le_dist_of_mem_parityLattice_of_ne hne hy hz) r

/-- For distinct phases, the squared distances from any real number to the two parity lattices sum
to at least `1 / 2`. -/
theorem half_le_parityLatticeDistance_sq_add_sq_of_ne (theta theta' : F2)
    (hne : theta ≠ theta') (r : ℝ) :
    1 / 2 ≤ parityLatticeDistance theta r ^ 2 +
      parityLatticeDistance theta' r ^ 2 := by
  have hsum := one_le_parityLatticeDistance_add_of_ne theta theta' hne r
  have htheta : 0 ≤ parityLatticeDistance theta r := Metric.infDist_nonneg
  have htheta' : 0 ≤ parityLatticeDistance theta' r := Metric.infDist_nonneg
  nlinarith [sq_nonneg
    (parityLatticeDistance theta r - parityLatticeDistance theta' r)]

/-- Phase uniqueness: if a function has mean squared distance at most `4 * eta ^ 2` from both
`theta + 2 * ℤ` and `theta' + 2 * ℤ`, and `0 ≤ eta < 1 / 4`, then `theta = theta'`. -/
theorem parityPhase_unique_of_avg_sq_le {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (F : alpha → ℝ) (theta theta' : F2) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta < 1 / 4)
    (htheta : Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤
      4 * eta ^ 2)
    (htheta' : Probability.avg (fun x ↦ parityLatticeDistance theta' (F x) ^ 2) ≤
      4 * eta ^ 2) :
    theta = theta' := by
  by_contra hne
  have haverage : 1 / 2 ≤
      Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) +
        Probability.avg (fun x ↦ parityLatticeDistance theta' (F x) ^ 2) := by
    calc
      1 / 2 = Probability.avg (fun _x : alpha ↦ (1 / 2 : ℝ)) := by
        rw [Probability.avg_const]
      _ ≤ Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2 +
          parityLatticeDistance theta' (F x) ^ 2) := by
        apply Probability.avg_le_avg
        intro x
        exact half_le_parityLatticeDistance_sq_add_sq_of_ne theta theta' hne (F x)
      _ = Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) +
          Probability.avg (fun x ↦ parityLatticeDistance theta' (F x) ^ 2) := by
        rw [Probability.avg_add]
  nlinarith

/-- Phase uniqueness for three phases `thetaAB`, `thetaAC`, `thetaBC`: if `A` is close (mean squared
error at most `4 * eta ^ 2`) to the lattices of `thetaAB` and `thetaAC`, and `B` is close to those
of `thetaAB` and `thetaBC`, then all three phases agree. -/
theorem three_pairwise_parityPhases_unique
    {alpha beta : Type*} [Fintype alpha] [Nonempty alpha]
    [Fintype beta] [Nonempty beta]
    (A : alpha → ℝ) (B : beta → ℝ) (thetaAB thetaAC thetaBC : F2) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta < 1 / 4)
    (hAB_A : Probability.avg (fun x ↦ parityLatticeDistance thetaAB (A x) ^ 2) ≤ 4 * eta ^ 2)
    (hAC_A : Probability.avg (fun x ↦ parityLatticeDistance thetaAC (A x) ^ 2) ≤ 4 * eta ^ 2)
    (hAB_B : Probability.avg (fun x ↦ parityLatticeDistance thetaAB (B x) ^ 2) ≤ 4 * eta ^ 2)
    (hBC_B : Probability.avg (fun x ↦ parityLatticeDistance thetaBC (B x) ^ 2) ≤ 4 * eta ^ 2) :
    thetaAB = thetaAC ∧ thetaAB = thetaBC := by
  constructor
  · exact parityPhase_unique_of_avg_sq_le
      A thetaAB thetaAC eta heta hetaSmall hAB_A hAC_A
  · exact parityPhase_unique_of_avg_sq_le
      B thetaAB thetaBC eta heta hetaSmall hAB_B hBC_B

end
end Grassmann.BilinearForms
