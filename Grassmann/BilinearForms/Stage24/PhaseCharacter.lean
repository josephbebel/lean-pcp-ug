import Grassmann.BilinearForms.Phase.Derivatives
import Grassmann.BilinearForms.JointRowReadout
import Grassmann.BilinearForms.PhaseType.Lattice
import Grassmann.BilinearForms.PhaseKernel.SubgroupVariance

/-!
# Row width two: the additive character lemma

Let `a` be a real function on `F₂^q` and `theta : F₂^q → F₂` a phase map such that every derivative
`D_t a` has mean squared distance at most `4η²` from the parity lattice `theta t + 2 * ℤ`. Parity
lattices are closed under addition and their distance functions are subadditive, so by the cocycle
identity `D_{s+t} a (x) = D_s a (x + t) + D_t a (x)` the derivative `D_{s+t} a` is within
`16η²` of the lattice of `theta s + theta t`. When `20η² < 1/2` phase uniqueness forces
`theta (s + t) = theta s + theta t`, and binary linear duality gives `theta t = v ⬝ t` for some
`v ∈ F₂^q` (`exists_dotProduct_eq_phase_of_avg_sq_parityLatticeDistance_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Adding points in two parity lattices gives a point in the sum-phase lattice. -/
theorem add_mem_parityLattice {theta theta' : F2} {x y : ℝ}
    (hx : x ∈ parityLattice theta) (hy : y ∈ parityLattice theta') :
    x + y ∈ parityLattice (theta + theta') := by
  rcases f2_eq_zero_or_one theta with rfl | rfl <;>
    rcases f2_eq_zero_or_one theta' with rfl | rfl
  · obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    refine ⟨k + l, ?_⟩
    simp only [phaseBitReal_zero, zero_add]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    refine ⟨k + l, ?_⟩
    simp only [phaseBitReal_zero, phaseBitReal_one, zero_add]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    refine ⟨k + l, ?_⟩
    simp only [phaseBitReal_zero, phaseBitReal_one, add_zero]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    have hone : (1 : F2) + 1 = 0 := by decide
    refine ⟨k + l + 1, ?_⟩
    rw [hone]
    simp only [phaseBitReal_zero, phaseBitReal_one]
    push_cast
    ring

/-- If `u` contains all sums `x + y` with `x ∈ s` and `y ∈ t`, then the distance from `r + r'` to
`u` is at most the distance from `r` to `s` plus the distance from `r'` to `t`. -/
theorem infDist_add_le_infDist_add_infDist (s t u : Set ℝ)
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hadd : ∀ x ∈ s, ∀ y ∈ t, x + y ∈ u) (r r' : ℝ) :
    Metric.infDist (r + r') u ≤ Metric.infDist r s + Metric.infDist r' t := by
  by_contra hnot
  have hgap : Metric.infDist r s + Metric.infDist r' t <
      Metric.infDist (r + r') u := lt_of_not_ge hnot
  let epsilon := (Metric.infDist (r + r') u -
    (Metric.infDist r s + Metric.infDist r' t)) / 3
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  have hsClose : Metric.infDist r s < Metric.infDist r s + epsilon := by
    linarith
  have htClose : Metric.infDist r' t < Metric.infDist r' t + epsilon := by
    linarith
  obtain ⟨x, hx, hrx⟩ := (Metric.infDist_lt_iff hs).mp hsClose
  obtain ⟨y, hy, hr'y⟩ := (Metric.infDist_lt_iff ht).mp htClose
  have htarget : Metric.infDist (r + r') u ≤ dist (r + r') (x + y) :=
    Metric.infDist_le_dist_of_mem (hadd x hx y hy)
  have hdist : dist (r + r') (x + y) ≤ dist r x + dist r' y :=
    dist_add_add_le _ _ _ _
  have hupper : dist (r + r') (x + y) <
      (Metric.infDist r s + epsilon) +
        (Metric.infDist r' t + epsilon) :=
    hdist.trans_lt (add_lt_add hrx hr'y)
  have hcontra : Metric.infDist (r + r') u < Metric.infDist (r + r') u := by
    calc
      Metric.infDist (r + r') u ≤ dist (r + r') (x + y) := htarget
      _ < (Metric.infDist r s + epsilon) +
          (Metric.infDist r' t + epsilon) := hupper
      _ < Metric.infDist (r + r') u := by
        dsimp [epsilon]
        linarith
  exact (lt_irrefl _) hcontra

/-- Subadditivity of the parity-lattice distance: the distance from `r + r'` to the lattice of
`theta + theta'` is at most the sum of the distances from `r` and `r'` to the lattices of `theta`
and `theta'`. -/
theorem parityLatticeDistance_add_le (theta theta' : F2) (r r' : ℝ) :
    parityLatticeDistance (theta + theta') (r + r') ≤
      parityLatticeDistance theta r + parityLatticeDistance theta' r' := by
  exact infDist_add_le_infDist_add_infDist
    (parityLattice theta) (parityLattice theta') (parityLattice (theta + theta'))
    (parityLattice_nonempty theta) (parityLattice_nonempty theta')
    (fun x hx y hy ↦ add_mem_parityLattice hx hy) r r'

/-- If every derivative `D_t a` has mean squared distance at most `4 * eta ^ 2` from the lattice of
`theta t`, then `D_{s+t} a` has mean squared distance at most `16 * eta ^ 2` from the lattice of
`theta s + theta t`. -/
theorem avg_sq_parityLatticeDistance_additiveDerivative_add_le {q : ℕ}
    (a : (Fin q → F2) → ℝ) (theta : (Fin q → F2) → F2) (eta : ℝ)
    (hphase : ∀ t, Probability.avg (fun x ↦
      parityLatticeDistance (theta t) (additiveDerivative t a x) ^ 2) ≤ 4 * eta ^ 2)
    (s t : Fin q → F2) :
    Probability.avg (fun x ↦ parityLatticeDistance (theta s + theta t)
      (additiveDerivative (s + t) a x) ^ 2) ≤ 16 * eta ^ 2 := by
  have hpointwise (x : Fin q → F2) :
      parityLatticeDistance (theta s + theta t)
          (additiveDerivative (s + t) a x) ^ 2 ≤
        2 * parityLatticeDistance (theta s)
            (additiveDerivative s a (x + t)) ^ 2 +
          2 * parityLatticeDistance (theta t) (additiveDerivative t a x) ^ 2 := by
    rw [additiveDerivative_add]
    have hsubadd := parityLatticeDistance_add_le (theta s) (theta t)
      (additiveDerivative s a (x + t)) (additiveDerivative t a x)
    have hleft : 0 ≤ parityLatticeDistance (theta s + theta t)
        (additiveDerivative s a (x + t) + additiveDerivative t a x) :=
      Metric.infDist_nonneg
    have hsNonneg : 0 ≤ parityLatticeDistance (theta s)
        (additiveDerivative s a (x + t)) := Metric.infDist_nonneg
    have htNonneg : 0 ≤ parityLatticeDistance (theta t)
        (additiveDerivative t a x) := Metric.infDist_nonneg
    nlinarith [sq_nonneg
      (parityLatticeDistance (theta s) (additiveDerivative s a (x + t)) -
        parityLatticeDistance (theta t) (additiveDerivative t a x))]
  calc
    Probability.avg (fun x ↦ parityLatticeDistance (theta s + theta t)
        (additiveDerivative (s + t) a x) ^ 2) ≤
        Probability.avg (fun x ↦
          2 * parityLatticeDistance (theta s)
              (additiveDerivative s a (x + t)) ^ 2 +
            2 * parityLatticeDistance (theta t)
              (additiveDerivative t a x) ^ 2) := Probability.avg_le_avg hpointwise
    _ = 2 * Probability.avg (fun x ↦ parityLatticeDistance (theta s)
          (additiveDerivative s a (x + t)) ^ 2) +
        2 * Probability.avg (fun x ↦ parityLatticeDistance (theta t)
          (additiveDerivative t a x) ^ 2) := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
    _ = 2 * Probability.avg (fun x ↦ parityLatticeDistance (theta s)
          (additiveDerivative s a x) ^ 2) +
        2 * Probability.avg (fun x ↦ parityLatticeDistance (theta t)
          (additiveDerivative t a x) ^ 2) := by
      rw [avg_add_right t (fun x ↦
        parityLatticeDistance (theta s) (additiveDerivative s a x) ^ 2)]
    _ ≤ 16 * eta ^ 2 := by
      have hsBound := hphase s
      have htBound := hphase t
      linarith

/-- Character lemma: if `theta 0 = 0`, every derivative `D_t a` has mean squared distance at most
`4 * eta ^ 2` from the lattice of `theta t`, and `20 * eta ^ 2 < 1 / 2`, then `theta` is additive
and `theta t = v ⬝ t` for some `v ∈ F₂^q`. -/
theorem exists_dotProduct_eq_phase_of_avg_sq_parityLatticeDistance_le {q : ℕ}
    (a : (Fin q → F2) → ℝ) (theta : (Fin q → F2) → F2) (eta : ℝ)
    (hthetaZero : theta 0 = 0)
    (hphase : ∀ t, Probability.avg (fun x ↦
      parityLatticeDistance (theta t) (additiveDerivative t a x) ^ 2) ≤ 4 * eta ^ 2)
    (hetaSmall : 20 * eta ^ 2 < 1 / 2) :
    (∀ s t, theta (s + t) = theta s + theta t) ∧
      ∃ v : Fin q → F2, ∀ t, theta t = dotProduct v t := by
  have hadditive : ∀ s t, theta (s + t) = theta s + theta t := by
    intro s t
    by_contra hne
    have hcombined := avg_sq_parityLatticeDistance_additiveDerivative_add_le
      a theta eta hphase s t
    have hseparation : 1 / 2 ≤
        Probability.avg (fun x ↦ parityLatticeDistance (theta s + theta t)
          (additiveDerivative (s + t) a x) ^ 2) +
        Probability.avg (fun x ↦ parityLatticeDistance (theta (s + t))
          (additiveDerivative (s + t) a x) ^ 2) := by
      calc
        1 / 2 = Probability.avg (fun _x : Fin q → F2 ↦ (1 / 2 : ℝ)) := by
          rw [Probability.avg_const]
        _ ≤ Probability.avg (fun x ↦
            parityLatticeDistance (theta s + theta t)
                (additiveDerivative (s + t) a x) ^ 2 +
              parityLatticeDistance (theta (s + t))
                (additiveDerivative (s + t) a x) ^ 2) := by
          apply Probability.avg_le_avg
          intro x
          exact half_le_parityLatticeDistance_sq_add_sq_of_ne
            (theta s + theta t) (theta (s + t)) (Ne.symm hne)
              (additiveDerivative (s + t) a x)
        _ = Probability.avg (fun x ↦ parityLatticeDistance (theta s + theta t)
              (additiveDerivative (s + t) a x) ^ 2) +
            Probability.avg (fun x ↦ parityLatticeDistance (theta (s + t))
              (additiveDerivative (s + t) a x) ^ 2) := by
          rw [Probability.avg_add]
    have horiginal := hphase (s + t)
    nlinarith
  refine ⟨hadditive, ?_⟩
  let ell : (Fin q → F2) →ₗ[F2] F2 :=
    { toFun := theta
      map_add' := hadditive
      map_smul' := by
        intro c t
        rcases f2_eq_zero_or_one c with rfl | rfl
        · simp [hthetaZero]
        · simp }
  obtain ⟨v, hv⟩ := dotFunctional_surjective ell
  refine ⟨v, ?_⟩
  intro t
  have ht := LinearMap.congr_fun hv t
  change dotProduct v t = theta t at ht
  exact ht.symm

end
end Grassmann.BilinearForms
