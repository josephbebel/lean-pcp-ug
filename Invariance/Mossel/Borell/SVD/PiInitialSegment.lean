import Invariance.Mossel.Borell.SVD.PiCovariance

/-!
# Initial-coordinate replacement for finite product Gaussians

The reduction of the rectangular case of Corollary 5.2 of Mossel, *Gaussian bounds for noise
correlation of functions*, to the square case pads Gaussian vectors into a common ambient
finite coordinate space. This file proves the product-measure fact behind that padding: if the
first `n` coordinates of a standard `N`-dimensional product Gaussian are replaced by an
independent standard `n`-dimensional product Gaussian, the resulting `N`-dimensional vector is
still standard product Gaussian.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {n N : ℕ}

/-- Replace the first `n` coordinates of an ambient vector by a smaller vector. -/
def initialSegmentReplace (n N : ℕ) : ((Fin n → ℝ) × (Fin N → ℝ)) → (Fin N → ℝ) :=
  fun xz j => if hj : (j : ℕ) < n then xz.1 ⟨(j : ℕ), hj⟩ else xz.2 j

lemma measurable_initialSegmentReplace :
    Measurable (initialSegmentReplace n N) :=
  Measurable.of_eval fun j => by
    by_cases hj : (j : ℕ) < n
    · simp [initialSegmentReplace, hj]
      exact (measurable_pi_apply (⟨(j : ℕ), hj⟩ : Fin n)).comp measurable_fst
    · simp [initialSegmentReplace, hj]
      exact (measurable_pi_apply j).comp measurable_snd

lemma prod_initialSegment_mul_complement
    {M : Type*} [CommMonoid M] (h : n ≤ N) (a : Fin N → M) :
    (∏ i : Fin n, a (Fin.castLE h i)) *
        (∏ j : Fin N, if (j : ℕ) < n then (1 : M) else a j) =
      ∏ j : Fin N, a j := by
  let e : Fin n ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  let p : Fin N → Prop := fun j => (j : ℕ) < n
  have hfilter : Finset.univ.filter p = Finset.univ.map e := by
    ext j
    simp [p, e]
    constructor
    · intro hj
      exact ⟨⟨j, hj⟩, by ext; rfl⟩
    · intro hmem
      rcases hmem with ⟨i, hi⟩
      rw [← hi]
      exact i.2
  have hfirst :
      (∏ i : Fin n, a (Fin.castLE h i)) = ∏ j ∈ Finset.univ.filter p, a j := by
    rw [hfilter, Finset.prod_map]
    rfl
  have hsecond :
      (∏ j : Fin N, if p j then (1 : M) else a j) =
        ∏ j ∈ Finset.univ.filter (fun j => ¬ p j), a j := by
    rw [Finset.prod_ite]
    simp
  calc
    (∏ i : Fin n, a (Fin.castLE h i)) *
        (∏ j : Fin N, if (j : ℕ) < n then (1 : M) else a j)
        = (∏ j ∈ Finset.univ.filter p, a j) *
            (∏ j ∈ Finset.univ.filter (fun j => ¬ p j), a j) := by
              rw [hfirst, hsecond]
    _ = ∏ j : Fin N, a j := by
          exact Finset.prod_filter_mul_prod_filter_not Finset.univ p a

lemma initialSegmentReplace_preimage_pi
    (h : n ≤ N) (s : Fin N → Set ℝ) :
    initialSegmentReplace n N ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun i : Fin n => s (Fin.castLE h i))) ×ˢ
        (Set.univ.pi (fun j : Fin N => if (j : ℕ) < n then Set.univ else s j)) := by
  ext xz
  constructor
  · intro hx
    constructor
    · intro i _hi
      have hcoord := hx (Fin.castLE h i) (by simp)
      simp [initialSegmentReplace] at hcoord ⊢
      exact hcoord
    · intro j _hj
      by_cases hj : (j : ℕ) < n
      · simp [hj]
      · have hcoord := hx j (by simp)
        simp [initialSegmentReplace, hj] at hcoord ⊢
        exact hcoord
  · intro hx j _hj
    by_cases hj : (j : ℕ) < n
    · have hcoord := hx.1 ⟨(j : ℕ), hj⟩ (by simp)
      simp [initialSegmentReplace, hj] at hcoord ⊢
      exact hcoord
    · have hcoord := hx.2 j (by simp)
      simp [initialSegmentReplace, hj] at hcoord ⊢
      exact hcoord

/--
Replacing the first `n` coordinates of a standard ambient Gaussian by an
independent standard `n`-vector preserves the ambient product Gaussian.
-/
theorem gaussianPi_prod_map_initialSegmentReplace
    (h : n ≤ N) :
    ((gaussianPi n).prod (gaussianPi N)).map (initialSegmentReplace n N) =
      gaussianPi N := by
  classical
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  symm
  refine Measure.pi_eq ?_
  intro s hs
  have hmeas_target : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi hs
  rw [Measure.map_apply measurable_initialSegmentReplace hmeas_target]
  rw [initialSegmentReplace_preimage_pi h]
  rw [Measure.prod_prod]
  have hleft_eval :
      gaussianPi n (Set.univ.pi (fun i : Fin n => s (Fin.castLE h i))) =
        ∏ i : Fin n, γ (s (Fin.castLE h i)) := by
    simp [gaussianPi, γ, Measure.pi_pi]
  have hright_eval :
      gaussianPi N
          (Set.univ.pi (fun j : Fin N => if (j : ℕ) < n then Set.univ else s j)) =
        ∏ j : Fin N, γ (if (j : ℕ) < n then Set.univ else s j) := by
    simp [gaussianPi, γ, Measure.pi_pi]
  rw [hleft_eval, hright_eval]
  have hright_prod :
      (∏ j : Fin N, γ (if (j : ℕ) < n then Set.univ else s j)) =
        ∏ j : Fin N, if (j : ℕ) < n then (1 : ENNReal) else γ (s j) := by
    refine Finset.prod_congr rfl ?_
    intro j _hj
    by_cases hj : (j : ℕ) < n
    · simp [hj]
    · simp [hj]
  rw [hright_prod]
  exact prod_initialSegment_mul_complement
    (n := n) (N := N) (M := ENNReal) h (fun j => γ (s j))

end

end Invariance.Mossel
