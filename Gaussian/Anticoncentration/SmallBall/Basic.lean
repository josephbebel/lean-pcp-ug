import Gaussian.Anticoncentration.AffineIntervalMass
import Gaussian.Anticoncentration.SmallBall.Prelude
open Finset

/-!
# Multilinear polynomial small-ball reductions

Structural reductions for the multivariate Gaussian small-ball theorem, for a multilinear
polynomial `q` evaluated at a standard Gaussian vector.

## Main results

* `gaussianPi_real_interval_eval_le_shifted_sublevel`: the mass of `σ < q.eval z ≤ σ + η`
  is at most the mass of the centered sublevel set `|(q - const (σ + η/2)).eval z| ≤ η/2`.
* `exists_evalOnStdBoolHalf_abs_sub_const_ge_one_of_variance_one`: if `q` has Gaussian
  variance `1`, then every constant shift of `q` has a cube point in `{-1,1}^n` where it has
  absolute value at least `1`.
* `gaussianPi_real_interval_eval_le_of_variance_one`: for `q` of variance `1` with nonzero
  degree-one part, the interval mass is at most `(η + 2t)/√(2π) + 3 W/t²`, where `W` is the
  Fourier weight of `q` on sets of size at least `2` (comparison with the affine part of `q`).

Turning the nontriviality point into a quantitative sublevel-volume bound is the multivariate
Remez / Carbery–Wright step, which is not part of this file.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

namespace SmallBall
open Boolean Slice Invariance.FKMW

/-- The affine part of `q`: its constant coefficient plus its degree-one terms. -/
def affinePart
    {n : ℕ} (q : MultilinearPoly n) : MultilinearPoly n :=
  MultilinearPoly.const n (q.coeff ∅) +
    ∑ i : Fin n, q.coeff ({i} : Finset (Fin n)) • MultilinearPoly.coord n i

/-- The Fourier weight of `q` above degree one: `∑_{|S| ≥ 2} q̂(S)²`. -/
def higherCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) : ℝ :=
  ∑ S : Finset (Fin n),
    if 2 ≤ S.card then (q.coeff S) ^ 2 else 0

/-- The Fourier weight of `q` at degree one: `∑_i q̂({i})²`. -/
def singletonCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) : ℝ :=
  ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n))) ^ 2

/-- The degree-one coefficient `q̂({i})`, divided by the norm `√(∑_j q̂({j})²)` of the
degree-one part, so that these coefficients form a unit vector when that norm is nonzero. -/
def normalizedSingletonCoeff
    {n : ℕ} (q : MultilinearPoly n) (i : Fin n) : ℝ :=
  q.coeff ({i} : Finset (Fin n)) / Real.sqrt (singletonCoeffSqSum q)

/-- The constant coefficient of `q` plus the normalized degree-one part
`∑_i normalizedSingletonCoeff q i • x_i`. -/
def normalizedAffinePart
    {n : ℕ} (q : MultilinearPoly n) : MultilinearPoly n :=
  MultilinearPoly.const n (q.coeff ∅) +
    ∑ i : Fin n, normalizedSingletonCoeff q i • MultilinearPoly.coord n i

/-- The squared distance `∑_i (q̂({i}) - normalizedSingletonCoeff q i)²` between the
degree-one coefficients of `q` and their normalization. -/
def singletonNormalizationError
    {n : ℕ} (q : MultilinearPoly n) : ℝ :=
  ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2

lemma singletonCoeffSqSum_add_higherCoeffSqSum_eq_nonemptyCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) :
    singletonCoeffSqSum q + higherCoeffSqSum q = nonemptyCoeffSqSum q := by
  classical
  have hhigher :
      higherCoeffSqSum q =
        Finset.sum
          (Finset.filter (fun S : Finset (Fin n) => 2 ≤ S.card)
            (Finset.univ.erase ∅ : Finset (Finset (Fin n))))
          (fun S => (q.coeff S) ^ 2) := by
    unfold higherCoeffSqSum
    rw [Finset.sum_filter]
    rw [← Finset.sum_erase_add (s := (Finset.univ : Finset (Finset (Fin n)))) (a := ∅)]
    · simp
    · simp
  have hsplit :
      Finset.sum
          (Finset.filter (fun S : Finset (Fin n) => ¬ 2 ≤ S.card)
            (Finset.univ.erase ∅ : Finset (Finset (Fin n))))
          (fun S => (q.coeff S) ^ 2)
        =
      singletonCoeffSqSum q := by
    have hset :
        Finset.filter (fun S : Finset (Fin n) => ¬ 2 ≤ S.card)
            (Finset.univ.erase ∅ : Finset (Finset (Fin n)))
          =
        (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))) := by
      ext S
      constructor
      · intro hS
        rcases Finset.mem_filter.1 hS with ⟨hS, hnot2⟩
        have hS0 : S ≠ ∅ := (Finset.mem_erase.1 hS).1
        have hcard_eq_one : S.card = 1 := by
          have hlt2 : S.card < 2 := Nat.lt_of_not_ge hnot2
          have hpos : 0 < S.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          omega
        rcases Finset.card_eq_one.mp hcard_eq_one with ⟨i, hi⟩
        subst hi
        simp
      · intro hS
        rcases Finset.mem_image.1 hS with ⟨i, -, hi⟩
        subst hi
        simp
    rw [hset, singletonCoeffSqSum, Finset.sum_image]
    · intro i _ j _ hij
      exact Finset.singleton_injective hij
  unfold nonemptyCoeffSqSum
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ.erase ∅ : Finset (Finset (Fin n))))
    (p := fun S : Finset (Fin n) => 2 ≤ S.card)
    (f := fun S => (q.coeff S) ^ 2)]
  rw [← hhigher, hsplit]
  ring

lemma gaussianVariance_eval_eq_singletonCoeffSqSum_add_higherCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) :
    gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 =
      singletonCoeffSqSum q + higherCoeffSqSum q := by
  have hmean : gaussianMean n (fun z => q.eval z) = q.coeff ∅ :=
    gaussianMean_eval_eq_coeff_empty (n := n) q
  have hsq :
      gaussianMean n (fun z => (q.eval z) ^ 2) = (q.coeff ∅) ^ 2 + Gaussian.SmallBall.nonemptyCoeffSqSum q :=
    gaussianMean_eval_sq_eq_coeff_empty_sq_add_sum_erase (n := n) q
  have hsplit :
      singletonCoeffSqSum q + higherCoeffSqSum q = nonemptyCoeffSqSum q :=
    singletonCoeffSqSum_add_higherCoeffSqSum_eq_nonemptyCoeffSqSum (n := n) q
  rw [hmean, hsq, hsplit]
  ring

@[simp] lemma affinePart_coeff_empty
    {n : ℕ} (q : MultilinearPoly n) :
    (affinePart q).coeff ∅ = q.coeff ∅ := by
  classical
  simp [affinePart, MultilinearPoly.const, MultilinearPoly.coord, Finset.empty_ne_singleton]

@[simp] lemma affinePart_coeff_singleton
    {n : ℕ} (q : MultilinearPoly n) (i : Fin n) :
    (affinePart q).coeff ({i} : Finset (Fin n)) = q.coeff ({i} : Finset (Fin n)) := by
  classical
  simp [affinePart, MultilinearPoly.const, MultilinearPoly.coord, Finset.mem_univ]

lemma affinePart_coeff_eq_zero_of_not_empty_or_singleton
    {n : ℕ} (q : MultilinearPoly n) (S : Finset (Fin n))
    (hS0 : S ≠ ∅) (hS1 : ¬ ∃ i : Fin n, S = ({i} : Finset (Fin n))) :
    (affinePart q).coeff S = 0 := by
  classical
  have hSi : ∀ i : Fin n, S ≠ ({i} : Finset (Fin n)) := by
    intro i hEq
    exact hS1 ⟨i, hEq⟩
  simp [affinePart, MultilinearPoly.const, MultilinearPoly.coord, hS0, hSi]

lemma affinePart_eval
    {n : ℕ} (q : MultilinearPoly n) (x : Fin n → ℝ) :
    (affinePart q).eval x =
      q.coeff ∅ +
        linearFunctional (fun i => q.coeff ({i} : Finset (Fin n))) x := by
  classical
  rw [affinePart, eval_add, Invariance.FKMW.CutoffMassCube.eval_sum_finset]
  have hconst : (MultilinearPoly.const n (q.coeff ∅)).eval x = q.coeff ∅ := by
    unfold MultilinearPoly.eval MultilinearPoly.const
    rw [Fintype.sum_eq_single ∅]
    · simp
    · intro S hS
      by_cases hSe : S = ∅
      · exact (hS hSe).elim
      · simp [hSe]
  rw [hconst]
  simp [eval_smul, Invariance.FKMW.CutoffMassCube.coord_eval, linearFunctional]

lemma higherPart_coeff_empty
    {n : ℕ} (q : MultilinearPoly n) :
    (q - affinePart q).coeff ∅ = 0 := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, affinePart_coeff_empty]
  ring

lemma higherPart_coeff_singleton
    {n : ℕ} (q : MultilinearPoly n) (i : Fin n) :
    (q - affinePart q).coeff ({i} : Finset (Fin n)) = 0 := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, affinePart_coeff_singleton]
  ring

lemma higherPart_eval
    {n : ℕ} (q : MultilinearPoly n) (x : Fin n → ℝ) :
    (q - affinePart q).eval x =
      q.eval x - (linearFunctional (fun i => q.coeff ({i} : Finset (Fin n))) x + q.coeff ∅) := by
  have hneg : (-affinePart q).eval x = - (affinePart q).eval x := by
    simp [MultilinearPoly.eval]
  rw [sub_eq_add_neg, eval_add, hneg, affinePart_eval]
  ring

lemma higherPart_coeff_eq_of_card_ge_two
    {n : ℕ} (q : MultilinearPoly n) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) :
    (q - affinePart q).coeff S = q.coeff S := by
  have hS0 : S ≠ ∅ := by
    intro hEq
    simp [hEq] at hS
  have hS1 : ¬ ∃ i : Fin n, S = ({i} : Finset (Fin n)) := by
    intro h
    rcases h with ⟨i, hi⟩
    simp [hi] at hS
  rw [sub_eq_add_neg, coeff_add, coeff_neg, affinePart_coeff_eq_zero_of_not_empty_or_singleton
    (q := q) (S := S) hS0 hS1]
  simp

lemma gaussianMean_eval_sq_higherPart_eq_higherCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) :
    gaussianMean n (fun z => ((q - affinePart q).eval z) ^ 2) = higherCoeffSqSum q := by
  classical
  rw [gaussianMean_eval_sq_eq_sum_coeff_sq]
  unfold higherCoeffSqSum
  refine Finset.sum_congr rfl ?_
  intro S hS
  by_cases hcard : 2 ≤ S.card
  · rw [ite_eq_left hcard, higherPart_coeff_eq_of_card_ge_two (q := q) (S := S) hcard]
  · have hlt : S.card < 2 := Nat.lt_of_not_ge hcard
    rw [ite_eq_right hcard]
    have hcoeff0 : (q - affinePart q).coeff S = 0 := by
      rcases Nat.lt_succ_iff.mp hlt with hle1
      by_cases hS0 : S = ∅
      · subst hS0
        exact higherPart_coeff_empty (q := q)
      · have hcard_eq_one : S.card = 1 := by
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          omega
        rcases Finset.card_eq_one.mp hcard_eq_one with ⟨i, hi⟩
        subst hi
        exact higherPart_coeff_singleton (q := q) i
    simp [hcoeff0]

lemma integrable_sq_eval_higherPart
    {n : ℕ} (q : MultilinearPoly n) :
    MeasureTheory.Integrable (fun z : Fin n → ℝ => (((q - affinePart q).eval z) ^ 2)) (gaussianPi n) := by
  simpa [pow_two] using
    (Gaussian.Multilinear.integrable_eval_mul_eval
      (n := n) (p := q - affinePart q) (q := q - affinePart q))

lemma gaussianL2Distance_sq_eval_affinePart_eq_higherCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) :
    (gaussianL2Distance' n
      (fun z => q.eval z)
      (fun z =>
        linearFunctional (fun i => q.coeff ({i} : Finset (Fin n))) z + q.coeff ∅)) ^ 2
        = higherCoeffSqSum q := by
  have hsq_nonneg :
      0 ≤ ∫ x : Fin n → ℝ,
        ((q.eval x) -
          (linearFunctional (fun i => q.coeff ({i} : Finset (Fin n))) x + q.coeff ∅)) ^ 2
          ∂(gaussianPi n) := by
    exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  unfold gaussianL2Distance'
  rw [Real.sq_sqrt]
  · rw [MeasureTheory.integral_congr_ae]
    · exact gaussianMean_eval_sq_higherPart_eq_higherCoeffSqSum (n := n) q
    · exact Filter.Eventually.of_forall (fun z => by
        show
          (q.eval z - (linearFunctional (fun i => q.coeff ({i} : Finset (Fin n))) z + q.coeff ∅)) ^ 2
            = ((q - affinePart q).eval z) ^ 2
        rw [higherPart_eval])
  · exact hsq_nonneg

/-- The Gaussian mass of the interval event `σ < q(z) ≤ σ + η` is at most the mass of the
centered sublevel set `|q(z) - (σ + η/2)| ≤ η/2`. -/
theorem gaussianPi_real_interval_eval_le_shifted_sublevel
    {n : ℕ} (q : MultilinearPoly n) (σ η : ℝ) :
    (gaussianPi n).real {z | σ < q.eval z ∧ q.eval z ≤ σ + η} ≤
      (gaussianPi n).real {z | |(q - MultilinearPoly.const n (σ + η / 2)).eval z| ≤ η / 2} := by
  refine MeasureTheory.measureReal_mono ?_
  intro z hz
  have hsub :=
    interval_preimage_subset_abs_sublevel_midpoint (u := fun x => q.eval x) (σ := σ) (η := η) hz
  change |(q - MultilinearPoly.const n (σ + η / 2)).eval z| ≤ η / 2
  have hsub' : |q.eval z + (-(σ + η / 2))| ≤ η / 2 := by
    simpa [sub_eq_add_neg] using hsub
  rw [sub_eq_add_neg, eval_add]
  simp [MultilinearPoly.const, MultilinearPoly.eval]
  simpa [MultilinearPoly.eval, add_assoc, add_left_comm, add_comm] using hsub'

/-- If `q` has Gaussian variance `1`, then for every constant `c` some point of the cube
`{-1,1}^n` has `|q - c| ≥ 1`. -/
theorem exists_evalOnStdBoolHalf_abs_sub_const_ge_one_of_variance_one
    {n : ℕ} (q : MultilinearPoly n) (c : ℝ)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1) :
    ∃ x : Fin n → Bool,
      1 ≤ |CubeGaussian.evalOnStdBoolHalf (n := n) (q - MultilinearPoly.const n c) x| := by
  have hsq :
      1 ≤ gaussianMean n (fun z => ((q - MultilinearPoly.const n c).eval z) ^ 2) :=
    one_le_gaussianMean_eval_sq_sub_const_of_variance_one (n := n) (q := q) (c := c) hvar
  exact exists_evalOnStdBoolHalf_abs_ge_one_of_one_le_gaussianMean_eval_sq
    (n := n) (q := q - MultilinearPoly.const n c) hsq

theorem exists_evalOnStdBoolHalf_abs_sub_midpoint_ge_one_of_variance_one
    {n : ℕ} (q : MultilinearPoly n) (σ η : ℝ)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1) :
    ∃ x : Fin n → Bool,
      1 ≤
        |CubeGaussian.evalOnStdBoolHalf (n := n)
            (q - MultilinearPoly.const n (σ + η / 2)) x| := by
  exact exists_evalOnStdBoolHalf_abs_sub_const_ge_one_of_variance_one
    (n := n) (q := q) (c := σ + η / 2) hvar

/-- Interval mass for a polynomial whose degree-one coefficients form a unit vector: comparing
`q` with its affine part in Gaussian `L²` gives
`P(σ < q ≤ σ + η) ≤ (η + 2t)/√(2π) + W/t²`, with `W = higherCoeffSqSum q`. -/
theorem gaussianPi_real_interval_eval_le_of_singleton_norm_one
    {n : ℕ} (q : MultilinearPoly n) (σ η t : ℝ)
    (hsingleton :
      ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n))) ^ 2 = 1)
    (hη_nonneg : 0 ≤ η)
    (ht : 0 < t) :
    (gaussianPi n).real {z | σ < q.eval z ∧ q.eval z ≤ σ + η} ≤
      (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) + higherCoeffSqSum q / t ^ 2 := by
  have hL2 :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ =>
          (q.eval x -
            (linearFunctional (fun i => q.coeff ({i} : Finset (Fin n))) x + q.coeff ∅)) ^ 2)
        (gaussianPi n) := by
    convert integrable_sq_eval_higherPart (n := n) q using 1
    funext x
    rw [higherPart_eval]
  have hdist :
      (gaussianL2Distance' n
        (fun z => q.eval z)
        (fun z => linearFunctional (fun i => q.coeff ({i} : Finset (Fin n))) z + q.coeff ∅)) ^ 2
        = higherCoeffSqSum q := by
    exact gaussianL2Distance_sq_eval_affinePart_eq_higherCoeffSqSum (n := n) q
  have hinterval :=
    gaussianPi_real_interval_le_of_l2_close_affine
      (n := n)
      (u := fun z => q.eval z)
      (v := fun i => q.coeff ({i} : Finset (Fin n)))
      (hv := hsingleton)
      (c := q.coeff ∅)
      (σ := σ) (η := η) (t := t)
      hη_nonneg ht hL2
  calc
    (gaussianPi n).real {z | σ < q.eval z ∧ q.eval z ≤ σ + η}
      ≤
        (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
          (gaussianL2Distance' n
            (fun z => q.eval z)
            (fun z => linearFunctional (fun i => q.coeff ({i} : Finset (Fin n))) z + q.coeff ∅)) ^ 2 / t ^ 2 := hinterval
    _ = (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) + higherCoeffSqSum q / t ^ 2 := by
          rw [hdist]

lemma normalizedSingletonCoeff_sq_sum_eq_one
    {n : ℕ} (q : MultilinearPoly n)
    (hpos : 0 < singletonCoeffSqSum q) :
    ∑ i : Fin n, (normalizedSingletonCoeff q i) ^ 2 = 1 := by
  have hsqrt_pos : 0 < Real.sqrt (singletonCoeffSqSum q) := Real.sqrt_pos.2 hpos
  have hsqrt_ne : Real.sqrt (singletonCoeffSqSum q) ≠ 0 := ne_of_gt hsqrt_pos
  unfold normalizedSingletonCoeff singletonCoeffSqSum
  calc
    ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) / Real.sqrt (∑ i : Fin n, (q.coeff ({i} : Finset (Fin n))) ^ 2)) ^ 2
      =
    (∑ i : Fin n, (q.coeff ({i} : Finset (Fin n))) ^ 2) / (Real.sqrt (∑ i : Fin n, (q.coeff ({i} : Finset (Fin n))) ^ 2)) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro i hi
        field_simp
    _ = singletonCoeffSqSum q / (Real.sqrt (singletonCoeffSqSum q)) ^ 2 := by
        simp [singletonCoeffSqSum]
    _ = 1 := by
        rw [Real.sq_sqrt (le_of_lt hpos)]
        field_simp [hsqrt_ne]

lemma singletonNormalizationError_eq
    {n : ℕ} (q : MultilinearPoly n) :
    singletonNormalizationError q =
      ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2 := by
  rfl

lemma singletonNormalizationError_eq_sq_mul_singletonCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) :
    singletonNormalizationError q =
      (1 - (Real.sqrt (singletonCoeffSqSum q))⁻¹) ^ 2 * singletonCoeffSqSum q := by
  classical
  by_cases hzero : singletonCoeffSqSum q = 0
  · unfold singletonNormalizationError normalizedSingletonCoeff
    rw [hzero]
    have hsum0 : ∑ i : Fin n, q.coeff ({i} : Finset (Fin n)) ^ 2 = 0 := by
      simpa [singletonCoeffSqSum] using hzero
    simp [hsum0]
  · have hsqrt_ne : Real.sqrt (singletonCoeffSqSum q) ≠ 0 := by
      have hnonneg : 0 ≤ singletonCoeffSqSum q := by
        unfold singletonCoeffSqSum
        positivity
      apply Real.sqrt_ne_zero'.mpr
      exact lt_of_le_of_ne hnonneg (by simpa [eq_comm] using hzero)
    have hsum :
        singletonNormalizationError q =
          ∑ i : Fin n,
            ((1 - (Real.sqrt (singletonCoeffSqSum q))⁻¹) * q.coeff ({i} : Finset (Fin n))) ^ 2 := by
      unfold singletonNormalizationError normalizedSingletonCoeff
      refine Finset.sum_congr rfl ?_
      intro i hi
      field_simp [hsqrt_ne]
    rw [hsum]
    let c : ℝ := (1 - (Real.sqrt (singletonCoeffSqSum q))⁻¹)
    calc
      ∑ i : Fin n, (c * q.coeff ({i} : Finset (Fin n))) ^ 2
        = ∑ i : Fin n, c ^ 2 * (q.coeff ({i} : Finset (Fin n))) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = c ^ 2 * ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n))) ^ 2 := by
            rw [Finset.mul_sum]
      _ = (1 - (Real.sqrt (singletonCoeffSqSum q))⁻¹) ^ 2 * singletonCoeffSqSum q := by
            simp [c, singletonCoeffSqSum]

lemma singletonNormalizationError_le_two_mul_one_sub_singletonCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n)
    (hsum_le_one : singletonCoeffSqSum q ≤ 1) :
    singletonNormalizationError q ≤ 2 * (1 - singletonCoeffSqSum q) := by
  by_cases hzero : singletonCoeffSqSum q = 0
  · rw [singletonNormalizationError_eq_sq_mul_singletonCoeffSqSum, hzero]
    norm_num
  · have hnonneg : 0 ≤ singletonCoeffSqSum q := by
      unfold singletonCoeffSqSum
      positivity
    have hpos : 0 < singletonCoeffSqSum q := lt_of_le_of_ne hnonneg (by simpa [eq_comm] using hzero)
    rw [singletonNormalizationError_eq_sq_mul_singletonCoeffSqSum]
    let y := Real.sqrt (singletonCoeffSqSum q)
    have hy_nonneg : 0 ≤ y := by
      unfold y
      exact Real.sqrt_nonneg _
    have hs : singletonCoeffSqSum q = y ^ 2 := by
      unfold y
      symm
      exact Real.sq_sqrt hnonneg
    have hy_le_one : y ≤ 1 := by
      nlinarith [hsum_le_one, hs, hy_nonneg]
    rw [hs]
    have hsqrt_y : Real.sqrt (y ^ 2) = y := by
      calc
        Real.sqrt (y ^ 2) = |y| := Real.sqrt_sq_eq_abs y
        _ = y := abs_of_nonneg hy_nonneg
    rw [hsqrt_y]
    have hy_ne : y ≠ 0 := by
      intro hy0
      have : singletonCoeffSqSum q = 0 := by
        rw [hs, hy0]
        ring
      exact hzero this
    have hform : (1 - y⁻¹) ^ 2 * y ^ 2 = (1 - y) ^ 2 := by
      field_simp [hy_ne]
      ring
    rw [hform]
    nlinarith [hy_nonneg, hy_le_one]

lemma singletonNormalizationError_le_two_mul_higherCoeffSqSum_of_variance_one
    {n : ℕ} (q : MultilinearPoly n)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1) :
    singletonNormalizationError q ≤ 2 * higherCoeffSqSum q := by
  have hsplit :
      singletonCoeffSqSum q + higherCoeffSqSum q = 1 := by
    rw [← gaussianVariance_eval_eq_singletonCoeffSqSum_add_higherCoeffSqSum (n := n) (q := q)]
    exact hvar
  have hhigher_nonneg : 0 ≤ higherCoeffSqSum q := by
    unfold higherCoeffSqSum
    positivity
  have hsing_le_one : singletonCoeffSqSum q ≤ 1 := by
    linarith
  have hbase :=
    singletonNormalizationError_le_two_mul_one_sub_singletonCoeffSqSum
      (n := n) (q := q) hsing_le_one
  linarith

@[simp] lemma normalizedAffinePart_coeff_empty
    {n : ℕ} (q : MultilinearPoly n) :
    (normalizedAffinePart q).coeff ∅ = q.coeff ∅ := by
  classical
  simp [normalizedAffinePart, MultilinearPoly.const, MultilinearPoly.coord, Finset.empty_ne_singleton]

@[simp] lemma normalizedAffinePart_coeff_singleton
    {n : ℕ} (q : MultilinearPoly n) (i : Fin n) :
    (normalizedAffinePart q).coeff ({i} : Finset (Fin n)) = normalizedSingletonCoeff q i := by
  classical
  simp [normalizedAffinePart, normalizedSingletonCoeff, MultilinearPoly.const, MultilinearPoly.coord,
    Finset.mem_univ]

lemma normalizedAffinePart_coeff_eq_zero_of_not_empty_or_singleton
    {n : ℕ} (q : MultilinearPoly n) (S : Finset (Fin n))
    (hS0 : S ≠ ∅) (hS1 : ¬ ∃ i : Fin n, S = ({i} : Finset (Fin n))) :
    (normalizedAffinePart q).coeff S = 0 := by
  classical
  have hSi : ∀ i : Fin n, S ≠ ({i} : Finset (Fin n)) := by
    intro i hEq
    exact hS1 ⟨i, hEq⟩
  simp [normalizedAffinePart, MultilinearPoly.const, MultilinearPoly.coord, hS0, hSi]

lemma normalizedAffinePart_eval
    {n : ℕ} (q : MultilinearPoly n) (x : Fin n → ℝ) :
    (normalizedAffinePart q).eval x =
      q.coeff ∅ + linearFunctional (normalizedSingletonCoeff q) x := by
  classical
  rw [normalizedAffinePart, eval_add, Invariance.FKMW.CutoffMassCube.eval_sum_finset]
  have hconst : (MultilinearPoly.const n (q.coeff ∅)).eval x = q.coeff ∅ := by
    unfold MultilinearPoly.eval MultilinearPoly.const
    rw [Fintype.sum_eq_single ∅]
    · simp
    · intro S hS
      by_cases hSe : S = ∅
      · exact (hS hSe).elim
      · simp [hSe]
  rw [hconst]
  simp [eval_smul, Invariance.FKMW.CutoffMassCube.coord_eval, linearFunctional]

lemma sub_normalizedAffinePart_eval
    {n : ℕ} (q : MultilinearPoly n) (x : Fin n → ℝ) :
    (q - normalizedAffinePart q).eval x =
      q.eval x - (linearFunctional (normalizedSingletonCoeff q) x + q.coeff ∅) := by
  have hneg : (-normalizedAffinePart q).eval x = - (normalizedAffinePart q).eval x := by
    simp [MultilinearPoly.eval]
  rw [sub_eq_add_neg, eval_add, hneg, normalizedAffinePart_eval]
  ring

lemma gaussianMean_eval_sq_sub_normalizedAffine_eq
    {n : ℕ} (q : MultilinearPoly n) :
    gaussianMean n (fun z => ((q - normalizedAffinePart q).eval z) ^ 2) =
      higherCoeffSqSum q +
        ∑ i : Fin n,
          (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2 := by
  classical
  rw [gaussianMean_eval_sq_eq_sum_coeff_sq]
  unfold higherCoeffSqSum
  calc
    ∑ S : Finset (Fin n), ((q - normalizedAffinePart q).coeff S) ^ 2
      =
    Finset.sum
      (Finset.filter (fun S : Finset (Fin n) => 2 ≤ S.card) (Finset.univ : Finset (Finset (Fin n))))
      (fun S => ((q - normalizedAffinePart q).coeff S) ^ 2)
    +
    Finset.sum
      (Finset.filter (fun S : Finset (Fin n) => ¬ 2 ≤ S.card) (Finset.univ : Finset (Finset (Fin n))))
      (fun S => ((q - normalizedAffinePart q).coeff S) ^ 2) := by
        simpa using
          (Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (Finset (Fin n))))
            (p := fun S : Finset (Fin n) => 2 ≤ S.card)
            (f := fun S : Finset (Fin n) => ((q - normalizedAffinePart q).coeff S) ^ 2)).symm
    _ =
      higherCoeffSqSum q
      +
      Finset.sum
        (Finset.filter (fun S : Finset (Fin n) => ¬ 2 ≤ S.card) (Finset.univ : Finset (Finset (Fin n))))
        (fun S => ((q - normalizedAffinePart q).coeff S) ^ 2) := by
          have hfirst :
              Finset.sum
                (Finset.filter (fun S : Finset (Fin n) => 2 ≤ S.card)
                  (Finset.univ : Finset (Finset (Fin n))))
                (fun S => ((q - normalizedAffinePart q).coeff S) ^ 2)
                = higherCoeffSqSum q := by
                rw [higherCoeffSqSum, Finset.sum_filter]
                refine Finset.sum_congr rfl ?_
                intro S hS
                by_cases hcard : 2 ≤ S.card
                · have hS0 : S ≠ ∅ := by
                    intro hEq
                    simp [hEq] at hcard
                  have hS1 : ¬ ∃ i : Fin n, S = ({i} : Finset (Fin n)) := by
                    intro h
                    rcases h with ⟨i, hi⟩
                    simp [hi] at hcard
                  rw [sub_eq_add_neg, coeff_add, coeff_neg,
                    normalizedAffinePart_coeff_eq_zero_of_not_empty_or_singleton
                      (q := q) (S := S) hS0 hS1]
                  ring_nf
                · simp [hcard]
          rw [hfirst]
    _ =
      higherCoeffSqSum q + ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2 := by
      have hsplit :
        Finset.sum
          (Finset.filter (fun S : Finset (Fin n) => ¬ 2 ≤ S.card)
            (Finset.univ : Finset (Finset (Fin n))))
          (fun S => ((q - normalizedAffinePart q).coeff S) ^ 2)
          =
        ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2 := by
        classical
        have hA :
            Finset.filter (fun S : Finset (Fin n) => ¬ 2 ≤ S.card)
              (Finset.univ : Finset (Finset (Fin n)))
              =
            insert ∅ ((Finset.univ : Finset (Fin n)).image fun i => ({i} : Finset (Fin n))) := by
          ext S
          constructor
          · intro hS
            have hnot2 : ¬ 2 ≤ S.card := (Finset.mem_filter.1 hS).2
            by_cases hS0 : S = ∅
            · simp [hS0]
            · have hcard_eq_one : S.card = 1 := by
                have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
                omega
              rcases Finset.card_eq_one.mp hcard_eq_one with ⟨i, hi⟩
              subst hi
              simp
          · intro hS
            rcases Finset.mem_insert.1 hS with hS0 | hS1
            · simp [hS0]
            · rcases Finset.mem_image.1 hS1 with ⟨i, -, hi⟩
              subst hi
              simp
        rw [hA, Finset.sum_insert]
        · rw [Finset.sum_image]
          · simp [ normalizedAffinePart_coeff_singleton]
          · intro i _ j _ hij
            simpa using Finset.singleton_injective hij
        · intro hmem
          simp at hmem
      rw [hsplit]

/-- Interval mass for a polynomial with nonzero degree-one part, compared with
`normalizedAffinePart q`: the error term is `higherCoeffSqSum q` plus the normalization
error of the degree-one coefficients, divided by `t²`. -/
theorem gaussianPi_real_interval_eval_le_of_singleton_norm_pos
    {n : ℕ} (q : MultilinearPoly n) (σ η t : ℝ)
    (hpos : 0 < singletonCoeffSqSum q)
    (hη_nonneg : 0 ≤ η)
    (ht : 0 < t) :
    (gaussianPi n).real {z | σ < q.eval z ∧ q.eval z ≤ σ + η} ≤
      (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
        (higherCoeffSqSum q +
          ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2) / t ^ 2 := by
  have hL2 :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ =>
          (q.eval x - (linearFunctional (normalizedSingletonCoeff q) x + q.coeff ∅)) ^ 2)
        (gaussianPi n) := by
    convert
      (Gaussian.Multilinear.integrable_eval_mul_eval
        (n := n) (p := q - normalizedAffinePart q) (q := q - normalizedAffinePart q))
        using 1
    funext x
    rw [pow_two, sub_normalizedAffinePart_eval]
  have hdist :
      (gaussianL2Distance' n
        (fun z => q.eval z)
        (fun z => linearFunctional (normalizedSingletonCoeff q) z + q.coeff ∅)) ^ 2
        =
      higherCoeffSqSum q +
        ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2 := by
    unfold gaussianL2Distance'
    rw [Real.sq_sqrt]
    · rw [MeasureTheory.integral_congr_ae]
      · exact gaussianMean_eval_sq_sub_normalizedAffine_eq (n := n) q
      · exact Filter.Eventually.of_forall (fun z => by
          show
            (q.eval z - (linearFunctional (normalizedSingletonCoeff q) z + q.coeff ∅)) ^ 2
              = ((q - normalizedAffinePart q).eval z) ^ 2
          rw [sub_normalizedAffinePart_eval])
    · have hnonneg :
          0 ≤ ∫ x : Fin n → ℝ,
            (q.eval x - (linearFunctional (normalizedSingletonCoeff q) x + q.coeff ∅)) ^ 2 ∂gaussianPi n := by
          exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
      exact hnonneg
  have hinterval :=
    gaussianPi_real_interval_le_of_l2_close_affine
      (n := n)
      (u := fun z => q.eval z)
      (v := normalizedSingletonCoeff q)
      (hv := normalizedSingletonCoeff_sq_sum_eq_one (n := n) (q := q) hpos)
      (c := q.coeff ∅)
      (σ := σ) (η := η) (t := t)
      hη_nonneg ht hL2
  calc
    (gaussianPi n).real {z | σ < q.eval z ∧ q.eval z ≤ σ + η}
      ≤
        (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
          (gaussianL2Distance' n
            (fun z => q.eval z)
            (fun z => linearFunctional (normalizedSingletonCoeff q) z + q.coeff ∅)) ^ 2 / t ^ 2 := hinterval
    _ =
        (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
          (higherCoeffSqSum q +
            ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2) / t ^ 2 := by
          rw [hdist]

/-- Interval mass for a variance-one polynomial with nonzero degree-one part:
`P(σ < q ≤ σ + η) ≤ (η + 2t)/√(2π) + 3 W/t²` for `0 ≤ η` and `0 < t`, where
`W = higherCoeffSqSum q`. -/
theorem gaussianPi_real_interval_eval_le_of_variance_one
    {n : ℕ} (q : MultilinearPoly n) (σ η t : ℝ)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1)
    (hsing_pos : 0 < singletonCoeffSqSum q)
    (hη_nonneg : 0 ≤ η)
    (ht : 0 < t) :
    (gaussianPi n).real {z | σ < q.eval z ∧ q.eval z ≤ σ + η} ≤
      (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) + 3 * higherCoeffSqSum q / t ^ 2 := by
  have hmain :=
    gaussianPi_real_interval_eval_le_of_singleton_norm_pos
      (n := n) (q := q) (σ := σ) (η := η) (t := t) hsing_pos hη_nonneg ht
  have hnorm :
      singletonNormalizationError q ≤ 2 * higherCoeffSqSum q :=
    singletonNormalizationError_le_two_mul_higherCoeffSqSum_of_variance_one
      (n := n) (q := q) hvar
  have herr :
      higherCoeffSqSum q +
          ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2
        ≤ 3 * higherCoeffSqSum q := by
    have htrans :
        higherCoeffSqSum q + singletonNormalizationError q
          ≤ higherCoeffSqSum q + 2 * higherCoeffSqSum q := by
      simpa [add_assoc, add_left_comm, add_comm] using
        add_le_add_left hnorm (higherCoeffSqSum q)
    have hhigher_nonneg : 0 ≤ higherCoeffSqSum q := by
      unfold higherCoeffSqSum
      positivity
    have hfinal :
        higherCoeffSqSum q + singletonNormalizationError q ≤ 3 * higherCoeffSqSum q := by
      nlinarith
    simpa [singletonNormalizationError] using hfinal
  have hsq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
  refine le_trans hmain ?_
  have hdiv : (higherCoeffSqSum q +
      ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n)) - normalizedSingletonCoeff q i) ^ 2) / t ^ 2
      ≤ (3 * higherCoeffSqSum q) / t ^ 2 := by
    exact div_le_div_of_nonneg_right herr hsq_nonneg
  linarith

end SmallBall

end

end
