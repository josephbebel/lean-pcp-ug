import Invariance.FKMW.Cutoff.LinearSumPoly
import Slice.Harmonic.Gaussian.Parseval
import Invariance.FKMW.PolySplit.L2CubeBridgeHalf
open Finset

/-!
# Prelude for multilinear Gaussian small-ball bounds

Two prerequisites for the multivariate anti-concentration theorem.

1. An interval event is contained in a centered sublevel event after shifting by the
   midpoint of the interval.
2. A multilinear polynomial with Gaussian `L²` norm `1` has a cube point in
   `{-1,1}^n` where its absolute value is at least `1`.

The second fact is the finite-dimensional nontriviality input needed before a
Remez-style argument can start.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

namespace SmallBall
open Boolean Slice Invariance.FKMW

lemma gaussianMean_eval_eq_coeff_empty
    {n : ℕ} (q : MultilinearPoly n) :
    gaussianMean n (fun z => q.eval z) = q.coeff ∅ := by
  classical
  calc
    gaussianMean n (fun z => q.eval z)
        =
      gaussianMean n (fun z => (q.eval z) * (MultilinearPoly.const n 1).eval z) := by
        simp [MultilinearPoly.const, MultilinearPoly.eval]
    _ =
      ∑ S : Finset (Fin n), q.coeff S * (MultilinearPoly.const n 1).coeff S := by
        simpa using
          (Gaussian.Multilinear.gaussianMean_eval_mul
            (n := n) (p := q) (q := MultilinearPoly.const n 1))
    _ = q.coeff ∅ := by
        rw [Fintype.sum_eq_single ∅]
        · simp [MultilinearPoly.const]
        · intro S hS
          by_cases hSe : S = ∅
          · exact (hS hSe).elim
          · simp [MultilinearPoly.const, hSe]

/-- The sum of the squared coefficients of `q` over nonempty index sets, which is the Gaussian
variance of `q.eval`. -/
noncomputable def nonemptyCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) : ℝ :=
  Finset.sum (Finset.univ.erase ∅ : Finset (Finset (Fin n))) fun S => (q.coeff S) ^ 2

lemma gaussianMean_eval_sq_eq_coeff_empty_sq_add_sum_erase
    {n : ℕ} (q : MultilinearPoly n) :
    gaussianMean n (fun z => (q.eval z) ^ 2) =
      (q.coeff ∅) ^ 2 + nonemptyCoeffSqSum q := by
  classical
  rw [gaussianMean_eval_sq_eq_sum_coeff_sq]
  rw [← Finset.sum_erase_add (s := (Finset.univ : Finset (Finset (Fin n)))) (a := ∅)]
  · simp [pow_two, add_comm, nonemptyCoeffSqSum]
  · simp

lemma coeff_sub_const_of_ne_empty
    {n : ℕ} (q : MultilinearPoly n) (c : ℝ) {S : Finset (Fin n)} (hS : S ≠ ∅) :
    (q - MultilinearPoly.const n c).coeff S = q.coeff S := by
  simp [MultilinearPoly.const, hS]

lemma gaussianMean_eval_sq_sub_const_eq_shift_sq_add_sum_erase
    {n : ℕ} (q : MultilinearPoly n) (c : ℝ) :
    gaussianMean n (fun z => ((q - MultilinearPoly.const n c).eval z) ^ 2) =
      (q.coeff ∅ - c) ^ 2 + nonemptyCoeffSqSum q := by
  classical
  have hsum :
      nonemptyCoeffSqSum (q - MultilinearPoly.const n c) = nonemptyCoeffSqSum q := by
    unfold nonemptyCoeffSqSum
    refine Finset.sum_congr rfl ?_
    intro S hS
    rw [coeff_sub_const_of_ne_empty (q := q) (c := c)]
    exact Finset.mem_erase.1 hS |>.1
  rw [gaussianMean_eval_sq_eq_coeff_empty_sq_add_sum_erase]
  rw [hsum]
  simp [MultilinearPoly.const]

/-- If `q` has Gaussian variance `1`, then every constant shift `q - c` has second moment at
least `1`. -/
theorem one_le_gaussianMean_eval_sq_sub_const_of_variance_one
    {n : ℕ} (q : MultilinearPoly n) (c : ℝ)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1) :
    1 ≤ gaussianMean n (fun z => ((q - MultilinearPoly.const n c).eval z) ^ 2) := by
  have hsq :
      gaussianMean n (fun z => (q.eval z) ^ 2) =
        (q.coeff ∅) ^ 2 + nonemptyCoeffSqSum q := by
    exact gaussianMean_eval_sq_eq_coeff_empty_sq_add_sum_erase (n := n) q
  have hmean : gaussianMean n (fun z => q.eval z) = q.coeff ∅ := by
    exact gaussianMean_eval_eq_coeff_empty (n := n) q
  have hnonempty :
      nonemptyCoeffSqSum q = 1 := by
    rw [hmean] at hvar
    rw [hsq] at hvar
    linarith
  rw [gaussianMean_eval_sq_sub_const_eq_shift_sq_add_sum_erase]
  have hshift_nonneg : 0 ≤ (q.coeff ∅ - c) ^ 2 := by positivity
  linarith

lemma mem_abs_sub_midpoint_sublevel_of_mem_Ioc
    {a b x : ℝ} (hx : x ∈ Set.Ioc a b) :
    |x - ((a + b) / 2)| ≤ (b - a) / 2 := by
  rcases hx with ⟨hxa, hxb⟩
  have hleft : -(b - a) / 2 ≤ x - ((a + b) / 2) := by
    linarith
  have hright : x - ((a + b) / 2) ≤ (b - a) / 2 := by
    linarith
  refine abs_le.2 ?_
  constructor <;> linarith

lemma interval_preimage_subset_abs_sublevel_midpoint
    {α : Type*} (u : α → ℝ) (σ η : ℝ) :
    {x | σ < u x ∧ u x ≤ σ + η} ⊆
      {x | |u x - (σ + η / 2)| ≤ η / 2} := by
  intro x hx
  have hxIoc : u x ∈ Set.Ioc σ (σ + η) := hx
  have hmid :=
    mem_abs_sub_midpoint_sublevel_of_mem_Ioc (a := σ) (b := σ + η) (x := u x) hxIoc
  have hcenter : (σ + (σ + η)) / 2 = σ + η / 2 := by ring
  simpa [hcenter] using hmid

lemma cubeWeight_half_pos {n : ℕ} (x : Fin n → Bool) :
    0 < ∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)) := by
  refine Finset.prod_pos ?_
  intro i hi
  split_ifs <;> norm_num

lemma sq_lt_one_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : x ^ 2 < 1 := by
  have hx' := abs_lt.mp hx
  nlinarith

lemma exists_abs_ge_one_of_cubeMeanP_sq_ge_one
    {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (hmean :
      1 ≤ cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ 2)) :
    ∃ x : Fin n → Bool, 1 ≤ |g x| := by
  by_contra hnone
  have hlt : ∀ x : Fin n → Bool, |g x| < 1 := by
    intro x
    by_contra hx
    exact hnone ⟨x, le_of_not_gt hx⟩
  have hsum_lt :
      cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ 2) <
        ∑ x : Fin n → Bool, (1 : ℝ) * ∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)) := by
    unfold cubeMeanP
    refine Finset.sum_lt_sum ?hle ?hstrict
    · intro x hx
      have hsq_lt : g x ^ 2 < 1 := sq_lt_one_of_abs_lt_one (hlt x)
      have hw_nonneg :
          0 ≤
            ∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)) := by
        exact le_of_lt (cubeWeight_half_pos x)
      have hterm_le :
          g x ^ 2 * (∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)))
            ≤
          1 * (∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ))) := by
        exact mul_le_mul_of_nonneg_right (le_of_lt hsq_lt) hw_nonneg
      simpa using hterm_le
    · refine ⟨(default : Fin n → Bool), Finset.mem_univ _, ?_⟩
      have hsq_lt : g (default : Fin n → Bool) ^ 2 < 1 :=
        sq_lt_one_of_abs_lt_one (hlt (default : Fin n → Bool))
      have hw_pos :
          0 <
            ∏ i : Fin n,
              if (default : Fin n → Bool) i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)) :=
        cubeWeight_half_pos (default : Fin n → Bool)
      have hterm_lt :
          g (default : Fin n → Bool) ^ 2 *
              (∏ i : Fin n,
                if (default : Fin n → Bool) i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)))
            <
          1 *
              (∏ i : Fin n,
                if (default : Fin n → Bool) i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ))) := by
        exact mul_lt_mul_of_pos_right hsq_lt hw_pos
      simpa using hterm_lt
  have hweights :
      (∑ x : Fin n → Bool, (1 : ℝ) * ∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ))) = 1 := by
    simp [cubeWeight_sum_eq_one]
  have : cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ 2) < 1 := by
    rw [hweights] at hsum_lt
    exact hsum_lt
  linarith

lemma exists_abs_ge_one_of_cubeMeanP_sq_eq_one
    {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (hmean :
      cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ 2) = 1) :
    ∃ x : Fin n → Bool, 1 ≤ |g x| := by
  apply exists_abs_ge_one_of_cubeMeanP_sq_ge_one (n := n) (g := g)
  linarith

/-- A multilinear polynomial with Gaussian second moment at least `1` has a point of the cube
`{-1,1}^n` where its absolute value is at least `1`. -/
theorem exists_evalOnStdBoolHalf_abs_ge_one_of_one_le_gaussianMean_eval_sq
    {n : ℕ} (q : MultilinearPoly n)
    (hgauss :
      1 ≤ gaussianMean n (fun z => (q.eval z) ^ 2)) :
    ∃ x : Fin n → Bool, 1 ≤ |CubeGaussian.evalOnStdBoolHalf (n := n) q x| := by
  have hcube :
      1 ≤
        cubeMeanP n (1 / 2 : ℝ)
          (fun x => (CubeGaussian.evalOnStdBoolHalf (n := n) q x) ^ 2) := by
    rw [cubeMeanP_sq_eq_cubeL2Sq]
    rw [CubeGaussian.cubeL2Sq_evalOnStdBoolHalf_eq_sum_coeff_sq]
    rw [← gaussianMean_eval_sq_eq_sum_coeff_sq (n := n) (p := q)]
    exact hgauss
  exact exists_abs_ge_one_of_cubeMeanP_sq_ge_one
    (n := n) (g := CubeGaussian.evalOnStdBoolHalf (n := n) q) hcube

theorem exists_evalOnStdBoolHalf_abs_ge_one_of_gaussianMean_eval_sq_eq_one
    {n : ℕ} (q : MultilinearPoly n)
    (hgauss :
      gaussianMean n (fun z => (q.eval z) ^ 2) = 1) :
    ∃ x : Fin n → Bool, 1 ≤ |CubeGaussian.evalOnStdBoolHalf (n := n) q x| := by
  exact exists_evalOnStdBoolHalf_abs_ge_one_of_one_le_gaussianMean_eval_sq
    (n := n) (q := q) (by linarith [hgauss])

end SmallBall

end

end
