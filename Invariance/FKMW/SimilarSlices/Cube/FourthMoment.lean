import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
open Finset

/-!
# A crude fourth-moment bound on the biased cube

For every function `h` on the cube `{0,1}ⁿ` with the `p`-biased product measure `μ_p`
(`cubeMeanP n p`), and `0 < p < 1`,
  `E[h⁴] ≤ ((p(1-p))ⁿ)⁻¹ · (E[h²])²`.
The constant depends on the dimension: every point has mass at least `(p(1-p))ⁿ`, so
`h(x)² ≤ ((p(1-p))ⁿ)⁻¹ E[h²]` pointwise. The file also derives the third-moment bound
`(E|h|³)² ≤ ((p(1-p))ⁿ)⁻¹ (E[h²])³` via Cauchy–Schwarz `(E|h|³)² ≤ E[h²] E[h⁴]`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace SimilarSlices
open Boolean

variable {n : ℕ}

noncomputable section

/-- Every point of the cube has `p`-biased mass at least `(p(1-p))ⁿ`, for `0 ≤ p ≤ 1`. -/
lemma cubeWeight_ge_p_mul_one_sub_p_pow
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Bool) :
    (p * (1 - p)) ^ n
      ≤ ∏ i : Fin n, if x i then p else (1 - p) := by
  have hfactor : ∀ i : Fin n, p * (1 - p) ≤ (if x i then p else (1 - p)) := by
    intro i
    by_cases hx : x i
    · have hle : p * (1 - p) ≤ p := by
        nlinarith [hp0, hp1]
      simpa [hx] using hle
    · have hle : p * (1 - p) ≤ (1 - p) := by
        nlinarith [hp0, hp1]
      simpa [hx] using hle
  calc
    (p * (1 - p)) ^ n = ∏ _i : Fin n, (p * (1 - p)) := by simp
    _ ≤ ∏ i : Fin n, if x i then p else (1 - p) := by
          refine Finset.prod_le_prod₀ ?ha ?hb
          · intro i hi
            exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
          · intro i hi
            exact hfactor i

/-- `E_{μ_p}[h⁴] ≤ ((p(1-p))ⁿ)⁻¹ · (E_{μ_p}[h²])²` for `0 < p < 1` and every `h`. -/
lemma cubeMeanP_pow_four_le_inv_pow_mul_sq_cubeMeanP_pow_two
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    cubeMeanP n p (fun x => h x ^ 4)
      ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeMeanP n p (fun x => h x ^ 2)) ^ 2 := by
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := hp_lt_one.le
  have hm_pos : 0 < (p * (1 - p)) ^ n := by
    exact pow_pos (mul_pos hp_pos (sub_pos.mpr hp_lt_one)) _
  have hm_ne : (p * (1 - p)) ^ n ≠ 0 := hm_pos.ne'
  let m : ℝ := (p * (1 - p)) ^ n
  let A : ℝ := cubeMeanP n p (fun x => h x ^ 2)
  let w : (Fin n → Bool) → ℝ := fun x => ∏ i : Fin n, if x i then p else (1 - p)
  have hw_nonneg : ∀ x, 0 ≤ w x := by
    intro x
    simpa [w] using (cubeWeight_nonneg n p hp_pos hp_lt_one x)
  have hm_le_w : ∀ x, m ≤ w x := by
    intro x
    simpa [m, w] using (cubeWeight_ge_p_mul_one_sub_p_pow (n := n) p hp0 hp1 x)
  have hA_nonneg : 0 ≤ A := by
    unfold A cubeMeanP
    refine Finset.sum_nonneg ?_
    intro x hx
    exact mul_nonneg (sq_nonneg _) (hw_nonneg x)
  have hsingle : ∀ x, (h x ^ 2) * w x ≤ A := by
    intro x
    unfold A cubeMeanP
    exact Finset.single_le_sum
      (fun y hy => mul_nonneg (sq_nonneg _) (hw_nonneg y))
      (Finset.mem_univ x)
  have hpoint : ∀ x, h x ^ 2 ≤ m⁻¹ * A := by
    intro x
    have h1 : h x ^ 2 * m ≤ h x ^ 2 * w x := by
      exact mul_le_mul_of_nonneg_left (hm_le_w x) (sq_nonneg (h x))
    have h2 : h x ^ 2 * m ≤ A := le_trans h1 (hsingle x)
    have h3 : h x ^ 2 ≤ A / m := by
      exact (le_div_iff₀ hm_pos).2 h2
    simpa [m, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h3
  have hterm :
      ∀ x,
        (h x ^ 4) * w x ≤ (m⁻¹ * A) * ((h x ^ 2) * w x) := by
    intro x
    have hnon : 0 ≤ (h x ^ 2) * w x := mul_nonneg (sq_nonneg _) (hw_nonneg x)
    calc
      (h x ^ 4) * w x = (h x ^ 2) * ((h x ^ 2) * w x) := by ring
      _ ≤ (m⁻¹ * A) * ((h x ^ 2) * w x) := by
            exact mul_le_mul_of_nonneg_right (hpoint x) hnon
  have hsum :
      cubeMeanP n p (fun x => h x ^ 4) ≤ (m⁻¹ * A) * A := by
    unfold cubeMeanP A
    calc
      (∑ x : Fin n → Bool, h x ^ 4 * (∏ i : Fin n, if x i then p else (1 - p)))
          ≤ (∑ x : Fin n → Bool, (m⁻¹ * cubeMeanP n p (fun y => h y ^ 2)) *
              (h x ^ 2 * (∏ i : Fin n, if x i then p else (1 - p)))) := by
              exact Finset.sum_le_sum (fun x hx => hterm x)
      _ = (m⁻¹ * cubeMeanP n p (fun x => h x ^ 2)) *
            (∑ x : Fin n → Bool, h x ^ 2 * (∏ i : Fin n, if x i then p else (1 - p))) := by
              simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      _ = (m⁻¹ * cubeMeanP n p (fun x => h x ^ 2)) * cubeMeanP n p (fun x => h x ^ 2) := by
              simp [cubeMeanP]
      _ = (m⁻¹ * A) * A := by rfl
  have hm_eq : m = (p * (1 - p)) ^ n := by rfl
  unfold A at hsum
  simpa [pow_two, hm_eq, mul_assoc, mul_left_comm, mul_comm] using hsum

lemma cubeMeanP_abs_pow_four_le_inv_pow_mul_sq_cubeMeanP_pow_two
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    cubeMeanP n p (fun x => |h x| ^ 4)
      ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeMeanP n p (fun x => h x ^ 2)) ^ 2 := by
  have hmain :=
    cubeMeanP_pow_four_le_inv_pow_mul_sq_cubeMeanP_pow_two
      (n := n) (p := p) hp_pos hp_lt_one (fun x => |h x|)
  have hsq :
      cubeMeanP n p (fun x => (|h x|) ^ 2) = cubeMeanP n p (fun x => h x ^ 2) := by
    unfold cubeMeanP
    refine Finset.sum_congr rfl ?_
    intro x hx
    congr 1
    simp [sq_abs]
  simpa [hsq] using hmain

lemma cubeMeanP_abs_pow_four_le_inv_pow_mul_cubeL2Sq_sq
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    cubeMeanP n p (fun x => |h x| ^ 4)
      ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeL2Sq n p h) ^ 2 := by
  simpa [cubeMeanP_sq_eq_cubeL2Sq] using
    (cubeMeanP_abs_pow_four_le_inv_pow_mul_sq_cubeMeanP_pow_two
      (n := n) (p := p) hp_pos hp_lt_one h)

/-- Cauchy–Schwarz: `(E_{μ_p}|h|³)² ≤ E_{μ_p}[h²] · E_{μ_p}|h|⁴`. -/
lemma cubeMeanP_abs_pow_three_sq_le_mul_cubeMeanP_pow_two_abs_pow_four
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    (cubeMeanP n p (fun x => |h x| ^ 3)) ^ 2
      ≤ (cubeMeanP n p (fun x => h x ^ 2)) *
          (cubeMeanP n p (fun x => |h x| ^ 4)) := by
  unfold cubeMeanP
  let w : (Fin n → Bool) → ℝ := fun x => ∏ i : Fin n, if x i then p else (1 - p)
  have hw_nonneg : ∀ x, 0 ≤ w x := by
    intro x
    simpa [w] using (cubeWeight_nonneg n p hp_pos hp_lt_one x)
  have hCS :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x => |h x| * Real.sqrt (w x))
      (fun x => (|h x| ^ 2) * Real.sqrt (w x))
  have hprod :
      ∀ x, (|h x| * Real.sqrt (w x)) * ((|h x| ^ 2) * Real.sqrt (w x))
        = |h x| ^ 3 * w x := by
    intro x
    have hs : Real.sqrt (w x) * Real.sqrt (w x) = w x := Real.mul_self_sqrt (hw_nonneg x)
    calc
      (|h x| * Real.sqrt (w x)) * ((|h x| ^ 2) * Real.sqrt (w x))
          = (|h x| * (|h x| ^ 2)) * (Real.sqrt (w x) * Real.sqrt (w x)) := by ring
      _ = (|h x| ^ 3) * w x := by simp [pow_succ, hs, mul_assoc, mul_left_comm, mul_comm]
  have hf2 :
      ∀ x, (|h x| * Real.sqrt (w x)) ^ 2 = (h x ^ 2) * w x := by
    intro x
    calc
      (|h x| * Real.sqrt (w x)) ^ 2
          = (|h x| ^ 2) * (Real.sqrt (w x) ^ 2) := by simp [mul_pow]
      _ = (h x ^ 2) * w x := by simp [sq_abs, Real.sq_sqrt (hw_nonneg x)]
  have hg2 :
      ∀ x, ((|h x| ^ 2) * Real.sqrt (w x)) ^ 2 = (|h x| ^ 4) * w x := by
    intro x
    have habs : ((|h x| ^ 2) ^ 2) = |h x| ^ 4 := by
      ring
    calc
      ((|h x| ^ 2) * Real.sqrt (w x)) ^ 2
          = ((|h x| ^ 2) ^ 2) * (Real.sqrt (w x) ^ 2) := by simp [mul_pow]
      _ = (|h x| ^ 4) * w x := by
            rw [habs, Real.sq_sqrt (hw_nonneg x)]
  simp_rw [hprod, hf2, hg2] at hCS
  simpa [w, mul_assoc, mul_left_comm, mul_comm] using hCS

/-- `(E_{μ_p}|h|³)² ≤ ((p(1-p))ⁿ)⁻¹ · (E_{μ_p}[h²])³` for `0 < p < 1` and every `h`. -/
lemma cubeMeanP_abs_pow_three_sq_le_inv_pow_mul_cubeMeanP_pow_two_cubed
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    (cubeMeanP n p (fun x => |h x| ^ 3)) ^ 2
      ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeMeanP n p (fun x => h x ^ 2)) ^ 3 := by
  have h3 :=
    cubeMeanP_abs_pow_three_sq_le_mul_cubeMeanP_pow_two_abs_pow_four
      (n := n) (p := p) hp_pos hp_lt_one h
  have h4 :=
    cubeMeanP_abs_pow_four_le_inv_pow_mul_sq_cubeMeanP_pow_two
      (n := n) (p := p) hp_pos hp_lt_one h
  have h2nonneg : 0 ≤ cubeMeanP n p (fun x => h x ^ 2) := by
    unfold cubeMeanP
    refine Finset.sum_nonneg ?_
    intro x hx
    exact mul_nonneg (sq_nonneg _) (cubeWeight_nonneg n p hp_pos hp_lt_one x)
  calc
    (cubeMeanP n p (fun x => |h x| ^ 3)) ^ 2
        ≤ (cubeMeanP n p (fun x => h x ^ 2)) *
            (cubeMeanP n p (fun x => |h x| ^ 4)) := h3
    _ ≤ (cubeMeanP n p (fun x => h x ^ 2)) *
            (((p * (1 - p)) ^ n)⁻¹ * (cubeMeanP n p (fun x => h x ^ 2)) ^ 2) := by
          exact mul_le_mul_of_nonneg_left h4 h2nonneg
    _ = ((p * (1 - p)) ^ n)⁻¹ * (cubeMeanP n p (fun x => h x ^ 2)) ^ 3 := by
          ring

end

end SimilarSlices

end Invariance.FKMW
