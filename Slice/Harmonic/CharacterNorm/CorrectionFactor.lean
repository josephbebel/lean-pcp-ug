import Slice.Harmonic.CharacterNorm.Weights
import Slice.Harmonic.CharacterNorm.Hypergeometric

/-!
# Slice `L²` norm of a cube character: explicit error

For `p = r/n`, the average over the slice `Slice n r` of the square of the `p`-biased cube
character `ω_S` (with `|S| = d`) is a hypergeometric sum. This file rewrites it with descending
factorials, factors each term as a binomial weight times a correction factor, and proves
`avg_cubeCharacter_sq_slice_near_one_explicit`: `|avg ω_S² - 1|` is bounded by an explicit
error term of order `d²/r + d²/(n-r) + d²/n`.
-/

open Finset

namespace Slice
open Probability ForMathlib

open BigOperators Real MeasureTheory Slice.Fourier

/-- `avg_cubeCharacter_sq_slice_simplify` with descending factorials: for `d ≤ r` and
`d ≤ n - r`, the hypergeometric weight `choose d t * choose (n-d) (r-t) / choose n r` becomes
`choose d t * (r)_t * (n-r)_(d-t) / (n)_d`. -/
lemma avg_cubeCharacter_sq_slice_simplify_descFactorial {n r d : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) (hS : S.card = d) :
    avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
      ∑ t : Fin (d + 1),
        (Nat.choose d t.1 : ℝ) *
          (r.descFactorial t.1 : ℝ) *
            ((n - r).descFactorial (d - t.1) : ℝ) /
              (n.descFactorial d : ℝ) *
          (((1 - p) / p) ^ t.1) * ((p / (1 - p)) ^ (d - t.1)) := by
  classical
  have h :=
    avg_cubeCharacter_sq_slice_simplify (n := n) (r := r) (d := d) (p := p)
      (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (S := S) hS hd
  refine h.trans ?_
  -- Distribute the final division by `choose n r` termwise.
  calc
    (∑ t : Fin (d + 1),
          ((Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℕ) : ℝ) *
            (((1 - p) / p) ^ t.1) * ((p / (1 - p)) ^ (d - t.1))) /
        (Nat.choose n r : ℝ)
        =
      ∑ t : Fin (d + 1),
          (((Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℕ) : ℝ) *
              (((1 - p) / p) ^ t.1) * ((p / (1 - p)) ^ (d - t.1))) /
            (Nat.choose n r : ℝ) := by
        simp [div_eq_mul_inv, mul_assoc, mul_comm, Finset.mul_sum]
    _ =
      ∑ t : Fin (d + 1),
        (Nat.choose d t.1 : ℝ) *
          (r.descFactorial t.1 : ℝ) *
            ((n - r).descFactorial (d - t.1) : ℝ) /
              (n.descFactorial d : ℝ) *
          (((1 - p) / p) ^ t.1) * ((p / (1 - p)) ^ (d - t.1)) := by
        -- Rewrite the fiber weights using the descending-factorial factorization.
        apply Fintype.sum_congr
        intro t
        have ht : t.1 ≤ d := Nat.lt_succ_iff.mp t.2
        have hw :=
          hypergeom_weight_factorization (n := n) (r := r) (d := d) (t := t.1) hrn hd hd' ht
        -- Move the division by `choose n r` onto the fiber weight, then apply `hw`.
        have hdiv :
            (((Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℕ) : ℝ) *
                (((1 - p) / p) ^ t.1) * ((p / (1 - p)) ^ (d - t.1))) /
              (Nat.choose n r : ℝ)
              =
            (((((Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℕ) : ℝ) /
                  (Nat.choose n r : ℝ)) *
                (((1 - p) / p) ^ t.1)) *
              ((p / (1 - p)) ^ (d - t.1))) := by
          simp [div_eq_mul_inv, mul_assoc, mul_comm]
        rw [hdiv, hw]

/-- For `p = r/n`, the normalization ratio `(1 - p) / p` simplifies to `(n-r)/r`. -/
lemma one_sub_div_p_div_p_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n) :
    (1 - (r : ℝ) / (n : ℝ)) / ((r : ℝ) / (n : ℝ)) = ((n - r : ℕ) : ℝ) / (r : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  calc
    (1 - (r : ℝ) / (n : ℝ)) / ((r : ℝ) / (n : ℝ))
        = ((n : ℝ) - (r : ℝ)) / (r : ℝ) := by
            -- `1 - r/n = (n-r)/n`, then cancel the `/n`.
            field_simp [hn_ne, hr_ne, one_sub_div hn_ne]
    _ = ((n - r : ℕ) : ℝ) / (r : ℝ) := by
          simp [Nat.cast_sub hrn]

/-- For `p = r/n`, the normalization ratio `p / (1 - p)` simplifies to `r/(n-r)`. -/
lemma p_div_one_sub_div_p_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n) (hnr : 0 < n - r) :
    ((r : ℝ) / (n : ℝ)) / (1 - (r : ℝ) / (n : ℝ)) = (r : ℝ) / ((n - r : ℕ) : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hnr_ne : (((n - r : ℕ) : ℝ)) ≠ 0 := by
    exact ne_of_gt (Nat.cast_pos.mpr hnr)
  calc
    ((r : ℝ) / (n : ℝ)) / (1 - (r : ℝ) / (n : ℝ))
        = (r : ℝ) / ((n : ℝ) - (r : ℝ)) := by
            -- `1 - r/n = (n-r)/n`, then cancel the `/n`.
            field_simp [hn_ne, one_sub_div hn_ne]
    _ = (r : ℝ) / ((n - r : ℕ) : ℝ) := by
          simp [Nat.cast_sub hrn]

/-- Slice `L²` moment of a cube character: for `p = r/n`, `|S| = d` and
`d² ≤ min(r, n - r)`, `d²/n ≤ 1/2`, the average of `ω_S²` over the slice satisfies
`|avg ω_S² - 1| ≤ E` for the explicit error `E` of order `d²/r + d²/(n-r) + d²/n` in the
statement.

This is the quantitative hypergeometric-versus-binomial comparison in Lemma 5.2 of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*, before the constants are
simplified. -/
lemma avg_cubeCharacter_sq_slice_near_one_explicit {n r d : ℕ} [DecidableEq (Fin n)]
    (hn : 0 < n) (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : p = r / n)
    (S : Finset (Fin n)) (hS : S.card = d) :
    let E : ℝ :=
      ((d : ℝ) ^ 2 / r) + ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
        ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
          (2 * (d : ℝ) ^ 2 / n) +
            (((d : ℝ) ^ 2 / r) + ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
                ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ))) *
              (2 * (d : ℝ) ^ 2 / n)
    |avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) - 1| ≤ E := by
  classical
  intro E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnr_pos : (0 : ℝ) < (n - r : ℕ) := Nat.cast_pos.mpr hnr
  have hp_pos : 0 < p := by
    simpa [hp] using (div_pos hr_pos hn_pos)
  have hp_lt_one : p < 1 := by
    have hr_lt : (r : ℝ) < n := by
      exact (Nat.cast_lt.mpr (Nat.lt_of_sub_pos hnr))
    simpa [hp] using (div_lt_one hn_pos).2 hr_lt

  -- Rewrite the average as the descending-factorial hypergeometric sum.
  have havg_desc :
      avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
        ∑ t : Fin (d + 1),
          (Nat.choose d t.1 : ℝ) *
            (r.descFactorial t.1 : ℝ) *
              ((n - r).descFactorial (d - t.1) : ℝ) /
                (n.descFactorial d : ℝ) *
            (((1 - p) / p) ^ t.1) * ((p / (1 - p)) ^ (d - t.1)) :=
    avg_cubeCharacter_sq_slice_simplify_descFactorial (n := n) (r := r) (d := d)
      (hrn := hrn) (hd := hd) (hd' := hd') (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (S := S) hS

  -- Simplify the `p`-ratios to `(n-r)/r` and `r/(n-r)`.
  have hratio1 : (1 - p) / p = ((n - r : ℕ) : ℝ) / (r : ℝ) := by
    simpa [hp] using (one_sub_div_p_div_p_eq (n := n) (r := r) hn hr hrn)
  have hratio2 : p / (1 - p) = (r : ℝ) / ((n - r : ℕ) : ℝ) := by
    have := p_div_one_sub_div_p_eq (n := n) (r := r) hn hr hrn hnr
    simpa [hp] using this

  -- Use the factorization to write the summand as `(binomial term) * (correction)`.
  have havg_fact :
      avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
        ∑ t : Fin (d + 1), characterWeightedCorrection n r d t := by
    rw [havg_desc]
    simp_rw [hratio1, hratio2]
    apply Fintype.sum_congr
    intro t
    exact descFactorial_summand_eq_characterWeightedCorrection (n := n) (r := r) (d := d) t hn

  -- Use the base binomial identity `∑ b_t = 1`.
  have hbase : (∑ t : Fin (d + 1), characterBinomialWeight n r d t) = 1 := by
    exact characterBinomialWeight_sum_eq_one (n := n) (r := r) (d := d) hn hrn

  have hb_nonneg : ∀ t : Fin (d + 1), 0 ≤ characterBinomialWeight n r d t := by
    intro t
    exact characterBinomialWeight_nonneg n r d t
  have hcorr_b : ∀ t : Fin (d + 1), |characterCorrectionFactor n r d t - 1| ≤ E := by
    intro t
    exact characterCorrectionFactor_deviation (n := n) (r := r) (d := d) t hn hr hnr
      hd_sq_r hd_sq_nr hd_sq_n hε_small
  have hweighted :
      |(∑ t : Fin (d + 1),
          characterBinomialWeight n r d t * characterCorrectionFactor n r d t) - 1| ≤ E :=
    abs_sum_weight_mul_corr_sub_one_le
      (characterBinomialWeight n r d) (characterCorrectionFactor n r d) E
      hb_nonneg hbase hcorr_b
  have havg_b :
      avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
        ∑ t : Fin (d + 1),
          characterBinomialWeight n r d t * characterCorrectionFactor n r d t := by
    simpa [characterWeightedCorrection] using havg_fact
  rw [havg_b]
  exact hweighted


end Slice
