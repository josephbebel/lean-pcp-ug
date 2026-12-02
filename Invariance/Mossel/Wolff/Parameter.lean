import Invariance.Mossel.Wolff.Eta
import Invariance.Mossel.Wolff.Positivity

/-!
# Identifying the two forms of Wolff's sharp parameter

This file shows that the Latała–Oleszkiewicz squared parameter `r*` of the two-point space with
masses `λ, 1 - λ` (`wolffLoRStar`), taken at the Hölder conjugate `p = q/(q-1)`, equals the square
of Mossel's `η_q(λ)` (`wolffEta`) for `0 < λ < 1/2` and `q > 2`; hence `η_q(λ) = √r*`. The proof
follows the change of variables in the Latała–Oleszkiewicz exercise of Chapter 11 of O'Donnell's
*Analysis of Boolean Functions* and Mossel's displayed formula for Theorem 3.17.
-/

namespace Invariance.Mossel

noncomputable section

/-- For `0 < λ < 1/2` and `q > 2`, `η_q(λ)² = (A^(1/q) - A^(-1/q)) / (A^(1/q') - A^(-1/q'))`. -/
lemma wolffEta_sq
    {lambda q : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hq : 2 < q) :
    wolffEta q lambda ^ (2 : ℕ) =
      ((wolffA lambda) ^ q⁻¹ - (wolffA lambda) ^ (-q⁻¹)) /
        ((wolffA lambda) ^ (wolffConjugate q)⁻¹ -
          (wolffA lambda) ^ (-(wolffConjugate q)⁻¹)) := by
  let p := wolffConjugate q
  let A := wolffA lambda
  have hne : lambda ≠ 1 / 2 := ne_of_lt hhalf
  have hA : 1 < A := by
    dsimp [A, wolffA]
    rw [one_lt_div hlambda]
    linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by
    dsimp [p, wolffConjugate]
    exact div_pos hq0 (by linarith)
  have hnum : 0 < A ^ p⁻¹ - A ^ (-p⁻¹) := by
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hA (by
      have : 0 < p⁻¹ := inv_pos.mpr hp0
      linarith))
  have hden : 0 < A ^ q⁻¹ - A ^ (-q⁻¹) := by
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hA (by
      have : 0 < q⁻¹ := inv_pos.mpr hq0
      linarith))
  have hratio : 0 <
      (A ^ p⁻¹ - A ^ (-p⁻¹)) / (A ^ q⁻¹ - A ^ (-q⁻¹)) :=
    div_pos hnum hden
  simp only [wolffEta, hne, ite_false]
  change
    (((A ^ p⁻¹ - A ^ (-p⁻¹)) / (A ^ q⁻¹ - A ^ (-q⁻¹))) ^
      (-(1 / 2 : ℝ))) ^ (2 : ℕ) =
      (A ^ q⁻¹ - A ^ (-q⁻¹)) / (A ^ p⁻¹ - A ^ (-p⁻¹))
  rw [← Real.rpow_natCast]
  calc
    (((A ^ p⁻¹ - A ^ (-p⁻¹)) / (A ^ q⁻¹ - A ^ (-q⁻¹))) ^
        (-(1 / 2 : ℝ))) ^ (2 : ℝ) =
      ((A ^ p⁻¹ - A ^ (-p⁻¹)) / (A ^ q⁻¹ - A ^ (-q⁻¹))) ^
        ((-(1 / 2 : ℝ)) * 2) :=
      (Real.rpow_mul hratio.le (-(1 / 2 : ℝ)) 2).symm
    _ = (A ^ q⁻¹ - A ^ (-q⁻¹)) / (A ^ p⁻¹ - A ^ (-p⁻¹)) := by
      rw [show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num,
        Real.rpow_neg_one, inv_div]

/-- The ratio of the two-point roots `λ^(1/p) / (1-λ)^(1/p)` is `A^(-1/p)`, with
`A = (1-λ)/λ`. -/
lemma wolffLo_root_ratio_eq_A
    {lambda p : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda < 1) :
    wolffLoAlphaRoot lambda p / wolffLoBetaRoot lambda p =
      wolffA lambda ^ (-p⁻¹) := by
  have hcomp : 0 < 1 - lambda := by linarith
  have hA : 0 < wolffA lambda := by
    unfold wolffA
    exact div_pos hcomp hlambda
  unfold wolffLoAlphaRoot wolffLoBetaRoot
  rw [one_div]
  rw [← Real.div_rpow hlambda.le hcomp.le]
  have hfrac : lambda / (1 - lambda) = (wolffA lambda)⁻¹ := by
    unfold wolffA
    field_simp [hlambda.ne', hcomp.ne']
  rw [hfrac, Real.inv_rpow hA.le]
  rw [← Real.rpow_neg hA.le]

/-- For `0 < λ < 1/2` and `q > 2`, the Latała–Oleszkiewicz parameter at the conjugate exponent
`q' = q/(q-1)` equals `η_q(λ)²`. -/
lemma wolffLoRStar_eq_wolffEta_sq
    {lambda q : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hq : 2 < q) :
    wolffLoRStar lambda (wolffConjugate q) = wolffEta q lambda ^ (2 : ℕ) := by
  let p := wolffConjugate q
  let A := wolffA lambda
  let x := A ^ (-p⁻¹)
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : 0 < p := by
    dsimp [p, wolffConjugate]
    exact div_pos hq0 hq1
  have hA : 1 < A := by
    dsimp [A, wolffA]
    rw [one_lt_div hlambda]
    linarith
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hinvSum : q⁻¹ + p⁻¹ = 1 := by
    dsimp [p, wolffConjugate]
    field_simp [hq0.ne', hq1.ne']
    ring
  have hqSubp : q⁻¹ - p⁻¹ = (-p⁻¹) * (2 - p) := by
    dsimp [p, wolffConjugate]
    field_simp [hq0.ne', hq1.ne']
    ring
  have hxPowT : x ^ (2 - p) = A ^ (q⁻¹ - p⁻¹) := by
    dsimp [x]
    calc
      (A ^ (-p⁻¹)) ^ (2 - p) = A ^ ((-p⁻¹) * (2 - p)) :=
        (Real.rpow_mul hA0.le (-p⁻¹) (2 - p)).symm
      _ = A ^ (q⁻¹ - p⁻¹) := by rw [hqSubp]
  have hxPowP : x ^ p = A ^ (-1 : ℝ) := by
    dsimp [x]
    calc
      (A ^ (-p⁻¹)) ^ p = A ^ ((-p⁻¹) * p) :=
        (Real.rpow_mul hA0.le (-p⁻¹) p).symm
      _ = A ^ (-1 : ℝ) := by
        congr 1
        field_simp [hp0.ne']
  have hxSq : x ^ (2 : ℕ) = A ^ (-(2 * p⁻¹)) := by
    rw [← Real.rpow_two]
    dsimp [x]
    calc
      (A ^ (-p⁻¹)) ^ (2 : ℝ) = A ^ ((-p⁻¹) * 2) :=
        (Real.rpow_mul hA0.le (-p⁻¹) 2).symm
      _ = A ^ (-(2 * p⁻¹)) := by ring_nf
  have hnumMul :
      (A ^ q⁻¹ - A ^ (-q⁻¹)) * A ^ (-p⁻¹) =
        A ^ (q⁻¹ - p⁻¹) - A ^ (-1 : ℝ) := by
    calc
      (A ^ q⁻¹ - A ^ (-q⁻¹)) * A ^ (-p⁻¹) =
          A ^ q⁻¹ * A ^ (-p⁻¹) - A ^ (-q⁻¹) * A ^ (-p⁻¹) := by ring
      _ = A ^ (q⁻¹ + (-p⁻¹)) - A ^ ((-q⁻¹) + (-p⁻¹)) := by
        rw [← Real.rpow_add hA0, ← Real.rpow_add hA0]
      _ = A ^ (q⁻¹ - p⁻¹) - A ^ (-1 : ℝ) := by
        rw [show q⁻¹ + (-p⁻¹) = q⁻¹ - p⁻¹ by ring,
          show (-q⁻¹) + (-p⁻¹) = (-1 : ℝ) by linarith]
  have hdenMul :
      (A ^ p⁻¹ - A ^ (-p⁻¹)) * A ^ (-p⁻¹) =
        1 - A ^ (-(2 * p⁻¹)) := by
    calc
      (A ^ p⁻¹ - A ^ (-p⁻¹)) * A ^ (-p⁻¹) =
          A ^ p⁻¹ * A ^ (-p⁻¹) - A ^ (-p⁻¹) * A ^ (-p⁻¹) := by ring
      _ = A ^ (p⁻¹ + (-p⁻¹)) - A ^ ((-p⁻¹) + (-p⁻¹)) := by
        rw [← Real.rpow_add hA0, ← Real.rpow_add hA0]
      _ = 1 - A ^ (-(2 * p⁻¹)) := by
        rw [show p⁻¹ + (-p⁻¹) = 0 by ring, Real.rpow_zero]
        congr 2
        ring
  have ht : A ^ (-p⁻¹) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA0 _)
  rw [wolffLoRStar_ratio hlambda hhalf hp0]
  rw [wolffLo_root_ratio_eq_A hlambda (by linarith)]
  rw [wolffEta_sq hlambda hhalf hq]
  change (x ^ (2 - p) - x ^ p) / (1 - x ^ (2 : ℕ)) =
    (A ^ q⁻¹ - A ^ (-q⁻¹)) / (A ^ p⁻¹ - A ^ (-p⁻¹))
  rw [hxPowT, hxPowP, hxSq]
  calc
    (A ^ (q⁻¹ - p⁻¹) - A ^ (-1 : ℝ)) / (1 - A ^ (-(2 * p⁻¹))) =
        ((A ^ q⁻¹ - A ^ (-q⁻¹)) * A ^ (-p⁻¹)) /
          ((A ^ p⁻¹ - A ^ (-p⁻¹)) * A ^ (-p⁻¹)) := by
      rw [hnumMul, hdenMul]
    _ = (A ^ q⁻¹ - A ^ (-q⁻¹)) / (A ^ p⁻¹ - A ^ (-p⁻¹)) := by
      exact mul_div_mul_right _ _ ht

/-- `η_q(λ) > 0` for `0 < λ < 1/2` and `q > 2`. -/
lemma wolffEta_pos
    {lambda q : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hq : 2 < q) : 0 < wolffEta q lambda := by
  let p := wolffConjugate q
  let A := wolffA lambda
  have hne : lambda ≠ 1 / 2 := ne_of_lt hhalf
  have hA : 1 < A := by
    dsimp [A, wolffA]
    rw [one_lt_div hlambda]
    linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by
    dsimp [p, wolffConjugate]
    exact div_pos hq0 (by linarith)
  have hnum : 0 < A ^ p⁻¹ - A ^ (-p⁻¹) := by
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hA (by
      have : 0 < p⁻¹ := inv_pos.mpr hp0
      linarith))
  have hden : 0 < A ^ q⁻¹ - A ^ (-q⁻¹) := by
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hA (by
      have : 0 < q⁻¹ := inv_pos.mpr hq0
      linarith))
  simp only [wolffEta, hne, ite_false]
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

/-- For `0 < λ < 1/2` and `q > 2`, `η_q(λ) = √(r*(λ, q'))` with `q' = q/(q-1)`. -/
lemma sqrt_wolffLoRStar_eq_wolffEta
    {lambda q : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hq : 2 < q) :
    Real.sqrt (wolffLoRStar lambda (wolffConjugate q)) = wolffEta q lambda := by
  rw [wolffLoRStar_eq_wolffEta_sq hlambda hhalf hq,
    Real.sqrt_sq_eq_abs, abs_of_pos (wolffEta_pos hlambda hhalf hq)]

end

end Invariance.Mossel
