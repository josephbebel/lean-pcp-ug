import Slice.FKN.Hypergeometric
import Mathlib.Algebra.Order.Round

/-!
# Rounding the affine constant in Filmus's slice FKN theorem

This file formalizes Lemma 4.8 of Filmus, *Friedgut–Kalai–Naor theorem for slices of the Boolean
cube*: if a Boolean function on the slice is close to `|T ∩ S| + m` for a real constant `m`, the
constant can be rounded to its nearest integer, and Lemma 4.7 shows that this integer is `0` or
`1`.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

/-- For every integer `z`, `(z - round m)² ≤ 4 (z - m)²`. -/
theorem int_sub_round_sq_le_four_mul_int_sub_sq (m : ℝ) (z : ℤ) :
    ((z : ℝ) - (round m : ℝ)) ^ 2 ≤ 4 * ((z : ℝ) - m) ^ 2 := by
  have hnearest := round_le m z
  have htriangle :
      |(z : ℝ) - (round m : ℝ)| ≤
        |(z : ℝ) - m| + |m - (round m : ℝ)| := by
    calc
      |(z : ℝ) - (round m : ℝ)| =
          |((z : ℝ) - m) + (m - (round m : ℝ))| := by ring_nf
      _ ≤ |(z : ℝ) - m| + |m - (round m : ℝ)| := abs_add_le _ _
  have hnearest' : |m - (round m : ℝ)| ≤ |(z : ℝ) - m| := by
    simpa only [abs_sub_comm] using hnearest
  have hdouble :
      |(z : ℝ) - (round m : ℝ)| ≤ 2 * |(z : ℝ) - m| := by
    linarith
  have hsquare := mul_self_le_mul_self
    (abs_nonneg ((z : ℝ) - (round m : ℝ))) hdouble
  nlinarith [sq_abs ((z : ℝ) - (round m : ℝ)), sq_abs ((z : ℝ) - m)]

/-- If an integer is not the nearest integer to `m`, its squared distance from `m` is at least
one quarter. -/
theorem one_fourth_le_int_sub_sq_of_ne_round (m : ℝ) (z : ℤ)
    (hz : z ≠ round m) : (1 / 4 : ℝ) ≤ ((z : ℝ) - m) ^ 2 := by
  have hcastNe : (z : ℝ) ≠ (round m : ℝ) := by exact_mod_cast hz
  have hintegerInt : (1 : ℤ) ≤ |z - round m| :=
    Int.one_le_abs (sub_ne_zero.mpr hz)
  have hinteger : (1 : ℝ) ≤ |(z : ℝ) - (round m : ℝ)| := by
    exact_mod_cast hintegerInt
  have hround := int_sub_round_sq_le_four_mul_int_sub_sq m z
  nlinarith [sq_abs ((z : ℝ) - (round m : ℝ)),
    sq_nonneg (|(z : ℝ) - (round m : ℝ)| - 1)]

/-- **Filmus Lemma 4.8.** Let `0 < k ≤ n/2`, `|S| ≤ n/2` and `p = k/n`, and let `f` be Boolean on
the `k`-slice with `E[(f T - |T ∩ S| - m)²] ≤ γ ≤ 1/200000`. Then there is `μ ∈ {0, 1}` with
`E[(f T - |T ∩ S| - μ)²] ≤ 4γ` and `(m - μ)² ≤ 820 γ`; moreover `|S| ≤ 3/(2p)`, from Lemma 4.7. -/
theorem filmus_hypergeom_round_constant {n k : ℕ} (S : Finset (Fin n))
    (hkPos : 0 < k) (hk : k ≤ n / 2) (hS : S.card ≤ n / 2)
    (f : Slice n k → ℝ) (hf : ∀ T, f T = 0 ∨ f T = 1) (m γ : ℝ)
    (hγ : γ ≤ 1 / 200000)
    (happrox :
      Probability.avg (fun T => (f T - ((T.val ∩ S).card : ℝ) - m) ^ 2) ≤ γ) :
    ∃ μ : ℤ, (μ = 0 ∨ μ = 1) ∧
      Probability.avg (fun T =>
        (f T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 4 * γ ∧
      (m - (μ : ℝ)) ^ 2 ≤ 820 * γ ∧
      (S.card : ℝ) ≤ (3 / 2 : ℝ) / ((k : ℝ) / (n : ℝ)) := by
  classical
  have hkn : k ≤ n := by omega
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn)
  let μ := round m
  have hbad (T : Slice n k)
      (hpair : ¬ (((T.val ∩ S).card : ℤ) = -μ ∨
        ((T.val ∩ S).card : ℤ) = -μ + 1)) :
      (1 / 4 : ℝ) ≤ (f T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
    rcases hf T with hfT | hfT
    · have hz : -((T.val ∩ S).card : ℤ) ≠ μ := by
        intro hz
        apply hpair
        left
        omega
      have h := one_fourth_le_int_sub_sq_of_ne_round m
        (-((T.val ∩ S).card : ℤ)) (by simpa only [μ] using hz)
      rw [hfT]
      norm_num only [Int.cast_neg, Int.cast_natCast] at h
      convert h using 1 ; ring
    · have hz : 1 - ((T.val ∩ S).card : ℤ) ≠ μ := by
        intro hz
        apply hpair
        right
        omega
      have h := one_fourth_le_int_sub_sq_of_ne_round m
        (1 - ((T.val ∩ S).card : ℤ)) (by simpa only [μ] using hz)
      rw [hfT]
      norm_num only [Int.cast_sub, Int.cast_one, Int.cast_natCast] at h
      convert h using 1
  have hgoodPoint (T : Slice n k) :
      1 - 4 * (f T - ((T.val ∩ S).card : ℝ) - m) ^ 2 ≤
        if ((T.val ∩ S).card : ℤ) = -μ ∨
            ((T.val ∩ S).card : ℤ) = -μ + 1 then 1 else 0 := by
    by_cases hpair : ((T.val ∩ S).card : ℤ) = -μ ∨
        ((T.val ∩ S).card : ℤ) = -μ + 1
    · rw [ite_eq_left hpair]
      nlinarith [sq_nonneg (f T - ((T.val ∩ S).card : ℝ) - m)]
    · rw [ite_eq_right hpair]
      nlinarith [hbad T hpair]
  have hgoodAvg := Probability.avg_le_avg hgoodPoint
  rw [Probability.avg_sub, Probability.avg_const, Probability.avg_mul_left] at hgoodAvg
  have hconcentrated :
      1 - (1 / 50000 : ℝ) ≤ hypergeomIntPairMass (k := k) S (-μ) := by
    change 1 - (1 / 50000 : ℝ) ≤ Probability.avg (fun T : Slice n k =>
      if ((T.val ∩ S).card : ℤ) = -μ ∨
          ((T.val ∩ S).card : ℤ) = -μ + 1 then 1 else 0)
    nlinarith
  obtain ⟨hzeroMass, hcard⟩ :=
    filmus_hypergeom_two_point_int S hkPos hk hS (-μ) hconcentrated
  have hμ : μ = 0 ∨ μ = 1 := by
    by_contra hμ
    have hzeroBadPoint (T : Slice n k) :
        (1 / 4 : ℝ) * (if (T.val ∩ S).card = 0 then 1 else 0) ≤
          (f T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
      by_cases hzero : (T.val ∩ S).card = 0
      · rw [ite_eq_left hzero]
        rcases hf T with hfT | hfT
        · have h := one_fourth_le_int_sub_sq_of_ne_round m 0 (by
            simpa only [μ] using fun h => hμ (Or.inl h.symm))
          rw [hfT, hzero]
          norm_num at ⊢ h
          exact h
        · have h := one_fourth_le_int_sub_sq_of_ne_round m 1 (by
            simpa only [μ] using fun h => hμ (Or.inr h.symm))
          rw [hfT, hzero]
          norm_num at ⊢ h
          exact h
      · rw [ite_eq_right hzero]
        norm_num
        exact sq_nonneg (f T - ((T.val ∩ S).card : ℝ) - m)
    have hzeroBadAvg := Probability.avg_le_avg hzeroBadPoint
    rw [Probability.avg_mul_left] at hzeroBadAvg
    change (1 / 4 : ℝ) * hypergeomMass (k := k) S 0 ≤
      Probability.avg (fun T => (f T - ((T.val ∩ S).card : ℝ) - m) ^ 2) at hzeroBadAvg
    nlinarith
  have hroundPoint (T : Slice n k) :
      (f T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2 ≤
        4 * (f T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
    rcases hf T with hfT | hfT
    · have h := int_sub_round_sq_le_four_mul_int_sub_sq m
        (-((T.val ∩ S).card : ℤ))
      rw [hfT]
      norm_num only [Int.cast_neg, Int.cast_natCast] at h
      dsimp only [μ]
      convert h using 1 <;> ring
    · have h := int_sub_round_sq_le_four_mul_int_sub_sq m
        (1 - ((T.val ∩ S).card : ℤ))
      rw [hfT]
      norm_num only [Int.cast_sub, Int.cast_one, Int.cast_natCast] at h
      dsimp only [μ]
      convert h using 1
  have hroundAvg := Probability.avg_le_avg hroundPoint
  rw [Probability.avg_mul_left] at hroundAvg
  have hrounded :
      Probability.avg (fun T =>
        (f T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 4 * γ :=
    hroundAvg.trans (mul_le_mul_of_nonneg_left happrox (by norm_num))
  have hcenterPoint (T : Slice n k) :
      (m - (μ : ℝ)) ^ 2 * (if (T.val ∩ S).card = 0 then 1 else 0) ≤
        (f T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
    by_cases hzero : (T.val ∩ S).card = 0
    · rw [ite_eq_left hzero]
      rcases hf T with hfT | hfT
      · have hnearest := round_le m 0
        rw [hfT, hzero]
        norm_num at ⊢ hnearest
        dsimp only [μ]
        nlinarith [sq_abs (m - (round m : ℝ)), sq_abs m,
          mul_self_le_mul_self (abs_nonneg (m - (round m : ℝ))) hnearest]
      · have hnearest := round_le m 1
        rw [hfT, hzero]
        norm_num at ⊢ hnearest
        dsimp only [μ]
        nlinarith [sq_abs (m - (round m : ℝ)), sq_abs (m - 1),
          mul_self_le_mul_self (abs_nonneg (m - (round m : ℝ))) hnearest]
    · rw [ite_eq_right hzero]
      norm_num
      exact sq_nonneg (f T - ((T.val ∩ S).card : ℝ) - m)
  have hcenterAvg := Probability.avg_le_avg hcenterPoint
  rw [Probability.avg_mul_left] at hcenterAvg
  change (m - (μ : ℝ)) ^ 2 * hypergeomMass (k := k) S 0 ≤
    Probability.avg (fun T => (f T - ((T.val ∩ S).card : ℝ) - m) ^ 2) at hcenterAvg
  have hcenter : (m - (μ : ℝ)) ^ 2 ≤ 820 * γ := by
    have hcenterNonneg := sq_nonneg (m - (μ : ℝ))
    nlinarith [mul_le_mul_of_nonneg_left hzeroMass hcenterNonneg]
  exact ⟨μ, hμ, hrounded, hcenter, hcard⟩

end Slice.FKN
