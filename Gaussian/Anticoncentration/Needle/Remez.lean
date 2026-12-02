import Mathlib

/-!
# Lagrange node bounds and polynomial growth

Used for Carbery–Wright Proposition 2 (`Gaussian.Anticoncentration.Needle.ExpWeight`). For a real
polynomial `P` of degree at most `d`, `d + 1` nodes with consecutive gaps at least `g` at which
`|P| ≤ η` give `|P y| ≤ η (2R/g)^d / d!` for every `y` within `R` of all nodes
(`cw_abs_eval_le_of_nodes`; the Lagrange basis has denominators `j! (d-j)! g^d`). Equispaced
nodes give the growth bound `|P t| ≤ S (2 e t / T)^d` for `t ≥ T` when `|P| ≤ S` on `[0, T]`
(`cw_abs_eval_le_growth`). Quantile nodes give the Remez-type bound of
`Gaussian.Anticoncentration.Needle.QuantileSublevel`.
-/

namespace Gaussian
section
namespace CarberyWright

open Polynomial Finset _root_.MeasureTheory

noncomputable section

theorem cw_prod_range_erase (d j : ℕ) (hj : j < d + 1) :
    ∏ n ∈ (range (d + 1)).erase j, |((j : ℝ) - (n : ℝ))| = (j.factorial : ℝ) * ((d - j).factorial : ℝ) := by
  have hsplit : (range (d + 1)).erase j = range j ∪ Ico (j + 1) (d + 1) := by
    ext n; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range j) (Ico (j + 1) (d + 1)) := by
    rw [Finset.disjoint_left]; intro n hn hn'; simp only [mem_range, mem_Ico] at hn hn'; omega
  rw [hsplit, prod_union hdisj]
  congr 1
  · -- ∏_{n<j} (j - n) = j!
    have : ∀ n ∈ range j, |((j : ℝ) - (n : ℝ))| = ((j - 1 - n + 1 : ℕ) : ℝ) := by
      intro n hn
      rw [mem_range] at hn
      rw [abs_of_nonneg (by have : (n:ℝ) ≤ j := by exact_mod_cast hn.le
                            linarith)]
      have : j - 1 - n + 1 = j - n := by omega
      rw [this, Nat.cast_sub hn.le]
    rw [prod_congr rfl this]
    have h := prod_range_reflect (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) j
    rw [h, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
  · rw [prod_Ico_eq_prod_range]
    have : ∀ k ∈ range (d + 1 - (j + 1)), |((j : ℝ) - ((j + 1 + k : ℕ) : ℝ))| = ((k + 1 : ℕ) : ℝ) := by
      intro k _
      push_cast
      rw [show (j : ℝ) - (j + 1 + k) = -((k + 1 : ℕ) : ℝ) by push_cast; ring, abs_neg, abs_of_nonneg (by positivity)]
      push_cast; ring
    rw [prod_congr rfl this, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
    congr 2
    omega


theorem cw_prod_dist_fin (d : ℕ) (j : Fin (d + 1)) :
    ∏ i ∈ (univ : Finset (Fin (d + 1))).erase j, |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| =
      ((j : ℕ).factorial : ℝ) * ((d - (j : ℕ)).factorial : ℝ) := by
  rw [← cw_prod_range_erase d j j.isLt]
  have himg : ((univ : Finset (Fin (d + 1))).erase j).image Fin.val
      = (range (d + 1)).erase (j : ℕ) := by
    ext n
    simp only [mem_image, mem_erase, mem_univ, and_true, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fun h => hi (Fin.ext h), i.isLt⟩
    · rintro ⟨hn, hn'⟩
      exact ⟨⟨n, hn'⟩, fun h => hn (by simpa using congrArg Fin.val h), rfl⟩
  rw [← himg, prod_image (fun a _ b _ h => Fin.ext h)]

theorem cw_sum_inv_factorial (d : ℕ) :
    ∑ j : Fin (d + 1), 1 / (((j : ℕ).factorial : ℝ) * ((d - (j : ℕ)).factorial : ℝ)) =
      2 ^ d / (d.factorial : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 1 / (((j : ℕ).factorial : ℝ) * ((d - j).factorial : ℝ))) (d + 1)]
  have h : ∀ j ∈ range (d + 1), 1 / (((j : ℕ).factorial : ℝ) * ((d - j).factorial : ℝ))
      = (d.choose j : ℝ) / (d.factorial : ℝ) := by
    intro j hj
    have hjd : j ≤ d := by simpa [Nat.lt_succ_iff] using hj
    have := Nat.choose_mul_factorial_mul_factorial hjd
    have h2 : (d.choose j : ℝ) * (j.factorial : ℝ) * ((d - j).factorial : ℝ) = d.factorial := by
      exact_mod_cast this
    have hpos : (0 : ℝ) < (j.factorial : ℝ) * ((d - j).factorial : ℝ) := by positivity
    rw [div_eq_div_iff hpos.ne' (by positivity), ← h2]; ring
  rw [sum_congr rfl h, ← sum_div]
  congr 1
  exact_mod_cast Nat.sum_range_choose d

theorem cw_gap_abs (d : ℕ) (x : Fin (d + 1) → ℝ) (g : ℝ) (hg : 0 < g)
    (hx : ∀ i j : Fin (d + 1), i < j → (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * g ≤ x j - x i)
    (i j : Fin (d + 1)) (hij : i ≠ j) :
    |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| * g ≤ |x j - x i| := by
  rcases lt_or_gt_of_ne hij with h | h
  · have h1 := hx i j h
    have h2 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast h
    have h3 : 0 < (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * g := mul_pos (by linarith) hg
    rw [abs_of_pos (by linarith : (0 : ℝ) < ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)),
      abs_of_pos (by linarith)]
    exact h1
  · have h1 := hx j i h
    have h2 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast h
    have h3 : 0 < (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * g := mul_pos (by linarith) hg
    rw [abs_of_neg (by linarith : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) < 0),
      abs_of_neg (by linarith)]
    nlinarith

theorem cw_abs_basis_le (d : ℕ) (x : Fin (d + 1) → ℝ) (g : ℝ) (hg : 0 < g)
    (hx : ∀ i j : Fin (d + 1), i < j → (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * g ≤ x j - x i)
    (R y : ℝ) (hy : ∀ i, |y - x i| ≤ R) (j : Fin (d + 1)) :
    |(Lagrange.basis univ x j).eval y| ≤
      R ^ d / (g ^ d * (((j : ℕ).factorial : ℝ) * ((d - (j : ℕ)).factorial : ℝ))) := by
  have hcard : ((univ : Finset (Fin (d + 1))).erase j).card = d := by
    rw [card_erase_of_mem (mem_univ j)]; simp
  have hform : |(Lagrange.basis univ x j).eval y| =
      (∏ i ∈ (univ : Finset (Fin (d + 1))).erase j, |y - x i|) /
        ∏ i ∈ (univ : Finset (Fin (d + 1))).erase j, |x j - x i| := by
    rw [Lagrange.basis, eval_prod, abs_prod, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp [Lagrange.basisDivisor, abs_mul, abs_inv, div_eq_inv_mul]
  have hnum : ∏ i ∈ (univ : Finset (Fin (d + 1))).erase j, |y - x i| ≤ R ^ d := by
    calc ∏ i ∈ (univ : Finset (Fin (d + 1))).erase j, |y - x i|
        ≤ ∏ i ∈ (univ : Finset (Fin (d + 1))).erase j, R :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hy i)
      _ = R ^ d := by rw [prod_const, hcard]
  have hden : g ^ d * (((j : ℕ).factorial : ℝ) * ((d - (j : ℕ)).factorial : ℝ)) ≤
      ∏ i ∈ (univ : Finset (Fin (d + 1))).erase j, |x j - x i| := by
    calc g ^ d * (((j : ℕ).factorial : ℝ) * ((d - (j : ℕ)).factorial : ℝ))
        = ∏ i ∈ (univ : Finset (Fin (d + 1))).erase j, (|((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| * g) := by
          rw [prod_mul_distrib, cw_prod_dist_fin, prod_const, hcard]; ring
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => mul_nonneg (abs_nonneg _) hg.le)
          (fun i hi => cw_gap_abs d x g hg hx i j (mem_erase.mp hi).1)
  have hpos : 0 < g ^ d * (((j : ℕ).factorial : ℝ) * ((d - (j : ℕ)).factorial : ℝ)) := by
    have := Nat.factorial_pos (j : ℕ)
    have := Nat.factorial_pos (d - (j : ℕ))
    positivity
  rw [hform]
  exact div_le_div₀ (le_trans (prod_nonneg fun i _ => abs_nonneg _) hnum) hnum hpos hden

/-- Lagrange node bound: if `deg P ≤ d`, the `d + 1` nodes `x i` satisfy
`x j - x i ≥ (j - i) g` for `i < j`, `|P (x i)| ≤ η` for all `i`, and `|y - x i| ≤ R` for all `i`,
then `|P y| ≤ η (2R/g)^d / d!`. -/
theorem cw_abs_eval_le_of_nodes (P : ℝ[X]) (d : ℕ) (hP : P.natDegree ≤ d)
    (x : Fin (d + 1) → ℝ) (g : ℝ) (hg : 0 < g)
    (hx : ∀ i j : Fin (d + 1), i < j → (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * g ≤ x j - x i)
    (η R y : ℝ) (hη : ∀ i, |P.eval (x i)| ≤ η) (hy : ∀ i, |y - x i| ≤ R) :
    |P.eval y| ≤ η * (2 * R / g) ^ d / (d.factorial : ℝ) := by
  have hinj : Set.InjOn x (univ : Finset (Fin (d + 1))) := by
    intro i _ j _ hij
    by_contra hne
    have h := cw_gap_abs d x g hg hx i j hne
    rw [hij, sub_self, abs_zero] at h
    have h2 : (0 : ℝ) < |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| := by
      rw [abs_pos, sub_ne_zero]
      intro h3
      exact hne (Fin.ext (by exact_mod_cast h3.symm))
    have := mul_pos h2 hg
    linarith
  have hdeg : P.degree < ((univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hP)
  have heq := Lagrange.eq_interpolate hinj hdeg
  have hsum : P.eval y = ∑ j, P.eval (x j) * (Lagrange.basis univ x j).eval y := by
    conv_lhs => rw [heq]
    simp [Lagrange.interpolate_apply, eval_finsetSum]
  have hg' : 0 < g ^ d := pow_pos hg d
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) (hη 0)
  calc |P.eval y| = |∑ j, P.eval (x j) * (Lagrange.basis univ x j).eval y| := by rw [← hsum]
    _ ≤ ∑ j, |P.eval (x j) * (Lagrange.basis univ x j).eval y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (d + 1), (η * R ^ d / g ^ d) *
          (1 / (((j : ℕ).factorial : ℝ) * ((d - (j : ℕ)).factorial : ℝ))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hb := cw_abs_basis_le d x g hg hx R y hy j
        have h1 : |P.eval (x j)| * |(Lagrange.basis univ x j).eval y| ≤
            η * (R ^ d / (g ^ d * (((j : ℕ).factorial : ℝ) * ((d - (j : ℕ)).factorial : ℝ)))) :=
          mul_le_mul (hη j) hb (abs_nonneg _) hη0
        refine h1.trans (le_of_eq ?_)
        field_simp
    _ = η * (2 * R / g) ^ d / (d.factorial : ℝ) := by
        rw [← Finset.mul_sum, cw_sum_inv_factorial, div_pow, mul_pow]
        field_simp

theorem cw_pow_div_factorial_le_exp_pow (d : ℕ) :
    (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp 1 ^ d := by
  have h := Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d
  have h2 : Real.exp (d : ℝ) = Real.exp 1 ^ d := by
    rw [← Real.exp_nat_mul, mul_one]
  rwa [h2] at h

/-- Growth outside `[0,T]`: `|P| ≤ S` on `[0,T]` and `t ≥ T` give `|P t| ≤ S (2 e t / T)^d`. -/
theorem cw_abs_eval_le_growth (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (T S t : ℝ) (hT : 0 < T) (hS : ∀ s ∈ Set.Icc (0 : ℝ) T, |P.eval s| ≤ S) (ht : T ≤ t) :
    |P.eval t| ≤ S * (2 * Real.exp 1 * t / T) ^ d := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hg : 0 < T / d := div_pos hT hdR
  have hnode : ∀ i : Fin (d + 1), ((i : ℕ) : ℝ) * T / d ∈ Set.Icc (0 : ℝ) T := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hdR]
    nlinarith
  have h := cw_abs_eval_le_of_nodes P d hP (fun i => ((i : ℕ) : ℝ) * T / d) (T / d) hg
    (fun i j _ => by
      refine le_of_eq ?_
      field_simp) S t t (fun i => hS _ (hnode i))
    (fun i => by
      have h1 := hnode i
      show |t - ((i : ℕ) : ℝ) * T / d| ≤ t
      exact abs_le.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1]⟩)
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0 ⟨le_rfl, hT.le⟩)
  have ht0 : 0 ≤ t := hT.le.trans ht
  refine h.trans ?_
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hq : (2 * t / (T / d)) ^ d / (d.factorial : ℝ) ≤ (2 * Real.exp 1 * t / T) ^ d := by
    have e1 : (2 * t / (T / d)) ^ d = (2 * t / T) ^ d * (d : ℝ) ^ d := by
      rw [← mul_pow]; congr 1; field_simp
    have e2 : (2 * Real.exp 1 * t / T) ^ d = (2 * t / T) ^ d * Real.exp 1 ^ d := by
      rw [← mul_pow]; congr 1; ring
    rw [e1, e2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (cw_pow_div_factorial_le_exp_pow d) (by positivity)
  calc S * (2 * t / (T / d)) ^ d / (d.factorial : ℝ)
      = S * ((2 * t / (T / d)) ^ d / (d.factorial : ℝ)) := by ring
    _ ≤ S * (2 * Real.exp 1 * t / T) ^ d := mul_le_mul_of_nonneg_left hq hS0

end

end CarberyWright
end
end Gaussian
