import UniqueGames.LongCode.Basic

/-!
# Variances of long-code cloud partitions

Means and variances for families of `q`-ary long-code cloud functions.

For a nonnegative family `h a` summing to `1` pointwise, with each `h a` of mean `1/q`, the
variances sum to at most `1 - 1/q` (`sum_longCodeVariance_le_one_sub_inv`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The mean of a real function on a finite type, under the uniform measure. -/
def longCodeMean
    {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  Probability.avg f

/-- The variance `E[f²] - (E f)²` of a real function on a finite type, under the uniform
measure. -/
def longCodeVariance
    {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  Probability.avg (fun x => (f x) ^ 2) - (longCodeMean f) ^ 2

lemma sq_le_self_of_unit_interval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 2 ≤ x := by
  nlinarith

lemma pointwise_le_one_of_partition
    {q : ℕ} [NeZero q] {R : ℕ}
    {h : LongCodeValue q → LongCodeRealFunc q R}
    (hnonneg : ∀ a x, 0 ≤ h a x)
    (hsum : ∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1)
    (a : LongCodeValue q) (x : LongCodePoint q R) :
    h a x ≤ 1 := by
  classical
  have hdecomp :
      Finset.sum (Finset.univ.erase a) (fun b => h b x) + h a x
        = ∑ b : LongCodeValue q, h b x := by
    simp [add_comm]
  have hrest_nonneg :
      0 ≤ Finset.sum (Finset.univ.erase a) (fun b => h b x) := by
    exact Finset.sum_nonneg fun b hb => hnonneg b x
  have htotal : Finset.sum (Finset.univ.erase a) (fun b => h b x) + h a x = 1 := by
    rw [hdecomp, hsum x]
  linarith

/-- A nonnegative fractional partition `h a` (`a : ZMod q`) of the cube with every part of mean
`1/q` has total variance at most `1 - 1/q`. -/
theorem sum_longCodeVariance_le_one_sub_inv
    {q R : ℕ} [NeZero q]
    {h : LongCodeValue q → LongCodeRealFunc q R}
    (hnonneg : ∀ a x, 0 ≤ h a x)
    (hsum : ∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1)
    (havg : ∀ a : LongCodeValue q, longCodeMean (h a) = 1 / q) :
    ∑ a : LongCodeValue q, longCodeVariance (h a) ≤ 1 - 1 / q := by
  have hsquare_pointwise :
      ∀ x : LongCodePoint q R,
        ∑ a : LongCodeValue q, (h a x) ^ 2 ≤ 1 := by
    intro x
    calc
      ∑ a : LongCodeValue q, (h a x) ^ 2
        ≤ ∑ a : LongCodeValue q, h a x := by
            refine Finset.sum_le_sum ?_
            intro a ha
            exact sq_le_self_of_unit_interval
              (hnonneg a x)
              (pointwise_le_one_of_partition (q := q) (R := R) hnonneg hsum a x)
      _ = 1 := hsum x
  have hsquare_avg :
      ∑ a : LongCodeValue q, Probability.avg (fun x : LongCodePoint q R => (h a x) ^ 2) ≤ 1 := by
    calc
      ∑ a : LongCodeValue q, Probability.avg (fun x : LongCodePoint q R => (h a x) ^ 2)
        =
      Probability.avg (fun x : LongCodePoint q R => ∑ a : LongCodeValue q, (h a x) ^ 2) := by
          simpa using
            sum_avg_eq_avg_sum
              (f := fun a (x : LongCodePoint q R) => (h a x) ^ 2)
      _ ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
          unfold Probability.avg
          refine div_le_div_of_nonneg_right ?_ ?_
          · refine Finset.sum_le_sum ?_
            intro x hx
            exact hsquare_pointwise x
          · exact Nat.cast_nonneg _
      _ = 1 := by
          simpa using (avg_const (α := LongCodePoint q R) (c := (1 : ℝ)))
  calc
    ∑ a : LongCodeValue q, longCodeVariance (h a)
      =
    ∑ a : LongCodeValue q, Probability.avg (fun x : LongCodePoint q R => (h a x) ^ 2) -
      ∑ a : LongCodeValue q, (longCodeMean (h a)) ^ 2 := by
        simp [longCodeVariance, Finset.sum_sub_distrib]
    _ ≤ 1 - ∑ a : LongCodeValue q, (longCodeMean (h a)) ^ 2 := by
        exact sub_le_sub_right hsquare_avg _
    _ = 1 - ∑ a : LongCodeValue q, (1 / q : ℝ) ^ 2 := by
        congr 2
        ext a
        simp [havg a]
    _ = 1 - 1 / q := by
        have hq_pos : (0 : ℝ) < q := by
          exact_mod_cast Nat.pos_of_neZero q
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        rw [show ∑ a : LongCodeValue q, (1 / q : ℝ) ^ 2 =
            (Fintype.card (LongCodeValue q) : ℝ) * (1 / q : ℝ) ^ 2 by
              simp [Finset.sum_const, nsmul_eq_mul]]
        rw [ZMod.card]
        have hmul : (q : ℝ) * (1 / q : ℝ) ^ 2 = 1 / q := by
          field_simp [hq_ne]
        rw [hmul]

end

end
end UniqueGames
