import UniqueGames.ConstantRegime.LongCode.LinearFormStability

/-! Exact acceptance of linear forms for the prime-alphabet long-code noise kernel. -/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open Boolean

noncomputable section

/-- The probability that a noisy sample preserves an (r)-coordinate linear
form, computed separately for each starting word. -/
theorem sum_longCodeKernel_mul_linearFormIndicator_eq
    {q R r : ℕ} [NeZero q] [Fact q.Prime]
    (ρ : ℝ) {coord : Fin r → Fin R} (hcoord : Function.Injective coord)
    {coeff : Fin r → LongCodeValue q} (hcoeff : ∀ s, coeff s ≠ 0)
    (x : LongCodePoint q R) :
    ∑ y : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ x y *
      (if longCodeLinearForm (q := q) coord coeff x =
          longCodeLinearForm (q := q) coord coeff y then 1 else 0) =
      (1 + ((q : ℝ) - 1) * ρ ^ r) / q := by
  classical
  let χ (t : LongCodeValue q) := longCodeLinearFormChar (q := q) coord coeff t
  let K (y : LongCodePoint q R) : ℂ := longCodeKernel (q := q) (R := R) ρ x y
  have hq : q ≠ 0 := NeZero.ne q
  have hterms (t : LongCodeValue q) :
      χ t x * longCodeNoiseC (q := q) (R := R) ρ (χ (-t)) x =
        if t = 0 then 1 else (ρ : ℂ) ^ r := by
    by_cases ht : t = 0
    · subst t
      simp only [neg_zero, eq_self, ite_true]
      have hχ : χ 0 = fun _ => 1 := by
        exact longCodeLinearFormChar_zero coord coeff
      rw [hχ]
      simp only [one_mul, longCodeNoiseC, mul_one]
      exact_mod_cast (sum_longCodeKernel_eq_one (q := q) (R := R) ρ x)
    · rw [ite_eq_right ht]
      have hn := longCodeNoiseC_linearFormChar_eq (q := q) (R := R) ρ hcoord hcoeff
        (t := -t) (neg_ne_zero.mpr ht) x
      change longCodeNoiseC (q := q) (R := R) ρ (χ (-t)) x =
        (ρ : ℂ) ^ r * χ (-t) x at hn
      rw [hn]
      calc
        χ t x * ((ρ : ℂ) ^ r * χ (-t) x) =
            (ρ : ℂ) ^ r * (χ t x * χ (-t) x) := by ring
        _ = (ρ : ℂ) ^ r := by
          rw [longCodeLinearFormChar_mul_neg coord coeff, mul_one]
  apply Complex.ofReal_injective
  calc
    _ = ∑ y : LongCodePoint q R, K y *
        (((q : ℂ)⁻¹) * ∑ t : LongCodeValue q, χ t x * χ (-t) y) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero]
      exact congrArg (K y * ·) (longCodeEqIndicator_eq_charAverage _ _)
    _ = (q : ℂ)⁻¹ * ∑ t : LongCodeValue q,
        χ t x * longCodeNoiseC (q := q) (R := R) ρ (χ (-t)) x := by
      calc
        _ = (q : ℂ)⁻¹ * ∑ y : LongCodePoint q R,
              ∑ t : LongCodeValue q, K y * (χ t x * χ (-t) y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          apply congrArg ((q : ℂ)⁻¹ * ·)
          apply Finset.sum_congr rfl
          intro t _
          change _ = χ t x * ∑ y : LongCodePoint q R, K y * χ (-t) y
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = _ := by
      simp_rw [hterms]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : LongCodeValue q))]
      simp only [eq_self, ite_true]
      have hsum : (∑ t ∈ (Finset.univ.erase (0 : LongCodeValue q)),
          if t = 0 then (1 : ℂ) else (ρ : ℂ) ^ r) =
          ((q : ℂ) - 1) * (ρ : ℂ) ^ r := by
        rw [Finset.sum_congr rfl (fun t ht => ite_eq_right (Finset.ne_of_mem_erase ht))]
        have hcard : (Finset.univ.erase (0 : LongCodeValue q)).card = q - 1 := by
          simp [ZMod.card]
        simp [hcard, Nat.cast_sub (show 1 ≤ q by omega)]
      rw [hsum]
      push_cast
      rw [div_eq_mul_inv]
      ring

theorem longCodeAcceptance_linearForm_eq
    {q R r : ℕ} [NeZero q] [Fact q.Prime]
    (ρ : ℝ)
    {coord : Fin r → Fin R} (hcoord : Function.Injective coord)
    {coeff : Fin r → LongCodeValue q}
    (hcoeff : ∀ s : Fin r, coeff s ≠ 0) :
    longCodeAcceptance (q := q) (R := R) ρ (longCodeLinearForm (q := q) coord coeff)
      =
    (1 + ((q : ℝ) - 1) * ρ ^ r) / q := by
  unfold longCodeAcceptance Probability.avg
  refine (div_eq_iff ?_).2 ?_
  · positivity
  calc
    ∑ x : LongCodePoint q R,
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) ρ x y *
          (if longCodeLinearForm (q := q) coord coeff x =
              longCodeLinearForm (q := q) coord coeff y then 1 else 0)
      =
    ∑ x : LongCodePoint q R, ((1 + ((q : ℝ) - 1) * ρ ^ r) / q) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          exact sum_longCodeKernel_mul_linearFormIndicator_eq
            (q := q) (R := R) (r := r) ρ hcoord hcoeff x
    _ = (Fintype.card (LongCodePoint q R) : ℝ) * ((1 + ((q : ℝ) - 1) * ρ ^ r) / q) := by
          simp
    _ = ((1 + ((q : ℝ) - 1) * ρ ^ r) / q) * (Fintype.card (LongCodePoint q R) : ℝ) := by
          ring

theorem longCodeAcceptance_foldedLinearForm_eq
    {q R r : ℕ} [NeZero q] [Fact q.Prime]
    (ρ : ℝ)
    {coord : Fin r → Fin R} (hcoord : Function.Injective coord)
    {coeff : Fin r → LongCodeValue q}
    (hcoeff : ∀ s : Fin r, coeff s ≠ 0)
    (hsum : ∑ s : Fin r, coeff s = 1) :
    LongCodeFolded (q := q) (R := R) (longCodeLinearForm (q := q) coord coeff)
      ∧
    longCodeAcceptance (q := q) (R := R) ρ (longCodeLinearForm (q := q) coord coeff)
      =
    (1 + ((q : ℝ) - 1) * ρ ^ r) / q := by
  constructor
  · exact longCodeLinearForm_folded (q := q) (R := R) (r := r) coord coeff hsum
  · exact longCodeAcceptance_linearForm_eq (q := q) (R := R) (r := r) ρ hcoord hcoeff

end

end UniqueGames.ConstantRegime
