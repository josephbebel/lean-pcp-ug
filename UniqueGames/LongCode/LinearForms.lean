import UniqueGames.LongCode.Soundness.Abstract

/-!
# Folded linear forms on the long-code cube

Folded linear forms on the `q`-ary long-code cube.

This file defines the linear forms `x ↦ ∑ coeff s · x (coord s)`, proves that they are folded
when the coefficients sum to `1`, and computes the acceptance probability of the
single-coordinate form.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- A `q`-ary linear form depending on a finite list of coordinates. -/
def longCodeLinearForm
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q) : LongCodeFunc q R :=
  fun x => ∑ s : Fin r, coeff s * x (coord s)

/-- A linear form whose coefficients sum to `1` is folded: adding a constant `c` to every
coordinate adds `c` to its value. -/
theorem longCodeLinearForm_folded
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q)
    (hsum : ∑ s : Fin r, coeff s = 1) :
    LongCodeFolded (longCodeLinearForm (q := q) coord coeff) := by
  intro x c
  unfold longCodeLinearForm longCodeConstPoint
  calc
    ∑ s : Fin r, coeff s * (x (coord s) + c)
      =
    ∑ s : Fin r, (coeff s * x (coord s) + coeff s * c) := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        rw [mul_add]
    _ = (∑ s : Fin r, coeff s * x (coord s)) + ∑ s : Fin r, coeff s * c := by
        rw [Finset.sum_add_distrib]
    _ = (∑ s : Fin r, coeff s * x (coord s)) + (∑ s : Fin r, coeff s) * c := by
        rw [← Finset.sum_mul]
    _ = (∑ s : Fin r, coeff s * x (coord s)) + c := by
        simp [hsum]

@[simp] theorem longCodeLinearForm_singleton
    {q R : ℕ} [NeZero q] (i : Fin R) (x : LongCodePoint q R) :
    longCodeLinearForm (q := q) (R := R) (r := 1) (fun _ => i) (fun _ => (1 : LongCodeValue q)) x
      =
    x i := by
  unfold longCodeLinearForm
  simp

@[simp] theorem longCodeLinearForm_singleton_eq_dictator
    {q R : ℕ} [NeZero q] (i : Fin R) :
    longCodeLinearForm (q := q) (R := R) (r := 1) (fun _ => i) (fun _ => (1 : LongCodeValue q))
      =
    longCodeDictator (q := q) (R := R) i := by
  funext x
  simp [longCodeDictator]

theorem longCodeLinearForm_singleton_folded
    {q R : ℕ} [NeZero q] (i : Fin R) :
    LongCodeFolded
      (longCodeLinearForm (q := q) (R := R) (r := 1) (fun _ => i) (fun _ => (1 : LongCodeValue q))) := by
  apply longCodeLinearForm_folded
  simp

/-- The single-coordinate form `x ↦ x i` (a dictator) passes the `ρ`-noise test with
probability `ρ + (1 - ρ) / q`. -/
theorem longCodeAcceptance_linearForm_singleton_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (i : Fin R) :
    longCodeAcceptance (q := q) (R := R) ρ
      (longCodeLinearForm (q := q) (R := R) (r := 1) (fun _ => i) (fun _ => (1 : LongCodeValue q)))
      =
    ρ + (1 - ρ) / q := by
  rw [longCodeLinearForm_singleton_eq_dictator]
  exact longCodeAcceptance_dictator_eq (q := q) (R := R) ρ i

end

end
end UniqueGames
