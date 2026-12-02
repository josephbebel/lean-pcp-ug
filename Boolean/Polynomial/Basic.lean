import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Multilinear polynomials

The structure `MultilinearPoly n` of real multilinear polynomials in `n` variables (coefficients
indexed by subsets of `Fin n`), their evaluation, degree, and basic constructors, the
coefficientwise `ℝ`-module structure, and the linearity of evaluation.
-/

namespace Boolean
/-- A real multilinear polynomial in `n` variables, given by its coefficients `c_S` for
`S ⊆ [n]`; it represents `P(x) = Σ_S c_S · ∏_{i∈S} xᵢ`, a function that is affine in each
coordinate when the others are fixed. -/
structure MultilinearPoly (n : ℕ) where
  /-- The coefficient `c_S` of the monomial `∏_{i∈S} xᵢ`. -/
  coeff : Finset (Fin n) → ℝ

namespace MultilinearPoly

/-- Evaluate a multilinear polynomial at a point. -/
noncomputable def eval {n : ℕ} (p : MultilinearPoly n) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, x i

open scoped BigOperators

lemma measurable_eval {n : ℕ} (p : MultilinearPoly n) : Measurable fun x : Fin n → ℝ => p.eval x := by
  classical
  -- Expand `eval` into a finite sum of finite products of coordinate projections.
  -- Each coordinate projection `fun x => x i` is measurable on the product space.
  unfold MultilinearPoly.eval
  simpa using
    (Finset.measurable_sum (s := (Finset.univ : Finset (Finset (Fin n))))
      (f := fun S : Finset (Fin n) =>
        fun x : Fin n → ℝ => p.coeff S * ∏ i ∈ S, x i) (by
          intro S hS
          have hprod : Measurable (fun x : Fin n → ℝ => ∏ i ∈ S, x i) := by
            refine Finset.measurable_prod (s := S) (f := fun i : Fin n => fun x : Fin n → ℝ => x i) ?_
            intro i hi
            simpa using (measurable_pi_apply i)
          change Measurable ((fun _ : Fin n → ℝ => p.coeff S) *
            fun x => ∏ i ∈ S, x i)
          exact measurable_const.mul hprod))

/-- The degree of a multilinear polynomial: the largest `|S|` with `c_S ≠ 0` (`0` for the zero
polynomial). -/
noncomputable def degree {n : ℕ} (p : MultilinearPoly n) : ℕ :=
  Finset.sup Finset.univ (fun S => if p.coeff S ≠ 0 then S.card else 0)

/-- `p` has degree at most `d`: every coefficient `c_S` with `|S| > d` vanishes. -/
def hasDegreeAtMost {n : ℕ} (p : MultilinearPoly n) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → p.coeff S = 0

/-- The constant term of a multilinear polynomial. -/
def constantTerm {n : ℕ} (p : MultilinearPoly n) : ℝ := p.coeff ∅

/-- Zero polynomial. -/
protected def zero (n : ℕ) : MultilinearPoly n := ⟨fun _ => 0⟩

/-- Constant polynomial. -/
def const (n : ℕ) (c : ℝ) : MultilinearPoly n := ⟨fun S => if S = ∅ then c else 0⟩

/-- The coordinate polynomial `xᵢ`. -/
def coord (n : ℕ) (i : Fin n) : MultilinearPoly n :=
  ⟨fun S => if S = {i} then 1 else 0⟩

end MultilinearPoly

/-- Pointwise addition of multilinear polynomials (by coefficients). -/
instance {n : ℕ} : Add (MultilinearPoly n) :=
  ⟨fun p q => ⟨fun S => p.coeff S + q.coeff S⟩⟩

/-- Pointwise negation of multilinear polynomials (by coefficients). -/
instance {n : ℕ} : Neg (MultilinearPoly n) :=
  ⟨fun p => ⟨fun S => -p.coeff S⟩⟩

instance {n : ℕ} : Sub (MultilinearPoly n) :=
  ⟨fun p q => ⟨fun S => p.coeff S - q.coeff S⟩⟩

instance {n : ℕ} : Zero (MultilinearPoly n) :=
  ⟨MultilinearPoly.zero n⟩

instance {n : ℕ} : SMul ℝ (MultilinearPoly n) :=
  ⟨fun a p => ⟨fun S => a * p.coeff S⟩⟩

@[simp] lemma coeff_add {n : ℕ} (p q : MultilinearPoly n) (S : Finset (Fin n)) :
    (p + q).coeff S = p.coeff S + q.coeff S := rfl

@[simp] lemma coeff_sub {n : ℕ} (p q : MultilinearPoly n) (S : Finset (Fin n)) :
    (p - q).coeff S = p.coeff S - q.coeff S := rfl

@[simp] lemma coeff_neg {n : ℕ} (p : MultilinearPoly n) (S : Finset (Fin n)) :
    (-p).coeff S = -p.coeff S := rfl

@[simp] lemma coeff_zero {n : ℕ} (S : Finset (Fin n)) :
    (0 : MultilinearPoly n).coeff S = 0 := by rfl

@[simp] lemma coeff_smul {n : ℕ} (a : ℝ) (p : MultilinearPoly n) (S : Finset (Fin n)) :
    (a • p).coeff S = a * p.coeff S := rfl

@[ext] lemma ext {n : ℕ} {p q : MultilinearPoly n} (h : ∀ S, p.coeff S = q.coeff S) : p = q := by
  cases p; cases q; congr; funext S; exact h S

instance {n : ℕ} : AddCommGroup (MultilinearPoly n) where
  add := (· + ·)
  add_assoc p q r := ext fun S => by simp [add_assoc]
  zero := 0
  zero_add p := ext fun S => by simp
  add_zero p := ext fun S => by simp
  neg := Neg.neg
  neg_add_cancel p := ext fun S => by simp
  add_comm p q := ext fun S => by simp [add_comm]
  nsmul := fun m p => ⟨fun S => m * p.coeff S⟩
  nsmul_zero p := ext fun S => by
    change ((0 : ℕ) : ℝ) * p.coeff S = 0
    simp
  nsmul_succ m p := ext fun S => by
    change (((m + 1 : ℕ) : ℝ) * p.coeff S) = (m : ℝ) * p.coeff S + p.coeff S
    norm_num
    ring
  zsmul := fun m p => ⟨fun S => m * p.coeff S⟩
  zsmul_zero' p := ext fun S => by
    change ((0 : ℤ) : ℝ) * p.coeff S = 0
    simp
  zsmul_succ' m p := ext fun S => by
    change (((m.succ : ℤ) : ℝ) * p.coeff S) = (m : ℝ) * p.coeff S + p.coeff S
    norm_num
    ring
  zsmul_neg' m p := ext fun S => by
    change ((Int.negSucc m : ℤ) : ℝ) * p.coeff S =
      -(((m.succ : ℤ) : ℝ) * p.coeff S)
    norm_num
    ring

instance {n : ℕ} : Module ℝ (MultilinearPoly n) where
  smul := (· • ·)
  one_smul p := ext fun S => by simp
  mul_smul a b p := ext fun S => by simp [mul_assoc]
  smul_add a p q := ext fun S => by simp [mul_add]
  smul_zero a := ext fun S => by simp
  add_smul a b p := ext fun S => by simp [add_mul]
  zero_smul p := ext fun S => by simp

@[simp] lemma eval_add {n : ℕ} (p q : MultilinearPoly n) (x : Fin n → ℝ) :
    (p + q).eval x = p.eval x + q.eval x := by
  classical
  unfold MultilinearPoly.eval
  simp [Finset.sum_add_distrib, add_mul]

@[simp] lemma eval_sub {n : ℕ} (p q : MultilinearPoly n) (x : Fin n → ℝ) :
    (p - q).eval x = p.eval x - q.eval x := by
  classical
  unfold MultilinearPoly.eval
  simp [Finset.sum_sub_distrib, sub_mul]

@[simp] lemma eval_smul {n : ℕ} (a : ℝ) (p : MultilinearPoly n) (x : Fin n → ℝ) :
    (a • p).eval x = a * p.eval x := by
  classical
  unfold MultilinearPoly.eval
  simp [Finset.mul_sum, mul_left_comm, mul_comm]
end Boolean
