import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Induction

/-!
# Horner evaluation of most-significant-first digits

Bounded digits admit fixed-width extraction, including leading zeros.
-/

namespace ForMathlib

/-- Evaluate the base-`b` digits `l` by Horner's rule, most significant digit first. -/
def horner (b : ℕ) (l : List ℕ) : ℕ := l.foldl (fun a d => a * b + d) 0

theorem horner_append (b : ℕ) (l : List ℕ) (d : ℕ) :
    horner b (l ++ [d]) = horner b l * b + d := by
  simp [horner, List.foldl_append]

/-- Digit extraction from a Horner number. -/
theorem horner_digit {b : ℕ} : ∀ {n : ℕ} (d : Fin n → ℕ), (∀ i, d i < b) →
    ∀ i : Fin n, horner b (List.ofFn d) / b ^ (n - 1 - i.val) % b = d i := by
  intro n
  induction n with
  | zero => intro d _ i; exact i.elim0
  | succ n ih =>
    intro d hd i
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    rw [List.ofFn_succ_last, horner_append]
    set H := horner b (List.ofFn fun j : Fin n => d j.castSucc)
    have hx := hd (Fin.last n)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
      rw [Nat.mul_comm, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hx
    · have hj := j.isLt
      simp only [Fin.val_castSucc]
      have he : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by omega
      rw [he, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (H * b + d (Fin.last n)) / b = H := by
        rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hx, Nat.add_zero]
      rw [hdiv]
      exact ih (fun k => d k.castSucc) (fun k => hd _) j

theorem horner_inj {b n : ℕ} {d d' : Fin n → ℕ} (hd : ∀ i, d i < b) (hd' : ∀ i, d' i < b)
    (h : horner b (List.ofFn d) = horner b (List.ofFn d')) : d = d' := by
  funext i
  rw [← horner_digit d hd i, ← horner_digit d' hd' i, h]

/-- Horner evaluation agrees with mathlib's least-significant-first representation. -/
theorem horner_eq_ofDigits_reverse (b : ℕ) (ds : List ℕ) :
    horner b ds = Nat.ofDigits b ds.reverse := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds d ih =>
    rw [horner_append, ih, List.reverse_append, List.reverse_singleton, List.singleton_append,
      Nat.ofDigits_cons, Nat.add_comm, Nat.mul_comm]

/-- A valid word of width `n` evaluates to a number strictly below `b ^ n`. -/
theorem horner_lt_pow {b n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, d i < b) :
    horner b (List.ofFn d) < b ^ n := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [List.ofFn_succ_last, horner_append, pow_succ]
    let H := horner b (List.ofFn fun j : Fin n => d j.castSucc)
    calc
      H * b + d (Fin.last n) < H * b + b := Nat.add_lt_add_left (hd _) _
      _ = (H + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ b ^ n * b := Nat.mul_le_mul_right b
        (Nat.succ_le_of_lt (ih (fun j => d j.castSucc) (fun j => hd _)))

end ForMathlib
