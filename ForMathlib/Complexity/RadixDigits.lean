import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Data.Nat.Digits.Defs

/-!
# Fixed-length radix decoding

Read a prescribed number of little-endian digits by repeated quotient and remainder.
The number of digits is fixed in each machine certificate.
-/

namespace ForMathlib

open Turing Turing.MultiTapeTM

/-- Read the lowest `k` radix digits, including zero digits up to the requested width.
At radix zero this uses Lean's total natural division and remainder. -/
def radixDigits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % base :: radixDigits base k (n / base)

theorem radixDigits_eq_ofFn (base k n : ℕ) :
    radixDigits base k n = List.ofFn fun i : Fin k => n / base ^ i.val % base := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [radixDigits, List.ofFn_succ, ih]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, List.cons.injEq, true_and]
    congr 1
    funext i
    simp only [Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm base]

@[simp]
theorem length_radixDigits (base k n : ℕ) : (radixDigits base k n).length = k := by
  simp [radixDigits_eq_ofFn]

/-- The decoded word represents the original number modulo the requested radix power. -/
theorem ofDigits_radixDigits (base k n : ℕ) :
    Nat.ofDigits base (radixDigits base k n) = n % base ^ k := by
  induction k generalizing n with
  | zero => simp [radixDigits, Nat.mod_one]
  | succ k ih =>
    rw [radixDigits, Nat.ofDigits_cons, ih, pow_succ', Nat.mod_mul]

/-- Decoding a valid radix word at its original width recovers the whole word,
including any high zero digits. -/
theorem radixDigits_ofDigits (base : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d < base) :
    radixDigits base ds.length (Nat.ofDigits base ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    unfold radixDigits
    simp only [List.length_cons, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add,
      ih (fun e he => h e (List.mem_cons_of_mem _ he))]

/-- A fixed number of radix digits can be computed in polynomial time in the binary input
length, with binary digits in the output list. -/
theorem computableInPolyTime_radixDigits (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => radixDigits p.1 k p.2)
      (encPair encNat encNat) (encList encNat) := by
  open ComputableInPolyTime in
  induction k with
  | zero => exact const []
  | succ k ih =>
    let base := fst encNat encNat
    let rank := snd encNat encNat
    exact (cons encNat).comp
      ((binary_mod' rank base).prod (ih.comp (base.prod (binary_div' rank base))))

/-- The binary-output radix decoder also has linear time and charged space in the numeric
sum of its two inputs. -/
theorem computableInO_radixDigits (k : ℕ) :
    ComputableInO (fun p : ℕ × ℕ => radixDigits p.1 k p.2)
      (encPair encNat encNat) (encList encNat)
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) :=
  (computableInPolyTime_radixDigits k).natPair_inO

/-- A fixed number of radix digits can be computed in logarithmic work space on unary inputs,
with unary digits in the output list. -/
theorem computableInLogSpace_radixDigits (k : ℕ) :
    ComputableInLogSpace (fun p : ℕ × ℕ => radixDigits p.1 k p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
  open ComputableInLogSpace in
  induction k with
  | zero => exact const []
  | succ k ih =>
    let base := fst encUnary encUnary
    let rank := snd encUnary encUnary
    exact listCons (unaryMod rank base) (ih.comp (pair base (unaryDiv rank base)))

end ForMathlib
