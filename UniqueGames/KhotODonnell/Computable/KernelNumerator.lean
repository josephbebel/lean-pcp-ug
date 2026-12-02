import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.BigOperators.Intervals

namespace UniqueGames.KhotODonnell.RamMult

/-- `3 · qd`, the shared denominator of the two mixture coefficients. -/
def koDDn (qd : ℕ) : ℕ := qd + qd + qd

/-- `qd - 2·qn`, the numerator of `koPQ q`. -/
def koPn (qn qd : ℕ) : ℕ := qd - (qn + qn)

/-- `2·qd + 2·qn`, the numerator of `1 - koPQ q`. -/
def koMn (qn qd : ℕ) : ℕ := qd + qd + (qn + qn)

/-- The coefficient of the `d = 0` indicator in the kernel numerator. -/
def koC1 (qn qd R : ℕ) : ℕ := koPn qn qd * (8 ^ R * koDDn qd)

/-- The coefficient of `3 ^ d` in the kernel numerator. -/
def koC2 (qn qd R : ℕ) : ℕ := koMn qn qd * (2 ^ R * koDDn qd)

/-- **The kernel numerator at Hamming distance `d`.** -/
def koNumOf (qn qd R d : ℕ) : ℕ :=
  (if d = 0 then koC1 qn qd R else 0) + 3 ^ d * koC2 qn qd R

/-- **The kernel denominator**, independent of the cube points. -/
def koDenOf (qd R : ℕ) : ℕ := (2 ^ R * koDDn qd) * (8 ^ R * koDDn qd)

lemma koDenOf_pos {qd R : ℕ} (h : 1 ≤ qd) : 0 < koDenOf qd R := by
  have hDD : 0 < koDDn qd := by simp only [koDDn]; omega
  exact Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) R) hDD)
    (Nat.mul_pos (pow_pos (by norm_num) R) hDD)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The integer kernel numerator at a computed dimension and Hamming distance. -/
theorem koNumOf_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R d : A → ℕ} (qn qd : ℕ) (hR : ComputableInPolyTime R input encUnary)
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun a => koNumOf qn qd (R a) (d a)) input encNat := by
  have hden8 := binary_mul.comp ((binary_pow' (const 8) hR).prod (const (koDDn qd)))
  have hden2 := binary_mul.comp ((binary_two_pow.comp hR).prod (const (koDDn qd)))
  have hfirst := binary_mul.comp ((const (koPn qn qd)).prod hden8)
  have hsecond := binary_mul.comp ((const (koMn qn qd)).prod hden2)
  have hzero := unary_beq' hd (const 0)
  have hterm := binary_mul.comp ((binary_pow' (const 3) hd).prod hsecond)
  refine (binary_add' (hzero.ite' hfirst (const 0)) hterm).of_enc_eq ?_
  intro a
  by_cases h : d a = 0 <;> simp [koNumOf, koC1, koC2, h]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The shared denominator is computed once for each cube dimension. -/
theorem koDenOf_computableInPolyTime (qd : ℕ) :
    ComputableInPolyTime (koDenOf qd) encUnary encNat :=
  binary_mul.comp
    ((binary_mul.comp (binary_two_pow.prod (const (koDDn qd)))).prod
      (binary_mul.comp ((binary_pow' (const 8) id').prod (const (koDDn qd)))))

open scoped BigOperators

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Sum a unary-bounded range of binary terms without converting the terms to unary. -/
theorem binarySumRange_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {n : A → ℕ} {f : A → ℕ → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hf : ComputableInPolyTime (fun p : A × ℕ => f p.1 p.2)
      (encPair input encUnary) encNat) :
    ComputableInPolyTime (fun a => ∑ i ∈ Finset.range (n a), f a i) input encNat := by
  refine (binary_sum.comp (mapWithInput (range.comp hn) hf)).of_enc_eq ?_
  intro a
  apply congrArg encNat
  change (∑ i ∈ Finset.range (n a), f a i) = ((List.range (n a)).map (f a)).sum
  generalize n a = count
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

/-- Round an off-diagonal edge after subtracting the diagonal mass from the normalizer. -/
def roundedMultiplicity (edge diagonal total L : ℕ) : ℕ :=
  (edge * 2 ^ L) / (total - diagonal)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem roundedMultiplicity_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {edge diagonal total L : A → ℕ}
    (he : ComputableInPolyTime edge input encNat)
    (hd : ComputableInPolyTime diagonal input encNat)
    (ht : ComputableInPolyTime total input encNat)
    (hL : ComputableInPolyTime L input encUnary) :
    ComputableInPolyTime (fun a => roundedMultiplicity (edge a) (diagonal a) (total a) (L a))
      input encNat :=
  binary_div' (binary_mul.comp (he.prod (binary_two_pow.comp hL))) (binary_sub' ht hd)

end UniqueGames.KhotODonnell.RamMult
