import Slice.SymmetricGroup.Gram.Prefix.Lower
import Slice.SymmetricGroup.Gram.OuterBand
import Slice.SymmetricGroup.Gram.Quartic.LinearPairing
import ForMathlib.Data.Nat.DescFactorialBound

/-!
# Lower and top layers of the avoiding representation

Let `a` be a normalized coefficient array of degree `k + 1` on `n` points and
`A = coefficientAvoidance a R V` its coefficients avoiding a prefix pair of size `s`. This file
specializes the codimension-`r` bounds `coefficientAvoidance_pairing_sq_le` and
`coefficientAvoidance_layer_le` to `r = 1`: the pairing of `coefficientRepresentation A` with a
normalized degree-`k` array is small, and the degree-`k` layer of a layered normalized
representation of `coefficientRepresentation A` has second moment `O_k(s² / (n - s))` times that
of `coefficientRepresentation a`. It also shows that the top layer, of degree `k + 1`, has second
moment at most `2^(s+1)` times that of `coefficientRepresentation a`.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- The case `r = 1` of `coefficientAvoidance_pairing_sq_le`: the squared normalized pairing of
`coefficientRepresentation (coefficientAvoidance a R V)` with a normalized degree-`k` array `b` is
at most `2^(2k) (k+1)^(4k+2) s² / ((n-s)^{(k+1)})²` times `‖a‖² ‖b‖²` (sums of squared
coefficients). -/
theorem coefficientAvoidance_lower_pairing_sq_le {s k n : ℕ}
    (hn : 2*k+1 ≤ n-s) (a : CoefficientArray (k+1) n) (ha : IsNormalizedArray (k+1) a)
    (R V : OrderedTuple s n) (b : CoefficientArray k (n-s)) (hb : IsNormalizedArray k b) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientAvoidance a R V) π*
      coefficientRepresentation b π)/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (((2 : ℝ)^(2*k)*(k+1 : ℝ)^(4*k+2)*(s : ℝ)^2)/((n-s).descFactorial (k+1) : ℝ)^2)*
        (∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2)*
          ∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s), b P Q^2 := by
  simpa only [Nat.cast_one,show 2*1=2 by decide] using
    coefficientAvoidance_pairing_sq_le (r := 1) (by decide) hn a ha R V b hb

/-- The case `r = 1` of `coefficientAvoidance_layer_le`: the degree-`k` layer of a layered
normalized representation `b` of the avoiding function has second moment at most
`2^(5k+3) (k+1)^(4k+2) s² / (n - s)` times `E[(coefficientRepresentation a)²]`. -/
theorem coefficientAvoidance_lower_layer_le {s k n : ℕ}
    (hn : 2*(k+1) ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedArray (k+1) a) (R V : OrderedTuple s n)
    (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation (k+1) (coefficientRepresentation (coefficientAvoidance a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b k) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        (((2 : ℝ)^(5*k+3)*(k+1 : ℝ)^(4*k+2)*(s : ℝ)^2)/((n-s : ℕ) : ℝ))*
          ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  have hh := coefficientAvoidance_layer_le (r := 1) (by decide) hn hbalance a ha R V b hrep
  simpa only [show 2*k+3*(k+1)=5*k+3 by omega,pow_one,Nat.cast_one,show 2*1=2 by decide] using hh

/-- The degree-`(k+1)` layer of a layered normalized representation `b` of the avoiding function
has second moment at most `2^(s+1) E[(coefficientRepresentation a)²]`, when `4(k+1) ≤ n - s`.
This is the bound `exists_prefix_restriction_top_le` proves for the top component it builds. -/
theorem coefficientAvoidance_top_layer_le {s k n : ℕ} (hn : 4*(k+1) ≤ n-s)
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedArray (k+1) a) (R V : OrderedTuple s n)
    (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation (k+1) (coefficientRepresentation (coefficientAvoidance a R V)) b) :
    (∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b (k+1)) ρ^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        2^(s+1)*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let A := coefficientAvoidance a R V
  let B : ℝ := ∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b (k+1)) ρ^2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hdual : (∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation A ρ*
      coefficientRepresentation (b (k+1)) ρ)=B :=
    layered_representation_pairing_layer_eq le_rfl _ b hrep
  have hpair := normalized_bilinear_moment_sq_le hn A (b (k+1))
    (isCoordinateSymmetric_coefficientAvoidance a ha.coordinateSymmetric R V) (hrep.1 (k+1))
  rw [hdual] at hpair
  have hbudget : B ≤ 2*(Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-s-(k+1)) : ℝ)*
      ∑ S : OrderedTuple (k+1) (n-s), ∑ T : OrderedTuple (k+1) (n-s), A S T^2 := by
    by_cases hz : B=0
    · rw [hz]
      positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hB (Ne.symm hz))).mp
      convert hpair using 1 <;> dsimp only [B] <;> ring

  let E : ℝ := ∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2
  let M : ℝ := ∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2
  let D : ℝ := ((n-(k+1)).descFactorial s : ℝ)
  have hraw : B ≤ 2*(Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-s-(k+1)) : ℝ)*M :=
    hbudget.trans (mul_le_mul_of_nonneg_left (coefficientAvoidance_mass_le a R V) (by positivity))
  have hdiag : (Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-(k+1)) : ℝ)*M ≤ E :=
    coefficient_gram_lower_bound a ha
  have hdim : n-(k+1)-s = n-s-(k+1) := by omega
  have hfac : (Nat.factorial (n-s-(k+1)) : ℝ)*D = Nat.factorial (n-(k+1)) := by
    dsimp only [D]
    have h := Nat.factorial_mul_descFactorial (by omega : s ≤ n-(k+1))
    rw [hdim] at h
    exact_mod_cast h
  have hDB : D*B ≤ 2*E := by
    calc
      _ ≤ D*(2*(Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-s-(k+1)) : ℝ)*M) :=
        mul_le_mul_of_nonneg_left hraw (by dsimp [D]; positivity)
      _ = 2*((Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-(k+1)) : ℝ)*M) := by
        rw [← hfac]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiag (by norm_num)
  have hratio : (n.descFactorial s : ℝ) ≤ (2 : ℝ)^s*D := by
    dsimp only [D]
    exact_mod_cast descFactorial_shift_le (by omega : 2*(k+1)+s ≤ n)
  have hscaled : (n.descFactorial s : ℝ)*B ≤ (2 : ℝ)^(s+1)*E := by
    calc
      _ ≤ ((2 : ℝ)^s*D)*B := mul_le_mul_of_nonneg_right hratio hB
      _ = (2 : ℝ)^s*(D*B) := by ring
      _ ≤ (2 : ℝ)^s*(2*E) := mul_le_mul_of_nonneg_left hDB (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hN : (Nat.factorial (n-s) : ℝ)*(n.descFactorial s : ℝ) = Nat.factorial n := by
    exact_mod_cast Nat.factorial_mul_descFactorial (by omega : s ≤ n)
  change B/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
    2^(s+1)*(E/(Fintype.card (Equiv.Perm (Fin n)) : ℝ))
  simp only [Fintype.card_perm,Fintype.card_fin]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← hN]
  convert mul_le_mul_of_nonneg_right hscaled
    (by positivity : (0 : ℝ) ≤ Nat.factorial (n-s)) using 1
  ring

end Slice.SymmetricGroup
