import Slice.SymmetricGroup.Gram.Prefix.Partition
import Slice.SymmetricGroup.Gram.CubicMeans

/-!
# Conditional means of normalized layers

The mean of the representation of a fixed-head part over `S_{n-s}` is the average of its
coefficients over all tails; normalization of `a` on the source and the target side then moves
every tail coordinate onto the prefix, with signs that cancel in pairs
(`normalized_prefixPart_mean`). Summing over head sizes gives the conditional mean
`E[f(π) | π(R) = V]` of a normalized layer of degree `d` as a sum, over `h ≤ d`, of raw
coefficients of `a` supported on the prefix: a matched head `R ∘ I, V ∘ I` of size `h` and
arbitrary prefix values on the other `d - h` coordinates (`normalized_prefix_mean_eq_parts`).
-/

noncomputable section

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators

/-- For normalized `a` of degree `h + k` and `k ≤ n - s`, the mean of
`coefficientRepresentation (coefficientPrefixPart a R V)` over `S_{n-s}` equals
`C(h+k, h) / (n-s)^{(k)}` times the sum over `I : Fin h → Fin s` and `S, T : Fin k → Fin s` of
`raw a (R ∘ I ++ R ∘ S, V ∘ I ++ V ∘ T)`. -/
theorem normalized_prefixPart_mean {h k s n : ℕ} (hn : k ≤ n-s)
    (a : CoefficientArray (h+k) n) (ha : IsNormalizedArray (h+k) a)
    (R V : OrderedTuple s n) :
    (∑ π : Equiv.Perm (Fin (n-s)),
      coefficientRepresentation (coefficientPrefixPart (h := h) (k := k) a R V) π) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) =
      ((h+k).choose h : ℝ)/((n-s).descFactorial k : ℝ)*
        ∑ I : Fin h → Fin s, ∑ S : Fin k → Fin s, ∑ T : Fin k → Fin s,
          rawCoefficient a (Fin.append (fun r => R.val (I r)) (fun r => R.val (S r)))
            (Fin.append (fun r => V.val (I r)) (fun r => V.val (T r))) := by
  classical
  rw [coefficientRepresentation_mean_eq_sum_div_descFactorial hn]
  have hraw := raw_coefficient_pair_sum (coefficientPrefixPart (h := h) (k := k) a R V)
    (fun _ _ => (1 : ℝ))
  simp only [mul_one] at hraw
  rw [hraw]
  simp_rw [rawCoefficient_coefficientPrefixPart]
  simp only [← mul_sum]
  rw [div_mul_eq_mul_div]
  apply congrArg (fun x : ℝ => ((h+k).choose h : ℝ)*x/((n-s).descFactorial k : ℝ))
  conv_lhs =>
    arg 2
    ext S
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro I hI
  exact normalized_tail_sum_complements a ha
    (fun r => R.val (I r)) (fun r => V.val (I r)) R V

/-- For normalized `a` of degree `d ≤ n - s`, the conditional mean of `coefficientRepresentation a`
over the permutations extending `R ↦ V` equals the sum over `h ≤ d` of
`C(d, h) / (n-s)^{(d-h)}` times the sum of `raw a (R ∘ I ++ R ∘ P, V ∘ I ++ V ∘ Q)` over
`I : Fin h → Fin s` and `P, Q : Fin (d-h) → Fin s`. -/
theorem normalized_prefix_mean_eq_parts {d s n : ℕ} (hn : d ≤ n-s)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) (R V : OrderedTuple s n) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) =
      ∑ h : Fin (d+1),
        let hd : h.val+(d-h.val)=d := Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)
        let a0 : CoefficientArray (h.val+(d-h.val)) n :=
          fun S T => a (orderedTupleCast hd S) (orderedTupleCast hd T)
        ((d.choose h.val : ℝ)/((n-s).descFactorial (d-h.val) : ℝ))*
          ∑ I : Fin h.val → Fin s, ∑ P : Fin (d-h.val) → Fin s, ∑ Q : Fin (d-h.val) → Fin s,
            rawCoefficient a0 (Fin.append (fun i => R.val (I i)) (fun i => R.val (P i)))
              (Fin.append (fun i => V.val (I i)) (fun i => V.val (Q i))) := by
  classical
  have hcast {p q : ℕ} (h : p=q) (b : CoefficientArray q n) (hb : IsNormalizedArray q b) :
      IsNormalizedArray p (fun S T => b (orderedTupleCast h S) (orderedTupleCast h T)) := by
    cases h
    exact hb
  simp_rw [coefficientRepresentation_prefix_parts a (isCoordinateSymmetric_of_isNormalizedArray a ha) R V]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro h hh
  have hd : h.val+(d-h.val)=d := Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)
  have hm := normalized_prefixPart_mean (h := h.val) (k := d-h.val) (by omega : d-h.val ≤ n-s)
    (fun S T => a (orderedTupleCast hd S) (orderedTupleCast hd T)) (hcast hd a ha) R V
  conv_rhs at hm =>
    arg 1
    arg 1
    rw [hd]
  exact hm

end Slice.SymmetricGroup
