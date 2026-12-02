import PCP.BenSassonSudan.Recursive.Resources
import PCP.BGHSV05.FieldCircuit.Polynomial
import PCP.DinurReingold.NeighborHitter

/-!
# Resource bounds for the Ben-Sasson–Sudan seed

This file puts the seed count, variable count, query arity and acceptance-circuit size of the
Boolean constraint system obtained from Section 5 of Ben-Sasson–Sudan into the form
`n · t^a` or `t^a` with `t = log₂ n + 2`, as required by `benSassonSudan_main`. The field
size is bounded directly by `2^f ≤ n · t^24`, rather than by exponentiating the bound on the
bit width `f`, which would only give a polynomial bound.
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
noncomputable section

/-- If the field bit width satisfies `f ≤ 2 log₂(n+1) + 27` and
`2^f ≤ 524288 (n+1)(log₂(n+1) + 8)`, then with `t = log₂ n + 2`: `f + 1 ≤ t⁵` and
`2^f ≤ n · t²⁴`. -/
theorem _root_.PCP.BenSassonSudan.bss_field_resource_bounds {n f : ℕ} (hn : 1 ≤ n)
    (hf : f ≤ 2 * Nat.log 2 (n + 1) + 27)
    (hF : 2 ^ f ≤ 524288 * (n + 1) * (Nat.log 2 (n + 1) + 8)) :
    let t := Nat.log 2 n + 2
    f + 1 ≤ t ^ 5 ∧ 2 ^ f ≤ n * t ^ 24 := by
  intro t
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
    have h := Nat.log_mono_right (b := 2) (by omega : n + 1 ≤ n * 2)
    rw [Nat.log_mul_base (by decide) (by omega)] at h
    exact h
  have hw15 : f + 1 ≤ 15 * t := by dsimp [t]; omega
  have h16 : 16 ≤ t ^ 4 := by
    have h := Nat.pow_le_pow_left ht 4
    norm_num at h
    exact h
  have hw : f + 1 ≤ t ^ 5 := calc
    f + 1 ≤ 15 * t := hw15
    _ ≤ t ^ 4 * t := Nat.mul_le_mul_right t (by omega)
    _ = t ^ 5 := by ring
  have hbase : 524288 * (n + 1) * (Nat.log 2 (n + 1) + 8) ≤
      8388608 * n * t := calc
    _ ≤ 524288 * (2 * n) * (5 * t) := by
      gcongr
      · omega
      · dsimp [t]; omega
    _ = 5242880 * n * t := by ring
    _ ≤ 8388608 * n * t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul_right n (by decide))
  have hco : 8388608 ≤ t ^ 23 := by
    have h := Nat.pow_le_pow_left ht 23
    norm_num at h
    exact h
  have hfield : 2 ^ f ≤ n * t ^ 24 := calc
    _ ≤ 8388608 * n * t := hF.trans hbase
    _ ≤ t ^ 23 * n * t := by gcongr
    _ = n * t ^ 24 := by ring
  exact ⟨hw, hfield⟩

/-- Under the field bounds of `bss_field_resource_bounds` and
`e ≤ f + 6 (log₂(f+1) + 1) + 1`, with `t = log₂ n + 2`: `f + 1 ≤ t⁵`, `2^e ≤ n · t⁶⁴`, and
`(3 · 2^f + 2 · rsProofSizeBound f) · f ≤ n · t⁶⁴` (the seed count and the number of Boolean
proof variables). -/
theorem _root_.PCP.BenSassonSudan.bss_count_resource_bounds {n f e : ℕ} (hn : 1 ≤ n)
    (hf : f ≤ 2 * Nat.log 2 (n + 1) + 27)
    (hF : 2 ^ f ≤ 524288 * (n + 1) * (Nat.log 2 (n + 1) + 8))
    (he : e ≤ f + 6 * (Nat.log 2 (f + 1) + 1) + 1) :
    let t := Nat.log 2 n + 2
    f + 1 ≤ t ^ 5 ∧ 2 ^ e ≤ n * t ^ 64 ∧
      (3 * 2 ^ f + 2 * rsProofSizeBound f) * f ≤ n * t ^ 64 := by
  intro t
  have ht : 2 ≤ t := by dsimp [t]; omega
  obtain ⟨hw, hfield⟩ := bss_field_resource_bounds hn hf hF
  refine ⟨hw, ?_, ?_⟩
  · have hlogw := Nat.pow_log_le_self 2 (by omega : f + 1 ≠ 0)
    have h128 : 128 ≤ t ^ 7 := by
      have h := Nat.pow_le_pow_left ht 7
      norm_num at h
      exact h
    calc
      2 ^ e ≤ 2 ^ (f + 6 * (Nat.log 2 (f + 1) + 1) + 1) :=
        Nat.pow_le_pow_right (by decide) he
      _ = 128 * 2 ^ f * (2 ^ Nat.log 2 (f + 1)) ^ 6 := by
        rw [show f + 6 * (Nat.log 2 (f + 1) + 1) + 1 =
          f + (Nat.log 2 (f + 1) * 6 + 7) by omega]
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul]
        norm_num
        ring
      _ ≤ t ^ 7 * (n * t ^ 24) * (t ^ 5) ^ 6 := by
        exact Nat.mul_le_mul (Nat.mul_le_mul h128 hfield)
          (Nat.pow_le_pow_left (hlogw.trans hw) 6)
      _ = n * t ^ 61 := by ring
      _ ≤ n * t ^ 64 := Nat.mul_le_mul_left n
        (Nat.pow_le_pow_right (by omega) (by decide))
  · have hRS : rsProofSizeBound f ≤ 4096 * 2 ^ f * (f + 1) ^ 4 := by
      by_cases hsmall : f ≤ 6
      · rw [rsProofSizeBound_of_le_six f hsmall]
        exact Nat.zero_le _
      · apply (rsProofSizeBound_le_two_pow_mul_poly f (by omega)).trans
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : f - 6 ≤ f + 1) 4)
    have hw4 : 1 ≤ (f + 1) ^ 4 := one_le_pow₀ (by omega)
    have h16384 : 16384 ≤ t ^ 14 := by
      have h := Nat.pow_le_pow_left ht 14
      norm_num at h
      exact h
    calc
      (3 * 2 ^ f + 2 * rsProofSizeBound f) * f ≤
          (3 * 2 ^ f + 2 * (4096 * 2 ^ f * (f + 1) ^ 4)) * (f + 1) := by
        exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hRS) _)
          (Nat.le_succ f)
      _ = 2 ^ f * (3 + 8192 * (f + 1) ^ 4) * (f + 1) := by ring
      _ ≤ 2 ^ f * (16384 * (f + 1) ^ 4) * (f + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 16384 * 2 ^ f * (f + 1) ^ 5 := by ring
      _ ≤ t ^ 14 * (n * t ^ 24) * (t ^ 5) ^ 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul h16384 hfield) (Nat.pow_le_pow_left hw 5)
      _ = n * t ^ 63 := by ring
      _ ≤ n * t ^ 64 := Nat.mul_le_mul_left n
        (Nat.pow_le_pow_right (by omega) (by decide))

/-- There is an exponent `a > 0` such that, whenever `2 ≤ t`, `f + 1 ≤ t⁵` and `Q` is at most the
sample-count bound `130 · hitterDegBase · (1 + 281600 (f+1)¹⁰)^hitterDegExp + 11`, the predicate
size bound `Q f + 3 + 7 (Q (4162 f² + 130 f + 6) + 4f + 4¹⁰ · fieldPolynomialTermCostBound f 3 + 5)`
of the Boolean expansion is at most `t^a`. -/
theorem _root_.PCP.BenSassonSudan.bss_predicate_resource_bound :
    ∃ a : ℕ, 0 < a ∧ ∀ (t f Q : ℕ), 2 ≤ t → f + 1 ≤ t ^ 5 →
      (Q : ℝ) ≤ 130 * ((PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + 281600 * ((f : ℝ) + 1) ^ 10) ^ PCP.DinurReingold.hitterDegExp) + 11 →
      Q * f + 3 + 7 *
        (Q * (4162 * f ^ 2 + 130 * f + 6) + 4 * f +
          4 ^ 10 * PCP.BGHSV05.fieldPolynomialTermCostBound f 3 + 5) ≤ t ^ a := by
  let d := 10 * PCP.DinurReingold.hitterDegExp
  let K := 130 * PCP.DinurReingold.hitterDegBase * 281601 ^ PCP.DinurReingold.hitterDegExp + 11
  refine ⟨28 + (K + 1) + 5 * (d + 3), by omega, ?_⟩
  intro t f Q ht hwidth hQ
  let w := f + 1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hQn : Q ≤ 130 * (PCP.DinurReingold.hitterDegBase *
      (1 + 281600 * w ^ 10) ^ PCP.DinurReingold.hitterDegExp) + 11 := by
    dsimp [w]
    exact_mod_cast hQ
  have hwd : 1 ≤ w ^ d := one_le_pow₀ hw
  have hQw : Q ≤ K * w ^ d := calc
    _ ≤ 130 * (PCP.DinurReingold.hitterDegBase *
        (1 + 281600 * w ^ 10) ^ PCP.DinurReingold.hitterDegExp) + 11 := hQn
    _ ≤ 130 * (PCP.DinurReingold.hitterDegBase *
        (281601 * w ^ 10) ^ PCP.DinurReingold.hitterDegExp) + 11 := by
      have h10 : 1 ≤ w ^ 10 := one_le_pow₀ hw
      gcongr
      omega
    _ = 130 * PCP.DinurReingold.hitterDegBase * 281601 ^ PCP.DinurReingold.hitterDegExp *
        w ^ d + 11 := by
      dsimp [d]
      rw [Nat.mul_pow, ← Nat.pow_mul]
      ring
    _ ≤ K * w ^ d := by
      dsimp [K]
      rw [Nat.add_mul]
      omega
  have hQplus : Q + 1 ≤ (K + 1) * w ^ d := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hQw hwd
  have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ hw
  have hf1 : f ≤ w ^ 3 := calc
    f ≤ w := by dsimp [w]; omega
    _ = w ^ 1 := (Nat.pow_one _).symm
    _ ≤ w ^ 3 := Nat.pow_le_pow_right hw (by decide)
  have hf2 : f ^ 2 ≤ w ^ 3 := calc
    f ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left (by dsimp [w]; omega) 2
    _ ≤ w ^ 3 := Nat.pow_le_pow_right hw (by decide)
  have hf3 : f ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left (by dsimp [w]; omega) 3
  have hQf1 := Nat.mul_le_mul_left Q hf1
  have hQf2 := Nat.mul_le_mul_left Q hf2
  have hP : Q * f + 3 + 7 *
      (Q * (4162 * f ^ 2 + 130 * f + 6) + 4 * f +
        4 ^ 10 * PCP.BGHSV05.fieldPolynomialTermCostBound f 3 + 5) ≤
      268435456 * (Q + 1) * w ^ 3 := by
    dsimp [PCP.BGHSV05.fieldPolynomialTermCostBound]
    nlinarith only [hw3, hf1, hf2, hf3, hQf1, hQf2]
  have hco : 268435456 ≤ t ^ 28 := by
    have h := Nat.pow_le_pow_left ht 28
    norm_num at h
    exact h
  have hK : K + 1 ≤ t ^ (K + 1) :=
    (Nat.lt_two_pow_self : K + 1 < 2 ^ (K + 1)).le.trans (Nat.pow_le_pow_left ht _)
  calc
    _ ≤ 268435456 * (Q + 1) * w ^ 3 := hP
    _ ≤ t ^ 28 * ((K + 1) * w ^ d) * w ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hco hQplus)
    _ = t ^ 28 * (K + 1) * w ^ (d + 3) := by rw [Nat.pow_add]; ring
    _ ≤ t ^ 28 * t ^ (K + 1) * (t ^ 5) ^ (d + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) (Nat.pow_le_pow_left hwidth _)
    _ = t ^ (28 + (K + 1) + 5 * (d + 3)) := by
      rw [pow_add t (28 + (K + 1)) (5 * (d + 3)),
        pow_add t 28 (K + 1), pow_mul t 5 (d + 3)]

end
end
end PCP.Dinur
