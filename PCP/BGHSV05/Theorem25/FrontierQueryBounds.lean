import PCP.BGHSV05.Spec.ECC
import PCP.BGHSV05.Theorem25.ConstantSoundness
import PCP.BGHSV05.Theorem25.Parameters

/-! Clock-indexed proximity and query bounds for the size-indexed verifier. -/

namespace PCP.BGHSV05

noncomputable section

/-- The advertised proximity at the source clock, with the regularized logarithm. -/
def frontierPrefixProximity (time : ℕ → ℕ) (m : ℕ) : ℝ :=
  1 / (theorem25Log time m : ℝ)

theorem frontierPrefixProximity_pos (time : ℕ → ℕ) (m : ℕ) :
    0 < frontierPrefixProximity time m := by
  unfold frontierPrefixProximity theorem25Log
  positivity

/-- Proximity of the Section 5 verifier before the repeated-input and hat-frame transports. -/
def frontierPrefixHatProximity (time : ℕ → ℕ) (m : ℕ) : ℝ :=
  min (frontierPrefixProximity time m / 8) (bghsv2EccPaddedDistanceConstant / 4)

theorem frontierPrefixHatProximity_pos (time : ℕ → ℕ) (m : ℕ) :
    0 < frontierPrefixHatProximity time m :=
  lt_min (by have := frontierPrefixProximity_pos time m; linarith)
    (by have := bghsv2EccPaddedDistanceConstant_pos; linarith)

theorem two_frontierPrefixHatProximity_lt (time : ℕ → ℕ) (m : ℕ) :
    2 * frontierPrefixHatProximity time m < bghsv2EccPaddedDistanceConstant := by
  have hC := bghsv2EccPaddedDistanceConstant_pos
  have h : frontierPrefixHatProximity time m ≤ bghsv2EccPaddedDistanceConstant / 4 :=
    min_le_right _ _
  linarith

theorem eight_frontierPrefixHatProximity_le (time : ℕ → ℕ) (m : ℕ) :
    2 * (4 * frontierPrefixHatProximity time m) ≤ frontierPrefixProximity time m := by
  have h : frontierPrefixHatProximity time m ≤ frontierPrefixProximity time m / 8 :=
    min_le_left _ _
  linarith

/-- The reciprocal proximity increases at most linearly in the regularized log clock. -/
theorem exists_one_div_frontierPrefixHatProximity_le (time : ℕ → ℕ) :
    ∃ a : ℕ, 0 < a ∧ ∀ m : ℕ,
      1 / frontierPrefixHatProximity time m ≤ ((a * theorem25Log time m : ℕ) : ℝ) := by
  let D := bghsv2EccPaddedDistanceConstant
  let A := ⌈4 / D⌉₊
  refine ⟨8 + A, by omega, ?_⟩
  intro m
  let Λ : ℝ := theorem25Log time m
  have hΛ1 : 1 ≤ Λ := by
    change (1 : ℝ) ≤ (theorem25Log time m : ℝ)
    exact_mod_cast (show 1 ≤ theorem25Log time m by simp [theorem25Log])
  have hD : 0 < D := bghsv2EccPaddedDistanceConstant_pos
  have hceil : 4 / D ≤ (A : ℝ) := Nat.le_ceil _
  change 1 / min (frontierPrefixProximity time m / 8) (D / 4) ≤
    (((8 + A) * theorem25Log time m : ℕ) : ℝ)
  push_cast
  change 1 / min (frontierPrefixProximity time m / 8) (D / 4) ≤ (8 + (A : ℝ)) * Λ
  rcases min_cases (frontierPrefixProximity time m / 8) (D / 4) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin, show frontierPrefixProximity time m = 1 / Λ from rfl]
    have hΛ : Λ ≠ 0 := by linarith
    have heq : 1 / ((1 / Λ) / 8) = 8 * Λ := by field_simp
    rw [heq]
    have hA : 0 ≤ (A : ℝ) * Λ := mul_nonneg (by positivity) (by linarith)
    linarith
  · rw [hmin]
    have heq : 1 / (D / 4) = 4 / D := by field_simp
    rw [heq]
    have hA : (A : ℝ) ≤ (A : ℝ) * Λ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hΛ1 (Nat.cast_nonneg A)
    have hΛ : 0 ≤ 8 * Λ := by linarith
    linarith

/-- Uniformly bound the number of queries after adding one dummy query to ensure positivity.
The field-width and input-length bounds are measured on the same source clock. -/
theorem exists_frontierPaddedQueryBound (time : ℕ → ℕ) (c₀ cf b : ℕ) (hc₀ : 0 < c₀)
    (s : ℝ) (hs : 0 < s) :
    ∃ cq dq : ℕ, 0 < cq ∧ ∀ (m h f K q : ℕ),
      h ≤ f →
      f ≤ Nat.log 2 (time m + 1) + cf * theorem25LogLog time m →
      Nat.log 2 (K + 1) + 1 ≤ b * theorem25Log time m →
      (q : ℝ) ≤ constSoundnessQueryBound c₀ h f K (frontierPrefixHatProximity time m) s →
      q + 1 ≤ cq * theorem25Log time m ^ dq := by
  obtain ⟨aδ, _, hδ⟩ := exists_one_div_frontierPrefixHatProximity_le time
  let a := 1 + cf + b + aδ
  obtain ⟨cq, dq, hcq, hq⟩ := exists_prefixQueryBound c₀ a hc₀ s hs
  refine ⟨cq + 1, dq, by omega, ?_⟩
  intro m h f K q hhf hf hK hsection5
  let Λ := theorem25Log time m
  let Ψ := theorem25LogLog time m
  have hΛ : 0 < Λ := by simp [Λ, theorem25Log]
  have hΨ : Ψ ≤ Λ :=
    Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega))
  have hfa : f + 1 ≤ a * Λ := by
    have hbase : f + 1 ≤ Λ + cf * Ψ := by
      change f ≤ Nat.log 2 (time m + 1) + cf * Ψ at hf
      dsimp only [Λ, theorem25Log]
      omega
    calc
      f + 1 ≤ Λ + cf * Ψ := hbase
      _ ≤ Λ + cf * Λ := Nat.add_le_add_left (Nat.mul_le_mul_left cf hΨ) Λ
      _ = (1 + cf) * Λ := by ring
      _ ≤ a * Λ := Nat.mul_le_mul_right Λ (by dsimp [a]; omega)
  have hKa : Nat.log 2 (K + 1) + 1 ≤ a * Λ :=
    hK.trans (Nat.mul_le_mul_right Λ (by dsimp [a]; omega))
  have hδa : 1 / frontierPrefixHatProximity time m ≤ ((a * Λ : ℕ) : ℝ) :=
    (hδ m).trans (by
      exact_mod_cast Nat.mul_le_mul_right Λ (show aδ ≤ a by dsimp [a]; omega))
  have hq' := hq h f K Λ q _ (frontierPrefixHatProximity_pos time m) hhf hfa hKa hδa hsection5
  have hpow : 1 ≤ Λ ^ dq := Nat.one_le_pow _ _ hΛ
  change q + 1 ≤ (cq + 1) * Λ ^ dq
  rw [Nat.add_mul, Nat.one_mul]
  omega

end

end PCP.BGHSV05
