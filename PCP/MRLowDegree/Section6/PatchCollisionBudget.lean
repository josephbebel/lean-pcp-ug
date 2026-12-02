import PCP.MRLowDegree.Section6.RawEstimate

/-!
# Field-size condition for the Section 6 patch-collision inequality

The Section 6 argument of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, uses the patch-collision inequality

```
plowDimSection6PatchCollisionBudget F m d0 ≤ plowDimSection6SzipLoss F m d0
```

i.e. `(2(m-1)d0 + 1) / |F| ≤ sqrt(2(m-1)d0 / |F|)`, comparing the Schwartz–Zippel collision
probability of the patching polynomial (degree `2(m-1)d0 + 1`) with the Schwartz–Zippel leak
`ε₀`. Squaring both sides, it is equivalent to `(2(m-1)d0 + 1)² ≤ 2(m-1)d0 · |F|`. This file
proves the inequality under that condition and under the simpler condition
`|F| ≥ 2(m-1)d0 + 3`.
-/

namespace PCP.MRLowDegree
section


noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/--
If `(m-1)d0 > 0` and `(2(m-1)d0 + 1)² ≤ 2(m-1)d0 · |F|`, then
`plowDimSection6PatchCollisionBudget F m d0 ≤ plowDimSection6SzipLoss F m d0`.
-/
theorem plowDimSection6PatchCollisionBudget_le_SzipLoss
    (m d0 : ℕ) (hN : 0 < (m - 1) * d0)
    (hF : (2 * (m - 1) * d0 + 1) ^ 2 ≤
      2 * (m - 1) * d0 * Fintype.card F) :
    plowDimSection6PatchCollisionBudget F m d0 ≤
      plowDimSection6SzipLoss F m d0 := by
  classical
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hcardF_sq_pos : 0 < (Fintype.card F : ℝ) ^ 2 := by positivity
  -- Real-valued versions of the two sides.
  have hLHS_eq :
      plowDimSection6PatchCollisionBudget F m d0 =
        ((2 * ((m - 1) * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    unfold plowDimSection6PatchCollisionBudget
    push_cast
    ring_nf
  have hinner_nonneg :
      (0 : ℝ) ≤
        2 * (((m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have hnum : (0 : ℝ) ≤ 2 * (((m - 1) * d0 : ℕ) : ℝ) := by positivity
    exact div_nonneg hnum hcardF_pos.le
  have hRHS_sq :
      plowDimSection6SzipLoss F m d0 ^ 2 =
        2 * (((m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    unfold plowDimSection6SzipLoss
    rw [sq, Real.mul_self_sqrt]
    · push_cast
      ring
    · -- the argument of `sqrt` is nonnegative
      have : (0 : ℝ) ≤
          2 * (((m - 1) : ℕ) : ℝ) *
            ((d0 : ℝ) / (Fintype.card F : ℝ)) := by
        have hd0_nonneg : (0 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast Nat.zero_le _
        have : (0 : ℝ) ≤ (d0 : ℝ) / (Fintype.card F : ℝ) :=
          div_nonneg hd0_nonneg hcardF_pos.le
        positivity
      exact this
  have hF_real :
      (((2 * ((m - 1) * d0) + 1 : ℕ) : ℝ)) ^ 2 ≤
        2 * (((m - 1) * d0 : ℕ) : ℝ) * (Fintype.card F : ℝ) := by
    have hcast : ((((2 * ((m - 1) * d0) + 1) ^ 2 : ℕ) : ℝ)) ≤
        ((2 * ((m - 1) * d0) * Fintype.card F : ℕ) : ℝ) := by
      have hF' : (2 * ((m - 1) * d0) + 1) ^ 2 ≤
          2 * ((m - 1) * d0) * Fintype.card F := by
        have hassoc : 2 * (m - 1) * d0 = 2 * ((m - 1) * d0) := by ring
        rw [hassoc] at hF
        exact hF
      exact_mod_cast hF'
    have hpow :
        ((((2 * ((m - 1) * d0) + 1) ^ 2 : ℕ) : ℝ)) =
          (((2 * ((m - 1) * d0) + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; ring
    have hmul :
        ((2 * ((m - 1) * d0) * Fintype.card F : ℕ) : ℝ) =
          2 * (((m - 1) * d0 : ℕ) : ℝ) * (Fintype.card F : ℝ) := by
      push_cast; ring
    linarith [hcast, hpow, hmul]
  -- Show LHS^2 ≤ RHS^2.
  have hLHS_sq_le_RHS_sq :
      (((2 * ((m - 1) * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ 2 ≤
        plowDimSection6SzipLoss F m d0 ^ 2 := by
    rw [hRHS_sq, div_pow,
        div_le_div_iff₀ hcardF_sq_pos hcardF_pos]
    have hsplit :
        2 * (((m - 1) * d0 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ 2 =
          (2 * (((m - 1) * d0 : ℕ) : ℝ) * (Fintype.card F : ℝ)) *
            (Fintype.card F : ℝ) := by ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hF_real hcardF_pos.le
  -- Both sides nonneg, so square-monotonicity gives the conclusion.
  have hLHS_nonneg :
      (0 : ℝ) ≤ ((2 * ((m - 1) * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * ((m - 1) * d0) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact div_nonneg this hcardF_pos.le
  have hRHS_nonneg : (0 : ℝ) ≤ plowDimSection6SzipLoss F m d0 := by
    unfold plowDimSection6SzipLoss
    exact Real.sqrt_nonneg _
  rw [hLHS_eq]
  exact (abs_le_of_sq_le_sq' hLHS_sq_le_RHS_sq hRHS_nonneg).2

/--
If `(m-1)d0 ≥ 1` and `|F| ≥ 2(m-1)d0 + 3`, the patch-collision inequality holds: with
`N = (m-1)d0`, `(2N+1)² = 4N² + 4N + 1 ≤ 4N² + 6N = 2N(2N+3) ≤ 2N · |F|`.
-/
theorem plowDimSection6PatchCollisionBudget_le_SzipLoss_of_card_ge
    (m d0 : ℕ) (hN : 1 ≤ (m - 1) * d0)
    (hcard : 2 * ((m - 1) * d0) + 3 ≤ Fintype.card F) :
    plowDimSection6PatchCollisionBudget F m d0 ≤
      plowDimSection6SzipLoss F m d0 := by
  apply plowDimSection6PatchCollisionBudget_le_SzipLoss (m := m) (d0 := d0) hN
  set N : ℕ := (m - 1) * d0 with hN_def
  -- Need: (2N+1)^2 ≤ 2(m-1)d0 · |F| = 2N · |F|
  have hassoc : 2 * (m - 1) * d0 = 2 * N := by
    rw [hN_def]; ring
  rw [hassoc]
  -- Show (2N+1)^2 ≤ 2N · |F|, using |F| ≥ 2N + 3.
  have h1 : (2 * N + 1) ^ 2 ≤ 2 * N * (2 * N + 3) := by
    -- `2N(2N+3) - (2N+1)² = 2N - 1 ≥ 0` since `N ≥ 1`.
    have : 2 * N + 1 ≤ 2 * N + 2 * N := by
      have : 1 ≤ 2 * N := by omega
      omega
    nlinarith [Nat.zero_le N, hN]
  have h2 : 2 * N * (2 * N + 3) ≤ 2 * N * Fintype.card F :=
    Nat.mul_le_mul_left _ hcard
  exact h1.trans h2

end

end
end PCP.MRLowDegree
