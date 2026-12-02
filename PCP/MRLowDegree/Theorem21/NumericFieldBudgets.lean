import PCP.MRLowDegree.DimensionInduction.PaperTheta
import PCP.MRLowDegree.DimensionInduction.Pointwise.Budget
import PCP.MRLowDegree.Section6.PatchCollisionBudget

/-!
# Field-size conditions for the numeric hypotheses of Theorem 21

The Section 6 and Section 9 argument for Theorem 21 ("MR21") of Moshkovitz–Raz, "Sub-Constant
Error Low Degree Test of Almost Linear Size", uses several numeric side conditions relating the
field sizes `|K|`, `|F|`, the dimension `m` and the degree `d`:

* `hdegree_lt_one : (m * d) / |F| < 1`
* `htheta_le_four : mrLemma9DimensionTheta K F m d ≤ 4`
* `mrLemma9PointwiseOffDiagFieldBudget K F m d`
* `plowDimSection6PatchCollisionBudget F m d ≤ plowDimSection6SzipLoss F m d`

This file derives each from explicit lower bounds on field sizes.  Each
proof is elementary (casts and square-root monotonicity); the conditions are collected in
`mrLemma9NumericFieldBudgets_pack`.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Fintype K] [Fintype F]

/--
The degree condition `(m * d) / |F| < 1` follows from `m * d < |F|`.
-/
theorem mrLemma9_degree_lt_one
    (m d : ℕ) (hF : m * d < Fintype.card F) :
    (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1 := by
  classical
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  rw [div_lt_one hcardF_pos]
  exact_mod_cast hF

/--
Auxiliary: `sqrt x ≤ y` when both sides are nonneg and `x ≤ y^2`.
-/
private theorem sqrt_le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ y ^ 2) :
    Real.sqrt x ≤ y := by
  rw [show y = Real.sqrt (y ^ 2) from (Real.sqrt_sq hy).symm]
  exact Real.sqrt_le_sqrt hx

/--
The paper theta is bounded by `4` whenever both field-direction and
subfield-direction summands are bounded by `1/8`.

Sufficient field-size conditions:

* `|F| ≥ 1048576 * k * d`
  (so `(k*d/|F|)^(1/4) ≤ 1/32`, contributing `4 * 1/32 = 1/8`)
* `|K| ≥ 281474976710656 = 64^8`
  (so `(1/|K|)^(1/8) ≤ 1/64`, contributing `8 * 1/64 = 1/8`)

Then `mrLemma9DimensionTheta = 16 * (sum ≤ 1/4) ≤ 4`.
-/
theorem mrLemma9DimensionTheta_le_four_of_card_ge
    (k d : ℕ)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * k * d ≤ Fintype.card F) :
    mrLemma9DimensionTheta K F k d ≤ 4 := by
  classical
  unfold mrLemma9DimensionTheta mrDimensionTheta
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hcardK_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : K)⟩
  -- Bound the field-direction summand: `(k*d/|F|)^(1/4) ≤ 1/32`.
  have hkd_le :
      (k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (1 / 32 : ℝ) ^ (4 : ℕ) := by
    have hkd_eq : (k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)) =
        ((k * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      push_cast
      ring
    rw [hkd_eq]
    have h4 : ((1 : ℝ) / 32) ^ (4 : ℕ) = 1 / 1048576 := by norm_num
    rw [h4, div_le_div_iff₀ hcardF_pos (by norm_num : (0 : ℝ) < 1048576)]
    have hnat : k * d * 1048576 ≤ 1 * Fintype.card F := by
      have heq : 1048576 * k * d = k * d * 1048576 := by ring
      omega
    have hcast : ((k * d : ℕ) : ℝ) * 1048576 ≤ 1 * (Fintype.card F : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hfourth_kd_le :
      mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) ≤ 1 / 32 := by
    have h := mrFourthRoot_le hkd_le
    calc
      mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))
          ≤ mrFourthRoot ((1 / 32 : ℝ) ^ (4 : ℕ)) := h
      _ = 1 / 32 := by
          unfold mrFourthRoot
          rw [show ((1 : ℝ) / 32) ^ (4 : ℕ) =
              (((1 : ℝ) / 32) ^ (2 : ℕ)) ^ (2 : ℕ) by ring]
          rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  -- Bound the subfield-direction summand: `(1/|K|)^(1/8) ≤ 1/64`.
  have hK_le : (1 : ℝ) / (Fintype.card K : ℝ) ≤ (1 / 64 : ℝ) ^ (8 : ℕ) := by
    have h8 : ((1 : ℝ) / 64) ^ (8 : ℕ) = 1 / 281474976710656 := by norm_num
    rw [h8, div_le_div_iff₀ hcardK_pos
      (by norm_num : (0 : ℝ) < 281474976710656)]
    have hcast : (281474976710656 : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast hK
    linarith
  have height_k_le :
      mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤ 1 / 64 := by
    have h := mrEighthRoot_le hK_le
    calc
      mrEighthRoot (1 / (Fintype.card K : ℝ))
          ≤ mrEighthRoot ((1 / 64 : ℝ) ^ (8 : ℕ)) := h
      _ = 1 / 64 := by
          unfold mrEighthRoot mrFourthRoot
          rw [show ((1 : ℝ) / 64) ^ (8 : ℕ) =
              ((((1 : ℝ) / 64) ^ (2 : ℕ)) ^ (2 : ℕ)) ^ (2 : ℕ) by ring]
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
            Real.sqrt_sq (by norm_num)]
  nlinarith [hfourth_kd_le, height_k_le,
    mrFourthRoot_nonneg (x := (k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))),
    mrEighthRoot_nonneg (x := 1 / (Fintype.card K : ℝ))]

omit [Field K] [Field F] in
/--
A sufficient condition for `mrLemma9PointwiseOffDiagFieldBudget`: if
`(m*d0)/|F| ≤ θ_low³ / 4` for some nonnegative lower bound
`θ_low` on `mrLemma9DimensionTheta`, then `mrLemma9PointwiseOffDiagFieldBudget`
holds, by monotonicity of cubing.
-/
theorem mrLemma9PointwiseOffDiagFieldBudget_of_theta_lower_bound
    (m d0 : ℕ) {θ_low : ℝ}
    (hθ_nonneg : 0 ≤ θ_low)
    (hθ_le_theta : θ_low ≤ mrLemma9DimensionTheta K F m d0)
    (hF : ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ θ_low ^ 3 / 4) :
    mrLemma9PointwiseOffDiagFieldBudget K F m d0 := by
  classical
  unfold mrLemma9PointwiseOffDiagFieldBudget
  have hθ3_le :
      θ_low ^ 3 ≤ (mrLemma9DimensionTheta K F m d0) ^ 3 := by
    have htheta_nonneg : 0 ≤ mrLemma9DimensionTheta K F m d0 :=
      mrLemma9DimensionTheta_nonneg (K := K) (F := F) m d0
    exact pow_le_pow_left₀ hθ_nonneg hθ_le_theta 3
  have h_quarter_nonneg : (0 : ℝ) ≤ 1 / 4 := by norm_num
  calc ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)
      ≤ θ_low ^ 3 / 4 := hF
    _ ≤ (mrLemma9DimensionTheta K F m d0) ^ 3 / 4 := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4)]
        nlinarith [hθ3_le]

/--
Concrete sufficient condition for `mrLemma9PointwiseOffDiagFieldBudget` using
the subfield-direction lower bound `θ ≥ 16 * sqrt(1/|K|)`.

The condition `(m*d0)^2 * |K|^3 ≤ 2^20 * |F|^2` (with `2^20 = 1048576`)
suffices.  After squaring the inequality `(m*d0)/|F| ≤ 1024/|K|^(3/2)`, this
is the natural integer form.
-/
theorem mrLemma9PointwiseOffDiagFieldBudget_of_card_K_F
    (m d0 : ℕ)
    (hF :
      ((m * d0) ^ 2 : ℕ) * (Fintype.card K) ^ 3 ≤
        1048576 * (Fintype.card F) ^ 2) :
    mrLemma9PointwiseOffDiagFieldBudget K F m d0 := by
  classical
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hcardK_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : K)⟩
  -- Lower bound: θ ≥ 16 * sqrt(1/|K|), because the field-direction summand is ≥ 0.
  set θ_low : ℝ := 16 * Real.sqrt (1 / (Fintype.card K : ℝ)) with hθ_low_def
  have hθ_nonneg : 0 ≤ θ_low := by
    rw [hθ_low_def]; positivity
  have hθ_le_theta : θ_low ≤ mrLemma9DimensionTheta K F m d0 := by
    unfold mrLemma9DimensionTheta mrDimensionTheta
    have hK_card_ge_one_nat : 1 ≤ Fintype.card K :=
      Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr ⟨(0 : K)⟩)
    have hK_card_ge_one : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast hK_card_ge_one_nat
    have hKinv_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
    have hKinv_le_one : (1 : ℝ) / (Fintype.card K : ℝ) ≤ 1 := by
      rw [div_le_one hcardK_pos]
      exact hK_card_ge_one
    have hsqrt_le_eighth :
        Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
          mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      (sqrt_le_mrFourthRoot_of_le_one hKinv_nonneg hKinv_le_one).trans
        (mrFourthRoot_le_mrEighthRoot_of_le_one hKinv_le_one)
    have hfield_nonneg :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    have hsubfield_nonneg :
        0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    rw [hθ_low_def]
    nlinarith [hsqrt_le_eighth, hfield_nonneg, hsubfield_nonneg]
  apply mrLemma9PointwiseOffDiagFieldBudget_of_theta_lower_bound
    (K := K) (F := F) (m := m) (d0 := d0) hθ_nonneg hθ_le_theta
  -- It remains to show `(m d0)/|F| ≤ θ_low³/4 = 1024 (1/|K|)^(3/2)`.  Squaring, this is
  -- `(m d0)² |K|³ ≤ 2^20 |F|²`, which is the hypothesis `hF`.
  rw [hθ_low_def]
  have hinv_K_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
  have hcube : (16 * Real.sqrt (1 / (Fintype.card K : ℝ))) ^ 3 =
      4096 * (Real.sqrt (1 / (Fintype.card K : ℝ))) ^ 3 := by ring
  rw [hcube]
  -- `√(1/|K|)³ = √((1/|K|)³)`
  have hsqrt_cube :
      (Real.sqrt (1 / (Fintype.card K : ℝ))) ^ 3 =
        Real.sqrt ((1 / (Fintype.card K : ℝ)) ^ 3) := by
    have h1 : Real.sqrt (1 / (Fintype.card K : ℝ)) *
        Real.sqrt (1 / (Fintype.card K : ℝ)) =
          1 / (Fintype.card K : ℝ) :=
      Real.mul_self_sqrt hinv_K_nonneg
    have hx3 : ((1 : ℝ) / (Fintype.card K : ℝ)) ^ 3 =
        (1 / (Fintype.card K : ℝ)) * ((1 / (Fintype.card K : ℝ)) *
          (1 / (Fintype.card K : ℝ))) := by ring
    rw [hx3]
    rw [Real.sqrt_mul hinv_K_nonneg]
    rw [Real.sqrt_mul hinv_K_nonneg]
    have hs := Real.mul_self_sqrt hinv_K_nonneg
    nlinarith [hs, Real.sqrt_nonneg (1 / (Fintype.card K : ℝ)), hinv_K_nonneg,
      sq_nonneg (Real.sqrt (1 / (Fintype.card K : ℝ)))]
  rw [hsqrt_cube]
  have h_inv_cube_nonneg : (0 : ℝ) ≤ ((1 : ℝ) / (Fintype.card K : ℝ)) ^ 3 := by positivity
  have h_sqrt_cube_nonneg : (0 : ℝ) ≤
      Real.sqrt ((1 / (Fintype.card K : ℝ)) ^ 3) := Real.sqrt_nonneg _
  have hlhs_nonneg : (0 : ℝ) ≤ ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have : (0 : ℝ) ≤ ((m * d0 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
    exact div_nonneg this hcardF_pos.le
  -- Both sides are nonnegative, so it suffices to compare squares.
  have h_rhs_sq : (4096 * Real.sqrt ((1 / (Fintype.card K : ℝ)) ^ 3) / 4) ^ 2 =
      1048576 * (1 / (Fintype.card K : ℝ)) ^ 3 := by
    rw [div_pow, mul_pow]
    rw [Real.sq_sqrt h_inv_cube_nonneg]
    norm_num
    ring
  have hlhs_sq_le :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ 2 ≤
        (4096 * Real.sqrt ((1 / (Fintype.card K : ℝ)) ^ 3) / 4) ^ 2 := by
    rw [h_rhs_sq]
    have hcast :
        (((m * d0) ^ 2 * Fintype.card K ^ 3 : ℕ) : ℝ) ≤
          ((1048576 * Fintype.card F ^ 2 : ℕ) : ℝ) := by exact_mod_cast hF
    have hkey : ((m * d0 : ℕ) : ℝ) ^ 2 * (Fintype.card K : ℝ) ^ 3 ≤
        1048576 * (Fintype.card F : ℝ) ^ 2 := by
      have hlhs_eq :
          (((m * d0) ^ 2 * Fintype.card K ^ 3 : ℕ) : ℝ) =
            ((m * d0 : ℕ) : ℝ) ^ 2 * (Fintype.card K : ℝ) ^ 3 := by push_cast; ring
      have hrhs_eq :
          ((1048576 * Fintype.card F ^ 2 : ℕ) : ℝ) =
            1048576 * (Fintype.card F : ℝ) ^ 2 := by push_cast; ring
      rw [← hlhs_eq, ← hrhs_eq]; exact hcast
    have hsimp : ((1 : ℝ) / (Fintype.card K : ℝ)) ^ 3 =
        1 / (Fintype.card K : ℝ) ^ 3 := by rw [div_pow, one_pow]
    rw [hsimp]
    rw [div_pow]
    have hF_sq_pos : 0 < (Fintype.card F : ℝ) ^ 2 := by positivity
    have hK_cube_pos : 0 < (Fintype.card K : ℝ) ^ 3 := by positivity
    rw [div_le_iff₀ hF_sq_pos]
    have hgoal_eq : (1048576 : ℝ) * (1 / (Fintype.card K : ℝ) ^ 3) *
        (Fintype.card F : ℝ) ^ 2 =
          (1048576 * (Fintype.card F : ℝ) ^ 2) / (Fintype.card K : ℝ) ^ 3 := by
      field_simp
    rw [hgoal_eq, le_div_iff₀ hK_cube_pos]
    linarith [hkey]
  have h_rhs_nonneg : (0 : ℝ) ≤
      4096 * Real.sqrt ((1 / (Fintype.card K : ℝ)) ^ 3) / 4 := by positivity
  exact (abs_le_of_sq_le_sq' hlhs_sq_le h_rhs_nonneg).2

/--
The four numeric side conditions of Lemma 9.1 (degree, theta, pointwise off-diagonal field
budget, Section 6 patch collision) from explicit field-size assumptions:

* `(m-1) * d0 ≥ 1`             (so the Section 6 square root is well-defined)
* `|K| ≥ 2^48`                 (subfield-direction eighth-root summand ≤ 1/64)
* `(m*d0)^2 * |K|^3 ≤ 2^20 * |F|^2` and `|F| ≥ 2^20 * m * d0` and
  `|F| ≥ 2 * ((m-1) * d0) + 3` and `|F| > m * d0`
  (the dominant field-size requirements)
-/
theorem mrLemma9NumericFieldBudgets_pack
    (m d0 : ℕ)
    (hmd0_pos : 1 ≤ (m - 1) * d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF_deg : m * d0 < Fintype.card F)
    (hF_theta : 1048576 * m * d0 ≤ Fintype.card F)
    (hF_pointwise : (m * d0) ^ 2 * (Fintype.card K) ^ 3 ≤
      1048576 * (Fintype.card F) ^ 2)
    (hF_patch : 2 * ((m - 1) * d0) + 3 ≤ Fintype.card F) :
    (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1 ∧
      mrLemma9DimensionTheta K F m d0 ≤ 4 ∧
      mrLemma9PointwiseOffDiagFieldBudget K F m d0 ∧
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mrLemma9_degree_lt_one (F := F) m d0 hF_deg
  · exact mrLemma9DimensionTheta_le_four_of_card_ge (K := K) (F := F)
      m d0 hK hF_theta
  · exact mrLemma9PointwiseOffDiagFieldBudget_of_card_K_F
      (K := K) (F := F) m d0 hF_pointwise
  · exact plowDimSection6PatchCollisionBudget_le_SzipLoss_of_card_ge
      (F := F) m d0 hmd0_pos hF_patch

end

end
end PCP.MRLowDegree
