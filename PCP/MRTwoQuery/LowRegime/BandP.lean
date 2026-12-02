import PCP.MRTwoQuery.Theorem10.Statement

/-!
# Polynomial room in the low-regime size bound of Theorem 5

The low regime of Theorem 5 of Moshkovitz–Raz ("Two Query PCP with Sub-Constant Error") is
`ε ≤ 1/(log n)^β`. Its size bound (`Theorem5LowRegimeProjectionPCPFamily`, used in
`theorem5_lowRegime_labelCover_reduction_eventual`) bounds the label-cover vertex count by

  `size_C * n * 2 ^ (overhead n) * (1 / ε) ^ size_p`

with `overhead` sublogarithmic (so `2 ^ overhead n = n ^ o(1)`) and with `size_p` a free
nonnegative real fixed before `n`. When `ε` is only quasi-polylogarithmically small, the factor
`(1/ε) ^ size_p` is itself `n ^ o(1)`. Once the error is below a fixed polynomial floor
`n ^ (-c)`, however, it is at least `n ^ (c * size_p)`, so the bound allows any fixed power of
`n`.

The errors `ε ≤ n ^ (-c)` form *band P*. There, a constant-dimension plane-vs-point
construction (`m = O(1)`, `|F| = poly (1/ε)`, size `|F| ^ (3 * m) = poly (1/ε)`) fits the size
bound, while above the floor it does not fit the near-linear size bound (see
`theorem5_bandHM_main`). The two theorems below make this precise.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK

/--
Below a fixed polynomial error floor, the inverse-error scale dominates the corresponding power
of the input size: `ε ≤ n ^ (-c)` gives `n ^ c ≤ 1 / ε`.
-/
theorem theorem5lr_bandP_rpow_le_inverseErrorScale
    {c : ℝ} {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε)
    (hε : ε ≤ Real.rpow (n : ℝ) (-c)) :
    Real.rpow (n : ℝ) c ≤ PCP.inverseErrorScale ε := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hpow_pos : (0 : ℝ) < Real.rpow (n : ℝ) c := Real.rpow_pos_of_pos hn0 c
  have hrw : Real.rpow (n : ℝ) (-c) = (Real.rpow (n : ℝ) c)⁻¹ :=
    Real.rpow_neg hn0.le c
  have hle : 1 / Real.rpow (n : ℝ) (-c) ≤ 1 / ε :=
    one_div_le_one_div_of_le hε0 hε
  rw [hrw, one_div, inv_inv] at hle
  simpa [PCP.inverseErrorScale] using hle

/--
**Polynomial room in band P.** Fix `c > 0` and `j ≥ 1`. If `size_p ≥ (j - 1) / c`, then for
every `n ≥ 1` and every `ε` with `0 < ε ≤ n ^ (-c)`, already `n ^ j ≤ n * (1 / ε) ^ size_p`,
without using `size_C` or `2 ^ overhead n`.

So in band P the low-regime size bound admits a graph of any fixed polynomial size. In
particular the `n ^ 5` lower bound on the affine manifold-vs-point graph
(`theorem5LowRegimeAffineProjectionGraph_vertexSize_ge_pow_five`) does not violate it: take
`j = 5` and `size_p ≥ 4 / c`. (That graph is not sound, by
`theorem5LowRegimeAffineProjectionGraph_not_sound`.)
-/
theorem theorem5lr_bandP_pow_le_envelope
    {c size_p : ℝ} (hc : 0 < c) {j : ℕ} (hj : 1 ≤ j)
    (hsize_p : ((j : ℝ) - 1) / c ≤ size_p)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ Real.rpow (n : ℝ) (-c)) :
    ((n : ℝ)) ^ j ≤ (n : ℝ) * Real.rpow (PCP.inverseErrorScale ε) size_p := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hj1 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hsize_p_nonneg : 0 ≤ size_p := le_trans (div_nonneg hj1 hc.le) hsize_p
  -- Step 1: `n ^ c ≤ 1 / ε`, hence `n ^ (c * size_p) ≤ (1 / ε) ^ size_p`.
  have hbase := theorem5lr_bandP_rpow_le_inverseErrorScale hn hε0 hε
  have hstep1 :
      Real.rpow (Real.rpow (n : ℝ) c) size_p ≤
        Real.rpow (PCP.inverseErrorScale ε) size_p :=
    Real.rpow_le_rpow (Real.rpow_pos_of_pos hn0 c).le hbase hsize_p_nonneg
  have hmul : Real.rpow (n : ℝ) (c * size_p) = Real.rpow (Real.rpow (n : ℝ) c) size_p :=
    Real.rpow_mul hn0.le c size_p
  have hstep1' :
      Real.rpow (n : ℝ) (c * size_p) ≤ Real.rpow (PCP.inverseErrorScale ε) size_p := by
    rw [hmul]
    exact hstep1
  -- Step 2: `n ^ (j - 1) ≤ n ^ (c * size_p)` since `j - 1 ≤ c * size_p` and `n ≥ 1`.
  have hexp : ((j : ℝ) - 1) ≤ c * size_p := by
    rw [div_le_iff₀ hc] at hsize_p
    linarith
  have hstep2 : Real.rpow (n : ℝ) ((j : ℝ) - 1) ≤ Real.rpow (n : ℝ) (c * size_p) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  -- Step 3: assemble `n ^ j = n * n ^ (j - 1)`.
  have hsplit : Real.rpow (n : ℝ) (j : ℝ) = (n : ℝ) * Real.rpow (n : ℝ) ((j : ℝ) - 1) := by
    have hadd := Real.rpow_add hn0 1 ((j : ℝ) - 1)
    rw [show (1 : ℝ) + ((j : ℝ) - 1) = (j : ℝ) by ring, Real.rpow_one] at hadd
    exact hadd
  have hnat : ((n : ℝ)) ^ j = Real.rpow (n : ℝ) (j : ℝ) :=
    (Real.rpow_natCast (n : ℝ) j).symm
  rw [hnat, hsplit]
  exact mul_le_mul_of_nonneg_left (le_trans hstep2 hstep1') hn0.le

end

end
end PCP.MRTwoQuery
