import PCP.BenSassonSudan.Recursive.Verifier

/-!
# Resource recurrences for the recursive Reed–Solomon verifier

The numerical recurrences of Proposition 6.9 of Ben-Sasson–Sudan (full version), indexed by the
dimension `k` of the evaluation subgroup: the child dimensions (`rsRowDimension`,
`rsColumnDimension`), the proof size (`rsProofSizeBound`), the number of random bits
(`rsRandomnessBitsBound`) and the recursion depth (`rsRecursionDepth`). The main bounds are
`rsRandomnessBitsBound k ≤ k + 6 (log₂(k - 6) + 1)` and
`rsProofSizeBound k ≤ 4096 · 2^k · (k - 6)^4` for `k > 6`. The verifier family itself is built in
`PCP.BenSassonSudan.Recursive.Family`, and `PCP.BenSassonSudan.Recursive.FamilyResources` applies
these bounds to it.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- Dimension of a row child at a parent space of dimension `k`. -/
def rsRowDimension (k : ℕ) : ℕ := k / 2 + 3

/-- Dimension of a column child at a parent space of dimension `k`. -/
def rsColumnDimension (k : ℕ) : ℕ := (k + 1) / 2

theorem rsRowDimension_lt (k : ℕ) (hk : 7 ≤ k) :
    rsRowDimension k < k := by
  simp [rsRowDimension]
  omega

theorem rsColumnDimension_lt (k : ℕ) (hk : 7 ≤ k) :
    rsColumnDimension k < k := by
  simp [rsColumnDimension]
  omega

/-- The proof-size recurrence: for `k > 6`, `8 · 2^k` symbols for the partial row union, plus
`2^(rsColumnDimension k)` row-child proofs of dimension `rsRowDimension k` and `2^(k/2 + 2)`
column-child proofs of dimension `rsColumnDimension k`. For `k ≤ 6` the verifier reads its whole
input and the proof is empty. -/
def rsProofSizeBound : ℕ → ℕ
  | k =>
      if k ≤ 6 then 0
      else
        8 * 2 ^ k +
          2 ^ rsColumnDimension k *
              rsProofSizeBound (rsRowDimension k) +
          2 ^ (k / 2 + 2) *
              rsProofSizeBound (rsColumnDimension k)
termination_by k => k
decreasing_by
  · simp [rsRowDimension]
    omega
  · simp [rsColumnDimension]
    omega

theorem rsProofSizeBound_of_le_six (k : ℕ) (hk : k ≤ 6) :
    rsProofSizeBound k = 0 := by
  rw [rsProofSizeBound]
  simp [hk]

theorem rsProofSizeBound_of_gt_six (k : ℕ) (hk : 6 < k) :
    rsProofSizeBound k =
      8 * 2 ^ k +
        2 ^ rsColumnDimension k * rsProofSizeBound (rsRowDimension k) +
        2 ^ (k / 2 + 2) * rsProofSizeBound (rsColumnDimension k) := by
  rw [rsProofSizeBound]
  simp [Nat.not_le.mpr hk]

/-- The random-bit recurrence: for `k > 6`, one bit choosing row or column, enough bits to choose
the row or column (`max ((k + 1) / 2) (k / 2 + 2)`), and the larger of the two child counts. For
`k ≤ 6` no random bits are used. The verifier family `rsVerifierFamily` samples from the bit
tape `structuredRecursiveBitTape (rsRandomnessBitsBound k)` of
`PCP.BenSassonSudan.Recursive.RandomTape`. -/
def rsRandomnessBitsBound : ℕ → ℕ
  | k =>
      if k ≤ 6 then 0
      else
        1 + max ((k + 1) / 2) (k / 2 + 2) +
          max (rsRandomnessBitsBound (rsRowDimension k))
            (rsRandomnessBitsBound (rsColumnDimension k))
termination_by k => k
decreasing_by
  · simp [rsRowDimension]
    omega
  · simp [rsColumnDimension]
    omega

theorem rsRandomnessBitsBound_of_le_six (k : ℕ) (hk : k ≤ 6) :
    rsRandomnessBitsBound k = 0 := by
  rw [rsRandomnessBitsBound]
  simp [hk]

theorem rsRandomnessBitsBound_of_gt_six (k : ℕ) (hk : 6 < k) :
    rsRandomnessBitsBound k =
      1 + max ((k + 1) / 2) (k / 2 + 2) +
        max (rsRandomnessBitsBound (rsRowDimension k))
          (rsRandomnessBitsBound (rsColumnDimension k)) := by
  rw [rsRandomnessBitsBound]
  simp [Nat.not_le.mpr hk]

/-- The recursion height of the dimension-indexed verifier. -/
def rsRecursionDepth : ℕ → ℕ
  | k =>
      if k ≤ 6 then 0
      else
        1 + max (rsRecursionDepth (rsRowDimension k))
            (rsRecursionDepth (rsColumnDimension k))
termination_by k => k
decreasing_by
  · simp [rsRowDimension]
    omega
  · simp [rsColumnDimension]
    omega

theorem rsRecursionDepth_of_le_six (k : ℕ) (hk : k ≤ 6) :
    rsRecursionDepth k = 0 := by
  rw [rsRecursionDepth]
  simp [hk]

theorem rsRecursionDepth_of_gt_six (k : ℕ) (hk : 6 < k) :
    rsRecursionDepth k =
      1 + max (rsRecursionDepth (rsRowDimension k))
          (rsRecursionDepth (rsColumnDimension k)) := by
  rw [rsRecursionDepth]
  simp [Nat.not_le.mpr hk]

/-- The number of random bits is at most the dimension plus six per recursion level:
`rsRandomnessBitsBound k ≤ k + 6 · rsRecursionDepth k`. -/
theorem rsRandomnessBitsBound_le_dimension_add_six_mul_depth (k : ℕ) :
    rsRandomnessBitsBound k ≤ k + 6 * rsRecursionDepth k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      by_cases hk : k ≤ 6
      · rw [rsRandomnessBitsBound_of_le_six k hk,
          rsRecursionDepth_of_le_six k hk]
        omega
      · have hk7 : 7 ≤ k := by omega
        rw [rsRandomnessBitsBound_of_gt_six k (by omega),
          rsRecursionDepth_of_gt_six k (by omega)]
        have hrow := ih (rsRowDimension k) (rsRowDimension_lt k hk7)
        have hcol := ih (rsColumnDimension k) (rsColumnDimension_lt k hk7)
        have hmax :
            max (rsRandomnessBitsBound (rsRowDimension k))
                (rsRandomnessBitsBound (rsColumnDimension k)) ≤
              max (rsRowDimension k + 6 * rsRecursionDepth (rsRowDimension k))
                (rsColumnDimension k + 6 * rsRecursionDepth (rsColumnDimension k)) :=
          max_le_max hrow hcol
        have hdepthRow : rsRecursionDepth (rsRowDimension k) ≤
            max (rsRecursionDepth (rsRowDimension k))
              (rsRecursionDepth (rsColumnDimension k)) :=
          le_max_left _ _
        have hdepthCol : rsRecursionDepth (rsColumnDimension k) ≤
            max (rsRecursionDepth (rsRowDimension k))
              (rsRecursionDepth (rsColumnDimension k)) :=
          le_max_right _ _
        have hrowBound :
            1 + max ((k + 1) / 2) (k / 2 + 2) +
                (rsRowDimension k + 6 * rsRecursionDepth (rsRowDimension k)) ≤
              k + 6 * (1 + max (rsRecursionDepth (rsRowDimension k))
                (rsRecursionDepth (rsColumnDimension k))) := by
          simp [rsRowDimension]
          omega
        have hcolBound :
            1 + max ((k + 1) / 2) (k / 2 + 2) +
                (rsColumnDimension k + 6 * rsRecursionDepth (rsColumnDimension k)) ≤
              k + 6 * (1 + max (rsRecursionDepth (rsRowDimension k))
                (rsRecursionDepth (rsColumnDimension k))) := by
          simp [rsColumnDimension]
          omega
        omega

theorem rsRecursionDepth_pow_sub_one_le (k : ℕ) (hk : 6 < k) :
    2 ^ (rsRecursionDepth k - 1) ≤ k - 6 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      have hk7 : 7 ≤ k := by omega
      rw [rsRecursionDepth_of_gt_six k hk]
      have hdepth_sub :
          1 + max (rsRecursionDepth (rsRowDimension k))
              (rsRecursionDepth (rsColumnDimension k)) - 1 =
            max (rsRecursionDepth (rsRowDimension k))
              (rsRecursionDepth (rsColumnDimension k)) := by omega
      rw [hdepth_sub]
      by_cases hmax : rsRecursionDepth (rsRowDimension k) ≥
          rsRecursionDepth (rsColumnDimension k)
      · rw [max_eq_left hmax]
        by_cases hrow : rsRowDimension k ≤ 6
        · rw [rsRecursionDepth_of_le_six _ hrow]
          norm_num
          omega
        · have hrowlt : rsRowDimension k < k :=
            rsRowDimension_lt k hk7
          have hrow' : 6 < rsRowDimension k := by omega
          have hih := ih (rsRowDimension k) hrowlt hrow'
          have hrowpow : 2 ^ rsRecursionDepth (rsRowDimension k) =
              2 * 2 ^ (rsRecursionDepth (rsRowDimension k) - 1) := by
            have hpos : 1 ≤ rsRecursionDepth (rsRowDimension k) := by
              rw [rsRecursionDepth_of_gt_six _ hrow']
              omega
            calc
              2 ^ rsRecursionDepth (rsRowDimension k) =
                  2 ^ (1 + (rsRecursionDepth (rsRowDimension k) - 1)) := by
                    congr 1
                    omega
              _ = 2 ^ 1 * 2 ^ (rsRecursionDepth (rsRowDimension k) - 1) := by
                rw [Nat.pow_add]
              _ = 2 * 2 ^ (rsRecursionDepth (rsRowDimension k) - 1) := by
                norm_num
          have hrowarith : 2 * (rsRowDimension k - 6) ≤ k - 6 := by
            simp [rsRowDimension]
            omega
          rw [hrowpow]
          exact (Nat.mul_le_mul_left 2 hih).trans hrowarith
      · have hmax' : rsRecursionDepth (rsColumnDimension k) ≥
            rsRecursionDepth (rsRowDimension k) := by omega
        rw [max_eq_right hmax']
        by_cases hcol : rsColumnDimension k ≤ 6
        · rw [rsRecursionDepth_of_le_six _ hcol]
          norm_num
          omega
        · have hcollt : rsColumnDimension k < k :=
            rsColumnDimension_lt k hk7
          have hcol' : 6 < rsColumnDimension k := by omega
          have hih := ih (rsColumnDimension k) hcollt hcol'
          have hcolpow : 2 ^ rsRecursionDepth (rsColumnDimension k) =
              2 * 2 ^ (rsRecursionDepth (rsColumnDimension k) - 1) := by
            have hpos : 1 ≤ rsRecursionDepth (rsColumnDimension k) := by
              rw [rsRecursionDepth_of_gt_six _ hcol']
              omega
            calc
              2 ^ rsRecursionDepth (rsColumnDimension k) =
                  2 ^ (1 + (rsRecursionDepth (rsColumnDimension k) - 1)) := by
                    congr 1
                    omega
              _ = 2 ^ 1 * 2 ^ (rsRecursionDepth (rsColumnDimension k) - 1) := by
                rw [Nat.pow_add]
              _ = 2 * 2 ^ (rsRecursionDepth (rsColumnDimension k) - 1) := by
                norm_num
          have hcolarith : 2 * (rsColumnDimension k - 6) ≤ k - 6 := by
            simp [rsColumnDimension]
            omega
          rw [hcolpow]
          exact (Nat.mul_le_mul_left 2 hih).trans hcolarith

/-- For `k > 6`, the recursion depth is at most `log₂(k - 6) + 1`. -/
theorem rsRecursionDepth_le_log_add_one (k : ℕ) (hk : 6 < k) :
    rsRecursionDepth k ≤ Nat.log 2 (k - 6) + 1 := by
  have hpow := rsRecursionDepth_pow_sub_one_le k hk
  have hlog : rsRecursionDepth k - 1 ≤ Nat.log 2 (k - 6) :=
    Nat.le_log_of_pow_le Nat.one_lt_two hpow
  omega

/-- Proposition 6.9's randomness bound: for `k > 6`, the number of random bits is at most
`k + 6 (log₂(k - 6) + 1)`. -/
theorem rsRandomnessBitsBound_le_dimension_add_six_log
    (k : ℕ) (hk : 6 < k) :
    rsRandomnessBitsBound k ≤ k + 6 * (Nat.log 2 (k - 6) + 1) := by
  calc
    rsRandomnessBitsBound k ≤ k + 6 * rsRecursionDepth k :=
      rsRandomnessBitsBound_le_dimension_add_six_mul_depth k
    _ ≤ k + 6 * (Nat.log 2 (k - 6) + 1) := by
      gcongr
      exact rsRecursionDepth_le_log_add_one k hk

theorem rsBase_query_count_le_64 (k : ℕ) (hk : k ≤ 6) :
    2 ^ k ≤ 64 := by
  calc
    2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hk
    _ = 64 := by norm_num

/-- The proof size is at most exponential in the recursion depth:
`rsProofSizeBound k ≤ 256 · 2^k · 16^(rsRecursionDepth k)`. With
`rsRecursionDepth_le_log_add_one` this gives the `2^k poly(k)` bound of Proposition 6.9. -/
theorem rsProofSizeBound_le_exp_depth (k : ℕ) :
    rsProofSizeBound k ≤ 256 * 2 ^ k * 16 ^ rsRecursionDepth k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      by_cases hk : k ≤ 6
      · rw [rsProofSizeBound_of_le_six k hk]
        omega
      · have hk7 : 7 ≤ k := by omega
        have hrow := ih (rsRowDimension k) (rsRowDimension_lt k hk7)
        have hcol := ih (rsColumnDimension k) (rsColumnDimension_lt k hk7)
        rw [rsProofSizeBound_of_gt_six k (by omega),
          rsRecursionDepth_of_gt_six k (by omega)]
        have hdepthRow : rsRecursionDepth (rsRowDimension k) ≤
            max (rsRecursionDepth (rsRowDimension k))
              (rsRecursionDepth (rsColumnDimension k)) :=
          le_max_left _ _
        have hdepthCol : rsRecursionDepth (rsColumnDimension k) ≤
            max (rsRecursionDepth (rsRowDimension k))
              (rsRecursionDepth (rsColumnDimension k)) :=
          le_max_right _ _
        have hrowpow : 16 ^ rsRecursionDepth (rsRowDimension k) ≤
            16 ^ max (rsRecursionDepth (rsRowDimension k))
              (rsRecursionDepth (rsColumnDimension k)) :=
          Nat.pow_le_pow_right (by decide) hdepthRow
        have hcolpow : 16 ^ rsRecursionDepth (rsColumnDimension k) ≤
            16 ^ max (rsRecursionDepth (rsRowDimension k))
              (rsRecursionDepth (rsColumnDimension k)) :=
          Nat.pow_le_pow_right (by decide) hdepthCol
        have hterm :
            8 * 2 ^ k + 2 ^ rsColumnDimension k * rsProofSizeBound (rsRowDimension k) +
                2 ^ (k / 2 + 2) * rsProofSizeBound (rsColumnDimension k) ≤
              8 * 2 ^ k +
                2 ^ rsColumnDimension k *
                    (256 * 2 ^ (rsRowDimension k) *
                      16 ^ rsRecursionDepth (rsRowDimension k)) +
                2 ^ (k / 2 + 2) *
                    (256 * 2 ^ (rsColumnDimension k) *
                      16 ^ rsRecursionDepth (rsColumnDimension k)) := by
          gcongr
        have hrowdim : rsColumnDimension k + rsRowDimension k = k + 3 := by
          simp [rsColumnDimension, rsRowDimension]
          omega
        have hcoldim : k / 2 + 2 + rsColumnDimension k = k + 2 := by
          simp [rsColumnDimension]
          omega
        have htarget :
            8 * 2 ^ k +
                2 ^ rsColumnDimension k *
                    (256 * 2 ^ (rsRowDimension k) *
                      16 ^ rsRecursionDepth (rsRowDimension k)) +
                2 ^ (k / 2 + 2) *
                    (256 * 2 ^ (rsColumnDimension k) *
                      16 ^ rsRecursionDepth (rsColumnDimension k)) ≤
              256 * 2 ^ k *
                16 ^ (1 + max (rsRecursionDepth (rsRowDimension k))
                  (rsRecursionDepth (rsColumnDimension k))) := by
          have hrowcombine :
              2 ^ rsColumnDimension k * 2 ^ (rsRowDimension k) = 2 ^ (k + 3) := by
            rw [← Nat.pow_add, hrowdim]
          have hcolcombine :
              2 ^ (k / 2 + 2) * 2 ^ rsColumnDimension k = 2 ^ (k + 2) := by
            rw [← Nat.pow_add, hcoldim]
          have hrowterm :
              2 ^ rsColumnDimension k *
                  (256 * 2 ^ (rsRowDimension k) *
                    16 ^ rsRecursionDepth (rsRowDimension k)) ≤
                2048 * 2 ^ k *
                  16 ^ max (rsRecursionDepth (rsRowDimension k))
                    (rsRecursionDepth (rsColumnDimension k)) := by
            calc
              2 ^ rsColumnDimension k *
                    (256 * 2 ^ (rsRowDimension k) *
                      16 ^ rsRecursionDepth (rsRowDimension k)) =
                  2048 * 2 ^ k * 16 ^ rsRecursionDepth (rsRowDimension k) := by
                    calc
                      2 ^ rsColumnDimension k *
                            (256 * 2 ^ (rsRowDimension k) *
                              16 ^ rsRecursionDepth (rsRowDimension k)) =
                          256 *
                            (2 ^ rsColumnDimension k * 2 ^ (rsRowDimension k)) *
                              16 ^ rsRecursionDepth (rsRowDimension k) := by ring
                      _ = 256 * 2 ^ (k + 3) *
                            16 ^ rsRecursionDepth (rsRowDimension k) := by
                          rw [hrowcombine]
                      _ = 2048 * 2 ^ k *
                            16 ^ rsRecursionDepth (rsRowDimension k) := by
                          rw [pow_add]
                          ring
              _ ≤ 2048 * 2 ^ k *
                    16 ^ max (rsRecursionDepth (rsRowDimension k))
                      (rsRecursionDepth (rsColumnDimension k)) := by
                    gcongr
          have hcolterm :
              2 ^ (k / 2 + 2) *
                  (256 * 2 ^ rsColumnDimension k *
                    16 ^ rsRecursionDepth (rsColumnDimension k)) ≤
                1024 * 2 ^ k *
                  16 ^ max (rsRecursionDepth (rsRowDimension k))
                    (rsRecursionDepth (rsColumnDimension k)) := by
            calc
              2 ^ (k / 2 + 2) *
                    (256 * 2 ^ rsColumnDimension k *
                      16 ^ rsRecursionDepth (rsColumnDimension k)) =
                  1024 * 2 ^ k * 16 ^ rsRecursionDepth (rsColumnDimension k) := by
                    calc
                      2 ^ (k / 2 + 2) *
                            (256 * 2 ^ rsColumnDimension k *
                              16 ^ rsRecursionDepth (rsColumnDimension k)) =
                          256 *
                            (2 ^ (k / 2 + 2) * 2 ^ rsColumnDimension k) *
                              16 ^ rsRecursionDepth (rsColumnDimension k) := by ring
                      _ = 256 * 2 ^ (k + 2) *
                            16 ^ rsRecursionDepth (rsColumnDimension k) := by
                          rw [hcolcombine]
                      _ = 1024 * 2 ^ k *
                            16 ^ rsRecursionDepth (rsColumnDimension k) := by
                          rw [pow_add]
                          ring
              _ ≤ 1024 * 2 ^ k *
                    16 ^ max (rsRecursionDepth (rsRowDimension k))
                      (rsRecursionDepth (rsColumnDimension k)) := by
                    gcongr
          have hbase : 8 * 2 ^ k ≤
              8 * 2 ^ k * 16 ^ max (rsRecursionDepth (rsRowDimension k))
                (rsRecursionDepth (rsColumnDimension k)) := by
            calc
              8 * 2 ^ k = 8 * 2 ^ k * 1 := by ring
              _ ≤ 8 * 2 ^ k *
                    16 ^ max (rsRecursionDepth (rsRowDimension k))
                      (rsRecursionDepth (rsColumnDimension k)) := by
                exact Nat.mul_le_mul_left _ (Left.one_le_pow_of_le (by norm_num) _)
          have hsum := Nat.add_le_add (Nat.add_le_add hbase hrowterm) hcolterm
          calc
            8 * 2 ^ k +
                2 ^ rsColumnDimension k *
                    (256 * 2 ^ (rsRowDimension k) *
                      16 ^ rsRecursionDepth (rsRowDimension k)) +
                2 ^ (k / 2 + 2) *
                    (256 * 2 ^ rsColumnDimension k *
                      16 ^ rsRecursionDepth (rsColumnDimension k)) ≤
                (8 + 2048 + 1024) * 2 ^ k *
                  16 ^ max (rsRecursionDepth (rsRowDimension k))
                    (rsRecursionDepth (rsColumnDimension k)) := by
              convert hsum using 1
              ring
            _ ≤ 4096 * 2 ^ k *
                    16 ^ max (rsRecursionDepth (rsRowDimension k))
                      (rsRecursionDepth (rsColumnDimension k)) := by
              gcongr
              norm_num
            _ = 256 * 2 ^ k *
                  16 ^ (1 + max (rsRecursionDepth (rsRowDimension k))
                    (rsRecursionDepth (rsColumnDimension k))) := by
              have hs : 1 + max (rsRecursionDepth (rsRowDimension k))
                    (rsRecursionDepth (rsColumnDimension k)) =
                  max (rsRecursionDepth (rsRowDimension k))
                    (rsRecursionDepth (rsColumnDimension k)) + 1 := by omega
              rw [hs, Nat.pow_succ]
              ring
        exact hterm.trans htarget

/-- Proposition 6.9's proof-size bound: for `k > 6`,
`rsProofSizeBound k ≤ 4096 · 2^k · (k - 6)^4`, obtained from `rsProofSizeBound_le_exp_depth` and
the logarithmic bound on the recursion depth. -/
theorem rsProofSizeBound_le_two_pow_mul_poly (k : ℕ) (hk : 6 < k) :
    rsProofSizeBound k ≤ 4096 * 2 ^ k * (k - 6) ^ 4 := by
  have hexp := rsProofSizeBound_le_exp_depth k
  have hdepth := rsRecursionDepth_pow_sub_one_le k hk
  have hdepthpos : 1 ≤ rsRecursionDepth k := by
    rw [rsRecursionDepth_of_gt_six k hk]
    omega
  have hpow : 16 ^ rsRecursionDepth k ≤ 16 * (k - 6) ^ 4 := by
    have hstep : 16 ^ rsRecursionDepth k =
        16 * 16 ^ (rsRecursionDepth k - 1) := by
      calc
        16 ^ rsRecursionDepth k =
            16 ^ (1 + (rsRecursionDepth k - 1)) := by
              congr 1
              omega
        _ = 16 ^ 1 * 16 ^ (rsRecursionDepth k - 1) := by
          rw [Nat.pow_add]
        _ = 16 * 16 ^ (rsRecursionDepth k - 1) := by norm_num
    have hpow_four : 16 ^ (rsRecursionDepth k - 1) =
        (2 ^ (rsRecursionDepth k - 1)) ^ 4 := by
      calc
        16 ^ (rsRecursionDepth k - 1) =
            (2 ^ 4) ^ (rsRecursionDepth k - 1) := by norm_num
        _ = 2 ^ (4 * (rsRecursionDepth k - 1)) := by rw [pow_mul]
        _ = 2 ^ ((rsRecursionDepth k - 1) * 4) := by rw [Nat.mul_comm]
        _ = (2 ^ (rsRecursionDepth k - 1)) ^ 4 := by rw [pow_mul]
    rw [hstep, hpow_four]
    gcongr
  calc
    rsProofSizeBound k ≤
        256 * 2 ^ k * 16 ^ rsRecursionDepth k := hexp
    _ ≤ 256 * 2 ^ k * (16 * (k - 6) ^ 4) := by
      gcongr
    _ = 4096 * 2 ^ k * (k - 6) ^ 4 := by ring

/-- An additive subgroup isomorphic to `(ZMod 2)^n` has `2^n` elements. -/
theorem addSubgroup_card_eq_pow_of_binaryAddEquiv
    {G : Type*} [AddGroup G] [Fintype G]
    (S : AddSubgroup G) [Fintype S] (n : ℕ)
    (e : (Fin n → ZMod 2) ≃+ S) :
    Fintype.card S = 2 ^ n := by
  calc
    Fintype.card S = Fintype.card (Fin n → ZMod 2) :=
      (Fintype.card_congr e.toEquiv).symm
    _ = 2 ^ n := by simp

/-- The arithmetic step of the proof-size induction: if `X` is at most the one-step recurrence
evaluated at child bounds `Brow`, `Bcol` that are themselves at most `rsProofSizeBound` of the
child dimensions, then `X ≤ rsProofSizeBound k`. -/
theorem rsProofSizeBound_step
    (k X Brow Bcol : ℕ) (hk : 6 < k)
    (hX : X ≤
      8 * 2 ^ (k / 2) * 2 ^ ((k + 1) / 2) +
        2 ^ ((k + 1) / 2) * Brow +
        2 ^ (k / 2 + 2) * Bcol)
    (hrow : Brow ≤ rsProofSizeBound (rsRowDimension k))
    (hcol : Bcol ≤ rsProofSizeBound (rsColumnDimension k)) :
    X ≤ rsProofSizeBound k := by
  have hsplit : k / 2 + (k + 1) / 2 = k := by omega
  calc
    X ≤
        8 * 2 ^ (k / 2) * 2 ^ ((k + 1) / 2) +
          2 ^ ((k + 1) / 2) * Brow +
          2 ^ (k / 2 + 2) * Bcol := hX
    _ ≤
        8 * 2 ^ (k / 2) * 2 ^ ((k + 1) / 2) +
          2 ^ ((k + 1) / 2) * rsProofSizeBound (rsRowDimension k) +
          2 ^ (k / 2 + 2) * rsProofSizeBound (rsColumnDimension k) := by
      gcongr
    _ = rsProofSizeBound k := by
      rw [rsProofSizeBound_of_gt_six k hk]
      simp only [rsColumnDimension]
      have hpow : 2 ^ (k / 2) * 2 ^ ((k + 1) / 2) = 2 ^ k := by
        rw [← Nat.pow_add, hsplit]
      rw [mul_assoc, hpow]

/-- One step of the proof-size recurrence for the structured proof: if `|L₀| = 2^(k/2)`,
`|L₁| = 2^((k+1)/2)`, `|L₀''| = 2^(k/2 + 2)`, and every row and column child proof is within
`rsProofSizeBound` of its dimension, then the structured proof index has at most
`rsProofSizeBound k` elements (`k > 6`). -/
theorem structuredProofIndex_card_le_rsProofSizeBound_step
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (k : ℕ) (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    [Fintype L1] [Fintype L00]
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (hcard0 : Fintype.card L0 = 2 ^ (k / 2))
    (hcard1 : Fintype.card L1 = 2 ^ ((k + 1) / 2))
    (hcard00 : Fintype.card L00 = 2 ^ (k / 2 + 2))
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (hrow : ∀ β : L1,
      Fintype.card (RowIndex β) ≤ rsProofSizeBound (rsRowDimension k))
    (hcol : ∀ α : L00,
      Fintype.card (ColumnIndex α) ≤ rsProofSizeBound (rsColumnDimension k))
    (hk : 6 < k) :
    Fintype.card (structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex) ≤
      rsProofSizeBound k := by
  have h0card : Fintype.card L0 = 2 ^ (k / 2) :=
    hcard0
  have h1card : Fintype.card L1 = 2 ^ ((k + 1) / 2) :=
    hcard1
  have h00card : Fintype.card L00 = 2 ^ (k / 2 + 2) :=
    hcard00
  have hstep := structuredProofIndex_card_le_eight_mul_card_L0_mul_card_L1
    L0 L1 L00 extra RowIndex ColumnIndex hL0 hdisj u v hL00 hu hv hextra
      (rsProofSizeBound (rsRowDimension k))
      (rsProofSizeBound (rsColumnDimension k)) hrow hcol
  apply rsProofSizeBound_step k
    (Fintype.card (structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex))
    (rsProofSizeBound (rsRowDimension k))
    (rsProofSizeBound (rsColumnDimension k)) hk ?_ le_rfl le_rfl
  simpa [h0card, h1card, h00card, rsColumnDimension] using hstep

end
end
end PCP.BenSassonSudan
