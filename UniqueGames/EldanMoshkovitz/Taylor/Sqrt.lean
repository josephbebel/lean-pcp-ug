import UniqueGames.EldanMoshkovitz.Taylor.InverseSqrt

/-!
# Polynomial approximation of `√(1 − ρ²)` up to the endpoints

Multiplying the polynomial approximation `p` of `(1 − ρ²)^{-1/2}` from
`exists_invSqrtMaxOneSubSq_polynomial_remainder` by `1 − ρ²` cancels its singularity at
`ρ = ±1`.  This gives the scalar Taylor bounds for `√(1 − ρ²)` used in the `h₂` term of
Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*:
an absolute remainder `O_M(|ρ|^{2M})` and a relative one `O_M(|ρ|^{2M} √(1 − ρ²))`.
-/

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- There are a polynomial `q` of degree `≤ 2M + 2` and `C ≥ 0` with
`|√(1 − ρ²) − q(ρ)| ≤ 2C |ρ|^{2M}` for all `ρ² ≤ 1`, including the endpoints `ρ = ±1`. -/
theorem exists_sqrtMaxOneSubSq_polynomial_remainder (M : ℕ) :
    ∃ q : Polynomial ℝ, ∃ C : ℝ, 0 ≤ C ∧ q.natDegree ≤ 2 * M + 2 ∧
      ∀ ρ : ℝ, ρ ^ 2 ≤ 1 →
        |Real.sqrt (max (1 - ρ ^ 2) 0) - q.eval ρ| ≤
          2 * C * |ρ| ^ (2 * M) := by
  obtain ⟨p, C, hC, hpdeg, hrem⟩ :=
    exists_invSqrtMaxOneSubSq_polynomial_remainder M
  let q : Polynomial ℝ := ((1 : Polynomial ℝ) - Polynomial.X ^ 2) * p
  have hqdeg : q.natDegree ≤ 2 * M + 2 := by
    have hquad : ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree ≤ 2 := by
      exact le_trans
        (Polynomial.natDegree_sub_le (1 : Polynomial ℝ) (Polynomial.X ^ 2))
        (by simp)
    calc
      q.natDegree ≤ ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree +
          p.natDegree := by
        exact Polynomial.natDegree_mul_le
      _ ≤ 2 + 2 * M := by
        omega
      _ = 2 * M + 2 := by omega
  refine ⟨q, C, hC, hqdeg, ?_⟩
  intro ρ hρ
  let u : ℝ := max (1 - ρ ^ 2) 0
  have hu : 0 ≤ u := by dsimp [u]; exact le_max_right _ _
  have hu_one : u ≤ 1 := by
    dsimp [u]
    rw [max_eq_left (sub_nonneg.mpr hρ)]
    nlinarith [sq_nonneg ρ]
  have hsqrt_one : Real.sqrt u ≤ 1 := by
    nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg u]
  have husqrtinv : u * (Real.sqrt u)⁻¹ = Real.sqrt u := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hsqrt0 : Real.sqrt u ≠ 0 := by
        exact ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne hu (Ne.symm hu0)))
      rw [inv_eq_one_div, mul_one_div]
      apply (div_eq_iff hsqrt0).2
      nlinarith [Real.sq_sqrt hu]
  have hqeval : q.eval ρ = u * p.eval ρ := by
    dsimp [q, u]
    rw [max_eq_left (sub_nonneg.mpr hρ)]
    simp
  have hbase := hrem ρ hρ
  change |(Real.sqrt u)⁻¹ - p.eval ρ| ≤
    C * |ρ| ^ (2 * M) * ((Real.sqrt u)⁻¹ + 1) at hbase
  have hid : Real.sqrt u - u * p.eval ρ =
      u * ((Real.sqrt u)⁻¹ - p.eval ρ) := by
    rw [mul_sub, husqrtinv]
  calc
    |Real.sqrt u - q.eval ρ| =
        u * |(Real.sqrt u)⁻¹ - p.eval ρ| := by
      rw [hqeval, hid, abs_mul, abs_of_nonneg hu]
    _ ≤ u * (C * |ρ| ^ (2 * M) * ((Real.sqrt u)⁻¹ + 1)) :=
      mul_le_mul_of_nonneg_left hbase hu
    _ = C * |ρ| ^ (2 * M) * (Real.sqrt u + u) := by
      calc
        u * (C * |ρ| ^ (2 * M) * ((Real.sqrt u)⁻¹ + 1)) =
            C * |ρ| ^ (2 * M) *
              (u * (Real.sqrt u)⁻¹ + u) := by ring
        _ = _ := by rw [husqrtinv]
    _ ≤ 2 * C * |ρ| ^ (2 * M) := by
      have hsum : Real.sqrt u + u ≤ 2 := by linarith
      have hfactor : 0 ≤ C * |ρ| ^ (2 * M) := by positivity
      nlinarith

/-- There are a polynomial `q` of degree `≤ 2M + 2` and `D > 0` with
`|δ − q(ρ)| ≤ D |ρ|^{2M} δ` for all `ρ² ≤ 1`, where `δ = √(1 − ρ²)`.  Because the remainder
carries the factor `δ`, it vanishes at the endpoints `ρ = ±1`. -/
theorem exists_sqrtMaxOneSubSq_polynomial_relative_remainder (M : ℕ) :
    ∃ q : Polynomial ℝ, ∃ D : ℝ, 0 < D ∧ q.natDegree ≤ 2 * M + 2 ∧
      ∀ ρ : ℝ, ρ ^ 2 ≤ 1 →
        let δ := Real.sqrt (max (1 - ρ ^ 2) 0)
        |δ - q.eval ρ| ≤ D * |ρ| ^ (2 * M) * δ := by
  obtain ⟨p, C, hC, hpdeg, hrem⟩ :=
    exists_invSqrtMaxOneSubSq_polynomial_remainder M
  let q : Polynomial ℝ := ((1 : Polynomial ℝ) - Polynomial.X ^ 2) * p
  let D : ℝ := 2 * (C + 1)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hqdeg : q.natDegree ≤ 2 * M + 2 := by
    dsimp [q]
    calc
      (((1 : Polynomial ℝ) - Polynomial.X ^ 2) * p).natDegree ≤
          ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree + p.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 2 + 2 * M := by
        have hquad : ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree ≤ 2 := by
          exact le_trans
            (Polynomial.natDegree_sub_le (1 : Polynomial ℝ) (Polynomial.X ^ 2))
            (by simp)
        omega
      _ = 2 * M + 2 := by omega
  refine ⟨q, D, hD, hqdeg, ?_⟩
  intro ρ hρ
  let δ : ℝ := Real.sqrt (max (1 - ρ ^ 2) 0)
  change |δ - q.eval ρ| ≤ D * |ρ| ^ (2 * M) * δ
  have hbase : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr hρ
  have hmax : max (1 - ρ ^ 2) 0 = 1 - ρ ^ 2 := max_eq_left hbase
  have hδnonneg : 0 ≤ δ := Real.sqrt_nonneg _
  have hδsq : δ ^ 2 = 1 - ρ ^ 2 := by
    dsimp [δ]
    rw [hmax, Real.sq_sqrt hbase]
  have hδle : δ ≤ 1 := by
    nlinarith [sq_nonneg ρ]
  have hqeval : q.eval ρ = δ ^ 2 * p.eval ρ := by
    dsimp [q]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, hδsq]
  by_cases hδzero : δ = 0
  · rw [hδzero] at hqeval ⊢
    simp at hqeval
    rw [hqeval]
    simp
  · have hidentity :
        δ - q.eval ρ = δ ^ 2 * (δ⁻¹ - p.eval ρ) := by
      rw [hqeval]
      field_simp
    have habs :
        |δ - q.eval ρ| = δ ^ 2 * |δ⁻¹ - p.eval ρ| := by
      rw [hidentity, abs_mul, abs_of_nonneg (sq_nonneg δ)]
    rw [habs]
    calc
      δ ^ 2 * |δ⁻¹ - p.eval ρ| ≤
          δ ^ 2 * (C * |ρ| ^ (2 * M) * (δ⁻¹ + 1)) := by
        gcongr
        simpa [δ] using hrem ρ hρ
      _ = C * |ρ| ^ (2 * M) * (δ + δ ^ 2) := by
        field_simp
      _ ≤ C * |ρ| ^ (2 * M) * (2 * δ) := by
        gcongr
        nlinarith [sq_nonneg δ]
      _ ≤ D * |ρ| ^ (2 * M) * δ := by
        dsimp [D]
        have hpow : 0 ≤ |ρ| ^ (2 * M) := pow_nonneg (abs_nonneg ρ) _
        nlinarith

end

end UniqueGames.EldanMoshkovitz
