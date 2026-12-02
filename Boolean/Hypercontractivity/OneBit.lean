import Boolean.Fourier.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The one-bit Bonami–Beckner inequality

The `Lᵖ` norm `LpNorm` on the uniform cube, and the sharp `2 → 4` hypercontractive inequality
`‖T_ρ f‖₄ ≤ ‖f‖₂` for `3ρ² ≤ 1` on the two-point space.
-/

namespace Boolean.Cube
noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Lᵖ norm with respect to the uniform measure: `‖f‖_p = (𝔼[|f|^p])^{1/p}`. -/
noncomputable def LpNorm (p : ℝ) (f : Ω ι → ℝ) : ℝ :=
  (avg (fun x => |f x| ^ p)) ^ (1 / p)

/-! ### One-bit `2 → 4` hypercontractivity for `ρ² ≤ 1/3`

The sharp `2 → 4` hypercontractive inequality on the two-point space, the base case for
tensorization to the full cube.
-/

section OneBit

/-- The one-bit Boolean space `{0,1}` as functions `PUnit → Bool`. -/
abbrev Ω₁ := Ω PUnit

@[simp] lemma card_Ω_onebit : Fintype.card (Ω₁) = 2 := by
  -- Functions PUnit → Bool are just constants, so there are two.
  simp [Ω₁, Ω, Fintype.card_bool]

/-- The "true" point of the one-bit space. -/
@[simp] def xT : Ω₁ := fun _ => true

/-- The "false" point of the one-bit space. -/
@[simp] def xF : Ω₁ := fun _ => false

/-- Flip the single bit in `Ω₁`. -/
@[simp] def flip1 (x : Ω₁) : Ω₁ := fun _ => !(x ⟨⟩)

lemma flip1_xT : flip1 xT = xF := by ext u; simp [xT, flip1]
lemma flip1_xF : flip1 xF = xT := by ext u; simp [xF, flip1]

/-- On the one-bit space, the average equals the arithmetic mean of the two values. -/
lemma avg_onebit (g : Ω₁ → ℝ) : avg g = (g xT + g xF) / 2 := by
  unfold avg
  have h_card : Fintype.card Ω₁ = 2 := card_Ω_onebit
  rw [h_card]
  -- Show that the sum over Ω₁ equals g xT + g xF
  have h_univ : (Finset.univ : Finset Ω₁) = {xT, xF} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    -- Any element of Ω₁ is either xT or xF
    have : x = xT ∨ x = xF := by
      cases hx : x ⟨⟩ <;> [right; left]
      · ext u; simp [xF]; exact hx
      · ext u; simp [xT]; exact hx
    exact this
  have h_neq : xT ≠ xF := by
    intro h
    have : (xT ⟨⟩ : Bool) = xF ⟨⟩ := congrFun h ⟨⟩
    simp [xT, xF] at this
  calc (1 : ℝ) / 2 * ∑ x : Ω₁, g x
      = (1 : ℝ) / 2 * ∑ x ∈ (Finset.univ : Finset Ω₁), g x := by simp
    _ = (1 : ℝ) / 2 * ∑ x ∈ {xT, xF}, g x := by rw [h_univ]
    _ = (1 : ℝ) / 2 * (g xT + g xF) := by
        congr 1
        have h_not_mem : xT ∉ ({xF} : Finset Ω₁) := by
          intro h
          simp at h
          exact h_neq h
        rw [Finset.sum_insert h_not_mem]
        simp [Finset.sum_singleton]
    _ = (g xT + g xF) / 2 := by ring

/-- One-bit noise operator in "value mixing" form:
`(T_ρ f)(x) = ((1+ρ)/2) f(x) + ((1-ρ)/2) f(flip1 x)`. -/
noncomputable def Tρ₁ (ρ : ℝ) (f : Ω₁ → ℝ) : Ω₁ → ℝ :=
  fun x => ((1 + ρ) / 2) * f x + ((1 - ρ) / 2) * f (flip1 x)

@[simp] lemma Tρ₁_xT (ρ : ℝ) (f : Ω₁ → ℝ) :
  Tρ₁ ρ f xT = ((1 + ρ) / 2) * f xT + ((1 - ρ) / 2) * f xF := by
  simp [Tρ₁, flip1_xT]

@[simp] lemma Tρ₁_xF (ρ : ℝ) (f : Ω₁ → ℝ) :
  Tρ₁ ρ f xF = ((1 + ρ) / 2) * f xF + ((1 - ρ) / 2) * f xT := by
  simp [Tρ₁, flip1_xF]

/-- **Bonami–Beckner `2 → 4` hypercontractivity on the two-point space.**
If `3ρ² ≤ 1` (equivalently `|ρ| ≤ 1/√3`), then `‖T_ρ f‖₄ ≤ ‖f‖₂`. -/
theorem bonami_two_point_2to4 (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (f : Ω₁ → ℝ) :
    LpNorm 4 (Tρ₁ ρ f) ≤ LpNorm 2 f := by
  classical
  set a := f xT
  set b := f xF
  have h_avg4 :
      avg (fun x => |Tρ₁ ρ f x| ^ 4)
        = (|Tρ₁ ρ f xT| ^ 4 + |Tρ₁ ρ f xF| ^ 4) / 2 := by
    simp [avg_onebit, add_comm]
  have h_avg2 :
      avg (fun x => |f x| ^ 2) = (|a| ^ 2 + |b| ^ 2) / 2 := by
    simp [a, b, avg_onebit]
  -- put the mixed values in the “α ± ρ t” form
  have hTxT :
      Tρ₁ ρ f xT = ((a + b) / 2) + ρ * ((a - b) / 2) := by
    have : ((1 + ρ) / 2) * a + ((1 - ρ) / 2) * b
            = ((a + b) / 2) + ρ * ((a - b) / 2) := by ring
    simpa [a, b, Tρ₁_xT] using this
  have hTxF :
      Tρ₁ ρ f xF = ((a + b) / 2) - ρ * ((a - b) / 2) := by
    have : ((1 + ρ) / 2) * b + ((1 - ρ) / 2) * a
            = ((a + b) / 2) - ρ * ((a - b) / 2) := by ring
    simpa [a, b, Tρ₁_xF, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  -- work with α := (a+b)/2 and t := (a-b)/2
  set α := (a + b) / 2
  set t := (a - b) / 2
  have hLHS :
      (|Tρ₁ ρ f xT| ^ 4 + |Tρ₁ ρ f xF| ^ 4) / 2
        = ( (α + ρ * t) ^ 4 + (α - ρ * t) ^ 4 ) / 2 := by
    -- the fourth power is even, so the absolute values can be dropped
    have : |α + ρ * t| ^ 4 = (α + ρ * t) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    have : |α - ρ * t| ^ 4 = (α - ρ * t) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    simpa [hTxT, hTxF, this]
  -- (α+ρt)^4 + (α-ρt)^4 = 2(α^4 + 6 α^2 ρ^2 t^2 + ρ^4 t^4)
  have hpoly :
      (α + ρ * t) ^ 4 + (α - ρ * t) ^ 4
        = 2 * (α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4)) := by
    ring
  -- Also (|a|^2+|b|^2)/2 = α^2 + t^2, so RHS target is (α^2 + t^2)^2
  have hRHS :
      ((|a| ^ 2 + |b| ^ 2) / 2) ^ 2 = (α ^ 2 + t ^ 2) ^ 2 := by
    have : (|a| : ℝ)^2 = a^2 := by simp [pow_two]
    have : (|b| : ℝ)^2 = b^2 := by simp [pow_two]
    have hαt : α^2 + t^2 = (a^2 + b^2) / 2 := by
      have : 2 * (α^2 + t^2) = a^2 + b^2 := by ring
      have : (α^2 + t^2) * 2 = a^2 + b^2 := by rw [mul_comm]; exact this
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      exact (eq_div_iff_mul_eq h2).mpr this
    simp [this, hαt]
  -- Reduce inequality to: α^4 + 6ρ² α² t² + ρ⁴ t⁴ ≤ α^4 + 2 α² t² + t⁴
  have step :
      α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4)
        ≤ α ^ 4 + 2 * α^2 * t^2 + t^4 := by
    -- coefficients are nonpositive under 3ρ² ≤ 1
    have hA : 6 * ρ^2 - 2 ≤ 0 := by
      have : 6 * ρ^2 ≤ 2 := by
        have : 3 * ρ^2 ≤ 1 := hρ
        nlinarith
      nlinarith
    have hB : ρ^4 - 1 ≤ 0 := by
      -- From 3ρ² ≤ 1 we get ρ² ≤ 1, hence ρ⁴ ≤ 1.
      have hρ2 : ρ^2 ≤ 1 := by
        have h1 : ρ^2 ≤ (1 : ℝ) / 3 := by
          have : 3 * ρ^2 ≤ 1 := hρ
          nlinarith
        have h2 : (1 : ℝ) / 3 ≤ 1 := by norm_num
        exact le_trans h1 h2
      have hnonneg : 0 ≤ ρ^2 := sq_nonneg ρ
      have hρ4 : ρ^4 ≤ 1 := by
        have : ρ^4 = (ρ^2) * (ρ^2) := by ring
        rw [this]
        have : (1 : ℝ) = 1 * 1 := by ring
        rw [this]
        exact mul_self_le_mul_self hnonneg hρ2
      linarith
    have hαt_nonneg : 0 ≤ α^2 * t^2 := by
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have ht4_nonneg : 0 ≤ t^4 := by
      have : t^4 = (t^2)^2 := by ring
      rw [this]
      exact sq_nonneg _
    -- rewrite LHS-RHS as (6ρ²-2) α² t² + (ρ⁴-1) t⁴ ≤ 0
    have : α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4)
            - (α ^ 4 + 2 * α^2 * t^2 + t^4)
            ≤ 0 := by
      have : (α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4))
              - (α ^ 4 + 2 * α^2 * t^2 + t^4)
              = (6 * ρ^2 - 2) * (α^2 * t^2) + (ρ^4 - 1) * t^4 := by ring
      have h1 : (6 * ρ^2 - 2) * (α^2 * t^2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hA hαt_nonneg
      have h2 : (ρ^4 - 1) * t^4 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hB ht4_nonneg
      simpa [this] using add_nonpos h1 h2
    have hnonneg_rhs : 0 ≤ α ^ 4 + 2 * α^2 * t^2 + t^4 := by
      have : 0 ≤ (α^2 + t^2)^2 := by exact sq_nonneg _
      have : (α^2 + t^2)^2 = α^4 + 2 * α^2 * t^2 + t^4 := by ring
      linarith
    exact le_of_sub_nonpos this
  -- Turn the polynomial comparison into the Lᵖ inequality
  have main_pow :
      (|Tρ₁ ρ f xT| ^ 4 + |Tρ₁ ρ f xF| ^ 4) / 2
        ≤ ((|a| ^ 2 + |b| ^ 2) / 2) ^ 2 := by
    calc (|Tρ₁ ρ f xT| ^ 4 + |Tρ₁ ρ f xF| ^ 4) / 2
        = ((α + ρ * t) ^ 4 + (α - ρ * t) ^ 4) / 2 := hLHS
      _ = (2 * (α ^ 4 + 6 * α ^ 2 * (ρ ^ 2 * t ^ 2) + ρ ^ 4 * t ^ 4)) / 2 := by rw [hpoly]
      _ = α ^ 4 + 6 * α ^ 2 * (ρ ^ 2 * t ^ 2) + ρ ^ 4 * t ^ 4 := by ring
      _ ≤ α ^ 4 + 2 * α ^ 2 * t ^ 2 + t ^ 4 := step
      _ = (α ^ 2 + t ^ 2) ^ 2 := by ring
      _ = ((|a| ^ 2 + |b| ^ 2) / 2) ^ 2 := hRHS.symm
  -- Convert to norms: square both sides (via `sqrt_le_iff`) to get `‖·‖₄ ≤ ‖·‖₂`
  have nonnegL : 0 ≤ (|Tρ₁ ρ f xT| ^ 4 + |Tρ₁ ρ f xF| ^ 4) / 2 := by
    have h1 : 0 ≤ |Tρ₁ ρ f xT| ^ 4 := pow_nonneg (abs_nonneg _) 4
    have h2 : 0 ≤ |Tρ₁ ρ f xF| ^ 4 := pow_nonneg (abs_nonneg _) 4
    nlinarith [h1, h2]
  have nonnegR : 0 ≤ ((|a| ^ 2 + |b| ^ 2) / 2) := by
    nlinarith [pow_two_nonneg a, pow_two_nonneg b]
  -- `LpNorm 4` squared is `sqrt (avg |·|^4)`, `LpNorm 2` squared is `avg |·|^2`
  have hsq : (LpNorm 4 (Tρ₁ ρ f)) ^ 2 ≤ (LpNorm 2 f) ^ 2 := by
    have hL : avg (fun x => |Tρ₁ ρ f x| ^ 4) ≤ (avg (fun x => |f x| ^ 2)) ^ 2 := by
      rw [h_avg4, h_avg2]
      exact main_pow
    have hb : 0 ≤ avg (fun x : Ω₁ => |f x| ^ 2) := by
      unfold avg
      apply mul_nonneg
      · apply div_nonneg
        · norm_num
        · exact Nat.cast_nonneg _
      · exact Finset.sum_nonneg (fun x _ => pow_nonneg (abs_nonneg _) 2)
    have hsqrt : Real.sqrt (avg (fun x => |Tρ₁ ρ f x| ^ 4)) ≤ avg (fun x => |f x| ^ 2) := by
      rw [Real.sqrt_le_iff]
      constructor
      · exact hb
      · exact hL
    -- LpNorm 4 squared: ((avg |·|^4)^(1/4))^2 = (avg |·|^4)^(1/2) = sqrt(avg |·|^4)
    -- LpNorm 2 squared: ((avg |·|^2)^(1/2))^2 = avg |·|^2
    unfold LpNorm
    have h4_sq : ((avg (fun x => |Tρ₁ ρ f x| ^ (4 : ℝ))) ^ ((1 : ℝ) / 4)) ^ 2
                  = (avg (fun x => |Tρ₁ ρ f x| ^ (4 : ℝ))) ^ ((1 : ℝ) / 2) := by
      have : (2 : ℝ) * ((1 : ℝ) / 4) = (1 : ℝ) / 2 := by norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by apply mul_nonneg; apply div_nonneg; norm_num; exact Nat.cast_nonneg _; apply Finset.sum_nonneg; intro x _; exact Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1
      norm_num
    have h2_sq : ((avg (fun x => |f x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2)) ^ 2
                  = avg (fun x => |f x| ^ (2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by apply mul_nonneg; apply div_nonneg; norm_num; exact Nat.cast_nonneg _; apply Finset.sum_nonneg; intro x _; exact Real.rpow_nonneg (abs_nonneg _) _)]
      have hmul : (1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 := by norm_num
      rw [hmul, Real.rpow_one]
    rw [h4_sq, h2_sq]
    have : (avg (fun x => |Tρ₁ ρ f x| ^ (4 : ℝ))) ^ ((1 : ℝ) / 2)
            = Real.sqrt (avg (fun x => |Tρ₁ ρ f x| ^ (4 : ℝ))) := by
      rw [Real.sqrt_eq_rpow]
    rw [this]
    have h4_nat_real : avg (fun x => |Tρ₁ ρ f x| ^ 4)
                        = avg (fun x => |Tρ₁ ρ f x| ^ (4 : ℝ)) := by
      congr; ext x
      norm_cast
    have h2_nat_real : avg (fun x => |f x| ^ 2)
                        = avg (fun x => |f x| ^ (2 : ℝ)) := by
      congr; ext x
      norm_cast
    rw [← h4_nat_real, ← h2_nat_real]
    exact hsqrt
  have hnonnegL : 0 ≤ LpNorm 4 (Tρ₁ ρ f) := by
    unfold LpNorm
    have : 0 ≤ avg (fun x => |Tρ₁ ρ f x| ^ (4 : ℝ)) := by
      unfold avg
      apply mul_nonneg
      · apply div_nonneg
        · norm_num
        · exact Nat.cast_nonneg _
      · apply Finset.sum_nonneg
        intro x _
        exact Real.rpow_nonneg (abs_nonneg _) _
    exact Real.rpow_nonneg this _
  have hnonnegR : 0 ≤ LpNorm 2 f := by
    unfold LpNorm
    have : 0 ≤ avg (fun x => |f x| ^ (2 : ℝ)) := by
      unfold avg
      apply mul_nonneg
      · apply div_nonneg
        · norm_num
        · exact Nat.cast_nonneg _
      · apply Finset.sum_nonneg
        intro x _
        exact Real.rpow_nonneg (abs_nonneg _) _
    exact Real.rpow_nonneg this _
  by_cases hz : LpNorm 2 f = 0
  · rw [hz] at hsq ⊢
    simp only [sq, zero_mul] at hsq
    have : LpNorm 4 (Tρ₁ ρ f) * LpNorm 4 (Tρ₁ ρ f) = 0 := le_antisymm hsq (mul_self_nonneg _)
    exact le_of_eq (mul_self_eq_zero.mp this)
  · have : |LpNorm 4 (Tρ₁ ρ f)| ≤ |LpNorm 2 f| := sq_le_sq.mp hsq
    simp only [abs_of_nonneg hnonnegL, abs_of_nonneg hnonnegR] at this
    exact this

end OneBit

end
end Boolean.Cube
