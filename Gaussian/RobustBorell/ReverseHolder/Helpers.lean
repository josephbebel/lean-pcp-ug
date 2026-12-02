import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace Gaussian.RobustBorell

open Real _root_.MeasureTheory

open Classical

/-!
# Reverse-Hölder inequality

The reverse-Hölder inequality used in the derivative lower bound for the one-function robust
Borell inequality of Mossel–Neeman, *Robust optimality of Gaussian noise stability*.

For `0 < r < 1`, set `β = r/(1-r)`. For nonnegative `G` and a.e. positive `W`,

`E[G^r] ≤ (E[W*G])^r * (E[W^{-β}])^(1-r)`.

This comes from Hölder applied to `f = (W*G)^r` and `g = W^{-r}` with conjugate exponents
`p = 1/r` and `q = 1/(1-r)`. The file also proves the rearranged lower bound on `E[W*G]`, and a
version in which `E[W^{-β}]` is replaced by an upper bound `D`.
-/

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Reverse Hölder: for `0 < r < 1`, `G ≥ 0` and `W > 0` a.e., with `(W*G)^r ∈ L^{1/r}` and
`W^{-r} ∈ L^{1/(1-r)}`, `∫ G^r ≤ (∫ W*G)^r * (∫ W^{-r/(1-r)})^(1-r)`. -/
lemma reverse_holder_integral_aux
    {W G : α → ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hW_pos : 0 ≤ᵐ[μ] W) (hG_nonneg : 0 ≤ᵐ[μ] G)
    (hW_ne0 : ∀ᵐ x ∂μ, W x ≠ 0)
    (h_memlp_f : MemLp (fun x => (W x * G x) ^ r) (ENNReal.ofReal (1 / r)) μ)
    (h_memlp_g : MemLp (fun x => (W x) ^ (-r)) (ENNReal.ofReal (1 / (1 - r))) μ) :
    (∫ x, (G x) ^ r ∂μ)
      ≤ (∫ x, W x * G x ∂μ) ^ r * (∫ x, (W x) ^ (-(r / (1 - r))) ∂μ) ^ (1 - r) := by
  -- Define the conjugate exponents p and q.
  let p : ℝ := 1 / r
  let q : ℝ := 1 / (1 - r)
  have hp1 : 1 < p := by
    have hdivpos : 0 < 1 / r := one_div_pos.2 hr0
    have hmul : (r : ℝ) * (1 / r) < 1 * (1 / r) := by
      nlinarith
    have : (1 : ℝ) < 1 / r := by simpa [mul_assoc, hr0.ne', one_div] using hmul
    simpa [p] using this
  have hq1 : 1 < q := by
    have h1r_pos : 0 < 1 - r := sub_pos.2 hr1
    have hdivpos : 0 < 1 / (1 - r) := one_div_pos.2 h1r_pos
    have hmul : (1 - r : ℝ) * (1 / (1 - r)) < 1 * (1 / (1 - r)) :=
      by nlinarith [sub_lt_self (1 : ℝ) hr0, hdivpos]
    have : (1 : ℝ) < 1 / (1 - r) := by
      simpa [mul_assoc, h1r_pos.ne', one_div] using hmul
    simpa [q] using this
  have hpq : p.HolderConjugate q := by
    refine (Real.holderConjugate_iff).2 ?_
    refine ⟨hp1, ?_⟩
    have hrne : r ≠ 0 := hr0.ne'
    have h1r_ne : (1 - r) ≠ 0 := (sub_pos.2 hr1).ne'
    -- `p⁻¹ = r` and `q⁻¹ = 1 - r`.
    simp [p, q]

  -- Apply Hölder to f = (W*G)^r and g = W^{-r}.
  let f : α → ℝ := fun x => (W x * G x) ^ r
  let g : α → ℝ := fun x => (W x) ^ (-r)

  have hf_nonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards [hW_pos, hG_nonneg] with x hWx hGx
    have : 0 ≤ W x * G x := mul_nonneg hWx hGx
    exact Real.rpow_nonneg this r
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [hW_pos] with x hWx
    exact Real.rpow_nonneg hWx (-r)

  have h_holder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq hf_nonneg hg_nonneg
      (by simpa [f, p] using h_memlp_f) (by simpa [g, q] using h_memlp_g)

  -- Rewrite the left side: f*g = G^r a.e.
  have h_lhs : (∫ x, f x * g x ∂μ) = ∫ x, (G x) ^ r ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hW_pos, hG_nonneg, hW_ne0] with x hWx hGx hWne0
    have hWpos : 0 < W x := lt_of_le_of_ne hWx (Ne.symm hWne0)
    have hWG0 : 0 ≤ W x * G x := mul_nonneg hWx hGx
    calc
      f x * g x = (W x * G x) ^ r * (W x) ^ (-r) := by simp [f, g]
      _ = ((W x) ^ r * (G x) ^ r) * (W x) ^ (-r) := by
            simp [Real.mul_rpow hWx hGx]
      _ = (G x) ^ r * ((W x) ^ r * (W x) ^ (-r)) := by ring
      _ = (G x) ^ r * (W x) ^ (r + (-r)) := by
            rw [← Real.rpow_add hWpos]
      _ = (G x) ^ r := by simp

  have h_fp : (∫ x, f x ^ p ∂μ) = ∫ x, W x * G x ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hW_pos, hG_nonneg] with x hWx hGx
    have hWG0 : 0 ≤ W x * G x := mul_nonneg hWx hGx
    -- ( (WG)^r )^p = (WG)^(r*p) = WG
    have hrne : r ≠ 0 := hr0.ne'
    have hrp : r * p = (1 : ℝ) := by simp [p, hrne]
    calc
      f x ^ p = ((W x * G x) ^ r) ^ p := by simp [f]
      _ = (W x * G x) ^ (r * p) := by
            -- `0 ≤ W x * G x` ensures `Real.rpow_mul` is applicable.
            simpa [mul_comm, mul_left_comm, mul_assoc] using (Real.rpow_mul hWG0 r p).symm
      _ = W x * G x := by simp [hrp]

  have h_gq : (∫ x, g x ^ q ∂μ) = ∫ x, (W x) ^ (-(r / (1 - r))) ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hW_pos] with x hWx
    have h1r_ne : (1 - r) ≠ 0 := (sub_pos.2 hr1).ne'
    have hmul : (-r) * q = (-(r / (1 - r)) : ℝ) := by
      simp [q, div_eq_mul_inv, sub_eq_add_neg]
    calc
      g x ^ q = (W x ^ (-r)) ^ q := by simp [g]
      _ = (W x) ^ ((-r) * q) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using (Real.rpow_mul hWx (-r) q).symm
      _ = (W x) ^ (-(r / (1 - r))) := by simp [hmul]

  have hp_inv : (1 / p : ℝ) = r := by
    have hrne : r ≠ 0 := hr0.ne'
    simp [p]
  have hq_inv : (1 / q : ℝ) = 1 - r := by
    have h1r_ne : (1 - r) ≠ 0 := (sub_pos.2 hr1).ne'
    simp [q]

  have h_holder' : (∫ x, (G x) ^ r ∂μ) ≤ (∫ x, W x * G x ∂μ) ^ r *
      (∫ x, (W x) ^ (-(r / (1 - r))) ∂μ) ^ (1 - r) := by
    simpa [h_lhs, h_fp, h_gq, hp_inv, hq_inv] using h_holder
  exact h_holder'

/-- The rearranged form of `reverse_holder_integral_aux`: under the same hypotheses,

`∫ W*G ≥ (∫ G^r)^(1/r) / (∫ W^{-r/(1-r)})^((1-r)/r)`.
-/

lemma reverse_holder_integral_lower_bound
    {W G : α → ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hW_pos : 0 ≤ᵐ[μ] W) (hG_nonneg : 0 ≤ᵐ[μ] G)
    (hW_ne0 : ∀ᵐ x ∂μ, W x ≠ 0)
    (h_memlp_f : MemLp (fun x => (W x * G x) ^ r) (ENNReal.ofReal (1 / r)) μ)
    (h_memlp_g : MemLp (fun x => (W x) ^ (-r)) (ENNReal.ofReal (1 / (1 - r))) μ) :
    (∫ x, W x * G x ∂μ) ≥
      (∫ x, (G x) ^ r ∂μ) ^ (1 / r) /
        (∫ x, (W x) ^ (-(r / (1 - r))) ∂μ) ^ ((1 - r) / r) := by
  have haux :=
    reverse_holder_integral_aux (μ := μ) (W := W) (G := G) (r := r)
      hr0 hr1 hW_pos hG_nonneg hW_ne0 h_memlp_f h_memlp_g

  set A : ℝ := ∫ x, (G x) ^ r ∂μ
  set B : ℝ := ∫ x, W x * G x ∂μ
  set C : ℝ := ∫ x, (W x) ^ (-(r / (1 - r))) ∂μ
  have hA_nonneg : 0 ≤ A := by
    have hnonneg : 0 ≤ᵐ[μ] fun x => (G x) ^ r := by
      filter_upwards [hG_nonneg] with x hGx
      exact Real.rpow_nonneg hGx _
    simpa [A] using MeasureTheory.integral_nonneg_of_ae hnonneg
  have hB_nonneg : 0 ≤ B := by
    have hnonneg : 0 ≤ᵐ[μ] fun x => W x * G x := by
      filter_upwards [hW_pos, hG_nonneg] with x hWx hGx
      exact mul_nonneg hWx hGx
    simpa [B] using MeasureTheory.integral_nonneg_of_ae hnonneg
  have hC_nonneg : 0 ≤ C := by
    have hnonneg : 0 ≤ᵐ[μ] fun x => (W x) ^ (-(r / (1 - r))) := by
      filter_upwards [hW_pos] with x hWx
      exact Real.rpow_nonneg hWx _
    simpa [C] using MeasureTheory.integral_nonneg_of_ae hnonneg

  have hauxABC : A ≤ B ^ r * C ^ (1 - r) := by
    simpa [A, B, C] using haux

  -- Raise both sides to power `r⁻¹` (monotone since `0 < r⁻¹`).
  let p : ℝ := r⁻¹
  have hp0 : 0 ≤ p := inv_nonneg.2 hr0.le
  have hpow :
      A ^ p ≤ (B ^ r * C ^ (1 - r)) ^ p := by
    refine Real.rpow_le_rpow hA_nonneg hauxABC hp0

  -- Simplify RHS: `(x*y)^(1/r) = x^(1/r) * y^(1/r)` and evaluate the pieces.
  have hmul :
      (B ^ r * C ^ (1 - r)) ^ p =
        (B ^ r) ^ p * (C ^ (1 - r)) ^ p := by
    simpa [p, mul_assoc] using
      (Real.mul_rpow (x := B ^ r) (y := C ^ (1 - r)) (z := p)
        (Real.rpow_nonneg hB_nonneg r) (Real.rpow_nonneg hC_nonneg (1 - r)))

  have hB_simp : (B ^ r) ^ p = B := by
    have hrne : r ≠ 0 := hr0.ne'
    calc
      (B ^ r) ^ p = B ^ (r * p) := by
        simpa [p] using (Real.rpow_mul hB_nonneg r p).symm
      _ = B ^ (1 : ℝ) := by
        congr 1
        simp [p, hrne]
      _ = B := by simp

  have hC_simp : (C ^ (1 - r)) ^ p = C ^ ((1 - r) / r) := by
    calc
      (C ^ (1 - r)) ^ p = C ^ ((1 - r) * p) := by
        simpa [p] using (Real.rpow_mul hC_nonneg (1 - r) p).symm
      _ = C ^ ((1 - r) / r) := by
        simp [p, div_eq_mul_inv, mul_comm]

  have hpow' : A ^ p ≤ B * C ^ ((1 - r) / r) := by
    calc
      A ^ p ≤ (B ^ r * C ^ (1 - r)) ^ p := hpow
      _ = (B ^ r) ^ p * (C ^ (1 - r)) ^ p := hmul
      _ = B * C ^ ((1 - r) / r) := by simp [hB_simp, hC_simp]

  -- Divide by `C ^ ((1-r)/r)`. If it is zero, RHS is `0` by `div_zero`.
  set D : ℝ := C ^ ((1 - r) / r)
  have hD_nonneg : 0 ≤ D := by
    simpa [D] using Real.rpow_nonneg hC_nonneg ((1 - r) / r)
  by_cases hD0 : D = 0
  · have : (A ^ p) / D = 0 := by simp [hD0]
    have : 0 ≤ B := hB_nonneg
    simp [A, B, C, D, hD0, this]
  · have hDpos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD0)
    have hdiv : (A ^ p) / D ≤ B := (div_le_iff₀ hDpos).2 (by simpa [D] using hpow')
    simpa [A, B, C, D, ge_iff_le] using hdiv
/-- `reverse_holder_integral_lower_bound` with the weight moment `∫ W^{-r/(1-r)}`, assumed
positive, replaced by an upper bound `D`: `∫ W*G ≥ (∫ G^r)^(1/r) / D^((1-r)/r)`. -/

lemma reverse_holder_integral_lower_bound_of_bound
    {W G : α → ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hW_pos : 0 ≤ᵐ[μ] W) (hG_nonneg : 0 ≤ᵐ[μ] G)
    (hW_ne0 : ∀ᵐ x ∂μ, W x ≠ 0)
    (h_memlp_f : MemLp (fun x => (W x * G x) ^ r) (ENNReal.ofReal (1 / r)) μ)
    (h_memlp_g : MemLp (fun x => (W x) ^ (-r)) (ENNReal.ofReal (1 / (1 - r))) μ)
    (hC_pos : 0 < ∫ x, (W x) ^ (-(r / (1 - r))) ∂μ)
    {D : ℝ} (hC_le : (∫ x, (W x) ^ (-(r / (1 - r))) ∂μ) ≤ D) :
    (∫ x, W x * G x ∂μ) ≥
      (∫ x, (G x) ^ r ∂μ) ^ (1 / r) /
        D ^ ((1 - r) / r) := by
  have hrne : r ≠ 0 := hr0.ne'
  let p : ℝ := r⁻¹
  have hp0 : 0 ≤ p := inv_nonneg.2 hr0.le
  have hbase :=
    reverse_holder_integral_lower_bound (μ := μ) (W := W) (G := G) (r := r)
      hr0 hr1 hW_pos hG_nonneg hW_ne0 h_memlp_f h_memlp_g
  -- `Cpow ≤ Dpow` by monotonicity of `rpow`.
  have hCpow_le :
      (∫ x, (W x) ^ (-(r / (1 - r))) ∂μ) ^ ((1 - r) / r) ≤ D ^ ((1 - r) / r) := by
    refine Real.rpow_le_rpow ?_ hC_le ?_
    · -- the weight moment is nonnegative
      have hnonneg : 0 ≤ᵐ[μ] fun x => (W x) ^ (-(r / (1 - r))) := by
        filter_upwards [hW_pos] with x hWx
        exact Real.rpow_nonneg hWx _
      exact MeasureTheory.integral_nonneg_of_ae hnonneg
    · -- the exponent `(1-r)/r` is nonnegative
      have : 0 ≤ (1 - r) := sub_nonneg.2 hr1.le
      exact div_nonneg this hr0.le
  -- Replace the denominator by the larger `D^((1-r)/r)`: division with a nonnegative numerator
  -- is antitone in a positive denominator.
  have hnum_nonneg : 0 ≤ (∫ x, (G x) ^ r ∂μ) ^ (1 / r) := by
    have hnonneg : 0 ≤ᵐ[μ] fun x => (G x) ^ r := by
      filter_upwards [hG_nonneg] with x hGx
      exact Real.rpow_nonneg hGx _
    have : 0 ≤ ∫ x, (G x) ^ r ∂μ := MeasureTheory.integral_nonneg_of_ae hnonneg
    exact Real.rpow_nonneg this _
  have hCpow_pos :
      0 < (∫ x, (W x) ^ (-(r / (1 - r))) ∂μ) ^ ((1 - r) / r) := by
    simpa using Real.rpow_pos_of_pos hC_pos ((1 - r) / r)
  have hdiv_le :
      (∫ x, (G x) ^ r ∂μ) ^ (1 / r) / D ^ ((1 - r) / r) ≤
        (∫ x, (G x) ^ r ∂μ) ^ (1 / r) /
          (∫ x, (W x) ^ (-(r / (1 - r))) ∂μ) ^ ((1 - r) / r) := by
    -- `a / b ≤ a / c` when `0 ≤ a`, `0 < c`, and `c ≤ b`.
    exact div_le_div_of_nonneg_left hnum_nonneg hCpow_pos hCpow_le
  have := le_trans hdiv_le hbase
  simpa [ge_iff_le] using this

end

end Gaussian.RobustBorell
