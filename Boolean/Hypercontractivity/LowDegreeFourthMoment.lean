import Boolean.Hypercontractivity.Bonami

/-!
# Fourth moments of low-degree functions on the Boolean cube

For a function `f` on the Boolean cube whose Fourier coefficients vanish above level `d`, the
tensorized Bonami inequality `bonami_tensor_q4` (at `ρ = 1/√3`) gives
`E[f⁴] ≤ (3^d E[f²])² = 9^d (E[f²])²`.
-/

namespace Boolean.Cube

open scoped BigOperators
open Classical Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `f` with Fourier coefficients vanishing above level `d`, `E[|f|⁴] ≤ (3^d E[|f|²])²`. -/
lemma avg_abs_pow_four_le_three_pow_two_mul_avg_abs_sq_sq_of_fhat_degree_le
    (f : Ω ι → ℝ) (d : ℕ)
    (hdeg : ∀ S : Finset ι, d < S.card → fhat f S = 0) :
    avg (fun x => |f x| ^ (4 : ℕ))
      ≤ (((3 : ℝ) ^ d) * avg (fun x => (|f x|) ^ (2 : ℕ))) ^ 2 := by
  let ρ : ℝ := Real.sqrt (1 / 3 : ℝ)
  let c : Finset ι → ℝ := fun S => (Real.sqrt 3) ^ S.card * fhat f S
  have hρ : 3 * ρ ^ 2 ≤ 1 := by
    have hρsq : ρ ^ 2 = (1 / 3 : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (1 / 3 : ℝ) := by norm_num
      simpa [ρ, pow_two] using (Real.sq_sqrt hnonneg)
    nlinarith [hρsq]
  have hmul : ρ * Real.sqrt 3 = 1 := by
    have h1 : (0 : ℝ) ≤ (1 / 3 : ℝ) := by norm_num
    calc
      ρ * Real.sqrt 3 = Real.sqrt (1 / 3 : ℝ) * Real.sqrt 3 := by
        simp [ρ]
      _ = Real.sqrt ((1 / 3 : ℝ) * 3) := by
        rw [Real.sqrt_mul h1]
      _ = 1 := by norm_num
  have hmul_pow : ∀ m : ℕ, ρ ^ m * (Real.sqrt 3) ^ m = 1 := by
    intro m
    have hpow := congrArg (fun t : ℝ => t ^ m) hmul
    simpa [mul_pow] using hpow
  have hsum_repr :
      avg (fun x => (∑ S : Finset ι, ρ ^ S.card * c S * χ S x) ^ 4)
        = avg (fun x => f x ^ (4 : ℕ)) := by
    have hfourier := fourier_expand f
    congr 1
    funext x
    have hx :
        (∑ S : Finset ι, ρ ^ S.card * c S * χ S x)
          = ∑ S : Finset ι, fhat f S * χ S x := by
      calc
        (∑ S : Finset ι, ρ ^ S.card * c S * χ S x)
            = ∑ S : Finset ι, (ρ ^ S.card * (Real.sqrt 3) ^ S.card) * fhat f S * χ S x := by
                refine Finset.sum_congr rfl ?_
                intro S hS
                simp [c, mul_assoc, mul_left_comm, mul_comm]
        _ = ∑ S : Finset ι, 1 * fhat f S * χ S x := by
              refine Finset.sum_congr rfl ?_
              intro S hS
              rw [hmul_pow S.card]
        _ = ∑ S : Finset ι, fhat f S * χ S x := by simp
    rw [hx, congrFun hfourier x]
  have hmoment :
      avg (fun x => f x ^ (4 : ℕ)) ≤ (∑ S : Finset ι, (c S) ^ 2) ^ 2 := by
    have hbon : avg (fun x => (∑ S : Finset ι, ρ ^ S.card * c S * χ S x) ^ 4)
        ≤ (∑ S : Finset ι, (c S) ^ 2) ^ 2 := bonami_tensor_q4 ρ hρ c
    simpa [hsum_repr] using hbon
  have hsum_le :
      (∑ S : Finset ι, (c S) ^ 2) ≤ (3 : ℝ) ^ d * (∑ S : Finset ι, (fhat f S) ^ 2) := by
    calc
      (∑ S : Finset ι, (c S) ^ 2)
          = ∑ S : Finset ι, (((Real.sqrt 3) ^ S.card) ^ 2 * (fhat f S) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro S hS
              simp [c, pow_two, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ ∑ S : Finset ι, ((3 : ℝ) ^ d * (fhat f S) ^ 2) := by
            refine Finset.sum_le_sum ?_
            intro S hS
            by_cases hSdeg : S.card ≤ d
            · have hpow_eq : (((Real.sqrt 3) ^ S.card) ^ 2) = (3 : ℝ) ^ S.card := by
                calc
                  (((Real.sqrt 3) ^ S.card) ^ 2) = (Real.sqrt 3) ^ (S.card * 2) := by
                    rw [pow_mul]
                  _ = (Real.sqrt 3) ^ (2 * S.card) := by ring_nf
                  _ = ((Real.sqrt 3) ^ 2) ^ S.card := by rw [pow_mul]
                  _ = (3 : ℝ) ^ S.card := by
                        have h3 : (0 : ℝ) ≤ 3 := by norm_num
                        simp [Real.sq_sqrt h3]
              have hpow_le : (3 : ℝ) ^ S.card ≤ (3 : ℝ) ^ d := by
                exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.cast_le.mpr hSdeg)
              calc
                (((Real.sqrt 3) ^ S.card) ^ 2) * (fhat f S) ^ 2
                    = (3 : ℝ) ^ S.card * (fhat f S) ^ 2 := by rw [hpow_eq]
                _ ≤ (3 : ℝ) ^ d * (fhat f S) ^ 2 := by
                      exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
            · have hSgt : d < S.card := Nat.lt_of_not_ge hSdeg
              have hzero : fhat f S = 0 := hdeg S hSgt
              simp [hzero]
      _ = (3 : ℝ) ^ d * (∑ S : Finset ι, (fhat f S) ^ 2) := by
            rw [Finset.mul_sum]
  have hsum_sq :
      (∑ S : Finset ι, (c S) ^ 2) ^ 2
        ≤ ((3 : ℝ) ^ d * (∑ S : Finset ι, (fhat f S) ^ 2)) ^ 2 := by
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsum_le 2
  have hparseval :
      (∑ S : Finset ι, (fhat f S) ^ 2) = avg (fun x => (|f x|) ^ (2 : ℕ)) := by
    calc
      (∑ S : Finset ι, (fhat f S) ^ 2) = ip f f := parseval_coeffs f
      _ = avg (fun x => f x ^ (2 : ℕ)) := by
            unfold ip
            congr 1
            funext x
            ring
      _ = avg (fun x => (|f x|) ^ (2 : ℕ)) := by
            congr 1
            funext x
            exact (sq_abs _).symm
  have habs4 :
      avg (fun x => |f x| ^ (4 : ℕ)) = avg (fun x => f x ^ (4 : ℕ)) := by
    congr 1
    funext x
    exact Even.pow_abs (show Even (4 : ℕ) by decide) (f x)
  calc
    avg (fun x => |f x| ^ (4 : ℕ))
        = avg (fun x => f x ^ (4 : ℕ)) := habs4
    _ ≤ (∑ S : Finset ι, (c S) ^ 2) ^ 2 := hmoment
    _ ≤ ((3 : ℝ) ^ d * (∑ S : Finset ι, (fhat f S) ^ 2)) ^ 2 := hsum_sq
    _ = (((3 : ℝ) ^ d) * avg (fun x => (|f x|) ^ (2 : ℕ))) ^ 2 := by
          rw [hparseval]

/-- For `f` with Fourier coefficients vanishing above level `d`, `E[|f|⁴] ≤ 9^d (E[|f|²])²`. -/
lemma avg_abs_pow_four_le_nine_pow_mul_avg_abs_sq_sq_of_fhat_degree_le
    (f : Ω ι → ℝ) (d : ℕ)
    (hdeg : ∀ S : Finset ι, d < S.card → fhat f S = 0) :
    avg (fun x => |f x| ^ (4 : ℕ))
      ≤ ((9 : ℝ) ^ d) * (avg (fun x => (|f x|) ^ (2 : ℕ))) ^ 2 := by
  have hbase :=
    avg_abs_pow_four_le_three_pow_two_mul_avg_abs_sq_sq_of_fhat_degree_le
      (ι := ι) f d hdeg
  have hpow : (((3 : ℝ) ^ d) * avg (fun x => (|f x|) ^ (2 : ℕ))) ^ 2
      = ((9 : ℝ) ^ d) * (avg (fun x => (|f x|) ^ (2 : ℕ))) ^ 2 := by
    have hpow39 : (((3 : ℝ) ^ d) ^ 2) = (9 : ℝ) ^ d := by
      calc
        (((3 : ℝ) ^ d) ^ 2) = (3 : ℝ) ^ (d * 2) := by rw [pow_mul]
        _ = (3 : ℝ) ^ (2 * d) := by ring_nf
        _ = ((3 : ℝ) ^ 2) ^ d := by rw [pow_mul]
        _ = (9 : ℝ) ^ d := by norm_num
    calc
      (((3 : ℝ) ^ d) * avg (fun x => (|f x|) ^ (2 : ℕ))) ^ 2
          = ((3 : ℝ) ^ d) ^ 2 * (avg (fun x => (|f x|) ^ (2 : ℕ))) ^ 2 := by
              rw [mul_pow]
      _ = ((9 : ℝ) ^ d) * (avg (fun x => (|f x|) ^ (2 : ℕ))) ^ 2 := by
            rw [hpow39]
  rw [hpow] at hbase
  exact hbase

end Boolean.Cube
