import Gaussian.BakryLedoux.Derivatives.TrilinearBound

/-!
# Operator-norm bound for the third derivative

The third iterated derivative of a `C³` function on `GaussianSpaceEuc n` has operator norm at most
`n²` times a bound on its entries `eThirdDeriv f x i j k`
(`iteratedFDeriv_3_le_n_sq_mul_max_eThirdDeriv`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- If every entry `|eThirdDeriv f x i j k|` of the third derivative of a `C³` function `f` at `x`
is at most `C ≥ 0`, then `‖iteratedFDeriv ℝ 3 f x‖ ≤ n² C`.

The proof expands the trilinear form in the coordinate basis and bounds each `ℓ¹` norm by
`√n` times the Euclidean norm, giving `n^{3/2} C ≤ n² C`. This is the trilinear analogue of
`iteratedFDeriv_2_le_n_mul_max_eHess`. -/
lemma iteratedFDeriv_3_le_n_sq_mul_max_eThirdDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (C : ℝ) (hC : 0 ≤ C)
    (h_bound : ∀ i j k, |eThirdDeriv f x i j k| ≤ C) :
    ‖iteratedFDeriv ℝ 3 f x‖ ≤ n^2 * C := by
  -- Strategy: The trilinear form T = iteratedFDeriv 3 f x satisfies
  -- T(v,w,u) = ∑_{i,j,k} v_i w_j u_k * T(e_i, e_j, e_k) by multilinearity.
  -- Each |T(e_i, e_j, e_k)| ≤ C by hypothesis, so:
  -- |T(v,w,u)| ≤ C * (∑_i |v_i|)(∑_j |w_j|)(∑_k |u_k|)
  --           ≤ C * √n‖v‖ * √n‖w‖ * √n‖u‖ = n^{3/2} C ‖v‖‖w‖‖u‖ ≤ n² C ‖v‖‖w‖‖u‖

  -- Handle n = 0 case: trilinear form on ℝ⁰ is trivially 0
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    rw [ContinuousMultilinearMap.opNorm_le_iff (le_refl 0)]
    intro m
    -- In dimension 0, all vectors are 0, so the map evaluates to 0
    have h_vec_zero : m 0 = 0 := by
      ext i; exact Fin.elim0 i
    have h_map_zero : (iteratedFDeriv ℝ 3 f x) m = 0 :=
      ContinuousMultilinearMap.map_coord_zero _ 0 h_vec_zero
    simp only [h_map_zero, norm_eq_abs, abs_zero, zero_mul, Std.le_refl]

  · -- For n ≥ 1
    rw [ContinuousMultilinearMap.opNorm_le_iff (by positivity : 0 ≤ n^2 * C)]
    intro m
    let v := m 0
    let w := m 1
    let u := m 2

    -- Cauchy-Schwarz bounds on sums of absolute values
    have h_cs_v : ∑ i : Fin n, |v.ofLp i| ≤ Real.sqrt n * ‖v‖ := sum_abs_ofLp_le_sqrt_n_mul_norm v
    have h_cs_w : ∑ j : Fin n, |w.ofLp j| ≤ Real.sqrt n * ‖w‖ := sum_abs_ofLp_le_sqrt_n_mul_norm w
    have h_cs_u : ∑ k : Fin n, |u.ofLp k| ≤ Real.sqrt n * ‖u‖ := sum_abs_ofLp_le_sqrt_n_mul_norm u

    have h_n_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h_n_ge_one : (1 : ℝ) ≤ n := by exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)

    -- (√n)³ = n * √n ≤ n * n = n² for n ≥ 1
    have hsqrt : (Real.sqrt n)^3 ≤ n^2 := by
      have h1 : (Real.sqrt n)^3 = n * Real.sqrt n := by
        rw [pow_succ, pow_two, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [h1, sq]
      gcongr
      -- Need √n ≤ n when n ≥ 1
      rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
      -- n ≤ n² when n ≥ 1
      calc (n : ℝ) = n * 1 := by ring
        _ ≤ n * n := by gcongr
        _ = n^2 := by ring

    -- Apply iteratedFDeriv to the argument vector m = (v, w, u)
    have h_arg : m = ![v, w, u] := by
      ext i; fin_cases i <;> rfl

    calc ‖(iteratedFDeriv ℝ 3 f x) m‖
        = ‖(iteratedFDeriv ℝ 3 f x) ![v, w, u]‖ := by rw [h_arg]
      _ ≤ C * (∑ i : Fin n, |v.ofLp i|) * (∑ j : Fin n, |w.ofLp j|) * (∑ k : Fin n, |u.ofLp k|) :=
          trilinear_bound_from_coord_bound f hf x v w u C h_bound
      _ ≤ C * (Real.sqrt n * ‖v‖) * (Real.sqrt n * ‖w‖) * (Real.sqrt n * ‖u‖) := by
          gcongr
      _ = C * (Real.sqrt n)^3 * ‖v‖ * ‖w‖ * ‖u‖ := by ring
      _ ≤ C * n^2 * ‖v‖ * ‖w‖ * ‖u‖ := by
          have hv := norm_nonneg v
          have hw := norm_nonneg w
          have hu := norm_nonneg u
          have := mul_le_mul_of_nonneg_left hsqrt hC
          have h2 : C * (Real.sqrt n)^3 ≤ C * n^2 := this
          calc C * (Real.sqrt n)^3 * ‖v‖ * ‖w‖ * ‖u‖
              = (C * (Real.sqrt n)^3) * (‖v‖ * ‖w‖ * ‖u‖) := by ring
            _ ≤ (C * n^2) * (‖v‖ * ‖w‖ * ‖u‖) := by
                apply mul_le_mul_of_nonneg_right h2
                positivity
            _ = C * n^2 * ‖v‖ * ‖w‖ * ‖u‖ := by ring
      _ = n^2 * C * (∏ i : Fin 3, ‖m i‖) := by
          simp only [Fin.prod_univ_three, v, w, u]; ring

end Gaussian
