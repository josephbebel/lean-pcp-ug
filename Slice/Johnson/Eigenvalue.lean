import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-!
# Eigenvalues of the Johnson walk

The eigenvalues `lambdaDeg n m d` of the Johnson walk on `J(n,m)`, the list of distinct
eigenvalues, and the facts about them used to build spectral projections by Lagrange
interpolation (distinctness and ordering).
-/

namespace Slice
/-- The degree-`d` eigenvalue of the down-up Johnson walk on `J(n,m)`:

`λ_d = 1 - (nd - d(d-1))/(m(n-m)) = 1 - d(n-d+1)/(m(n-m))`.

For `0 < m < n` the eigenvalues satisfy `λ_0 = 1 > λ_1 > ... > λ_t` where `t = min(m, n-m)`
(`lambdaDeg_lt_of_lt`). Here `n` is the ground set size and `m` the subset size, as in
Brouwer–Haemers. -/
noncomputable def lambdaDeg (n m d : ℕ) : ℝ :=
  1 - ((n * d - d * (d - 1) : ℝ) / ((m : ℝ) * (n - m : ℝ)))

/--
The list of distinct eigenvalues `[λ_0, λ_1, ..., λ_t]` where `t = min(k, m-k)`.

These eigenvalues correspond to the irreducible representations of degree `d` in the
Johnson walk spectral decomposition. The list has no duplicates (see `eigenvalueList_nodup`).
-/
noncomputable def eigenvalueList (m k : ℕ) : List ℝ :=
  List.range (Nat.min k (m - k) + 1) |>.map (fun d => lambdaDeg m k d)

/-! ### Distinctness and ordering of the eigenvalues

The spectral projections are `q_d(P)`, where `P` is the Markov operator and `q_d` is the
Lagrange polynomial with `q_d(λ_e) = δ_{de}` (`lagrangeProj`). This requires the eigenvalues
`λ_0, ..., λ_t` to be distinct. -/

/-- The maximum degree `min(r, n - r)` for the Johnson scheme `J(n,r)`; the walk has eigenspaces
indexed by `0, 1, ..., maxDeg n r`. -/
def maxDeg (n r : ℕ) : ℕ := Nat.min r (n - r)

/--
The eigenvalue list has no duplicates.

The function `d ↦ λ_d` is strictly decreasing on `{0, ..., min(k, m-k)}`: the numerator
`d(m-d+1)` is strictly increasing, making `λ_d = 1 - d(m-d+1)/(k(m-k))` strictly decreasing.
-/
lemma eigenvalueList_nodup (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
  (eigenvalueList m k).Nodup := by
  unfold eigenvalueList
  apply List.Nodup.map_on
  · intro d₁ hd₁ d₂ hd₂ heq
    simp [List.mem_range] at hd₁ hd₂
    unfold lambdaDeg at heq
    -- From `λ_{d₁} = λ_{d₂}` we get `md₁ - d₁(d₁-1) = md₂ - d₂(d₂-1)`.
    have hk' : (k : ℝ) ≠ 0 := by norm_cast; exact Nat.pos_iff_ne_zero.mp hk
    have hmk' : ((m - k) : ℝ) ≠ 0 := by
      intro h
      have : (m : ℤ) - (k : ℤ) = 0 := by exact_mod_cast h
      omega
    have hB : ((k : ℝ) * ((m - k) : ℝ)) ≠ 0 := mul_ne_zero hk' hmk'
    have h_eq : (m * d₁ - d₁ * (d₁ - 1) : ℝ) = (m * d₂ - d₂ * (d₂ - 1) : ℝ) := by
      have h1 : (1 : ℝ) - (m * d₁ - d₁ * (d₁ - 1)) / (k * (m - k)) =
                1 - (m * d₂ - d₂ * (d₂ - 1)) / (k * (m - k)) := heq
      have h2 : ((m * d₁ - d₁ * (d₁ - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) =
                ((m * d₂ - d₂ * (d₂ - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) := by linarith
      calc (m * d₁ - d₁ * (d₁ - 1) : ℝ)
          = ((m * d₁ - d₁ * (d₁ - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) * ((k : ℝ) * ((m - k) : ℝ)) := by
              rw [div_mul_cancel₀]; exact hB
        _ = ((m * d₂ - d₂ * (d₂ - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) * ((k : ℝ) * ((m - k) : ℝ)) := by
              rw [h2]
        _ = (m * d₂ - d₂ * (d₂ - 1) : ℝ) := by
              rw [div_mul_cancel₀]; exact hB
    -- Rewrite: m*d - d*(d-1) = m*d - d² + d = d*(m - d + 1)
    have h1_form : ∀ d : ℕ, (m * d - d * (d - 1) : ℝ) = d * (m - d + 1) := by
      intro d
      cases d
      · simp
      · rename_i d
        push_cast
        ring
    rw [h1_form d₁, h1_form d₂] at h_eq
    -- `d₁(m - d₁ + 1) = d₂(m - d₂ + 1)` rearranges to `(d₁ - d₂)(m - d₁ - d₂ + 1) = 0`.
    have h_factor : ((d₁ : ℝ) - d₂) * (m - d₁ - d₂ + 1) = 0 := by
      have : (d₁ : ℝ) * (m - d₁ + 1) - (d₂ : ℝ) * (m - d₂ + 1) = 0 := by linarith
      calc ((d₁ : ℝ) - d₂) * (m - d₁ - d₂ + 1)
          = (d₁ : ℝ) * (m - d₁ - d₂ + 1) - d₂ * (m - d₁ - d₂ + 1) := by ring
        _ = (d₁ : ℝ) * (m - d₁ + 1) - d₁ * (d₂ + 0) - (d₂ * (m - d₂ + 1) - d₂ * d₁) := by ring
        _ = (d₁ : ℝ) * (m - d₁ + 1) - d₂ * (m - d₂ + 1) := by ring
        _ = 0 := this
    -- So either d₁ = d₂ or m - d₁ - d₂ + 1 = 0
    cases' mul_eq_zero.mp h_factor with h h
    · have : (d₁ : ℝ) = (d₂ : ℝ) := by linarith
      have : (d₁ : ℤ) = (d₂ : ℤ) := by norm_cast at this; exact mod_cast this
      omega
    · -- Case `d₁ + d₂ = m + 1`: impossible, since `d₁ + d₂ ≤ 2 min(k, m-k) ≤ m`.
      have h_sum : (d₁ : ℝ) + d₂ = m + 1 := by linarith
      have h2min : 2 * Nat.min k (m - k) ≤ m := by
        have hmin1 : Nat.min k (m - k) ≤ k := Nat.min_le_left k (m - k)
        have hmin2 : Nat.min k (m - k) ≤ m - k := Nat.min_le_right k (m - k)
        omega
      have hd1_bound : d₁ ≤ Nat.min k (m - k) := by simpa only [le_inf_iff]
      have hd2_bound : d₂ ≤ Nat.min k (m - k) := by simpa only [le_inf_iff]
      have : (d₁ + d₂ : ℝ) ≤ (m : ℝ) := by
        have : d₁ + d₂ ≤ m := by
          calc d₁ + d₂
              ≤ Nat.min k (m - k) + Nat.min k (m - k) := Nat.add_le_add hd1_bound hd2_bound
            _ = 2 * Nat.min k (m - k) := by omega
            _ ≤ m := h2min
        exact mod_cast this
      linarith
  · exact List.nodup_range

/-- Injectivity of `lambdaDeg` on the degree range: distinct degrees have distinct eigenvalues. -/
lemma lambdaDeg_injOn (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
    Set.InjOn (lambdaDeg m k) (Finset.range (Nat.min k (m - k) + 1) : Set ℕ) := by
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  -- The same computation as in `eigenvalueList_nodup`.
  unfold lambdaDeg at hij
  have hk' : (k : ℝ) ≠ 0 := by norm_cast; exact Nat.pos_iff_ne_zero.mp hk
  have hmk' : ((m - k) : ℝ) ≠ 0 := by
    intro h
    have : (m : ℤ) - (k : ℤ) = 0 := by exact_mod_cast h
    omega
  have hB : ((k : ℝ) * ((m - k) : ℝ)) ≠ 0 := mul_ne_zero hk' hmk'
  have h_eq : (m * i - i * (i - 1) : ℝ) = (m * j - j * (j - 1) : ℝ) := by
    have h1 : (1 : ℝ) - (m * i - i * (i - 1)) / (k * (m - k)) =
              1 - (m * j - j * (j - 1)) / (k * (m - k)) := hij
    have h2 : ((m * i - i * (i - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) =
              ((m * j - j * (j - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) := by linarith
    calc (m * i - i * (i - 1) : ℝ)
        = ((m * i - i * (i - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) * ((k : ℝ) * ((m - k) : ℝ)) := by
            rw [div_mul_cancel₀]; exact hB
      _ = ((m * j - j * (j - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) * ((k : ℝ) * ((m - k) : ℝ)) := by
            rw [h2]
      _ = (m * j - j * (j - 1) : ℝ) := by
            rw [div_mul_cancel₀]; exact hB
  have h1_form : ∀ d : ℕ, (m * d - d * (d - 1) : ℝ) = d * (m - d + 1) := by
    intro d
    cases d
    · simp
    · rename_i d; push_cast; ring
  rw [h1_form i, h1_form j] at h_eq
  have h_factor : ((i : ℝ) - j) * (m - i - j + 1) = 0 := by
    have : (i : ℝ) * (m - i + 1) - (j : ℝ) * (m - j + 1) = 0 := by linarith
    calc ((i : ℝ) - j) * (m - i - j + 1)
        = (i : ℝ) * (m - i - j + 1) - j * (m - i - j + 1) := by ring
      _ = (i : ℝ) * (m - i + 1) - i * (j + 0) - (j * (m - j + 1) - j * i) := by ring
      _ = (i : ℝ) * (m - i + 1) - j * (m - j + 1) := by ring
      _ = 0 := this
  cases' mul_eq_zero.mp h_factor with h h
  · have : (i : ℝ) = (j : ℝ) := by linarith
    have : (i : ℤ) = (j : ℤ) := by norm_cast at this; exact mod_cast this
    omega
  · have h_sum : (i : ℝ) + j = m + 1 := by linarith
    have h2min : 2 * Nat.min k (m - k) ≤ m := by
      have hmin1 : Nat.min k (m - k) ≤ k := Nat.min_le_left k (m - k)
      have hmin2 : Nat.min k (m - k) ≤ m - k := Nat.min_le_right k (m - k)
      omega
    have hi_bound : i ≤ Nat.min k (m - k) := by omega
    have hj_bound : j ≤ Nat.min k (m - k) := by omega
    have : (i + j : ℝ) ≤ (m : ℝ) := by
      have : i + j ≤ m := by
        calc i + j
            ≤ Nat.min k (m - k) + Nat.min k (m - k) := Nat.add_le_add hi_bound hj_bound
          _ = 2 * Nat.min k (m - k) := by omega
          _ ≤ m := h2min
      exact mod_cast this
    linarith

/-- For `0 < r < n` and `s < maxDeg n r`, `λ_{s+1} < λ_s`: indeed
`λ_s - λ_{s+1} = (n - 2s) / (r(n-r)) > 0`.
-/
lemma lambdaDeg_strictMono (hr : 0 < r) (hrn : r < n) (s : ℕ)
    (hs : s < maxDeg n r) :
    lambdaDeg n r (s + 1) < lambdaDeg n r s := by
  unfold maxDeg at *
  unfold lambdaDeg
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hnr : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hrn)
  have hdenom_pos : (0 : ℝ) < (r : ℝ) * ((n : ℝ) - (r : ℝ)) := mul_pos hr' hnr
  -- `s < min r (n-r)` implies `2s < n`
  have hs_lt_nr : s < n - r := Nat.lt_of_lt_of_le hs (Nat.min_le_right r (n - r))
  have hs_lt_r : s < r := Nat.lt_of_lt_of_le hs (Nat.min_le_left r (n - r))
  have h2s_lt_n : 2 * s < n := by omega
  have key : 2 * (s : ℝ) < (n : ℝ) := by exact_mod_cast h2s_lt_n
  rw [sub_lt_sub_iff_left]
  rw [div_lt_div_iff₀ hdenom_pos hdenom_pos]
  -- The numerators satisfy `ns - s(s-1) < n(s+1) - (s+1)s`, i.e. `2s < n`.
  simp only [Nat.cast_add, Nat.cast_one]
  nlinarith [sq_nonneg (s : ℝ), sq_nonneg (r : ℝ), sq_nonneg (n : ℝ)]

/-- For `0 < r < n` and `s < t ≤ maxDeg n r`, `λ_t < λ_s`. -/
lemma lambdaDeg_lt_of_lt (hr : 0 < r) (hrn : r < n) (s t : ℕ)
    (hlt : s < t) (ht : t ≤ maxDeg n r) :
    lambdaDeg n r t < lambdaDeg n r s := by
  -- Induction on `t - s`
  match h : t - s with
  | 0 =>
    have : t ≤ s := Nat.sub_eq_zero_iff_le.mp h
    exact absurd hlt (Nat.not_lt.mpr this)
  | 1 =>
    -- t = s + 1: direct application
    have h_eq : t = s + 1 := by
      have : t - s = 1 := h
      have : s + 1 ≤ t := Nat.succ_le_of_lt hlt
      have : t ≤ s + 1 := by
        have h1 : t - s ≤ 1 := Nat.le_of_eq h
        omega
      omega
    rw [h_eq]
    have hs_bound : s < maxDeg n r := by
      have : s + 1 ≤ maxDeg n r := by rw [← h_eq]; exact ht
      omega
    exact lambdaDeg_strictMono hr hrn s hs_bound
  | k + 2 =>
    -- t ≥ s + 2: use intermediate value t - 1
    have h_t_ge : t ≥ s + 2 := by
      have : t - s = k + 2 := h
      omega
    have h_t_pos : 0 < t := by omega
    have hlt_pred : s < t - 1 := by omega
    have ht_pred : t - 1 ≤ maxDeg n r := Nat.le_trans (Nat.pred_le t) ht
    -- Recursive call: eigenval (t-1) < eigenval s
    have ih_result := lambdaDeg_lt_of_lt hr hrn s (t - 1) hlt_pred ht_pred
    -- One step: eigenval t < eigenval (t-1)
    have ht_pred_strict : t - 1 < maxDeg n r := by
      by_contra h_not
      have : maxDeg n r ≤ t - 1 := Nat.not_lt.mp h_not
      have : maxDeg n r < t := Nat.lt_of_le_of_lt this (Nat.pred_lt (Nat.ne_of_gt h_t_pos))
      omega
    have step : lambdaDeg n r t < lambdaDeg n r (t - 1) := by
      have h_eq : t = (t - 1) + 1 := by omega
      rw [h_eq]
      exact lambdaDeg_strictMono hr hrn (t - 1) ht_pred_strict
    exact lt_trans step ih_result
termination_by t - s

/-- For `0 < r < n`, distinct degrees `s ≠ t` at most `maxDeg n r` have distinct eigenvalues. -/
lemma lambdaDeg_distinct (hr : 0 < r) (hrn : r < n) (s t : ℕ)
    (hst : s ≠ t) (hs : s ≤ maxDeg n r) (ht : t ≤ maxDeg n r) :
    lambdaDeg n r s ≠ lambdaDeg n r t := by
  rcases Nat.lt_trichotomy s t with hlt | heq | hgt
  · exact ne_of_gt (lambdaDeg_lt_of_lt hr hrn s t hlt ht)
  · exact absurd heq hst
  · exact ne_of_lt (lambdaDeg_lt_of_lt hr hrn t s hgt hs)
end Slice
