import Slice.Fourier.DegreeSubspace

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Eigenspaces of the slice Markov operator

For the down-up walk on the slice `J(m, k)` (subsets of size `k` of an `m`-element set), this
file shows that the eigenvalue map `d ↦ λ_d` is injective on `{0, ..., min(k, m-k)}`, that the
eigenspaces `Edeg m k i` and `Edeg m k j` meet only in `0` for distinct degrees `i ≠ j` in that
range, and that `λ_0 = 1`.
-/

/-- The function `d ↦ λ_d` is injective on `{0, ..., min(k, m-k)}`.

If `λ_{d₁} = λ_{d₂}` then `d₁(m-d₁+1) = d₂(m-d₂+1)`, i.e. `(d₁ - d₂)(m - d₁ - d₂ + 1) = 0`;
the second factor cannot vanish because `d₁ + d₂ ≤ 2 min(k, m-k) ≤ m`. -/
lemma lambdaDeg_injective (m k : ℕ) (hkm : k < m)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ min k (m - k)) (hd₂ : d₂ ≤ min k (m - k))
    (h_eq : lambdaDeg m k d₁ = lambdaDeg m k d₂) : d₁ = d₂ := by
  -- Handle edge case k = 0
  rcases Nat.eq_zero_or_pos k with hk_zero | hk
  · -- k = 0: then min k (m - k) = 0, so d₁ = d₂ = 0
    have hmin_zero : min k (m - k) = 0 := by simp [hk_zero]
    have hd₁_zero : d₁ = 0 := Nat.le_zero.mp (hmin_zero ▸ hd₁)
    have hd₂_zero : d₂ = 0 := Nat.le_zero.mp (hmin_zero ▸ hd₂)
    rw [hd₁_zero, hd₂_zero]
  -- Main case: k > 0
  unfold lambdaDeg at h_eq
  have hk' : (k : ℝ) ≠ 0 := by norm_cast; omega
  have hmk' : ((m - k) : ℝ) ≠ 0 := by
    intro h
    have : (m : ℤ) - (k : ℤ) = 0 := by exact_mod_cast h
    omega
  have hB : ((k : ℝ) * ((m - k) : ℝ)) ≠ 0 := mul_ne_zero hk' hmk'
  -- From the equation, extract: m*d₁ - d₁*(d₁-1) = m*d₂ - d₂*(d₂-1)
  have h_num_eq : (m * d₁ - d₁ * (d₁ - 1) : ℝ) = (m * d₂ - d₂ * (d₂ - 1) : ℝ) := by
    have h1 : (1 : ℝ) - (m * d₁ - d₁ * (d₁ - 1)) / (k * (m - k)) =
              1 - (m * d₂ - d₂ * (d₂ - 1)) / (k * (m - k)) := h_eq
    have h2 : ((m * d₁ - d₁ * (d₁ - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) =
              ((m * d₂ - d₂ * (d₂ - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) := by linarith
    calc (m * d₁ - d₁ * (d₁ - 1) : ℝ)
        = ((m * d₁ - d₁ * (d₁ - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) * ((k : ℝ) * ((m - k) : ℝ)) := by
            rw [div_mul_cancel₀]; exact hB
      _ = ((m * d₂ - d₂ * (d₂ - 1) : ℝ) / ((k : ℝ) * ((m - k) : ℝ))) * ((k : ℝ) * ((m - k) : ℝ)) := by
            rw [h2]
      _ = (m * d₂ - d₂ * (d₂ - 1) : ℝ) := by
            rw [div_mul_cancel₀]; exact hB
  -- Rewrite: m*d - d*(d-1) = d*(m - d + 1)
  have h_form : ∀ d : ℕ, (m * d - d * (d - 1) : ℝ) = d * (m - d + 1) := by
    intro d
    cases d
    · simp
    · rename_i d
      push_cast
      ring
  rw [h_form d₁, h_form d₂] at h_num_eq
  -- Factor: (d₁ - d₂) * (m - d₁ - d₂ + 1) = 0
  have h_factor : ((d₁ : ℝ) - d₂) * (m - d₁ - d₂ + 1) = 0 := by
    have : (d₁ : ℝ) * (m - d₁ + 1) - (d₂ : ℝ) * (m - d₂ + 1) = 0 := by linarith
    calc ((d₁ : ℝ) - d₂) * (m - d₁ - d₂ + 1)
        = (d₁ : ℝ) * (m - d₁ - d₂ + 1) - d₂ * (m - d₁ - d₂ + 1) := by ring
      _ = (d₁ : ℝ) * (m - d₁ + 1) - d₁ * (d₂ + 0) - (d₂ * (m - d₂ + 1) - d₂ * d₁) := by ring
      _ = (d₁ : ℝ) * (m - d₁ + 1) - d₂ * (m - d₂ + 1) := by ring
      _ = 0 := this
  -- Either d₁ = d₂ or m - d₁ - d₂ + 1 = 0
  cases' mul_eq_zero.mp h_factor with h h
  · -- Case: d₁ - d₂ = 0
    have : (d₁ : ℝ) = (d₂ : ℝ) := by linarith
    exact Nat.cast_injective this
  · -- Case: m - d₁ - d₂ + 1 = 0, i.e., d₁ + d₂ = m + 1
    -- But d₁, d₂ ≤ min(k, m-k), so d₁ + d₂ ≤ 2*min(k, m-k) ≤ m
    have h_sum : (d₁ : ℝ) + d₂ = m + 1 := by linarith
    have h2min : 2 * Nat.min k (m - k) ≤ m := by
      have hmin1 : Nat.min k (m - k) ≤ k := Nat.min_le_left k (m - k)
      have hmin2 : Nat.min k (m - k) ≤ m - k := Nat.min_le_right k (m - k)
      omega
    have hd1_bound : d₁ ≤ Nat.min k (m - k) := hd₁
    have hd2_bound : d₂ ≤ Nat.min k (m - k) := hd₂
    have : (d₁ + d₂ : ℝ) ≤ (m : ℝ) := by
      have : d₁ + d₂ ≤ m := by
        calc d₁ + d₂
            ≤ Nat.min k (m - k) + Nat.min k (m - k) := Nat.add_le_add hd1_bound hd2_bound
          _ = 2 * Nat.min k (m - k) := by omega
          _ ≤ m := h2min
      exact mod_cast this
    linarith

/-- Distinct eigenspaces `Edeg m k i` and `Edeg m k j` (for `i ≠ j` in `{0, ..., min(k, m-k)}`)
have trivial intersection, since `λ_i ≠ λ_j` by `lambdaDeg_injective`. -/
lemma Edeg_disjoint (m k i j : ℕ) (hkm : k < m)
    (hi : i ≤ min k (m - k)) (hj : j ≤ min k (m - k)) (hij : i ≠ j) :
    Edeg m k i ⊓ Edeg m k j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_inf] at hf
  obtain ⟨hfi, hfj⟩ := hf
  rw [Edeg, Module.End.mem_eigenspace_iff] at hfi hfj
  have h_eq : lambdaDeg m k i • f = lambdaDeg m k j • f := by rw [← hfi, hfj]
  -- (λ_i - λ_j) • f = 0
  have h_sub : (lambdaDeg m k i - lambdaDeg m k j) • f = 0 := by
    rw [sub_smul, h_eq, sub_self]
  -- Show λ_i ≠ λ_j using lambdaDeg_injective
  have h_ne : lambdaDeg m k i ≠ lambdaDeg m k j := by
    intro heq
    have := lambdaDeg_injective m k hkm i j hi hj heq
    exact hij this
  have h_ne' : lambdaDeg m k i - lambdaDeg m k j ≠ 0 := sub_ne_zero.mpr h_ne
  exact (smul_eq_zero.mp h_sub).resolve_left h_ne'

/-- The eigenvalue `λ_0` equals `1`. -/
lemma lambdaDeg_zero (m k : ℕ) : lambdaDeg m k 0 = 1 := by
  unfold lambdaDeg
  simp


end Slice.Fourier
