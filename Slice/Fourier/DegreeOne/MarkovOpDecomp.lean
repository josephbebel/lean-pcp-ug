import Slice.Fourier.DegreeOne.CoeffRep

/-!
# Decomposition of the Markov operator on the first filtration level

Every `f ∈ polyFilt m k 1` splits as a constant `c` plus a combination `∑ i, a_i ψ_i` of
centered indicators, and the Johnson walk acts by `P f = c + λ₁ ∑ i, a_i ψ_i`
(`markovOpLinear_polyFilt_one_decomp`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- For `0 < k < m` and `f ∈ polyFilt m k 1` there are a constant `c` and coefficients `a_i` with
`f = c + ∑ i, a_i ψ_i` and `P f = c + λ₁ ∑ i, a_i ψ_i`; equivalently `P f = (1 - λ₁) c + λ₁ f`.

The proof writes `f = f₀ + f₁` with `f₀ ∈ Edeg 0 = span {1}` and `f₁ ∈ degreeSubspace 1`, and
uses `P 1 = 1` and `P ψ_i = λ₁ ψ_i`. -/
lemma markovOpLinear_polyFilt_one_decomp (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (f : Slice m k → ℝ) (hf : f ∈ polyFilt m k 1) :
    ∃ c : ℝ, ∃ (coeffs : Fin m → ℝ),
      f = (fun _ => c) + (fun S => ∑ i : Fin m, coeffs i * centeredCoordIndicator i S) ∧
      markovOpLinear f = (fun _ => c) +
        lambdaDeg m k 1 • (fun S => ∑ i : Fin m, coeffs i * centeredCoordIndicator i S) := by
  have hd : 1 ≤ min k (m - k) := by
    simp only [le_min_iff]
    constructor
    · omega
    · omega
  -- Decompose polyFilt 1 = Edeg 0 ⊔ degreeSubspace 1
  rw [polyFilt_one_eq_Edeg_zero_sup_degreeSubspace m k hk hkm hd] at hf
  rw [Submodule.mem_sup] at hf
  obtain ⟨f₀, hf₀, f₁, hf₁, hf_eq⟩ := hf
  -- f₀ ∈ Edeg 0 = degreeSubspace 0 = span{1}
  rw [Edeg_zero_eq_degreeSubspace m k hk hkm, degreeSubspace_zero_eq] at hf₀
  rw [Submodule.mem_span_singleton] at hf₀
  obtain ⟨const_val, hf₀_eq⟩ := hf₀
  -- f₁ ∈ degreeSubspace 1 has coefficient representation
  obtain ⟨coeffs, h_f1_eq⟩ := degreeSubspace_one_coeff_rep m k f₁ hf₁
  use const_val, coeffs
  constructor
  -- First part: f = constant + degree-1 part
  · ext S
    simp only [Pi.add_apply]
    rw [← hf_eq, ← hf₀_eq, h_f1_eq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.add_apply]
  -- Second part: P(f) = constant + λ₁ * degree-1 part
  · ext S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    -- P(f) = P(f₀ + f₁) = P(f₀) + P(f₁) by linearity
    have h_add := (@markovOpLinear m k).map_add f₀ f₁
    have hf_eq' : f = f₀ + f₁ := hf_eq.symm
    rw [hf_eq']
    simp only [h_add, Pi.add_apply]
    -- P(f₀) = f₀ = const_val (constants are fixed)
    have hf₀_const : f₀ = fun _ => const_val := by
      rw [← hf₀_eq]; ext T; simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    have h_P_const : markovOpLinear f₀ = f₀ := by
      rw [hf₀_const]
      ext T
      have h := markovOp_preserves_constants hk hkm const_val
      exact congr_fun h T
    rw [h_P_const, hf₀_const]
    -- P(f₁) = λ₁ • f₁ (f₁ ∈ degreeSubspace 1 ⊆ Edeg 1)
    have hf₁_Edeg : f₁ ∈ Edeg m k 1 := degreeSubspace_le_Edeg m k 1 hk hkm (by omega : 1 ≤ 1) hf₁
    rw [Edeg, Module.End.mem_eigenspace_iff] at hf₁_Edeg
    rw [hf₁_Edeg, h_f1_eq]
    simp only [Pi.smul_apply, smul_eq_mul]


end EigenspaceDimension

end Slice.Fourier
