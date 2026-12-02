import Slice.Fourier
import Slice.Fourier.EdegDimension

/-!
# Eigenvalue dichotomy in the first filtration level

A nonzero eigenvector of the Johnson walk lying in `polyFilt m k 1` is either constant with
eigenvalue 1, or mean-zero in `degreeSubspace m k 1` with eigenvalue `λ₁`.
-/

open Slice Slice.Fourier

namespace Slice
open Probability

/-- For `0 < k < m` with `1 ≤ min k (m - k)`: if a nonzero `f ∈ polyFilt m k 1` satisfies
`P f = ev • f`, then either `ev = 1` and `f` is a nonzero constant, or `ev = λ₁`, `f` has mean
zero and `f ∈ degreeSubspace m k 1`.

Write `f = c + g` with `c` constant and `g ∈ degreeSubspace 1`; then `P f = c + λ₁ g`, and
taking means in `(1 - ev) c = (ev - λ₁) g` (`eigenvalue_decomposition_constant_zero`) gives
`(1 - ev) c = 0`.

`Slice.Fourier.polyFilt_one_eigenvector_eigenvalue` drops the hypothesis `1 ≤ min k (m - k)` but
concludes only `ev = lambdaDeg m k 0 ∨ ev = lambdaDeg m k 1`, without describing `f`. -/
lemma polyFilt_one_eigenvector_eigenvalue (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : 1 ≤ min k (m - k)) (f : Slice m k → ℝ) (hf : f ∈ polyFilt m k 1) (hf_ne : f ≠ 0)
    (ev : ℝ) (hev : markovOpLinear f = ev • f) :
    (ev = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ f = fun _ => c) ∨
    (ev = lambdaDeg m k 1 ∧ mean f = 0 ∧ f ∈ degreeSubspace m k 1) := by
  -- Decompose f = f₀ + f₁ where f₀ is constant and f₁ ∈ degreeSubspace 1
  rw [polyFilt_one_eq_Edeg_zero_sup_degreeSubspace m k hk hkm hd] at hf
  rw [Submodule.mem_sup] at hf
  obtain ⟨f₀, hf₀, f₁, hf₁, hf_eq⟩ := hf
  -- f₀ ∈ Edeg 0 = span{1}, so f₀ = c • 1 for some constant c
  rw [Edeg_zero_eq_degreeSubspace m k hk hkm, degreeSubspace_zero_eq] at hf₀
  rw [Submodule.mem_span_singleton] at hf₀
  obtain ⟨c, hf₀_eq⟩ := hf₀
  have hf₀_const : f₀ = fun _ => c := by rw [← hf₀_eq]; ext; simp
  -- P f₀ = f₀ (constants are fixed)
  have hP_f₀ : markovOpLinear f₀ = f₀ := by
    rw [hf₀_const]; ext S
    exact congr_fun (markovOp_preserves_constants hk hkm c) S
  -- f₁ ∈ Edeg 1, so P f₁ = λ₁ • f₁
  have hf₁_Edeg : f₁ ∈ Edeg m k 1 := degreeSubspace_le_Edeg m k 1 hk hkm (by omega) hf₁
  rw [Edeg, Module.End.mem_eigenspace_iff] at hf₁_Edeg
  -- Linearity: `P f = P f₀ + P f₁ = f₀ + λ₁ • f₁`
  have hPf : markovOpLinear f = f₀ + lambdaDeg m k 1 • f₁ := by
    have := (@markovOpLinear m k).map_add f₀ f₁
    rw [← hf_eq, this, hP_f₀, hf₁_Edeg]
  rw [hPf, ← hf_eq] at hev
  have hev' : f₀ + lambdaDeg m k 1 • f₁ = ev • f₀ + ev • f₁ := by
    rw [hev]; ext S; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- Rearrange: (1 - ev) • f₀ = (ev - λ₁) • f₁
  have h_rearrange : (1 - ev) • f₀ = (ev - lambdaDeg m k 1) • f₁ := by
    ext S
    have h1 := congr_fun hev' S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linarith
  have : Nonempty (Slice m k) := ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩
  -- Take means: (1 - ev) * c = (ev - λ₁) * 0 = 0
  have hf₁_mean_zero : mean f₁ = 0 := degreeSubspace_one_mean_zero m k hk hkm f₁ hf₁
  have h_mean_eq : (1 - ev) * c = 0 :=
    eigenvalue_decomposition_constant_zero m k hk hkm c ev f₀ f₁ hf₀_const hf₁_mean_zero h_rearrange
  -- Case analysis: either c = 0 or ev = 1
  have h_f₀_cases : f₀ = 0 ∨ ev = 1 := by
    rcases mul_eq_zero.mp h_mean_eq with h | h
    · -- 1 - ev = 0, so ev = 1
      right; linarith
    · -- c = 0, so f₀ = 0
      left; rw [hf₀_const, h]; rfl
  have h_f₁_cases : f₁ = 0 ∨ ev = lambdaDeg m k 1 := by
    by_cases hev_lambda : ev = lambdaDeg m k 1
    · right; exact hev_lambda
    · left
      -- ev ≠ λ₁, so (ev - λ₁) ≠ 0
      have h_coeff_ne : ev - lambdaDeg m k 1 ≠ 0 := sub_ne_zero.mpr hev_lambda
      -- `(1 - ev) • f₀ = (ev - λ₁) • f₁` makes `f₁` constant, and a constant of mean zero is `0`
      have hf₁_const : ∃ d : ℝ, f₁ = fun _ => d := by
        use (1 - ev) / (ev - lambdaDeg m k 1) * c
        ext S
        have h := congr_fun h_rearrange S
        simp only [Pi.smul_apply, smul_eq_mul, hf₀_const] at h
        field_simp [h_coeff_ne] at h ⊢
        linarith
      obtain ⟨d, hf₁_eq_d⟩ := hf₁_const
      -- f₁ = constant d, but mean f₁ = 0, so d = 0
      have hd_zero : d = 0 := by
        have h_mean := hf₁_mean_zero
        rw [hf₁_eq_d] at h_mean
        simp only [mean, avg, Finset.sum_const, Fintype.card, nsmul_eq_mul] at h_mean
        have h_card_pos : (0 : ℝ) < (Fintype.card (Slice m k) : ℝ) := by
          exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Slice m k))
        have h_card_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := ne_of_gt h_card_pos
        field_simp at h_mean
        exact h_mean
      rw [hf₁_eq_d, hd_zero]; rfl
  -- λ₁ ≠ 1
  have h_lambda_ne_one : lambdaDeg m k 1 ≠ 1 := by
    intro heq
    have h0 : lambdaDeg m k 0 = 1 := lambdaDeg_zero m k
    rw [← h0] at heq
    have hinj := lambdaDeg_injective m k hkm 1 0 hd (Nat.zero_le _) heq
    omega
  -- Case analysis on f₀ and f₁
  rcases h_f₀_cases with hf₀_zero | hev_one
  · -- f₀ = 0, so f = f₁
    rcases h_f₁_cases with hf₁_zero | hev_lambda
    · -- f₀ = 0 and f₁ = 0, contradicts f ≠ 0
      exfalso
      apply hf_ne
      rw [← hf_eq, hf₀_zero, hf₁_zero]
      simp
    · -- f₀ = 0 and ev = λ₁
      right
      refine ⟨hev_lambda, ?_, ?_⟩
      · -- mean f = 0 since f = f₁ ∈ degreeSubspace 1
        rw [← hf_eq, hf₀_zero, zero_add]
        exact degreeSubspace_one_mean_zero m k hk hkm f₁ hf₁
      · -- f ∈ degreeSubspace 1
        rw [← hf_eq, hf₀_zero, zero_add]
        exact hf₁
  · -- ev = 1
    rcases h_f₁_cases with hf₁_zero | hev_lambda
    · -- ev = 1 and f₁ = 0, so f = f₀ is constant
      left
      refine ⟨hev_one, c, ?_, ?_⟩
      · -- c ≠ 0 since f ≠ 0
        intro hc
        apply hf_ne
        rw [← hf_eq, hf₁_zero, add_zero, hf₀_const, hc]
        rfl
      · -- f = fun _ => c
        rw [← hf_eq, hf₁_zero, add_zero, hf₀_const]
    · -- ev = 1 and ev = λ₁, so λ₁ = 1, contradiction
      exfalso
      apply h_lambda_ne_one
      rw [← hev_lambda, hev_one]

end Slice
