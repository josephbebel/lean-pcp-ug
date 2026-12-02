import Slice.Fourier.PolynomialFiltration

/-!
# Eigenvalues of eigenvectors in the first filtration level

A nonzero eigenvector of the Johnson walk lying in `polyFilt m k 1` has eigenvalue
`λ₀ = 1` or `λ₁` (`polyFilt_one_eigenvector_eigenvalue`). The identification of the whole
`λ₁`-eigenspace, `Edeg m k 1 = degreeSubspace m k 1`, is `Edeg_one_eq_degreeSubspace_spectral`
in `Slice.Fourier.EdegDimension`; it needs a spectral argument, since a `λ₁`-eigenvector is not
a priori in `polyFilt m k 1`.
-/

noncomputable section

namespace Slice.Fourier
open Probability

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-- For `0 < k < m`, if a nonzero `f ∈ polyFilt m k 1` satisfies `P f = ev • f`, then
`ev = λ₀ (= 1)` or `ev = λ₁`.

Write `f = c + g` with `c = avg f` and `g` of mean zero. Then `g ∈ degreeSubspace m k 1`, so
`P g = λ₁ g` and `P f = c + λ₁ g`. If `g = 0`, `f` is a nonzero constant and `ev = 1`. Otherwise,
if `ev ≠ λ₁`, the relation `c (1 - ev) = (ev - λ₁) g` forces `g` to be constant, hence zero
since it has mean zero, a contradiction. -/
lemma polyFilt_one_eigenvector_eigenvalue (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (f : Slice m k → ℝ) (hf : f ∈ polyFilt m k 1) (ev : ℝ)
    (heig : markovOpLinear f = ev • f) (hf_ne : f ≠ 0) :
    ev = lambdaDeg m k 0 ∨ ev = lambdaDeg m k 1 := by
  let c : ℝ := avg f
  let g : Slice m k → ℝ := f - (fun _ => c)
  -- g has mean zero by construction
  have hg_avg : avg g = 0 := by
    simp only [g]
    unfold avg
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [nsmul_eq_mul]
    have hcard_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := slice_card_ne_zero (le_of_lt hkm)
    have hc_def : c = (∑ S : Slice m k, f S) / (Fintype.card (Slice m k) : ℝ) := rfl
    rw [hc_def]
    field_simp [hcard_ne]
    ring

  -- `f = c + g` with `c` constant and `g` of mean zero
  have hf_decomp : f = (fun _ => c) + g := by
    ext S; simp [g, c]

  -- Since f ∈ polyFilt 1, g ∈ polyFilt 1 (as polyFilt 1 contains constants)
  have hg_in_polyFilt : g ∈ polyFilt m k 1 := by
    have hc_in : (fun _ : Slice m k => c) ∈ polyFilt m k 1 := by
      apply polyFilt_le_of_le m k (Nat.zero_le 1)
      rw [polyFilt_zero]
      apply Submodule.mem_span_singleton.mpr
      use c
      ext S
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    have hf' : f ∈ polyFilt m k 1 := hf
    rw [hf_decomp] at hf'
    have : g = (fun _ => c) + g - (fun _ => c) := by ext; simp
    rw [this]
    exact Submodule.sub_mem _ hf' hc_in

  -- P maps constants to themselves (eigenvalue 1)
  have hPc : markovOpLinear (fun _ : Slice m k => c) = (fun _ => c) := by
    ext S
    simp only [markovOpLinear, LinearMap.coe_mk, AddHom.coe_mk]
    have h_card : (transitions S).card = k * (m - k) := card_transitions S
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hk_pos : 0 < k := hk
    have hmk_pos : 0 < m - k := Nat.sub_pos_of_lt hkm
    have hkmk_ne : k * (m - k) ≠ 0 := Nat.mul_pos hk_pos hmk_pos |> Nat.pos_iff_ne_zero.mp
    have h_cast_ne : (k : ℝ) * ((m : ℝ) - (k : ℝ)) ≠ 0 := by
      have h1 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
      have h2 : (m : ℝ) - (k : ℝ) ≠ 0 := by
        have : (m : ℝ) > (k : ℝ) := Nat.cast_lt.mpr hkm
        linarith
      exact mul_ne_zero h1 h2
    have hmk_ne : (m : ℝ) - (k : ℝ) ≠ 0 := by
      have : (m : ℝ) > (k : ℝ) := Nat.cast_lt.mpr hkm
      linarith
    have h_attach_card : (transitions S).attach.card = k * (m - k) := by
      rw [Finset.card_attach, h_card]
    rw [h_attach_card]
    have h_eq : ((k * (m - k) : ℕ) : ℝ) = (k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
      have hmk_eq : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hkm)]
      rw [Nat.cast_mul, hmk_eq]
    rw [h_eq]
    field_simp [h_cast_ne, hmk_ne]






  by_cases hg_zero : g = 0
  · -- f is constant
    left
    rw [lambdaDeg_zero]
    have hf_const : f = (fun _ => c) := by simp [hf_decomp, hg_zero]
    rw [hf_const] at heig
    rw [hPc] at heig
    by_cases hc_zero : c = 0
    · exfalso
      apply hf_ne
      rw [hf_const, hc_zero]
      rfl
    · have : (fun _ : Slice m k => c) = ev • (fun _ => c) := heig
      have h_eq : c = ev * c := by
        have := congrFun this (⟨baseSet m k, baseSet_card m k hk hkm⟩ : Slice m k)
        simp at this
        exact this
      have : c * (1 - ev) = 0 := by linarith
      have : 1 - ev = 0 := by
        have := mul_eq_zero.mp this
        cases this with
        | inl h => exact absurd h hc_zero
        | inr h => exact h
      linarith
  · -- g ≠ 0, so f has non-trivial degree-1 part
    right


    -- The mean-zero part of `polyFilt 1` lies in `degreeSubspace 1`
    have hg_in_deg1 : g ∈ degreeSubspace m k 1 := by
      -- Write `g = g₀ + g₁` with `g₀ ∈ polyFilt 0` and `g₁ ∈ degreeSubspace 1`; then `avg g = 0`
      -- forces `g₀ = 0`

      have : Nonempty (Slice m k) := ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩

      have hg_in' := hg_in_polyFilt
      rw [polyFilt_succ m k 0] at hg_in'

      rw [Submodule.mem_sup] at hg_in'
      obtain ⟨g₀, hg₀_mem, g₁, hg₁_mem, hg_eq⟩ := hg_in'

      -- `polyFilt 0 = span {1}`, so `g₀` is constant
      rw [polyFilt_zero] at hg₀_mem
      obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hg₀_mem
      have hg₀_const : g₀ = (fun _ : Slice m k => c₀) := by
        ext S
        have := congrFun hc₀.symm S
        simp only [Pi.smul_apply, smul_eq_mul, mul_one] at this
        exact this

      -- `avg g₁ = 0`: `degreeSubspace 1` is spanned by the `ψ_i`, which have mean zero
      have h_avg_g₁ : avg g₁ = 0 := by
        have hg₁_mem' : g₁ ∈ degreeSubspace m k 1 := by simpa using hg₁_mem
        unfold degreeSubspace at hg₁_mem'
        clear hg₁_mem hg_eq
        induction hg₁_mem' using Submodule.span_induction with
        | mem f hf =>
          obtain ⟨I, hI_card, hf_eq⟩ := hf
          subst hf_eq
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hI_card
          subst hi
          rw [monomial_singleton]
          have h := mean_centeredCoordIndicator hk (le_of_lt hkm) i
          unfold mean at h
          exact h
        | zero => unfold avg; simp
        | add x y _ _ hx hy =>
          unfold avg at hx hy ⊢
          simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
          linarith
        | smul a x _ hx =>
          unfold avg at hx ⊢
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
          rw [hx, mul_zero]

      -- `avg g = c₀ + avg g₁`, so `c₀ = 0`
      have h_avg_eq : avg g = c₀ + avg g₁ := by
        have hg_eq' : g = g₀ + g₁ := hg_eq.symm
        rw [hg_eq', hg₀_const]
        unfold avg
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div]
        have hcard_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp
      rw [hg_avg, h_avg_g₁] at h_avg_eq
      have hc₀_zero : c₀ = 0 := by linarith

      -- Hence `g = g₁ ∈ degreeSubspace 1`
      have hg_eq' : g = g₀ + g₁ := hg_eq.symm
      have hg₀_zero : g₀ = 0 := by
        rw [hg₀_const, hc₀_zero]
        rfl
      rw [hg_eq', hg₀_zero, zero_add]
      simpa using hg₁_mem

    -- degreeSubspace 1 ⊆ Edeg 1
    have hg_in_Edeg1 : g ∈ Edeg m k 1 :=
      degreeSubspace_le_Edeg m k 1 hk hkm (by omega : 1 ≤ 1) hg_in_deg1

    -- So Pg = λ_1 g
    have hPg : markovOpLinear g = lambdaDeg m k 1 • g := by
      rw [Edeg, Module.End.mem_eigenspace_iff] at hg_in_Edeg1
      exact hg_in_Edeg1

    have hP_decomp : markovOpLinear f = (fun _ => c) + lambdaDeg m k 1 • g := by
      rw [hf_decomp]
      simp only [map_add, hPc, hPg]

    rw [hP_decomp] at heig
    rw [hf_decomp] at heig

    have h_eq : ∀ S, c + lambdaDeg m k 1 * g S = ev * c + ev * g S := by
      intro S
      have := congrFun heig S
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [mul_add] at this
      exact this

    -- Taking any S where g S ≠ 0 (such S exists since g ≠ 0)
    have ⟨S, hgS_ne⟩ : ∃ S : Slice m k, g S ≠ 0 := by
      by_contra h
      push Not at h
      apply hg_zero
      ext S
      exact h S

    have h_at_S := h_eq S

    by_cases hev_eq : ev = lambdaDeg m k 1
    · exact hev_eq
    · -- ev ≠ λ_1

      exfalso
      have h_diff_ne : lambdaDeg m k 1 - ev ≠ 0 := sub_ne_zero.mpr (Ne.symm hev_eq)


      have h_rel : ∀ S, c * (1 - ev) = g S * (ev - lambdaDeg m k 1) := by
        intro S
        have h := h_eq S
        linarith

      -- `g` is constant
      have hg_const : ∀ S, g S = c * (1 - ev) / (ev - lambdaDeg m k 1) := by
        intro S
        have h := h_rel S
        have h' : g S * (ev - lambdaDeg m k 1) = c * (1 - ev) := h.symm
        by_cases hev_eq' : ev - lambdaDeg m k 1 = 0
        · have : ev = lambdaDeg m k 1 := sub_eq_zero.mp hev_eq'
          exact absurd this hev_eq
        · field_simp [hev_eq'] at h' ⊢
          linarith

      -- But g is constant and has mean 0, so g = 0
      have hg_zero' : g = 0 := by
        ext S
        rw [hg_const S]
        have h_avg_g : avg g = c * (1 - ev) / (ev - lambdaDeg m k 1) := by
          unfold avg
          have h_sum : ∑ S : Slice m k, g S =
              (Fintype.card (Slice m k)) * (c * (1 - ev) / (ev - lambdaDeg m k 1)) := by
            rw [Finset.sum_congr rfl (fun S _ => hg_const S)]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [h_sum]
          have hcard_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := slice_card_ne_zero (le_of_lt hkm)
          field_simp [hcard_ne]
        rw [hg_avg] at h_avg_g
        simp only [Pi.zero_apply]
        linarith

      exact hg_zero hg_zero'



end Slice.Fourier
