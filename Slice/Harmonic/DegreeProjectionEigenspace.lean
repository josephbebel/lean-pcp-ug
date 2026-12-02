import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Slice.Basic
import Slice.MarkovOp
import Slice.Fourier
import Slice.Fourier.AnnihilatingPoly
import Slice.Fourier.Parseval
open scoped Slice.Markov
open Finset

/-!
# Degree projections as eigenspace projections

Structural facts about the degree projection `degreeProj d` on the slice, which is
`aeval (lagrangeProj n r d)` applied to the Markov operator `markovOpLinear` of the Johnson
walk: the Lagrange polynomial `lagrangeProj n r d` is `1` at the eigenvalue `λ_d` and `0` at the
other eigenvalues, so `degreeProj d` maps into the eigenspace `Edeg n r d` and is the identity on
it (`degreeProj_as_projection`). For `d = 0`, the eigenspace `Edeg n r 0` is the space of constant
functions (`Edeg_zero_eq_constants`), `degreeProj 0 f` is the constant function with value the
average of `f` (`proj_onto_constant`), and hence `degreeProj 0` preserves sums and
nonnegativity.
-/

namespace Slice
open Probability

open BigOperators Real Slice.Fourier

variable {n r : ℕ}

/-! #### Constants and eigenvectors of the Markov operator -/

/-- The Markov operator fixes constant functions: `markovOpLinear (fun _ => c) = fun _ => c`. -/
lemma markovOpLinear_const {n r : ℕ} (hr : 0 < r) (hrn : r < n) (c : ℝ) :
    markovOpLinear (fun _ : Slice n r => c) = fun _ => c := by
  ext S
  unfold markovOpLinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have h_sum : ∑ ab ∈ (transitions S).attach, c = (transitions S).card * c := by
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  rw [h_sum]
  -- Each set has `r(n-r)` transitions (`card_transitions`).
  have h_card : (transitions S).card = r * (n - r) := card_transitions S
  rw [h_card]
  have h_cast : ((r * (n - r) : ℕ) : ℝ) = (r : ℝ) * (n - r : ℝ) := by
    rw [Nat.cast_mul]
    congr 1
    exact Nat.cast_sub hrn.le
  rw [h_cast]
  have h_r_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h_sub_pos : (n - r : ℝ) ≠ 0 := by
    rw [← Nat.cast_sub hrn.le]
    exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hrn).ne'
  field_simp [h_r_pos, h_sub_pos]

/-- The fixed points of `markovOpLinear` are exactly the constant functions, for `0 < r < n`.
The forward direction is the maximum principle
`Slice.Fourier.markovOp_invariant_implies_constant`. -/
lemma markovOpLinear_fixed_point_iff_constant {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) :
    markovOpLinear f = f ↔ ∃ c : ℝ, f = fun _ => c := by
  constructor
  · intro hf
    have hf' : markovOp f = f := by
      unfold markovOp
      exact hf
    obtain ⟨c, hc⟩ := _root_.Slice.Fourier.markovOp_invariant_implies_constant n r hr hrn f hf'
    use c
    ext S
    exact hc S
  · intro ⟨c, hc⟩
    rw [hc]
    exact markovOpLinear_const hr hrn c

/-- If `g` lies in the `λ`-eigenspace of `markovOpLinear`, then so does `p(markovOpLinear) g` for
every polynomial `p` (it equals `p(λ) • g`); the statement is phrased as the existence of an
eigenvalue `μ` (here `μ = λ`) with `p(markovOpLinear) g` in the `μ`-eigenspace or zero. -/
lemma aeval_maps_eigenvector {n r : ℕ} (p : Polynomial ℝ) (lam : ℝ)
    (g : Slice n r → ℝ) (hg : g ∈ Module.End.eigenspace markovOpLinear lam) :
    ∃ mu : ℝ, (Polynomial.aeval markovOpLinear p) g ∈ Module.End.eigenspace markovOpLinear mu ∨
              (Polynomial.aeval markovOpLinear p) g = 0 := by
  by_cases hg_zero : g = 0
  · use lam
    right
    rw [hg_zero]
    simp
  · -- `p(T) g = p(λ) • g` lies in the `λ`-eigenspace.
    use lam
    left
    have h_has_eig : Module.End.HasEigenvector markovOpLinear lam g := by
      rw [Module.End.hasEigenvector_iff]
      exact ⟨hg, hg_zero⟩
    have h_aeval := Module.End.aeval_apply_of_hasEigenvector (p := p) h_has_eig
    rw [h_aeval]
    exact Submodule.smul_mem _ _ hg

/-- The Lagrange interpolation polynomial `lagrangeProj n r d` evaluates to `1` at the eigenvalue
`λ_d = lambdaDeg n r d`. -/
lemma lagrangeProj_eval_at_eigenvalue {n r d : ℕ} (hr : 0 < r) (hrn : r < n) (hd : d ≤ maxDeg n r) :
    (lagrangeProj n r d).eval (lambdaDeg n r d) = 1 := by
  have h := lagrangeProj_eval n r d d hr hrn hd hd
  simp only [ite_true] at h
  show (lagrangeProj n r d).eval (lambdaDeg n r d) = 1
  exact h

/-- The Lagrange interpolation polynomial `lagrangeProj n r d` evaluates to `0` at the eigenvalue
`λ_k` for `k ≠ d`, `k ≤ maxDeg n r`. -/
lemma lagrangeProj_eval_at_other_eigenvalue {n r d k : ℕ}
    (hr : 0 < r) (hrn : r < n)
    (hd : d ≤ maxDeg n r) (hk : k ≤ maxDeg n r) (hdk : d ≠ k) :
    (lagrangeProj n r d).eval (lambdaDeg n r k) = 0 := by
  have h := lagrangeProj_eval n r d k hr hrn hd hk
  simp only [ite_eq_right hdk] at h
  exact h

/-- For `d ≤ maxDeg n r`, `degreeProj d` is a projection onto the eigenspace `Edeg n r d`:
`degreeProj d f ∈ Edeg n r d` for every `f`, and `degreeProj d g = g` for `g ∈ Edeg n r d`. -/
lemma degreeProj_as_projection {n r d : ℕ} (hr : 0 < r) (hrn : r < n)
    (hd : d ≤ maxDeg n r) (f : Slice n r → ℝ) :
    degreeProj d f ∈ Edeg n r d ∧
    ∀ g ∈ Edeg n r d, degreeProj d g = g := by
  constructor
  · unfold Edeg
    rw [Module.End.mem_eigenspace_iff]
    have h_markov := markovOp_degreeProj hr hrn d hd f
    unfold markovOp at h_markov
    change (fun S => P f^{=d} S) = fun S => lambdaDeg n r d * f^{=d} S
    exact h_markov
  · intro g hg
    unfold degreeProj
    by_cases hg_zero : g = 0
    · rw [hg_zero]
      simp
    · -- `p(T) g = p(λ_d) • g` and `lagrangeProj n r d` is `1` at `λ_d`.
      have h_has_eig : Module.End.HasEigenvector markovOpLinear (lambdaDeg n r d) g := by
        rw [Module.End.hasEigenvector_iff]
        exact ⟨hg, hg_zero⟩
      have h_aeval := Module.End.aeval_apply_of_hasEigenvector (p := lagrangeProj n r d) h_has_eig
      rw [h_aeval]
      rw [lagrangeProj_eval_at_eigenvalue hr hrn hd]
      simp

/-- For `0 < r < n`, the eigenspace `Edeg n r 0` of the Johnson walk for the eigenvalue
`λ₀ = 1` is the one-dimensional space spanned by the constant function `1`. -/
lemma Edeg_zero_eq_constants {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    Edeg n r 0 = Submodule.span ℝ {fun _ : Slice n r => (1 : ℝ)} := by
  apply le_antisymm
  · 
    -- A `λ₀ = 1` eigenvector is a fixed point, hence constant.
    intro f hf
    unfold Edeg at hf
    rw [Module.End.mem_eigenspace_iff] at hf
    have h_lambda_zero : lambdaDeg n r 0 = 1 := by
      unfold lambdaDeg
      simp
    rw [h_lambda_zero] at hf
    simp at hf
    have ⟨c, hc⟩ := markovOpLinear_fixed_point_iff_constant hr hrn f |>.mp hf
    rw [hc]
    rw [Submodule.mem_span_singleton]
    use c
    ext x
    simp [Pi.smul_apply, smul_eq_mul]
  · 
    -- The constant function `1` is fixed by the Markov operator.
    rw [Submodule.span_le]
    intro f hf
    simp at hf
    rw [hf]
    unfold Edeg
    simp only [SetLike.mem_coe]
    rw [Module.End.mem_eigenspace_iff]
    have h_lambda_zero : lambdaDeg n r 0 = 1 := by
      unfold lambdaDeg
      simp
    rw [h_lambda_zero]
    simp
    exact markovOpLinear_const hr hrn 1

/-- For `0 < r < n`, `degreeProj 0 f` is the constant function whose value is the average of
`f` over the slice. -/
lemma proj_onto_constant {n r : ℕ} (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    degreeProj 0 f = fun _ => (∑ T, f T) / Fintype.card (Slice n r) := by
  -- `degreeProj 0 f` is constant, and the higher projections have sum zero since they are
  -- orthogonal to the constants; so the constant is the average of `f`.
  have h_in_span : degreeProj 0 f ∈ Edeg n r 0 := by
    exact (degreeProj_as_projection hr hrn (by omega : 0 ≤ maxDeg n r) f).1

  rw [Edeg_zero_eq_constants hr hrn] at h_in_span
  rw [Submodule.mem_span_singleton] at h_in_span
  obtain ⟨c, hc⟩ := h_in_span
  have h_eq : degreeProj 0 f = fun _ => c := by
    rw [← hc]
    ext S
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h_eq]


  -- `f = ∑_d degreeProj d f`.
  have h_complete := degreeProj_complete hr hrn f
  have h_sum : ∑ S : Slice n r, f S = ∑ S : Slice n r, ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f S := by
    congr 1
  rw [h_sum, Finset.sum_comm]
  -- For `d ≠ 0`, `degreeProj d f ⊥ 1`, so `∑_S degreeProj d f S = 0`.
  have h_only_zero : ∑ d ∈ Finset.range (maxDeg n r + 1), ∑ S : Slice n r, degreeProj d f S =
                      ∑ S : Slice n r, degreeProj 0 f S := by
    rw [Finset.sum_eq_single 0]
    · intro d hd_lt hd_ne
      have h_bound : d ≤ maxDeg n r := by
        simp only [Finset.mem_range] at hd_lt; omega
      have h_orthog : l2Inner (degreeProj d f) (fun (_ : Slice n r) => 1) = 0 := by
        have h_const_proj : degreeProj 0 (fun (_ : Slice n r) => 1) = (fun _ => 1) := by
          have h_in : (fun _ : Slice n r => (1 : ℝ)) ∈ Edeg n r 0 := by
            rw [Edeg_zero_eq_constants hr hrn]
            exact Submodule.subset_span (Set.mem_singleton _)
          have h_proj := (degreeProj_as_projection hr hrn (by omega : 0 ≤ maxDeg n r) (fun _ => (1 : ℝ))).2 _ h_in
          convert h_proj
        rw [← h_const_proj]
        exact l2Inner_degreeProj_orthog hr hrn d 0 hd_ne h_bound (by omega) f (fun _ => 1)
      unfold l2Inner avg at h_orthog
      simp only [mul_one] at h_orthog
      have h_card_pos := card_slice_pos (by omega : r ≤ n)
      have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_card_pos.ne'
      rw [div_eq_iff h_card_ne, zero_mul] at h_orthog
      exact h_orthog
    · simp
  rw [h_only_zero]
  ext S; simp
  have h_card_pos := card_slice_pos (by omega : r ≤ n)
  have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_card_pos.ne'
  rw [show (n.choose r : ℝ) = (Fintype.card (Slice n r) : ℝ) from congr_arg Nat.cast Slice.card.symm]
  rw [eq_div_iff h_card_ne, mul_comm]
  calc (Fintype.card (Slice n r) : ℝ) * c
      = ∑ T : Slice n r, c := by simp [nsmul_eq_mul, mul_comm]
    _ = ∑ S : Slice n r, degreeProj 0 f S := by
          congr 1
          ext T
          convert (congr_fun h_eq T).symm

/-- `degreeProj 0` preserves the total sum: `∑_S (degreeProj 0 f) S = ∑_S f S`. -/
lemma degreeProj_zero_preserves_sum {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) :
    ∑ S : Slice n r, (degreeProj 0 f) S = ∑ S : Slice n r, f S := by
  rw [proj_onto_constant hr hrn]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_card_pos := card_slice_pos (by omega : r ≤ n)
  have h_card : (Fintype.card (Slice n r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_card_pos.ne'
  rw [mul_div_cancel₀ _ h_card]

/-- `degreeProj 0` maps nonnegative functions to nonnegative functions, since `degreeProj 0 f` is
the constant function with value the average of `f`. -/
lemma degreeProj_zero_preserves_nonneg {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∀ S, 0 ≤ degreeProj 0 f S := by
  intro S
  have h_constant : ∃ c : ℝ, 0 ≤ c ∧ degreeProj 0 f = fun _ => c := by
    use (∑ T : Slice n r, f T) / Fintype.card (Slice n r)
    constructor
    · apply div_nonneg
      · apply Finset.sum_nonneg
        intro T _
        exact hf T
      · exact Nat.cast_nonneg _
    · exact proj_onto_constant hr hrn f
  obtain ⟨c, hc_nonneg, hc_eq⟩ := h_constant
  rw [hc_eq]
  exact hc_nonneg


end Slice
