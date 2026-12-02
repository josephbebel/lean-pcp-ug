import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Slice.Basic
import Slice.MarkovOp
import Slice.Fourier
import Slice.Fourier.AnnihilatingPoly
import Slice.Dictator.Extraction
open Finset

/-!
# Harmonic heat operator

The harmonic heat operator `H_ρ` on the Johnson slice: it multiplies the degree-`d` component
`f^{=d} = degreeProj d f` by `ρ^{d(1-(d-1)/n)}`. The file shows that `H_ρ` preserves constants
(`harmonicHeat_const`) and acts diagonally on degree components (`harmonicHeat_degreeProj`).

## References

* Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*
-/

namespace Slice

open BigOperators Real Slice.Fourier

variable {n r : ℕ}

/-! ## Lemmas for Majority is Stablest

The proof of Majority is Stablest on the slice (Theorem 6.3 of Filmus–Kindler–Mossel–Wimmer)
regularizes `f` to `H_{1-δ} f`, bounds the change in noise stability, and then transfers to
Gaussian space by the invariance principle, where Borell's theorem applies.
-/

/-- The harmonic heat operator `H_ρ f = ∑_{d ≤ maxDeg n r} ρ^{d(1-(d-1)/n)} f^{=d}`.

It fixes constants and, for `ρ` close to `1`, mainly damps high-degree components. The proof of
Majority is Stablest applies it as `g = H_{1-δ} f`. -/
noncomputable def harmonicHeat {n r : ℕ} (ρ : ℝ) (f : Slice n r → ℝ) : Slice n r → ℝ :=
  fun S => ∑ d ∈ Finset.range (maxDeg n r + 1),
    ρ^((d : ℝ) * (1 - ((d : ℝ) - 1) / (n : ℝ))) *
    degreeProj d f S

/-- The degree-`d` projection of a constant function is zero for `0 < d ≤ maxDeg n r`.

Constants are eigenvectors of the Markov operator with eigenvalue `λ_0 = 1`, and
`degreeProj d = aeval P (lagrangeProj n r d)` with `lagrangeProj n r d` vanishing at `λ_0`. -/
lemma degreeProj_const_of_pos {n r : ℕ} (d : ℕ) (c : ℝ) (hd : 0 < d)
    (hr : 0 < r) (hrn : r < n) (hd_bound : d ≤ maxDeg n r) :
    degreeProj d (fun _ : Slice n r => c) = fun _ => 0 := by

  unfold degreeProj
  ext S

  -- Constants are eigenvectors with eigenvalue `λ_0 = 1`.
  have h_const_eigen : markovOpLinear (fun _ : Slice n r => c) =
      lambdaDeg n r 0 • (fun _ => c) := by
    rw [lambdaDeg_zero]
    simp only [one_smul]
    ext T
    simp only [markovOpLinear]
    have h := _root_.Slice.markovOp_preserves_constants hr hrn c
    exact congr_fun h T

  by_cases hc : c = 0
  · -- Case `c = 0`.
    simp only [hc]
    have h_map_zero : (Polynomial.aeval markovOpLinear (lagrangeProj n r d)) (0 : Slice n r → ℝ) = (0 : Slice n r → ℝ) :=
      (Polynomial.aeval markovOpLinear (lagrangeProj n r d)).map_zero
    show ((Polynomial.aeval markovOpLinear (lagrangeProj n r d)) (fun _ => 0)) S = 0
    rw [show (fun _ : Slice n r => 0) = (0 : Slice n r → ℝ) from rfl]
    rw [h_map_zero]
    rfl
  · -- Case `c ≠ 0`: `aeval P p v = p(μ) • v` for an eigenvector `v` with eigenvalue `μ`.
    have h_ne : (fun _ : Slice n r => c) ≠ 0 := by
      intro h_eq
      have : c = 0 := by
        have : Inhabited (Slice n r) := ⟨⟨_root_.Slice.baseSet n r, baseSet_card n r hr hrn⟩⟩
        simpa using congr_fun h_eq default
      exact hc this

    have h_in_eigenspace : (fun _ : Slice n r => c) ∈ Module.End.eigenspace markovOpLinear (lambdaDeg n r 0) := by
      rw [Module.End.mem_eigenspace_iff]
      exact h_const_eigen

    have h_has_eigenvec : Module.End.HasEigenvector markovOpLinear (lambdaDeg n r 0) (fun _ : Slice n r => c) :=
      ⟨h_in_eigenspace, h_ne⟩

    have h_aeval := Module.End.aeval_apply_of_hasEigenvector
      (p := lagrangeProj n r d) h_has_eigenvec

    -- `L_d(λ_0) = 0` for `d > 0`.
    have h_eval : Polynomial.eval (lambdaDeg n r 0)
        (lagrangeProj n r d) = 0 := by
      rw [lagrangeProj_eval n r d 0 hr hrn hd_bound (by omega : 0 ≤ maxDeg n r)]
      simp [ite_eq_right (by omega : d ≠ 0)]

    rw [h_aeval]
    simp only [Pi.smul_apply, smul_eq_mul, h_eval, zero_mul]

/-- The degree-0 projection of a constant function is the constant itself. -/
lemma degreeProj_zero_const {n r : ℕ} (c : ℝ)
    (hr : 0 < r) (hrn : r < n) :
    degreeProj 0 (fun _ : Slice n r => c) = fun _ => c := by

  unfold degreeProj
  ext S

  -- Constants are eigenvectors with eigenvalue `λ_0 = 1`.
  have h_const_eigen : markovOpLinear (fun _ : Slice n r => c) =
      lambdaDeg n r 0 • (fun _ => c) := by
    rw [lambdaDeg_zero]
    simp only [one_smul]
    ext T
    simp only [markovOpLinear]
    have h := _root_.Slice.markovOp_preserves_constants hr hrn c
    exact congr_fun h T

  by_cases hc : c = 0
  · -- Case `c = 0`.
    simp only [hc]
    have h_map_zero : (Polynomial.aeval markovOpLinear (lagrangeProj n r 0)) (0 : Slice n r → ℝ) = (0 : Slice n r → ℝ) :=
      (Polynomial.aeval markovOpLinear (lagrangeProj n r 0)).map_zero
    exact congr_fun h_map_zero S
  · -- Case `c ≠ 0`: `aeval P p v = p(μ) • v` for an eigenvector `v` with eigenvalue `μ`.
    have h_ne : (fun _ : Slice n r => c) ≠ 0 := by
      intro h_eq
      have : c = 0 := by
        have : Inhabited (Slice n r) := ⟨⟨_root_.Slice.baseSet n r, baseSet_card n r hr hrn⟩⟩
        simpa using congr_fun h_eq default
      exact hc this

    have h_in_eigenspace : (fun _ : Slice n r => c) ∈ Module.End.eigenspace markovOpLinear (lambdaDeg n r 0) := by
      rw [Module.End.mem_eigenspace_iff]
      exact h_const_eigen

    have h_has_eigenvec : Module.End.HasEigenvector markovOpLinear (lambdaDeg n r 0) (fun _ : Slice n r => c) :=
      ⟨h_in_eigenspace, h_ne⟩

    have h_aeval := Module.End.aeval_apply_of_hasEigenvector
      (p := lagrangeProj n r 0) h_has_eigenvec

    -- `L_0(λ_0) = 1`.
    have h_eval : Polynomial.eval (lambdaDeg n r 0)
        (lagrangeProj n r 0) = 1 := by
      rw [lagrangeProj_eval n r 0 0 hr hrn (by omega) (by omega)]
      simp

    have : (Polynomial.aeval markovOpLinear (lagrangeProj n r 0)) (fun _ : Slice n r => c) S = c := by
      rw [h_aeval]
      simp only [Pi.smul_apply, smul_eq_mul, h_eval, one_mul]
    exact this

/-- The heat operator `H_ρ` preserves constants: the degree-0 projection of a constant `c` is
`c` and the higher projections vanish. -/
lemma harmonicHeat_const {n r : ℕ} (ρ : ℝ) (c : ℝ)
    (hr : 0 < r) (hrn : r < n) :
    harmonicHeat ρ (fun _ : Slice n r => c) = fun _ => c := by
  ext S
  unfold harmonicHeat
  -- Split off the `d = 0` term.
  rw [show Finset.range (maxDeg n r + 1) =
            insert 0 (Finset.range (maxDeg n r + 1) \ {0}) by
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_range]
        omega]
  rw [Finset.sum_insert]
  · simp only [Nat.cast_zero, zero_mul]
    have h0 := congr_fun (degreeProj_zero_const c hr hrn) S
    have h_rest : ∑ d ∈ Finset.range (maxDeg n r + 1) \ {0},
             ρ ^ ((d : ℝ) * (1 - ((d : ℝ) - 1) / (n : ℝ))) *
             degreeProj d (fun _ : Slice n r => c) S = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_range] at hd
      have hd_pos : 0 < d := by omega
      have hd_bound : d ≤ maxDeg n r := by omega
      have h_proj_zero := congr_fun (degreeProj_const_of_pos d c hd_pos hr hrn hd_bound) S
      rw [h_proj_zero]
      simp
    rw [h_rest]
    norm_num [h0]
  · simp only [Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false,
               not_false_eq_true]


/-- `H_ρ` acts diagonally on degree components:
`degreeProj s (harmonicHeat ρ f) = ρ^{s(1-(s-1)/n)} · degreeProj s f` for `s ≤ maxDeg n r`.

This follows from linearity of `degreeProj`, idempotency `degreeProj s (f^{=s}) = f^{=s}` and
orthogonality `degreeProj s (f^{=d}) = 0` for `d ≠ s`. -/
lemma harmonicHeat_degreeProj {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (s : ℕ) (hs : s ≤ maxDeg n r) (f : Slice n r → ℝ) :
    degreeProj s (harmonicHeat ρ f) =
    fun S => ρ^((s : ℝ) * (1 - ((s : ℝ) - 1) / (n : ℝ))) * degreeProj s f S := by
  let exp : ℕ → ℝ := fun d => (d : ℝ) * (1 - ((d : ℝ) - 1) / (n : ℝ))
  ext S
  unfold harmonicHeat
  -- `degreeProj s` is linear.
  have h_sum := @degreeProj_map_sum n r s ℕ (Finset.range (maxDeg n r + 1))
      (fun d => fun T => ρ^(exp d) * degreeProj d f T)
  have h_at_S := congr_fun h_sum S
  simp only [Finset.sum_apply] at h_at_S
  have h_lhs_eq : degreeProj s (fun T => ∑ d ∈ Finset.range (maxDeg n r + 1),
      ρ^(exp d) * degreeProj d f T) S =
    (∑ d ∈ Finset.range (maxDeg n r + 1), fun T => ρ^(exp d) * degreeProj d f T)^{=s} S := by
    congr 2
    ext T
    simp only [Finset.sum_apply]
  rw [h_lhs_eq, h_at_S]
  -- Only the term `d = s` contributes.
  have hs_mem : s ∈ Finset.range (maxDeg n r + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
  rw [← Finset.insert_erase hs_mem, Finset.sum_insert (Finset.notMem_erase s _)]
  -- The `s`-term: `degreeProj s (ρ^{exp s} f^{=s}) = ρ^{exp s} f^{=s}` by idempotency.
  have h_s_term : (fun T => ρ^(exp s) * degreeProj s f T)^{=s} S = ρ^(exp s) * degreeProj s f S := by
    have h_smul := @degreeProj_map_smul n r s (ρ^(exp s)) (degreeProj s f)
    have h_eq_smul : (fun T => ρ^(exp s) * degreeProj s f T) = ρ^(exp s) • (degreeProj s f) := by
      ext T; simp [Pi.smul_apply]
    rw [h_eq_smul, h_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h_idem := degreeProj_idempotent hr hrn s hs f
    rw [congr_fun h_idem S]
  rw [h_s_term]
  -- The other terms vanish by orthogonality.
  have h_rest : ∑ d ∈ Finset.erase (Finset.range (maxDeg n r + 1)) s,
      (fun T => ρ^(exp d) * degreeProj d f T)^{=s} S = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_erase] at hd
    obtain ⟨hne, hd_range⟩ := hd
    have hd_bound : d ≤ maxDeg n r := by simp only [Finset.mem_range] at hd_range; omega
    have h_smul := @degreeProj_map_smul n r s (ρ^(exp d)) (degreeProj d f)
    have h_eq_smul : (fun T => ρ^(exp d) * degreeProj d f T) = ρ^(exp d) • (degreeProj d f) := by
      ext T; simp [Pi.smul_apply]
    rw [h_eq_smul, h_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h_orthog := degreeProj_orthog hr hrn s d hne.symm hs hd_bound f
    rw [congr_fun h_orthog S]
    ring
  rw [h_rest, add_zero]

end Slice
