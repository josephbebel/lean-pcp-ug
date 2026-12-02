import Invariance.FKMW.L2Invariance.Eigenvalues
import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.L2Orthogonality
open Finset

/-!
# Step C of Lemma 5.2: reduce L2 invariance to scalar comparisons

This file proves the *algebraic* part of Step C of the proof of Lemma 5.2 of
Filmus–Kindler–Mossel–Wimmer:

1. diagonalize the `ν_ℓ` quadratic form `Q_ℓ` on `Slice n r` by degree (`sliceL2Scalar`);
2. diagonalize the Gaussian quadratic form `Q_p(f) = E_{𝒢_p}[(harmonicExtension f)²]` by degree
   (`gaussianL2Scalar`);
3. reduce `Q_ℓ(f) ≤ (1+ε) * Q_p(f)` to an inequality between the degree scalars
   (`harmonicExtensionL2OnSliceSize_le_mul_gaussianMeanP_of_scalar_le`).

The analytic part of Lemma 5.2, the scalar comparison under the p-like hypothesis on `ℓ`, is in
`Invariance.FKMW.L2Invariance.PLike`.
-/

namespace Invariance.FKMW
open Slice

open BigOperators Real

/-! ## Cube-side (Gaussian/product) scalar decomposition -/

/-- The degree scalars `c(s)` of the Gaussian quadratic form: a sequence, chosen by
`Classical.choose`, with `E_{𝒢_p}[(harmonicExtension f)²] = ∑_s c(s) ‖degreeProj s f‖²` for every
`f` (`gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul`), the sum running over
`s ≤ maxDeg n r`; values at larger `s` do not enter. -/
noncomputable def gaussianL2Scalar (n r : ℕ) [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) : ℕ → ℝ :=
  Classical.choose
    (exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul
      (n := n) (r := r) hr hrn p hp_pos hp_lt_one)

lemma gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul
    {n r : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ) :
    gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        (gaussianL2Scalar (n := n) (r := r) hr hrn p hp_pos hp_lt_one s) *
          l2NormSq (n := n) (m := r) (degreeProj s f) := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  simpa [gaussianL2Scalar] using
    (Classical.choose_spec
      (exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul
        (n := n) (r := r) hr hrn p hp_pos hp_lt_one) f)

/-! ## Scalar nonnegativity on degree eigenspaces -/

lemma gaussianL2Scalar_nonneg_of_mem_Edeg
    {n r s : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hs : s ≤ maxDeg n r) :
    0 ≤ gaussianL2Scalar (n := n) (r := r) hr hrn p hp_pos hp_lt_one s := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- Pick a nonzero vector in `Edeg s` and use that `gaussianMeanP` of a square is nonnegative.
  have hne_bot :
      _root_.Slice.Fourier.Edeg n r s ≠ ⊥ :=
    Edeg_nontrivial_spectral (m := n) (k := r) (d := s) hr hrn (by simpa [maxDeg] using hs)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v, hvE, hv0⟩
  have hvnorm_ne : l2NormSq (n := n) (m := r) v ≠ 0 :=
    l2NormSq_ne_zero_of_ne_zero (n := n) (r := r) v hv0
  -- On `Edeg s`, the Gaussian form is scalar.
  have hscalar :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) v x) ^ 2) =
        gaussianL2Scalar (n := n) (r := r) hr hrn p hp_pos hp_lt_one s *
          l2NormSq (n := n) (m := r) v := by
    -- Collapse the degree sum as in `Invariance.FKMW.L2Invariance.Eigenvalues`.
    have hdecomp :=
      gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul
        (n := n) (r := r) hr hrn p hp_pos hp_lt_one v
    -- Use the `degreeProj` Kronecker identity on `Edeg s`.
    have hs_mem : s ∈ Finset.range (maxDeg n r + 1) := by
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hs)
    have hproj_self : degreeProj (m := n) (k := r) s v = v :=
      degreeProj_eq_self_of_mem_Edeg (n := n) (r := r) (d := s) (hr := hr) (hrn := hrn) hs v hvE
    have hproj_zero :
        ∀ t : ℕ, t ∈ Finset.range (maxDeg n r + 1) → t ≠ s →
          degreeProj (m := n) (k := r) t v = 0 := by
      intro t ht hts
      have ht' : t ≤ maxDeg n r := Nat.le_of_lt_succ (Finset.mem_range.1 ht)
      exact
        degreeProj_eq_zero_of_mem_Edeg (n := n) (r := r) (s := t) (d := s)
          (hr := hr) (hrn := hrn) (hs := ht') (hd := hs) hts v hvE
    rw [hdecomp]
    refine (Finset.sum_eq_single s ?_ ?_).trans ?_
    · intro t ht hts
      have hproj : degreeProj (m := n) (k := r) t v = 0 := hproj_zero t ht hts
      simp [hproj, l2NormSq, l2Inner, Probability.avg]
    · intro hs_not
      exact False.elim (hs_not hs_mem)
    · simp [hproj_self, l2NormSq, l2Inner]
  have hnonneg :
      0 ≤ gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) v x) ^ 2) := by
    -- Use the coefficientwise expansion of `gaussianMeanP` for squared harmonic extensions.
    -- This is a sum of squares with nonnegative weights.
    have h :=
      gaussianMeanP_harmonicExtension_sq_eq_sum_coeff_sq_weighted
        (n := n) (r := r) (f := v) (p := p) hp_pos hp_lt_one
    -- Rewrite and apply `sum_nonneg`.
    rw [h]
    refine Finset.sum_nonneg ?_
    intro S hS
    -- each summand is `weight * (coeff S)^2`, with `weight ≥ 0`.
    have hp1p_nonneg : 0 ≤ p * (1 - p) := by
      have h1p : 0 ≤ 1 - p := by linarith [hp_lt_one]
      exact mul_nonneg hp_pos.le h1p
    have hw : 0 ≤ (p * (1 - p)) ^ S.card := by
      exact pow_nonneg hp1p_nonneg _
    exact mul_nonneg hw (sq_nonneg _)
  -- Conclude `0 ≤ c(s)` by dividing by `‖v‖²`.
  have : 0 ≤ gaussianL2Scalar (n := n) (r := r) hr hrn p hp_pos hp_lt_one s :=
    by
      -- `hnonneg` plus `hscalar` shows `0 ≤ c * ‖v‖²`; cancel `‖v‖² > 0`.
      have hmul_nonneg :
          0 ≤ gaussianL2Scalar (n := n) (r := r) hr hrn p hp_pos hp_lt_one s *
              l2NormSq (n := n) (m := r) v := by
        simpa [hscalar] using hnonneg
      -- `‖v‖²` is positive.
      have hvnorm_pos : 0 < l2NormSq (n := n) (m := r) v := lt_of_le_of_ne
        (l2NormSq_nonneg (n := n) (r := r) v) (Ne.symm hvnorm_ne)
      exact (mul_nonneg_iff_of_pos_right hvnorm_pos).1 hmul_nonneg
  exact this

lemma sliceL2Scalar_nonneg_of_mem_Edeg
    {n r ℓ s : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n) (hs : s ≤ maxDeg n r) :
    0 ≤ sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- Same proof pattern as the Gaussian case, using nonnegativity of an average of squares.
  have hne_bot :
      _root_.Slice.Fourier.Edeg n r s ≠ ⊥ :=
    Edeg_nontrivial_spectral (m := n) (k := r) (d := s) hr hrn (by simpa [maxDeg] using hs)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v, hvE, hv0⟩
  have hvnorm_ne : l2NormSq (n := n) (m := r) v ≠ 0 :=
    l2NormSq_ne_zero_of_ne_zero (n := n) (r := r) v hv0
  have hscalar :
      harmonicExtensionL2OnSliceSize n r ℓ v =
        sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s *
          l2NormSq (n := n) (m := r) v := by
    simpa using
      harmonicExtensionL2OnSliceSize_eq_sliceL2Scalar_mul_l2NormSq_of_mem_Edeg
        (n := n) (r := r) (ℓ := ℓ) (s := s) hr hrn hℓn hs v hvE
  have hnonneg : 0 ≤ harmonicExtensionL2OnSliceSize n r ℓ v := by
    unfold harmonicExtensionL2OnSliceSize Probability.avg
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    refine Finset.sum_nonneg ?_
    intro T hT
    exact sq_nonneg _
  have hmul_nonneg :
      0 ≤ sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s *
          l2NormSq (n := n) (m := r) v := by
    simpa [hscalar] using hnonneg
  have hvnorm_pos : 0 < l2NormSq (n := n) (m := r) v := lt_of_le_of_ne
    (l2NormSq_nonneg (n := n) (r := r) v) (Ne.symm hvnorm_ne)
  exact (mul_nonneg_iff_of_pos_right hvnorm_pos).1 hmul_nonneg

/-! ## Reduction lemma: scalar comparison implies L2 invariance -/

/-- If the slice degree scalars satisfy `sliceL2Scalar s ≤ (1 + ε) * gaussianL2Scalar s` for every
`s ≤ maxDeg n r`, then `E_{T∼ν_ℓ}[(harmonicExtension f)(1_T)²] ≤
(1 + ε) * E_{𝒢_p}[(harmonicExtension f)²]`. -/
lemma harmonicExtensionL2OnSliceSize_le_mul_gaussianMeanP_of_scalar_le
    {n r ℓ : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ)
    (ε : ℝ)
    (hscalar_le :
      ∀ s ∈ Finset.range (maxDeg n r + 1),
        (sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s) ≤
          (1 + ε) * (gaussianL2Scalar (n := n) (r := r) hr hrn p hp_pos hp_lt_one s)) :
    harmonicExtensionL2OnSliceSize n r ℓ f ≤
      (1 + ε) * gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) := by
  classical
  have hQ :=
    harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul
      (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn f
  have hG :=
    gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul
      (n := n) (r := r) hr hrn p hp_pos hp_lt_one f
  rw [hQ, hG]
  -- Push the outer scalar `(1+ε)` inside the RHS sum.
  rw [Finset.mul_sum]
  -- Termwise comparison, using nonnegativity of `‖degreeProj s f‖²`.
  have hnorm_nonneg (s : ℕ) :
      0 ≤ l2NormSq (n := n) (m := r) (degreeProj s f) :=
    l2NormSq_nonneg (n := n) (r := r) (degreeProj s f)
  refine Finset.sum_le_sum ?_
  intro s hs
  have hcoeff := hscalar_le s hs
  -- Multiply by `‖degreeProj s f‖² ≥ 0`.
  have : (sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s) *
        l2NormSq (n := n) (m := r) (degreeProj s f)
      ≤ (1 + ε) * (gaussianL2Scalar (n := n) (r := r) hr hrn p hp_pos hp_lt_one s) *
          l2NormSq (n := n) (m := r) (degreeProj s f) := by
    exact mul_le_mul_of_nonneg_right hcoeff (hnorm_nonneg s)
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

end Invariance.FKMW
