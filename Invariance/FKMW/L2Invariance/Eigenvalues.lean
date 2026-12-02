import Invariance.FKMW.L2Invariance.Diagonalization
import Slice.Harmonic.DegreeProjection
open Finset

/-!
# Degree scalars of the ℓ-slice quadratic form (Lemma 5.2)

Using the diagonalization of `Invariance.FKMW.L2Invariance.Diagonalization`, this file defines
the *degree scalars* `c_ℓ(s) = sliceL2Scalar n r ℓ … s` of the quadratic form
`Q_ℓ(f) = E_{T ~ ν_ℓ}[(harmonicExtension f)(1_T)²]` and proves that for `f` in the Johnson
eigenspace `Edeg s`

  `Q_ℓ(f) = c_ℓ(s) * ‖f‖₂²`,

so `c_ℓ(s) = Q_ℓ(f) / ‖f‖₂²` for any nonzero such `f`. That `Q_ℓ` acts as a scalar on each degree
is one ingredient of the proof of Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer, *Invariance
principle on the slice*. An explicit formula for `c_ℓ(s)` is in
`Invariance.FKMW.L2Invariance.ScalarChiAB`.
-/

namespace Invariance.FKMW
open Slice

open BigOperators

variable {n r ℓ : ℕ}

@[simp] lemma l2NormSq_zero {n r : ℕ} [DecidableEq (Fin n)] :
    l2NormSq (n := n) (m := r) (0 : Slice n r → ℝ) = 0 := by
  -- `avg` is a finite sum divided by a constant; for the zero function it is `0`.
  simp [l2NormSq, l2Inner, Probability.avg]

@[simp] lemma l2NormSq_eq_zero_of_eq_zero {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (hf : f = 0) :
    l2NormSq (n := n) (m := r) f = 0 := by
  subst hf
  simp [l2NormSq_zero (n := n) (r := r)]

lemma l2NormSq_ne_zero_of_ne_zero {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (hf : f ≠ 0) :
    l2NormSq (n := n) (m := r) f ≠ 0 := by
  classical
  -- Pick a point where `f` is nonzero, then the (finite) average of squares is positive.
  obtain ⟨S, hS⟩ : ∃ S : Slice n r, f S ≠ 0 := by
    by_contra h
    apply hf
    funext T
    have : f T = 0 := by
      by_contra hT
      exact h ⟨T, hT⟩
    simpa using this
  -- The sum of squares is positive since one summand is positive.
  have hsum_pos :
      0 < ∑ x ∈ (Finset.univ : Finset (Slice n r)), (f x) ^ 2 := by
    refine Finset.sum_pos' ?_ ?_
    · intro x hx
      exact sq_nonneg (f x)
    · refine ⟨S, by simp, ?_⟩
      exact (sq_pos_of_ne_zero (a := f S) hS)
  -- `l2NormSq` is the average of these squares, hence also positive.
  have hcard_pos : 0 < (Fintype.card (Slice n r) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨S⟩)
  have hpos : 0 < l2NormSq (n := n) (m := r) f := by
    unfold l2NormSq l2Inner Probability.avg
    have hsum_pos' : 0 < ∑ x ∈ (Finset.univ : Finset (Slice n r)), f x * f x := by
      simpa [pow_two] using hsum_pos
    exact div_pos hsum_pos' hcard_pos
  exact ne_of_gt hpos

/-! ## The `ℓ`-slice quadratic form and its degree scalars -/

set_option maxHeartbeats 400000 in
/-- The degree scalars `c_ℓ : ℕ → ℝ` of the ℓ-slice quadratic form: a choice of coefficients with

`Q_ℓ(f) = ∑_s c_ℓ(s) * ‖degreeProj s f‖²` for all `f`. -/
noncomputable def sliceL2Scalar (n r ℓ : ℕ) [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n) : ℕ → ℝ :=
  Classical.choose
    (exists_harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul
      (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn)

/-- The defining identity of `sliceL2Scalar`: `Q_ℓ(f) = ∑_s c_ℓ(s) * ‖degreeProj s f‖²`. -/
lemma harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul
    {n r ℓ : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n) (f : Slice n r → ℝ) :
    harmonicExtensionL2OnSliceSize n r ℓ f =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        (sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s) *
          l2NormSq (n := n) (m := r) (degreeProj s f) := by
  simpa [sliceL2Scalar, harmonicExtensionL2OnSliceSize] using
    (Classical.choose_spec
      (exists_harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul
        (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn) f)

/-- If `f ∈ Edeg s` with `s ≤ maxDeg n r`, then `Q_ℓ(f) = c_ℓ(s) * ‖f‖₂²`: the ℓ-slice quadratic
form acts on the degree-`s` eigenspace as multiplication by `sliceL2Scalar … s`. -/
lemma harmonicExtensionL2OnSliceSize_eq_sliceL2Scalar_mul_l2NormSq_of_mem_Edeg
    {n r ℓ s : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n) (hs : s ≤ maxDeg n r)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r s) :
    harmonicExtensionL2OnSliceSize n r ℓ f =
      (sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s) *
        l2NormSq (n := n) (m := r) f := by
  classical
  -- Normalize the `DecidableEq` instance to the canonical one used by `SliceFourier.Edeg`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hdecomp :=
    harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul
      (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn f
  -- Collapse the degree sum to the single term `s` using `degreeProj` on `Edeg s`.
  have hs_mem : s ∈ Finset.range (maxDeg n r + 1) := by
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hs)
  have hproj_self :
      degreeProj (m := n) (k := r) s f = f := by
    exact
      degreeProj_eq_self_of_mem_Edeg (n := n) (r := r) (d := s) (hr := hr) (hrn := hrn) hs f hf
  -- Off-diagonal terms vanish since `degreeProj t f = 0` for `t ≠ s`.
  have hproj_zero :
      ∀ t : ℕ, t ∈ Finset.range (maxDeg n r + 1) → t ≠ s →
        degreeProj (m := n) (k := r) t f = 0 := by
    intro t ht hts
    have ht' : t ≤ maxDeg n r := by
      exact Nat.le_of_lt_succ (Finset.mem_range.1 ht)
    exact
      degreeProj_eq_zero_of_mem_Edeg (n := n) (r := r) (s := t) (d := s)
        (hr := hr) (hrn := hrn) (hs := ht') (hd := hs) hts f hf
  rw [hdecomp]
  -- The only nonzero contribution is `t = s`.
  refine (Finset.sum_eq_single s ?_ ?_).trans ?_
  · intro t ht hts
    have hproj : degreeProj (m := n) (k := r) t f = 0 := hproj_zero t ht hts
    simp [hproj, l2NormSq, l2Inner, Probability.avg]
  · intro hs_not
    exact False.elim (hs_not hs_mem)
  · simp [hproj_self, l2NormSq, l2Inner]

/-- For nonzero `f ∈ Edeg s`, the degree scalar is the ratio `c_ℓ(s) = Q_ℓ(f) / ‖f‖₂²`. -/
lemma sliceL2Scalar_eq_div_of_mem_Edeg_of_ne_zero
    {n r ℓ s : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n) (hs : s ≤ maxDeg n r)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r s) (hf0 : f ≠ 0) :
    sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s =
      harmonicExtensionL2OnSliceSize n r ℓ f / l2NormSq (n := n) (m := r) f := by
  have hnorm_ne : l2NormSq (n := n) (m := r) f ≠ 0 :=
    l2NormSq_ne_zero_of_ne_zero (n := n) (r := r) f hf0
  have hscalar :=
    harmonicExtensionL2OnSliceSize_eq_sliceL2Scalar_mul_l2NormSq_of_mem_Edeg
      (n := n) (r := r) (ℓ := ℓ) (s := s) hr hrn hℓn hs f hf
  apply (eq_div_iff hnorm_ne).2
  simpa [mul_assoc, mul_left_comm, mul_comm] using hscalar.symm

end Invariance.FKMW
