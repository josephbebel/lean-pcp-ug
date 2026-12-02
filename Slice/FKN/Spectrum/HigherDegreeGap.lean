import Slice.FKN.Spectrum.QuadraticSpectrum

/-!
# Multislice transposition gap above degree one

The degree-two part has Dirichlet coefficient at least `2(n - 1)`.
A function orthogonal to degree two restricts to a function orthogonal
to degree one on each one-coordinate fiber. Coordinate deletion then
gives the bound on the whole orthogonal complement of degree one.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open WithLp

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

theorem mem_affineCoordinateSpan_orthogonal_iff (f : Multislice n c κ → ℝ) :
    toLp 2 f ∈ (affineCoordinateSpan κ)ᗮ ↔
      (∑ u, f u) = 0 ∧ ∀ j i, ∑ u, f u * coordIndicator j i u = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h
    constructor
    · have h1 := h _ (const_mem_affineCoordinateSpan (κ := κ) (n := n) 1)
      simpa [PiLp.inner_apply, RCLike.inner_apply] using h1
    · intro j i
      have hji := h _ (coordIndicator_mem_affineCoordinateSpan (κ := κ) j i)
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hji
  · rintro ⟨hsum, hcoord⟩ v hv
    unfold affineCoordinateSpan at hv
    refine Submodule.span_induction (p := fun v _ => ⟪toLp 2 f, v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ (rfl | ⟨⟨j, i⟩, rfl⟩)
      · simpa [PiLp.inner_apply, RCLike.inner_apply] using hsum
      · simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hcoord j i
    · simp
    · intro x y _ _ hx hy
      simp [inner_add_right, hx, hy]
    · intro a x _ hx
      simp [real_inner_smul_right, hx]

theorem sum_mul_pairIndicator_eq_sum_fiber (f : Multislice (n + 1) c κ → ℝ)
    (p : Fin (n + 1)) (i : {i : Fin c // 0 < κ i}) (j : Fin n) (l : Fin c) :
    (∑ u, f u * (coordIndicator p i.val u * coordIndicator (p.succAbove j) l u)) =
      ∑ u, f (coordFiberEquiv p i.val i.property u).val * coordIndicator j l u := by
  have h := sum_mul_coordIndicator_eq_sum_fiber
    (fun u => f u * coordIndicator (p.succAbove j) l u) p i
  have hcolor (u : Multislice n c (deleteColor κ i.val)) :
      coordIndicator (p.succAbove j) l (coordFiberEquiv p i.val i.property u).val =
        coordIndicator j l u := by
    simp [coordIndicator]
  simp only [hcolor] at h
  simp only [← mul_assoc]
  simpa only [mul_right_comm (f _)] using h

theorem coordinateFiber_mem_affineCoordinateSpan_orthogonal
    (f : Multislice (n + 1) c κ → ℝ) (hf : toLp 2 f ∈ (quadraticCoordinateSpan κ)ᗮ)
    (p : Fin (n + 1)) (i : {i : Fin c // 0 < κ i}) :
    toLp 2 (fun u => f (coordFiberEquiv p i.val i.property u).val) ∈
      (affineCoordinateSpan (deleteColor κ i.val))ᗮ := by
  rw [mem_affineCoordinateSpan_orthogonal_iff]
  have h1 := (mem_affineCoordinateSpan_orthogonal_iff f).1
    (Submodule.orthogonal_le (affineCoordinateSpan_le_quadraticCoordinateSpan (κ := κ)) hf)
  refine ⟨?_, ?_⟩
  · rw [← sum_mul_coordIndicator_eq_sum_fiber f p i]
    exact h1.2 p i.val
  · intro j l
    rw [← sum_mul_pairIndicator_eq_sum_fiber f p i j l]
    have h := (Submodule.mem_orthogonal' _ _).1 hf _
      (coordIndicator_mul_mem_quadraticCoordinateSpan (κ := κ) p (p.succAbove j) i.val l)
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h

theorem transpositionDirichletSum_add_of_quadratic_orthogonal (hn : 2 ≤ n)
    (hsum : ∑ i, κ i = n) (g r : Multislice n c κ → ℝ)
    (hg : toLp 2 g ∈ quadraticCoordinateSpan κ) (hr : toLp 2 r ∈ (quadraticCoordinateSpan κ)ᗮ) :
    transpositionDirichletSum (g + r) = transpositionDirichletSum g + transpositionDirichletSum r := by
  have hcross : ⟪toLp 2 r, transpositionLaplacianLp κ (toLp 2 g)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).1 hr _
      (transpositionLaplacianLp_mem_quadraticCoordinateSpan hn hg)
  have hcross' : ⟪toLp 2 g, transpositionLaplacianLp κ (toLp 2 r)⟫_ℝ = 0 := by
    rw [← transpositionLaplacianLp_isSymmetric hn hsum, real_inner_comm]
    exact hcross
  simp only [transpositionDirichletSum_eq_inner_Lp hn, toLp_add, map_add, inner_add_right,
    inner_add_left, hcross, hcross', zero_add, add_zero]

/-- Above degree one, the sharp unnormalized Dirichlet coefficient is at
least `2(n - 1)` on every multislice. -/
theorem mul_sum_sq_le_transpositionDirichletSum_of_affine_orthogonal
    (n : ℕ) {c : ℕ} (κ : Fin c → ℕ) (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    (f : Multislice n c κ → ℝ) (hf : toLp 2 f ∈ (affineCoordinateSpan κ)ᗮ) :
    (2 * ((n : ℝ) - 1)) * ∑ u, f u ^ 2 ≤ transpositionDirichletSum f := by
  induction n generalizing κ with
  | zero => omega
  | succ n ih =>
    let Q := quadraticCoordinateSpan (n := n + 1) κ
    let A := affineCoordinateSpan (n := n + 1) κ
    let v := toLp 2 f
    let w := Q.starProjection v
    let g := ofLp w
    let r := f - g
    have hg : toLp 2 g ∈ Q := (Q.orthogonalProjectionOnto v).property
    have hr : toLp 2 r ∈ Qᗮ := Q.sub_starProjection_mem_orthogonal v
    have hrA : toLp 2 r ∈ Aᗮ := Submodule.orthogonal_le affineCoordinateSpan_le_quadraticCoordinateSpan hr
    have hgA : toLp 2 g ∈ Aᗮ := by
      have h := Aᗮ.sub_mem hf hrA
      simpa only [g, r, toLp_sub, sub_sub_cancel] using h
    have horth : ∑ u, g u * r u = 0 := by
      have h := (Submodule.mem_orthogonal' _ _).1 hr _ hg
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h
    have hsplit : g + r = f := by simp [r]
    have henergy := transpositionDirichletSum_add_of_quadratic_orthogonal hn hsum g r hg hr
    rw [hsplit] at henergy
    have hsq : (∑ u, f u ^ 2) = (∑ u, g u ^ 2) + ∑ u, r u ^ 2 := by
      rw [← hsplit, show (∑ u, (g + r) u ^ 2) = ∑ u, (g u + r u) ^ 2 from rfl]
      exact sum_sq_add_of_sum_mul_eq_zero g r horth
    have hrbound : (2 * (((n + 1 : ℕ) : ℝ) - 1)) * ∑ u, r u ^ 2 ≤
        transpositionDirichletSum r := by
      have hsmall := coordinateFiber_mem_affineCoordinateSpan_orthogonal r hr
      by_cases hn' : 2 ≤ n
      · have h := mul_sum_sq_le_dirichlet_of_fiber_bound r (2 * ((n : ℝ) - 1)) (fun p i =>
          ih (deleteColor κ i.val) hn' (sum_deleteColor i.val i.property hsum) _ (hsmall p i))
        rw [Nat.cast_sub (by omega : 2 ≤ n + 1)] at h
        push_cast at h ⊢
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn'
        have hpos : 0 < (n : ℝ) + 1 - 2 := by linarith
        have hnorm : (0 : ℝ) ≤ ∑ u, r u ^ 2 := by positivity
        apply (mul_le_mul_iff_right₀ hpos).1
        nlinarith
      · have hzero := eq_zero_of_short_coordinateFiber_sums (by omega) r
          (fun p i => (mem_affineCoordinateSpan_orthogonal_iff _).1 (hsmall p i) |>.1)
        rw [hzero]
        simpa using transpositionDirichletSum_nonneg (0 : Multislice (n + 1) c κ → ℝ)
    rw [henergy, hsq, mul_add]
    exact add_le_add (quadraticCoordinateSpan_dirichlet_lower hn hsum hg hgA) hrbound

end Slice.FKN
