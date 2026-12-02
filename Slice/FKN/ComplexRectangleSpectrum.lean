import Slice.FKN.RectangleBasis
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Complex rectangles and the sum of transpositions

Complex rectangle functions form a basis of the functions whose real and
imaginary parts both have degree one and zero mean. The unnormalized sum
over unordered coordinate transpositions acts on this subspace by
`n * (n - 3) / 2`.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

open Module

variable {n c : ℕ} {κ : Fin c → ℕ}

theorem rectangleComplex_apply_eq_ofReal (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (j : Fin (n - 1)) (i : Fin (c - 1)) (u : Multislice n c κ) :
    rectangleComplex κ hn hc j i u = (rectangleReal κ hn hc j i u : ℂ) := by
  simp [rectangleComplex, rectangleReal, complexCoordIndicator]

theorem mem_rectangleComplexSpan_iff_parts (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (f : Multislice n c κ → ℂ) :
    f ∈ rectangleComplexSpan κ hn hc ↔
      (fun u => (f u).re) ∈ rectangleRealSpan κ hn hc ∧
      (fun u => (f u).im) ∈ rectangleRealSpan κ hn hc := by
  rw [rectangleComplexSpan, rectangleRealSpan, Submodule.mem_span_range_iff_exists_fun,
    Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨coeff, rfl⟩
    constructor
    · refine ⟨fun p => (coeff p).re, funext fun u => ?_⟩
      simp [Finset.sum_apply, rectangleComplex_apply_eq_ofReal, Complex.re_sum, Complex.mul_re]
    · refine ⟨fun p => (coeff p).im, funext fun u => ?_⟩
      simp [Finset.sum_apply, rectangleComplex_apply_eq_ofReal, Complex.im_sum, Complex.mul_im]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨fun p => ⟨a p, b p⟩, funext fun u => ?_⟩
    apply Complex.ext
    · simpa [Finset.sum_apply, rectangleComplex_apply_eq_ofReal, Complex.re_sum, Complex.mul_re]
        using congrFun ha u
    · simpa [Finset.sum_apply, rectangleComplex_apply_eq_ofReal, Complex.im_sum, Complex.mul_im]
        using congrFun hb u

theorem mem_rectangleComplexSpan_iff_degreeOne (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) (f : Multislice n c κ → ℂ) :
    f ∈ rectangleComplexSpan κ hn hc ↔
      (IsDegreeOne (fun u => (f u).re) ∧ Probability.avg (fun u => (f u).re) = 0) ∧
      (IsDegreeOne (fun u => (f u).im) ∧ Probability.avg (fun u => (f u).im) = 0) := by
  simp only [mem_rectangleComplexSpan_iff_parts, mem_rectangleRealSpan_iff κ hn hc hsum hpos]

/-- The rectangle basis of the complex mean-zero degree-one subspace. -/
def rectangleComplexBasis (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) :
    Basis (Fin (n - 1) × Fin (c - 1)) ℂ (rectangleComplexSpan κ hn hc) :=
  Basis.span (rectangleComplex_linearIndependent κ hn hc hsum hpos)

theorem finrank_rectangleComplexSpan (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) :
    Module.finrank ℂ (rectangleComplexSpan κ hn hc) = (n - 1) * (c - 1) := by
  rw [Module.finrank_eq_card_basis (rectangleComplexBasis κ hn hc hsum hpos)]
  simp

/-- The sum over unordered coordinate transpositions acting on complex-valued
functions on a multislice. -/
def complexTranspositionSum (κ : Fin c → ℕ) : Module.End ℂ (Multislice n c κ → ℂ) where
  toFun f u := ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
    f (transposeCoords p.1 p.2 u)
  map_add' f g := by
    funext u
    exact Finset.sum_add_distrib
  map_smul' a f := by
    funext u
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem complexTranspositionSum_coordIndicator (hn : 2 ≤ n) (j : Fin n) (i : Fin c) :
    complexTranspositionSum κ (complexCoordIndicator κ j i) = fun u =>
      ((n : ℂ) * ((n : ℂ) - 3) / 2) * complexCoordIndicator κ j i u + (κ i : ℂ) := by
  funext u
  have hsum := sum_transpose_coordIndicator κ hn j i u
  rw [ordered_transposition_sum_eq_two_unordered κ] at hsum
  have hreal : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      coordIndicator j i (transposeCoords p.1 p.2 u) =
        ((n : ℝ) * ((n : ℝ) - 3) / 2) * coordIndicator j i u + (κ i : ℝ) := by
    linarith
  simpa [complexTranspositionSum, complexCoordIndicator] using
    congrArg (fun x : ℝ => (x : ℂ)) hreal

theorem complexTranspositionSum_rectangle (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (j : Fin (n - 1)) (i : Fin (c - 1)) :
    complexTranspositionSum κ (rectangleComplex κ hn hc j i) =
      ((n : ℂ) * ((n : ℂ) - 3) / 2) • rectangleComplex κ hn hc j i := by
  let j' := predFin (n := n) κ n (by omega) j
  let i' := predFin (n := n) κ c hc i
  let j₀ := lastFin (n := n) κ n (by omega)
  let i₀ := lastFin (n := n) κ c (by omega)
  change complexTranspositionSum κ
    (complexCoordIndicator κ j' i' - complexCoordIndicator κ j₀ i' -
      complexCoordIndicator κ j' i₀ + complexCoordIndicator κ j₀ i₀) = _
  rw [map_add, map_sub, map_sub]
  simp_rw [complexTranspositionSum_coordIndicator hn]
  funext u
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rectangleComplex]
  change _ = _ * (complexCoordIndicator κ j' i' u - complexCoordIndicator κ j₀ i' u -
    complexCoordIndicator κ j' i₀ u + complexCoordIndicator κ j₀ i₀ u)
  ring

/-- The rectangle span embeds in the multislice transposition eigenspace. -/
theorem rectangleComplexSpan_le_eigenspace (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c) :
    rectangleComplexSpan κ hn hc ≤
      Module.End.eigenspace (complexTranspositionSum κ) ((n : ℂ) * ((n : ℂ) - 3) / 2) := by
  rw [rectangleComplexSpan, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  exact Module.End.mem_eigenspace_iff.mpr (complexTranspositionSum_rectangle κ hn hc p.1 p.2)

theorem finrank_eigenspace_complexTranspositionSum_ge (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) :
    (n - 1) * (c - 1) ≤
      Module.finrank ℂ
        (Module.End.eigenspace (complexTranspositionSum (n := n) κ)
          ((n : ℂ) * ((n : ℂ) - 3) / 2)) := by
  rw [← finrank_rectangleComplexSpan κ hn hc hsum hpos]
  exact Submodule.finrank_mono (rectangleComplexSpan_le_eigenspace κ hn hc)

end Slice.FKN
