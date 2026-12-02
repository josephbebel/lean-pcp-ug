import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Finite spectral gaps

A real function on a finite type has a positive lower bound on its nonzero squared values. In
`Grassmann.BilinearForms.Tensor.RestrictedRuling` this gives a uniform gap for the squared Fourier
coefficients of the finitely many sign functions on the flattened space `F₂^{p·r}` and of their
zero-extended column branches, independent of the column width `q`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- For `f` on a finite type there is `γ > 0` with `γ ≤ (f a)²` whenever `f a ≠ 0`. -/
theorem exists_uniform_sq_gap_of_finite {alpha : Type*} [Finite alpha]
    (f : alpha → ℝ) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ a, f a ≠ 0 → gamma ≤ (f a) ^ 2 := by
  classical
  let : Fintype alpha := Fintype.ofFinite alpha
  let values : Finset ℝ :=
    (Finset.univ.image (fun a : alpha => (f a) ^ 2)).filter (fun x => 0 < x)
  by_cases hvalues : values.Nonempty
  · let gamma := values.min' hvalues
    have hgamma : 0 < gamma := by
      have hmem : gamma ∈ values := (Finset.isLeast_min' values hvalues).1
      exact (Finset.mem_filter.mp hmem).2
    refine ⟨gamma, hgamma, ?_⟩
    intro a ha
    apply Finset.min'_le
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, (sq_pos_iff).2 ha⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro a ha
    exact False.elim (hvalues ⟨(f a) ^ 2, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, (sq_pos_iff).2 ha⟩⟩)

end
end Grassmann.BilinearForms
