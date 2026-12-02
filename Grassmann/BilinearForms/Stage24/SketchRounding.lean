import Grassmann.BilinearForms.Cross.Defs
import Grassmann.BilinearForms.PhaseKernel.StableTwoSet

/-!
# Rounding a row or column sketch to a generalized cross

If a sign function `g` on `F₂^{p×q}` is approximated in mean square by a real function that
factors through a row readout `T ↦ uᵀT` (or a column readout `T ↦ Tv`), then rounding the
approximation to signs gives a row-sketch (or column-sketch) generalized cross whose Hamming
distance from `g` is at most the mean-square error. These are the sketch rounding steps in the
proof of the row-width-two stability theorem `exists_cross_hammingDistance_le_stage24`; the
tensor cleanup in `Grassmann.BilinearForms.Tensor.RestrictedRuling` also uses them.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Rounding `Q` to signs (`roundSign`, with `0 ↦ 1`) disagrees with `g` on at most a fraction
`avg ((g - Q)²)` of points. -/
theorem hammingDistance_roundSign_le_avg_sq_sub
    {X : Type*} [Fintype X] [Nonempty X] (g : X → Sign) (Q : X → ℝ) :
    hammingDistance g (fun x ↦ roundSign (Q x)) ≤
      Probability.avg (fun x ↦ ((g x : ℝ) - Q x) ^ 2) := by
  unfold hammingDistance
  apply Probability.avg_le_avg
  intro x
  by_cases hsame : g x = roundSign (Q x)
  · simp [hsame]
    positivity
  · rw [ite_eq_right hsame]
    have hgap := one_le_abs_sub_roundSign_of_ne (g x) (Q x) hsame
    have habsNonneg : 0 ≤ |(g x : ℝ) - Q x| := abs_nonneg _
    rw [← sq_abs]
    nlinarith

/-- Row-sketch rounding: an approximation factoring through a row readout rounds
to a row-sketch generalized cross. -/
theorem stage24_exists_rowSketch_hammingDistance_le_of_avg_sq
    {p q : ℕ} (g : MatrixSpace p q → Sign) (u : Fin p → F2)
    (Q : (Fin q → F2) → ℝ) (E : ℝ)
    (herror : Probability.avg (fun T ↦ ((g T : ℝ) - Q (rowReadout u T)) ^ 2) ≤ E) :
    ∃ G : Cross p q, hammingDistance g (fun T ↦ G T) ≤ E := by
  let G : Cross p q := Cross.rowSketch u (fun x ↦ roundSign (Q x))
  refine ⟨G, ?_⟩
  apply (hammingDistance_roundSign_le_avg_sq_sub
    g (fun T ↦ Q (rowReadout u T))).trans herror

/-- Column-sketch rounding: an approximation factoring through a column readout rounds
to a column-sketch generalized cross. -/
theorem stage24_exists_columnSketch_hammingDistance_le_of_avg_sq
    {p q : ℕ} (g : MatrixSpace p q → Sign) (v : Fin q → F2)
    (Q : (Fin p → F2) → ℝ) (E : ℝ)
    (herror : Probability.avg (fun T ↦ ((g T : ℝ) - Q (columnReadout T v)) ^ 2) ≤ E) :
    ∃ G : Cross p q, hammingDistance g (fun T ↦ G T) ≤ E := by
  let G : Cross p q := Cross.columnSketch v (fun x ↦ roundSign (Q x))
  refine ⟨G, ?_⟩
  apply (hammingDistance_roundSign_le_avg_sq_sub
    g (fun T ↦ Q (columnReadout T v))).trans herror

end
end Grassmann.BilinearForms
