import UniqueGames.LongCodeMOO.Analytic.C3Concrete
import Gaussian.Linear.FormLaw

/-!
# Law of an affine Gaussian linear form

For a continuous test function `Ψ` (here one with bounded third derivative), the Gaussian mean of
`Ψ(t + ∑ a_i x_i)` depends only on `∑ a_i²`, since `∑ a_i x_i` is a centered Gaussian of that
variance. This applies to the Gaussian local models in both the paper-coordinate and the
real-coordinate settings.
-/

namespace UniqueGames
section

open MeasureTheory Gaussian

noncomputable section

/-- If `∑ a_i² = ∑ b_j²` and `Ψ` has bounded third derivative, then
`E[Ψ(t + ∑ a_i x_i)] = E[Ψ(t + ∑ b_j y_j)]` for standard Gaussian vectors `x`, `y`. -/
theorem gaussianMean_comp_affine_linearForm_eq_of_uniformThirdDeriv
    {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ)
    (t : ℝ) (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (hvar : ∑ i : Fin m, (a i) ^ 2 = ∑ j : Fin n, (b j) ^ 2) :
    _root_.gaussianMean m (fun x => Ψ (t + ∑ i : Fin m, a i * x i))
      =
    _root_.gaussianMean n (fun y => Ψ (t + ∑ j : Fin n, b j * y j)) := by
  exact gaussianMean_comp_affine_linearForm_eq_of_sum_sq_eq
    a b t Ψ hΨ.1.continuous.measurable hvar

end

end
end UniqueGames
