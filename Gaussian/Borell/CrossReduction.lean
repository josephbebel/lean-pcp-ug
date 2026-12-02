import Gaussian.Borell.J.Basic

/-!
# Cross-Borell bounds from a diagonal Borell bound

The algebraic step that turns a diagonal Borell bound `⟨f, T_ρ f⟩ ≤ Γ_ρ(E f)` into a bound on
the cross term `⟨f, T_ρ g⟩`: if the quadratic form `⟨f - g, T_ρ (f - g)⟩` is nonnegative, the
cross term is at most the average of the two diagonal bounds. Here `Γ_ρ = borelGamma ρ` is
Borell's function `μ ↦ J(μ, μ; ρ)`. The cross term, the means and the two hypotheses are
abstracted in the structure `CrossBorellReductionData`; the lemmas give the cross, equal-mean,
finite-sum and balanced-family forms.
-/

namespace Gaussian

open scoped BigOperators

noncomputable section

/--
If `0 ≤ ff - 2 * fg + gg`, `ff ≤ F` and `gg ≤ G`, then `fg ≤ (F + G) / 2`.

This is the numerical form of the cross-Borell reduction: `ff - 2 * fg + gg` is the value of the
quadratic form `⟨f - g, T_ρ (f - g)⟩`, and `F`, `G` are bounds on the diagonal terms.
-/
theorem crossTerm_le_average_of_quadratic_nonneg
    {ff fg gg F G : ℝ}
    (hquad : 0 ≤ ff - 2 * fg + gg)
    (hff : ff ≤ F)
    (hgg : gg ≤ G) :
    fg ≤ (F + G) / 2 := by
  nlinarith

/--
A cross term `cross : α → α → ℝ` and a mean `mean : α → ℝ` such that the diagonal satisfies
Borell's bound `cross f f ≤ Γ_ρ(mean f)` (`diagonal_bound`) and the quadratic form on `f - g`
is nonnegative, `0 ≤ cross f f - 2 cross f g + cross g g` (`quadratic_nonneg`).

In the Gaussian setting `cross f g = ⟨f, T_ρ g⟩` and `mean f` is the Gaussian mean of `f`.
-/
structure CrossBorellReductionData (α : Type*) (rho : ℝ) where
  cross : α → α → ℝ
  mean : α → ℝ
  diagonal_bound : ∀ f : α, cross f f ≤ borelGamma rho (mean f)
  quadratic_nonneg :
    ∀ f g : α, 0 ≤ cross f f - 2 * cross f g + cross g g

namespace CrossBorellReductionData

variable {α : Type*} {rho : ℝ} (D : CrossBorellReductionData α rho)

/-- The cross-Borell bound `cross f g ≤ (Γ_ρ(mean f) + Γ_ρ(mean g))/2`. -/
theorem cross_bound (f g : α) :
    D.cross f g ≤
      (borelGamma rho (D.mean f) + borelGamma rho (D.mean g)) / 2 := by
  exact crossTerm_le_average_of_quadratic_nonneg
    (D.quadratic_nonneg f g) (D.diagonal_bound f) (D.diagonal_bound g)

/-- If `mean f = mean g`, then `cross f g ≤ Γ_ρ(mean f)`. -/
theorem cross_bound_of_mean_eq {f g : α}
    (hmean : D.mean f = D.mean g) :
    D.cross f g ≤ borelGamma rho (D.mean f) := by
  calc
    D.cross f g
        ≤ (borelGamma rho (D.mean f) + borelGamma rho (D.mean g)) / 2 :=
          D.cross_bound f g
    _ = borelGamma rho (D.mean f) := by
          rw [hmean]
          ring

/-- Summed over a finite family:
`∑ᵢ cross (f i) (g i) ≤ ∑ᵢ (Γ_ρ(mean (f i)) + Γ_ρ(mean (g i)))/2`. -/
theorem sum_cross_bound {ι : Type*} [Fintype ι] (f g : ι → α) :
    (∑ i : ι, D.cross (f i) (g i)) ≤
      ∑ i : ι,
        (borelGamma rho (D.mean (f i)) + borelGamma rho (D.mean (g i))) / 2 := by
  exact Finset.sum_le_sum fun i _hi => D.cross_bound (f i) (g i)

/-- If all `f i` and `g i` have mean `μ`, then `∑ᵢ cross (f i) (g i) ≤ |ι| · Γ_ρ(μ)`; this is the
form applied to the parts of a balanced partition into `q` parts. -/
theorem sum_cross_bound_of_balanced {ι : Type*} [Fintype ι]
    (f g : ι → α) (mu : ℝ)
    (hfmean : ∀ i, D.mean (f i) = mu)
    (hgmean : ∀ i, D.mean (g i) = mu) :
    (∑ i : ι, D.cross (f i) (g i)) ≤
      (Fintype.card ι : ℝ) * borelGamma rho mu := by
  calc
    (∑ i : ι, D.cross (f i) (g i))
        ≤ ∑ i : ι,
            (borelGamma rho (D.mean (f i)) + borelGamma rho (D.mean (g i))) / 2 :=
          D.sum_cross_bound f g
    _ = (Fintype.card ι : ℝ) * borelGamma rho mu := by
          simp [hfmean, hgmean, Finset.sum_const, nsmul_eq_mul]

end CrossBorellReductionData

end

end Gaussian
