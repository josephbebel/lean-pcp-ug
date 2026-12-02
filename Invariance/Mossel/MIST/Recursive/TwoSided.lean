import Invariance.Mossel.MIST.Recursive.Bound

/-!
# Two-sided recursive bound for Mossel's Proposition 6.4

`Invariance.Mossel.MIST.Recursive.Bound` proves the recursive upper and lower bounds of
Proposition 6.4 of Mossel, *Gaussian bounds for noise correlation of functions*, separately.
This file bundles the two-function hypotheses once and proves the two-sided bound, including the
standard error-budget form that spends `ε / (k - 1)` at each recursive split.
-/

namespace Invariance.Mossel



noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Two-function MIST bounds for exactly the correlations used by a recursive threshold list: for
every `ρ ∈ ρs` and all `[0,1]`-valued `f`, `g` on `Ω`, the average of `f g` under `p` lies
between `stabThrMin₂ ρ` of the means minus `ε` and `stabThrMax₂ ρ` of the means plus `ε`.

This is a strong universal hypothesis: `f` and `g` are evaluated at the same point, so taking
`f = g` the indicator of an event of probability `1/2` gives an average of `1/2`, which exceeds
`stabThrMax₂ ρ (1/2) (1/2) + ε` for `ρ < 1` and small `ε`.
-/
structure TwoFunctionMISTBounds
    (p : Probability.FiniteProbabilityMass Ω) (ρs : List ℝ) (ε : ℝ) : Prop where
  upper :
    ∀ {ρ : ℝ}, ρ ∈ ρs →
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε
  lower :
    ∀ {ρ : ℝ}, ρ ∈ ρs →
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
          ≤ p.avg (fun ω : Ω => f ω * g ω)

/--
Deterministic two-sided recursive bound of Proposition 6.4: recursive application of the
two-function bound gives the product bound with one copy of `ε` paid for each correlation in
the list.
-/
theorem mistTwoSided_of_twoFunctionBounds
    (p : Probability.FiniteProbabilityMass Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ρs : List ℝ) (F : List (Ω → ℝ))
    (hlen : ρs.length + 1 = F.length)
    (hρ : ∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1)
    (hF : listFunctionsMemIcc F)
    (H : TwoFunctionMISTBounds p ρs ε) :
    stabThrMinList ρs (listMeans p F) - (ρs.length : ℝ) * ε
        ≤ p.avg (listPointwiseProduct F) ∧
      p.avg (listPointwiseProduct F)
        ≤ stabThrMaxList ρs (listMeans p F) + (ρs.length : ℝ) * ε := by
  constructor
  · exact mistLowerBound_of_listTwoFunctionBound
      p hε ρs F hlen hρ hF H.lower
  · exact mistUpperBound_of_listTwoFunctionBound
      p hε ρs F hlen hρ hF H.upper

/--
Error-budget form of `mistTwoSided_of_twoFunctionBounds`.  If the two-function
theorem is available with error `ε / (k - 1)` at each split, then the final
recursive product error is at most `ε`.
-/
theorem mistTwoSided_of_twoFunctionBounds_budget
    (p : Probability.FiniteProbabilityMass Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ρs : List ℝ) (F : List (Ω → ℝ))
    (hρs_pos : 0 < ρs.length)
    (hlen : ρs.length + 1 = F.length)
    (hρ : ∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1)
    (hF : listFunctionsMemIcc F)
    (H : TwoFunctionMISTBounds p ρs (ε / (ρs.length : ℝ))) :
    stabThrMinList ρs (listMeans p F) - ε
        ≤ p.avg (listPointwiseProduct F) ∧
      p.avg (listPointwiseProduct F)
        ≤ stabThrMaxList ρs (listMeans p F) + ε := by
  have hρs_pos_real : 0 < (ρs.length : ℝ) := by
    exact_mod_cast hρs_pos
  have hsplit_nonneg : 0 ≤ ε / (ρs.length : ℝ) :=
    div_nonneg hε (le_of_lt hρs_pos_real)
  have htwo :=
    mistTwoSided_of_twoFunctionBounds
      p hsplit_nonneg ρs F hlen hρ hF H
  have hbudget :
      (ρs.length : ℝ) * (ε / (ρs.length : ℝ)) = ε := by
    field_simp [ne_of_gt hρs_pos_real]
  constructor
  · calc
      stabThrMinList ρs (listMeans p F) - ε
          =
        stabThrMinList ρs (listMeans p F) -
          (ρs.length : ℝ) * (ε / (ρs.length : ℝ)) := by
          rw [hbudget]
      _ ≤ p.avg (listPointwiseProduct F) := htwo.1
  · calc
      p.avg (listPointwiseProduct F)
          ≤ stabThrMaxList ρs (listMeans p F) +
            (ρs.length : ℝ) * (ε / (ρs.length : ℝ)) := htwo.2
      _ = stabThrMaxList ρs (listMeans p F) + ε := by
          rw [hbudget]

end FiniteProbabilityMass

end

end Invariance.Mossel
