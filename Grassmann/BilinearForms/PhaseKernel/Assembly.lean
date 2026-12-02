import Grassmann.BilinearForms.PhaseKernel.CosetDensity
import Grassmann.BilinearForms.PhaseKernel.IncidenceComposition
import Grassmann.BilinearForms.PhaseKernel.RulingAssembly

/-!
# Assembly of the phase-kernel, incidence-rigidity and rounding steps

This file combines the last three steps of the robust generalized-cross theorem (phases I, J and
K in the outline of `Grassmann.BilinearForms.MainTheorem`). A compatible phase system whose
complete phase kernel has codimension at most one (Phase I) has that kernel inside a
dot-product hyperplane `{t | v ⬝ t = 0}`. Incidence rigidity (Phase J) bounds the pairwise
derivative energy of the row rulings on that hyperplane, and subgroup variance with
fiber-product rounding (Phase K) turns that bound and a small Fourier tail into a nearby
generalized cross (`exists_cross_of_completePhaseKernel_and_highRankTail_le`).

The file also defines the explicit error terms of these steps, bounds them by error terms that
do not depend on the column width `q`, and shows that the parameters can be chosen to make the
final Hamming distance smaller than any prescribed target (`exists_phaseJKParameters`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The pairwise derivative-energy bound `2ρ + 8√(2B) + 72B` of the incidence-rigidity step
(Phase J), where `B = phaseJSignIncidenceBound g ρ`. -/
def phaseJSignPairwiseEnergyBound {p q : ℕ}
    (g : MatrixSpace p q → Sign) (rho : ℝ) : ℝ :=
  2 * rho + 8 * Real.sqrt (2 * phaseJSignIncidenceBound g rho) +
    72 * phaseJSignIncidenceBound g rho

/-- An upper bound for the Phase J incidence error `phaseJSignIncidenceBound` that does not depend
on the column width, valid when both the phase error and the Fourier tail are at most
`epsilon` (`phaseJSignIncidenceBound_le_uniform`). -/
def phaseJUniformIncidenceBound (p : ℕ) (epsilon : ℝ) : ℝ :=
  (Fintype.card (Fin p → F2) : ℝ) *
    ((Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 2 * epsilon + 2 * epsilon)

/-- The pairwise derivative-energy bound `phaseJSignPairwiseEnergyBound` with the incidence error
replaced by its column-width-independent bound `phaseJUniformIncidenceBound`. -/
def phaseJUniformPairwiseEnergyBound (p : ℕ) (epsilon : ℝ) : ℝ :=
  2 * epsilon + 8 * Real.sqrt (2 * phaseJUniformIncidenceBound p epsilon) +
    72 * phaseJUniformIncidenceBound p epsilon

/-- The total error of the Phase J and K steps, `2ε + N² · 16 E`, where `N` is the number of
nonzero row directions and `E = phaseJUniformPairwiseEnergyBound p ε`. The factor `N²`
dominates the square of the number of side rulings for every choice of distinguished ruling. -/
def phaseJKUniformFinalBudget (p : ℕ) (epsilon : ℝ) : ℝ :=
  2 * epsilon + (Fintype.card (NonzeroVector p) : ℝ) ^ 2 *
    (16 * phaseJUniformPairwiseEnergyBound p epsilon)

/-- The Hamming-distance bound `d² + 2d + √(12d)` given by the final fiber-product rounding
(Phase K) at radius `d`. -/
def phaseKFinalHammingBound (d : ℝ) : ℝ :=
  d ^ 2 + 2 * d + Real.sqrt (12 * d)

theorem phaseJUniformIncidenceBound_nonneg (p : ℕ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    0 ≤ phaseJUniformIncidenceBound p epsilon := by
  unfold phaseJUniformIncidenceBound
  positivity

theorem phaseJUniformPairwiseEnergyBound_nonneg (p : ℕ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    0 ≤ phaseJUniformPairwiseEnergyBound p epsilon := by
  unfold phaseJUniformPairwiseEnergyBound
  have hincidence := phaseJUniformIncidenceBound_nonneg p hepsilon
  positivity

/-- If the phase error `rho` and the Fourier tail of `g` are both at most `epsilon`, the Phase J
incidence error is at most `phaseJUniformIncidenceBound p epsilon`, independently of the
column width. -/
theorem phaseJSignIncidenceBound_le_uniform
    {p q : ℕ} (g : MatrixSpace p q → Sign) {rho epsilon : ℝ}
    (hrhoLe : rho ≤ epsilon)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon) :
    phaseJSignIncidenceBound g rho ≤ phaseJUniformIncidenceBound p epsilon := by
  unfold phaseJSignIncidenceBound phaseJUniformIncidenceBound
  have hrowCard : 0 ≤ (Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 2 := by
    positivity
  have hfullCard : 0 ≤ (Fintype.card (Fin p → F2) : ℝ) := by
    positivity
  gcongr

/-- The pairwise derivative-energy bound is at most its column-width-independent version
`phaseJUniformPairwiseEnergyBound p epsilon` whenever `0 ≤ rho ≤ epsilon` and the Fourier tail
is at most `epsilon`. -/
theorem phaseJSignPairwiseEnergyBound_le_uniform
    {p q : ℕ} (g : MatrixSpace p q → Sign) {rho epsilon : ℝ}
    (hrho : 0 ≤ rho) (hrhoLe : rho ≤ epsilon)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon) :
    phaseJSignPairwiseEnergyBound g rho ≤
      phaseJUniformPairwiseEnergyBound p epsilon := by
  have hincidence := phaseJSignIncidenceBound_le_uniform g hrhoLe htail
  have hincidenceNonneg : 0 ≤ phaseJSignIncidenceBound g rho := by
    unfold phaseJSignIncidenceBound
    have htailNonneg := highRankTail_nonneg (fun T ↦ (g T : ℝ))
    positivity
  unfold phaseJSignPairwiseEnergyBound phaseJUniformPairwiseEnergyBound
  gcongr

/-- The total Phase J–K error `phaseJKUniformFinalBudget p` is continuous in `epsilon`. -/
theorem continuous_phaseJKUniformFinalBudget (p : ℕ) :
    Continuous (phaseJKUniformFinalBudget p) := by
  unfold phaseJKUniformFinalBudget phaseJUniformPairwiseEnergyBound
    phaseJUniformIncidenceBound
  fun_prop

theorem continuous_phaseKFinalHammingBound :
    Continuous phaseKFinalHammingBound := by
  unfold phaseKFinalHammingBound
  fun_prop

@[simp] theorem phaseKFinalHammingBound_zero : phaseKFinalHammingBound 0 = 0 := by
  simp [phaseKFinalHammingBound]

/-- Every positive target Hamming error admits a positive Phase K radius below one half whose
fiber-product rounding error is strictly smaller than the target. -/
theorem exists_phaseKFinalHammingBound_lt {target : ℝ} (htarget : 0 < target) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ phaseKFinalHammingBound d < target := by
  have hcontinuous : ContinuousAt phaseKFinalHammingBound 0 :=
    continuous_phaseKFinalHammingBound.continuousAt
  rw [Metric.continuousAt_iff] at hcontinuous
  obtain ⟨radius, hradius, hclose⟩ := hcontinuous target htarget
  let d : ℝ := min (radius / 2) (1 / 4)
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hdHalf : d ≤ 1 / 2 := by
    calc
      d ≤ 1 / 4 := min_le_right _ _
      _ ≤ 1 / 2 := by norm_num
  have hdist : dist d 0 < radius := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd]
    have hdRadius : d ≤ radius / 2 := min_le_left _ _
    linarith
  have hboundDistance := hclose hdist
  rw [phaseKFinalHammingBound_zero, Real.dist_eq, sub_zero] at hboundDistance
  have hboundNonneg : 0 ≤ phaseKFinalHammingBound d := by
    unfold phaseKFinalHammingBound
    positivity
  rw [abs_of_nonneg hboundNonneg] at hboundDistance
  exact ⟨d, hd, hdHalf, hboundDistance⟩

@[simp] theorem phaseJKUniformFinalBudget_zero (p : ℕ) :
    phaseJKUniformFinalBudget p 0 = 0 := by
  simp [phaseJKUniformFinalBudget, phaseJUniformPairwiseEnergyBound,
    phaseJUniformIncidenceBound]

/-- For every `d > 0` there is `epsilon > 0` with `phaseJKUniformFinalBudget p epsilon < d²`. -/
theorem exists_phaseJKUniformFinalBudget_lt_sq (p : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ phaseJKUniformFinalBudget p epsilon < d ^ 2 := by
  have hcontinuous : ContinuousAt (phaseJKUniformFinalBudget p) 0 :=
    (continuous_phaseJKUniformFinalBudget p).continuousAt
  rw [Metric.continuousAt_iff] at hcontinuous
  obtain ⟨epsilon, hepsilon, hclose⟩ := hcontinuous (d ^ 2) (sq_pos_of_pos hd)
  refine ⟨epsilon / 2, half_pos hepsilon, ?_⟩
  have hdist : dist (epsilon / 2) 0 < epsilon := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hepsilon)]
    linarith
  have hbudgetDistance := hclose hdist
  rw [phaseJKUniformFinalBudget_zero, Real.dist_eq, sub_zero] at hbudgetDistance
  have hbudgetNonneg : 0 ≤ phaseJKUniformFinalBudget p (epsilon / 2) := by
    unfold phaseJKUniformFinalBudget
    have hpairwise := phaseJUniformPairwiseEnergyBound_nonneg p (half_pos hepsilon).le
    positivity
  rw [abs_of_nonneg hbudgetNonneg] at hbudgetDistance
  exact hbudgetDistance

/-- Parameter choice for fixed row width `p`: for every target `> 0` there are `0 < d ≤ 1/2` and
`epsilon > 0` with `phaseJKUniformFinalBudget p epsilon < d²` and
`phaseKFinalHammingBound d < target`. -/
theorem exists_phaseJKParameters (p : ℕ) {target : ℝ} (htarget : 0 < target) :
    ∃ d epsilon : ℝ,
      0 < d ∧ d ≤ 1 / 2 ∧ 0 < epsilon ∧
        phaseJKUniformFinalBudget p epsilon < d ^ 2 ∧
        phaseKFinalHammingBound d < target := by
  obtain ⟨d, hd, hdHalf, hfinal⟩ := exists_phaseKFinalHammingBound_lt htarget
  obtain ⟨epsilon, hepsilon, hbudget⟩ :=
    exists_phaseJKUniformFinalBudget_lt_sq p hd
  exact ⟨d, epsilon, hd, hdHalf, hepsilon, hbudget, hfinal⟩

/-- If `0 ≤ rho ≤ epsilon`, the Fourier tail of `g` is at most `epsilon`, and
`phaseJKUniformFinalBudget p epsilon < d²`, then for every distinguished ruling `u` and every
column width the error `2 · tail + |side rulings|² · 16 · phaseJSignPairwiseEnergyBound g rho`
is below `d²`. -/
theorem phaseJKConcreteBudget_lt_sq_of_uniform
    {p q : ℕ} (g : MatrixSpace p q → Sign) {rho epsilon d : ℝ}
    (hrho : 0 ≤ rho) (hrhoLe : rho ≤ epsilon)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon)
    (hbudget : phaseJKUniformFinalBudget p epsilon < d ^ 2)
    (u : NonzeroVector p) :
    2 * highRankTail (fun T ↦ (g T : ℝ)) +
      ((Finset.univ.erase u).card : ℝ) ^ 2 *
        (16 * phaseJSignPairwiseEnergyBound g rho) < d ^ 2 := by
  have hpairwise := phaseJSignPairwiseEnergyBound_le_uniform
    g hrho hrhoLe htail
  have hpairwiseNonneg : 0 ≤ phaseJSignPairwiseEnergyBound g rho := by
    unfold phaseJSignPairwiseEnergyBound
    have hincidenceNonneg : 0 ≤ phaseJSignIncidenceBound g rho := by
      unfold phaseJSignIncidenceBound
      have htailNonneg := highRankTail_nonneg (fun T ↦ (g T : ℝ))
      positivity
    positivity
  have hcard : ((Finset.univ.erase u).card : ℝ) ≤
      (Fintype.card (NonzeroVector p) : ℝ) := by
    exact_mod_cast (Finset.card_erase_le :
      ((Finset.univ : Finset (NonzeroVector p)).erase u).card ≤ Finset.univ.card)
  apply lt_of_le_of_lt _ hbudget
  unfold phaseJKUniformFinalBudget
  gcongr

/-- Combination of phases I, J and K. Let `Psi` be a phase system with `Psi u 0 = 1` satisfying
the derivative cocycle identity, whose phases are within squared `L²` distance `rho` of the
derivative phases `signDerivativePhaseSystem g` of the row-ruling marginals of `g`, and whose
complete kernel has codimension at most one. If
`0 ≤ d ≤ 1/2` and, for every ruling `u`, the error
`2 · tail + |side rulings|² · 16 · phaseJSignPairwiseEnergyBound g rho` is at most `d²`, then
`g` is within Hamming distance `phaseKFinalHammingBound d` of a generalized cross.

The kernel lies in a hyperplane `{t | v ⬝ t = 0}` with `v ≠ 0`; incidence rigidity bounds the
derivative energy of distinct rulings along that hyperplane, and the fiber-product rounding
theorem `exists_cross_of_kernelPairwiseDerivativeEnergy_and_highRankTail_le` gives the cross. -/
theorem exists_cross_of_completePhaseKernel_and_highRankTail_le
    {p q : ℕ} (hq : 0 < q)
    (g : MatrixSpace p q → Sign) (Psi : PhaseSystem p q)
    (u₀ : NonzeroVector p) (rho d : ℝ) (hrho : 0 ≤ rho)
    (hzero : ∀ u z, Psi u 0 z = 1)
    (hcocycle : ∀ u s t z, Psi u (s + t) z = Psi u s (z + t) * Psi u t z)
    (hclose : ∀ u t,
      phaseL2DistanceSq (signDerivativePhaseSystem g u t) (Psi u t) < rho)
    (hcodimension : Module.finrank F2
      ((Fin q → F2) ⧸ completePhaseKernel Psi hzero hcocycle) ≤ 1)
    (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hsmall : ∀ u : NonzeroVector p,
      2 * highRankTail (fun T ↦ (g T : ℝ)) +
        ((Finset.univ.erase u).card : ℝ) ^ 2 *
          (16 * phaseJSignPairwiseEnergyBound g rho) ≤ d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T ↦ G T) ≤
        phaseKFinalHammingBound d := by
  obtain ⟨v, hv⟩ :=
    exists_nonzero_dotFunctional_kernel_le_of_finrank_quotient_le_one
      hq (completePhaseKernel Psi hzero hcocycle) hcodimension
  have hincidenceNonneg : 0 ≤ phaseJSignIncidenceBound g rho := by
    unfold phaseJSignIncidenceBound
    have htail := highRankTail_nonneg (fun T ↦ (g T : ℝ))
    positivity
  have henergyNonneg : 0 ≤ phaseJSignPairwiseEnergyBound g rho := by
    unfold phaseJSignPairwiseEnergyBound
    positivity
  apply exists_cross_of_kernelPairwiseDerivativeEnergy_and_highRankTail_le
    g u₀ v (phaseJSignPairwiseEnergyBound g rho) d henergyNonneg hd hdHalf
  · intro t ht r r' hne
    by_cases htzero : t = 0
    · subst t
      unfold additiveDerivativeEnergy additiveDerivative
      simp only [add_zero, sub_self, Probability.avg_const, min_self]
      norm_num
      exact henergyNonneg
    · apply min_signRowRulingDerivativeEnergy_le_of_compatiblePhaseKernel
        g Psi rho hclose t htzero
      · intro u z
        apply hv
        change dotProduct v.1 t = 0
        exact ht
      · exact hne
  · exact hsmall

/-- Version of `exists_cross_of_completePhaseKernel_and_highRankTail_le` with a single error
parameter: if `0 ≤ rho ≤ epsilon`, the Fourier tail of `g` is at most `epsilon`, and
`phaseJKUniformFinalBudget p epsilon < d²`, the per-ruling error hypothesis holds
automatically, so `g` is within `phaseKFinalHammingBound d` of a generalized cross. -/
theorem exists_cross_of_completePhaseKernel_and_uniformError
    {p q : ℕ} (hq : 0 < q)
    (g : MatrixSpace p q → Sign) (Psi : PhaseSystem p q)
    (u₀ : NonzeroVector p) (rho epsilon d : ℝ)
    (hrho : 0 ≤ rho) (hrhoLe : rho ≤ epsilon)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon)
    (hzero : ∀ u z, Psi u 0 z = 1)
    (hcocycle : ∀ u s t z, Psi u (s + t) z = Psi u s (z + t) * Psi u t z)
    (hclose : ∀ u t,
      phaseL2DistanceSq (signDerivativePhaseSystem g u t) (Psi u t) < rho)
    (hcodimension : Module.finrank F2
      ((Fin q → F2) ⧸ completePhaseKernel Psi hzero hcocycle) ≤ 1)
    (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hbudget : phaseJKUniformFinalBudget p epsilon < d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T ↦ G T) ≤
        phaseKFinalHammingBound d := by
  apply exists_cross_of_completePhaseKernel_and_highRankTail_le
    hq g Psi u₀ rho d hrho hzero hcocycle hclose hcodimension hd hdHalf
  intro u
  exact (phaseJKConcreteBudget_lt_sq_of_uniform
    g hrho hrhoLe htail hbudget u).le

end
end Grassmann.BilinearForms
