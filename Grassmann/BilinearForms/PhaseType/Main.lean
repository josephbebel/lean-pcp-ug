import Grassmann.BilinearForms.PhaseType.Even

/-!
# The phase-type lemma

This file proves `phaseTypeLemma`, a statement about two bounded real functions `F` and `G`,
odd under fixed-point-free involutions, whose independent sum `F x + G y` is close in mean square
to the trit alphabet `{-2, 0, 2}`. It is used in the explicit-constant proof of the stability
theorem in row width two (the `Grassmann.BilinearForms.Stage24` modules), where `F` and `G` are
additive derivatives of two of the three ruling marginals of a sign function on `F₂^{2×q}`
(`Grassmann.BilinearForms.Stage24.PhaseConsequences`).

The proof has five steps, each in its own file: extraction of a parity phase for each function
(Step 1, `Grassmann.BilinearForms.PhaseType.Extraction`), agreement of the two phases (Step 2,
`Grassmann.BilinearForms.PhaseType.CommonPhase`), orbitwise rounding to the parity lattice
(Step 3, `Grassmann.BilinearForms.PhaseType.OrbitRounding`), and the odd-phase and even-phase
conclusions (Steps 4 and 5, `Grassmann.BilinearForms.PhaseType.Odd` and
`Grassmann.BilinearForms.PhaseType.Even`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- **The phase-type lemma.** Let `tau` and `sigma` be fixed-point-free involutions of nonempty
finite types, and let `F`, `G` be real functions with `|F| ≤ 4`, `|G| ≤ 4`, `F ∘ tau = -F` and
`G ∘ sigma = -G`. If the mean over all pairs `(x, y)` of the squared distance from `F x + G y` to
`{-2, 0, 2}` is at most `eta ^ 2`, where `0 ≤ eta ≤ 1 / 20`, then there is a phase `theta : F2`
such that `F` and `G` both have mean squared distance at most `4 * eta ^ 2` from the parity lattice
`theta + 2 * ℤ`, and:
* if `theta = 1`, both have mean squared distance at most `110 * eta ^ 2` from `{-1, 1}`;
* if `theta = 0`, both have mean squared distance at most `110 * eta ^ 2` from `{-2, 0, 2}`, and
  the smaller of their mean squares is at most `50 * eta`.

No mean-zero hypothesis on `F` or `G` is needed. -/
theorem phaseTypeLemma
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (htauInvolutive : ∀ x, tau (tau x) = x) (htauFree : ∀ x, tau x ≠ x)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricF : ∀ x, F (tau x) = -F x)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2) :
    ∃ theta : F2,
      Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤ 4 * eta ^ 2 ∧
      Probability.avg (fun y ↦ parityLatticeDistance theta (G y) ^ 2) ≤ 4 * eta ^ 2 ∧
      (theta = 1 →
        Probability.avg (fun x ↦ phaseTypeSignDistance (F x) ^ 2) ≤ 110 * eta ^ 2 ∧
        Probability.avg (fun y ↦ phaseTypeSignDistance (G y) ^ 2) ≤ 110 * eta ^ 2) ∧
      (theta = 0 →
        Probability.avg (fun x ↦ phaseTypeTritDistance (F x) ^ 2) ≤ 110 * eta ^ 2 ∧
        Probability.avg (fun y ↦ phaseTypeTritDistance (G y) ^ 2) ≤ 110 * eta ^ 2 ∧
        min (Probability.avg (fun x ↦ F x ^ 2)) (Probability.avg (fun y ↦ G y ^ 2)) ≤ 50 * eta) := by
  obtain ⟨theta, hF, hG⟩ := exists_commonParityPhase_of_antisymmetric_trit_sum_close
    tau sigma F G eta heta hetaSmall hantisymmetricF hantisymmetricG hSum
  refine ⟨theta, hF, hG, ?_, ?_⟩
  · intro htheta
    subst theta
    exact phaseType_odd_phase_conclusions
      tau sigma F G eta heta hboundF hboundG htauInvolutive htauFree
        hsigmaInvolutive hsigmaFree hantisymmetricF hantisymmetricG hSum hF hG
  · intro htheta
    subst theta
    exact phaseType_even_phase_conclusions
      tau sigma F G eta heta hetaSmall hboundF hboundG htauInvolutive htauFree
        hsigmaInvolutive hsigmaFree hantisymmetricF hantisymmetricG hSum hF hG

end
end Grassmann.BilinearForms
