import Invariance.Mossel.LongCode.LocalListSoundness
import UniqueGames.InfluenceList.Verifier

/-!
# Outer soundness consequences of the Mossel product-overlap route

This file packages the theorem proved from `Invariance/Mossel/mossel.tex` in the form used
by the folded long-code verifier: Mossel's analytic product-influence Gaussian
bound supplies the local influence-list theorem, and the existing outer
bounded-list soundness layer turns it into global folded-proof soundness.
-/

namespace Invariance
section



noncomputable section

section
open Invariance.Mossel
open Gaussian

variable {R : ℕ} [NeZero R] (G : UniqueGames.PermutationOuter R)

/--
Mossel product-influence soundness composed with an outer permutation game.

For every analytic error `η`, the Mossel two-function Gaussian bound produces a
degree cutoff and score threshold such that any outer `N`-list-sound instance
has folded long-code value at most
`τ + (1 - τ)ν`, where `τ = q J_ρ(1/q,1/q) + η`.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_degree_threshold_foldedInnerValue_le_of_gaussianBound_listSound
    {q : ℕ} [NeZero q] {ρ η ν : ℝ}
    (H : ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) ≤ 1 →
          ∀ F : G.FoldedProofFamily q,
            G.foldedInnerValue (q := q) ρ F
              ≤
            ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) +
              (1 - ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η)) * ν := by
  rcases influenceListLocalSoundness_of_partitionProductOverlap
      (q := q) (ρ := ρ) (η := η) H hρ hη with
    ⟨Ldeg, θ, hθ, hlocal⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN hτ_le_one F
  exact G.foldedInnerValue_le_of_listSound
    (q := q) (ρ := ρ)
    (τ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η)
    (θ := θ) (ν := ν) (Ldeg := Ldeg) (N := N)
    hlocal hListSound F hθ hN hτ_le_one

/--
Completeness/soundness package for the Mossel product-overlap verifier route.

The first component is the honest dictator lower bound from an outer labeling.
The second component is the Mossel/list-soundness upper bound for every folded
proof family, with the degree and threshold supplied by the analytic theorem.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_degree_threshold_mossel_foldedCompletenessSoundness
    {q : ℕ} [NeZero q] {ρ η ν : ℝ}
    (H : ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        (∀ lab : G.V → Fin R,
          (ρ + (1 - ρ) / q) * G.value lab
            ≤
          G.foldedInnerValue (q := q) ρ
            (G.dictatorProofFamily (q := q) lab)) ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) ≤ 1 →
          ∀ F : G.FoldedProofFamily q,
            G.foldedInnerValue (q := q) ρ F
              ≤
            ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) +
              (1 - ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η)) * ν := by
  rcases UniqueGames.ConstantRegime.PermutationOuter.exists_degree_threshold_foldedInnerValue_le_of_gaussianBound_listSound (G := G)
      (q := q) (ρ := ρ) (η := η) (ν := ν) H hρ hη with
    ⟨Ldeg, θ, hθ, hsound⟩
  refine ⟨Ldeg, θ, hθ, ?_, hsound⟩
  intro lab
  exact G.dictator_foldedInnerValue_ge (q := q) hρ lab

end

end

end
end Invariance
