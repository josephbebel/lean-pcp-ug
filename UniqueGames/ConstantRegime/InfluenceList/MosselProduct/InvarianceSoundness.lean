import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.OverlapFromInvariance
import Invariance.Mossel.LongCode.LocalListSoundness
import UniqueGames.InfluenceList.Verifier

/-!
# Soundness consequences of Mossel product-invariance

The product-invariance theorem gives the paper-facing product-overlap theorem
in `UniqueGames.ConstantRegime.InfluenceList.MosselProduct.OverlapFromInvariance`.  This file composes that result with
the influence-list and folded verifier layers, producing the same Mossel
outer-soundness surface without the older abstract Gaussian-bound hypothesis.
-/

namespace Invariance
section
open Invariance.Mossel
open Gaussian

open UniqueGames
open UniqueGames.ConstantRegime

noncomputable section

/--
Pointwise influence-list local soundness from the linear product-invariance
route.
-/
theorem _root_.UniqueGames.ConstantRegime.influenceListLocalSoundness_of_linearProductInvarianceWithMeanError
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        LongCodeInfluenceListLocalSoundness q ρ
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) L θ := by
  exact influenceListLocalSoundness_of_partitionProductOverlapSoundness
    (q := q) (ρ := ρ) (η := η)
    (partitionProductOverlapSoundness_of_linearProductInvarianceWithMeanError
      (q := q) (ρ := ρ) (η := η) H hη)
    hρ

section

variable {R : ℕ} [NeZero R] (G : UniqueGames.PermutationOuter R)

/--
Outer folded-proof soundness from the linear product-invariance theorem.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_degree_threshold_foldedInnerValue_le_of_linearProductInvarianceWithMeanError_listSound
    {q : ℕ} [NeZero q] {ρ η ν : ℝ}
    (H : TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q ρ)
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
  rcases influenceListLocalSoundness_of_linearProductInvarianceWithMeanError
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
Completeness/soundness package for the folded verifier using the linear
product-invariance route.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_degree_threshold_mossel_foldedCompletenessSoundness_of_linearProductInvarianceWithMeanError
    {q : ℕ} [NeZero q] {ρ η ν : ℝ}
    (H : TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q ρ)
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
  rcases UniqueGames.ConstantRegime.PermutationOuter.exists_degree_threshold_foldedInnerValue_le_of_linearProductInvarianceWithMeanError_listSound
      (G := G) (q := q) (ρ := ρ) (η := η) (ν := ν) H hρ hη with
    ⟨Ldeg, θ, hθ, hsound⟩
  refine ⟨Ldeg, θ, hθ, ?_, hsound⟩
  intro lab
  exact G.dictator_foldedInnerValue_ge (q := q) hρ lab

end

end

end
end Invariance
