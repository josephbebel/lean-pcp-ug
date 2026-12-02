import UniqueGames.InfluenceList.CrossBorellMeanError
import UniqueGames.InfluenceList.Product.InvarianceError

/-!
# Product invariance with approximate Gaussian means

Smoothing, truncation and clipping of long-code functions need not produce replacement Gaussian
fibers with exactly balanced means.  This file states the weaker hypothesis in which the
replacement means are only within a controlled neighborhood of `1 / q`; a separate
`BorellGammaMeanNeighborhoodBound` turns that into a Borell benchmark error.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/--
Two-endpoint product-invariance replacement hypothesis with approximate Gaussian means and an
additive replacement error.

`epsMean` is the error paid through mean-continuity of the Gaussian Borell profile, while
`epsReplace` is the discrete-to-Gaussian replacement and tail error.  This is an analytic input
taken as a hypothesis.
-/
structure TwoEndpointProductInvarianceWithMeanErrorQary
    (q : ℕ) [NeZero q] (ρ : ℝ) (Phi : ℝ → ℝ) (L : ℕ)
    (δ epsMean epsReplace : ℝ) where
  GaussianModel : Type
  data : Gaussian.CrossBorellReductionData GaussianModel ρ
  mean_bound : BorellGammaMeanNeighborhoodBound q ρ δ (epsMean / q)
  replacement :
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R))
        (h0 h1 : LongCodeInfluencePartition q R),
        LongCodeInfluencePartitionNonneg h0 →
        LongCodeInfluencePartitionNonneg h1 →
        LongCodeInfluencePartitionSumsToOne h0 →
        LongCodeInfluencePartitionSumsToOne h1 →
        LongCodeInfluencePartitionBalanced h0 →
        LongCodeInfluencePartitionBalanced h1 →
          ∃ f g : LongCodeValue q → GaussianModel,
            (∀ a : LongCodeValue q, |data.mean (f a) - 1 / q| ≤ δ) ∧
            (∀ a : LongCodeValue q, |data.mean (g a) - 1 / q| ≤ δ) ∧
              longCodeTransportedPartitionCrossAcceptance
                  (q := q) (R := R) π ρ h0 h1
                ≤
              (∑ a : LongCodeValue q, data.cross (f a) (g a)) +
                Phi (longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1) +
                  epsReplace

/--
The approximate-mean replacement hypothesis implies the product-modulus local
theorem with total local error `epsMean + epsReplace`.
-/
theorem productModulusLocalBound_of_twoEndpointProductInvarianceWithMeanError
    {q : ℕ} [NeZero q] {ρ epsMean epsReplace : ℝ}
    {Phi : ℝ → ℝ} {L : ℕ} {δ : ℝ}
    (H :
      TwoEndpointProductInvarianceWithMeanErrorQary q ρ Phi L
        δ epsMean epsReplace) :
    LongCodeProductInfluenceModulusLocalBound q ρ
      (longCodeBorellPartitionBenchmark q ρ (epsMean + epsReplace)) Phi L := by
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  rcases H.replacement π h0 h1 h0non h1non h0sum h1sum h0bal h1bal with
    ⟨f, g, hfmean, hgmean, hreplace⟩
  have hgauss :
      (∑ a : LongCodeValue q, H.data.cross (f a) (g a))
        ≤
      longCodeBorellPartitionBenchmark q ρ epsMean :=
    gaussian_partition_cross_borell_approx_mean_le_partitionBenchmark
      (q := q) H.data f g H.mean_bound hfmean hgmean
  unfold longCodeBorellPartitionBenchmark at hgauss ⊢
  linarith

/--
Existence form of linear product invariance with approximate replacement means: for all positive
`epsMean` and `epsReplace` there are a degree cutoff `L`, a coefficient `Λ ≥ 0` and a mean
radius `δ ≥ 0` for which `TwoEndpointProductInvarianceWithMeanErrorQary` is inhabited.  This is a
strong analytic statement taken as a hypothesis.
-/
def TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ {epsMean epsReplace : ℝ}, 0 < epsMean → 0 < epsReplace →
    ∃ L : ℕ, ∃ Λ : ℝ, ∃ δ : ℝ,
      0 ≤ δ ∧
        Nonempty (TwoEndpointProductInvarianceWithMeanErrorQary q ρ
          (fun t : ℝ => Λ * t) L δ epsMean epsReplace) ∧
        0 ≤ Λ

namespace PermutationOuter
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Parameter closure from the existence form of linear product invariance with approximate Gaussian
means, for an abstract margin `γ` of the total Borell benchmark.
-/
theorem exists_degree_threshold_gapBounds_of_linearProductInvarianceWithMeanError_borellBenchmark
    {q : ℕ} [NeZero q]
    {α epsMean epsReplace ν epsOut epsFinal γ : ℝ}
    (H :
      TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q
        (longCodeRhoOfAlpha α))
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hepsMean_pos : 0 < epsMean)
    (hepsReplace_pos : 0 < epsReplace)
    (hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α)
        (epsMean + epsReplace))
    (hBenchGap :
      longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α)
        (epsMean + epsReplace) ≤ 1 - γ)
    (hγ : 0 < γ)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 4) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ δ : ℝ, ∃ θ : ℝ,
      0 ≤ Λ ∧
        0 ≤ δ ∧
          0 < θ ∧
            ∀ {N : ℕ},
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                (∃ F : G.FoldedProofFamily q,
                    1 - epsFinal ≤
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                  (∀ F : G.FoldedProofFamily q,
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                      ≤ 1 - γ / 4) := by
  rcases H hepsMean_pos hepsReplace_pos with
    ⟨Ldeg, Λ, δ, hδ, ⟨Hlin⟩, hΛ⟩
  have hlocal :
      LongCodeProductInfluenceModulusLocalBound q (longCodeRhoOfAlpha α)
        (longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α)
          (epsMean + epsReplace))
        (fun t : ℝ => Λ * t) Ldeg :=
    productModulusLocalBound_of_twoEndpointProductInvarianceWithMeanError
      (q := q) (ρ := longCodeRhoOfAlpha α)
      (epsMean := epsMean) (epsReplace := epsReplace)
      (Phi := fun t : ℝ => Λ * t) (L := Ldeg) (δ := δ) Hlin
  rcases G.exists_threshold_gapBounds_of_productInfluenceModulus_baseMargin
      (q := q) (α := α)
      (σ := longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α)
        (epsMean + epsReplace))
      (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
      (γ := γ) (Phi := fun t : ℝ => Λ * t) (Ldeg := Ldeg)
      hlocal
      (influenceScoreErrorModulusMonotone_linear hΛ)
      (influenceScoreErrorModulusNonnegative_linear hΛ)
      (influenceScoreErrorModulusSmallAtZero_linear hΛ)
      hα hBenchNonneg hBenchGap hγ hOuterComplete hepsOut
      hCompleteBudget hν_nonneg hν with
    ⟨θ, hθ, hfinal⟩
  exact ⟨Ldeg, Λ, δ, θ, hΛ, hδ, hθ, hfinal⟩

/--
Parameter closure with `gamma` chosen to be the Borell partition margin for the total local error
`epsMean + epsReplace`.
-/
theorem exists_degree_threshold_gapBounds_of_linearProductInvarianceWithMeanError_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsMean epsReplace ν epsOut epsFinal : ℝ}
    (H :
      TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsMean_pos : 0 < epsMean)
    (hepsReplace_pos : 0 < epsReplace)
    (hepsTotal_lt_gap :
      epsMean + epsReplace < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α)
        (epsMean + epsReplace) / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α)
        (epsMean + epsReplace) ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ δ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
          0 ≤ δ ∧
            0 < θ ∧
              ∀ {N : ℕ},
                G.ListSound N ν →
                (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                  (∃ F : G.FoldedProofFamily q,
                      1 - epsFinal ≤
                        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                    (∀ F : G.FoldedProofFamily q,
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                        ≤
                      1 - longCodeBorellPartitionMargin q
                        (longCodeRhoOfAlpha α) (epsMean + epsReplace) / 4) := by
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have hepsTotal_nonneg : 0 ≤ epsMean + epsReplace := by
    linarith
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α)
        (epsMean + epsReplace) :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsTotal_lt_gap
  have hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α)
        (epsMean + epsReplace) :=
    longCodeBorellPartitionBenchmark_nonneg q
      (le_trans (by norm_num : 1 ≤ 2) hq) hρ_strict hepsTotal_nonneg
  refine ⟨hmargin_pos, ?_⟩
  exact G.exists_degree_threshold_gapBounds_of_linearProductInvarianceWithMeanError_borellBenchmark
    (q := q) (α := α) (epsMean := epsMean) (epsReplace := epsReplace)
    (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
    (γ := longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α)
      (epsMean + epsReplace))
    H hα_unit hepsMean_pos hepsReplace_pos hBenchNonneg
    (by
      rw [longCodeBorellPartitionBenchmark_eq_one_sub_margin])
    hmargin_pos hOuterComplete hepsOut hCompleteBudget hν_nonneg hν

end PermutationOuter

end

end
end UniqueGames
