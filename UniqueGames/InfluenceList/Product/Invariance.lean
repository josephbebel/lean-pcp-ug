import UniqueGames.InfluenceList.CrossBorell
import UniqueGames.InfluenceList.Product.ModulusFinal

/-!
# Two-endpoint product-influence invariance

The analytic input is stated as a replacement theorem: every discrete q-ary edge partition is
controlled by a balanced Gaussian cross partition plus a product-score error.  The Gaussian
side is then bounded by cross-Borell.  This file states that hypothesis
(`TwoEndpointProductInvarianceQary`) and derives the product-modulus local bound and the
resulting YES/NO gap from it.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

universe u

/--
Two-endpoint product-influence invariance hypothesis.

For each transported q-ary edge partition, the discrete cross acceptance is at most the cross
value of a balanced Gaussian replacement partition plus the product-score error
`Phi(overlap)`.  This is an analytic input (an invariance principle) taken as a hypothesis.
-/
structure TwoEndpointProductInvarianceQary
    (q : ℕ) [NeZero q] (ρ : ℝ) (Phi : ℝ → ℝ) (L : ℕ) where
  GaussianModel : Type u
  data : Gaussian.CrossBorellReductionData GaussianModel ρ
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
            (∀ a : LongCodeValue q, data.mean (f a) = 1 / q) ∧
            (∀ a : LongCodeValue q, data.mean (g a) = 1 / q) ∧
              longCodeTransportedPartitionCrossAcceptance
                  (q := q) (R := R) π ρ h0 h1
                ≤
              (∑ a : LongCodeValue q, data.cross (f a) (g a)) +
                Phi (longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1)

/--
The replacement-style product invariance hypothesis implies the product-modulus
local theorem with Gaussian/Borell baseline `q * Γρ(1/q)`.
-/
theorem productModulusLocalBound_of_twoEndpointProductInvariance
    {q : ℕ} [NeZero q] {ρ : ℝ} {Phi : ℝ → ℝ} {L : ℕ}
    (H : TwoEndpointProductInvarianceQary q ρ Phi L) :
    LongCodeProductInfluenceModulusLocalBound q ρ
      ((q : ℝ) * borelGamma ρ (1 / q)) Phi L := by
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  rcases H.replacement π h0 h1 h0non h1non h0sum h1sum h0bal h1bal with
    ⟨f, g, hfmean, hgmean, hreplace⟩
  have hgauss :
      (∑ a : LongCodeValue q, H.data.cross (f a) (g a))
        ≤
      (q : ℝ) * borelGamma ρ (1 / q) :=
    gaussian_partition_cross_borell_bound
      (q := q) H.data f g hfmean hgmean
  linarith

/--
The same implication with an explicit nonnegative local error allowance, giving the partition
Borell benchmark `q * Γ_ρ(1/q) + ε`.
-/
theorem productModulusLocalBound_of_twoEndpointProductInvariance_borellBenchmark
    {q : ℕ} [NeZero q] {ρ ε : ℝ} {Phi : ℝ → ℝ} {L : ℕ}
    (H : TwoEndpointProductInvarianceQary q ρ Phi L)
    (hε : 0 ≤ ε) :
    LongCodeProductInfluenceModulusLocalBound q ρ
      (longCodeBorellPartitionBenchmark q ρ ε) Phi L := by
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  have hlocal :=
    productModulusLocalBound_of_twoEndpointProductInvariance
      (q := q) (ρ := ρ) (Phi := Phi) (L := L) H
      π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  have hbenchmark :
      (q : ℝ) * borelGamma ρ (1 / q) ≤
        longCodeBorellPartitionBenchmark q ρ ε := by
    unfold longCodeBorellPartitionBenchmark
    linarith
  linarith

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Parameter closure from a two-endpoint product-invariance replacement bound.

The replacement bound, the properties of the modulus `Phi`, the scalar margin, and the
completeness budget yield a positive threshold and a YES/NO gap for folded proofs against every
outer game satisfying the stated list soundness.
-/
theorem exists_threshold_gapBounds_of_twoEndpointProductInvariance_baseMargin
    {q : ℕ} [NeZero q]
    {α ν epsOut epsFinal γ : ℝ} {Phi : ℝ → ℝ} {Ldeg : ℕ}
    (H :
      TwoEndpointProductInvarianceQary q (longCodeRhoOfAlpha α) Phi Ldeg)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hPhi_nonneg : InfluenceScoreErrorModulusNonnegative Phi)
    (hPhi_small : InfluenceScoreErrorModulusSmallAtZero Phi)
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hBaseNonneg :
      0 ≤ (q : ℝ) * borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hBaseGap :
      (q : ℝ) * borelGamma (longCodeRhoOfAlpha α) (1 / q) ≤ 1 - γ)
    (hγ : 0 < γ)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 4) :
    ∃ θ : ℝ,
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
  exact G.exists_threshold_gapBounds_of_productInfluenceModulus_baseMargin
    (q := q) (α := α)
    (σ := (q : ℝ) * borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
    (γ := γ) (Phi := Phi) (Ldeg := Ldeg)
    (productModulusLocalBound_of_twoEndpointProductInvariance
      (q := q) (ρ := longCodeRhoOfAlpha α) (Phi := Phi) (L := Ldeg) H)
    hPhi_mono hPhi_nonneg hPhi_small hα
    hBaseNonneg hBaseGap hγ hOuterComplete hepsOut
    hCompleteBudget hν_nonneg hν

end PermutationOuter

end

end
end UniqueGames
