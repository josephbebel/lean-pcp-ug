import UniqueGames.InfluenceList.Product.InvarianceLinear

/-!
# Product invariance with an additive local error

The long-code product-invariance statement has the form

`acceptance ≤ q * Γ_ρ(1/q) + Λ * productOverlap + tails/errors`.

`TwoEndpointProductInvarianceQary` controls the product error without an additive tail term.
The replacement hypothesis here also allows an additive local error.  Its existential form asks,
for every positive requested local error, for a degree, a nonnegative linear coefficient, and the
corresponding replacement bound.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/--
Two-endpoint product-invariance replacement hypothesis with an additive error.

For each transported q-ary edge partition, the discrete cross acceptance is at most the balanced
Gaussian replacement value, plus the product-score error, plus `eps`.  This is an analytic input
taken as a hypothesis.
-/
structure TwoEndpointProductInvarianceWithErrorQary
    (q : ℕ) [NeZero q] (ρ : ℝ) (Phi : ℝ → ℝ) (L : ℕ) (eps : ℝ) where
  GaussianModel : Type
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
                Phi (longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1) +
                  eps

/--
An additive-error replacement hypothesis implies the product-modulus local theorem with the
partition Borell benchmark `q * Γ_ρ(1/q) + eps`.
-/
theorem productModulusLocalBound_of_twoEndpointProductInvarianceWithError
    {q : ℕ} [NeZero q] {ρ eps : ℝ} {Phi : ℝ → ℝ} {L : ℕ}
    (H : TwoEndpointProductInvarianceWithErrorQary q ρ Phi L eps) :
    LongCodeProductInfluenceModulusLocalBound q ρ
      (longCodeBorellPartitionBenchmark q ρ eps) Phi L := by
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  rcases H.replacement π h0 h1 h0non h1non h0sum h1sum h0bal h1bal with
    ⟨f, g, hfmean, hgmean, hreplace⟩
  have hgauss :
      (∑ a : LongCodeValue q, H.data.cross (f a) (g a))
        ≤
      (q : ℝ) * borelGamma ρ (1 / q) :=
    gaussian_partition_cross_borell_bound
      (q := q) H.data f g hfmean hgmean
  unfold longCodeBorellPartitionBenchmark
  linarith

/--
Existence form of linear product invariance with additive local error: for every `eps > 0` there
are a degree cutoff `L` and a coefficient `Λ ≥ 0` for which
`TwoEndpointProductInvarianceWithErrorQary q ρ (Λ * ·) L eps` is inhabited.  This is a strong
analytic statement taken as a hypothesis.
-/
def TwoEndpointLinearProductInvarianceWithErrorExistsQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ {eps : ℝ}, 0 < eps →
    ∃ L : ℕ, ∃ Λ : ℝ,
      Nonempty (TwoEndpointProductInvarianceWithErrorQary q ρ
        (fun t : ℝ => Λ * t) L eps) ∧
        0 ≤ Λ

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Parameter closure from the existence form of linear product invariance with additive error, for
an abstract Borell benchmark margin `γ`.
-/
theorem exists_degree_threshold_gapBounds_of_linearProductInvarianceWithError_borellBenchmark
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal γ : ℝ}
    (H :
      TwoEndpointLinearProductInvarianceWithErrorExistsQary q
        (longCodeRhoOfAlpha α))
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal)
    (hBenchGap :
      longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal ≤ 1 - γ)
    (hγ : 0 < γ)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 4) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ,
      0 ≤ Λ ∧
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
  rcases H hepsLocal_pos with ⟨Ldeg, Λ, ⟨Hlin⟩, hΛ⟩
  have hlocal :
      LongCodeProductInfluenceModulusLocalBound q (longCodeRhoOfAlpha α)
        (longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal)
        (fun t : ℝ => Λ * t) Ldeg :=
    productModulusLocalBound_of_twoEndpointProductInvarianceWithError
      (q := q) (ρ := longCodeRhoOfAlpha α) (eps := epsLocal)
      (Phi := fun t : ℝ => Λ * t) (L := Ldeg) Hlin
  rcases G.exists_threshold_gapBounds_of_productInfluenceModulus_baseMargin
      (q := q) (α := α)
      (σ := longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal)
      (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
      (γ := γ) (Phi := fun t : ℝ => Λ * t) (Ldeg := Ldeg)
      hlocal
      (influenceScoreErrorModulusMonotone_linear hΛ)
      (influenceScoreErrorModulusNonnegative_linear hΛ)
      (influenceScoreErrorModulusSmallAtZero_linear hΛ)
      hα hBenchNonneg hBenchGap hγ hOuterComplete hepsOut
      hCompleteBudget hν_nonneg hν with
    ⟨θ, hθ, hfinal⟩
  exact ⟨Ldeg, Λ, θ, hΛ, hθ, hfinal⟩

/--
Parameter closure from the existence form of linear product invariance with additive error, with
`gamma` chosen to be the Borell partition margin.
-/
theorem exists_degree_threshold_gapBounds_of_linearProductInvarianceWithError_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      TwoEndpointLinearProductInvarianceWithErrorExistsQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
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
                      (longCodeRhoOfAlpha α) epsLocal / 4) := by
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsLocal_lt_gap
  have hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionBenchmark_nonneg q
      (le_trans (by norm_num : 1 ≤ 2) hq) hρ_strict
      (le_of_lt hepsLocal_pos)
  refine ⟨hmargin_pos, ?_⟩
  exact G.exists_degree_threshold_gapBounds_of_linearProductInvarianceWithError_borellBenchmark
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (γ := longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal)
    H hα_unit hepsLocal_pos hBenchNonneg
    (by
      rw [longCodeBorellPartitionBenchmark_eq_one_sub_margin])
    hmargin_pos hOuterComplete hepsOut hCompleteBudget hν_nonneg hν

end PermutationOuter

end

end
end UniqueGames
