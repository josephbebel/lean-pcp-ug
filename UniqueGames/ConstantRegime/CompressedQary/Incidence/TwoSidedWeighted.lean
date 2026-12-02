import UniqueGames.ConstantRegime.CompressedQary.Route2.Basic

/-!
# Weighted two-sided incidence stitching

The earlier incidence specialization fixed the compressed edge weights to the uniform sampler.
The deterministic noisy expansion route needs non-uniform weights on the local-noise coordinate.
This file exposes the same two-sided stitching/soundness theorem for any normalized incidence
edge weight whose outer-incidence marginal is dominated by the uniform outer distribution.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Two-sided stitching for arbitrary normalized incidence weights with dominated marginal. -/
theorem incidencePairDecoder_twoSidedStitching_weighted
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η : ℝ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w) :
    ∃ LU LV,
      (∀ u : G.U,
        (LU u).card ≤
          Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1) ∧
      (∀ v : G.V,
        (LV v).card ≤
          Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1) ∧
      Dloc.compatibleMass w left right ℓ
        ≤ η + G.listValue LU LV := by
  classical
  simpa [SmallLocalPairListDecoder.compatibleMass] using
    compatibleMass_le_eta_add_outerListValue_twoSided
      (G := G)
      (w := w)
      (root := fun e : AffineProjectionIncidenceCompressedEdge G r => e.u)
      (idx := fun e : AffineProjectionIncidenceCompressedEdge G r => e.k)
      (Compatible := Dloc.Compatible left right ℓ)
      (ExplainerSet := ordinaryExplainerSet_of_pairDecoder (G := G) Dloc left right ℓ)
      (p := incidenceExplainerDensity q r G)
      (η := η)
      (incidenceExplainerDensity_pos q r G)
      (incidenceExplainerDensity_le_one q r G)
      hη0
      hsum
      (ordinaryExplainerSet_of_pairDecoder_density (G := G) Dloc left right ℓ)
      (ordinaryExplainerSet_of_pairDecoder_sound (G := G) Dloc left right ℓ)
      (by
        intro Sat _inst
        calc
          CompatibleEdgeMass.weightedMass w
              (fun e : AffineProjectionIncidenceCompressedEdge G r => Sat e.u e.k)
              ≤ Probability.avg (fun uk : G.U × Fin D =>
                  if Sat uk.1 uk.2 then (1 : ℝ) else 0) :=
            hmarg Sat
          _ = G.incidenceMass Sat := by
            unfold AffineProjectionOuter.incidenceMass
            congr
            funext uk
            by_cases hSat : Sat uk.1 uk.2 <;> simp [hSat])

/-- Weighted two-sided stitching plus ordinary outer soundness. -/
theorem incidencePairDecoder_value_le_tau_eta_outerSound_twoSided_weighted
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η s : ℝ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    Dloc.compressedValue w left right ℓ
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s) := by
  classical
  let N : ℕ := Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1
  rcases incidencePairDecoder_twoSidedStitching_weighted
      (G := G) Dloc w left right ℓ hη0 hsum hmarg with
    ⟨LU, LV, hLU, hLV, hstitch⟩
  have hdecoder := Dloc.compressedValue_le_tau_add_compatibleDecodedMass
    w hsum left right ℓ
  exact compressedValue_le_tau_eta_outerSound_twoSided
    (G := G)
    (w := w)
    (localValue := fun e : AffineProjectionIncidenceCompressedEdge G r =>
      Dloc.localValue e (ℓ (left e)) (ℓ (right e)))
    (Compatible := Dloc.Compatible left right ℓ)
    (τ := Dloc.tau) (η := η) (s := s) (N := N)
    LU LV hLU hLV (le_of_lt Dloc.tau_lt_one) hdecoder
    (by simpa [N, SmallLocalPairListDecoder.compatibleMass] using hstitch) hOuter

/-- Budget form of weighted two-sided incidence soundness. -/
theorem incidencePairDecoder_value_le_sigma_twoSided_of_outerSound_budget_weighted
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η s σ : ℝ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hbudget :
      Dloc.tau + (1 - Dloc.tau) *
        (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s)
          ≤ σ)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    Dloc.compressedValue w left right ℓ ≤ σ := by
  exact le_trans
    (incidencePairDecoder_value_le_tau_eta_outerSound_twoSided_weighted
      (G := G) Dloc w left right ℓ hη0 hsum hmarg hOuter)
    hbudget

/-- Weighted half-baseline constant-gap soundness. -/
theorem incidencePairDecoder_value_le_eleven_sixteen_twoSided_weighted_of_half_baseline_budget
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η s γ : ℝ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dloc.tau ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    Dloc.compressedValue w left right ℓ ≤ 11 / 16 := by
  have hS0 :
      0 ≤
        ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s := by
    positivity
  have hbudget :
      Dloc.tau + (1 - Dloc.tau) *
        (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s)
          ≤ 11 / 16 :=
    half_baseline_constant_gap_budget
      (τ := Dloc.tau) (η := η)
      (S :=
        ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s)
      (γ := γ)
      hγ hτ hη houterContribution Dloc.tau_nonneg hη0.le hS0
  exact incidencePairDecoder_value_le_sigma_twoSided_of_outerSound_budget_weighted
    (G := G) Dloc w left right ℓ hη0 hsum hmarg hbudget hOuter

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
