import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseRobustStitchingF2

/-!
# Binary robust quotient parameter bookkeeping

The binary high-consistency route gives a singleton quotient list with missed mass bounded by
`robustGrassmannErrorF2 r ξ = 100 * 9^r * ξ`.  This file records the parameter-side conversion
used by the mixed sampler: choosing `ξ ≤ η / (100 * 9^r)` turns that robust miss bound into the
`η`-small missed-mass statement required by quotient stitching.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

/-- The coefficient in the public binary robust Grassmann error budget is positive. -/
lemma robustGrassmannErrorF2_coeff_pos (r : ℕ) :
    0 < (100 : ℝ) * (9 : ℝ) ^ r := by
  positivity

/--
Parameter conversion for the public binary robust Grassmann error budget.

If the consistency error is chosen at most `η / (100 * 9^r)`, then the generous public budget
`robustGrassmannErrorF2 r ξ` is at most `η`.
-/
theorem robustGrassmannErrorF2_le_eta_of_xi_le
    {r : ℕ} {ξ η : ℝ}
    (hξ : ξ ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r)) :
    robustGrassmannErrorF2 r ξ ≤ η := by
  have hden_pos : 0 < (100 : ℝ) * (9 : ℝ) ^ r :=
    robustGrassmannErrorF2_coeff_pos r
  rw [le_div_iff₀ hden_pos] at hξ
  unfold robustGrassmannErrorF2
  nlinarith

end GrassmannAgreement

/--
Eta-facing singleton quotient bridge with the concrete binary parameter choice
`ξ ≤ η / (100 * 9^r)`.
-/
theorem quotientObservation_exists_singleton_list_missedMass_le_eta_of_robustGrassmannHitMass_of_xi_le
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    {ξ η : ℝ}
    (hweight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hξ : ξ ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r))
    (hlabel :
      ∃ lam : AffineLabelSpace 2 dim,
        1 - GrassmannAgreement.robustGrassmannErrorF2 r ξ ≤
          Obs.hitMass ({lam} : Finset (AffineLabelSpace 2 dim))) :
    ∃ L : Finset (AffineLabelSpace 2 dim),
      L.card ≤ 1 ∧ Obs.missedMassBy L ≤ η := by
  exact quotientObservation_exists_singleton_list_missedMass_le_eta_of_robustGrassmannHitMass
    Obs hweight (GrassmannAgreement.robustGrassmannErrorF2_le_eta_of_xi_le hξ) hlabel

end

end UniqueGames.ConstantRegime
