import UniqueGames.ConstantRegime.GrassmannAgreement.RobustErrorF2
import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseRobustStitching

/-!
# Binary robust quotient stitching bridge

This file links the binary Grassmann high-consistency output to the quotient-observation
interface.  The remaining geometric theorem should produce a single ambient label whose singleton
hit mass is at least `1 - robustGrassmannErrorF2 r ξ`; the lemmas here convert that directly into
a one-element quotient decoder list with the corresponding missed-mass bound.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Singleton quotient hit mass is exactly the mass of patches satisfied by that one label. -/
theorem quotientObservation_hitMass_singleton_eq
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (lam : AffineLabelSpace 2 dim) :
    Obs.hitMass ({lam} : Finset (AffineLabelSpace 2 dim)) =
      CompatibleEdgeMass.weightedMass Obs.weight
        (fun P => (Obs.patch P).eval lam = Obs.value P) := by
  classical
  unfold QuotientObservationSystem.hitMass QuotientObservationSystem.HitBy
    CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_congr rfl
  intro P _
  by_cases hP : (Obs.patch P).eval lam = Obs.value P
  · have hhit :
        ∃ lam' ∈ ({lam} : Finset (AffineLabelSpace 2 dim)),
          (Obs.patch P).eval lam' = Obs.value P := by
      exact ⟨lam, by simp, hP⟩
    simp [hP]
  · have hhit :
        ¬ ∃ lam' ∈ ({lam} : Finset (AffineLabelSpace 2 dim)),
          (Obs.patch P).eval lam' = Obs.value P := by
      rintro ⟨lam', hlam', hlam'_eval⟩
      have hlam'_eq : lam' = lam := by
        simpa using hlam'
      rw [hlam'_eq] at hlam'_eval
      exact hP hlam'_eval
    simp [hP]

/--
For normalized observation weights, a singleton hit-mass lower bound is equivalent to the
corresponding missed-mass upper bound.
-/
theorem quotientObservation_missedMass_singleton_le_of_hitMass_ge
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (lam : AffineLabelSpace 2 dim)
    {μ : ℝ}
    (hweight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hhit : 1 - μ ≤ Obs.hitMass ({lam} : Finset (AffineLabelSpace 2 dim))) :
    Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim)) ≤ μ := by
  have hpartition := Obs.hitMass_add_missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim))
  nlinarith

/--
Per-observation quotient decoder produced by a singleton robust Grassmann hit-mass theorem.
-/
theorem quotientObservation_exists_singleton_list_of_robustGrassmannHitMass
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    {ξ : ℝ}
    (hweight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hlabel :
      ∃ lam : AffineLabelSpace 2 dim,
        1 - GrassmannAgreement.robustGrassmannErrorF2 r ξ ≤
          Obs.hitMass ({lam} : Finset (AffineLabelSpace 2 dim))) :
    ∃ L : Finset (AffineLabelSpace 2 dim),
      L.card ≤ 1 ∧
        Obs.missedMassBy L ≤ GrassmannAgreement.robustGrassmannErrorF2 r ξ := by
  rcases hlabel with ⟨lam, hhit⟩
  refine ⟨{lam}, by simp, ?_⟩
  exact quotientObservation_missedMass_singleton_le_of_hitMass_ge
    Obs lam hweight hhit

/--
Eta-facing version of the singleton quotient bridge.  This is the shape needed by stitching once
the parameter choice ensures `robustGrassmannErrorF2 r ξ ≤ η`.
-/
theorem quotientObservation_exists_singleton_list_missedMass_le_eta_of_robustGrassmannHitMass
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    {ξ η : ℝ}
    (hweight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hrobust_le_eta : GrassmannAgreement.robustGrassmannErrorF2 r ξ ≤ η)
    (hlabel :
      ∃ lam : AffineLabelSpace 2 dim,
        1 - GrassmannAgreement.robustGrassmannErrorF2 r ξ ≤
          Obs.hitMass ({lam} : Finset (AffineLabelSpace 2 dim))) :
    ∃ L : Finset (AffineLabelSpace 2 dim),
      L.card ≤ 1 ∧ Obs.missedMassBy L ≤ η := by
  rcases quotientObservation_exists_singleton_list_of_robustGrassmannHitMass
      Obs hweight hlabel with ⟨L, hLcard, hmiss⟩
  exact ⟨L, hLcard, le_trans hmiss hrobust_le_eta⟩

end

end UniqueGames.ConstantRegime
