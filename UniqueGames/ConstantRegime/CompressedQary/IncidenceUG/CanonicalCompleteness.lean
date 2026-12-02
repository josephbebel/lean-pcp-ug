import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.Canonical
import UniqueGames.ConstantRegime.CompressedQary.Incidence.NoiseWeight

/-!
# YES-side completeness for the canonical incidence UG

The canonical quotient-by-output-shift labels remove the sampled-noise output shift on honest
dictators.  Consequently the deterministic canonical UG has the same YES-side value as the
underlying affine-projection incidence marginal, with no local cross-completeness loss.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
If a weighted predicate implies deterministic UG satisfaction edgewise, then its weighted mass is
bounded by the UG value, assuming total edge mass is one.
-/
theorem affineProjectionIncidenceCanonicalUG_value_ge_weightedMass_of_sat
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R)
    (Good : AffineProjectionIncidenceCompressedEdge G r → Prop)
    [DecidablePred Good]
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hGoodSat :
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        Good e → (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).sat ℓ e) :
    CompatibleEdgeMass.weightedMass w Good ≤
      (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).val ℓ := by
  classical
  let H := affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w
  have htot : (H.tot : ℝ) = 1 := by
    dsimp [H, affineProjectionIncidenceCanonicalUG, Games.Unique.UG.tot]
    rw [NNReal.coe_sum]
    exact hsum
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  have hmass_le_sat :
      CompatibleEdgeMass.weightedMass w Good ≤ (H.satWeight ℓ : ℝ) := by
    unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
    rw [route2UGSatWeight_coe_eq_sum_weight_mul_satIndicator (H := H) (ℓ := ℓ)]
    refine Finset.sum_le_sum ?_
    intro e _he
    by_cases hgood : Good e
    · have hsat : H.sat ℓ e := by
        simpa [H] using hGoodSat e hgood
      change (w e : ℝ) * (if Good e then (1 : ℝ) else 0) ≤
        (H.w e : ℝ) * route2UGSatIndicator H ℓ e
      have hroute : route2UGSatIndicator H ℓ e = 1 := by
        simp [route2UGSatIndicator, hsat]
      rw [hroute]
      simp [hgood, H, affineProjectionIncidenceCanonicalUG]
    · change (w e : ℝ) * (if Good e then (1 : ℝ) else 0) ≤
        (H.w e : ℝ) * route2UGSatIndicator H ℓ e
      by_cases hsat : H.sat ℓ e
      · simp [hgood, route2UGSatIndicator, hsat, H]
      · simp [hgood, route2UGSatIndicator, hsat]
  rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos, htot, div_one]
  exact hmass_le_sat

/--
For the kernel-weighted incidence sampler, an honest canonical labeling has value at least the
outer affine-projection value.
-/
theorem affineProjectionIncidenceCanonicalUG_honest_value_ge_outerValue_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)] :
    G.value labU labV ≤
      (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA
        (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)).val
        (incidenceCanonicalHonestLabeling (G := G) (r := r) ιA labU labV) := by
  classical
  let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  let ℓ := incidenceCanonicalHonestLabeling (G := G) (r := r) ιA labU labV
  let Good : AffineProjectionIncidenceCompressedEdge G r → Prop :=
    fun e => (G.proj e.u e.k).eval (labU e.u) = labV (G.edgeVertex e.u e.k)
  have hgoodMass :
      CompatibleEdgeMass.weightedMass w Good = G.value labU labV := by
    rw [incidenceNoiseWeight_incidenceMarginal_eq_outerUniform
      (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
      (fun u k => (G.proj u k).eval (labU u) = labV (G.edgeVertex u k))]
    rfl
  rw [← hgoodMass]
  exact affineProjectionIncidenceCanonicalUG_value_ge_weightedMass_of_sat
    (G := G) (r := r) ιA w ℓ Good
    (incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
    (by
      intro e he
      exact incidenceCanonicalHonest_edge_sat_of_outer_satisfied
        (G := G) (r := r) ιA w labU labV e he)

/-- Existential YES-side completeness for the kernel-weighted canonical incidence UG. -/
theorem exists_affineProjectionIncidenceCanonicalUG_honest_completeness_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (houter :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - εout ≤ G.value labU labV) :
    ∃ ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R,
      1 - εout ≤
        (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)).val ℓ := by
  rcases houter with ⟨labU, labV, houter⟩
  refine ⟨incidenceCanonicalHonestLabeling (G := G) (r := r) ιA labU labV, ?_⟩
  exact le_trans houter
    (affineProjectionIncidenceCanonicalUG_honest_value_ge_outerValue_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 labU labV)

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
