import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.SampledCross
import UniqueGames.ConstantRegime.CompressedQary.Incidence.NoiseWeightedGap

/-!
# Sampled-cross UG completeness

The sampled canonical-query UG keeps foldedness in the vertex space.  This file proves that the
honest canonical-query labeling extends back to the existing honest raw-folded incidence tables,
so the noise-weighted route-2 completeness theorem transfers directly to the sampled UG value.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- A folded raw incidence table is equivariant under global output shifts of small queries. -/
theorem foldedIncidenceTableLabel_addConstRawQuery
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (t : FoldedIncidenceTableLabel (q := q) (r := r) ιA)
    (x : SmallQuery q r) (c : LongCodeValue q) :
    t.1 (SmallQuery.addConstRawQuery c x) = t.1 x + c := by
  simpa [SmallQuery.smallQueryLongCodePointEquiv_symm_add_const]
    using
      t.2 (smallQueryLongCodePointEquiv (q := q) (r := r) ιA x) c

/-- Canonical restriction plus folded extension recovers any folded raw incidence table. -/
theorem foldExtend_eq_of_foldedIncidenceTableLabel
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (t : FoldedIncidenceTableLabel (q := q) (r := r) ιA)
    (x : SmallQuery q r) :
    SmallQuery.foldExtend (fun ξ : SmallQuery.CanonQuery q r => t.1 ξ.val) x =
      t.1 x := by
  unfold SmallQuery.foldExtend
  rw [← foldedIncidenceTableLabel_addConstRawQuery (q := q) (r := r) ιA t
    (SmallQuery.canonQuery x).val (SmallQuery.queryShift x)]
  rw [← SmallQuery.rawQuery_eq_canon_add_shift x]

/-- Honest sampled canonical-query labeling induced by an affine-projection outer labeling. -/
def sampledCrossHonestLabeling
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    SampledCrossVertex G r → LongCodeValue q :=
  fun vq =>
    incidenceRawHonestTableLabeling (G := G) (r := r) ιA labU labV vq.1 vq.2.val

@[simp]
theorem sampledCrossFoldedRawTable_honest
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (v : AffineProjectionIncidenceVertex G r) :
    sampledCrossFoldedRawTable (G := G) (r := r)
        (sampledCrossHonestLabeling (G := G) (r := r) ιA labU labV) v
      =
    incidenceRawHonestTableLabeling (G := G) (r := r) ιA labU labV v := by
  funext x
  exact foldExtend_eq_of_foldedIncidenceTableLabel (q := q) (r := r) ιA
    (incidenceRawFoldedHonestLabeling (G := G) (r := r) ιA labU labV v) x

@[simp]
theorem sampledCrossFoldedRawLabel_honest
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (v : AffineProjectionIncidenceVertex G r) :
    sampledCrossFoldedRawLabel (G := G) (r := r) ιA
        (sampledCrossHonestLabeling (G := G) (r := r) ιA labU labV) v
      =
    incidenceRawFoldedHonestLabeling (G := G) (r := r) ιA labU labV v := by
  apply Subtype.ext
  exact sampledCrossFoldedRawTable_honest (G := G) (r := r) ιA labU labV v

theorem qary_noise_completeness_error_nonneg
    {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    0 ≤ (1 - ρ) * (1 - 1 / (q : ℝ)) := by
  have hsecond : 0 ≤ (1 : ℝ) - 1 / (q : ℝ) := by
    have hq : (1 : ℝ) ≤ q := by
      exact_mod_cast
        (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero (NeZero.ne q)) : 1 ≤ q)
    have hqpos : (0 : ℝ) < q := by positivity
    have hdiv : 1 / (q : ℝ) ≤ 1 := by
      exact (div_le_one hqpos).2 hq
    nlinarith
  exact mul_nonneg (by nlinarith) hsecond

theorem qary_noise_completeness_error_le_one
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) * (1 - 1 / (q : ℝ)) ≤ 1 := by
  have hfirst0 : 0 ≤ 1 - ρ := by nlinarith
  have hfirst1 : 1 - ρ ≤ 1 := by nlinarith
  have hsecond0 : 0 ≤ (1 : ℝ) - 1 / (q : ℝ) := by
    have hq : (1 : ℝ) ≤ q := by
      exact_mod_cast
        (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero (NeZero.ne q)) : 1 ≤ q)
    have hqpos : (0 : ℝ) < q := by positivity
    have hdiv : 1 / (q : ℝ) ≤ 1 := by
      exact (div_le_one hqpos).2 hq
    nlinarith
  have hsecond1 : (1 : ℝ) - 1 / (q : ℝ) ≤ 1 := by
    have hdiv_nonneg : 0 ≤ 1 / (q : ℝ) := by positivity
    nlinarith
  have hmul : (1 - ρ) * (1 - 1 / (q : ℝ)) ≤ 1 * 1 := by
    exact mul_le_mul hfirst1 hsecond1 hsecond0 (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith

omit [NeZero q] in
theorem qary_noise_completeness_error_local_bound
    {ρ : ℝ} :
    1 - (1 - ρ) * (1 - 1 / (q : ℝ))
      ≤ (1 / q : ℝ) + ρ * (1 - 1 / q) := by
  ring_nf
  exact le_rfl

/-- YES-side completeness for a fixed honest outer labeling. -/
theorem sampledCrossUG_honest_completeness_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout εloc : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (houter : 1 - εout ≤ G.value labU labV)
    (hlocal : 1 - εloc ≤ (1 / q : ℝ) + ρ * (1 - 1 / q)) :
    1 - εout - εloc ≤
      (affineProjectionIncidenceSampledCrossUG
        (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val
        (sampledCrossHonestLabeling (G := G) (r := r) ιA labU labV) := by
  rw [sampledCrossUG_value_eq_rawFoldedCompressedValue
    (G := G) (r := r) ιA hρ0 hρ1 Dcross]
  have hlabel :
      sampledCrossFoldedRawLabel (G := G) (r := r) ιA
          (sampledCrossHonestLabeling (G := G) (r := r) ιA labU labV)
        =
      incidenceRawFoldedHonestLabeling (G := G) (r := r) ιA labU labV := by
    funext v
    exact sampledCrossFoldedRawLabel_honest (G := G) (r := r) ιA labU labV v
  rw [hlabel]
  exact
    incidenceRawFoldedCrossPairListDecoder_honest_completeness_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 Dcross labU labV
      hεout0 hεloc0 hεloc1 houter hlocal

/-- Existential YES-side completeness for the sampled canonical-query UG. -/
theorem exists_sampledCrossUG_honest_completeness_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout εloc : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (houter : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - εout ≤ G.value labU labV)
    (hlocal : 1 - εloc ≤ (1 / q : ℝ) + ρ * (1 - 1 / q)) :
    ∃ ℓ : SampledCrossVertex G r → LongCodeValue q,
      1 - εout - εloc ≤
        (affineProjectionIncidenceSampledCrossUG
          (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ := by
  rcases houter with ⟨labU, labV, houter⟩
  refine ⟨sampledCrossHonestLabeling (G := G) (r := r) ιA labU labV, ?_⟩
  exact sampledCrossUG_honest_completeness_noiseWeighted
    (G := G) (r := r) ιA hρ0 hρ1 Dcross labU labV
    hεout0 hεloc0 hεloc1 houter hlocal

/-- ε/2 split form of sampled-cross completeness. -/
theorem exists_sampledCrossUG_honest_completeness_ge_one_sub_epsilon_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (houter : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - ε / 2 ≤ G.value labU labV)
    (hlocal : 1 - ε / 2 ≤ (1 / q : ℝ) + ρ * (1 - 1 / q)) :
    ∃ ℓ : SampledCrossVertex G r → LongCodeValue q,
      1 - ε ≤
        (affineProjectionIncidenceSampledCrossUG
          (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ := by
  have hεhalf0 : 0 ≤ ε / 2 := by nlinarith
  have hεhalf1 : ε / 2 ≤ 1 := by nlinarith
  rcases exists_sampledCrossUG_honest_completeness_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hεhalf0 hεhalf0 hεhalf1 houter hlocal with
    ⟨ℓ, hℓ⟩
  refine ⟨ℓ, ?_⟩
  have hsplit : 1 - ε = 1 - ε / 2 - ε / 2 := by ring
  rw [hsplit]
  exact hℓ

/--
Paper-shaped sampled-cross completeness with the q-ary noise error
`(1 - ρ) * (1 - 1/q)` in place of an abstract local error parameter.
-/
theorem sampledCrossUG_completeness
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hεout0 : 0 ≤ εout)
    (houter : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - εout ≤ G.value labU labV) :
    ∃ ℓ : SampledCrossVertex G r → LongCodeValue q,
      1 - εout - (1 - ρ) * (1 - 1 / (q : ℝ)) ≤
        (affineProjectionIncidenceSampledCrossUG
          (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ := by
  exact exists_sampledCrossUG_honest_completeness_noiseWeighted
    (G := G) (r := r) ιA hρ0 hρ1 Dcross
    hεout0
    (by exact qary_noise_completeness_error_nonneg (q := q) hρ1)
    (by exact qary_noise_completeness_error_le_one (q := q) hρ0 hρ1)
    houter
    (qary_noise_completeness_error_local_bound (q := q) (ρ := ρ))

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
