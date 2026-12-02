import UniqueGames.ConstantRegime.CompressedQary.Route2.Basic

/-!
# Route-2 incidence completeness

This file adds the YES-side folded-dictator labeling for the route-2 incidence cross layer.
It keeps the proof at the local compressed-value level; the later deterministic UG expansion can
reuse this without forcing extra imports into the soundness route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Honest folded quotient tables induced by an affine-projection outer labeling. -/
def incidenceFoldedHonestLabeling
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    AffineProjectionIncidenceVertex G r → FoldedLongCodeTable q R
  | Sum.inl x =>
      ⟨localQuotientDictator (q := q) ιA
          (x.2.2.eval ((G.proj x.1 x.2.1).eval (labU x.1))),
        localQuotientDictator_folded (q := q) ιA
          (x.2.2.eval ((G.proj x.1 x.2.1).eval (labU x.1)))⟩
  | Sum.inr y =>
      ⟨localQuotientDictator (q := q) ιA (y.2.eval (labV y.1)),
        localQuotientDictator_folded (q := q) ιA (y.2.eval (labV y.1))⟩

/--
On a satisfied outer incidence, the honest folded quotient tables have exactly the dictator
cross-acceptance value.
-/
theorem incidenceFoldedHonest_localValue_eq_of_outer_satisfied
    (ιA : SmallLabelSpace q r ≃ Fin R) (ρ : ℝ)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (hsat : (G.proj e.u e.k).eval (labU e.u) = labV (G.edgeVertex e.u e.k)) :
    incidenceFoldedCrossLocalValue (G := G) (r := r) ιA ρ e
        (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (leftVertex e))
        (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (rightVertex e))
      =
    (1 / q : ℝ) + ρ * (1 - 1 / q) := by
  classical
  simp [incidenceFoldedCrossLocalValue, incidenceFoldedHonestLabeling,
    leftVertex, rightVertex, hsat]
  simpa [one_div] using
    localQuotientCrossAcceptance_honest_dictators_eq
      (q := q) (R := R) ιA (Equiv.refl (SmallLabelSpace q r)) ρ
      (e.P.eval (labV (G.edgeVertex e.u e.k)))

/-- The canonical incidence good-edge mass is exactly the outer affine-projection value. -/
theorem incidenceFoldedHonest_goodMass_eq_outerValue
    [Nonempty (QuotientPatch q G.b r)]
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    CompatibleEdgeMass.weightedMass (uniformWeight (G := G) (r := r))
        (fun e : AffineProjectionIncidenceCompressedEdge G r =>
          (G.proj e.u e.k).eval (labU e.u) = labV (G.edgeVertex e.u e.k))
      =
    G.value labU labV := by
  classical
  rw [uniformWeight_incidenceMarginal_eq_outerUniform (G := G) (r := r)
    (fun u k => (G.proj u k).eval (labU u) = labV (G.edgeVertex u k))]
  rfl

/--
YES-side folded incidence completeness.  If the outer labeling satisfies all but `εout` of the
outer incidences and the local cross dictator value is at least `1 - εloc`, then the compressed
folded route-2 value is at least `1 - εout - εloc`.
-/
theorem incidenceFoldedCrossPairListDecoder_honest_completeness
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout εloc : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    [Nonempty (QuotientPatch q G.b r)]
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (houter : 1 - εout ≤ G.value labU labV)
    (hlocal : 1 - εloc ≤ (1 / q : ℝ) + ρ * (1 - 1 / q)) :
    1 - εout - εloc ≤
      SmallLocalPairListDecoder.compressedValue
        (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
        (uniformWeight (G := G) (r := r))
        leftVertex
        rightVertex
        (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV) := by
  classical
  let Good : AffineProjectionIncidenceCompressedEdge G r → Prop :=
    fun e => (G.proj e.u e.k).eval (labU e.u) = labV (G.edgeVertex e.u e.k)
  let localValue : AffineProjectionIncidenceCompressedEdge G r → ℝ :=
    fun e =>
      incidenceFoldedCrossLocalValue (G := G) (r := r) ιA ρ e
        (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (leftVertex e))
        (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (rightVertex e))
  have hgood : 1 - εout ≤
      CompatibleEdgeMass.weightedMass (uniformWeight (G := G) (r := r)) Good := by
    rw [incidenceFoldedHonest_goodMass_eq_outerValue (G := G) (r := r) labU labV]
    exact houter
  have hlocalEdge : ∀ e, Good e → 1 - εloc ≤ localValue e := by
    intro e he
    rw [show localValue e =
        incidenceFoldedCrossLocalValue (G := G) (r := r) ιA ρ e
          (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (leftVertex e))
          (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (rightVertex e)) from rfl]
    rw [incidenceFoldedHonest_localValue_eq_of_outer_satisfied
      (G := G) (r := r) ιA ρ labU labV e he]
    exact hlocal
  have hnonneg : ∀ e, 0 ≤ localValue e := by
    intro e
    rw [show localValue e =
        incidenceFoldedCrossLocalValue (G := G) (r := r) ιA ρ e
          (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (leftVertex e))
          (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (rightVertex e)) from rfl]
    exact localQuotientCrossAcceptance_nonneg
      (q := q) ιA (Equiv.refl (SmallLabelSpace q r)) ρ
      ((incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (leftVertex e)).1)
      ((incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (rightVertex e)).1)
      ⟨hρ0, hρ1⟩
  have hcomplete :=
    compressedCompleteness_of_outerCompleteness_and_localCompleteness
      (w := uniformWeight (G := G) (r := r))
      (Good := Good)
      (localValue := localValue)
      hεout0 hεloc0 hεloc1 hgood hlocalEdge hnonneg
  simpa [SmallLocalPairListDecoder.compressedValue, incidenceFoldedCrossPairListDecoder,
    localValue]
    using hcomplete

/-- Existential YES-side completeness from an outer affine-projection labeling. -/
theorem exists_incidenceFoldedCrossPairListDecoder_honest_completeness
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout εloc : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty (QuotientPatch q G.b r)]
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (houter : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - εout ≤ G.value labU labV)
    (hlocal : 1 - εloc ≤ (1 / q : ℝ) + ρ * (1 - 1 / q)) :
    ∃ ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable q R,
      1 - εout - εloc ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ := by
  rcases houter with ⟨labU, labV, houter⟩
  refine ⟨incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV, ?_⟩
  exact incidenceFoldedCrossPairListDecoder_honest_completeness
    (G := G) (r := r) ιA hρ0 hρ1 Dcross labU labV
    hεout0 hεloc0 hεloc1 houter hlocal

/--
The standard ε/2 completeness split for route 2: if the outer instance is complete up to `ε / 2`
and the local dictator cross value is also at least `1 - ε / 2`, the compressed folded value is
at least `1 - ε`.
-/
theorem exists_incidenceFoldedCrossPairListDecoder_honest_completeness_ge_one_sub_epsilon
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty (QuotientPatch q G.b r)]
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (houter : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - ε / 2 ≤ G.value labU labV)
    (hlocal : 1 - ε / 2 ≤ (1 / q : ℝ) + ρ * (1 - 1 / q)) :
    ∃ ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable q R,
      1 - ε ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ := by
  have hεhalf0 : 0 ≤ ε / 2 := by nlinarith
  have hεhalf1 : ε / 2 ≤ 1 := by nlinarith
  rcases exists_incidenceFoldedCrossPairListDecoder_honest_completeness
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hεhalf0 hεhalf0 hεhalf1 houter hlocal with
    ⟨ℓ, hℓ⟩
  refine ⟨ℓ, ?_⟩
  have hsplit : 1 - ε = 1 - ε / 2 - ε / 2 := by ring
  rw [hsplit]
  exact hℓ

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
