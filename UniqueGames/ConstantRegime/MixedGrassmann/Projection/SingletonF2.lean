import UniqueGames.ConstantRegime.MixedGrassmann.WeightedF2
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.QuotientSampler

/-!
# Singleton projection stitching for the binary mixed-Grassmann route

This file formalizes the singleton projection stitching step: once robust
vertexwise decoding has selected one affine label at each outer vertex,
compatible projection edges are covered by left misses, right misses, false quotient
collisions, or genuinely satisfied outer incidences.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- The `singleton*` predicates below are `def`-wrapped equalities/disequalities, so instance
-- resolution cannot see that they are decidable, yet `CompatibleEdgeMass.weightedMass` asks for a
-- `DecidablePred` in the *statements* (where a `classical` tactic cannot reach).
-- `open scoped Classical` supplies `Classical.propDecidable` at *low* priority (real instances
-- still win) and, being an `open`, it does not escape this file.
open scoped Classical

noncomputable section

namespace AffineProjectionQuotientEdge

variable {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- The two decoded quotient endpoint values on a projection edge agree. -/
def singletonProjectionCompatible
    (leftValue rightValue : AffineProjectionQuotientEdge G r → SmallLabelSpace q r)
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  leftValue e = rightValue e

/-- The selected left outer label does not hit the decoded left quotient observation. -/
def singletonLeftMiss
    (leftValue : AffineProjectionQuotientEdge G r → SmallLabelSpace q r)
    (labU : G.LeftLabeling)
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  e.leftPatch.eval (labU e.u) ≠ leftValue e

/-- The selected right outer label does not hit the decoded right quotient observation. -/
def singletonRightMiss
    (rightValue : AffineProjectionQuotientEdge G r → SmallLabelSpace q r)
    (labV : G.RightLabeling)
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  e.rightPatch.eval (labV (G.edgeVertex e.u e.k)) ≠ rightValue e

/-- The selected labels collide under the quotient patch but do not satisfy the outer edge. -/
def singletonFalseCollision
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  e.patch.eval ((G.proj e.u e.k).eval (labU e.u)) =
      e.patch.eval (labV (G.edgeVertex e.u e.k)) ∧
    (G.proj e.u e.k).eval (labU e.u) ≠ labV (G.edgeVertex e.u e.k)

/-- The selected singleton labels satisfy the ordinary outer projection incidence. -/
def singletonOuterSat
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  (G.proj e.u e.k).eval (labU e.u) = labV (G.edgeVertex e.u e.k)

/--
Pointwise decomposition of a compatible singleton projection edge.

If the decoded quotient endpoint values agree and neither selected endpoint label
misses its observation, then the selected labels have equal image under the quotient
patch.  They therefore either satisfy the outer projection edge or form a false
quotient collision.
-/
theorem singletonProjectionCompatible_cover
    (leftValue rightValue : AffineProjectionQuotientEdge G r → SmallLabelSpace q r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (e : AffineProjectionQuotientEdge G r)
    (hcompat : singletonProjectionCompatible leftValue rightValue e) :
    singletonLeftMiss leftValue labU e ∨
      singletonRightMiss rightValue labV e ∨
        singletonFalseCollision labU labV e ∨
          singletonOuterSat labU labV e := by
  classical
  by_cases hleft : singletonLeftMiss leftValue labU e
  · exact Or.inl hleft
  by_cases hright : singletonRightMiss rightValue labV e
  · exact Or.inr (Or.inl hright)
  have hleft_hit : e.leftPatch.eval (labU e.u) = leftValue e := by
    unfold singletonLeftMiss at hleft
    exact not_not.mp hleft
  have hright_hit :
      e.rightPatch.eval (labV (G.edgeVertex e.u e.k)) = rightValue e := by
    unfold singletonRightMiss at hright
    exact not_not.mp hright
  have hcompat_eq : leftValue e = rightValue e := by
    exact hcompat
  have hpatch_eq :
      e.patch.eval ((G.proj e.u e.k).eval (labU e.u)) =
        e.patch.eval (labV (G.edgeVertex e.u e.k)) := by
    calc
      e.patch.eval ((G.proj e.u e.k).eval (labU e.u))
          = e.leftPatch.eval (labU e.u) := by
            exact (leftPatch_eval e (labU e.u)).symm
      _ = leftValue e := hleft_hit
      _ = rightValue e := hcompat_eq
      _ = e.rightPatch.eval (labV (G.edgeVertex e.u e.k)) := hright_hit.symm
      _ = e.patch.eval (labV (G.edgeVertex e.u e.k)) := by
            rw [rightPatch_eval]
  by_cases hsat : singletonOuterSat labU labV e
  · exact Or.inr (Or.inr (Or.inr hsat))
  · refine Or.inr (Or.inr (Or.inl ?_))
    exact ⟨hpatch_eq, by
      unfold singletonOuterSat at hsat
      exact hsat⟩

/-- Under uniform quotient-edge weights, singleton outer satisfaction has exactly outer value. -/
theorem singletonOuterSat_mass_eq_outerValue
    {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}
    [Nonempty (QuotientPatch q G.b r)]
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
        (singletonOuterSat labU labV) =
      G.value labU labV := by
  classical
  let pred : G.U → Fin D → Prop :=
    fun u k => (G.proj u k).eval (labU u) = labV (G.edgeVertex u k)
  have hmass_congr :
      CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
          (singletonOuterSat labU labV) =
        CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
          (fun e : AffineProjectionQuotientEdge G r => pred e.u e.k) := by
    exact CompatibleEdgeMass.weightedMass_congr
      (uniformEdgeWeight (G := G) (r := r)) (fun e => by rfl)
  calc
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
        (singletonOuterSat labU labV)
        =
      CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
        (fun e : AffineProjectionQuotientEdge G r => pred e.u e.k) := hmass_congr
    _ = Probability.avg (fun uk : G.U × Fin D => if pred uk.1 uk.2 then (1 : ℝ) else 0) := by
          rw [uniformEdgeWeight_incidenceMarginal_eq_outerUniform
            (G := G) (r := r) (pred := pred)]
    _ = G.value labU labV := by
          simp [pred, AffineProjectionOuter.value, AffineProjectionOuter.edgeSatisfied]

end AffineProjectionQuotientEdge

universe u v

/--
Sampler-facing quotient collision interface.

Under uniform projection quotient-edge sampling, selected labels that do not satisfy the outer
edge collide under the random right quotient patch with mass at most `χ`.
The binary instance is `quotientPatchCollisionBoundF2` in `QuotientPatchKernelF2.lean`.
-/
structure QuotientPatchCollisionBound (q r : ℕ) [NeZero q] (χ : ℝ) : Prop where
  falseCollisionMass_le :
    ∀ {D : ℕ} {G : AffineProjectionOuter.{u, v} q D}
      [Nonempty (QuotientPatch q G.b r)]
      (labU : G.LeftLabeling) (labV : G.RightLabeling),
      CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.singletonFalseCollision labU labV) ≤ χ

/--
Projection-compatible mass bound with singleton decoded outer labels.

This is the typed version of the singleton decomposition: compatible projection
mass is at most left missed mass plus right missed mass plus the
quotient-collision budget plus the ordinary outer value of the selected labels.
-/
theorem projectionCompatibleMass_le_miss_add_collision_add_outerValue_singleton
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ : ℝ}
    (hCollision : QuotientPatchCollisionBound.{u, v} 2 r χ)
    (leftValue rightValue : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.singletonProjectionCompatible leftValue rightValue)
      ≤
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.singletonLeftMiss leftValue labU)
      +
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.singletonRightMiss rightValue labV)
      +
    χ
      +
    G.value labU labV := by
  classical
  let w : AffineProjectionQuotientEdge G r → NNReal :=
    AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r)
  let Compatible : AffineProjectionQuotientEdge G r → Prop :=
    AffineProjectionQuotientEdge.singletonProjectionCompatible leftValue rightValue
  let LeftMiss : AffineProjectionQuotientEdge G r → Prop :=
    AffineProjectionQuotientEdge.singletonLeftMiss leftValue labU
  let RightMiss : AffineProjectionQuotientEdge G r → Prop :=
    AffineProjectionQuotientEdge.singletonRightMiss rightValue labV
  let FalseCollision : AffineProjectionQuotientEdge G r → Prop :=
    AffineProjectionQuotientEdge.singletonFalseCollision (G := G) (r := r) labU labV
  let OuterSat : AffineProjectionQuotientEdge G r → Prop :=
    AffineProjectionQuotientEdge.singletonOuterSat (G := G) (r := r) labU labV
  have hpoint :
      ∀ e : AffineProjectionQuotientEdge G r, Compatible e →
        LeftMiss e ∨ RightMiss e ∨ FalseCollision e ∨ OuterSat e := by
    intro e hcompat
    exact AffineProjectionQuotientEdge.singletonProjectionCompatible_cover
      leftValue rightValue labU labV e hcompat
  have hcollision :
      CompatibleEdgeMass.weightedMass w FalseCollision ≤ χ := by
    exact hCollision.falseCollisionMass_le (G := G) labU labV
  have houter :
      CompatibleEdgeMass.weightedMass w OuterSat ≤ G.value labU labV := by
    exact le_of_eq
      (AffineProjectionQuotientEdge.singletonOuterSat_mass_eq_outerValue
        (G := G) (r := r) labU labV)
  have hstitch :=
    projectionCompatibleMass_le_outerListValue_of_vertexwiseStitching
      w Compatible LeftMiss RightMiss FalseCollision OuterSat hpoint
      (le_refl (CompatibleEdgeMass.weightedMass w LeftMiss))
      (le_refl (CompatibleEdgeMass.weightedMass w RightMiss))
      hcollision houter
  exact hstitch

/--
Projection value bound in terms of left/right consistency deficits, specialized to
the singleton projection-compatible decomposition over the concrete quotient-edge
sampler.
-/
theorem projectionValue_le_tau_add_consistencyDeficits_singleton
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ s τP K projectionValue leftConsistencyValue rightConsistencyValue : ℝ}
    (hCollision : QuotientPatchCollisionBound.{u, v} 2 r χ)
    (leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (hτP1 : τP ≤ 1)
    (hprojection :
      projectionValue ≤
        τP + (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
            (AffineProjectionQuotientEdge.singletonProjectionCompatible
              leftDecoded rightDecoded))
    (houterSound : G.value labU labV ≤ s)
    (hmissL :
      CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.singletonLeftMiss leftDecoded labU)
        ≤ K * (1 - leftConsistencyValue))
    (hmissR :
      CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.singletonRightMiss rightDecoded labV)
        ≤ K * (1 - rightConsistencyValue)) :
    projectionValue ≤
      τP + (1 - τP) *
        (K * (1 - leftConsistencyValue) +
          K * (1 - rightConsistencyValue) + χ + s) := by
  let w := AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r)
  let Compatible :=
    AffineProjectionQuotientEdge.singletonProjectionCompatible leftDecoded rightDecoded
  let LeftMiss := AffineProjectionQuotientEdge.singletonLeftMiss leftDecoded labU
  let RightMiss := AffineProjectionQuotientEdge.singletonRightMiss rightDecoded labV
  have hcompatible_raw :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        CompatibleEdgeMass.weightedMass w LeftMiss +
          CompatibleEdgeMass.weightedMass w RightMiss + χ + G.value labU labV := by
    exact projectionCompatibleMass_le_miss_add_collision_add_outerValue_singleton
      (G := G) (r := r) hCollision leftDecoded rightDecoded labU labV
  have hcompatible :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        CompatibleEdgeMass.weightedMass w LeftMiss +
          CompatibleEdgeMass.weightedMass w RightMiss + χ + s := by
    nlinarith
  exact projectionValue_le_tau_add_consistencyDeficits
    hτP1 hprojection hcompatible hmissL hmissR

/--
Chosen-weight constant-gap endpoint for the singleton projection route.

This is the concrete scalar soundness package for the singleton route:
projection stitching gives the projection tradeoff, and the balanced mixed
weights absorb the two consistency-deficit terms.
-/
theorem mixedValue_le_constantGap_of_singletonProjection_chosenWeights
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ s τP K γ leftConsistencyValue rightConsistencyValue projectionValue : ℝ}
    (hCollision : QuotientPatchCollisionBound.{u, v} 2 r χ)
    (leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + s ≤ 1 / 4)
    (hleftOne : leftConsistencyValue ≤ 1)
    (hrightOne : rightConsistencyValue ≤ 1)
    (hprojection :
      projectionValue ≤
        τP + (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
            (AffineProjectionQuotientEdge.singletonProjectionCompatible
              leftDecoded rightDecoded))
    (houterSound : G.value labU labV ≤ s)
    (hmissL :
      CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.singletonLeftMiss leftDecoded labU)
        ≤ K * (1 - leftConsistencyValue))
    (hmissR :
      CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.singletonRightMiss rightDecoded labV)
        ≤ K * (1 - rightConsistencyValue)) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * leftConsistencyValue + wR * rightConsistencyValue + wP * projectionValue
      ≤ 1 - 3 * wP / 16 := by
  have hVP_bound :
      projectionValue ≤
        τP + (1 - τP) *
          (K * (1 - leftConsistencyValue) +
            K * (1 - rightConsistencyValue) + χ + s) :=
    projectionValue_le_tau_add_consistencyDeficits_singleton
      (G := G) (r := r) hCollision leftDecoded rightDecoded labU labV
      hτP1 hprojection houterSound hmissL hmissR
  exact mixedValue_le_constantGap_of_projectionTradeoff_chosenWeights
    (K := K) (τ := τP) (χ := χ) (s := s) (γ := γ)
    (VL := leftConsistencyValue) (VR := rightConsistencyValue) (VP := projectionValue)
    hK0 hτP0 hτP1 hτgap hγ hχs hleftOne hrightOne hVP_bound

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Object-level constant-gap theorem for the singleton projection route.

For each mixed labeling, assume we can extract singleton decoded projection
observations and selected outer labels whose left/right miss masses are controlled
by the consistency deficits.  Ordinary outer soundness supplies the `s` term, and
the scalar singleton endpoint gives a uniform gap for `M.value`.
-/
theorem value_le_constantGap_of_singletonProjection_chosenWeights
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ s τP K γ : ℝ}
    (hCollision : QuotientPatchCollisionBound.{u, v} 2 r χ)
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + s ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterSound : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ labU : G.LeftLabeling,
        ∃ labV : G.RightLabeling,
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.singletonProjectionCompatible
                    leftDecoded rightDecoded)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonLeftMiss leftDecoded labU)
            ≤ K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonRightMiss rightDecoded labV)
            ≤ K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  intro ℓ
  rcases hdecoded ℓ with
    ⟨leftDecoded, rightDecoded, labU, labV, hprojection, hmissL, hmissR⟩
  have hscalar :=
    mixedValue_le_constantGap_of_singletonProjection_chosenWeights
      (G := G) (r := r)
      hCollision leftDecoded rightDecoded labU labV
      hK0 hτP0 hτP1 hτgap hγ hχs
      (hleftOne ℓ) (hrightOne ℓ)
      hprojection (houterSound labU labV) hmissL hmissR
  simpa [MixedGrassmannUG.value, hwL, hwR, hwP] using hscalar

end MixedGrassmannUG

end

end UniqueGames.ConstantRegime
