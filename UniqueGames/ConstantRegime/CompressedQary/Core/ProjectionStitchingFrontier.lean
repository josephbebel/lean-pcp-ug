import UniqueGames.ConstantRegime.CompressedQary.Core.ProjectionStitching

/-!
# Projection-compatible quotient stitching frontier

The full-labeling explainer route is too lossy.  The intended replacement is a sampler theorem
that stitches compatible decoded mass directly into bounded left and right outer lists, preserving
projection consistency on many incidences.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

variable {q D : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
Observation-system interface for a projection-quotient sampler.

The observations carry their own compressed edge space and weights.  The field
`outerListSatisfiedMass` is deliberately sampler-facing: for real samplers it may count only the
projection observations explained by lists, rather than the full uniform outer list value.
-/
structure ProjectionQuotientObservationSystem
    (G : AffineProjectionOuter q D) (r : ℕ) where
  Obs : Type
  fintypeObs : Fintype Obs
  weight : Obs → NNReal
  compatible : Obs → Prop
  decidableCompatible : DecidablePred compatible
  outerListSatisfiedMass :
    (G.U → Finset (AffineLabelSpace q G.a)) →
    (G.V → Finset (AffineLabelSpace q G.b)) → ℝ

namespace ProjectionQuotientObservationSystem

attribute [instance] fintypeObs decidableCompatible

variable {r : ℕ} (Obs : ProjectionQuotientObservationSystem G r)

/-- Weighted mass of compatible decoded projection observations. -/
def compatibleMass : ℝ :=
  CompatibleEdgeMass.weightedMass Obs.weight Obs.compatible

end ProjectionQuotientObservationSystem

/--
Frontier interface for the real sampler theorem needed after the sampled-cross obstruction.

For a compressed edge space with compatible decoded edges, the theorem must produce bounded
outer lists whose projection-list value explains the compatible mass up to additive `η`.
The list-size functions may be different on the left and right.
-/
structure ProjectionQuotientStitchingTheorem
    (G : AffineProjectionOuter q D) (EdgeC : Type*) [Fintype EdgeC]
    (w : EdgeC → NNReal) (Compatible : EdgeC → Prop) [DecidablePred Compatible] where
  listSizeU : ℝ → ℕ
  listSizeV : ℝ → ℕ
  stitch :
    ∀ {β η : ℝ}, 0 < η →
      β ≤ CompatibleEdgeMass.weightedMass w Compatible →
        ∃ LU LV,
          (∀ u : G.U, (LU u).card ≤ listSizeU η) ∧
          (∀ v : G.V, (LV v).card ≤ listSizeV η) ∧
            β ≤ η + G.listValue LU LV

/--
Outer quotient-stitching soundness in observation-system form.
This is the black-box theorem a real mixed Grassmann sampler should provide: compatible decoded
observation mass stitches into bounded ordinary outer lists, measured by the sampler's own
projection-observation mass functional.
-/
structure AffineProjectionOuterQuotientStitchingSound
    (G : AffineProjectionOuter q D) (r : ℕ) where
  listSizeU : ℝ → ℕ
  listSizeV : ℝ → ℕ
  sound :
    ∀ (Obs : ProjectionQuotientObservationSystem G r) {β η : ℝ},
      0 < η →
      β ≤ Obs.compatibleMass →
        ∃ LU LV,
          (∀ u : G.U, (LU u).card ≤ listSizeU η) ∧
          (∀ v : G.V, (LV v).card ≤ listSizeV η) ∧
            β ≤ η + Obs.outerListSatisfiedMass LU LV

namespace AffineProjectionOuterQuotientStitchingSound

variable {r : ℕ}

/--
Downstream sampled-cross soundness from the observation-system quotient-stitching interface.
This is the formal version of the three-step proof in the note: local decoder controls compatible
mass, stitching turns compatible mass into list mass, and the outer/list bound controls that mass.
-/
theorem sampledCross_soundness_of_outerQuotientStitchingSound
    (S : AffineProjectionOuterQuotientStitchingSound G r)
    (Obs : ProjectionQuotientObservationSystem G r)
    (localValue : Obs.Obs → ℝ)
    {τ η ν : ℝ}
    (hη0 : 0 < η)
    (hτ1 : τ ≤ 1)
    (hdecoder :
      CompatibleEdgeMass.weightedValue Obs.weight localValue ≤
        τ + (1 - τ) * Obs.compatibleMass)
    (hOuter :
      ∀ LU LV,
        (∀ u : G.U, (LU u).card ≤ S.listSizeU η) →
        (∀ v : G.V, (LV v).card ≤ S.listSizeV η) →
          Obs.outerListSatisfiedMass LU LV ≤ ν) :
    CompatibleEdgeMass.weightedValue Obs.weight localValue ≤
      τ + (1 - τ) * (η + ν) := by
  rcases S.sound Obs hη0 le_rfl with ⟨LU, LV, hLU, hLV, hstitch⟩
  have houterν : Obs.outerListSatisfiedMass LU LV ≤ ν := hOuter LU LV hLU hLV
  have hcompatibleν : Obs.compatibleMass ≤ η + ν := by
    nlinarith
  exact compressedValue_le_tau_eta_outerListValue_twoSided
    Obs.weight localValue Obs.compatible hτ1 hdecoder hcompatibleν

/--
Specialization when the observation-system mass is bounded by the ordinary affine outer list
value.  This is the clean bridge to `G.ListSound` used by the current projection-game files.
-/
theorem sampledCross_soundness_of_projectionQuotientStitching
    (S : AffineProjectionOuterQuotientStitchingSound G r)
    (Obs : ProjectionQuotientObservationSystem G r)
    (localValue : Obs.Obs → ℝ)
    {τ η ν : ℝ}
    (hη0 : 0 < η)
    (hτ1 : τ ≤ 1)
    (hdecoder :
      CompatibleEdgeMass.weightedValue Obs.weight localValue ≤
        τ + (1 - τ) * Obs.compatibleMass)
    (hObsToOuter :
      ∀ LU LV,
        Obs.outerListSatisfiedMass LU LV ≤ G.listValue LU LV)
    (hOuterListSound : G.ListSound (S.listSizeU η) (S.listSizeV η) ν) :
    CompatibleEdgeMass.weightedValue Obs.weight localValue ≤
      τ + (1 - τ) * (η + ν) := by
  exact S.sampledCross_soundness_of_outerQuotientStitchingSound
    Obs localValue hη0 hτ1 hdecoder
    (fun LU LV hLU hLV => le_trans (hObsToOuter LU LV) (hOuterListSound LU LV hLU hLV))

end AffineProjectionOuterQuotientStitchingSound

namespace ProjectionQuotientStitchingTheorem

variable {EdgeC : Type*} [Fintype EdgeC]
variable {w : EdgeC → NNReal}
variable {Compatible : EdgeC → Prop} [DecidablePred Compatible]

/-- Apply the frontier theorem to the full compatible mass. -/
theorem compatibleMass_le_eta_add_outerListValue
    (S : ProjectionQuotientStitchingTheorem G EdgeC w Compatible)
    {η : ℝ} (hη0 : 0 < η) :
    ∃ LU LV,
      (∀ u : G.U, (LU u).card ≤ S.listSizeU η) ∧
      (∀ v : G.V, (LV v).card ≤ S.listSizeV η) ∧
        CompatibleEdgeMass.weightedMass w Compatible ≤ η + G.listValue LU LV := by
  exact S.stitch hη0 le_rfl

/--
Downstream soundness from projection-compatible quotient stitching and bounded-list outer
soundness.  This is the replacement for the insufficient route that tried to use ordinary
soundness and a full-labeling explainer density.
-/
theorem compressedValue_le_tau_eta_listSound
    (S : ProjectionQuotientStitchingTheorem G EdgeC w Compatible)
    (localValue : EdgeC → ℝ)
    {τ η ν : ℝ}
    (hη0 : 0 < η)
    (hτ1 : τ ≤ 1)
    (hdecoder :
      CompatibleEdgeMass.weightedValue w localValue ≤
        τ + (1 - τ) * CompatibleEdgeMass.weightedMass w Compatible)
    (hListSound : G.ListSound (S.listSizeU η) (S.listSizeV η) ν) :
    CompatibleEdgeMass.weightedValue w localValue ≤
      τ + (1 - τ) * (η + ν) := by
  rcases S.compatibleMass_le_eta_add_outerListValue hη0 with
    ⟨LU, LV, hLU, hLV, hstitch⟩
  have hlist : G.listValue LU LV ≤ ν := hListSound LU LV hLU hLV
  have hstitchν :
      CompatibleEdgeMass.weightedMass w Compatible ≤ η + ν := by
    nlinarith
  exact compressedValue_le_tau_eta_outerListValue_twoSided
    w localValue Compatible hτ1 hdecoder hstitchν

/--
Ordinary outer soundness is still usable only after a genuine stitching theorem has reduced the
problem to bounded list sizes that the ordinary-to-list loss can afford.
-/
theorem compressedValue_le_tau_eta_ordinarySound_budget
    (S : ProjectionQuotientStitchingTheorem G EdgeC w Compatible)
    (localValue : EdgeC → ℝ)
    {τ η s ν : ℝ}
    (hη0 : 0 < η)
    (hτ1 : τ ≤ 1)
    (hdecoder :
      CompatibleEdgeMass.weightedValue w localValue ≤
        τ + (1 - τ) * CompatibleEdgeMass.weightedMass w Compatible)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hbudget : (S.listSizeU η : ℝ) * (S.listSizeV η : ℝ) * s ≤ ν) :
    CompatibleEdgeMass.weightedValue w localValue ≤
      τ + (1 - τ) * (η + ν) := by
  exact S.compressedValue_le_tau_eta_listSound localValue hη0 hτ1 hdecoder
    (AffineProjectionOuter.ListSound.of_ordinarySound
      (G := G) (S.listSizeU η) (S.listSizeV η) hSound hbudget)

end ProjectionQuotientStitchingTheorem

end

end UniqueGames.ConstantRegime
