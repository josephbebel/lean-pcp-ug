import PCP.Hastad.PCPTheorem
import PCP.Hastad.Max3LinMultiplicity
import PCP.Hastad.Edge.Max3LinMultiplicity
import PCP.Max3Lin.UniformCover

/-!
# MAX-3LIN gap reductions with uniformly weighted constraints

The Håstad reductions produce weighted MAX-3LIN instances.  The denominator-clearing lemmas in
`PCP.Max3Lin.UniformCover` show that a weighted instance whose constraint distribution is given by
natural multiplicities has a uniform cover (a uniformly weighted instance with the same Boolean
optimum).  This file applies that to the gap reductions of `PCP.Hastad.PCPTheorem` and
`PCP.Hastad.Composition.RaoPCPTheorem4`: a weighted MAX-3LIN gap reduction whose output instances
have uniform covers, or rational weights, yields a gap reduction to uniformly weighted MAX-3LIN
with the same completeness and soundness.  In particular, when the outer game's edge distribution
and the noise rate `ρ` are rational (`RationalGapNoiseSchedule`), the Håstad reduction itself
yields such a uniform reduction.
-/

namespace PCP.Hastad

noncomputable section

section

universe u v w

namespace WeightedMax3LinBundle

/-- The uniformly weighted MAX-3LIN instance given by a uniform cover of a weighted instance; it
has the same `bitValue` (`uniformize_bitValue`). -/
def uniformize (M : WeightedMax3LinBundle.{u})
    (C : WeightedMax3Lin.UniformConstraintCover.{u, v} M.I) :
    UniformMax3LinBundle.{u, v} where
  Var := M.Var
  varFintype := M.varFintype
  I := C.toUniform
  constraintNonempty := C.coverNonempty
  isUniform := rfl

@[simp]
theorem uniformize_bitValue (M : WeightedMax3LinBundle.{u})
    (C : WeightedMax3Lin.UniformConstraintCover.{u, v} M.I) :
    (M.uniformize C).bitValue = M.bitValue := by
  exact C.toUniform_bitValue_eq

/-- The uniformly weighted MAX-3LIN instance obtained from a weighted instance whose constraint
distribution is `multiplicityDist m` for natural multiplicities `m`, by repeating each constraint
`c` exactly `m c` times. -/
def uniformizeOfMultiplicity (M : WeightedMax3LinBundle.{u})
    (m : M.I.Constraint → ℕ) (hpos : ∃ c, 0 < m c)
    (hweight : M.I.weight = multiplicityDist m hpos) :
    UniformMax3LinBundle.{u, u} :=
  M.uniformize (WeightedMax3Lin.UniformConstraintCover.ofMultiplicity M.I m hpos hweight)

@[simp]
theorem uniformizeOfMultiplicity_bitValue (M : WeightedMax3LinBundle.{u})
    (m : M.I.Constraint → ℕ) (hpos : ∃ c, 0 < m c)
    (hweight : M.I.weight = multiplicityDist m hpos) :
    (M.uniformizeOfMultiplicity m hpos hweight).bitValue = M.bitValue := by
  rw [uniformizeOfMultiplicity, uniformize_bitValue]

end WeightedMax3LinBundle

/-- A reduction from a decision problem `(Source, IsYes)` to uniformly weighted MAX-3LIN for one
fixed gap: YES instances map to instances of Boolean value at least `1 - κ`, NO instances to
instances of value at most `1/2 + δ`.  This is the fixed-gap analogue of
`SourceUniformMax3LINPCPTheorem`. -/
structure SourceUniformMax3LINFixedGapTheorem
    (Source : Type w) (IsYes : Source → Prop) (κ δ : ℝ) where
  reduce : Source → UniformMax3LinBundle.{u, v}
  completenessValue :
    ∀ φ : Source,
      IsYes φ →
        1 - κ ≤ (reduce φ).bitValue
  soundnessValue :
    ∀ φ : Source,
      ¬ IsYes φ →
        (reduce φ).bitValue ≤ 1 / 2 + δ

namespace SourceWeightedMax3LINPCPTheorem

variable {Source : Type w} {IsYes : Source → Prop}

/-- A weighted MAX-3LIN gap reduction (for every gap `η > 0`) whose output instances all come
with uniform covers gives a gap reduction to uniformly weighted MAX-3LIN with the same
parameters. -/
def toUniformMax3LINPCPTheoremWithCovers
    (H : SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes)
    (cover :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        WeightedMax3Lin.UniformConstraintCover.{u, v} (H.reduce η hη φ).I) :
    SourceUniformMax3LINPCPTheorem.{u, v, w} Source IsYes where
  reduce := fun η hη φ => (H.reduce η hη φ).uniformize (cover η hη φ)
  completenessValue := by
    intro η hη φ hyes
    rw [WeightedMax3LinBundle.uniformize_bitValue]
    exact H.completenessValue η hη φ hyes
  soundnessValue := by
    intro η hη φ hno
    rw [WeightedMax3LinBundle.uniformize_bitValue]
    exact H.soundnessValue η hη φ hno

/-- A weighted MAX-3LIN gap reduction whose output constraint distributions are all given by
natural multiplicities gives a gap reduction to uniformly weighted MAX-3LIN with the same
parameters. -/
def toUniformMax3LINPCPTheoremOfMultiplicities
    (H : SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes)
    (m :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        (H.reduce η hη φ).I.Constraint → ℕ)
    (hpos :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        ∃ c, 0 < m η hη φ c)
    (hweight :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        (H.reduce η hη φ).I.weight = multiplicityDist (m η hη φ) (hpos η hη φ)) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  H.toUniformMax3LINPCPTheoremWithCovers fun η hη φ =>
    WeightedMax3Lin.UniformConstraintCover.ofMultiplicity
      (H.reduce η hη φ).I
      (m η hη φ)
      (hpos η hη φ)
      (hweight η hη φ)

end SourceWeightedMax3LINPCPTheorem

namespace SourceWeightedMax3LINFixedGapTheorem

variable {Source : Type w} {IsYes : Source → Prop} {κ δ : ℝ}

/-- A fixed-gap weighted MAX-3LIN reduction whose output instances all come with uniform covers
gives a fixed-gap reduction to uniformly weighted MAX-3LIN with the same `κ` and `δ`. -/
def toUniformMax3LINFixedGapTheoremWithCover
    (H : SourceWeightedMax3LINFixedGapTheorem.{u, w} Source IsYes κ δ)
    (cover :
      ∀ φ : Source,
        WeightedMax3Lin.UniformConstraintCover.{u, v} (H.reduce φ).I) :
    SourceUniformMax3LINFixedGapTheorem.{u, v, w} Source IsYes κ δ where
  reduce := fun φ => (H.reduce φ).uniformize (cover φ)
  completenessValue := by
    intro φ hyes
    rw [WeightedMax3LinBundle.uniformize_bitValue]
    exact H.completenessValue φ hyes
  soundnessValue := by
    intro φ hno
    rw [WeightedMax3LinBundle.uniformize_bitValue]
    exact H.soundnessValue φ hno

/-- A fixed-gap weighted MAX-3LIN reduction whose output constraint distributions are all given
by natural multiplicities gives a fixed-gap reduction to uniformly weighted MAX-3LIN with the
same `κ` and `δ`. -/
def toUniformMax3LINFixedGapTheoremOfMultiplicities
    (H : SourceWeightedMax3LINFixedGapTheorem.{u, w} Source IsYes κ δ)
    (m : ∀ φ : Source, (H.reduce φ).I.Constraint → ℕ)
    (hpos : ∀ φ : Source, ∃ c, 0 < m φ c)
    (hweight :
      ∀ φ : Source,
        (H.reduce φ).I.weight = multiplicityDist (m φ) (hpos φ)) :
    SourceUniformMax3LINFixedGapTheorem.{u, u, w} Source IsYes κ δ :=
  H.toUniformMax3LINFixedGapTheoremWithCover fun φ =>
    WeightedMax3Lin.UniformConstraintCover.ofMultiplicity
      (H.reduce φ).I
      (m φ)
      (hpos φ)
      (hweight φ)

end SourceWeightedMax3LINFixedGapTheorem

/-- A Håstad noise schedule (`GapNoiseSchedule`) with rational noise rates: for each gap `η`,
`ρ(η) = trueCopies/(falseCopies + trueCopies)` and `1 - ρ(η) = falseCopies/(falseCopies +
trueCopies)` for natural numbers with positive sum, so the noise distribution is a multiplicity
distribution. -/
structure RationalGapNoiseSchedule extends GapNoiseSchedule where
  falseCopies : (η : ℝ) → 0 < η → ℕ
  trueCopies : (η : ℝ) → 0 < η → ℕ
  hnoise_pos :
    ∀ (η : ℝ) (hη : 0 < η),
      0 < falseCopies η hη + trueCopies η hη
  hfalse :
    ∀ (η : ℝ) (hη : 0 < η),
      1 - rho η hη =
        (falseCopies η hη : NNReal) /
          (falseCopies η hη + trueCopies η hη : NNReal)
  htrue :
    ∀ (η : ℝ) (hη : 0 < η),
      rho η hη =
        (trueCopies η hη : NNReal) /
          (falseCopies η hη + trueCopies η hη : NNReal)

namespace SourceProjectionGamePCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/-- The Håstad reduction from a projection-game PCP certificate, with a rational noise schedule
and outer edge distributions given by natural multiplicities, is a gap reduction to uniformly
weighted MAX-3LIN. -/
def toUniformMax3LINPCPTheoremWithMultiplicityNoise
    (H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes)
    (S : RationalGapNoiseSchedule)
    (edgeMultiplicity :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        (H.reduce (S.toGapNoiseSchedule.outerSoundness η hη)
          (S.toGapNoiseSchedule.outerSoundness_pos η hη) φ).X ×
          (H.reduce (S.toGapNoiseSchedule.outerSoundness η hη)
            (S.toGapNoiseSchedule.outerSoundness_pos η hη) φ).Y → ℕ)
    (edge_pos :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        ∃ e, 0 < edgeMultiplicity η hη φ e)
    (edge_weight_eq :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        let P := H.reduce (S.toGapNoiseSchedule.outerSoundness η hη)
          (S.toGapNoiseSchedule.outerSoundness_pos η hη) φ
        P.G.q = multiplicityDist (edgeMultiplicity η hη φ) (edge_pos η hη φ)) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  (H.toWeightedMax3LINPCPTheoremWithNoise S.toGapNoiseSchedule)
    |>.toUniformMax3LINPCPTheoremWithCovers
      (fun η hη φ => by
        let P := H.reduce (S.toGapNoiseSchedule.outerSoundness η hη)
          (S.toGapNoiseSchedule.outerSoundness_pos η hη) φ
        exact
          (SampleMultiplicityData.ofNoiseCopies
            (G := P.G) (ρ := S.rho η hη) (hρ := S.rho_le_one η hη)
            (edgeMultiplicity η hη φ) (edge_pos η hη φ)
            (by
              simpa [P] using edge_weight_eq η hη φ)
            (S.falseCopies η hη) (S.trueCopies η hη)
            (S.hnoise_pos η hη) (S.hfalse η hη) (S.htrue η hη))
          |>.foldedMax3LinUniformConstraintCover)

end SourceProjectionGamePCPCertificate

namespace SourceEdgeProjectionGamePCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/-- The edge-sampled Håstad reduction from an edge-projection PCP certificate, with a rational
noise schedule and hidden-edge distributions given by natural multiplicities, is a gap reduction
to uniformly weighted MAX-3LIN. -/
def toUniformMax3LINPCPTheoremWithMultiplicityNoise
    (H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes)
    (S : RationalGapNoiseSchedule)
    (edgeMultiplicity :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        (H.reduce (S.toGapNoiseSchedule.outerSoundness η hη)
          (S.toGapNoiseSchedule.outerSoundness_pos η hη) φ).E → ℕ)
    (edge_pos :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        ∃ e, 0 < edgeMultiplicity η hη φ e)
    (edge_weight_eq :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
        let P := H.reduce (S.toGapNoiseSchedule.outerSoundness η hη)
          (S.toGapNoiseSchedule.outerSoundness_pos η hη) φ
        P.G.q = multiplicityDist (edgeMultiplicity η hη φ) (edge_pos η hη φ)) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  (H.toWeightedMax3LINPCPTheoremWithNoise S.toGapNoiseSchedule)
    |>.toUniformMax3LINPCPTheoremWithCovers
      (fun η hη φ => by
        let P := H.reduce (S.toGapNoiseSchedule.outerSoundness η hη)
          (S.toGapNoiseSchedule.outerSoundness_pos η hη) φ
        exact
          (EdgeSampleMultiplicityData.ofNoiseCopies
            (G := P.G) (ρ := S.rho η hη) (hρ := S.rho_le_one η hη)
            (edgeMultiplicity η hη φ) (edge_pos η hη φ)
            (by
              simpa [P] using edge_weight_eq η hη φ)
            (S.falseCopies η hη) (S.trueCopies η hη)
            (S.hnoise_pos η hη) (S.hfalse η hη) (S.htrue η hη))
          |>.edgeFoldedMax3LinUniformConstraintCover)

end SourceEdgeProjectionGamePCPCertificate

end

end

end PCP.Hastad
