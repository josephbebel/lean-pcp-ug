import PCP.Hastad.PCPTheorem
import PCP.Max3Lin.UniformCover
import UniqueGames.ConstantRegime.Reductions.Max3LINCertificate

/-!
# Uniformizing source-level weighted MAX-3LIN PCP theorems

This file converts the weighted MAX-3LIN output of `PCP.Hastad.PCPTheorem` to the uniform
bounded-occurrence certificate in `UniqueGames.ConstantRegime.Reductions.Max3LINCertificate`.

This file records the exact bridge between those two shapes: if every weighted output has an
exact finite uniform cover and the covered instance has a source-uniform occurrence bound, then the
weighted PCP theorem instantiates the existing uniform bounded-occurrence certificate.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PCPMax3LIN

universe u v w

variable {Source : Type w} {IsYes : Source → Prop}

/-- Package a covered weighted Håstad output as a uniform weighted MAX-3LIN instance. -/
def uniformInstanceOfCover
    (M : PCP.Hastad.WeightedMax3LinBundle.{u}) [DecidableEq M.Var]
    (C : PCP.WeightedMax3Lin.UniformConstraintCover.{u, u} M.I) :
    UniformWeightedMax3LINInstance.{u} where
  Var := M.Var
  varFintype := M.varFintype
  varDecEq := inferInstance
  I := C.toUniform
  constraintNonempty := C.coverNonempty
  uniformWeight := rfl

/-- Package a covered weighted Håstad output as the source-level exact-uniform bundle. -/
def uniformBundleOfCover
    (M : PCP.Hastad.WeightedMax3LinBundle.{u})
    (C : PCP.WeightedMax3Lin.UniformConstraintCover.{u, v} M.I) :
    PCP.Hastad.UniformMax3LinBundle.{u, v} where
  Var := M.Var
  varFintype := M.varFintype
  I := C.toUniform
  constraintNonempty := C.coverNonempty
  isUniform := rfl

/-- The copied-constraint occurrence count induced by natural multiplicities. -/
def multiplicityOccurrenceCount
    {Var : Type u} [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) (m : I.Constraint → ℕ) (x : Var) : ℕ :=
  ∑ c : I.Constraint,
    if (I.lit₁ c).var = x ∨ (I.lit₂ c).var = x ∨ (I.lit₃ c).var = x then m c else 0

/-- Natural multiplicity occurrence bounds transport to the exact uniform cover. -/
theorem boundedOccurrence_ofMultiplicity
    {Var : Type u} [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) (m : I.Constraint → ℕ) (hpos : ∃ c, 0 < m c)
    (hweight : I.weight = PCP.multiplicityDist m hpos) {Δ : ℕ}
    (hΔ : ∀ x : Var, multiplicityOccurrenceCount I m x ≤ Δ) :
    WeightedOccurrenceBound
      ((PCP.WeightedMax3Lin.UniformConstraintCover.ofMultiplicity I m hpos hweight).toUniform)
      Δ := by
  intro x
  change
    (Finset.univ.filter fun s : (Sigma fun c : I.Constraint => Fin (m c)) =>
      (I.lit₁ s.1).var = x ∨ (I.lit₂ s.1).var = x ∨ (I.lit₃ s.1).var = x).card ≤ Δ
  rw [PCP.card_sigmaFin_filter_fst (m := m)
    (P := fun c : I.Constraint =>
      (I.lit₁ c).var = x ∨ (I.lit₂ c).var = x ∨ (I.lit₃ c).var = x)]
  exact hΔ x

/--
The remaining exact-uniformization data needed to turn a weighted source MAX-3LIN PCP theorem into
the uniform bounded-occurrence certificate consumed by the constant-regime pipeline.
-/
structure SourceWeightedMax3LINUniformizationCertificate
    (W : PCP.Hastad.SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes) where
  varDecEq :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      DecidableEq (W.reduce η hη φ).Var
  cover :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      PCP.WeightedMax3Lin.UniformConstraintCover.{u, v} (W.reduce η hη φ).I
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      @WeightedOccurrenceBound
        (W.reduce η hη φ).Var
        (W.reduce η hη φ).varFintype
        (varDecEq η hη φ)
      ((cover η hη φ).toUniform)
      (occurrenceBound η hη)

/--
Denominator-clearing data for a weighted source MAX-3LIN PCP theorem.

For each weighted output, the certificate gives natural multiplicities whose normalized
distribution is the constraint weight, plus a source-uniform copied-occurrence bound.
-/
structure SourceWeightedMax3LINMultiplicityUniformizationCertificate
    (W : PCP.Hastad.SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes) where
  varDecEq :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      DecidableEq (W.reduce η hη φ).Var
  multiplicity :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (W.reduce η hη φ).I.Constraint → ℕ
  multiplicity_pos :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ∃ c, 0 < multiplicity η hη φ c
  weight_eq :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (W.reduce η hη φ).I.weight =
        PCP.multiplicityDist (multiplicity η hη φ) (multiplicity_pos η hη φ)
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      letI : DecidableEq (W.reduce η hη φ).Var := varDecEq η hη φ
      ∀ x : (W.reduce η hη φ).Var,
        multiplicityOccurrenceCount
          (W.reduce η hη φ).I
          (multiplicity η hη φ)
          x ≤ occurrenceBound η hη

namespace SourceWeightedMax3LINUniformizationCertificate

variable {W : PCP.Hastad.SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes}

/--
Apply exact uniform covers to a weighted source MAX-3LIN PCP theorem, producing the existing
uniform bounded-occurrence PCP certificate.
-/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (U : SourceWeightedMax3LINUniformizationCertificate.{u, u, w} W) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes where
  reduce := fun η hη φ =>
    let M := W.reduce η hη φ
    letI : DecidableEq M.Var := U.varDecEq η hη φ
    uniformInstanceOfCover M (U.cover η hη φ)
  occurrenceBound := U.occurrenceBound
  completenessValue := by
    intro η hη φ hyes
    change 1 - η ≤ ((U.cover η hη φ).toUniform).bitValue
    rw [(U.cover η hη φ).toUniform_bitValue_eq]
    exact W.completenessValue η hη φ hyes
  soundnessValue := by
    intro η hη φ hno
    change ((U.cover η hη φ).toUniform).bitValue ≤ 1 / 2 + η
    rw [(U.cover η hη φ).toUniform_bitValue_eq]
    exact W.soundnessValue η hη φ hno
  boundedOccurrence := by
    intro η hη φ
    change @WeightedOccurrenceBound
      (W.reduce η hη φ).Var
      (W.reduce η hη φ).varFintype
      (U.varDecEq η hη φ)
      ((U.cover η hη φ).toUniform)
      (U.occurrenceBound η hη)
    exact U.boundedOccurrence η hη φ

end SourceWeightedMax3LINUniformizationCertificate

/--
Exact uniform-cover data for a weighted source MAX-3LIN PCP theorem.

Unlike `SourceWeightedMax3LINUniformizationCertificate`, this only records value-preserving
uniform covers.  It does not assert a bounded occurrence theorem.
-/
structure SourceWeightedMax3LINUniformCoverCertificate
    (W : PCP.Hastad.SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes) where
  cover :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      PCP.WeightedMax3Lin.UniformConstraintCover.{u, v} (W.reduce η hη φ).I

namespace SourceWeightedMax3LINUniformCoverCertificate

variable {W : PCP.Hastad.SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes}

/-- Apply exact uniform covers to a weighted source theorem, preserving the source value gap. -/
def toSourceUniformMax3LINPCPTheorem
    (U : SourceWeightedMax3LINUniformCoverCertificate.{u, v, w} W) :
    PCP.Hastad.SourceUniformMax3LINPCPTheorem.{u, v, w} Source IsYes where
  reduce := fun η hη φ =>
    uniformBundleOfCover (W.reduce η hη φ) (U.cover η hη φ)
  completenessValue := by
    intro η hη φ hyes
    dsimp [PCP.Hastad.UniformMax3LinBundle.bitValue, uniformBundleOfCover]
    rw [(U.cover η hη φ).toUniform_bitValue_eq]
    exact W.completenessValue η hη φ hyes
  soundnessValue := by
    intro η hη φ hno
    dsimp [PCP.Hastad.UniformMax3LinBundle.bitValue, uniformBundleOfCover]
    rw [(U.cover η hη φ).toUniform_bitValue_eq]
    exact W.soundnessValue η hη φ hno

end SourceWeightedMax3LINUniformCoverCertificate

/--
Denominator-clearing data for exact source-level uniformization, without an occurrence bound.
-/
structure SourceWeightedMax3LINMultiplicityCoverCertificate
    (W : PCP.Hastad.SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes) where
  multiplicity :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (W.reduce η hη φ).I.Constraint → ℕ
  multiplicity_pos :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ∃ c, 0 < multiplicity η hη φ c
  weight_eq :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (W.reduce η hη φ).I.weight =
        PCP.multiplicityDist (multiplicity η hη φ) (multiplicity_pos η hη φ)

namespace SourceWeightedMax3LINMultiplicityCoverCertificate

variable {W : PCP.Hastad.SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes}

/-- Turn natural multiplicity data into exact uniform-cover data. -/
def toUniformCoverCertificate
    (D : SourceWeightedMax3LINMultiplicityCoverCertificate.{u, w} W) :
    SourceWeightedMax3LINUniformCoverCertificate.{u, u, w} W where
  cover := fun η hη φ =>
    PCP.WeightedMax3Lin.UniformConstraintCover.ofMultiplicity
      (W.reduce η hη φ).I
      (D.multiplicity η hη φ)
      (D.multiplicity_pos η hη φ)
      (D.weight_eq η hη φ)

/-- Apply denominator-clearing multiplicities to obtain a source-level exact-uniform PCP theorem. -/
def toSourceUniformMax3LINPCPTheorem
    (D : SourceWeightedMax3LINMultiplicityCoverCertificate.{u, w} W) :
    PCP.Hastad.SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  D.toUniformCoverCertificate.toSourceUniformMax3LINPCPTheorem

end SourceWeightedMax3LINMultiplicityCoverCertificate

namespace SourceWeightedMax3LINMultiplicityUniformizationCertificate

variable {W : PCP.Hastad.SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes}

/-- Forget the occurrence part of a multiplicity-uniformization certificate. -/
def toMultiplicityCoverCertificate
    (D : SourceWeightedMax3LINMultiplicityUniformizationCertificate.{u, w} W) :
    SourceWeightedMax3LINMultiplicityCoverCertificate.{u, w} W where
  multiplicity := D.multiplicity
  multiplicity_pos := D.multiplicity_pos
  weight_eq := D.weight_eq

/-- The exact-uniform source theorem underlying the bounded-occurrence uniformization. -/
def toSourceUniformMax3LINPCPTheorem
    (D : SourceWeightedMax3LINMultiplicityUniformizationCertificate.{u, w} W) :
    PCP.Hastad.SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  D.toMultiplicityCoverCertificate.toSourceUniformMax3LINPCPTheorem

/-- Turn natural multiplicity data into exact uniform-cover data. -/
def toUniformizationCertificate
    (D : SourceWeightedMax3LINMultiplicityUniformizationCertificate.{u, w} W) :
    SourceWeightedMax3LINUniformizationCertificate.{u, u, w} W where
  varDecEq := D.varDecEq
  cover := fun η hη φ =>
    PCP.WeightedMax3Lin.UniformConstraintCover.ofMultiplicity
      (W.reduce η hη φ).I
      (D.multiplicity η hη φ)
      (D.multiplicity_pos η hη φ)
      (D.weight_eq η hη φ)
  occurrenceBound := D.occurrenceBound
  boundedOccurrence := by
    intro η hη φ
    let : DecidableEq (W.reduce η hη φ).Var := D.varDecEq η hη φ
    exact boundedOccurrence_ofMultiplicity
      (W.reduce η hη φ).I
      (D.multiplicity η hη φ)
      (D.multiplicity_pos η hη φ)
      (D.weight_eq η hη φ)
      (D.boundedMultiplicityOccurrence η hη φ)

/--
Apply denominator-clearing multiplicities directly to obtain the existing uniform
bounded-occurrence source certificate.
-/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceWeightedMax3LINMultiplicityUniformizationCertificate.{u, w} W) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toUniformizationCertificate.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceWeightedMax3LINMultiplicityUniformizationCertificate

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
