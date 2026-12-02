import UniqueGames.ConstantRegime.Reductions.BoundedOccurrence

/-!
# Source-level bounded-occurrence MAX-3LIN PCP certificates

This file gives the external PCP theorem the shape needed by the constant-regime pipeline.

The previous bridge consumes assignment-level completeness and soundness for a uniform weighted
MAX-3LIN reduction.  A PCP theorem is more naturally stated as a value gap.  The certificate below
therefore asks for a source-level reduction to uniform weighted bounded-occurrence MAX-3LIN
instances, with `bitValue` completeness/soundness, and derives the existing
`BoundedOccurrenceMax3LINHardness` interface.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PCPMax3LIN

universe u w

variable {Var : Type u}

/-- A finite Boolean MAX-3LIN instance has an assignment attaining `bitValue`. -/
theorem exists_bitSatProb_eq_bitValue [Fintype Var] (I : PCP.WeightedMax3Lin Var) :
    ∃ τ : Var → Bool, I.bitSatProb τ = I.bitValue := by
  classical
  unfold PCP.WeightedMax3Lin.bitValue
  let S : Finset ℝ := ((Finset.univ : Finset (Var → Bool)).image I.bitSatProb)
  have hS : S.Nonempty := by
    dsimp [S]
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  rcases Finset.mem_image.mp hmem with ⟨τ, _hτ, hτ⟩
  exact ⟨τ, by simpa [S] using hτ⟩

/-- A lower bound on `bitValue` gives a concrete assignment with that lower bound. -/
theorem exists_bitSatProb_ge_of_bitValue_ge [Fintype Var]
    (I : PCP.WeightedMax3Lin Var) {s : ℝ} (h : s ≤ I.bitValue) :
    ∃ τ : Var → Bool, s ≤ I.bitSatProb τ := by
  rcases exists_bitSatProb_eq_bitValue I with ⟨τ, hτ⟩
  exact ⟨τ, by rwa [hτ]⟩

/-- An upper bound on `bitValue` bounds every Boolean assignment. -/
theorem bitSatProb_le_of_bitValue_le [Fintype Var]
    (I : PCP.WeightedMax3Lin Var) {s : ℝ} (h : I.bitValue ≤ s)
    (τ : Var → Bool) :
    I.bitSatProb τ ≤ s :=
  (I.bitSatProb_le_bitValue τ).trans h

/--
Source-level uniform bounded-occurrence MAX-3LIN PCP certificate.

For every positive gap target `η`, the certificate supplies a uniform weighted MAX-3LIN
instance whose optimum has
the desired `1 - η` versus `1/2 + η` gap and whose occurrence bound is independent of the
source instance. The conversion lemmas below derive assignment-level gap statements from
these value and occurrence fields.
-/
structure SourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (η : ℝ) → 0 < η → Source → UniformWeightedMax3LINInstance.{u}
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  completenessValue :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      IsYes φ →
        1 - η ≤ (reduce η hη φ).I.bitValue
  soundnessValue :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ¬ IsYes φ →
        (reduce η hη φ).I.bitValue ≤ 1 / 2 + η
  boundedOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      WeightedOccurrenceBound (reduce η hη φ).I (occurrenceBound η hη)

namespace SourceUniformBoundedOccurrenceMax3LINPCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/-- Convert the value-gap PCP certificate to the assignment-level uniform weighted interface. -/
def toUniformWeightedBoundedOccurrenceMax3LINHardness
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes) :
    UniformWeightedBoundedOccurrenceMax3LINHardness.{u, w} Source IsYes where
  reduce := H.reduce
  occurrenceBound := H.occurrenceBound
  completeness := by
    intro η hη φ hyes
    exact exists_bitSatProb_ge_of_bitValue_ge
      (H.reduce η hη φ).I (H.completenessValue η hη φ hyes)
  soundness := by
    intro η hη φ hno τ
    exact bitSatProb_le_of_bitValue_le
      (H.reduce η hη φ).I (H.soundnessValue η hη φ hno) τ
  boundedOccurrence := H.boundedOccurrence

/-- Instantiate the constant-regime bounded-occurrence MAX-3LIN hardness interface. -/
def toBoundedOccurrenceMax3LINHardness
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes) :
    BoundedOccurrenceMax3LINHardness.{u, u, w} Source IsYes :=
  H.toUniformWeightedBoundedOccurrenceMax3LINHardness.toBoundedOccurrenceMax3LINHardness

end SourceUniformBoundedOccurrenceMax3LINPCPCertificate

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
