import UniqueGames.ConstantRegime.LongCodeMOO.Parameters.QLinkedWolff
import UniqueGames.ConstantRegime.Coordinates.RouteB.QLinkedWolffWitness

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.QLinkedWolffVerifier

Downstream verifier packaging for the fixed-`γ = mooPaperWolffGamma q` concrete explicit-`zeta`
Route B surface in the `q`-linked small-`lam` regime.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamAtWolffGamma_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hcanon : MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma q ρ)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_explicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma_of_two_le
      (q := q) ρ hq hρ hcanon hζc3

theorem smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamAtWolffGamma_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage
        (q := q) ρ ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ hpack hζc3)
      hζc3

theorem exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamAtWolffGamma
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hcanon :
      ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
        2 ≤ q → 0 < ρ → ρ < 1 →
          MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma q ρ) :
    ∃ q : ℕ+, ∃ ρ τ : ℝ, ∃ L : ℕ,
      2 ≤ (q : ℕ) ∧
      0 < ρ ∧ ρ < 1 ∧
      0 < τ ∧
      1 - ε <
        longCodeVerifierAcceptance (q := (q : ℕ)) G ρ
          (longCodeHonestFamily (q := (q : ℕ)) G labV) ∧
      (∀ h : LongCodePartitionFamily (q : ℕ) R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue (q : ℕ),
          longCodeLowDegreeInfluence (q := (q : ℕ)) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue (q : ℕ),
          longCodeInner (q := (q : ℕ)) (R := R) (h a)
            (longCodeNoise (q := (q : ℕ)) (R := R) ρ (h a))
          ≤ δ) := by
  exact
    exists_qaryInnerVerifierParameters_and_soundness_of_explicitZetaCanonicalFamilyConcreteQLinkedLamAtWolffGamma
      (R := R) (D := D) G hε hδ labU labV hval hζc3 hcanon

theorem exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hpack :
      ∀ {q : ℕ} [NeZero q],
        MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage q) :
    ∃ q : ℕ+, ∃ ρ τ : ℝ, ∃ L : ℕ,
      2 ≤ (q : ℕ) ∧
      0 < ρ ∧ ρ < 1 ∧
      0 < τ ∧
      1 - ε <
        longCodeVerifierAcceptance (q := (q : ℕ)) G ρ
          (longCodeHonestFamily (q := (q : ℕ)) G labV) ∧
      (∀ h : LongCodePartitionFamily (q : ℕ) R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue (q : ℕ),
          longCodeLowDegreeInfluence (q := (q : ℕ)) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue (q : ℕ),
          longCodeInner (q := (q : ℕ)) (R := R) (h a)
            (longCodeNoise (q := (q : ℕ)) (R := R) ρ (h a))
          ≤ δ) := by
  apply
    exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamAtWolffGamma
      (R := R) (D := D) G hε hδ labU labV hval hζc3
  intro q _ ρ hq hρ0 hρ1
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage
      (q := q) ρ ⟨le_of_lt hρ0, le_of_lt hρ1⟩ hpack hζc3

end

end UniqueGames.ConstantRegime
