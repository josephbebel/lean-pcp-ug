import UniqueGames.ConstantRegime.LongCodeMOO.Parameters.SelectedWolff
import UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffWitness
import UniqueGames.ConstantRegime.Coordinates.RouteB.QLinkedWolffWitness

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffVerifier

Downstream verifier packaging for the selected-`lam` fixed-`γ = mooPaperWolffGamma q` concrete
explicit-`zeta` Route B surface.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hcanon : MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma q ρ)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_explicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_two_le
      (q := q) ρ hq hρ hcanon hζc3

theorem smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage_of_two_le_via_selectedLam
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage
        (q := q) ρ hq hρ hpack hζc3)
      hζc3

theorem smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpack :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage
        (q := q) ρ hρ hpack hζc3)
      hζc3

theorem exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hcanon :
      ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
        2 ≤ q → 0 < ρ → ρ < 1 →
          MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma q ρ) :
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
    exists_qaryInnerVerifierParameters_and_soundness_of_explicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma
      (R := R) (D := D) G hε hδ labU labV hval hζc3 hcanon

theorem exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackageFamily_via_selectedLam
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
    exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma
      (R := R) (D := D) G hε hδ labU labV hval hζc3
  intro q _ ρ hq hρ0 hρ1
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage
      (q := q) ρ hq ⟨hρ0, hρ1⟩ hpack hζc3

theorem exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hpack :
      ∀ {q : ℕ} [NeZero q],
        2 ≤ q →
          MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage q) :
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
    exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma
      (R := R) (D := D) G hε hδ labU labV hval hζc3
  intro q _ ρ hq hρ0 hρ1
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage
      (q := q) ρ ⟨hρ0, hρ1⟩ (hpack hq) hζc3

end

end UniqueGames.ConstantRegime
