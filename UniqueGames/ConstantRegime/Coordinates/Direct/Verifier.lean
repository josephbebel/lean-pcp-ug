import UniqueGames.LongCodeMOO.Soundness.Honest
import UniqueGames.LongCodeMOO.Parameters
import UniqueGames.ConstantRegime.Coordinates.Direct.Witness

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.Verifier

Verifier consequences of the direct concrete paper-coordinate bounds.

This file gives two conditional routes to the verifier conclusions:

* the exact-canonical package from
  `UniqueGames.ConstantRegime.Coordinates.Direct.Witness`;
* the explicit-`zeta` canonical witness family consumed by smoothed clipping.

Both routes retain the stated third-derivative and parameter hypotheses.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryExplicitZetaCanonicalWitnessFamily_of_concreteDirectPackage
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteDirectPackage q) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases mooUniformQaryExactCanonicalUpgrade_of_concreteDirectPackage
      (q := q) ρ hρ hpack γ d τ hγ0 hγ1 hτ0 hτ1
      (R := R) h hh0 hh1 hmean hinf with
    ⟨W, hW, hcan⟩
  refine ⟨W, ?_, hcan⟩
  intro lam hlam M hM
  exact hW (mooExplicitZetaWitness lam) M hM

theorem smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaCanonicalFamily_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hcanon : MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_explicitZetaCanonicalWitnessFamily_of_two_le
      (q := q) ρ hq hρ hcanon hζc3

theorem smoothedInvarianceClipWitnessQary_of_concreteDirectPackage_of_explicitZeta_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteDirectPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaCanonicalFamily_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryExplicitZetaCanonicalWitnessFamily_of_concreteDirectPackage
        (q := q) ρ ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ hpack)
      hζc3

theorem exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaCanonicalFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hcanon :
      ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
        2 ≤ q → 0 < ρ → ρ < 1 →
          MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ) :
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
    exists_qaryInnerVerifierParameters_and_soundness_of_explicitZetaCanonicalFamily
      (R := R) (D := D) G hε hδ labU labV hval hζc3 hcanon

theorem exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectPackageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hpack :
      ∀ {q : ℕ} [NeZero q], MooUniformQaryPaperCoordinateConcreteDirectPackage q) :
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
    exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaCanonicalFamily
      (R := R) (D := D) G hε hδ labU labV hval hζc3
  intro q _ ρ hq hρ0 hρ1
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamily_of_concreteDirectPackage
      (q := q) ρ ⟨le_of_lt hρ0, le_of_lt hρ1⟩ hpack

end

end UniqueGames.ConstantRegime
