import UniqueGames.LongCodeMOO.Soundness.Honest
import UniqueGames.LongCodeMOO.Parameters
import UniqueGames.ConstantRegime.Coordinates.Concrete.ExplicitWitness

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.Verifier

Conditional verifier consequences of the concrete paper-coordinate averaged package.

Given the concrete averaged package and the explicit-`zeta` third-derivative bound, this file
derives a smoothed-clipping witness for `q ≥ 2` and `0 < ρ < 1`.  A family of averaged packages
also supplies the corresponding long-code inner-verifier parameter and soundness theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem smoothedInvarianceClipWitnessQary_of_concreteAveragedPackage_of_explicitZeta_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteAveragedPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_exactCanonicalUpgrade_of_explicitZeta_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryExactCanonicalUpgrade_of_concreteAveragedPackage
        (q := q) ρ ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ hpack)
      hζc3

theorem exists_qaryInnerVerifierParameters_and_soundness_of_concreteAveragedPackageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hpack :
      ∀ {q : ℕ} [NeZero q], MooUniformQaryPaperCoordinateConcreteAveragedPackage q) :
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
  apply exists_qaryInnerVerifierParameters_and_soundness_of_exactCanonicalFamily
    (R := R) (D := D) G hε hδ labU labV hval hζc3
  intro q _ ρ hq hρ0 hρ1
  exact mooUniformQaryExactCanonicalUpgrade_of_concreteAveragedPackage
    (q := q) ρ ⟨le_of_lt hρ0, le_of_lt hρ1⟩ hpack

end

end UniqueGames.ConstantRegime
