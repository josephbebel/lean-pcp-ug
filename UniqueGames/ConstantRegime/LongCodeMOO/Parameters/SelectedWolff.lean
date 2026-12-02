import UniqueGames.ConstantRegime.LongCodeMOO.Soundness.HonestSelectedWolff
import UniqueGames.LongCodeMOO.Parameters

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Parameters.SelectedWolff

Parameter selection for the selected-`lam` fixed-`γ = mooPaperWolffGamma q` explicit-`zeta`
Route B surface.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem exists_qaryInnerVerifierParameters_and_soundness_of_explicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hexpl :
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
  apply exists_qaryInnerVerifierParameters_and_soundness_of_smoothedClipFamily
    (R := R) (D := D) G hε hδ labU labV hval
  intro q _ ρ hq hρ0 hρ1
  exact
    smoothedInvarianceClipWitnessQary_of_explicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_two_le
      (q := q) ρ hq ⟨hρ0, hρ1⟩ (hexpl ρ hq hρ0 hρ1) hζc3

end

end UniqueGames.ConstantRegime
