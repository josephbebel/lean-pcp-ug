import UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffVerifier
import UniqueGames.ConstantRegime.ShortCodeUG.GapSmoothedClip

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.GapSelectedWolff

Finite shortcode Unique-Games packaging for the selected-`lam`, Wolff-`γ` inner verifier.

The analytic verifier stack chooses real `ρ`, while the denominator-cleared finite shortcode
`Games.Unique.UG` package is rational in `ρ`. This file uses the rational parameter-selection bridge and
the existing acceptance/value identity to package the selected-`lam` verifier as an actual finite
Unique-Games gap instance.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Finite shortcode Unique-Games gap theorem for the selected-`lam`, Wolff-`γ` package family.

The output `ν` is the explicit outer-value threshold supplied by the long-code list-decoding
contrapositive at the selected finite parameters. -/
theorem exists_shortCodeUG_gap_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackageFamily
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U] [DecidableEq G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin (n + 1)) (labV : G.V → Fin (n + 1))
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hpack :
      ∀ {q : ℕ} [NeZero q],
        2 ≤ q →
          MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage q) :
    ∃ q : ℕ+, ∃ ρ : ℚ, ∃ ν : ℝ,
      ∃ Lgood : LongCodeShortCodeLabelFamily (q := (q : ℕ)) (n := n) G,
        2 ≤ (q : ℕ) ∧
        0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1 ∧
        0 < ν ∧
        1 - ε <
          (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val
            (longCodeShortCodeVertexLabeling (q := (q : ℕ)) (n := n) G Lgood) ∧
        (∀ Lsc : LongCodeShortCodeLabelFamily (q := (q : ℕ)) (n := n) G,
          (∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
            longCodeOuterValue G lambdaU lambdaV < ν) →
          (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val
            (longCodeShortCodeVertexLabeling (q := (q : ℕ)) (n := n) G Lsc) ≤ δ) := by
  classical
  rcases exists_shortCodeUG_gap_of_smoothedInvarianceClipWitnessFamily
      (G := G) hε hδ labU labV hval
      (fun {q} _ ρ hq hρ0 hρ1 =>
        smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage_of_two_le
          (q := q) ρ hq ⟨hρ0, hρ1⟩ (hpack hq) hζc3) with
    ⟨q, ρ, ν, Lgood, hq, hρ0, hρ1, hν_pos, hcomplete, hsound_vertex⟩
  refine ⟨q, ρ, ν, Lgood, hq, hρ0, hρ1, hν_pos, hcomplete, ?_⟩
  intro Lsc houter
  exact hsound_vertex
    (longCodeShortCodeVertexLabeling (q := (q : ℕ)) (n := n) G Lsc) houter

end

end UniqueGames.ConstantRegime
