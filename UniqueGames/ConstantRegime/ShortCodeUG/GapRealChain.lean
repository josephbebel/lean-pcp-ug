import UniqueGames.ConstantRegime.RealChain.Endpoint.ZetaWitness
import UniqueGames.ConstantRegime.ShortCodeUG.GapSmoothedClip

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.GapRealChain

Finite shortcode Unique-Games packaging for the corrected real-chain Wolff route.

This is the package-free inner-verifier theorem: the finite gap theorem consumes the
real-chain smoothed-clipping witness directly, rather than assuming any selected-coordinate
weighted-corrected-mass package.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

/-- Soundness-only finite shortcode theorem from the corrected real-chain Wolff inner verifier.

This is the NO-case half of `exists_shortCodeUG_gap_of_realChainWolff`; unlike the full gap theorem
it does not require a complete outer labeling. -/
theorem exists_shortCodeUG_soundness_of_realChainWolff
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U] [DecidableEq G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ q : ℕ+, ∃ ρ : ℚ, ∃ ν : ℝ,
      2 ≤ (q : ℕ) ∧
      0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1 ∧
      0 < ν ∧
      ((∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
          longCodeOuterValue G lambdaU lambdaV < ν) →
        ∀ ℓ : LongCodeShortCodeVertex (q := (q : ℕ)) (n := n) G → LongCodeValue (q : ℕ),
          (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val ℓ ≤ δ) := by
  classical
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  rcases exists_rational_qaryInnerVerifierParameters hε hδ with
    ⟨q, ρ, hq, hρ0, hρ1, _hcomp, hbase⟩
  have : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  let ρr : ℝ := (ρ : ℝ)
  let B : ℝ := ((q : ℕ) : ℝ) * borelGamma ρr (1 / (q : ℕ))
  let δloc : ℝ := δ / 4
  have hδloc_pos : 0 < δloc := by
    dsimp [δloc]
    positivity
  have hclip' : SmoothedInvarianceClipWitnessQary (q : ℕ) ρr :=
    smoothedInvarianceClipWitnessQary_of_realChainWolff
      (q := (q : ℕ)) ρr hq hρ0 hρ1
  rcases foldedLongCodeLocalSoundness_of_smoothedInvarianceClip
      (q := (q : ℕ)) (R := n + 1) ρr ⟨hρ0, hρ1⟩ hclip' δloc hδloc_pos with
    ⟨τ, Ldeg, hτ, hlocal⟩
  let M0 : ℕ := Nat.ceil (((2 : ℝ) * Ldeg * (1 - 1 / (q : ℕ))) / τ) + 1
  let ν : ℝ := (δloc / (1 - B)) * (τ / 2) / (M0 : ℝ)
  have hB_lt_one : B < 1 := by
    dsimp [B, ρr]
    exact Gaussian.q_mul_borelGamma_one_div_q_lt_one (q : ℕ) hq ⟨hρ0, hρ1⟩
  have hν_pos : 0 < ν := by
    dsimp [ν, δloc]
    have hden : 0 < 1 - B := by
      linarith
    positivity
  have hρ_rat_unit : (0 : ℚ) ≤ ρ ∧ ρ ≤ 1 := by
    constructor
    · exact_mod_cast (le_of_lt hρ0)
    · exact_mod_cast (le_of_lt hρ1)
  refine ⟨q, ρ, ν, hq, hρ0, hρ1, hν_pos, ?_⟩
  intro houter ℓ
  let Lsc : LongCodeShortCodeLabelFamily (q := (q : ℕ)) (n := n) G :=
    longCodeShortCodeLabelFamilyOfVertexLabeling (q := (q : ℕ)) (n := n) G ℓ
  let F : LongCodeProofFamily (q := (q : ℕ)) G :=
    longCodeShortCodeLabelFamilyToProofFamily (q := (q : ℕ)) (n := n) G Lsc
  have hF :
      ∀ v, LongCodeFolded (q := (q : ℕ)) (R := n + 1) (F v) := by
    intro v
    exact longCodeShortCodeLabelFamilyToProofFamily_folded
      (q := (q : ℕ)) (n := n) G Lsc v
  have houter' :
      ∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
        longCodeOuterValue G lambdaU lambdaV
          <
        (δloc / (1 - B)) * (τ / 2) /
          ((((Nat.ceil (((2 : ℝ) * Ldeg * (1 - 1 / (q : ℕ))) / τ)) + 1 : ℕ) : ℝ)) := by
    intro lambdaU lambdaV
    simpa [ν, M0] using houter lambdaU lambdaV
  have hM0_pos : 0 < M0 := by
    dsimp [M0]
    positivity
  have hMbound :
      ((2 : ℝ) * Ldeg * (1 - 1 / (q : ℕ))) / τ ≤ (M0 : ℝ) := by
    dsimp [M0]
    let x : ℝ := ((2 : ℝ) * Ldeg * (1 - 1 / (q : ℕ))) / τ
    have hceil : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have hsucc : (Nat.ceil x : ℝ) < (((Nat.ceil x) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil x)
    nlinarith [hceil, hsucc]
  have hacc_le_base :
      longCodeVerifierAcceptance (q := (q : ℕ)) G ρr F ≤ B + 2 * δloc := by
    exact
      longCodeVerifierAcceptance_le_of_foldedLocalSoundness_outerValue_lt
        (q := (q : ℕ)) (R := n + 1) (D := D) (M := M0)
        G ρr B δloc τ Ldeg F hF hlocal
        ⟨le_of_lt hρ0, le_of_lt hρ1⟩ hB_lt_one
        (le_of_lt hδloc_pos) hτ hM0_pos hMbound houter'
  have hacc_le_delta :
      longCodeVerifierAcceptance (q := (q : ℕ)) G ρr F ≤ δ := by
    have hupper : B + 2 * δloc < δ := by
      dsimp [B, δloc, ρr]
      linarith [hbase]
    exact le_trans hacc_le_base (le_of_lt hupper)
  have hgame :=
    longCodeVerifierAcceptance_eq_shortCodeGameValue
      (q := (q : ℕ)) (n := n) G ρr Lsc
  have hug :=
    longCodeShortCodeUG_val_eq_shortCodeGameValue
      (q := (q : ℕ)) (n := n) (D := D) G hρ_rat_unit Lsc
  calc
    (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val ℓ
      =
        (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val
          (longCodeShortCodeVertexLabeling (q := (q : ℕ)) (n := n) G Lsc) := by
          simp [Lsc]
    _ = longCodeShortCodeGameValue (q := (q : ℕ)) (n := n) G ρr Lsc := by
          simpa [ρr] using hug
    _ = longCodeVerifierAcceptance (q := (q : ℕ)) G ρr F := by
          simpa [F] using hgame.symm
    _ ≤ δ := hacc_le_delta

/-- Finite shortcode Unique-Games gap theorem from the corrected real-chain Wolff inner verifier.

The output `ν` is the explicit outer-value threshold supplied by the long-code list-decoding
contrapositive at the selected finite parameters. The soundness conclusion quantifies over
arbitrary native `Games.Unique.UG` vertex labelings. -/
theorem exists_shortCodeUG_gap_of_realChainWolff
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U] [DecidableEq G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin (n + 1)) (labV : G.V → Fin (n + 1))
    (hval : longCodeOuterValue G labU labV = 1) :
    ∃ q : ℕ+, ∃ ρ : ℚ, ∃ ν : ℝ,
      ∃ Lgood : LongCodeShortCodeLabelFamily (q := (q : ℕ)) (n := n) G,
        2 ≤ (q : ℕ) ∧
        0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1 ∧
        0 < ν ∧
        1 - ε <
          (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val
            (longCodeShortCodeVertexLabeling (q := (q : ℕ)) (n := n) G Lgood) ∧
        (∀ ℓ : LongCodeShortCodeVertex (q := (q : ℕ)) (n := n) G → LongCodeValue (q : ℕ),
          (∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
            longCodeOuterValue G lambdaU lambdaV < ν) →
          (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val ℓ ≤ δ) := by
  classical
  exact
    exists_shortCodeUG_gap_of_smoothedInvarianceClipWitnessFamily
      (G := G) hε hδ labU labV hval
      (fun {q} _ ρ hq hρ0 hρ1 =>
        smoothedInvarianceClipWitnessQary_of_realChainWolff (q := q) ρ hq hρ0 hρ1)

end

end UniqueGames.ConstantRegime
