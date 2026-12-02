import UniqueGames.LongCodeMOO.Parameters
import UniqueGames.ConstantRegime.LongCode.Soundness.NoteTheorems
import UniqueGames.ConstantRegime.ShortCodeUG.Value

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.GapSmoothedClip

Finite shortcode Unique-Games packaging from the smoothed-clipping witness interface.

This is the package-independent finite theorem: any family of witnesses
`SmoothedInvarianceClipWitnessQary q ρ` gives a rational-`ρ` shortcode `Games.Unique.UG` gap instance.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

/-- The shortcode labeling induced by the honest dictator proof. -/
def longCodeHonestShortCodeLabelFamily
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)]
    (G : LongCodeOuter (n + 1) D)
    (labV : G.V → Fin (n + 1)) :
    LongCodeShortCodeLabelFamily (q := q) (n := n) G :=
  longCodeQuotientLabelFamilyToShortCodeLabelFamily (q := q) (n := n) G
    (longCodeFoldedProofFamilyToQuotientLabelFamily (q := q) (R := n + 1) G
      (longCodeHonestFamily (q := q) G labV)
      (fun v => longCodeDictator_folded (q := q) (R := n + 1) (labV v)))

/-- Finite shortcode Unique-Games gap theorem from a smoothed-clipping witness family.

The soundness conclusion quantifies over arbitrary native `Games.Unique.UG` vertex labelings. -/
theorem exists_shortCodeUG_gap_of_smoothedInvarianceClipWitnessFamily
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U] [DecidableEq G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin (n + 1)) (labV : G.V → Fin (n + 1))
    (hval : longCodeOuterValue G labU labV = 1)
    (hclip :
      ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
        2 ≤ q → 0 < ρ → ρ < 1 → SmoothedInvarianceClipWitnessQary q ρ) :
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
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  rcases exists_rational_qaryInnerVerifierParameters hε hδ with
    ⟨q, ρ, hq, hρ0, hρ1, hcomp, hbase⟩
  have : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  let ρr : ℝ := (ρ : ℝ)
  let B : ℝ := ((q : ℕ) : ℝ) * borelGamma ρr (1 / (q : ℕ))
  let δloc : ℝ := δ / 4
  have hδloc_pos : 0 < δloc := by
    dsimp [δloc]
    positivity
  have hclip' : SmoothedInvarianceClipWitnessQary (q : ℕ) ρr :=
    hclip ρr hq hρ0 hρ1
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
  let Lgood : LongCodeShortCodeLabelFamily (q := (q : ℕ)) (n := n) G :=
    longCodeHonestShortCodeLabelFamily (q := (q : ℕ)) (n := n) G labV
  have hρ_rat_unit : (0 : ℚ) ≤ ρ ∧ ρ ≤ 1 := by
    constructor
    · exact_mod_cast (le_of_lt hρ0)
    · exact_mod_cast (le_of_lt hρ1)
  have hcomplete_acc :
      1 - ε <
        longCodeVerifierAcceptance (q := (q : ℕ)) G ρr
          (longCodeHonestFamily (q := (q : ℕ)) G labV) := by
    exact
      longCodeVerifierAcceptance_honest_gt_one_sub_epsilon_of_outerValue_eq_one
        (q := (q : ℕ)) (R := n + 1) (D := D) G ρr ε labU labV
        (le_of_lt hρ0) (by simpa [ρr] using hcomp) hval
  have hcomplete_val :
      1 - ε <
        (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val
          (longCodeShortCodeVertexLabeling (q := (q : ℕ)) (n := n) G Lgood) := by
    have hfold :
        ∀ v, LongCodeFolded (q := (q : ℕ)) (R := n + 1)
          (longCodeHonestFamily (q := (q : ℕ)) G labV v) := by
      intro v
      exact longCodeDictator_folded (q := (q : ℕ)) (R := n + 1) (labV v)
    have hbridge :=
      longCodeVerifierAcceptance_eq_shortCodeUG_val_of_folded
        (q := (q : ℕ)) (n := n) (D := D) G hρ_rat_unit
        (longCodeHonestFamily (q := (q : ℕ)) G labV) hfold
    calc
      1 - ε <
          longCodeVerifierAcceptance (q := (q : ℕ)) G ρr
            (longCodeHonestFamily (q := (q : ℕ)) G labV) := hcomplete_acc
      _ =
          (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val
            (longCodeShortCodeVertexLabeling (q := (q : ℕ)) (n := n) G Lgood) := by
            simpa [Lgood, longCodeHonestShortCodeLabelFamily, ρr] using hbridge
  have hsound :
      ∀ ℓ : LongCodeShortCodeVertex (q := (q : ℕ)) (n := n) G → LongCodeValue (q : ℕ),
        (∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
          longCodeOuterValue G lambdaU lambdaV < ν) →
        (longCodeShortCodeUG (q := (q : ℕ)) (n := n) G ρ).val ℓ ≤ δ := by
    intro ℓ houter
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
  exact ⟨q, ρ, ν, Lgood, hq, hρ0, hρ1, hν_pos, hcomplete_val, hsound⟩

end

end UniqueGames.ConstantRegime
