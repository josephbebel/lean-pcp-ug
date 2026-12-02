import UniqueGames.ConstantRegime.ShortCodeUG.Composition.FixedParameterSize

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.UniformParameters

Uniform inner-parameter selection for the outer-composed real-chain shortcode UG construction.

The earlier outer-composition interfaces pick the finite inner parameters inside each produced
output.  This file factors those choices into `LongCodeRealChainUGInnerParameters ε δ`, chosen once
from the target completeness/soundness gap.  The outer-value threshold `ν` remains instance-local,
as it comes from the list-decoding/local-soundness step for the concrete outer dimension.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

/-- Finite inner verifier parameters selected from a target gap `ε, δ`. -/
structure LongCodeRealChainUGInnerParameters (ε δ : ℝ) where
  q : ℕ+
  ρ : ℚ
  q_ge_two : 2 ≤ (q : ℕ)
  ρ_pos : 0 < (ρ : ℝ)
  ρ_lt_one : (ρ : ℝ) < 1
  completenessKernel :
    1 - ε < (1 / (q : ℕ) : ℝ) + (ρ : ℝ) * (1 - 1 / (q : ℕ))
  baseline :
    ((q : ℕ) : ℝ) * borelGamma (ρ : ℝ) (1 / (q : ℕ)) < δ / 2

theorem exists_longCodeRealChainUGInnerParameters
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Nonempty (LongCodeRealChainUGInnerParameters ε δ) := by
  rcases exists_rational_qaryInnerVerifierParameters hε hδ with
    ⟨q, ρ, hq, hρ0, hρ1, hcomp, hbase⟩
  exact
    ⟨{ q := q,
        ρ := ρ,
        q_ge_two := hq,
        ρ_pos := hρ0,
        ρ_lt_one := hρ1,
        completenessKernel := hcomp,
        baseline := hbase }⟩

/--
Long-code folded-proof soundness using fixed inner parameters.

This is the soundness theorem needed by compressed `q`-ary acceptance-transfer gadgets: it does
not mention the expanded shortcode universe, only arbitrary folded proof families and their
expanded long-code verifier acceptance.
-/
theorem longCodeVerifierAcceptance_soundness_of_realChainWolff_withParameters
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U] [DecidableEq G.U]
    {ε δ : ℝ} (hδ : 0 < δ)
    (params : LongCodeRealChainUGInnerParameters ε δ) :
    ∃ ν : ℝ,
      0 < ν ∧
      ((∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
          longCodeOuterValue G lambdaU lambdaV < ν) →
        ∀ F : LongCodeProofFamily (q := (params.q : ℕ)) G,
          (∀ v, LongCodeFolded (q := (params.q : ℕ)) (R := n + 1) (F v)) →
          longCodeVerifierAcceptance (q := (params.q : ℕ)) G (params.ρ : ℝ) F ≤ δ) := by
  classical
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  let : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
  let ρr : ℝ := (params.ρ : ℝ)
  let B : ℝ := ((params.q : ℕ) : ℝ) * borelGamma ρr (1 / (params.q : ℕ))
  let δloc : ℝ := δ / 4
  have hδloc_pos : 0 < δloc := by
    dsimp [δloc]
    positivity
  have hclip : SmoothedInvarianceClipWitnessQary (params.q : ℕ) ρr :=
    smoothedInvarianceClipWitnessQary_of_realChainWolff
      (q := (params.q : ℕ)) ρr params.q_ge_two params.ρ_pos params.ρ_lt_one
  rcases foldedLongCodeLocalSoundness_of_smoothedInvarianceClip
      (q := (params.q : ℕ)) (R := n + 1) ρr ⟨params.ρ_pos, params.ρ_lt_one⟩
      hclip δloc hδloc_pos with
    ⟨τ, Ldeg, hτ, hlocal⟩
  let M0 : ℕ := Nat.ceil (((2 : ℝ) * Ldeg * (1 - 1 / (params.q : ℕ))) / τ) + 1
  let ν : ℝ := (δloc / (1 - B)) * (τ / 2) / (M0 : ℝ)
  have hB_lt_one : B < 1 := by
    dsimp [B, ρr]
    exact
      Gaussian.q_mul_borelGamma_one_div_q_lt_one
        (params.q : ℕ) params.q_ge_two ⟨params.ρ_pos, params.ρ_lt_one⟩
  have hν_pos : 0 < ν := by
    dsimp [ν, δloc]
    have hden : 0 < 1 - B := by
      linarith
    positivity
  refine ⟨ν, hν_pos, ?_⟩
  intro houter F hF
  have houter' :
      ∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
        longCodeOuterValue G lambdaU lambdaV
          <
        (δloc / (1 - B)) * (τ / 2) /
          ((((Nat.ceil (((2 : ℝ) * Ldeg * (1 - 1 / (params.q : ℕ))) / τ)) + 1 : ℕ) :
            ℝ)) := by
    intro lambdaU lambdaV
    simpa [ν, M0] using houter lambdaU lambdaV
  have hM0_pos : 0 < M0 := by
    dsimp [M0]
    positivity
  have hMbound :
      ((2 : ℝ) * Ldeg * (1 - 1 / (params.q : ℕ))) / τ ≤ (M0 : ℝ) := by
    dsimp [M0]
    let x : ℝ := ((2 : ℝ) * Ldeg * (1 - 1 / (params.q : ℕ))) / τ
    have hceil : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have hsucc : (Nat.ceil x : ℝ) < (((Nat.ceil x) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil x)
    nlinarith [hceil, hsucc]
  have hacc_le_base :
      longCodeVerifierAcceptance (q := (params.q : ℕ)) G ρr F ≤ B + 2 * δloc := by
    exact
      longCodeVerifierAcceptance_le_of_foldedLocalSoundness_outerValue_lt
        (q := (params.q : ℕ)) (R := n + 1) (D := D) (M := M0)
        G ρr B δloc τ Ldeg F hF hlocal
        ⟨le_of_lt params.ρ_pos, le_of_lt params.ρ_lt_one⟩ hB_lt_one
        (le_of_lt hδloc_pos) hτ hM0_pos hMbound houter'
  have hacc_le_delta :
      longCodeVerifierAcceptance (q := (params.q : ℕ)) G ρr F ≤ δ := by
    have hupper : B + 2 * δloc < δ := by
      dsimp [B, δloc, ρr]
      linarith [params.baseline]
    exact le_trans hacc_le_base (le_of_lt hupper)
  simpa [ρr] using hacc_le_delta

/-- Soundness-only shortcode theorem using fixed inner parameters. -/
theorem exists_shortCodeUG_soundness_of_realChainWolff_withParameters
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U] [DecidableEq G.U]
    {ε δ : ℝ} (hδ : 0 < δ)
    (params : LongCodeRealChainUGInnerParameters ε δ) :
    ∃ ν : ℝ,
      0 < ν ∧
      ((∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
          longCodeOuterValue G lambdaU lambdaV < ν) →
        ∀ ℓ : LongCodeShortCodeVertex (q := (params.q : ℕ)) (n := n) G →
            LongCodeValue (params.q : ℕ),
          (longCodeShortCodeUG (q := (params.q : ℕ)) (n := n) G params.ρ).val ℓ
            ≤ δ) := by
  classical
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  let : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
  let ρr : ℝ := (params.ρ : ℝ)
  rcases longCodeVerifierAcceptance_soundness_of_realChainWolff_withParameters
      (G := G) hδ params with
    ⟨ν, hν_pos, hsoundLong⟩
  have hρ_rat_unit : (0 : ℚ) ≤ params.ρ ∧ params.ρ ≤ 1 := by
    constructor
    · exact_mod_cast le_of_lt params.ρ_pos
    · exact_mod_cast le_of_lt params.ρ_lt_one
  refine ⟨ν, hν_pos, ?_⟩
  intro houter ℓ
  let Lsc : LongCodeShortCodeLabelFamily (q := (params.q : ℕ)) (n := n) G :=
    longCodeShortCodeLabelFamilyOfVertexLabeling
      (q := (params.q : ℕ)) (n := n) G ℓ
  let F : LongCodeProofFamily (q := (params.q : ℕ)) G :=
    longCodeShortCodeLabelFamilyToProofFamily
      (q := (params.q : ℕ)) (n := n) G Lsc
  have hF :
      ∀ v, LongCodeFolded (q := (params.q : ℕ)) (R := n + 1) (F v) := by
    intro v
    exact
      longCodeShortCodeLabelFamilyToProofFamily_folded
        (q := (params.q : ℕ)) (n := n) G Lsc v
  have hacc_le_delta :
      longCodeVerifierAcceptance (q := (params.q : ℕ)) G ρr F ≤ δ := by
    simpa [ρr] using hsoundLong houter F hF
  have hgame :=
    longCodeVerifierAcceptance_eq_shortCodeGameValue
      (q := (params.q : ℕ)) (n := n) G ρr Lsc
  have hug :=
    longCodeShortCodeUG_val_eq_shortCodeGameValue
      (q := (params.q : ℕ)) (n := n) (D := D) G hρ_rat_unit Lsc
  calc
    (longCodeShortCodeUG (q := (params.q : ℕ)) (n := n) G params.ρ).val ℓ
      =
        (longCodeShortCodeUG (q := (params.q : ℕ)) (n := n) G params.ρ).val
          (longCodeShortCodeVertexLabeling (q := (params.q : ℕ)) (n := n) G Lsc) := by
          simp [Lsc]
    _ = longCodeShortCodeGameValue (q := (params.q : ℕ)) (n := n) G ρr Lsc := by
          simp [ρr, hug]
    _ = longCodeVerifierAcceptance (q := (params.q : ℕ)) G ρr F := by
          simp [F, hgame.symm]
    _ ≤ δ := hacc_le_delta

/-- Gap theorem using fixed inner parameters. -/
theorem exists_shortCodeUG_gap_of_realChainWolff_withParameters
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U] [DecidableEq G.U]
    {ε δ : ℝ} (hδ : 0 < δ)
    (params : LongCodeRealChainUGInnerParameters ε δ)
    (labU : G.U → Fin (n + 1)) (labV : G.V → Fin (n + 1))
    (hval : longCodeOuterValue G labU labV = 1) :
    ∃ ν : ℝ,
      ∃ Lgood : LongCodeShortCodeLabelFamily (q := (params.q : ℕ)) (n := n) G,
        0 < ν ∧
        1 - ε <
          (longCodeShortCodeUG (q := (params.q : ℕ)) (n := n) G params.ρ).val
            (longCodeShortCodeVertexLabeling (q := (params.q : ℕ)) (n := n) G Lgood) ∧
        (∀ ℓ : LongCodeShortCodeVertex (q := (params.q : ℕ)) (n := n) G →
            LongCodeValue (params.q : ℕ),
          (∀ lambdaU : G.U → Fin (n + 1), ∀ lambdaV : G.V → Fin (n + 1),
            longCodeOuterValue G lambdaU lambdaV < ν) →
          (longCodeShortCodeUG (q := (params.q : ℕ)) (n := n) G params.ρ).val ℓ
            ≤ δ) := by
  classical
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  let : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
  rcases exists_shortCodeUG_soundness_of_realChainWolff_withParameters
      (G := G) hδ params with
    ⟨ν, hν_pos, hsound⟩
  let Lgood : LongCodeShortCodeLabelFamily (q := (params.q : ℕ)) (n := n) G :=
    longCodeHonestShortCodeLabelFamily (q := (params.q : ℕ)) (n := n) G labV
  have hρ_rat_unit : (0 : ℚ) ≤ params.ρ ∧ params.ρ ≤ 1 := by
    constructor
    · exact_mod_cast le_of_lt params.ρ_pos
    · exact_mod_cast le_of_lt params.ρ_lt_one
  have hcomplete_acc :
      1 - ε <
        longCodeVerifierAcceptance (q := (params.q : ℕ)) G (params.ρ : ℝ)
          (longCodeHonestFamily (q := (params.q : ℕ)) G labV) := by
    exact
      longCodeVerifierAcceptance_honest_gt_one_sub_epsilon_of_outerValue_eq_one
        (q := (params.q : ℕ)) (R := n + 1) (D := D) G (params.ρ : ℝ) ε labU labV
        (le_of_lt params.ρ_pos) params.completenessKernel hval
  have hcomplete_val :
      1 - ε <
        (longCodeShortCodeUG (q := (params.q : ℕ)) (n := n) G params.ρ).val
          (longCodeShortCodeVertexLabeling (q := (params.q : ℕ)) (n := n) G Lgood) := by
    have hfold :
        ∀ v, LongCodeFolded (q := (params.q : ℕ)) (R := n + 1)
          (longCodeHonestFamily (q := (params.q : ℕ)) G labV v) := by
      intro v
      exact longCodeDictator_folded (q := (params.q : ℕ)) (R := n + 1) (labV v)
    have hbridge :=
      longCodeVerifierAcceptance_eq_shortCodeUG_val_of_folded
        (q := (params.q : ℕ)) (n := n) (D := D) G hρ_rat_unit
        (longCodeHonestFamily (q := (params.q : ℕ)) G labV) hfold
    calc
      1 - ε <
          longCodeVerifierAcceptance (q := (params.q : ℕ)) G (params.ρ : ℝ)
            (longCodeHonestFamily (q := (params.q : ℕ)) G labV) := hcomplete_acc
      _ =
          (longCodeShortCodeUG (q := (params.q : ℕ)) (n := n) G params.ρ).val
            (longCodeShortCodeVertexLabeling (q := (params.q : ℕ)) (n := n) G Lgood) := by
            simp [Lgood, longCodeHonestShortCodeLabelFamily, hbridge]
  exact ⟨ν, Lgood, hν_pos, hcomplete_val, fun ℓ houter => hsound houter ℓ⟩

/-- Outer-composition interface using fixed inner parameters and scalar output-size bounds. -/
theorem outer_hardness_composition_interface_for_realChainWolff_with_uniform_innerParameters
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size : Source → ℕ)
    (hsize : LongCodeOuterReductionSizeAssumptions houter size)
    {ε δ : ℝ} (hδ : 0 < δ)
    (params : LongCodeRealChainUGInnerParameters ε δ)
    (φ : Source) :
    Nonempty
      { out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ //
        out.q = params.q ∧
        out.ρ = params.ρ ∧
        LongCodeRealChainUGGapOutputScalarSizeBounds out
          (longCodeRealChainUGConstantParameterOuterSizeBound
            (size φ) (params.q : ℕ) params.ρ.den) } := by
  classical
  let I : LongCodeOuterReductionInstance := houter.reduce φ
  let : NeZero I.D := I.hD
  have hsize_pos : 0 < size φ :=
    lt_of_lt_of_le (NeZero.pos I.D) (hsize.D_le φ)
  by_cases hyes : IsYes φ
  · rcases houter.completeness φ hyes with ⟨labU, labV, hval⟩
    let : NeZero I.D := I.hD
    let : Nonempty I.G.U := I.hU
    let : DecidableEq I.G.U := I.hDecU
    rcases exists_shortCodeUG_gap_of_realChainWolff_withParameters
        (G := I.G) hδ params labU labV hval with
      ⟨ν, Lgood, hν_pos, hcomplete, _hsound⟩
    let out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ :=
      { outer := I,
        q := params.q,
        ρ := params.ρ,
        ν := ν,
        q_ge_two := params.q_ge_two,
        ρ_pos := params.ρ_pos,
        ρ_lt_one := params.ρ_lt_one,
        ν_pos := hν_pos,
        completeness := by
          intro _h
          exact ⟨Lgood, hcomplete⟩,
        soundness := by
          intro hno _ℓ
          exact False.elim (hno hyes) }
    have houterSize : LongCodeRealChainUGGapOutputOuterSizeBounds out (size φ) := by
      constructor
      · exact hsize.n_le φ
      · exact hsize.D_le φ
      · exact hsize.U_le φ
      · exact hsize.V_le φ
    have hfinal : LongCodeRealChainUGGapOutputFinalSizeBounds out (size φ) :=
      longCodeRealChainUGGapOutput_finalSizeBounds out houterSize
    have hscalar :
        LongCodeRealChainUGGapOutputScalarSizeBounds out
          (longCodeRealChainUGConstantParameterOuterSizeBound
            (size φ) (params.q : ℕ) params.ρ.den) :=
      longCodeRealChainUGGapOutput_finalSizeBounds_toFixedParameterScalar
        out hsize_pos le_rfl le_rfl hfinal
    exact ⟨⟨out, rfl, rfl, hscalar⟩⟩
  · let : NeZero I.D := I.hD
    let : Nonempty I.G.U := I.hU
    let : DecidableEq I.G.U := I.hDecU
    rcases exists_shortCodeUG_soundness_of_realChainWolff_withParameters
        (G := I.G) hδ params with
      ⟨ν, hν_pos, hsound⟩
    let out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ :=
      { outer := I,
        q := params.q,
        ρ := params.ρ,
        ν := ν,
        q_ge_two := params.q_ge_two,
        ρ_pos := params.ρ_pos,
        ρ_lt_one := params.ρ_lt_one,
        ν_pos := hν_pos,
        completeness := by
          intro hyes'
          exact False.elim (hyes hyes'),
        soundness := by
          intro hno ℓ
          exact hsound (houter.soundness ν hν_pos φ hno) ℓ }
    have houterSize : LongCodeRealChainUGGapOutputOuterSizeBounds out (size φ) := by
      constructor
      · exact hsize.n_le φ
      · exact hsize.D_le φ
      · exact hsize.U_le φ
      · exact hsize.V_le φ
    have hfinal : LongCodeRealChainUGGapOutputFinalSizeBounds out (size φ) :=
      longCodeRealChainUGGapOutput_finalSizeBounds out houterSize
    have hscalar :
        LongCodeRealChainUGGapOutputScalarSizeBounds out
          (longCodeRealChainUGConstantParameterOuterSizeBound
            (size φ) (params.q : ℕ) params.ρ.den) :=
      longCodeRealChainUGGapOutput_finalSizeBounds_toFixedParameterScalar
        out hsize_pos le_rfl le_rfl hfinal
    exact ⟨⟨out, rfl, rfl, hscalar⟩⟩

/-- Select uniform inner parameters once, then compose every source instance with those parameters. -/
theorem outer_hardness_composition_interface_for_realChainWolff_with_selected_uniform_innerParameters
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size : Source → ℕ)
    (hsize : LongCodeOuterReductionSizeAssumptions houter size)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ params : LongCodeRealChainUGInnerParameters ε δ,
      ∀ φ : Source,
        Nonempty
          { out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ //
            out.q = params.q ∧
            out.ρ = params.ρ ∧
            LongCodeRealChainUGGapOutputScalarSizeBounds out
              (longCodeRealChainUGConstantParameterOuterSizeBound
                (size φ) (params.q : ℕ) params.ρ.den) } := by
  rcases exists_longCodeRealChainUGInnerParameters hε hδ with ⟨params⟩
  exact
    ⟨params, fun φ =>
      outer_hardness_composition_interface_for_realChainWolff_with_uniform_innerParameters
        houter size hsize hδ params φ⟩

end

end UniqueGames.ConstantRegime
