import UniqueGames.LongCode.Soundness.SmoothedClip
import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.FixedAlphabetFrontier
import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Frontier
import UniqueGames.ConstantRegime.ShortCodeUG.Composition.UniformParameters

/-!
# UniqueGames.ConstantRegime.CompressedQary.Core.InnerFrontier

Finite function-space models and acceptance transfer for compressed `q`-ary inner verifiers.

The file defines a compressed analogue of `SmoothedInvarianceClipWitnessQary` and obtains its
full-cube instance from the corresponding full-cube witness. A smaller domain requires its own
invariance witness. Separately, acceptance-transfer bridges give compressed UG output families,
including fixed-alphabet families when the bridge labels lie in `LongCodeValue q`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
Abstract finite `q`-ary function model for a compressed inner-verifier domain.

`Space R` is the compressed replacement for the full cube `LongCodePoint q R`, and `Function R`
is the class of real-valued proof slices on that compressed space.  The remaining fields are the
analytic quantities that the inner-verifier soundness proof needs.
-/
structure CompressedQaryFunctionSpace (q : ℕ) [NeZero q] where
  Space : ℕ → Type
  fintypeSpace : ∀ R, Fintype (Space R)
  Function : ℕ → Type
  eval : ∀ {R : ℕ}, Function R → Space R → ℝ
  mean : ∀ {R : ℕ}, Function R → ℝ
  noiseStability : ∀ {R : ℕ}, ℝ → Function R → ℝ
  lowDegreeInfluence : ∀ {R : ℕ}, ℕ → Function R → Fin R → ℝ

/--
Compressed analogue of `SmoothedInvarianceClipWitnessQary`.

This is the first analytic theorem needed for the true compressed `q`-ary inner verifier: every
bounded, balanced, low-influence compressed proof has a Gaussian witness with matching noise
stability, small distance to `[0,1]`, and mean close to `1 / q`.
-/
def CompressedSmoothedInvarianceClipWitnessQary
    (q : ℕ) [NeZero q] (ρ : ℝ)
    (C : CompressedQaryFunctionSpace q) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      ∀ {R : ℕ} [NeZero R] (h : C.Function R),
        (∀ x : C.Space R, 0 ≤ C.eval h x) →
        (∀ x : C.Space R, C.eval h x ≤ 1) →
        C.mean h = 1 / q →
        (∀ i : Fin R, C.lowDegreeInfluence L h i ≤ τ) →
        ∃ n : ℕ, ∃ s : (Fin n → ℝ) → ℝ,
          Measurable s ∧
          MeasureTheory.Integrable
            (fun x => s x - Gaussian.clampFunction s x)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          |C.noiseStability ρ h - Gaussian.gaussianNoiseStability n ρ s| ≤ η ∧
          gaussianMean n (fun x => Gaussian.distToUnitInterval (s x)) ≤ η ∧
          gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2) ≤ η ∧
          |gaussianMean n s - 1 / q| ≤ η

/-- The full cube as a degenerate compressed model. -/
def fullCubeCompressedQaryFunctionSpace
    (q : ℕ) [NeZero q] :
    CompressedQaryFunctionSpace q where
  Space R := LongCodePoint q R
  fintypeSpace R := by infer_instance
  Function R := LongCodeRealFunc q R
  eval h x := h x
  mean h := longCodeMean h
  noiseStability ρ h :=
    longCodeInner (q := q) h (longCodeNoise (q := q) ρ h)
  lowDegreeInfluence L h i :=
    longCodeLowDegreeInfluence (q := q) L h i

/--
Sanity check for the compressed frontier: the existing full-cube theorem instantiates the
compressed statement for the full-cube model.
-/
theorem compressedSmoothedInvarianceClipWitnessQary_fullCube
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hclip : SmoothedInvarianceClipWitnessQary q ρ) :
    CompressedSmoothedInvarianceClipWitnessQary q ρ
      (fullCubeCompressedQaryFunctionSpace q) := by
  intro η hη
  rcases hclip η hη with ⟨τ, L, hτ, hbody⟩
  refine ⟨τ, L, hτ, ?_⟩
  intro R _ h h0 h1 hmean hinf
  exact hbody (R := R) h h0 h1 hmean hinf

/--
One compressed `q`-ary inner-verifier gadget whose value transfers to expanded long-code
acceptance after rounding each compressed labeling to a folded global proof family.
-/
structure LongCodeCompressedQaryInnerAcceptanceTransferBridge
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D)
    (q : ℕ) [NeZero q] (ρ : ℚ) (α : ℝ) where
  Vout : Type
  Eout : Type
  fintypeVout : Fintype Vout
  fintypeEout : Fintype Eout
  game : Games.Unique.UG Vout (LongCodeValue q) Eout
  honest :
    ∀ labU : G.U → Fin (n + 1), ∀ labV : G.V → Fin (n + 1),
      longCodeOuterValue G labU labV = 1 →
      ∃ ℓ : Vout → LongCodeValue q, 1 - α < game.val ℓ
  round : (Vout → LongCodeValue q) → LongCodeProofFamily (q := q) G
  round_folded :
    ∀ ℓ : Vout → LongCodeValue q,
      ∀ v, LongCodeFolded (q := q) (R := n + 1) (round ℓ v)
  transfer :
    ∀ ℓ : Vout → LongCodeValue q,
      game.val ℓ ≤ longCodeVerifierAcceptance (q := q) G (ρ : ℝ) (round ℓ) + α

namespace LongCodeCompressedQaryInnerAcceptanceTransferBridge

/-- Package one acceptance-transfer bridge as a generic compressed UG gap output. -/
def toCompressedOutput
    {n D : ℕ} [NeZero D]
    {G : LongCodeOuter (n + 1) D} [Nonempty G.U] [DecidableEq G.U]
    {q : ℕ} [NeZero q] {ρ : ℚ}
    {p : Prop} {εOut δOut εLong δLong α : ℝ}
    (bridge : LongCodeCompressedQaryInnerAcceptanceTransferBridge G q ρ α)
    (hδLong : 0 < δLong)
    (params : LongCodeRealChainUGInnerParameters εLong δLong)
    (hq : (params.q : ℕ) = q)
    (hρ : params.ρ = ρ)
    (hα_complete : α ≤ εOut)
    (hα_sound : δLong + α ≤ δOut)
    (hcompleteOuter :
      p →
        ∃ labU : G.U → Fin (n + 1), ∃ labV : G.V → Fin (n + 1),
          longCodeOuterValue G labU labV = 1)
    (hsoundOuter :
      ∀ ν : ℝ, 0 < ν →
        ¬ p →
          ∀ labU : G.U → Fin (n + 1), ∀ labV : G.V → Fin (n + 1),
            longCodeOuterValue G labU labV < ν) :
    LongCodeCompressedUGGapOutput p εOut δOut where
  V := bridge.Vout
  Label := LongCodeValue q
  E := bridge.Eout
  fintypeV := bridge.fintypeVout
  fintypeLabel := by infer_instance
  fintypeE := bridge.fintypeEout
  game := bridge.game
  completeness := by
    intro hp
    rcases hcompleteOuter hp with ⟨labU, labV, hval⟩
    rcases bridge.honest labU labV hval with ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    exact lt_of_le_of_lt (sub_le_sub_left hα_complete 1) hℓ
  soundness := by
    intro hno ℓ
    subst q
    subst ρ
    let : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
    rcases longCodeVerifierAcceptance_soundness_of_realChainWolff_withParameters
        (G := G) hδLong params with
      ⟨ν, hν_pos, hsoundLong⟩
    have houter := hsoundOuter ν hν_pos hno
    have hacc :
        longCodeVerifierAcceptance (q := (params.q : ℕ)) G (params.ρ : ℝ)
            (bridge.round ℓ)
          ≤
        δLong :=
      hsoundLong houter (bridge.round ℓ) (bridge.round_folded ℓ)
    have htransfer := bridge.transfer ℓ
    linarith

end LongCodeCompressedQaryInnerAcceptanceTransferBridge

/--
The expanded shortcode verifier is an acceptance-transfer bridge with zero simulation loss.

This is not the desired compressed construction, but it checks that the Route B bridge interface
strictly generalizes the already-built real-chain shortcode verifier: rounding a shortcode
labeling gives the corresponding folded proof family, and the shortcode game value equals the
expanded long-code verifier acceptance.
-/
def longCodeShortCode_acceptanceTransferBridge
    {n D : ℕ} [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U] [DecidableEq G.U]
    (q : ℕ) [NeZero q] (ρ : ℚ) {α : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hρ_rat_unit : (0 : ℚ) ≤ ρ ∧ ρ ≤ 1)
    (hcomplete :
      1 - α < (1 / q : ℝ) + (ρ : ℝ) * (1 - 1 / q)) :
    LongCodeCompressedQaryInnerAcceptanceTransferBridge G q ρ α where
  Vout := LongCodeShortCodeVertex (q := q) (n := n) G
  Eout := LongCodeVerifierSample (q := q) G
  fintypeVout := by infer_instance
  fintypeEout := by infer_instance
  game := longCodeShortCodeUG (q := q) (n := n) G ρ
  honest := by
    intro labU labV hval
    let Lgood : LongCodeShortCodeLabelFamily (q := q) (n := n) G :=
      longCodeHonestShortCodeLabelFamily (q := q) (n := n) G labV
    refine ⟨longCodeShortCodeVertexLabeling (q := q) (n := n) G Lgood, ?_⟩
    have hρ_nonneg : (0 : ℝ) ≤ (ρ : ℝ) := by
      exact_mod_cast hρ_rat_unit.1
    have hcomplete_acc :
        1 - α <
          longCodeVerifierAcceptance (q := q) G (ρ : ℝ)
            (longCodeHonestFamily (q := q) G labV) := by
      exact
        longCodeVerifierAcceptance_honest_gt_one_sub_epsilon_of_outerValue_eq_one
          (q := q) (R := n + 1) (D := D) G (ρ : ℝ) α labU labV hρ_nonneg
          hcomplete hval
    have hfold :
        ∀ v, LongCodeFolded (q := q) (R := n + 1)
          (longCodeHonestFamily (q := q) G labV v) := by
      intro v
      exact longCodeDictator_folded (q := q) (R := n + 1) (labV v)
    have hbridge :=
      longCodeVerifierAcceptance_eq_shortCodeUG_val_of_folded
        (q := q) (n := n) (D := D) G hρ_rat_unit
        (longCodeHonestFamily (q := q) G labV) hfold
    calc
      1 - α <
          longCodeVerifierAcceptance (q := q) G (ρ : ℝ)
            (longCodeHonestFamily (q := q) G labV) := hcomplete_acc
      _ =
          (longCodeShortCodeUG (q := q) (n := n) G ρ).val
            (longCodeShortCodeVertexLabeling (q := q) (n := n) G Lgood) := by
            simp [Lgood, longCodeHonestShortCodeLabelFamily, hbridge]
  round := by
    intro ℓ
    exact
      longCodeShortCodeLabelFamilyToProofFamily (q := q) (n := n) G
        (longCodeShortCodeLabelFamilyOfVertexLabeling (q := q) (n := n) G ℓ)
  round_folded := by
    intro ℓ v
    exact
      longCodeShortCodeLabelFamilyToProofFamily_folded (q := q) (n := n) G
        (longCodeShortCodeLabelFamilyOfVertexLabeling (q := q) (n := n) G ℓ) v
  transfer := by
    intro ℓ
    let Lsc : LongCodeShortCodeLabelFamily (q := q) (n := n) G :=
      longCodeShortCodeLabelFamilyOfVertexLabeling (q := q) (n := n) G ℓ
    let F : LongCodeProofFamily (q := q) G :=
      longCodeShortCodeLabelFamilyToProofFamily (q := q) (n := n) G Lsc
    have hgame :=
      longCodeVerifierAcceptance_eq_shortCodeGameValue (q := q) (n := n) G (ρ : ℝ) Lsc
    have hug :=
      longCodeShortCodeUG_val_eq_shortCodeGameValue
        (q := q) (n := n) (D := D) G hρ_rat_unit Lsc
    have heq :
        (longCodeShortCodeUG (q := q) (n := n) G ρ).val ℓ =
          longCodeVerifierAcceptance (q := q) G (ρ : ℝ) F := by
      calc
        (longCodeShortCodeUG (q := q) (n := n) G ρ).val ℓ
          =
            (longCodeShortCodeUG (q := q) (n := n) G ρ).val
              (longCodeShortCodeVertexLabeling (q := q) (n := n) G Lsc) := by
              simp [Lsc]
        _ = longCodeShortCodeGameValue (q := q) (n := n) G (ρ : ℝ) Lsc := by
              simp [hug]
        _ = longCodeVerifierAcceptance (q := q) G (ρ : ℝ) F := by
              simp [F, hgame.symm]
    rw [heq]
    exact le_add_of_nonneg_right hα_nonneg

/-- Source-indexed acceptance-transfer bridges with generic compressed-output size bounds. -/
structure LongCodeCompressedQaryInnerAcceptanceTransferFamily
    {Source : Type*} (IsYes : Source → Prop)
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (ordinarySize : Source → ℕ)
    {εLong δLong : ℝ}
    (params : LongCodeRealChainUGInnerParameters εLong δLong)
    (α : ℝ) where
  bridge :
    ∀ φ,
      let I := houter.reduce φ
      letI : NeZero I.D := I.hD
      LongCodeCompressedQaryInnerAcceptanceTransferBridge I.G (params.q : ℕ) params.ρ α
  vertexCardBound :
    ∀ φ,
      let I := houter.reduce φ
      letI : NeZero I.D := I.hD
      let B := bridge φ
      letI : Fintype B.Vout := B.fintypeVout
      Fintype.card B.Vout ≤ ordinarySize φ
  labelCardBound :
    ∀ φ,
      letI : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
      Fintype.card (LongCodeValue (params.q : ℕ)) ≤ ordinarySize φ
  edgeCardBound :
    ∀ φ,
      let I := houter.reduce φ
      letI : NeZero I.D := I.hD
      let B := bridge φ
      letI : Fintype B.Eout := B.fintypeEout
      Fintype.card B.Eout ≤ ordinarySize φ

/--
Route B composition theorem: an acceptance-transfer bridge gives a genuine compressed `q`-ary
UG output family.  The expanded shortcode universe is not used; soundness passes through the
factored long-code folded-proof theorem.
-/
def compressed_qary_inner_outputFamily_of_acceptanceTransferBridge
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    {ordinarySize : Source → ℕ}
    {εOut δOut εLong δLong α : ℝ}
    (hδLong : 0 < δLong)
    (params : LongCodeRealChainUGInnerParameters εLong δLong)
    (hα_complete : α ≤ εOut)
    (hα_sound : δLong + α ≤ δOut)
    (bridges :
      LongCodeCompressedQaryInnerAcceptanceTransferFamily
        IsYes houter ordinarySize params α) :
    LongCodeCompressedUGGapOutputFamily IsYes ordinarySize εOut δOut where
  output φ := by
    let I := houter.reduce φ
    letI : NeZero I.D := I.hD
    letI : Nonempty I.G.U := I.hU
    letI : DecidableEq I.G.U := I.hDecU
    exact
      (bridges.bridge φ).toCompressedOutput
        (p := IsYes φ) hδLong params rfl rfl hα_complete hα_sound
        (houter.completeness φ) (fun ν hν hno => houter.soundness ν hν φ hno)
  sizeBounds := by
    intro φ
    constructor
    · dsimp [LongCodeCompressedQaryInnerAcceptanceTransferBridge.toCompressedOutput]
      exact bridges.vertexCardBound φ
    · dsimp [LongCodeCompressedQaryInnerAcceptanceTransferBridge.toCompressedOutput]
      exact bridges.labelCardBound φ
    · dsimp [LongCodeCompressedQaryInnerAcceptanceTransferBridge.toCompressedOutput]
      exact bridges.edgeCardBound φ

/--
Fixed-alphabet Route B composition theorem.  Since the compressed q-ary bridge labels vertices by
`LongCodeValue q`, the label alphabet is bounded by the selected constant `q`, independently of
the source instance.
-/
def compressed_qary_inner_fixedAlphabetOutputFamily_of_acceptanceTransferBridge
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    {ordinarySize : Source → ℕ}
    {εOut δOut εLong δLong α : ℝ}
    (hδLong : 0 < δLong)
    (params : LongCodeRealChainUGInnerParameters εLong δLong)
    (hα_complete : α ≤ εOut)
    (hα_sound : δLong + α ≤ δOut)
    (bridges :
      LongCodeCompressedQaryInnerAcceptanceTransferFamily
        IsYes houter ordinarySize params α) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes ordinarySize εOut δOut where
  family :=
    compressed_qary_inner_outputFamily_of_acceptanceTransferBridge
      houter hδLong params hα_complete hα_sound bridges
  labelBound := (params.q : ℕ)
  labelCardBound := by
    intro φ
    dsimp [compressed_qary_inner_outputFamily_of_acceptanceTransferBridge,
      LongCodeCompressedQaryInnerAcceptanceTransferBridge.toCompressedOutput]
    let : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
    simp [LongCodeValue, ZMod.card]

end

end UniqueGames.ConstantRegime
