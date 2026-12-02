import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.FixedAlphabet
import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.FixedAlphabetFrontier

/-!
# Source-indexed fixed-alphabet output for the Mossel product route

This file packages the completed Mossel/product-overlap native Unique Games
construction into the generic compressed-output interface.  The only external
input is a source-indexed outer reduction that supplies YES completeness, NO
list soundness, and the finite size budgets needed after the folded-query
long-code blowup.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

universe u

noncomputable section

section

variable {R : ℕ} [NeZero R] (G : PermutationOuter.{0, 0} R)

/--
Strictness bridge from the canonical native Mossel gap to the generic compressed
UG output interface.  The native theorem gives non-strict completeness at
`1 - ε/2`; the compressed interface asks for strict completeness at `1 - ε`.
-/
def _root_.UniqueGames.PermutationOuter.nativeCanonicalCompressedUGGapOutput_of_halfSlack
    {q : ℕ} [NeZero q] {ρ ε δ : ℝ} {p : Prop}
    (hε : 0 < ε) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hcomplete :
      p →
        ∃ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
          1 - ε / 2 ≤ (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ)
    (hsound :
      ¬ p →
        ∀ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
          (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ ≤ δ) :
    LongCodeCompressedUGGapOutput p ε δ where
  V := G.NativeCanonicalFoldedVertex q
  Label := LongCodeValue q
  E := G.NativeFoldedEdge q
  fintypeV := by infer_instance
  fintypeLabel := by infer_instance
  fintypeE := by infer_instance
  game := G.nativeCanonicalFoldedPermutationUG (q := q) hρ
  completeness := by
    intro hp
    rcases hcomplete hp with ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    exact (by linarith : 1 - ε < 1 - ε / 2).trans_le hℓ
  soundness := hsound

/-- Size bounds for the canonical native compressed output. -/
theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalCompressedUGGapOutput_of_halfSlack_sizeBounds
    {q : ℕ} [NeZero q] {ρ ε δ : ℝ} {p : Prop}
    (hε : 0 < ε) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hcomplete :
      p →
        ∃ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
          1 - ε / 2 ≤ (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ)
    (hsound :
      ¬ p →
        ∀ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
          (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ ≤ δ)
    {B : ℕ}
    (hV : Fintype.card (G.NativeCanonicalFoldedVertex q) ≤ B)
    (hLabel : Fintype.card (LongCodeValue q) ≤ B)
    (hE : Fintype.card (G.NativeFoldedEdge q) ≤ B) :
    LongCodeCompressedUGGapOutputSizeBounds
      (G.nativeCanonicalCompressedUGGapOutput_of_halfSlack
        (q := q) (ρ := ρ) (ε := ε) (δ := δ) (p := p)
        hε hρ hcomplete hsound) B := by
  constructor
  · exact hV
  · exact hLabel
  · exact hE

end

/--
Source-indexed external outer data for the Mossel product route.

For the selected inner alphabet/degree/threshold and a source instance `φ`, the
external reduction supplies an outer permutation game.  YES source instances
get an outer labeling of value at least `1 - epsOut`; NO source instances get
`(N,N)` list soundness at most `ν`.  The last three fields are the finite size
budgets that make the canonical folded-query native UG fit the requested source
size bound.
-/
structure MosselProductSourceOuterData
    {Source : Type u} (IsYes : Source → Prop) (ordinarySize : Source → ℕ)
    (φ : Source) (q : ℕ) [NeZero q] (Ldeg : ℕ) (θ epsOut ν : ℝ) where
  R : ℕ
  hR : NeZero R
  G : @PermutationOuter.{0, 0} R hR
  N : ℕ
  completeness :
    IsYes φ → ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab
  listSound :
    ¬ IsYes φ → G.ListSound N ν
  listBudget :
    ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ)
  vertexOuterBudget :
    Fintype.card G.V * q ^ R ≤ ordinarySize φ
  edgeOuterBudget :
    Fintype.card G.E * q ^ R * q ^ R ≤ ordinarySize φ
  labelBudget :
    q ≤ ordinarySize φ

/--
Source-indexed outer-list-soundness family.  This is the only external PCP
input consumed by the final Mossel/product-overlap source theorem.
-/
structure MosselProductSourceOuterListSoundnessFamily
    {Source : Type u} (IsYes : Source → Prop) (ordinarySize : Source → ℕ) where
  outerData :
    ∀ (φ : Source) {q : ℕ} [NeZero q] {Ldeg : ℕ} {θ epsOut ν : ℝ},
      0 < θ →
      0 ≤ epsOut →
      0 ≤ ν →
        MosselProductSourceOuterData IsYes ordinarySize φ q Ldeg θ epsOut ν

/--
Source-indexed fixed-alphabet Unique Games output from the Mossel product route.

The analytic input is the completed Mossel/product-overlap theorem.  The
source-indexed outer family is the external PCP/list-soundness input.  The
construction uses the `ε/2` native slack to meet the strict completeness field
of `LongCodeCompressedUGGapOutput`.
-/
def mosselProduct_sourceFixedAlphabetOutputFamily
    {Source : Type u} {IsYes : Source → Prop} {ordinarySize : Source → ℕ}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductSourceOuterListSoundnessFamily IsYes ordinarySize) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes ordinarySize ε δ := by
  let εNative : ℝ := ε / 2
  let α : ℝ := mosselProductAlphaForEpsilon εNative
  let δ0 : ℝ := mosselProductSoundnessScale δ
  let epsOut : ℝ := εNative / 4
  let η : ℝ := δ0 / 4
  let ν : ℝ := δ0 / 2
  have hεNative_pos : 0 < εNative := by
    dsimp [εNative]
    linarith
  have hα_pos : 0 < α := by
    simpa [α] using mosselProductAlphaForEpsilon_pos hεNative_pos
  have hα_lt_one : α < 1 := by
    simpa [α] using mosselProductAlphaForEpsilon_lt_one εNative
  have hα_bounds : 0 < α ∧ α < 1 := ⟨hα_pos, hα_lt_one⟩
  have hδ0_pos : 0 < δ0 := by
    simpa [δ0] using mosselProductSoundnessScale_pos hδ
  have hδ0_le_target : δ0 ≤ δ := by
    simpa [δ0] using mosselProductSoundnessScale_le_target δ
  have hδ0_le_one : δ0 ≤ 1 := by
    simpa [δ0] using mosselProductSoundnessScale_le_one δ
  have hqExists :
      ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ) ^ (-(α / (2 - α))) ≤ δ0 / 4 :=
    exists_q_rhoOfAlpha_powerBenchmark_le_quarter_delta
      (α := α) (δ := δ0) hα_bounds hδ0_pos
  let q : ℕ := Classical.choose hqExists
  have hqSpec : 2 ≤ q ∧ (q : ℝ) ^ (-(α / (2 - α))) ≤ δ0 / 4 := by
    simpa [q] using Classical.choose_spec hqExists
  have hq : 2 ≤ q := hqSpec.1
  have hpow : (q : ℝ) ^ (-(α / (2 - α))) ≤ δ0 / 4 := hqSpec.2
  have hq0 : NeZero q := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < 2) hq)⟩
  letI : NeZero q := hq0
  let ρ : ℝ := longCodeRhoOfAlpha α
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα_pos, le_of_lt hα_lt_one⟩
  have hρ_unit : 0 ≤ ρ ∧ ρ ≤ 1 := by
    simpa [ρ] using longCodeRhoOfAlpha_unitInterval hα_unit
  have hρ_strict : 0 < ρ ∧ ρ < 1 := by
    simpa [ρ] using longCodeRhoOfAlpha_pos_lt_one hα_bounds
  have hη_pos : 0 < η := by
    dsimp [η]
    linarith
  have hη_le_quarter : η ≤ δ0 / 4 := by
    rfl
  have H : Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ :=
    Hanalytic q ρ
  have hlocalExists :
      ∃ L : ℕ, ∃ θ : ℝ,
        0 < θ ∧
          LongCodeInfluenceListLocalSoundness q ρ
            ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) L θ :=
    Invariance.Mossel.influenceListLocalSoundness_of_partitionProductOverlap
      (q := q) (ρ := ρ) (η := η) H hρ_unit hη_pos
  let Ldeg : ℕ := Classical.choose hlocalExists
  have hθExists :
      ∃ θ : ℝ,
        0 < θ ∧
          LongCodeInfluenceListLocalSoundness q ρ
            ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) Ldeg θ := by
    simpa [Ldeg] using Classical.choose_spec hlocalExists
  let θ : ℝ := Classical.choose hθExists
  have hθLocal :
      0 < θ ∧
        LongCodeInfluenceListLocalSoundness q ρ
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) Ldeg θ := by
    simpa [θ] using Classical.choose_spec hθExists
  have hθ : 0 < θ := hθLocal.1
  have hlocal :
      LongCodeInfluenceListLocalSoundness q ρ
        ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) Ldeg θ := hθLocal.2
  have hepsOut_nonneg : 0 ≤ epsOut := by
    dsimp [epsOut, εNative]
    linarith
  have hν_nonneg : 0 ≤ ν := by
    dsimp [ν]
    linarith
  let output : ∀ φ : Source, LongCodeCompressedUGGapOutput (IsYes φ) ε δ := by
    intro φ
    let D :=
      Houter.outerData φ (q := q) (Ldeg := Ldeg) (θ := θ)
        (epsOut := epsOut) (ν := ν) hθ hepsOut_nonneg hν_nonneg
    letI : NeZero D.R := D.hR
    exact D.G.nativeCanonicalCompressedUGGapOutput_of_halfSlack
      (q := q) (ρ := ρ) (ε := ε) (δ := δ) hε hρ_unit
      (by
        intro hyes
        rcases D.completeness hyes with ⟨lab, houterComplete⟩
        let F := D.G.dictatorProofFamily (q := q) lab
        refine ⟨D.G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F, ?_⟩
        have hdict :=
          D.G.dictator_foldedInnerValue_ge_one_sub_losses
            (q := q) (ρ := ρ) hρ_unit hepsOut_nonneg lab houterComplete
        have hloss_le_alpha :
            longCodeDictatorCompletenessLoss q ρ ≤ α := by
          rw [show ρ = longCodeRhoOfAlpha α by rfl]
          rw [longCodeDictatorCompletenessLoss_rhoOfAlpha_eq]
          have hinv_nonneg : 0 ≤ (1 : ℝ) / q := by positivity
          have hfactor_le_one : 1 - (1 : ℝ) / q ≤ 1 := by linarith
          exact mul_le_of_le_one_right hα_pos.le hfactor_le_one
        have hα_le_quarter : α ≤ εNative / 4 := by
          simpa [α] using mosselProductAlphaForEpsilon_le_quarter εNative
        have hsum :
            epsOut + longCodeDictatorCompletenessLoss q ρ ≤ ε / 2 := by
          have hα_le_eighth : α ≤ ε / 8 := by
            dsimp [εNative] at hα_le_quarter
            linarith
          dsimp [epsOut, εNative]
          linarith
        have htarget :
            1 - ε / 2 ≤ 1 - epsOut - longCodeDictatorCompletenessLoss q ρ := by
          linarith
        calc
          1 - ε / 2 ≤ 1 - epsOut - longCodeDictatorCompletenessLoss q ρ := htarget
          _ ≤ D.G.foldedInnerValue (q := q) ρ F := hdict
          _ =
              (D.G.nativeCanonicalFoldedPermutationUG (q := q) hρ_unit).val
                (D.G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F) := by
                exact (D.G.nativeCanonicalFoldedPermutationUG_value_of_foldedProofFamily
                  (q := q) hρ_unit F).symm)
      (by
        intro hno ℓ
        let F := D.G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ
        let τ : ℝ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η
        have hBench_delta :
            longCodeBorellPartitionBenchmark q ρ η ≤ δ0 / 2 := by
          simpa [ρ, η] using
            longCodeBorellPartitionBenchmark_rhoOfAlpha_le_delta_half
              q hq hα_bounds hpow hη_le_quarter
        have hτ_delta : τ ≤ δ0 / 2 := by
          simpa [τ, q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark]
            using hBench_delta
        have hBench_nonneg :
            0 ≤ longCodeBorellPartitionBenchmark q ρ η := by
          simpa [ρ] using
            longCodeBorellPartitionBenchmark_nonneg q
              (le_trans (by norm_num : 1 ≤ 2) hq) hρ_strict hη_pos.le
        have hτ_nonneg : 0 ≤ τ := by
          simpa [τ, q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark]
            using hBench_nonneg
        have hτ_le_one : τ ≤ 1 := by
          nlinarith
        have hF :
            D.G.foldedInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
          exact D.G.foldedInnerValue_le_of_listSound
            (q := q) (ρ := ρ) (τ := τ) (θ := θ) (ν := ν)
            (Ldeg := Ldeg) (N := D.N)
            hlocal (D.listSound hno) F hθ D.listBudget hτ_le_one
        have hmul : (1 - τ) * ν ≤ ν := by
          have hone_sub_le_one : 1 - τ ≤ 1 := by linarith
          exact mul_le_of_le_one_left hν_nonneg hone_sub_le_one
        have htarget0 : τ + (1 - τ) * ν ≤ δ0 := by
          dsimp [ν]
          nlinarith
        calc
          (D.G.nativeCanonicalFoldedPermutationUG (q := q) hρ_unit).val ℓ
              =
            D.G.foldedInnerValue (q := q) ρ F := by
              exact D.G.nativeCanonicalFoldedPermutationUG_value_eq_foldedInnerValue
                (q := q) hρ_unit ℓ
          _ ≤ τ + (1 - τ) * ν := hF
          _ ≤ δ0 := htarget0
          _ ≤ δ := hδ0_le_target)
  let family : LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ :=
    { output := output
      sizeBounds := by
        intro φ
        dsimp [output]
        let D :=
          Houter.outerData φ (q := q) (Ldeg := Ldeg) (θ := θ)
            (epsOut := epsOut) (ν := ν) hθ hepsOut_nonneg hν_nonneg
        let : NeZero D.R := D.hR
        apply D.G.nativeCanonicalCompressedUGGapOutput_of_halfSlack_sizeBounds
        · exact (D.G.card_nativeCanonicalFoldedVertex_le q).trans D.vertexOuterBudget
        · exact (le_of_eq (card_LongCodeValue q)).trans D.labelBudget
        · exact (le_of_eq (D.G.card_nativeFoldedEdge_eq q)).trans D.edgeOuterBudget }
  exact
    { family := family
      labelBound := q
      labelCardBound := by
        intro φ
        dsimp [family, output, PermutationOuter.nativeCanonicalCompressedUGGapOutput_of_halfSlack]
        exact le_of_eq (card_LongCodeValue q) }

end

end UniqueGames.ConstantRegime
