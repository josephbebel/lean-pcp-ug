import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.ListFromOrdinary
import UniqueGames.ConstantRegime.Reductions.FixedAlphabetUGC

/-!
# Parametric source packaging for the Mossel product route

The fixed-size source theorem in `MosselProductSourceFamily` assumes one source
size function works for every possible inner parameter request.  This file adds
the more realistic final packaging: the external outer family may choose its
size function after the Mossel parameters `q`, `Ldeg`, `theta`, and the target
outer soundness/completeness losses have been selected from `epsilon, delta`.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

universe u

noncomputable section

/-- Parameters selected by the Mossel/product-overlap source proof. -/
structure MosselProductSelectedParameters
    (ε δ : ℝ) where
  εNative : ℝ
  α : ℝ
  δ0 : ℝ
  epsOut : ℝ
  η : ℝ
  ν : ℝ
  q : ℕ
  hq0 : NeZero q
  hq : 2 ≤ q
  hpow : (q : ℝ) ^ (-(α / (2 - α))) ≤ δ0 / 4
  ρ : ℝ
  Ldeg : ℕ
  θ : ℝ
  hεNative_eq : εNative = ε / 2
  hα_bounds : 0 < α ∧ α < 1
  hα_le_quarter : α ≤ εNative / 4
  hδ0_pos : 0 < δ0
  hδ0_le_target : δ0 ≤ δ
  hδ0_le_one : δ0 ≤ 1
  hepsOut_eq : epsOut = εNative / 4
  hη_eq : η = δ0 / 4
  hν_eq : ν = δ0 / 2
  hρ_eq : ρ = longCodeRhoOfAlpha α
  hρ_unit : 0 ≤ ρ ∧ ρ ≤ 1
  hρ_strict : 0 < ρ ∧ ρ < 1
  hη_pos : 0 < η
  hη_le_quarter : η ≤ δ0 / 4
  hθ : 0 < θ
  hlocal :
    LongCodeInfluenceListLocalSoundness q ρ
      ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) Ldeg θ
  hepsOut_nonneg : 0 ≤ epsOut
  hν_nonneg : 0 ≤ ν

/-- Deterministic parameter selection used by the parametric source theorem. -/
def selectMosselProductParameters
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ) :
    MosselProductSelectedParameters ε δ := by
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
  have hα_le_quarter : α ≤ εNative / 4 := by
    simpa [α] using mosselProductAlphaForEpsilon_le_quarter εNative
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
  exact
    { εNative := εNative
      α := α
      δ0 := δ0
      epsOut := epsOut
      η := η
      ν := ν
      q := q
      hq0 := hq0
      hq := hq
      hpow := hpow
      ρ := ρ
      Ldeg := Ldeg
      θ := θ
      hεNative_eq := rfl
      hα_bounds := hα_bounds
      hα_le_quarter := hα_le_quarter
      hδ0_pos := hδ0_pos
      hδ0_le_target := hδ0_le_target
      hδ0_le_one := hδ0_le_one
      hepsOut_eq := rfl
      hη_eq := rfl
      hν_eq := rfl
      hρ_eq := rfl
      hρ_unit := hρ_unit
      hρ_strict := hρ_strict
      hη_pos := hη_pos
      hη_le_quarter := hη_le_quarter
      hθ := hθ
      hlocal := hlocal
      hepsOut_nonneg := hepsOut_nonneg
      hν_nonneg := hν_nonneg }

/--
External source-indexed outer list-soundness family with parameter-dependent
size.  This is weaker and more realistic than requiring one size function to
work for every possible inner-parameter request.
-/
structure MosselProductParametricOuterListSoundnessFamily
    {Source : Type u} (IsYes : Source → Prop) where
  size :
    ∀ {q : ℕ} [NeZero q], ℕ → ℝ → ℝ → ℝ →
      Source → ℕ
  outerData :
    ∀ (φ : Source) {q : ℕ} [NeZero q] (Ldeg : ℕ) (θ epsOut ν : ℝ),
      0 < θ →
      0 ≤ epsOut →
      0 ≤ ν →
        MosselProductSourceOuterData IsYes
          (size (q := q) Ldeg θ epsOut ν)
          φ q Ldeg θ epsOut ν

/-- The source-size function selected after the Mossel parameters are fixed. -/
def mosselProductParametricSizePositive
    {Source : Type u} {IsYes : Source → Prop}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductParametricOuterListSoundnessFamily IsYes) :
    Source → ℕ := by
  let params := selectMosselProductParameters hε hδ Hanalytic
  letI : NeZero params.q := params.hq0
  exact Houter.size (q := params.q) params.Ldeg params.θ params.epsOut params.ν

/-- Total size function for the final theorem; only the positive branch is used by `output`. -/
def mosselProductParametricSize
    {Source : Type u} {IsYes : Source → Prop}
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductParametricOuterListSoundnessFamily IsYes)
    (ε δ : ℝ) : Source → ℕ :=
  if hε : 0 < ε then
    if hδ : 0 < δ then
      mosselProductParametricSizePositive hε hδ Hanalytic Houter
    else
      fun _ => 0
  else
    fun _ => 0

/-- Source-indexed fixed-alphabet output for already selected positive `epsilon, delta`. -/
def mosselProduct_parametricSourceFixedAlphabetOutputFamily
    {Source : Type u} {IsYes : Source → Prop}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductParametricOuterListSoundnessFamily IsYes) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes
      (mosselProductParametricSizePositive hε hδ Hanalytic Houter) ε δ := by
  let params := selectMosselProductParameters hε hδ Hanalytic
  letI : NeZero params.q := params.hq0
  dsimp [mosselProductParametricSizePositive]
  change
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes
      (Houter.size (q := params.q) params.Ldeg params.θ params.epsOut params.ν) ε δ
  let output : ∀ φ : Source, LongCodeCompressedUGGapOutput (IsYes φ) ε δ := by
    intro φ
    let D :=
      Houter.outerData φ (q := params.q) params.Ldeg params.θ params.epsOut params.ν
        params.hθ params.hepsOut_nonneg params.hν_nonneg
    letI : NeZero D.R := D.hR
    exact D.G.nativeCanonicalCompressedUGGapOutput_of_halfSlack
      (q := params.q) (ρ := params.ρ) (ε := ε) (δ := δ) hε params.hρ_unit
      (by
        intro hyes
        rcases D.completeness hyes with ⟨lab, houterComplete⟩
        let F := D.G.dictatorProofFamily (q := params.q) lab
        refine ⟨D.G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := params.q) F, ?_⟩
        have hdict :=
          D.G.dictator_foldedInnerValue_ge_one_sub_losses
            (q := params.q) (ρ := params.ρ) params.hρ_unit params.hepsOut_nonneg
            lab houterComplete
        have hloss_le_alpha :
            longCodeDictatorCompletenessLoss params.q params.ρ ≤ params.α := by
          rw [params.hρ_eq]
          rw [longCodeDictatorCompletenessLoss_rhoOfAlpha_eq]
          have hinv_nonneg : 0 ≤ (1 : ℝ) / params.q := by positivity
          have hfactor_le_one : 1 - (1 : ℝ) / params.q ≤ 1 := by linarith
          exact mul_le_of_le_one_right params.hα_bounds.1.le hfactor_le_one
        have hα_le_eighth : params.α ≤ ε / 8 := by
          have h := params.hα_le_quarter
          rw [params.hεNative_eq] at h
          linarith
        have hepsOut_eq_eighth : params.epsOut = ε / 8 := by
          rw [params.hepsOut_eq, params.hεNative_eq]
          ring
        have hsum :
            params.epsOut + longCodeDictatorCompletenessLoss params.q params.ρ ≤ ε / 2 := by
          rw [hepsOut_eq_eighth]
          linarith
        have htarget :
            1 - ε / 2 ≤ 1 - params.epsOut -
              longCodeDictatorCompletenessLoss params.q params.ρ := by
          linarith
        calc
          1 - ε / 2 ≤ 1 - params.epsOut -
              longCodeDictatorCompletenessLoss params.q params.ρ := htarget
          _ ≤ D.G.foldedInnerValue (q := params.q) params.ρ F := hdict
          _ =
              (D.G.nativeCanonicalFoldedPermutationUG (q := params.q) params.hρ_unit).val
                (D.G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling
                  (q := params.q) F) := by
                exact (D.G.nativeCanonicalFoldedPermutationUG_value_of_foldedProofFamily
                  (q := params.q) params.hρ_unit F).symm)
      (by
        intro hno ℓ
        let F := D.G.nativeCanonicalFoldedUGLabelingToProofFamily (q := params.q) ℓ
        let τ : ℝ :=
          (params.q : ℝ) * borellJ (1 / params.q) (1 / params.q) params.ρ +
            params.η
        have hBench_delta :
            longCodeBorellPartitionBenchmark params.q params.ρ params.η ≤
              params.δ0 / 2 := by
          simpa [params.hρ_eq] using
            longCodeBorellPartitionBenchmark_rhoOfAlpha_le_delta_half
              params.q params.hq params.hα_bounds params.hpow params.hη_le_quarter
        have hτ_delta : τ ≤ params.δ0 / 2 := by
          simpa [τ, q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark]
            using hBench_delta
        have hBench_nonneg :
            0 ≤ longCodeBorellPartitionBenchmark params.q params.ρ params.η := by
          simpa [params.hρ_eq] using
            longCodeBorellPartitionBenchmark_nonneg params.q
              (le_trans (by norm_num : 1 ≤ 2) params.hq)
              params.hρ_strict params.hη_pos.le
        have hτ_nonneg : 0 ≤ τ := by
          simpa [τ, q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark]
            using hBench_nonneg
        have hτ_le_one : τ ≤ 1 := by
          nlinarith [hτ_delta, params.hδ0_le_one]
        have hF :
            D.G.foldedInnerValue (q := params.q) params.ρ F ≤
              τ + (1 - τ) * params.ν := by
          exact D.G.foldedInnerValue_le_of_listSound
            (q := params.q) (ρ := params.ρ) (τ := τ) (θ := params.θ)
            (ν := params.ν) (Ldeg := params.Ldeg) (N := D.N)
            params.hlocal (D.listSound hno) F params.hθ D.listBudget hτ_le_one
        have htarget0 : τ + (1 - τ) * params.ν ≤ params.δ0 := by
          rw [params.hν_eq]
          nlinarith [hτ_delta, hτ_nonneg, params.hδ0_le_one]
        calc
          (D.G.nativeCanonicalFoldedPermutationUG (q := params.q) params.hρ_unit).val ℓ
              =
            D.G.foldedInnerValue (q := params.q) params.ρ F := by
              exact D.G.nativeCanonicalFoldedPermutationUG_value_eq_foldedInnerValue
                (q := params.q) params.hρ_unit ℓ
          _ ≤ τ + (1 - τ) * params.ν := hF
          _ ≤ params.δ0 := htarget0
          _ ≤ δ := params.hδ0_le_target)
  let family :
      LongCodeCompressedUGGapOutputFamily IsYes
        (Houter.size (q := params.q) params.Ldeg params.θ params.epsOut params.ν) ε δ :=
    { output := output
      sizeBounds := by
        intro φ
        dsimp [output]
        let D :=
          Houter.outerData φ (q := params.q) params.Ldeg params.θ params.epsOut
            params.ν params.hθ params.hepsOut_nonneg params.hν_nonneg
        let : NeZero D.R := D.hR
        apply D.G.nativeCanonicalCompressedUGGapOutput_of_halfSlack_sizeBounds
        · exact (D.G.card_nativeCanonicalFoldedVertex_le params.q).trans D.vertexOuterBudget
        · exact (le_of_eq (card_LongCodeValue params.q)).trans D.labelBudget
        · exact (le_of_eq (D.G.card_nativeFoldedEdge_eq params.q)).trans D.edgeOuterBudget }
  exact
    { family := family
      labelBound := params.q
      labelCardBound := by
        intro φ
        dsimp [family, output, PermutationOuter.nativeCanonicalCompressedUGGapOutput_of_halfSlack]
        exact le_of_eq (card_LongCodeValue params.q) }

/--
Final fixed-alphabet source theorem from the parametric Mossel/product external
list-soundness family.
-/
def mosselProduct_parametricSourceFixedAlphabetUGCTheorem
    {Source : Type u} {IsYes : Source → Prop}
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductParametricOuterListSoundnessFamily IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes where
  size := mosselProductParametricSize Hanalytic Houter
  output := by
    intro ε δ hε hδ
    simpa [mosselProductParametricSize, hε, hδ] using
      mosselProduct_parametricSourceFixedAlphabetOutputFamily
        (Source := Source) (IsYes := IsYes)
        hε hδ Hanalytic Houter

/--
Source-indexed ordinary-soundness outer data.  The `soundBudget` field is the
`N^2 s ≤ ν` inequality needed by `PermutationOuter.listSound_of_sound`.
-/
structure MosselProductSourceOuterOrdinaryData
    {Source : Type u} (IsYes : Source → Prop) (ordinarySize : Source → ℕ)
    (φ : Source) (q : ℕ) [NeZero q] (Ldeg : ℕ) (θ epsOut ν : ℝ) where
  R : ℕ
  hR : NeZero R
  G : @PermutationOuter.{0, 0} R hR
  N : ℕ
  hN : 0 < N
  s : ℝ
  completeness :
    IsYes φ → ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab
  sound :
    ¬ IsYes φ → G.Sound s
  loopFree :
    G.LoopFree
  soundBudget :
    (N : ℝ) ^ 2 * s ≤ ν
  listBudget :
    ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ)
  vertexOuterBudget :
    Fintype.card G.V * q ^ R ≤ ordinarySize φ
  edgeOuterBudget :
    Fintype.card G.E * q ^ R * q ^ R ≤ ordinarySize φ
  labelBudget :
    q ≤ ordinarySize φ

/-- Parametric external family that supplies ordinary soundness plus loop-freeness. -/
structure MosselProductParametricOuterOrdinarySoundnessFamily
    {Source : Type u} (IsYes : Source → Prop) where
  size :
    ∀ {q : ℕ} [NeZero q], ℕ → ℝ → ℝ → ℝ →
      Source → ℕ
  outerData :
    ∀ (φ : Source) {q : ℕ} [NeZero q] (Ldeg : ℕ) (θ epsOut ν : ℝ),
      0 < θ →
      0 ≤ epsOut →
      0 ≤ ν →
        MosselProductSourceOuterOrdinaryData IsYes
          (size (q := q) Ldeg θ epsOut ν)
          φ q Ldeg θ epsOut ν

namespace MosselProductParametricOuterOrdinarySoundnessFamily

variable {Source : Type u} {IsYes : Source → Prop}

/-- Convert ordinary outer soundness into the list-soundness family consumed by the Mossel route. -/
def toListSoundnessFamily
    (H : MosselProductParametricOuterOrdinarySoundnessFamily IsYes) :
    MosselProductParametricOuterListSoundnessFamily IsYes where
  size := H.size
  outerData := by
    intro φ q hq0 Ldeg θ epsOut ν hθ hepsOut hν
    let D :=
      H.outerData φ (q := q) Ldeg θ epsOut ν hθ hepsOut hν
    letI : NeZero D.R := D.hR
    exact
      { R := D.R
        hR := D.hR
        G := D.G
        N := D.N
        completeness := D.completeness
        listSound := by
          intro hno
          exact D.G.listSound_of_sound D.hN D.loopFree (D.sound hno) D.soundBudget
        listBudget := D.listBudget
        vertexOuterBudget := D.vertexOuterBudget
        edgeOuterBudget := D.edgeOuterBudget
        labelBudget := D.labelBudget }

end MosselProductParametricOuterOrdinarySoundnessFamily

/-- Final source theorem from an ordinary-soundness parametric outer family. -/
def mosselProduct_parametricOrdinarySourceFixedAlphabetUGCTheorem
    {Source : Type u} {IsYes : Source → Prop}
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductParametricOuterOrdinarySoundnessFamily IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  mosselProduct_parametricSourceFixedAlphabetUGCTheorem Hanalytic
    Houter.toListSoundnessFamily

end

end UniqueGames.ConstantRegime
