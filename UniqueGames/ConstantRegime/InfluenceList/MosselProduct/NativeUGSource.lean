import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.NativeUG

/-!
# Source-level native Unique Game packaging for the Mossel product route

`MosselProductSource` packages the external PCP/list-soundness input into a
folded-proof YES/NO theorem.  This file composes that theorem with the native
folded-query Unique Game bridge, producing an actual `Games.Unique.UG` instance with the
same YES/NO gap.
-/

namespace UniqueGames.ConstantRegime

universe u v w

noncomputable section

/--
There exists a concrete finite Unique Game with a requested YES/NO gap.

This proposition packages the actual `Games.Unique.UG` object together with the typeclass
data needed to evaluate its value.  It records only the final finite game and
its completeness/soundness bounds; size/polynomial metadata remains part of the
external PCP reduction.
-/
def NativeUniqueGameGap (ε δ : ℝ) : Prop :=
  ∃ V : Type u, ∃ Label : Type v, ∃ E : Type w,
    ∃ vFintype : Fintype V, ∃ eFintype : Fintype E,
      ∃ labelDecidableEq : DecidableEq Label,
        letI : Fintype V := vFintype
        letI : Fintype E := eFintype
        letI : DecidableEq Label := labelDecidableEq
        ∃ H : Games.Unique.UG V Label E,
          (∃ ℓ : V → Label, 1 - ε ≤ H.val ℓ) ∧
            ∀ ℓ : V → Label, H.val ℓ ≤ δ

section

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Native Unique Game form of the direct Mossel folded YES/NO gap for a fixed
permutation outer game.

This is the literal native-query version of
`exists_degree_threshold_mosselProduct_foldedGap`: the same degree and
threshold work after replacing folded proof families by assignments to the
canonical folded-query `Games.Unique.UG`.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_nativeUGGap
    {q : ℕ} [NeZero q] {ρ η ν epsOut : ℝ}
    (H : Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
          longCodeBorellPartitionBenchmark q ρ η ≤ 1 →
            (∃ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ) ∧
              ∀ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
                (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ
                  ≤
                longCodeBorellPartitionBenchmark q ρ η +
                  (1 - longCodeBorellPartitionBenchmark q ρ η) * ν := by
  rcases
      G.exists_degree_threshold_mosselProduct_foldedGap
        (q := q) (ρ := ρ) (η := η) (ν := ν) (epsOut := epsOut)
        H hρ hη hOuterComplete hepsOut with
    ⟨Ldeg, θ, hθ, hgap⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN hBench_le_one
  rcases hgap hListSound hN hBench_le_one with ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F, ?_⟩
    calc
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ G.foldedInnerValue (q := q) ρ F := hF
      _ =
          (G.nativeFoldedPermutationUG (q := q) hρ).val
            (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F) := by
            exact (G.nativeFoldedPermutationUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ
          =
        G.foldedInnerValue (q := q) ρ
          (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ) := by
          exact G.nativeFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ ℓ
      _ ≤
          longCodeBorellPartitionBenchmark q ρ η +
            (1 - longCodeBorellPartitionBenchmark q ρ η) * ν :=
          hno (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ)

/--
Canonical native Unique Game form of the direct Mossel folded YES/NO gap for a
fixed permutation outer game.

This is the fixed-outer, canonical-query version of
`exists_degree_threshold_mosselProduct_foldedGap`: the same degree and
threshold work after replacing folded proof families by assignments to concrete
canonical representatives `x 0 = 0`.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_nativeCanonicalUGGap
    {q : ℕ} [NeZero q] {ρ η ν epsOut : ℝ}
    (H : Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
          longCodeBorellPartitionBenchmark q ρ η ≤ 1 →
            (∃ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ) ∧
              ∀ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
                (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ
                  ≤
                longCodeBorellPartitionBenchmark q ρ η +
                  (1 - longCodeBorellPartitionBenchmark q ρ η) * ν := by
  rcases
      G.exists_degree_threshold_mosselProduct_foldedGap
        (q := q) (ρ := ρ) (η := η) (ν := ν) (epsOut := epsOut)
        H hρ hη hOuterComplete hepsOut with
    ⟨Ldeg, θ, hθ, hgap⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN hBench_le_one
  rcases hgap hListSound hN hBench_le_one with ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F, ?_⟩
    calc
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ G.foldedInnerValue (q := q) ρ F := hF
      _ =
          (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val
            (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F) := by
            exact (G.nativeCanonicalFoldedPermutationUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ
          =
        G.foldedInnerValue (q := q) ρ
          (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ) := by
          exact G.nativeCanonicalFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ ℓ
      _ ≤
          longCodeBorellPartitionBenchmark q ρ η +
            (1 - longCodeBorellPartitionBenchmark q ρ η) * ν :=
          hno (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ)

/--
Native Unique Game form of the actual-margin Mossel gap.  If the Borell
benchmark is at most `1 - γ` and the outer list soundness is at most `γ/2`,
then every native folded-query labeling has value at most `1 - γ/2`.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_nativeUGGap_actualMargin
    {q : ℕ} [NeZero q] {ρ η ν epsOut γ : ℝ}
    (H : Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hBenchNonneg : 0 ≤ longCodeBorellPartitionBenchmark q ρ η)
    (hBenchGap : longCodeBorellPartitionBenchmark q ρ η ≤ 1 - γ)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 2) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
            (∃ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ) ∧
              ∀ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
                (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ ≤ 1 - γ / 2 := by
  rcases
      G.exists_degree_threshold_mosselProduct_foldedGap_actualMargin
        (q := q) (ρ := ρ) (η := η) (ν := ν) (epsOut := epsOut) (γ := γ)
        H hρ hη hOuterComplete hepsOut hBenchNonneg hBenchGap hν_nonneg hν with
    ⟨Ldeg, θ, hθ, hgap⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN
  rcases hgap hListSound hN with ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F, ?_⟩
    calc
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ G.foldedInnerValue (q := q) ρ F := hF
      _ =
          (G.nativeFoldedPermutationUG (q := q) hρ).val
            (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F) := by
            exact (G.nativeFoldedPermutationUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ
          =
        G.foldedInnerValue (q := q) ρ
          (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ) := by
          exact G.nativeFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ ℓ
      _ ≤ 1 - γ / 2 :=
          hno (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ)

/--
Canonical native Unique Game form of the actual-margin Mossel gap.  If the
Borell benchmark is at most `1 - γ` and the outer list soundness is at most
`γ/2`, then every canonical folded-query labeling has value at most
`1 - γ/2`.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_nativeCanonicalUGGap_actualMargin
    {q : ℕ} [NeZero q] {ρ η ν epsOut γ : ℝ}
    (H : Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hBenchNonneg : 0 ≤ longCodeBorellPartitionBenchmark q ρ η)
    (hBenchGap : longCodeBorellPartitionBenchmark q ρ η ≤ 1 - γ)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 2) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
            (∃ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ) ∧
              ∀ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
                (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ
                  ≤ 1 - γ / 2 := by
  rcases
      G.exists_degree_threshold_mosselProduct_foldedGap_actualMargin
        (q := q) (ρ := ρ) (η := η) (ν := ν) (epsOut := epsOut) (γ := γ)
        H hρ hη hOuterComplete hepsOut hBenchNonneg hBenchGap hν_nonneg hν with
    ⟨Ldeg, θ, hθ, hgap⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN
  rcases hgap hListSound hN with ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F, ?_⟩
    calc
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ G.foldedInnerValue (q := q) ρ F := hF
      _ =
          (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val
            (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F) := by
            exact (G.nativeCanonicalFoldedPermutationUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ
          =
        G.foldedInnerValue (q := q) ρ
          (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ) := by
          exact G.nativeCanonicalFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ ℓ
      _ ≤ 1 - γ / 2 :=
          hno (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ)

/--
Native Unique Game form of the direct small-soundness Mossel folded gap for a
fixed permutation outer game.

This is the fixed-outer-game counterpart of the source-level theorem below:
after choosing the same degree and influence threshold as the folded theorem,
the canonical folded-query `Games.Unique.UG` has YES value at least `1 - epsFinal` and
NO value at most `δ`.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_nativeUGGap_rhoOfAlpha_smallSoundness
    {q : ℕ} [NeZero q] {α η ν epsOut epsFinal δ : ℝ}
    (H :
      Invariance.Mossel.ProductInfluenceGaussianBoundQary q (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hη_pos : 0 < η)
    (hη_delta : η ≤ δ / 4)
    (hpow : (q : ℝ) ^ (-(α / (2 - α))) ≤ δ / 4)
    (hOuterComplete :
      ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ δ / 2)
    (hδ_le_two : δ ≤ 2) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∃ hρ : 0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1,
          ∀ {N : ℕ},
            G.ListSound N ν →
            ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
              (∃ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
                1 - epsFinal
                  ≤
                (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ) ∧
                ∀ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
                  (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ ≤ δ := by
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ : 0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1 :=
    longCodeRhoOfAlpha_unitInterval hα_unit
  rcases
      G.exists_degree_threshold_mosselProduct_foldedGap_rhoOfAlpha_smallSoundness
        (q := q) (α := α) (η := η) (ν := ν) (epsOut := epsOut)
        (epsFinal := epsFinal) (δ := δ)
        H hq hα hη_pos hη_delta hpow hOuterComplete hepsOut
        hCompleteBudget hν_nonneg hν hδ_le_two with
    ⟨Ldeg, θ, hθ, hgap⟩
  refine ⟨Ldeg, θ, hθ, hρ, ?_⟩
  intro N hListSound hN
  rcases hgap hListSound hN with ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F, ?_⟩
    calc
      1 - epsFinal ≤
          G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F := hF
      _ =
          (G.nativeFoldedPermutationUG (q := q) hρ).val
            (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F) := by
            exact (G.nativeFoldedPermutationUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ
          =
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α)
          (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ) := by
          exact G.nativeFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ ℓ
      _ ≤ δ := hno (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ)

/--
Canonical native Unique Game form of the direct small-soundness Mossel folded
gap for a fixed permutation outer game.

This is the canonical-slice version of
`exists_degree_threshold_mosselProduct_nativeUGGap_rhoOfAlpha_smallSoundness`:
the vertices are concrete representatives `x 0 = 0`, while the value proof is
still by samplewise equality with the folded verifier.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_nativeCanonicalUGGap_rhoOfAlpha_smallSoundness
    {q : ℕ} [NeZero q] {α η ν epsOut epsFinal δ : ℝ}
    (H :
      Invariance.Mossel.ProductInfluenceGaussianBoundQary q (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hη_pos : 0 < η)
    (hη_delta : η ≤ δ / 4)
    (hpow : (q : ℝ) ^ (-(α / (2 - α))) ≤ δ / 4)
    (hOuterComplete :
      ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ δ / 2)
    (hδ_le_two : δ ≤ 2) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∃ hρ : 0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1,
          ∀ {N : ℕ},
            G.ListSound N ν →
            ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
              (∃ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
                1 - epsFinal
                  ≤
                (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ) ∧
                ∀ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
                  (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ ≤ δ := by
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ : 0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1 :=
    longCodeRhoOfAlpha_unitInterval hα_unit
  rcases
      G.exists_degree_threshold_mosselProduct_foldedGap_rhoOfAlpha_smallSoundness
        (q := q) (α := α) (η := η) (ν := ν) (epsOut := epsOut)
        (epsFinal := epsFinal) (δ := δ)
        H hq hα hη_pos hη_delta hpow hOuterComplete hepsOut
        hCompleteBudget hν_nonneg hν hδ_le_two with
    ⟨Ldeg, θ, hθ, hgap⟩
  refine ⟨Ldeg, θ, hθ, hρ, ?_⟩
  intro N hListSound hN
  rcases hgap hListSound hN with ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F, ?_⟩
    calc
      1 - epsFinal ≤
          G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F := hF
      _ =
          (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val
            (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F) := by
            exact (G.nativeCanonicalFoldedPermutationUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ
          =
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α)
          (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ) := by
          exact G.nativeCanonicalFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ ℓ
      _ ≤ δ := hno (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ)

end

/--
Source-level native Unique Game gap from Mossel's product-overlap theorem and
the external outer list-soundness family.

The theorem keeps the finite bookkeeping data (`q`, `R`, `G`, `N`, `Ldeg`,
`θ`) visible, and additionally returns the concrete unit-interval proof needed
to construct `G.nativeFoldedPermutationUG`.  The YES and NO conclusions are now
statements about native Unique Game labelings, not folded proof families.
-/
theorem exists_nativeFoldedPermutationUG_gap_of_mosselProduct_outerListSoundness
    {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductOuterListSoundnessFamily.{u, v}) :
    ∃ q : ℕ, ∃ hq0 : NeZero q, ∃ R : ℕ, ∃ hR : NeZero R,
      letI : NeZero q := hq0
      letI : NeZero R := hR
      ∃ G : PermutationOuter.{u, v} R, ∃ N : ℕ, ∃ Ldeg : ℕ, ∃ θ : ℝ,
        let ρ : ℝ := longCodeRhoOfAlpha (mosselProductAlphaForEpsilon ε)
        2 ≤ q ∧
          0 < θ ∧
            G.ListSound N (mosselProductSoundnessScale δ / 2) ∧
              ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) ∧
                ∃ hρ : 0 ≤ ρ ∧ ρ ≤ 1,
                  (∃ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
                    1 - ε ≤ (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ) ∧
                    ∀ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
                      (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ ≤ δ := by
  rcases
      exists_permutationOuter_foldedGap_of_mosselProduct_outerListSoundness
        (ε := ε) (δ := δ) hε hδ Hanalytic Houter with
    ⟨q, hq0, R, hR, G, N, Ldeg, θ, hq, hθ, hListSound, hN, hyes, hno⟩
  let : NeZero q := hq0
  let : NeZero R := hR
  let α : ℝ := mosselProductAlphaForEpsilon ε
  let ρ : ℝ := longCodeRhoOfAlpha α
  have hα_pos : 0 < α := by
    simpa [α] using mosselProductAlphaForEpsilon_pos hε
  have hα_lt_one : α < 1 := by
    simpa [α] using mosselProductAlphaForEpsilon_lt_one ε
  have hρ : 0 ≤ ρ ∧ ρ ≤ 1 := by
    dsimp [ρ]
    exact longCodeRhoOfAlpha_unitInterval ⟨le_of_lt hα_pos, le_of_lt hα_lt_one⟩
  refine ⟨q, hq0, R, hR, G, N, Ldeg, θ, hq, hθ, hListSound, hN, hρ, ?_, ?_⟩
  · rcases hyes with ⟨F, hF⟩
    refine ⟨G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F, ?_⟩
    calc
      1 - ε ≤ G.foldedInnerValue (q := q) ρ F := by
        simpa [ρ, α] using hF
      _ =
          (G.nativeFoldedPermutationUG (q := q) hρ).val
            (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F) := by
            exact (G.nativeFoldedPermutationUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ
          =
        G.foldedInnerValue (q := q) ρ
          (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ) := by
          exact G.nativeFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ ℓ
      _ ≤ δ := by
          simpa [ρ, α] using hno (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ)

/--
Source-level canonical-slice native Unique Game gap from Mossel's product-overlap
theorem and the external outer list-soundness family.

This is the same endpoint as `exists_nativeFoldedPermutationUG_gap...`, but its
native vertices use the concrete canonical representatives `x 0 = 0` rather
than quotient classes.
-/
theorem exists_nativeCanonicalFoldedPermutationUG_gap_of_mosselProduct_outerListSoundness
    {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductOuterListSoundnessFamily.{u, v}) :
    ∃ q : ℕ, ∃ hq0 : NeZero q, ∃ R : ℕ, ∃ hR : NeZero R,
      letI : NeZero q := hq0
      letI : NeZero R := hR
      ∃ G : PermutationOuter.{u, v} R, ∃ N : ℕ, ∃ Ldeg : ℕ, ∃ θ : ℝ,
        let ρ : ℝ := longCodeRhoOfAlpha (mosselProductAlphaForEpsilon ε)
        2 ≤ q ∧
          0 < θ ∧
            G.ListSound N (mosselProductSoundnessScale δ / 2) ∧
              ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) ∧
                ∃ hρ : 0 ≤ ρ ∧ ρ ≤ 1,
                  (∃ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
                    1 - ε ≤ (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ) ∧
                    ∀ ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q,
                      (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ ≤ δ := by
  rcases
      exists_permutationOuter_foldedGap_of_mosselProduct_outerListSoundness
        (ε := ε) (δ := δ) hε hδ Hanalytic Houter with
    ⟨q, hq0, R, hR, G, N, Ldeg, θ, hq, hθ, hListSound, hN, hyes, hno⟩
  let : NeZero q := hq0
  let : NeZero R := hR
  let α : ℝ := mosselProductAlphaForEpsilon ε
  let ρ : ℝ := longCodeRhoOfAlpha α
  have hα_pos : 0 < α := by
    simpa [α] using mosselProductAlphaForEpsilon_pos hε
  have hα_lt_one : α < 1 := by
    simpa [α] using mosselProductAlphaForEpsilon_lt_one ε
  have hρ : 0 ≤ ρ ∧ ρ ≤ 1 := by
    dsimp [ρ]
    exact longCodeRhoOfAlpha_unitInterval ⟨le_of_lt hα_pos, le_of_lt hα_lt_one⟩
  refine ⟨q, hq0, R, hR, G, N, Ldeg, θ, hq, hθ, hListSound, hN, hρ, ?_, ?_⟩
  · rcases hyes with ⟨F, hF⟩
    refine ⟨G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F, ?_⟩
    calc
      1 - ε ≤ G.foldedInnerValue (q := q) ρ F := by
        simpa [ρ, α] using hF
      _ =
          (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val
            (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F) := by
            exact (G.nativeCanonicalFoldedPermutationUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ
          =
        G.foldedInnerValue (q := q) ρ
          (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ) := by
          exact G.nativeCanonicalFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ ℓ
      _ ≤ δ := by
          simpa [ρ, α] using
            hno (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ)

/--
Fully packaged finite native Unique Game gap from Mossel's product-overlap route
and the external outer list-soundness family.

This is the endpoint form of the permutation-outer Mossel product route: for
every positive completeness and soundness target, the analytic input plus the
external outer-list-soundness reduction produce an actual finite `Games.Unique.UG` whose
YES value is at least `1 - ε` and whose NO value is at most `δ`.  The packaged
game uses canonical folded-query representatives as vertices.
-/
theorem nativeUniqueGameGap_of_mosselProduct_outerListSoundness
    {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductOuterListSoundnessFamily.{u, w}) :
    NativeUniqueGameGap.{u, 0, w} ε δ := by
  rcases
      exists_nativeCanonicalFoldedPermutationUG_gap_of_mosselProduct_outerListSoundness
        (ε := ε) (δ := δ) hε hδ Hanalytic Houter with
    ⟨q, hq0, R, hR, G, N, Ldeg, θ, hq, hθ, hListSound, hN, hρ, hyes, hno⟩
  let : NeZero q := hq0
  let : NeZero R := hR
  refine
    ⟨G.NativeCanonicalFoldedVertex q, LongCodeValue q, G.NativeFoldedEdge q,
      inferInstance, inferInstance, inferInstance,
      G.nativeCanonicalFoldedPermutationUG (q := q) hρ, ?_, ?_⟩
  · exact hyes
  · exact hno

end

end UniqueGames.ConstantRegime
