import Grassmann.Pseudorandom.NormalForm.FirstThreeCoordinates

/-!
# Fourth-row coefficient spaces

Part of the formalization of §5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). Everything is stated in *generated coordinates*:
the four row spaces are viewed inside `F2^d`, `d = fourRowSpaceDim A` the dimension of the span
they generate, through the factor maps `fourRowSpaceFactorMap A s`.

The file defines the map that sends the fourth row, written in form-(18) coefficient
coordinates, to its `a × y × z` part (the quotient used in Lemma 5.2), and the index type and
families of the Lemma 5.2 pullback completion. It proves the rank facts for the fourth-row
coefficient submodule, the existence of the seven-block pullback completion (Appendix Lemma A.2
applied to the `a × y × z` image, then lifted and completed by the kernel), and the §5.1 facts
about the three-wise blocks after the four-wise quotient on which these rest.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/--
The quotient-coordinate map of Lemma 5.2 in generated coordinates: take the fourth
row in form-(18) coefficient coordinates, forget the core variables, and split
the retained coordinates as `a × y × z`.
-/
noncomputable def NormalForm.Assembly.generatedFactorFourthA2ProjectionMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis →ₗ[F2]
      NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U :=
  ((NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).toLinearMap.comp
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U)).comp
    (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).subtype

/--
The image of `generatedFactorFourthA2ProjectionMap` is exactly the Appendix A.2
three-way quotient submodule of the fourth row.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ProjectionMap_range_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis) =
      NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U c.1, ?_, rfl⟩
    exact ⟨c.1, c.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

/--
Index type of the Lemma 5.2 pullback completion of the fourth row: the seven block indices
`Fin n₁, …, Fin n₇` together with `Fin (dim ker q)`, `q` the `a × y × z` projection map.
-/
abbrev NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) : Type :=
  FourCorrelation.Lemma52.SevenBlockIndex
      (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) ⊕
    Fin
      (Module.finrank F2
        (LinearMap.ker (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)))

/-- The Lemma 5.2 pullback-completion index has `n₁ + ⋯ + n₇ + dim ker q` elements. -/
theorem NormalForm.Assembly.generatedFactor_fourthPullbackIndex_card
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) :
    Fintype.card
        (NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) =
      n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ +
        Module.finrank F2
          (LinearMap.ker (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) := by
  simp [NormalForm.Assembly.GeneratedFactorFourthPullbackIndex,
    FourCorrelation.Lemma52.SevenBlockIndex, Nat.add_assoc]

/--
The coefficient family of the fourth-row pullback completion: the lifts `lift` of the seven
Appendix A.2 blocks followed by the kernel vectors `kernel`, all in the fourth-row form-(18)
coefficient submodule, viewed in the coefficient space.
-/
noncomputable def NormalForm.Assembly.generatedFactorFourthPullbackCoefficientFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (lift :
      FourCorrelation.Lemma52.SevenBlockIndex
          (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (kernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
    NormalForm.Assembly.GeneratedFactorFourthPullbackIndex A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U :=
  fun s =>
    ((Sum.elim lift kernel s :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
        NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U)

/--
The fourth-row vectors obtained by applying the form-(18) coefficient map to the
pullback-completion coefficient family.
-/
noncomputable def NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (lift :
      FourCorrelation.Lemma52.SevenBlockIndex
          (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (kernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
    NormalForm.Assembly.GeneratedFactorFourthPullbackIndex A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  fun s =>
    NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap A hPairDis
      (NormalForm.Assembly.generatedFactorFourthPullbackCoefficientFamily
        A hPairDis lift kernel s)

/--
Moving the fourth-row submodule into generated form-(18) coefficients preserves
its rank.
-/
theorem NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U) := by
  exact LinearEquiv.finrank_map_eq
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis A hPairDis).repr
    (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U)

/--
The §5.3 Appendix A.2 quotient image has rank at most that of the fourth-row coefficient
submodule before the core variables are quotiented away.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2CoefficientSubmodule_finrank_le
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis) ≤
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) := by
  exact Submodule.finrank_map_le
    (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U)
    (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)

/--
Passing from retained `a,y,z` coefficients to the explicit three-way product
does not change the rank of the fourth-row Section 5.3 quotient image.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis) := by
  exact LinearEquiv.finrank_map_eq
    (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U)
    (NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis)

/--
The fourth-row Section 5.3 quotient image cannot have rank larger than the
number of retained `a,y,z` variables.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_le_a2VariableCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) ≤
      NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard A U := by
  calc
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) ≤
        Module.finrank F2 (NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U) :=
      Submodule.finrank_le (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    _ = NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard A U :=
      NormalForm.Assembly.generatedFactor_firstThreeA2ThreeWaySpace_finrank_eq_card A U

/--
Appendix Lemma A.2 for the fourth row (§5.3, generated coordinates): the three-way quotient
image of the fourth row is spanned by a seven-block family
`AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇` whose `a`-, `y`- and
`z`-families are linearly independent, with each `σ₄ j` in the span of `y₁, y₅`, and its rank
is `n₁ + ⋯ + n₇`.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_exists_fin_sevenBlockFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
      ∃ (a₁ : Fin n₁ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
        (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
        (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)),
      ∃ (a₂ : Fin n₂ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
        (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2)),
      ∃ (a₃ : Fin n₃ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
        (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)),
      ∃ (a₄ : Fin n₄ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
        (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2)),
      ∃ (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
        (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)),
      ∃ (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
        (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)),
        LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄) ∧
          LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆) ∧
            LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇) ∧
              (∀ j,
                σ₄ j ∈ Submodule.span F2 (Set.range (Sum.elim y₁ y₅))) ∧
                Submodule.span F2
                    (Set.range
                      (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃
                        a₄ σ₄ y₅ z₅ y₆ z₇)) =
                  NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis ∧
                  Module.finrank F2
                      (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) =
                    n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ := by
  rcases AppendixA2.exists_fin_sevenBlockFamily
      (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) with
    ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
      y₅, z₅, y₆, z₇, hA, hY, hZ, hσ, hspan⟩
  refine ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
    y₅, z₅, y₆, z₇, hA, hY, hZ, hσ, hspan, ?_⟩
  have hfin :=
    AppendixA2.sevenBlockSpan_finrank_eq
      (R := F2) a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ
  rw [hspan] at hfin
  simpa using hfin

/--
The Lemma 5.2 pullback completion of the fourth row (generated coordinates).

Given seven blocks spanning the fourth-row `a × y × z` image with linearly independent `a`-,
`y`- and `z`-families, there are lifts of the blocks to the form-(18) coefficient submodule `W`
and kernel vectors of the projection `q` such that together they form a basis of `W`; hence
`dim W = n₁ + ⋯ + n₇ + dim ker q`.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2_exists_sevenBlockPullbackCompletion
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    let W := NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis
    let q := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
    ∃ lift :
        FourCorrelation.Lemma52.SevenBlockIndex
          (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) → W,
      ∃ kernel : Fin (Module.finrank F2 (LinearMap.ker q)) → W,
        q ∘ lift =
          AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇ ∧
          LinearIndependent F2
            (fun s :
                FourCorrelation.Lemma52.SevenBlockIndex
                    (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆)
                    (Fin n₇) ⊕ Fin (Module.finrank F2 (LinearMap.ker q)) =>
              ((Sum.elim lift kernel s : W) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U)) ∧
            Submodule.span F2
                (Set.range fun s :
                    FourCorrelation.Lemma52.SevenBlockIndex
                        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆)
                        (Fin n₇) ⊕ Fin (Module.finrank F2 (LinearMap.ker q)) =>
                  ((Sum.elim lift kernel s : W) :
                    NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U)) =
              W ∧
              Module.finrank F2 W =
                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ +
                  Module.finrank F2 (LinearMap.ker q) := by
  classical
  dsimp only
  let W := NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis
  let q := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
  have hrange :
      LinearMap.range q =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis := by
    dsimp [q]
    exact NormalForm.Assembly.generatedFactor_fourthA2ProjectionMap_range_eq A hPairDis
  have hspanRange :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        LinearMap.range q := by
    rw [hrange]
    exact hspan
  have hWFinite : FiniteDimensional F2 W := by
    dsimp [W]
    infer_instance
  let : AddCommGroup (↥W) := inferInstance
  let : Module F2 (↥W) := inferInstance
  let : FiniteDimensional F2 W := hWFinite
  have hKernelFinite : FiniteDimensional F2 (LinearMap.ker q) :=
    Submodule.finiteDimensional_of_le (V := ↥W) (S₂ := ⊤)
      (show LinearMap.ker q ≤ (⊤ : Submodule F2 (↥W)) from le_top)
  let : FiniteDimensional F2 (LinearMap.ker q) := hKernelFinite
  rcases FourCorrelation.Lemma52.exists_sevenBlockPullbackCompletion_ambient_basis
      (W := W) (q := q) a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
      hspanRange hA hY hZ with
    ⟨lift, hlift, hLI, hspanW, hfin⟩
  refine ⟨lift, linearMapKernelBasisInclusion q, hlift, hLI, hspanW, ?_⟩
  simpa [Nat.add_assoc] using hfin

/--
Mapping the fourth-row coefficient submodule through the form-(18) coefficient map
recovers the fourth rowspace, provided that rowspace lies in the span of the form-(18)
variables (`hFourth`).
-/
theorem NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_map_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hFourth :
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
    (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).map
        (NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap A hPairDis) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule] at hc
    rcases hc with ⟨y, hy, rfl⟩
    change
      (((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis A hPairDis).repr.symm
          ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis A hPairDis).repr y) :
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
          (((Fin (fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) ∈
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3
    simp
    exact hy
  · intro hx
    let y : NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U :=
      ⟨x, hFourth hx⟩
    have hy :
        y ∈ NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U := by
      exact hx
    refine ⟨
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
        A hPairDis).repr y, ?_, ?_⟩
    · change
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
          A hPairDis).repr y ∈
          (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U).map
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
              A hPairDis).repr.toLinearMap
      exact ⟨y, hy, rfl⟩
    · simp [NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap, y]

/--
If a family spans the fourth-row form-(18) coefficient submodule, then evaluating
those coefficients spans the fourth quotient rowspace.
-/
theorem NormalForm.Assembly.generatedFactor_fourthForm18PullbackFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {ι : Type*}
    (T : ι → NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hFourth :
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)
    (hspanW :
      Submodule.span F2
          (Set.range fun s : ι =>
            ((T s :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U)) =
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
    Submodule.span F2
        (Set.range fun s : ι =>
          NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap A hPairDis
            ((T s :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U)) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 := by
  let coeffMap := NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap A hPairDis
  have hmapSpan :
      Submodule.span F2
          (Set.range fun s : ι =>
            coeffMap
              ((T s :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
                  NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U)) =
        (Submodule.span F2
            (Set.range fun s : ι =>
              ((T s :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
                  NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U))).map
          coeffMap := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨
        ((T s :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U),
        ⟨s, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨s, hy⟩, rfl⟩
      rw [← hy]
      exact ⟨s, rfl⟩
  rw [hmapSpan, hspanW]
  exact NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_map_eq
    A hPairDis hFourth

/--
Evaluating a fourth-row pullback-completion coefficient family through the
generated form-(18) coefficient map preserves linear independence.
-/
theorem NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (lift :
      FourCorrelation.Lemma52.SevenBlockIndex
          (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (kernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hLI :
      LinearIndependent F2
        (NormalForm.Assembly.generatedFactorFourthPullbackCoefficientFamily
          A hPairDis lift kernel)) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
        A hPairDis lift kernel) := by
  let coeffMap := NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap A hPairDis
  have hcoeff :
      Function.Injective coeffMap := by
    dsimp [coeffMap]
    exact NormalForm.Assembly.generatedFactor_firstThreeForm18CoefficientMap_injective
      A hPairDis
  change LinearIndependent F2
    (⇑coeffMap ∘
      NormalForm.Assembly.generatedFactorFourthPullbackCoefficientFamily
        A hPairDis lift kernel)
  exact LinearIndependent.map' (R := F2)
    (v := NormalForm.Assembly.generatedFactorFourthPullbackCoefficientFamily
      A hPairDis lift kernel)
    hLI (f := coeffMap) (LinearMap.ker_eq_bot.mpr hcoeff)

/--
If the fourth-row pullback-completion coefficient family spans the fourth
coefficient submodule, then its evaluated row vectors span the fourth quotient rowspace.
-/
theorem NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (lift :
      FourCorrelation.Lemma52.SevenBlockIndex
          (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (kernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hFourth :
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)
    (hspanW :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackCoefficientFamily
              A hPairDis lift kernel)) =
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
            A hPairDis lift kernel)) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 := by
  let T :
      NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis :=
    Sum.elim lift kernel
  change Submodule.span F2
      (Set.range
        (fun s =>
          NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap A hPairDis
            (T s))) =
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3
  exact NormalForm.Assembly.generatedFactor_fourthForm18PullbackFamily_span_eq
    A hPairDis T hFourth hspanW

/--
If `U` is the Section 5.2 `a` complement completing the generated third row,
then the generated form-(18) variables span the first-three generated rowspace.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableSpan_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U =
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
  exact NormalForm.FirstThree.coreTailFullVariableFamily_span_firstThree
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    hUsup
    (Basis.ofVectorSpace F2 U)

/--
§5.1 in generated coordinates: after the four-wise quotient, each
three-wise block is disjoint from the rowspace that omits it.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseBlocks_disjoint_omitted {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Disjoint (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorThreewiseBlock0 A) ∧
      Disjoint (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorThreewiseBlock1 A) ∧
      Disjoint (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
        (NormalForm.Assembly.generatedFactorThreewiseBlock2 A) ∧
      Disjoint (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
        (NormalForm.Assembly.generatedFactorThreewiseBlock3 A) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  simpa [NormalForm.Assembly.generatedFactorThreewiseBlock0,
    NormalForm.Assembly.generatedFactorThreewiseBlock1,
    NormalForm.Assembly.generatedFactorThreewiseBlock2,
    NormalForm.Assembly.generatedFactorThreewiseBlock3] using
    NormalForm.Assembly.threewiseBlocks_disjoint_omitted_of_fourfold_eq_bot
      (K := F2)
      (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
      (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
      (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
      (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
      hfour

/--
§5.1 in generated coordinates: the three-wise blocks form an internal
direct sum after the four-wise quotient.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseBlocks_disjoint_tails {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Disjoint (NormalForm.Assembly.generatedFactorThreewiseBlock0 A)
        (NormalForm.Assembly.generatedFactorThreewiseBlock1 A ⊔
          (NormalForm.Assembly.generatedFactorThreewiseBlock2 A ⊔
            NormalForm.Assembly.generatedFactorThreewiseBlock3 A)) ∧
      Disjoint (NormalForm.Assembly.generatedFactorThreewiseBlock1 A)
        (NormalForm.Assembly.generatedFactorThreewiseBlock2 A ⊔
          NormalForm.Assembly.generatedFactorThreewiseBlock3 A) ∧
      Disjoint (NormalForm.Assembly.generatedFactorThreewiseBlock2 A)
        (NormalForm.Assembly.generatedFactorThreewiseBlock3 A) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  simpa [NormalForm.Assembly.generatedFactorThreewiseBlock0,
    NormalForm.Assembly.generatedFactorThreewiseBlock1,
    NormalForm.Assembly.generatedFactorThreewiseBlock2,
    NormalForm.Assembly.generatedFactorThreewiseBlock3] using
    NormalForm.Assembly.threewiseBlocks_disjoint_tails_of_fourfold_eq_bot
      (K := F2)
      (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
      (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
      (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
      (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
      hfour

/-- Rank additivity for the three-wise removed subspace in generated coordinates. -/
theorem NormalForm.Assembly.generatedFactor_threewiseRemovedSup_finrank_eq {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRemovedSup A) =
      Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock0 A) +
        Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock1 A) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock2 A) +
            Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock3 A) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  exact NormalForm.Assembly.threewiseRemovedSup_finrank_eq
    (K := F2)
    (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
    hfour

/--
§5.1 in generated coordinates: rank additivity of the three-wise removed parts of each row.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRowParts_finrank_eq {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow0Part A) =
        Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock1 A) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock2 A) +
            Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock3 A) ∧
      Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow1Part A) =
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock0 A) +
            Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock2 A) +
              Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock3 A) ∧
        Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow2Part A) =
            Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock0 A) +
              Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock1 A) +
                Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock3 A) ∧
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow3Part A) =
              Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock0 A) +
                Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock1 A) +
                  Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseBlock2 A) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  exact NormalForm.Assembly.threewiseRowParts_finrank_eq
    (K := F2)
    (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
    hfour

/--
In generated coordinates, the four row-local Section 5.1 removed parts count
the total three-wise removed subspace three times.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRowParts_total_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow0Part A) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow1Part A) +
        Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow2Part A) +
      Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow3Part A) =
        3 * Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRemovedSup A) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  exact NormalForm.Assembly.threewiseRowParts_total_finrank_eq
    (K := F2)
    (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
    hfour

/--
In generated coordinates, the total three-wise removed subspace meets each
quotient rowspace in exactly the part belonging to that row.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRemovedSup_inf_rows_eq {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.generatedFactorThreewiseRemovedSup A ⊓
          NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 =
        NormalForm.Assembly.generatedFactorThreewiseRow0Part A ∧
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A ⊓
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 =
          NormalForm.Assembly.generatedFactorThreewiseRow1Part A ∧
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A ⊓
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 =
          NormalForm.Assembly.generatedFactorThreewiseRow2Part A ∧
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A ⊓
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 =
          NormalForm.Assembly.generatedFactorThreewiseRow3Part A := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  simpa [NormalForm.Assembly.generatedFactorThreewiseRemovedSup,
    NormalForm.Assembly.generatedFactorThreewiseRow0Part,
    NormalForm.Assembly.generatedFactorThreewiseRow1Part,
    NormalForm.Assembly.generatedFactorThreewiseRow2Part,
    NormalForm.Assembly.generatedFactorThreewiseRow3Part] using
    NormalForm.Assembly.threewiseRemovedSup_inf_rows_eq
      (K := F2)
      (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
      (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
      (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
      (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
      hfour

/--
For each row `s`, quotienting the four-wise quotient rowspace by the sum `N` of all three-wise
removed blocks lowers its rank by exactly the rank of the row's removed part.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_finrank_splits
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    Module.finrank F2
          ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map
            N.mkQ) +
        Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow0Part A) =
      Module.finrank F2
        ↥(NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0) ∧
      Module.finrank F2
            ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map
              N.mkQ) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow1Part A) =
        Module.finrank F2
          ↥(NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) ∧
      Module.finrank F2
            ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map
              N.mkQ) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow2Part A) =
        Module.finrank F2
          ↥(NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) ∧
      Module.finrank F2
            ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map
              N.mkQ) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow3Part A) =
        Module.finrank F2
          ↥(NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  exact NormalForm.Assembly.threewiseRemovedSup_quotient_finrank_splits
    (K := F2)
    (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
    hfour

/--
Total rank count for the quotient by the sum `N` of all three-wise removed blocks: the four
quotient rowspaces' ranks after quotienting by `N`, plus `3 · dim N`, equal their ranks before.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_total_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    Module.finrank F2
              ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map
                N.mkQ) +
            Module.finrank F2
              ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map
                N.mkQ) +
          Module.finrank F2
            ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map
              N.mkQ) +
        Module.finrank F2
          ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map
            N.mkQ) +
      3 * Module.finrank F2 ↥N =
        Module.finrank F2
              ↥(NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0) +
            Module.finrank F2
              ↥(NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) +
          Module.finrank F2
            ↥(NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) +
        Module.finrank F2
          ↥(NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  exact NormalForm.Assembly.threewiseRemovedSup_quotient_total_finrank_eq
    (K := F2)
    (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
    hfour

/--
The four rowspaces still span the whole quotient space after quotienting by all §5.1
three-wise blocks.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_sup_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    ((((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map N.mkQ ⊔
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map N.mkQ) ⊔
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map N.mkQ) ⊔
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map N.mkQ) =
      ⊤ := by
  dsimp only
  exact submodule_four_sup_map_mkQ_eq_top_of_sup_eq_top
    (N := NormalForm.Assembly.generatedFactorThreewiseRemovedSup A)
    (NormalForm.Assembly.generatedFactor_fourwiseQuotient_sup_eq_top A)

/--
Ambient dimension count: the dimension of the quotient by the four-wise intersection and then by
all §5.1 three-wise removed blocks, plus the dimensions of those two subspaces, is
`fourRowSpaceDim A`.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_ambient_finrank_add_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    Module.finrank F2
          (((Fin (fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸ N) +
        Module.finrank F2 N +
      Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        fourRowSpaceDim A := by
  dsimp only
  have hthree :=
    submodule_quotient_finrank_add_finrank_eq
      (N := NormalForm.Assembly.generatedFactorThreewiseRemovedSup A)
  have hfour :=
    NormalForm.Assembly.generatedFactor_fourwiseQuotient_ambient_finrank_add_eq A
  omega

/-- Every factor rowspace in generated coordinates has dimension `i`. -/
theorem NormalForm.Assembly.generatedFactorRowSpace_finrank {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Module.finrank F2 (NormalForm.Assembly.generatedFactorRowSpace A s) = i := by
  change Module.finrank F2 (fourRowSpaceFactorMap A s).rowSpace = i
  simpa using finrank_rowSpace (fourRowSpaceFactorMap A s)


end

end Grassmann.Pseudorandom
