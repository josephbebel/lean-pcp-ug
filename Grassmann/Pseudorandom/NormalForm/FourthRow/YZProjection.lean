import Grassmann.Pseudorandom.NormalForm.FourthRow.AProjection

/-!
# The fourth-row `y`/`z`-projections

Part of §5.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006): the `y`- and `z`-projections of the fourth row-space are onto the
full tail coordinate spaces, so they have bases indexed by the form-(18) `y`- and `z`-tails.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-! ## §5.3 fourth-row `y`/`z`-projection surjectivities

Besides the `Σ`-partition of the `a`-pivots, the §5.3 block relabeling uses a `Φ`-partition of
the `y`-tail index and a `Ψ`-partition of the `z`-tail index, produced by
`NormalForm.BlockBridge.exists_phiPartition`/`_psiPartition` from a `Module.Basis` of
the fourth row-space's `y`-projection `W.map threeWayY` or `z`-projection
`W.map threeWayZ`.  For the full `y`/`z`-tail index to index that basis, the
projection must be surjective, the `Φ`/`Ψ` analogues of the `a`-case:
`W.map threeWayY = ⊤` (`Y ⊆ A ⊕ Z ⊕ W`) and
`W.map threeWayZ = ⊤` (`Z ⊆ A ⊕ Y ⊕ W`).

As in the `a`-case, the row-space content is the §5.1
normalization clause for the relevant row (`Q₀ ≤ Q₁ ⊔ Q₂ ⊔ Q₃` for `Y`,
`Q₁ ≤ Q₀ ⊔ Q₂ ⊔ Q₃` for `Z`), derived below from `hnormal`, followed by the
coefficient-spanning lift to the projection image.
-/

/--
**§5.3 `Y ⊆ A ⊕ Z ⊕ W`.**

The row-space form: `Q₀ ≤ Q₁ ⊔ Q₂ ⊔ Q₃` (first row contained in the span of the
other three).  It is the first clause of
`NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh` (the `Φ`-analogue of
`NormalForm.Assembly.generatedFactor_aComplement_le_otherThree`).
-/
theorem NormalForm.Assembly.generatedFactor_firstRow_le_otherThree
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ≤
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 :=
  (NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh A hnormal).1

/--
**§5.3 `Z ⊆ A ⊕ Y ⊕ W`.**

The row-space form: `Q₁ ≤ Q₀ ⊔ Q₂ ⊔ Q₃` (second row contained in the span of the
other three), the second clause of
`NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh` (the `Ψ`-analogue).
-/
theorem NormalForm.Assembly.generatedFactor_secondRow_le_otherThree
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ≤
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 :=
  (NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh A hnormal).2.1

/--
If `j` avoids `range g`, then the full-variable family vector `f j` lies in
`span (f '' (range g)ᶜ)`.
-/
theorem NormalForm.Assembly.generatedFactor_fullVariableFamily_mem_complementSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {κ : Type*}
    (g : κ → NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    {j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U}
    (hj : j ∉ Set.range g) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j ∈
      Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          (Set.range g)ᶜ) :=
  Submodule.subset_span (Set.mem_image_of_mem _ hj)

/--
Any subfamily `f ∘ h` of the full-variable family whose indices avoid
`range g` has span inside `span (f '' (range g)ᶜ)`.
-/
theorem NormalForm.Assembly.generatedFactor_subfamilySpan_le_complementSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {κ κ' : Type*}
    (g : κ → NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (h : κ' → NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hh : ∀ k', h k' ∉ Set.range g) :
    Submodule.span F2
        (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ∘ h)) ≤
      Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          (Set.range g)ᶜ) := by
  rw [Set.range_comp]
  apply Submodule.span_mono
  apply Set.image_mono
  rintro _ ⟨k', rfl⟩
  exact hh k'

/--
The `Φ`-inclusion at coefficient level: `Q₁ ⊔ Q₂` lies inside the span
of the full-variable family off the `y`-block.  The proof bounds the `a`-block,
interactive-core and `z`-tail subfamily spans and uses the `a`-complement choice `hUsup`.
-/
theorem NormalForm.Assembly.generatedFactor_secondSupThird_le_yComplementSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ≤
      Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          (Set.range (fun y : NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A =>
            Sum.inr (Sum.inr (Sum.inl y)) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))ᶜ) := by
  let gY : NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
    fun y => Sum.inr (Sum.inr (Sum.inl y))
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let Cc := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  -- `a`-block subfamily spans `U`.
  have hUle : U ≤ Submodule.span F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
        (Set.range gY)ᶜ) := le_trans
    (le_of_eq (span_submodule_basis_coe U (Basis.ofVectorSpace F2 U)).symm)
    (NormalForm.Assembly.generatedFactor_subfamilySpan_le_complementSpan A gY Sum.inl
      (fun a => by rintro ⟨y, h⟩; simp [gY] at h))
  -- interactive-core subfamily spans `Acore ⊔ Bcore`.
  have hCorele :
      NormalForm.FirstThree.firstInteractiveCore Q0 Q1 Cc ⊔
        NormalForm.FirstThree.secondInteractiveCore Q0 Q1 Cc ≤ Submodule.span F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
        (Set.range gY)ᶜ) := le_trans
    (le_of_eq (NormalForm.FirstThree.coreVariableFamily_span
        (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
        (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)).symm)
    (NormalForm.Assembly.generatedFactor_subfamilySpan_le_complementSpan A gY (Sum.inr ∘ Sum.inl)
      (fun c => by rintro ⟨y, h⟩; simp [gY, Function.comp] at h))
  -- `z`-tail subfamily spans `Z`.
  have hZle : NormalForm.FirstThree.secondTailComplement Q0 Q1 Cc ≤ Submodule.span F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
        (Set.range gY)ᶜ) := le_trans
    (le_of_eq (NormalForm.FirstThree.secondTailFamily_span Q0 Q1 Cc).symm)
    (NormalForm.Assembly.generatedFactor_subfamilySpan_le_complementSpan A gY
      (Sum.inr ∘ Sum.inr ∘ Sum.inr)
      (fun z => by rintro ⟨y, h⟩; simp [gY, Function.comp] at h))
  apply sup_le
  · -- Q₁ = Bcore ⊔ Z
    refine le_trans (le_of_eq
      (NormalForm.FirstThree.secondTailComplement_spec Q0 Q1 Cc).2.2.symm) ?_
    exact sup_le (le_trans le_sup_right hCorele) hZle
  · -- Q₂ = C ⊔ U
    refine le_trans (le_of_eq hUsup.symm) (sup_le ?_ hUle)
    exact le_trans
      (NormalForm.FirstThree.third_le_firstCore_sup_secondCore
        (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)) hCorele

/--
Common step of the §5.3 block surjectivities.  Given an injective block index `g`
into the form-(18) full-variable index, a submodule `P` contained in the span of the family
image off `range g`, and block vectors lying in `P ⊔ Q₃`, every coordinate pattern `x` is the
`g`-block of the `repr` of some fourth-row coefficient vector.
-/
theorem NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_blockSurjective_core
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {κ : Type}
    (g : κ → NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hg : Function.Injective g)
    (P : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (hPimg : P ≤ Submodule.span F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
        (Set.range g)ᶜ))
    (hblk : ∀ k,
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U (g k) ∈
        P ⊔ NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3)
    (x : κ →₀ F2) :
    ∃ c ∈ NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis,
      ∀ k, c (g k) = x k := by
  have hf :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
      A hPairDis
  have hPsub :
      P ≤ Submodule.span F2
        (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U)) :=
    le_trans hPimg (Submodule.span_mono (Set.image_subset_range _ _))
  exact linearIndependentSpanBasis_block_surjective_of_span_image
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U) hf g hg
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3)
    P (Set.range g)ᶜ (fun k => by simp) hPsub hPimg hblk x

/--
**§5.3 `y`-block coefficient surjectivity.**

The `Φ`-analogue of the `a`-block statement: every standard `y`-tail coordinate
function `x : (YTailIndex →₀ F2)` is the `y`-tail block
`(fun y => c (Sum.inr (Sum.inr (Sum.inl y))))` of some form-(18) coefficient
vector `c` in the fourth row's coefficient submodule.  Its mathematical content
is the row-space inclusion
`NormalForm.Assembly.generatedFactor_firstRow_le_otherThree`
(`Q₀ ≤ Q₁ ⊔ Q₂ ⊔ Q₃`, i.e. `Y ⊆ A ⊕ Z ⊕ W`).
-/
theorem NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_yBlock_surjective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2) :
    ∃ c ∈ NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis,
      ∀ y, c (Sum.inr (Sum.inr (Sum.inl y))) = x y := by
  have hgeom := NormalForm.Assembly.generatedFactor_firstRow_le_otherThree A hnormal
  classical
  refine NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_blockSurjective_core
    A hPairDis (fun y => Sum.inr (Sum.inr (Sum.inl y)))
    (fun y₁ y₂ h => by simpa using h)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    ?_ ?_ x
  · -- `Q₁ ⊔ Q₂ ≤ span (f '' (range gY)ᶜ)`
    exact NormalForm.Assembly.generatedFactor_secondSupThird_le_yComplementSpan A hUsup
  · -- each `y`-block vector lies in `(Q₁ ⊔ Q₂) ⊔ Q₃`
    intro y
    have hfy :
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
            (Sum.inr (Sum.inr (Sum.inl y))) ∈
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 := by
      exact (NormalForm.FirstThree.firstTailComplement_spec _ _ _).1
        (Basis.ofVectorSpace F2 _ y).2
    exact hgeom hfy

/--
**§5.3 fourth-row `y`-projection surjectivity
(`Y ⊆ A ⊕ Z ⊕ W`).**

The `y`-projection of the fourth row-space's three-way submodule is the full
`y`-coordinate space: `W.map threeWayY = ⊤`.  The `Φ`-analogue of the `a`-case.
Its row-space content is
`NormalForm.Assembly.generatedFactor_firstRow_le_otherThree`, combined with the `y`-block
coefficient surjectivity.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayYImage_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis).map
        (threeWayY (R := F2)
          (A := (Basis.ofVectorSpaceIndex F2 U →₀ F2))
          (Y := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
          (Z := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))) =
      ⊤ := by
  -- `threeWayY ∘ CoordinateEquiv ∘ A2Projection` keeps the
  -- `y`-tail block, so this is exactly the `y`-block surjectivity.
  rw [eq_top_iff]
  rintro x -
  obtain ⟨c, hc, hcx⟩ :=
    NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_yBlock_surjective
      A hnormal hPairDis hUsup x
  rw [NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule,
    NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule, Submodule.mem_map]
  refine ⟨NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U c),
    Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hc), ?_⟩
  ext y
  simp only [threeWayY, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
    NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_y,
    NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
  exact hcx y

/--
The `Ψ`-inclusion at coefficient level: `Q₀ ⊔ Q₂` lies inside the span
of the full-variable family off the `z`-block.  The proof bounds the `a`-block,
interactive-core and `y`-tail subfamily spans and uses `hUsup`.
-/
theorem NormalForm.Assembly.generatedFactor_firstSupThird_le_zComplementSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ≤
      Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          (Set.range (fun z : NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A =>
            Sum.inr (Sum.inr (Sum.inr z)) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))ᶜ) := by
  let gZ : NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
    fun z => Sum.inr (Sum.inr (Sum.inr z))
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let Cc := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  -- `a`-block subfamily spans `U`.
  have hUle : U ≤ Submodule.span F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
        (Set.range gZ)ᶜ) := le_trans
    (le_of_eq (span_submodule_basis_coe U (Basis.ofVectorSpace F2 U)).symm)
    (NormalForm.Assembly.generatedFactor_subfamilySpan_le_complementSpan A gZ Sum.inl
      (fun a => by rintro ⟨z, h⟩; simp [gZ] at h))
  -- interactive-core subfamily spans `Acore ⊔ Bcore`.
  have hCorele :
      NormalForm.FirstThree.firstInteractiveCore Q0 Q1 Cc ⊔
        NormalForm.FirstThree.secondInteractiveCore Q0 Q1 Cc ≤ Submodule.span F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
        (Set.range gZ)ᶜ) := le_trans
    (le_of_eq (NormalForm.FirstThree.coreVariableFamily_span
        (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
        (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)).symm)
    (NormalForm.Assembly.generatedFactor_subfamilySpan_le_complementSpan A gZ (Sum.inr ∘ Sum.inl)
      (fun c => by rintro ⟨z, h⟩; simp [gZ, Function.comp] at h))
  -- `y`-tail subfamily spans `Y`.
  have hYle : NormalForm.FirstThree.firstTailComplement Q0 Q1 Cc ≤ Submodule.span F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
        (Set.range gZ)ᶜ) := le_trans
    (le_of_eq (NormalForm.FirstThree.firstTailFamily_span Q0 Q1 Cc).symm)
    (NormalForm.Assembly.generatedFactor_subfamilySpan_le_complementSpan A gZ
      (Sum.inr ∘ Sum.inr ∘ Sum.inl)
      (fun y => by rintro ⟨z, h⟩; simp [gZ, Function.comp] at h))
  apply sup_le
  · -- Q₀ = Acore ⊔ Y
    refine le_trans (le_of_eq
      (NormalForm.FirstThree.firstTailComplement_spec Q0 Q1 Cc).2.2.symm) ?_
    exact sup_le (le_trans le_sup_left hCorele) hYle
  · -- Q₂ = C ⊔ U
    refine le_trans (le_of_eq hUsup.symm) (sup_le ?_ hUle)
    exact le_trans
      (NormalForm.FirstThree.third_le_firstCore_sup_secondCore
        (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)) hCorele

/--
**§5.3 `z`-block coefficient surjectivity.**

The `Ψ`-analogue of the `a`-block statement: every standard `z`-tail coordinate
function `x : (ZTailIndex →₀ F2)` is the `z`-tail block
`(fun z => c (Sum.inr (Sum.inr (Sum.inr z))))` of some form-(18) coefficient
vector `c` in the fourth row's coefficient submodule.  Its mathematical content
is the row-space inclusion
`NormalForm.Assembly.generatedFactor_secondRow_le_otherThree`
(`Q₁ ≤ Q₀ ⊔ Q₂ ⊔ Q₃`, i.e. `Z ⊆ A ⊕ Y ⊕ W`).
-/
theorem NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_zBlock_surjective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2) :
    ∃ c ∈ NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis,
      ∀ z, c (Sum.inr (Sum.inr (Sum.inr z))) = x z := by
  have hgeom := NormalForm.Assembly.generatedFactor_secondRow_le_otherThree A hnormal
  classical
  refine NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_blockSurjective_core
    A hPairDis (fun z => Sum.inr (Sum.inr (Sum.inr z)))
    (fun z₁ z₂ h => by simpa using h)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    ?_ ?_ x
  · -- `Q₀ ⊔ Q₂ ≤ span (f '' (range gZ)ᶜ)`
    exact NormalForm.Assembly.generatedFactor_firstSupThird_le_zComplementSpan A hUsup
  · -- each `z`-block vector lies in `(Q₀ ⊔ Q₂) ⊔ Q₃`
    intro z
    have hfz :
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
            (Sum.inr (Sum.inr (Sum.inr z))) ∈
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 := by
      exact (NormalForm.FirstThree.secondTailComplement_spec _ _ _).1
        (Basis.ofVectorSpace F2 _ z).2
    exact hgeom hfz

/--
**§5.3 fourth-row `z`-projection surjectivity
(`Z ⊆ A ⊕ Y ⊕ W`).**

The `z`-projection of the fourth row-space's three-way submodule is the full
`z`-coordinate space: `W.map threeWayZ = ⊤`.  The `Ψ`-analogue of the `a`-case.
Its row-space content is
`NormalForm.Assembly.generatedFactor_secondRow_le_otherThree`, combined with the `z`-block
coefficient surjectivity.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayZImage_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis).map
        (threeWayZ (R := F2)
          (A := (Basis.ofVectorSpaceIndex F2 U →₀ F2))
          (Y := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
          (Z := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))) =
      ⊤ := by
  -- `threeWayZ ∘ CoordinateEquiv ∘ A2Projection` keeps the
  -- `z`-tail block, so this is exactly the `z`-block surjectivity.
  rw [eq_top_iff]
  rintro x -
  obtain ⟨c, hc, hcx⟩ :=
    NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_zBlock_surjective
      A hnormal hPairDis hUsup x
  rw [NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule,
    NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule, Submodule.mem_map]
  refine ⟨NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U c),
    Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hc), ?_⟩
  ext z
  simp only [threeWayZ, LinearMap.snd_apply,
    NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_z,
    NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
  exact hcx z

/--
**§5.3 fourth-row `y`-projection basis.**

The `y`-projection `W.map threeWayY` has a `Module.Basis` indexed by the form-(18)
`y`-tail index `NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A`.  By the
§5.3 surjectivity `..._threeWayYImage_eq_top` the projection equals the full
`y`-coordinate space `(YTailIndex →₀ F2)`, whose standard `Finsupp.basisSingleOne`
is indexed by the `y`-tail index; transporting it across `LinearEquiv.ofTop` gives
the basis used by `NormalForm.BlockBridge.exists_phiPartition`.
-/
noncomputable def NormalForm.Assembly.generatedFactorFourthA2ThreeWayYProjectionBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.Basis (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A) F2
      ((NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis).map
        (threeWayY (R := F2)
          (A := (Basis.ofVectorSpaceIndex F2 U →₀ F2))
          (Y := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
          (Z := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)))) :=
  (Finsupp.basisSingleOne (R := F2)
      (ι := NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)).map
    (LinearEquiv.ofTop _
      (NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayYImage_eq_top
        A hnormal hPairDis hUsup)).symm

/--
**§5.3 fourth-row `z`-projection basis.**

The `z`-projection `W.map threeWayZ` has a `Module.Basis` indexed by the form-(18)
`z`-tail index, by the §5.3 surjectivity `..._threeWayZImage_eq_top`.  This is the
basis used by `NormalForm.BlockBridge.exists_psiPartition`.
-/
noncomputable def NormalForm.Assembly.generatedFactorFourthA2ThreeWayZProjectionBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.Basis (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A) F2
      ((NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis).map
        (threeWayZ (R := F2)
          (A := (Basis.ofVectorSpaceIndex F2 U →₀ F2))
          (Y := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
          (Z := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)))) :=
  (Finsupp.basisSingleOne (R := F2)
      (ι := NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A)).map
    (LinearEquiv.ofTop _
      (NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayZImage_eq_top
        A hnormal hPairDis hUsup)).symm


end

end Grassmann.Pseudorandom
