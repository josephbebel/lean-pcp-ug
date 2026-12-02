import Grassmann.Pseudorandom.NormalForm.FirstThreeRowIndices

/-!
# Form-(18) coordinates of the first three rows

The full Section 5.2 form-(18) variable index for the first three rows, in the normal form of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006): the index types of the core (`v, p, u, q, w`), tail (`y`, `z`) and "A2" variables (the
`a, y, z` variables kept by the §5.3 projection, to which Lemma A.2 of Appendix A is applied),
the span of the full variable family, its linear independence and basis, the coefficient map,
the Section 5.3 projection onto the `a,y,z` coordinates with its coordinate equivalence, and the
coefficient spaces of the retained `a,y,z` variables.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-- Index type of the generated Section 5.2 core variables `v,p,u,q,w`. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.FirstThree.CoreVariableIndex
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- Index type of the generated Section 5.2 tail variables `y,z`. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.FirstThree.TailPairIndex
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- Index type of the generated Section 5.2 first-row `y` tail variables. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.FirstThree.FirstTailIndex
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- Index type of the generated Section 5.2 second-row `z` tail variables. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.FirstThree.SecondTailIndex
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/--
Index type kept by the Section 5.3 first quotient: the `a` complement and the
`y,z` tails, after dropping the core variables `v,p,u,q,w`.
-/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : Type :=
  Basis.ofVectorSpaceIndex F2 U ⊕
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex A

/-- Finiteness of the retained Section 5.3 `a,y,z` variable index. -/
@[reducible]
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeA2VariableIndexFintype
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Fintype (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U) := by
  classical
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  let Y := NormalForm.FirstThree.firstTailComplement Q0 Q1 C
  let Z := NormalForm.FirstThree.secondTailComplement Q0 Q1 C
  letI : Fintype ↥U := Fintype.ofFinite ↥U
  letI : Fintype ↥Y := Fintype.ofFinite ↥Y
  letI : Fintype ↥Z := Fintype.ofFinite ↥Z
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥U) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥U)
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥Y) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥Y)
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥Z) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥Z)
  dsimp [NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex,
    NormalForm.FirstThree.TailPairIndex, NormalForm.FirstThree.FirstTailIndex,
    NormalForm.FirstThree.SecondTailIndex, Q0, Q1, C, Y, Z]
  infer_instance

/-- Cardinality of the retained Section 5.3 `a,y,z` variable index. -/
def NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : ℕ :=
  letI := NormalForm.Assembly.generatedFactorFirstThreeA2VariableIndexFintype A U
  Fintype.card (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U)

/--
The retained Section 5.3 `a,y,z` variable index has size equal to the rank of
the `a` complement plus the two form-(18) tail ranks.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeA2VariableIndex_card_eq_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard A U =
      Module.finrank F2 U +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstTail A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondTail A) := by
  classical
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  let Y := NormalForm.FirstThree.firstTailComplement Q0 Q1 C
  let Z := NormalForm.FirstThree.secondTailComplement Q0 Q1 C
  let := NormalForm.Assembly.generatedFactorFirstThreeA2VariableIndexFintype A U
  let : Fintype ↥U := Fintype.ofFinite ↥U
  let : Fintype ↥Y := Fintype.ofFinite ↥Y
  let : Fintype ↥Z := Fintype.ofFinite ↥Z
  let : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥U) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥U)
  let : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥Y) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥Y)
  let : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥Z) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥Z)
  have hU :
      Fintype.card (Basis.ofVectorSpaceIndex F2 U) = Module.finrank F2 U :=
    (Module.finrank_eq_card_basis (Basis.ofVectorSpace F2 U)).symm
  have hY :
      Fintype.card (Basis.ofVectorSpaceIndex F2 Y) = Module.finrank F2 Y :=
    (Module.finrank_eq_card_basis (Basis.ofVectorSpace F2 Y)).symm
  have hZ :
      Fintype.card (Basis.ofVectorSpaceIndex F2 Z) = Module.finrank F2 Z :=
    (Module.finrank_eq_card_basis (Basis.ofVectorSpace F2 Z)).symm
  dsimp [NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard,
    NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex,
    NormalForm.Assembly.generatedFactorFirstThreeForm18FirstTail,
    NormalForm.Assembly.generatedFactorFirstThreeForm18SecondTail,
    NormalForm.FirstThree.TailPairIndex, NormalForm.FirstThree.FirstTailIndex,
    NormalForm.FirstThree.SecondTailIndex, Q0, Q1, C, Y, Z]
  let α := Basis.ofVectorSpaceIndex F2 U
  let β := Basis.ofVectorSpaceIndex F2 Y
  let γ := Basis.ofVectorSpaceIndex F2 Z
  change @Fintype.card (α ⊕ (β ⊕ γ))
      (NormalForm.Assembly.generatedFactorFirstThreeA2VariableIndexFintype A U) =
    Module.finrank F2 U + Module.finrank F2 Y + Module.finrank F2 Z
  let canonical : Fintype (α ⊕ (β ⊕ γ)) := instFintypeSum α (β ⊕ γ)
  trans @Fintype.card (α ⊕ (β ⊕ γ)) canonical
  · exact @Fintype.card_congr (α ⊕ (β ⊕ γ)) (α ⊕ (β ⊕ γ))
      (NormalForm.Assembly.generatedFactorFirstThreeA2VariableIndexFintype A U)
      canonical (Equiv.refl _)
  · have hOuter : @Fintype.card (α ⊕ (β ⊕ γ)) canonical =
        Fintype.card α + Fintype.card (β ⊕ γ) := by
      change @Fintype.card (α ⊕ (β ⊕ γ)) (instFintypeSum α (β ⊕ γ)) =
        Fintype.card α + Fintype.card (β ⊕ γ)
      exact Fintype.card_sum
    have hInner : Fintype.card (β ⊕ γ) = Fintype.card β + Fintype.card γ := by
      exact Fintype.card_sum
    rw [hOuter, hInner, hU, hY, hZ]
    omega

/-- The span of the generated Section 5.2 form-(18) variables for rows 0, 1, and 2. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  Submodule.span F2
    (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U))

/-- The generated Section 5.2 full-variable family is linearly independent when the
complement `U` is disjoint from the sum of the first two row spaces. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U) := by
  exact NormalForm.FirstThree.coreTailFullVariableFamily_linearIndependent
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    hPairDis
    (Basis.ofVectorSpace F2 U)

/--
The generated form-(18) variables are a basis of their displayed first-three
variable span.  This is the coefficient system used to express the fourth row
before the Section 5.3 Appendix A.2 normalization.
-/
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Basis (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :=
  linearIndependentSpanBasis
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
      A hPairDis)

/--
The fourth generated quotient rowspace, viewed inside the span of the generated
Section 5.2 first-three variables.
-/
def NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Submodule F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :=
  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3).comap
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype

/--
Coefficient-to-ambient map for the generated form-(18) first-three variables.
It takes coefficient functions in the basis above and evaluates the corresponding
vector in the quotient ambient.
-/
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype.comp
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis A hPairDis).repr.symm.toLinearMap

/--
The coefficient map has range exactly the first-three form-(18) variable span.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18CoefficientMap_range_eq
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
        (NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap A hPairDis) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
      A hPairDis).repr.symm c |>.2
  · intro hx
    refine ⟨
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
        A hPairDis).repr ⟨x, hx⟩, ?_⟩
    simp [NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap]

/--
The generated form-(18) coefficient map is injective, since it is the inverse of the
full-variable basis followed by the inclusion of the variable span into the quotient ambient.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18CoefficientMap_injective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Function.Injective
      (NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap A hPairDis) := by
  intro c d hcd
  apply (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
    A hPairDis).repr.symm.injective
  apply Subtype.ext
  simpa [NormalForm.Assembly.generatedFactorFirstThreeForm18CoefficientMap] using hcd

/--
The Section 5.3 quotient projection on generated form-(18) coefficients:
forget the core variables `v,p,u,q,w` and retain only the `a` block and
the `y,z` tail coordinates.
-/
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeA2Projection
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) :=
  let α := Basis.ofVectorSpaceIndex F2 U
  let β := NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A
  let γ := NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex A
  let splitFull :
      (α ⊕ (β ⊕ γ) →₀ F2) →ₗ[F2] (α →₀ F2) × ((β ⊕ γ) →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).toLinearMap
  let splitTail :
      ((β ⊕ γ) →₀ F2) →ₗ[F2] (β →₀ F2) × (γ →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).toLinearMap
  let keepA :
      (α ⊕ (β ⊕ γ) →₀ F2) →ₗ[F2] α →₀ F2 :=
    (LinearMap.fst F2 (α →₀ F2) ((β ⊕ γ) →₀ F2)).comp splitFull
  let keepTail :
      (α ⊕ (β ⊕ γ) →₀ F2) →ₗ[F2] γ →₀ F2 :=
    ((LinearMap.snd F2 (β →₀ F2) (γ →₀ F2)).comp splitTail).comp
      ((LinearMap.snd F2 (α →₀ F2) ((β ⊕ γ) →₀ F2)).comp splitFull)
  ((Finsupp.sumFinsuppLEquivProdFinsupp F2).symm.toLinearMap).comp
    (keepA.prod keepTail)

@[simp] theorem NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (a : Basis.ofVectorSpaceIndex F2 U) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U c (Sum.inl a) =
      c (Sum.inl a) := by
  simp [NormalForm.Assembly.generatedFactorFirstThreeA2Projection,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex]

@[simp] theorem NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (t : NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex A) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U c (Sum.inr t) =
      c (Sum.inr (Sum.inr t)) := by
  simp [NormalForm.Assembly.generatedFactorFirstThreeA2Projection,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex]

/--
Explicit three-way coordinate equivalence for the retained Section 5.3
coefficient space `a ⊕ (y ⊕ z)`.
-/
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) ≃ₗ[F2]
      ThreeWayProduct
        (Basis.ofVectorSpaceIndex F2 U →₀ F2)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2) :=
  let α := Basis.ofVectorSpaceIndex F2 U
  let γ₁ := NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A
  let γ₂ := NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A
  let splitA :
      (α ⊕ (γ₁ ⊕ γ₂) →₀ F2) ≃ₗ[F2] (α →₀ F2) × ((γ₁ ⊕ γ₂) →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let splitTail :
      ((γ₁ ⊕ γ₂) →₀ F2) ≃ₗ[F2] (γ₁ →₀ F2) × (γ₂ →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  splitA.trans
    ((LinearEquiv.refl F2 (α →₀ F2)).prodCongr splitTail) |>.trans
      (LinearEquiv.prodAssoc F2 (α →₀ F2) (γ₁ →₀ F2) (γ₂ →₀ F2)).symm

@[simp] theorem NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_a
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2)
    (a : Basis.ofVectorSpaceIndex F2 U) :
    (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U c).1.1 a =
      c (Sum.inl a) := by
  simp [NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv,
    NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex, LinearEquiv.prodAssoc]

@[simp] theorem NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_y
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2)
    (y : NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A) :
    (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U c).1.2 y =
      c (Sum.inr (Sum.inl y)) := by
  simp [NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv,
    NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex, LinearEquiv.prodAssoc]

@[simp] theorem NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_z
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2)
    (z : NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A) :
    (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U c).2 z =
      c (Sum.inr (Sum.inr z)) := by
  simp [NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv,
    NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex, LinearEquiv.prodAssoc]

/--
The fourth generated quotient rowspace, transported into the coefficient space
of the first-three form-(18) variables.
-/
def NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Submodule F2
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U).map
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis A hPairDis).repr.toLinearMap

/--
The Section 5.3 A.2 quotient image of the fourth generated row: express the
fourth row in generated form-(18) coefficients, then forget the core
`v,p,u,q,w` coordinates.
-/
def NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Submodule F2
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) :=
  (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).map
    (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U)

/--
The fourth-row Section 5.3 quotient image as a submodule of
`A × Y × Z`, the input shape of Appendix Lemma A.2.
-/
def NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Submodule F2
      (ThreeWayProduct
        (Basis.ofVectorSpaceIndex F2 U →₀ F2)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)) :=
  (NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis).map
    (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).toLinearMap

/-- The full coefficient space for the generated Section 5.2 form-(18) variables. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : Type :=
  NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2

/-- The retained `a,y,z` three-way coefficient space in the generated Section 5.3 quotient. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : Type :=
  ThreeWayProduct
    (Basis.ofVectorSpaceIndex F2 U →₀ F2)
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2)
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)

/--
The retained three-way coefficient space has dimension equal to the retained
`a,y,z` variable count.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeA2ThreeWaySpace_finrank_eq_card
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Module.finrank F2 (NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U) =
      NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard A U := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeA2VariableIndexFintype A U
  rw [← (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).finrank_eq]
  simp [NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard,
    Module.finrank_finsupp]


end

end Grassmann.Pseudorandom
