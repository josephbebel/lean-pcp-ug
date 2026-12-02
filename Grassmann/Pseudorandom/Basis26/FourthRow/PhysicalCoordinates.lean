import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientBasis
import Grassmann.Pseudorandom.Basis26.PhysicalRowCoordinates

/-!
# Coordinates of the fourth row space

The row space `Basis26.PhysicalRowSpace A 3` of the fourth factor map is mapped onto the
fourth form-(18) coefficient submodule by `Basis26.FourthRow.physicalToCoefficient`: first the
two Section 5.1 quotients (by the fourwise intersection and by the first-three intersection),
then the linear equivalence of the doubly quotiented row space with the coefficient submodule.
The file proves this map is surjective and that it computes the full-variable coordinates of a
row-space vector in the ambient basis `NormalForm.ambientBasis`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The fourth row space after the two Section 5.1 quotients, identified with its copy inside the
form-(18) full-variable span. -/
noncomputable def Basis26.FourthRow.tripleQuotientEquivInForm18Span
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Basis26.TripleQuotientRowSpace A 3 ≃ₗ[F2]
      NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U := by
  have hle :
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18_fourth_le_fullVariableSpan
      A hnormal hUsup
  exact
    { toFun := fun x => ⟨⟨x, hle x.property⟩, x.property⟩
      invFun := fun x => ⟨x.1.1, x.property⟩
      left_inv := fun x => by rfl
      right_inv := fun x => by rfl
      map_add' := fun x y => by rfl
      map_smul' := fun c x => by rfl }

/-- The twice-quotiented fourth rowspace is linearly equivalent to the
fourth form-(18) coefficient submodule. -/
noncomputable def Basis26.FourthRow.tripleQuotientEquivCoefficient
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Basis26.TripleQuotientRowSpace A 3 ≃ₗ[F2]
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis :=
  (Basis26.FourthRow.tripleQuotientEquivInForm18Span A hnormal hUsup).trans
    ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
      A hPairDis).repr.submoduleMap
        (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U))

/-- The surjective linear map from the row space of the fourth factor map to the fourth
form-(18) coefficient submodule: the two Section 5.1 quotients followed by
`tripleQuotientEquivCoefficient`. -/
noncomputable def Basis26.FourthRow.physicalToCoefficient
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Basis26.PhysicalRowSpace A 3 →ₗ[F2]
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis :=
  (Basis26.FourthRow.tripleQuotientEquivCoefficient
      A hnormal hPairDis hUsup).toLinearMap.comp
    (Basis26.toTripleQuotient A 3)

theorem Basis26.FourthRow.physicalToCoefficient_surjective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Function.Surjective
      (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup) :=
  (Basis26.FourthRow.tripleQuotientEquivCoefficient
      A hnormal hPairDis hUsup).surjective.comp
    (Basis26.toTripleQuotient_surjective A 3)

/-- The full-variable coordinates of a vector `x` of the fourth row space in the ambient basis
`NormalForm.ambientBasis` are the entries of its coefficient vector
`physicalToCoefficient x`. -/
theorem Basis26.FourthRow.physical_coefficientCoordinate
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (x : Basis26.PhysicalRowSpace A 3)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1
        (Sum.inl (Sum.inl j)) =
      (Basis26.FourthRow.physicalToCoefficient
        A hnormal hPairDis hUsup x).1 j := by
  rw [Basis26.physical_ambientCoordinate A hnormal hUsup 3 x]
  let E := NormalForm.BlockCount.FirstThreeQuotientAmbient A
  let V := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U
  let bV := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
    A hPairDis
  let bE := NormalForm.firstThreeBasis A hnormal hPairDis hUsup
  have hVtop : V = ⊤ :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableSpan_eq_top
      A hnormal hUsup
  have hsurj : Function.Surjective (V.subtype : V →ₗ[F2] E) := by
    intro y
    refine ⟨⟨y, ?_⟩, rfl⟩
    rw [hVtop]
    exact Submodule.mem_top
  let e : V ≃ₗ[F2] E :=
    LinearEquiv.ofBijective V.subtype ⟨Submodule.injective_subtype V, hsurj⟩
  have hbases : bV.map e = bE := by
    apply DFunLike.coe_injective
    funext k
    rw [Module.Basis.map_apply]
    change ((bV k : V) : E) = bE k
    rw [NormalForm.firstThreeBasis_apply]
    exact linearIndependentSpanBasis_coe_apply _ _ _
  have hrepr (z : V) : bE.repr z.1 = bV.repr z := by
    rw [← hbases, Module.Basis.map_repr]
    change bV.repr (e.symm z.1) = bV.repr z
    congr 1
    apply e.injective
    rw [e.apply_symm_apply]
    exact (LinearEquiv.ofBijective_apply V.subtype z).symm
  let W := NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U
  let t := Basis26.toTripleQuotient A 3 x
  let z : W :=
    Basis26.FourthRow.tripleQuotientEquivInForm18Span
      A hnormal hUsup t
  have hreprj := congrArg (fun c => c j) (hrepr z.1)
  have hsub := LinearEquiv.submoduleMap_apply bV.repr W z
  have hsubj := congrArg (fun c => c j) hsub
  change bE.repr z.1.1 j =
    (↑((bV.repr.submoduleMap W) z) :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) j
  exact hreprj.trans hsubj.symm

end Grassmann.Pseudorandom
