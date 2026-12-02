import Grassmann.Pseudorandom.Basis26.FirstRow.Space

/-!
# Basis-(26) second-row support lemmas

This file proves the `M₂` support theorem `Basis26.secondCoeff_support_subset` for basis (26) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(Section 5.5): in the form-(18) ambient basis, the representation of a second-row vector `C₁ x`
is supported on the `M₂` block `{g, r, v, q, w, z}`. The proof reduces the second rowspace
through the two §5.1 quotients (by the fourwise and the first-three intersections) to the §5.2
span inclusion for the triple-quotient rowspace. The file also defines the reading property
`Basis26.NormalForm.ReadsM2Block` and proves its dual-frequency consequence
`Basis26.secondCoeff_eq_zero_off_block`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  (hnormal : ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
  {U : Submodule F2
    (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
      NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
  (hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
  (hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)

/-! ### M₂ alignment support (second row) -/

/-- The predicate on form-(18) variables that selects the `M₂` variables `v, q, w, z`. -/
def Basis26.isSecondRowVariable {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)} :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U → Prop :=
  NormalForm.FirstThree.coreTailFullVariableIsSecondRow
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (α := Module.Basis.ofVectorSpaceIndex F2 U)

/--
The `M₂` block of the eq. (26) form-(18) basis index
`(FullVariableIndex ⊕ Fin firstThreeIntersection) ⊕ Fin fourwiseIntersection`.

By eq. (26), `M₂x = g, r(2), v, q, w, z` (the second-row analogue of `M₁`). In the ambient basis
this is:

* the whole `Fin fourwiseIntersection` block (`g`, since `g ⊆ M₂`),
* the whole `Fin firstThreeIntersection` block (the `r` rows: `M₁∩M₂∩M₃ ⊆ M₂`),
* the `M₂` form-(18) variables `v, q, w, z` (`Basis26.isSecondRowVariable`).

It excludes the form-(18) variables `a, p, u, y`.
-/
def Basis26.NormalForm.M2Block {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Set data.form18BasisIndex :=
  Set.ofPred <| Sum.elim
    (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
    (fun _ => True)

/-- Level-1 (fourwise) image decomposition of the basis on the M₂ block. -/
theorem Basis26.originalBasis_image_secondRowBlock :
    NormalForm.ambientBasis
        A hnormal hPairDis hUsup ''
      (Set.ofPred <| Sum.elim
          (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
          (fun _ => True) :
        Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) =
      NormalForm.ambientLift
          A hnormal hPairDis hUsup ''
        (Set.ofPred <| Sum.elim Basis26.isSecondRowVariable (fun _ => True)) ∪
      Set.range fun k =>
        ((Module.finBasisOfFinrankEq F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) rfl k :
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) :
          Fin (FullRowRankMap.fourRowSpaceDim A) → F2) := by
  ext x
  simp only [Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨coord, hcoord, rfl⟩
    cases coord with
    | inl j =>
      left
      exact ⟨j, hcoord,
        (Basis26.originalBasis_apply_firstThree A hnormal hPairDis hUsup j).symm⟩
    | inr k =>
      right
      exact ⟨k,
        (Basis26.originalBasis_apply_fourwise A hnormal hPairDis hUsup k).symm⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Sum.inl j, hj,
        Basis26.originalBasis_apply_firstThree A hnormal hPairDis hUsup j⟩
    · exact ⟨Sum.inr k, trivial,
        Basis26.originalBasis_apply_fourwise A hnormal hPairDis hUsup k⟩

/-- Level-1 (fourwise quotient) reduction for the M₂ block. -/
theorem Basis26.span_secondRowBlock_eq_fourwiseComap :
    Submodule.span F2
        (NormalForm.ambientBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
              (fun _ => True) :
            Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) =
      Submodule.comap (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        ((Submodule.span F2
            (NormalForm.ambientLift
                A hnormal hPairDis hUsup ''
              (Set.ofPred <| Sum.elim Basis26.isSecondRowVariable (fun _ => True)))).map
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ) := by
  set N := NormalForm.Assembly.generatedFactorFourwiseIntersection A with hN
  set Min :=
    (Set.ofPred <| Sum.elim Basis26.isSecondRowVariable (fun _ => True) :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) with hMin
  set lift := NormalForm.ambientLift
    A hnormal hPairDis hUsup with hlift
  rw [Basis26.originalBasis_image_secondRowBlock A hnormal hPairDis hUsup]
  have hker :
      Submodule.span F2
          (Set.range fun k => ((Module.finBasisOfFinrankEq F2 N rfl k : N) :
            Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
        LinearMap.ker N.mkQ := by
    rw [span_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl), N.ker_mkQ]
  have hgen :=
    Basis26.span_pullbackCompletion_eq_comap N.mkQ
      (Set.domRestrict Min lift)
      (fun k => ((Module.finBasisOfFinrankEq F2 N rfl k : N) :
        Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
      hker
  rw [Set.range_domRestrict lift Min] at hgen
  simpa [hN, hMin, hlift] using hgen

/-- Level-2 (first-three quotient) image decomposition for the M₂-inner index. -/
theorem Basis26.quotientBasis_image_secondRowInner :
    NormalForm.fourwiseBasis
        A hnormal hPairDis hUsup ''
      (Set.ofPred <| Sum.elim Basis26.isSecondRowVariable (fun _ => True) :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) =
      NormalForm.fourwiseLift A U ''
        (Set.ofPred Basis26.isSecondRowVariable :
          Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) ∪
      Set.range fun k =>
        ((Module.finBasisOfFinrankEq F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) rfl k :
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :
          (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) := by
  ext x
  simp only [Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨coord, hcoord, rfl⟩
    cases coord with
    | inl j =>
      left
      exact ⟨j, hcoord,
        (Basis26.quotientBasis_apply_form18
          A hnormal hPairDis hUsup j).symm⟩
    | inr k =>
      right
      exact ⟨k,
        (Basis26.quotientBasis_apply_firstThreeKernel
          A hnormal hPairDis hUsup k).symm⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Sum.inl j, hj,
        Basis26.quotientBasis_apply_form18 A hnormal hPairDis hUsup j⟩
    · exact ⟨Sum.inr k, trivial,
        Basis26.quotientBasis_apply_firstThreeKernel A hnormal hPairDis hUsup k⟩

/-- Level-2 (first-three quotient) reduction for the M₂-inner index. -/
theorem Basis26.span_secondRowInner_eq_firstThreeComap :
    Submodule.span F2
        (NormalForm.fourwiseBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim Basis26.isSecondRowVariable (fun _ => True) :
            Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))))) =
      Submodule.comap (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        ((Submodule.span F2
            (NormalForm.fourwiseLift A U ''
              (Set.ofPred Basis26.isSecondRowVariable :
                Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A
                  U)))).map
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ) := by
  rw [Basis26.quotientBasis_image_secondRowInner
    A hnormal hPairDis hUsup]
  have hker :
      Submodule.span F2
          (Set.range fun k =>
            ((Module.finBasisOfFinrankEq F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) rfl k :
                NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
                NormalForm.Assembly.generatedFactorFourwiseIntersection A)) =
        LinearMap.ker
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ := by
    rw [span_submodule_basis_coe (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
      (Module.finBasisOfFinrankEq F2 _ rfl),
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).ker_mkQ]
  have hgen :=
    Basis26.span_pullbackCompletion_eq_comap
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
      (Set.domRestrict
        (Set.ofPred Basis26.isSecondRowVariable :
          Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))
        (NormalForm.fourwiseLift A U))
      (fun k =>
        ((Module.finBasisOfFinrankEq F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) rfl k :
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :
          (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      hker
  rw [Set.range_domRestrict (NormalForm.fourwiseLift A U)
    (Set.ofPred Basis26.isSecondRowVariable :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))] at hgen
  exact hgen

/--
§5.2 span inclusion for `M₂`: the second-row triple-quotient rowspace `Q1` lies in the span of
the generated full-variable family on the `M₂` variables `{v, q, w, z}`.

This is `NormalForm.FirstThree.coreTailFullVariableFamily_isSecondRow_span_ge` at
`A := Q0, B := Q1, C := Core, U := U, a := Basis.ofVectorSpace F2 U`. Unlike the `M₃` case
there is no `hUsup` hypothesis: `B = Q1` does not depend on the completion `U`.
-/
theorem Basis26.tripleQuotient_le_span_secondRowForm18 :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ≤
      Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          (Set.ofPred Basis26.isSecondRowVariable :
            Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))) := by
  exact NormalForm.FirstThree.coreTailFullVariableFamily_isSecondRow_span_ge
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (U := U)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    (Module.Basis.ofVectorSpace F2 U)

/--
The second rowspace lies in the preimage, under the two §5.1 quotient maps, of its
triple-quotient rowspace `Q1` (the `s = 1` analogue of
`Basis26.firstRowSpace_le_tripleQuotientComap`).
-/
theorem Basis26.secondRowSpace_le_tripleQuotientComap :
    (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace ≤
      Submodule.comap (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        (Submodule.comap (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)) := by
  intro m hm
  rw [Submodule.mem_comap, Submodule.mem_comap,
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
  apply Submodule.mem_map_of_mem
  rw [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace]
  exact Submodule.mem_map_of_mem
    (show m ∈ NormalForm.Assembly.generatedFactorRowSpace A 1 from hm)

/--
The second rowspace lies in the span of the `M₂`-block vectors of the form-(18) ambient basis.

The proof rewrites the span through the fourwise and first-three `span = comap` reductions
(`Basis26.span_secondRowBlock_eq_fourwiseComap`, `Basis26.span_secondRowInner_eq_firstThreeComap`)
and reduces to `Basis26.secondRowSpace_le_tripleQuotientComap` and
`Basis26.tripleQuotient_le_span_secondRowForm18`.
-/
theorem Basis26.secondRowSpace_le_span_secondRowBlock :
    (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace ≤
      Submodule.span F2
        (NormalForm.ambientBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
              (fun _ => True) :
            Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) := by
  rw [Basis26.span_secondRowBlock_eq_fourwiseComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowInner_lift A hnormal hPairDis hUsup
      (Set.ofPred <| Sum.elim Basis26.isSecondRowVariable (fun _ => True) :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))),
    Basis26.span_secondRowInner_eq_firstThreeComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowForm18_lift A (U := U)
      (Set.ofPred Basis26.isSecondRowVariable :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))]
  refine le_trans (Basis26.secondRowSpace_le_tripleQuotientComap A) ?_
  apply Submodule.comap_mono
  apply Submodule.comap_mono
  exact Basis26.tripleQuotient_le_span_secondRowForm18 A (U := U)

/-- The image of `coeffMap 1` lies in the second rowspace, by `rowSpace_eq`. -/
theorem Basis26.secondCoeff_mem_rowSpace
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    data.HN.coeffMap 1 x ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  rw [← data.HN.normalForm.rowSpace_eq 1]
  exact LinearMap.mem_range_self _ x

/--
`M₂` support theorem (ambient basis). If `form18Basis` is the ambient basis, the representation
of `C₁ x` is supported on the `M₂` block `{g, r, v, q, w, z}`, i.e. it vanishes on the
form-(18) variables `a, p, u, y`.

This is the second-row analogue of `Basis26.thirdCoeff_support_subset`. It follows from
`Basis26.secondRowSpace_le_span_secondRowBlock`, whose geometric input is the §5.2 span
inclusion `NormalForm.FirstThree.coreTailFullVariableFamily_isSecondRow_span_ge`, itself built
from the second-row corrected-variable identities
`ThreeRowNormalForm.secondRowBasis_*_eq_correctedVariable_*` (in the pure-right case the
correction `pureRightSharedCorrection` is absorbed by the shared `v` block).
-/
theorem Basis26.secondCoeff_support_subset
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis =
        NormalForm.ambientBasis
          A hnormal data.hPairDis data.hUsup)
    (x : Fin i → F2) :
    ↑((data.form18Basis.repr (data.HN.coeffMap 1 x)).support) ⊆ data.M2Block := by
  rw [← Module.Basis.mem_span_image]
  rw [Basis26.NormalForm.M2Block, hb]
  exact Basis26.secondRowSpace_le_span_secondRowBlock A hnormal
    (U := data.U) data.hPairDis data.hUsup
    (Basis26.secondCoeff_mem_rowSpace A data x)

/--
The `M₂` reading property: for every `x`, the `form18Basis` representation of `C₁ x` is
supported on `data.M2Block`.

This is the `M₂` analogue of `Basis26.NormalForm.ReadsM1Block`. It is stated without fixing
which basis `form18Basis` is, so that `M₂` arguments work for either choice:

* for `form18Basis = NormalForm.ambientBasis …`, by `Basis26.readsM2Block_of_ambient` (below);
* for `form18Basis = migratedForm18Basis`, by `Basis26.readsM2Block_of_migrated`.

The basis equation `hb` of `Basis26.exists_normalForm` is common to all three rows. -/
def Basis26.NormalForm.ReadsM2Block {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) : Prop :=
  ∀ x : Fin i → F2,
    ↑((data.form18Basis.repr (data.HN.coeffMap 1 x)).support) ⊆ data.M2Block

/-- The `M₂` reading property when `form18Basis` is the ambient basis. -/
theorem Basis26.readsM2Block_of_ambient
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis =
        NormalForm.ambientBasis
          A hnormal data.hPairDis data.hUsup) :
    data.ReadsM2Block :=
  fun x => Basis26.secondCoeff_support_subset A hnormal data hb x

/--
If `data.ReadsM2Block`, the dual-frequency action of `reprCoeffMapFun 1` (the second coefficient
map read in the form-(18) basis) vanishes at every coordinate outside the `M₂` block.

Each column `reprCoeffMapFun 1 (Pi.single k 1)` is the form-(18) representation of a vector of
the second rowspace, hence supported on the `M₂` block; the dual frequency is a column-weighted
sum, so it is `0` off the block.

This is the off-block half of the second-row laws for `Eq29.ClearedFrequency.ambientT2` and
`ambientT4`: it covers the coordinates `a, p, u, y`.
-/
theorem Basis26.secondCoeff_eq_zero_off_block
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hM2 : data.ReadsM2Block)
    (T : Fin i → V) (coord : data.form18BasisIndex)
    (hcoord : coord ∉ data.M2Block) :
    dualFrequencyAction
        (data.reprCoeffMapFun 1 :
          (Fin i → F2) →ₗ[F2] (data.form18BasisIndex → F2)) T coord = 0 := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  have hsupp := hM2 (Pi.single k 1)
  have hnotmem :
      coord ∉ (data.form18Basis.repr (data.HN.coeffMap 1 (Pi.single k 1))).support :=
    fun hmem => hcoord (hsupp hmem)
  have hfzero :
      data.form18Basis.repr (data.HN.coeffMap 1 (Pi.single k 1)) coord = 0 := by
    by_contra h
    exact hnotmem (Finsupp.mem_support_iff.mpr h)
  have hzero : (data.reprCoeffMapFun 1 (Pi.single k 1)) coord = 0 := by
    simpa [Basis26.NormalForm.reprCoeffMapFun,
      Basis26.NormalForm.reprCoeffMap] using hfzero
  rw [hzero, zero_smul]

end

end Grassmann.Pseudorandom
