import Grassmann.Pseudorandom.Basis26.FirstRow.Space

/-!
# Basis-(26) support lemmas for the third row

In the basis-(26) construction of Khot–Minzer–Safra (ECCC TR18-006), the third rowspace lies in
the span of the ambient form-(18) basis vectors indexed by the `M₃` block `{g, r, a, p, q, u, w}`
of eq. (26) (`Basis26.thirdRowSpace_le_span_thirdRowBlock`). Consequently the repr of the third
coefficient map `C₂ x` in the ambient basis is supported on that block
(`Basis26.thirdCoeff_support_subset`). Under the reading condition
`Basis26.NormalForm.ReadsM3Block`, the dual-frequency action of `reprCoeffMapFun 2` vanishes
off the block (`Basis26.thirdCoeff_eq_zero_off_block`).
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

/-! ### M₃ alignment support (third row) -/

/-- The predicate on the generated form-(18) variable index selecting the third-row variables
`a, p, q, u, w`. -/
def Basis26.isThirdRowVariable {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)} :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U → Prop :=
  NormalForm.FirstThree.coreTailFullVariableIsThirdRow
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (α := Module.Basis.ofVectorSpaceIndex F2 U)

/--
The M₃ block of the eq.(26) form-(18) basis index
`(FullVariableIndex ⊕ Fin firstThreeIntersection) ⊕ Fin fourwiseIntersection`.

Per eq.(26), `M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w`.  In the ambient
basis (which has separate `p` and `q` basis vectors, so each row `p_j+q_j` is
supported on both `p_j` and `q_j`) this is:

* the whole `Fin fourwiseIntersection` block (`g`, since `g ⊆ M₃`),
* the whole `Fin firstThreeIntersection` block (the `r` rows: `M₁∩M₂∩M₃ ⊆ M₃`),
* the M₃ form-(18) variables `a, p, q, u, w` (= `Basis26.isThirdRowVariable`).

It excludes the form-(18) variables `v, y, z`, so it is a proper subset of the index.
(Contrast M₁, which excludes `a,q,w,z`.)
-/
def Basis26.NormalForm.M3Block {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Set data.form18BasisIndex :=
  Set.ofPred <| Sum.elim
    (Sum.elim Basis26.isThirdRowVariable (fun _ => True))
    (fun _ => True)

/-! #### Geometric core: M₃ rowspace lies in the span of the M₃-block basis vectors -/

section M3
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

/-- Level-1 (fourwise) image decomposition of the ambient basis on the M₃ block. -/
theorem Basis26.originalBasis_image_thirdRowBlock :
    NormalForm.ambientBasis
        A hnormal hPairDis hUsup ''
      (Set.ofPred <| Sum.elim
          (Sum.elim Basis26.isThirdRowVariable (fun _ => True))
          (fun _ => True) :
        Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) =
      NormalForm.ambientLift
          A hnormal hPairDis hUsup ''
        (Set.ofPred <| Sum.elim Basis26.isThirdRowVariable (fun _ => True)) ∪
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

/-- Level-1 (fourwise quotient) reduction for the M₃ block. -/
theorem Basis26.span_thirdRowBlock_eq_fourwiseComap :
    Submodule.span F2
        (NormalForm.ambientBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isThirdRowVariable (fun _ => True))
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
              (Set.ofPred <| Sum.elim Basis26.isThirdRowVariable (fun _ => True)))).map
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ) := by
  set N := NormalForm.Assembly.generatedFactorFourwiseIntersection A with hN
  set Min :=
    (Set.ofPred <| Sum.elim Basis26.isThirdRowVariable (fun _ => True) :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) with hMin
  set lift := NormalForm.ambientLift
    A hnormal hPairDis hUsup with hlift
  rw [Basis26.originalBasis_image_thirdRowBlock A hnormal hPairDis hUsup]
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

/-- Level-2 (first-three quotient) image decomposition for the M₃-inner index. -/
theorem Basis26.quotientBasis_image_thirdRowInner :
    NormalForm.fourwiseBasis
        A hnormal hPairDis hUsup ''
      (Set.ofPred <| Sum.elim Basis26.isThirdRowVariable (fun _ => True) :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) =
      NormalForm.fourwiseLift A U ''
        (Set.ofPred Basis26.isThirdRowVariable :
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

/-- Level-2 (first-three quotient) reduction for the M₃-inner index. -/
theorem Basis26.span_thirdRowInner_eq_firstThreeComap :
    Submodule.span F2
        (NormalForm.fourwiseBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim Basis26.isThirdRowVariable (fun _ => True) :
            Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))))) =
      Submodule.comap (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        ((Submodule.span F2
            (NormalForm.fourwiseLift A U ''
              (Set.ofPred Basis26.isThirdRowVariable :
                Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A
                  U)))).map
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ) := by
  rw [Basis26.quotientBasis_image_thirdRowInner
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
        (Set.ofPred Basis26.isThirdRowVariable :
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
    (Set.ofPred Basis26.isThirdRowVariable :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))] at hgen
  exact hgen

/--
**§5.2 M₃ restriction-span inclusion (`≤`).**  `Q2` lies in the span of the
generated full-variable family on the M₃ index set `{a, p, q, u, w}`.

This is the form-(18) face of the M₃ alignment, instantiating the generic §5.2
lemma `NormalForm.FirstThree.coreTailFullVariableFamily_isThirdRow_span_ge` at
`A := Q0, B := Q1, C := Core, M3 := Q2, U := U, a := Basis.ofVectorSpace F2 U`.
Unlike M₁ this is a strict `≤` (not `=`): in the form-(18) basis the `p` and `q`
variables are separate, so each `M₃` row `p_j+q_j` lands in `span{p,q}`, while
`p` alone escapes `Q2` (it lies in the first core).
-/
theorem Basis26.tripleQuotient_le_span_thirdRowForm18
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ≤
      Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          (Set.ofPred Basis26.isThirdRowVariable :
            Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))) := by
  exact NormalForm.FirstThree.coreTailFullVariableFamily_isThirdRow_span_ge
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (M3 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (U := U)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    hUsup
    (Module.Basis.ofVectorSpace F2 U)

/--
M₃'s original rowspace lies in the preimage, under the two §5.1 quotient maps, of
its triple-quotient rowspace `Q2`.  Pure quotient geometry (the `s = 2` analog of
`Basis26.firstRowSpace_le_tripleQuotientComap`).
-/
theorem Basis26.thirdRowSpace_le_tripleQuotientComap :
    (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace ≤
      Submodule.comap (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        (Submodule.comap (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)) := by
  intro m hm
  rw [Submodule.mem_comap, Submodule.mem_comap,
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
  apply Submodule.mem_map_of_mem
  rw [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace]
  exact Submodule.mem_map_of_mem
    (show m ∈ NormalForm.Assembly.generatedFactorRowSpace A 2 from hm)

/--
**`M₃` rowspace in the span of its block.**  `M₃`'s rowspace lies in the span of the
`M₃`-block basis vectors of the form-(18) ambient basis.

Chaining the level-1 (fourwise) and level-2 (first-three) `span = comap`
reductions and the two generic map-span lemmas yields
`span(b '' M₃block) = comap fourwise (comap firstThree (span(FullVariableFamily ''
IsM3)))`; the `≤` `M₃` restriction-span inclusion then bounds `Q2` below that span, and
monotonicity of the two `comap`s composes with the `s = 2` case
`Basis26.thirdRowSpace_le_tripleQuotientComap`.
-/
theorem Basis26.thirdRowSpace_le_span_thirdRowBlock :
    (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace ≤
      Submodule.span F2
        (NormalForm.ambientBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isThirdRowVariable (fun _ => True))
              (fun _ => True) :
            Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) := by
  rw [Basis26.span_thirdRowBlock_eq_fourwiseComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowInner_lift A hnormal hPairDis hUsup
      (Set.ofPred <| Sum.elim Basis26.isThirdRowVariable (fun _ => True) :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))),
    Basis26.span_thirdRowInner_eq_firstThreeComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowForm18_lift A (U := U)
      (Set.ofPred Basis26.isThirdRowVariable :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))]
  refine le_trans (Basis26.thirdRowSpace_le_tripleQuotientComap A) ?_
  apply Submodule.comap_mono
  apply Submodule.comap_mono
  exact Basis26.tripleQuotient_le_span_thirdRowForm18 A (U := U) hUsup

/-- The image of `coeffMap 2` lands in M₃'s rowspace, via `rowSpace_eq`. -/
theorem Basis26.thirdCoeff_mem_rowSpace
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    data.HN.coeffMap 2 x ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace := by
  rw [← data.HN.normalForm.rowSpace_eq 2]
  exact LinearMap.mem_range_self _ x

/--
**`M₃` support theorem (ambient basis).**

If `form18Basis` is the form-(18) ambient basis `NormalForm.ambientBasis`, the repr of
`C₂ x` is supported on the `M₃` block `{g, r, a, p, q, u, w}`,
i.e. is `0` on every form-(18) variable `v, y, z` excluded from `M₃`.

Because of the `p`,`q` split the support covers both `p` and `q` (each
`M₃` row `p_j+q_j` is their sum), which is why the underlying span fact is a
strict `≤` rather than the `M₁`-style equality.
-/
theorem Basis26.thirdCoeff_support_subset
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis =
        NormalForm.ambientBasis
          A hnormal data.hPairDis data.hUsup)
    (x : Fin i → F2) :
    ↑((data.form18Basis.repr (data.HN.coeffMap 2 x)).support) ⊆ data.M3Block := by
  rw [← Module.Basis.mem_span_image]
  rw [Basis26.NormalForm.M3Block, hb]
  exact Basis26.thirdRowSpace_le_span_thirdRowBlock A hnormal
    (U := data.U) data.hPairDis data.hUsup
    (Basis26.thirdCoeff_mem_rowSpace A data x)

/--
**The `M₃` reading condition**: for every `x`, the `form18Basis` repr of `C₂ x` is supported on
`data.M3Block`.  It is stated independently of which basis `form18Basis` is.

The `M₃` counterpart of `Basis26.NormalForm.ReadsM1Block` and
`Basis26.NormalForm.ReadsM2Block`.  It holds when `form18Basis` is the ambient basis
(`Basis26.readsM3Block_of_ambient`, below) and when it is `data.migratedForm18Basis`
(`Basis26.readsM3Block_of_migrated`). -/
def Basis26.NormalForm.ReadsM3Block {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) : Prop :=
  ∀ x : Fin i → F2,
    ↑((data.form18Basis.repr (data.HN.coeffMap 2 x)).support) ⊆ data.M3Block

/-- The `M₃` reading condition holds when `form18Basis` is the ambient basis. -/
theorem Basis26.readsM3Block_of_ambient
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis =
        NormalForm.ambientBasis
          A hnormal data.hPairDis data.hUsup) :
    data.ReadsM3Block :=
  fun x => Basis26.thirdCoeff_support_subset A hnormal data hb x

/--
**Off-block vanishing of the third-row frequency.**  Under `data.ReadsM3Block`, the
dual-frequency action of the coefficient map `reprCoeffMapFun 2` (read in the form-(18) basis)
vanishes on every coordinate outside the `M₃` block.

Each basis column `reprCoeffMapFun 2 (Pi.single k 1)` is supported on the `M₃` block by
`ReadsM3Block`, so off the block every column entry is `0`, and the dual frequency (a
column-weighted sum) is `0` there.  This isolates the coordinates `v, y, z` on which the
third-row frequency must vanish.
-/
theorem Basis26.thirdCoeff_eq_zero_off_block
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hM3 : data.ReadsM3Block)
    (T : Fin i → V) (coord : data.form18BasisIndex)
    (hcoord : coord ∉ data.M3Block) :
    dualFrequencyAction
        (data.reprCoeffMapFun 2 :
          (Fin i → F2) →ₗ[F2] (data.form18BasisIndex → F2)) T coord = 0 := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  have hsupp := hM3 (Pi.single k 1)
  have hnotmem :
      coord ∉ (data.form18Basis.repr (data.HN.coeffMap 2 (Pi.single k 1))).support :=
    fun hmem => hcoord (hsupp hmem)
  have hfzero :
      data.form18Basis.repr (data.HN.coeffMap 2 (Pi.single k 1)) coord = 0 := by
    by_contra h
    exact hnotmem (Finsupp.mem_support_iff.mpr h)
  have hzero : (data.reprCoeffMapFun 2 (Pi.single k 1)) coord = 0 := by
    simpa [Basis26.NormalForm.reprCoeffMapFun,
      Basis26.NormalForm.reprCoeffMap] using hfzero
  rw [hzero, zero_smul]

end M3

end

end Grassmann.Pseudorandom
