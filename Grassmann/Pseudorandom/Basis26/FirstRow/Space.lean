import Grassmann.Pseudorandom.Basis26.FirstRow.Display

/-!
# First-row support subspace

The `M₁` block of the form-(18) ambient basis index and the support theorem for the first
row of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006): the span of the `M₁`-block basis vectors is exactly `M₁`'s rowspace, so a
vector of that rowspace has form-(18) coordinates only on the eq. (26) `M₁` variables
(§5.2, §5.5). The file ends with `m1K1SourceCoord_mem_firstRowSpace`: each of the seven `K₁`
source coordinates of eq. (29) lies in `M₁`'s rowspace.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
## The M₁ alignment support theorem

The form-(18) basis coordinates of a vector in M₁'s rowspace vanish off the M₁ block: such a
vector is supported only on the eq. (26) M₁ variables `{g, r, v, p, u, y}` and is zero on
the M₂/M₃-specific form-(18) variables `{q, w, a, z}`.

The proof is a double quotient-pullback span argument:

* the generic algebraic core `Basis26.span_pullbackCompletion_eq_comap`
  says that for a map `f`, the span of a family that hits a target `S` in the
  image together with a family spanning `ker f` equals the full preimage
  `comap f S`;
* applied at the fourwise and first-three quotient levels it shows that the M₁
  block of the form-(18) ambient basis spans all of M₁'s rowspace, because
  the M₁ form-(18) variables `v, p, u, y` span `Q0` downstairs and the two
  kernel blocks fill in the killed parts;
* `Module.Basis.mem_span_image` then converts "lies in the span of the M₁
  block basis vectors" into "repr support ⊆ M₁ block".
-/

/--
Generic quotient-pullback span identity in preimage form.

If the `v`-family spans `LinearMap.ker f` and `S` is the image of the span of
the `u`-family, then the span of `range u ∪ range v` is exactly the preimage
`Submodule.comap f S`.  This is the `= comap` strengthening of
`NormalForm.PullbackBasis.span_pullback_completion_eq_top`: instead of `S = range f`
(yielding `= ⊤`) we keep `S` arbitrary and land on the preimage.
-/

theorem Basis26.span_pullbackCompletion_eq_comap
    {K E F : Type*} [DivisionRing K] [AddCommGroup E] [AddCommGroup F]
    [Module K E] [Module K F] {ι κ : Type*}
    (f : E →ₗ[K] F) (u : ι → E) (v : κ → E)
    (hv : Submodule.span K (Set.range v) = LinearMap.ker f) :
    Submodule.span K (Set.range u ∪ Set.range v) =
      Submodule.comap f ((Submodule.span K (Set.range u)).map f) := by
  apply le_antisymm
  · rw [Submodule.span_union]
    refine sup_le ?_ ?_
    · refine Submodule.span_le.2 ?_
      rintro x ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
    · rw [hv]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_comap, hx]
      exact Submodule.zero_mem _
  · intro x hx
    rw [Submodule.mem_comap] at hx
    obtain ⟨y, hy, hfy⟩ := hx
    have hdiff_ker : x - y ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]; simp [map_sub, hfy]
    have hdiff_v : x - y ∈ Submodule.span K (Set.range v) := by rw [hv]; exact hdiff_ker
    have hxeq : x = y + (x - y) := by abel
    rw [hxeq, Submodule.span_union]
    exact Submodule.add_mem _
      ((le_sup_left : Submodule.span K (Set.range u) ≤ _) hy)
      ((le_sup_right : Submodule.span K (Set.range v) ≤ _) hdiff_v)

/-- The M₁ predicate on the form-(18) full-variable index: it holds exactly on the first-row
variables `v, p, u, y` (the generic `NormalForm.FirstThree.coreTailFullVariableIsFirstRow`). -/
def Basis26.isFirstRowVariable {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)} :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U → Prop :=
  NormalForm.FirstThree.coreTailFullVariableIsFirstRow
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (α := Module.Basis.ofVectorSpaceIndex F2 U)

/--
The M₁ block of the eq.(26) form-(18) basis index
`(FullVariableIndex ⊕ Fin firstThreeIntersection) ⊕ Fin fourwiseIntersection`.

Per eq.(26), `M₁x = g, r(1), v, p, u, y`.  In the ambient basis this is:

* the whole `Fin fourwiseIntersection` block (`g`, since `g ⊆ M₁`),
* the whole `Fin firstThreeIntersection` block (the `r` rows: `M₁∩M₂∩M₃ ⊆ M₁`),
* the M₁ form-(18) variables `v, p, u, y` (= `Basis26.isFirstRowVariable`).

It excludes the form-(18) variables `a, q, w, z` (the M₂/M₃-specific blocks),
so the set is a proper subset of the index.
-/
def Basis26.NormalForm.M1Block {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Set data.form18BasisIndex :=
  Set.ofPred <| Sum.elim
    (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
    (fun _ => True)

/-! ### Geometric core: M₁ rowspace lies in the span of the M₁-block basis vectors -/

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

/--
The form-(18) ambient basis at a `Sum.inl` index is the original-ambient
lift; at a `Sum.inr` index it is the fourwise-intersection kernel vector.  This
follows from `Module.Basis.mk_apply` since the basis is `Basis.mk` over
`Sum.elim lift kernel`.
-/
theorem Basis26.originalBasis_apply_firstThree
    (j :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    NormalForm.ambientBasis
        A hnormal hPairDis hUsup (Sum.inl j) =
      NormalForm.ambientLift
        A hnormal hPairDis hUsup j := by
  rw [NormalForm.ambientBasis,
    NormalForm.PullbackBasis.quotientPullbackCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply, Sum.elim_inl]

/-- The fourwise-intersection kernel image of the form-(18) basis. -/
theorem Basis26.originalBasis_apply_fourwise
    (k :
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    NormalForm.ambientBasis
        A hnormal hPairDis hUsup (Sum.inr k) =
      ((Module.finBasisOfFinrankEq F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A) rfl k :
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) :
        Fin (FullRowRankMap.fourRowSpaceDim A) → F2) := by
  rw [NormalForm.ambientBasis,
    NormalForm.PullbackBasis.quotientPullbackCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply, Sum.elim_inr]

/--
The image of the form-(18) basis on the M₁ block decomposes as the
original-ambient lift of the M₁ *inner* index together with the whole
fourwise-intersection kernel block.

`M₁ inner` = `{Sum.inl fvi | M₁ form-(18) var} ∪ range Sum.inr` ⊆
`FullVariableIndex ⊕ Fin firstThreeIntersection`; the fourwise kernel block is
`range Sum.inr` ⊆ the whole index.
-/
theorem Basis26.originalBasis_image_firstRowBlock :
    NormalForm.ambientBasis
        A hnormal hPairDis hUsup ''
      (Set.ofPred <| Sum.elim
          (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
          (fun _ => True) :
        Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) =
      NormalForm.ambientLift
          A hnormal hPairDis hUsup ''
        (Set.ofPred <| Sum.elim Basis26.isFirstRowVariable (fun _ => True)) ∪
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
      refine ⟨j, hcoord, ?_⟩
      exact (Basis26.originalBasis_apply_firstThree A hnormal hPairDis hUsup j).symm
    | inr k =>
      right
      refine ⟨k, ?_⟩
      exact (Basis26.originalBasis_apply_fourwise A hnormal hPairDis hUsup k).symm
  · rintro (⟨j, hj, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Sum.inl j, hj,
        Basis26.originalBasis_apply_firstThree A hnormal hPairDis hUsup j⟩
    · exact ⟨Sum.inr k, trivial,
        Basis26.originalBasis_apply_fourwise A hnormal hPairDis hUsup k⟩

/--
Level-1 (fourwise quotient) reduction.

The span of the M₁ block of the ambient basis is the preimage, under the
fourwise quotient map, of the image of the span of the M₁ *inner* lifts.  This is
the generic `span = comap` pullback applied at `f = fourwiseIntersection.mkQ`,
whose kernel is exactly spanned by the basis's fourwise-kernel block.
-/
theorem Basis26.span_firstRowBlock_eq_fourwiseComap :
    Submodule.span F2
        (NormalForm.ambientBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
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
              (Set.ofPred <| Sum.elim Basis26.isFirstRowVariable (fun _ => True)))).map
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ) := by
  set N := NormalForm.Assembly.generatedFactorFourwiseIntersection A with hN
  set Min :=
    (Set.ofPred <| Sum.elim Basis26.isFirstRowVariable (fun _ => True) :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) with hMin
  set lift := NormalForm.ambientLift
    A hnormal hPairDis hUsup with hlift
  rw [Basis26.originalBasis_image_firstRowBlock A hnormal hPairDis hUsup]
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

/-- Fourwise-quotient ambient basis on a `Sum.inl` index = fourwise-quotient lift. -/
theorem Basis26.quotientBasis_apply_form18
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :
    NormalForm.fourwiseBasis
        A hnormal hPairDis hUsup (Sum.inl j) =
      NormalForm.fourwiseLift A U j := by
  rw [NormalForm.fourwiseBasis,
    NormalForm.PullbackBasis.quotientPullbackCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply, Sum.elim_inl]

/-- Fourwise-quotient ambient basis on a `Sum.inr` index = firstThree kernel. -/
theorem Basis26.quotientBasis_apply_firstThreeKernel
    (k :
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    NormalForm.fourwiseBasis
        A hnormal hPairDis hUsup (Sum.inr k) =
      ((Module.finBasisOfFinrankEq F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) rfl k :
          NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :
        (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) := by
  rw [NormalForm.fourwiseBasis,
    NormalForm.PullbackBasis.quotientPullbackCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply, Sum.elim_inr]

/--
Pushing the span of the M₁-inner original-ambient lifts through the fourwise
quotient map yields the span of the fourwise-quotient ambient basis on the same
M₁-inner index set, because `fourwiseInt.mkQ ∘ lift = FourwiseQuotientAmbientBasis`.
-/
theorem Basis26.map_firstRowInner_lift
    (S :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) :
    (Submodule.span F2
        (NormalForm.ambientLift
            A hnormal hPairDis hUsup '' S)).map
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ =
      Submodule.span F2
        (NormalForm.fourwiseBasis
            A hnormal hPairDis hUsup '' S) := by
  rw [Submodule.map_span, ← Set.image_comp]
  congr 1
  apply Set.image_congr
  intro j _
  exact NormalForm.ambientLift_mkQ
    A hnormal hPairDis hUsup j

/--
Level-2 (first-three quotient) image decomposition of the fourwise-quotient
ambient basis on the M₁-inner index: the M₁ form-(18) lifts together with the
whole first-three intersection kernel block.
-/
theorem Basis26.quotientBasis_image_firstRowInner :
    NormalForm.fourwiseBasis
        A hnormal hPairDis hUsup ''
      (Set.ofPred <| Sum.elim Basis26.isFirstRowVariable (fun _ => True) :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) =
      NormalForm.fourwiseLift A U ''
        (Set.ofPred Basis26.isFirstRowVariable :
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

/--
Level-2 (first-three quotient) reduction.  The span of the fourwise-quotient
ambient basis on the M₁-inner index equals the preimage, under the first-three
quotient map, of the image of the span of the M₁ form-(18) lifts.
-/
theorem Basis26.span_firstRowInner_eq_firstThreeComap :
    Submodule.span F2
        (NormalForm.fourwiseBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim Basis26.isFirstRowVariable (fun _ => True) :
            Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))))) =
      Submodule.comap (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        ((Submodule.span F2
            (NormalForm.fourwiseLift A U ''
              (Set.ofPred Basis26.isFirstRowVariable :
                Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A
                  U)))).map
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ) := by
  rw [Basis26.quotientBasis_image_firstRowInner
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
        (Set.ofPred Basis26.isFirstRowVariable :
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
    (Set.ofPred Basis26.isFirstRowVariable :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))] at hgen
  exact hgen

/--
Pushing the span of the M₁ form-(18) fourwise-quotient lifts through the
first-three quotient map yields the span of the full-variable family on the same
M₁ form-(18) index set, because `firstThreeInt.mkQ ∘ FourwiseQuotientLift =
FullVariableFamily`.
-/
theorem Basis26.map_firstRowForm18_lift
    (S : Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) :
    (Submodule.span F2
        (NormalForm.fourwiseLift A U '' S)).map
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ =
      Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U '' S) := by
  rw [Submodule.map_span, ← Set.image_comp]
  congr 1
  apply Set.image_congr
  intro j _
  exact NormalForm.fourwiseLift_mkQ
    A (U := U) j

/--
§5.2 `M₁` restriction-span identity: the M₁ form-(18) variables `v, p, u, y`
span exactly the M₁ triple-quotient rowspace `Q0`.

This is the form-(18) face of the alignment: the M₁ subset
`Basis26.isFirstRowVariable` of the full-variable family spans the same
space as the first-row form-(18) family
`NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily` (whose span is
`Q0` by `NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_span_eq`).

The two families agree on the `y` tail (literally `FirstTailFamily` on both
sides) and have equal span on the `v, p, u` core (the M₁ restriction of
`CoreVariableFamily` = `CorrectedFirstVariableFamily`, whose span is the first
interactive core `Acore` by `ThreeRowNormalForm.correctedFirstVariableFamily_span`,
and `FirstCoreForm18Family` = `FirstRowPaperBasis` also spans `Acore`).
-/
theorem Basis26.span_firstRowForm18_eq_tripleQuotient :
    Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          (Set.ofPred Basis26.isFirstRowVariable :
            Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 := by
  -- The full-variable family is the generic §5.2 core/tail family with
  -- `A := Q0`, `B := Q1`, `C := Core`, `U := U`, `a := Basis.ofVectorSpace F2 U`,
  -- and the M₁ predicate is the generic `CoreTailFullVariableIsFirstRow`.
  -- The generic §5.2 helper proves the M₁ subset `{v, p, u, y}` spans `A = Q0`.
  exact NormalForm.FirstThree.coreTailFullVariableFamily_image_isFirstRow_span
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (U := U)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    (Module.Basis.ofVectorSpace F2 U)

/--
M₁'s original rowspace lies in the preimage, under the two §5.1 quotient maps, of
its triple-quotient rowspace `Q0`.  Pure quotient geometry:
`Q0 = (FourwiseQuotientRowSpace A 0).map firstThreeInt.mkQ` and
`FourwiseQuotientRowSpace A 0 = (M₁ rowspace).map fourwiseInt.mkQ`.
-/
theorem Basis26.firstRowSpace_le_tripleQuotientComap :
    (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace ≤
      Submodule.comap (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        (Submodule.comap (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)) := by
  intro m hm
  rw [Submodule.mem_comap, Submodule.mem_comap,
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
  apply Submodule.mem_map_of_mem
  rw [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace]
  exact Submodule.mem_map_of_mem
    (show m ∈ NormalForm.Assembly.generatedFactorRowSpace A 0 from hm)

/--
M₁'s rowspace lies in the span of the M₁-block
basis vectors of the form-(18) ambient basis.

Chaining the level-1 (fourwise) and level-2 (first-three) `span = comap`
reductions, the map-span identities, and the §5.2 M₁ restriction-span identity:
`span(b '' M₁block) = comap fourwise.mkQ (comap firstThree.mkQ Q0)`, which
contains M₁'s rowspace by `Basis26.firstRowSpace_le_tripleQuotientComap`.
-/
theorem Basis26.firstRowSpace_le_span_firstRowBlock :
    (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace ≤
      Submodule.span F2
        (NormalForm.ambientBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
              (fun _ => True) :
            Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) := by
  rw [Basis26.span_firstRowBlock_eq_fourwiseComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowInner_lift A hnormal hPairDis hUsup
      (Set.ofPred <| Sum.elim Basis26.isFirstRowVariable (fun _ => True) :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))),
    Basis26.span_firstRowInner_eq_firstThreeComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowForm18_lift A (U := U)
      (Set.ofPred Basis26.isFirstRowVariable :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)),
    Basis26.span_firstRowForm18_eq_tripleQuotient A (U := U)]
  exact Basis26.firstRowSpace_le_tripleQuotientComap A

/-- A vector in the first rowspace has zero form-(18) coordinate on
every mixed-right `q` variable.  This is the pointwise form of the M₁ support
theorem used by the equation-(30) static shear. -/
theorem Basis26.firstRow_repr_mixedQ_eq_zero
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace)
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    (NormalForm.ambientBasis
        A hnormal hPairDis hUsup).repr x
        (Sum.inl (Sum.inl
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi))) = 0 := by
  let b :=
    NormalForm.ambientBasis
      A hnormal hPairDis hUsup
  let M1 : Set
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
    Set.ofPred <| Sum.elim
      (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
      (fun _ => True)
  have hsupp : ↑((b.repr x).support) ⊆ M1 := by
    rw [← Module.Basis.mem_span_image]
    exact Basis26.firstRowSpace_le_span_firstRowBlock A hnormal hPairDis hUsup hx
  have hnotM1 :
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)) ∉ M1 := by
    intro h
    change
      Basis26.isFirstRowVariable
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) at h
    change False at h
    exact h
  apply Finsupp.notMem_support_iff.mp
  exact fun hmem => hnotM1 (hsupp hmem)

/--
Reverse triple-quotient inclusion.  The double-comap
pullback of M₁'s triple-quotient rowspace `Q0` lies back inside M₁'s rowspace `W`.

Unlike `Basis26.firstRowSpace_le_tripleQuotientComap` (the forward inclusion),
this reverse direction holds because the composite-quotient kernel
`ker (firstThree.mkQ ∘ fourwise.mkQ) = M₁∩M₂∩M₃` is itself contained in `W`:
`comap f₂ Q0 = FourwiseQuotientRowSpace 0 ⊔ ker f₂ = FourwiseQuotientRowSpace 0`
(since `firstThreeIntersection ≤ FourwiseQuotientRowSpace 0` by `inf_le`), and
`comap f₁ (FourwiseQuotientRowSpace 0) = W ⊔ ker f₁ = W` (since the fourwise
intersection `≤ W = GeneratedFactorRowSpace 0` by `inf_le`).  Both `⊔` collapse to
the left factor, giving `comap f₁ (comap f₂ Q0) = W`. -/
theorem Basis26.tripleQuotientComap_le_firstRowSpace :
    Submodule.comap (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        (Submodule.comap (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)) ≤
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  have hP_le :
      NormalForm.Assembly.generatedFactorFirstThreeIntersection A ≤
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 := by
    rw [NormalForm.Assembly.generatedFactorFirstThreeIntersection]
    exact inf_le_left.trans inf_le_left
  have hN_le :
      NormalForm.Assembly.generatedFactorFourwiseIntersection A ≤
        NormalForm.Assembly.generatedFactorRowSpace A 0 := by
    rw [NormalForm.Assembly.generatedFactorFourwiseIntersection]
    exact (inf_le_left.trans inf_le_left).trans inf_le_left
  rw [show NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 =
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ from rfl,
    Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hP_le,
    show NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 =
        (NormalForm.Assembly.generatedFactorRowSpace A 0).map
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ from rfl,
    Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hN_le]
  exact le_rfl

/--
Reverse of `Basis26.firstRowSpace_le_span_firstRowBlock`: the span of the M₁-block
of the form-(18) ambient basis lies back inside M₁'s rowspace.  Chaining
the same level-1/level-2 span↔comap reductions as the forward inclusion, then
closing with the reverse triple-quotient inclusion
`Basis26.tripleQuotientComap_le_firstRowSpace`.  Together with the forward
inclusion this pins `span (b '' M1Block) = M₁.rowSpace`. -/
theorem Basis26.span_firstRowBlock_le_firstRowSpace :
    Submodule.span F2
        (NormalForm.ambientBasis
            A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
              (fun _ => True) :
            Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) ≤
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rw [Basis26.span_firstRowBlock_eq_fourwiseComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowInner_lift A hnormal hPairDis hUsup
      (Set.ofPred <| Sum.elim Basis26.isFirstRowVariable (fun _ => True) :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))),
    Basis26.span_firstRowInner_eq_firstThreeComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowForm18_lift A (U := U)
      (Set.ofPred Basis26.isFirstRowVariable :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)),
    Basis26.span_firstRowForm18_eq_tripleQuotient A (U := U)]
  exact Basis26.tripleQuotientComap_le_firstRowSpace A

/--
Each of the seven `K₁` form-(18) source coordinates of eq. (29) lands, under the form-(18)
ambient basis, inside M₁'s rowspace (the row-side analogue of `m1Routing`), provided every
source satisfies `Eq29.sourceIsM1` (hypotheses `hsP0M1`, `hsP0ppM1`, …).

`Basis26.span_firstRowBlock_le_firstRowSpace` gives `span (b '' M1Block) ≤ M₁.rowSpace`, so
it suffices that each source coordinate lies in the `M1Block` index set, which is the
first-row (`{v,p,u,y}`) classification of the routed sources. This classification does not
follow from `m1Routing`, which only describes the image under the different
`blockSplitEquiv`; the routing-data record `Basis26.RoutingData` provides it through its
fields `sourceP0_isM1`, …, and `Grassmann.Pseudorandom.Basis26.FirstRow.SelectedFamily`
applies this theorem with them. -/
theorem m1K1SourceCoord_mem_firstRowSpace
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (sourceP0 : Fin psi7a → Eq29.AmbientSourceIndex A U)
    (sourceP0pp : Fin d0Right → Eq29.AmbientSourceIndex A U)
    (sourceP1 : Fin delta1 → Eq29.AmbientSourceIndex A U)
    (sourceY1 : Fin sigma1 → Eq29.AmbientSourceIndex A U)
    (sourceY2 : Fin sigma2 → Eq29.AmbientSourceIndex A U)
    (sourceY5 : Fin phi5 → Eq29.AmbientSourceIndex A U)
    (sourceY6 : Fin phi6 → Eq29.AmbientSourceIndex A U)
    (hsP0M1 : ∀ i, Eq29.sourceIsM1 A U (sourceP0 i))
    (hsP0ppM1 : ∀ i, Eq29.sourceIsM1 A U (sourceP0pp i))
    (hsP1M1 : ∀ i, Eq29.sourceIsM1 A U (sourceP1 i))
    (hsY1M1 : ∀ i, Eq29.sourceIsM1 A U (sourceY1 i))
    (hsY2M1 : ∀ i, Eq29.sourceIsM1 A U (sourceY2 i))
    (hsY5M1 : ∀ i, Eq29.sourceIsM1 A U (sourceY5 i))
    (hsY6M1 : ∀ i, Eq29.sourceIsM1 A U (sourceY6 i))
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    NormalForm.ambientBasis
        A hnormal hPairDis hUsup
        (m1K1SourceCoord sourceP0 sourceP0pp sourceP1 sourceY1 sourceY2 sourceY5
          sourceY6 k) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  apply Basis26.span_firstRowBlock_le_firstRowSpace A hnormal hPairDis hUsup
  apply Submodule.subset_span
  refine Set.mem_image_of_mem _ ?_
  -- Split the selected `P`/`Y` source into its seven cases and apply the
  -- corresponding routed-source witness.  `M1Block` and `Eq29.sourceIsM1`
  -- are definitionally the same predicate.
  rcases k with (((j | j) | j) | j) | ((j | j) | j)
  · exact hsY1M1 j
  · exact hsY2M1 j
  · exact hsY5M1 j
  · exact hsY6M1 j
  · exact hsP0M1 j
  · exact hsP0ppM1 j
  · exact hsP1M1 j

end

end Grassmann.Pseudorandom
