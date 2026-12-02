import Grassmann.Pseudorandom.FourCorrelation.QuotientRanks

/-!
# Adapted base/fresh bases for Lemma 5.1

For four full-row-rank maps `A : Fin 4 → FullRowRankMap (Fin i) (Fin l)` and an omitted index
`s`, this file builds a basis of the span of the four rowspaces that consists of a *base* block,
spanning the rowspaces of the three maps other than `A s`, followed by a *fresh* block, mapping to
a basis of the quotient by that span. It is used in the fresh-block step of Lemma 5.1 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006).

The basis comes from the quotient-pullback basis of `FourCorrelation.QuotientRanks`, which lists
the fresh rows first; here it is reordered as `base ⊕ fresh`. The file proves its linear
independence and span, shows that each `A t` with `t ≠ s` factors through the base block and
`A s` through the whole family, and proves the rank identity
`i = OmittedKernelRank A s + FullFreshRank A s`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/--
The canonical quotient-pullback basis, viewed as ambient rows and reordered as
`base ⊕ fresh`.
-/
noncomputable def submoduleQuotientPullbackBaseFreshRows {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    Fin (Module.finrank K (N.comap W.subtype)) ⊕
        Fin (Module.finrank K (W.map N.mkQ)) → E :=
  fun j =>
    let b := submoduleQuotientPullbackCanonicalBasis W N
    ((b ((Equiv.sumComm _ _) j) : W) : E)

/-- The ambient base/fresh rows from the quotient-pullback basis are independent. -/
theorem submoduleQuotientPullbackBaseFreshRows_linearIndependent {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    LinearIndependent K (submoduleQuotientPullbackBaseFreshRows W N) := by
  let b := submoduleQuotientPullbackCanonicalBasis W N
  have hb : LinearIndependent K (W.subtype ∘ b) :=
    LinearIndependent.map' b.linearIndependent W.subtype (Submodule.ker_subtype W)
  let e := Equiv.sumComm (Fin (Module.finrank K (N.comap W.subtype)))
    (Fin (Module.finrank K (W.map N.mkQ)))
  have hcomp : LinearIndependent K ((W.subtype ∘ b) ∘ e) :=
    hb.comp e e.injective
  have hfamily : submoduleQuotientPullbackBaseFreshRows W N = (W.subtype ∘ b) ∘ e := by
    funext j
    rfl
  rw [hfamily]
  exact hcomp

/-- The ambient base/fresh rows from the quotient-pullback basis span `W`. -/
theorem submoduleQuotientPullbackBaseFreshRows_span {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    Submodule.span K (Set.range (submoduleQuotientPullbackBaseFreshRows W N)) = W := by
  let b := submoduleQuotientPullbackCanonicalBasis W N
  have hrange : Set.range (submoduleQuotientPullbackBaseFreshRows W N) =
      (⇑W.subtype) '' Set.range b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨b ((Equiv.sumComm _ _) j), ⟨(Equiv.sumComm _ _) j, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨j, rfl⟩, rfl⟩
      refine ⟨(Equiv.sumComm _ _).symm j, ?_⟩
      dsimp [submoduleQuotientPullbackBaseFreshRows]
      cases j <;> rfl
  rw [hrange]
  calc
    Submodule.span K ((⇑W.subtype) '' Set.range b) =
        (Submodule.span K (Set.range b)).map W.subtype := by
          rw [Submodule.map_span]
    _ = (⊤ : Submodule K W).map W.subtype := by
          rw [b.span_eq]
    _ = W := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/-- The kernel-part basis of `W` modulo `N`, viewed as ambient rows. -/
noncomputable def quotientKernelBasisAmbientRows {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (N.comap W.subtype)] :
    Fin (Module.finrank K (N.comap W.subtype)) → E :=
  fun j => ((quotientKernelBasisInclusion W N j : W) : E)

/-- The ambient kernel-part rows are linearly independent. -/
theorem quotientKernelBasisAmbientRows_linearIndependent {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (N.comap W.subtype)] :
    LinearIndependent K (quotientKernelBasisAmbientRows W N) := by
  have hW := quotientKernelBasisInclusion_linearIndependent W N
  exact LinearIndependent.map' hW W.subtype (Submodule.ker_subtype W)

/--
If `N ≤ W`, the ambient kernel-part rows span exactly `N`.

This is the base-row statement needed for Lemma 5.1: after adapting the
four-row span modulo the other-three span, the base block recovers the whole
other-three rowspace.
-/
theorem quotientKernelBasisAmbientRows_span_of_le {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (N.comap W.subtype)] (hle : N ≤ W) :
    Submodule.span K (Set.range (quotientKernelBasisAmbientRows W N)) = N := by
  have hspanW := quotientKernelBasisInclusion_span W N
  have hrange : Set.range (quotientKernelBasisAmbientRows W N) =
      (⇑W.subtype) '' Set.range (quotientKernelBasisInclusion W N) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange]
  calc
    Submodule.span K ((⇑W.subtype) '' Set.range (quotientKernelBasisInclusion W N)) =
        (Submodule.span K (Set.range (quotientKernelBasisInclusion W N))).map W.subtype := by
          rw [Submodule.map_span]
    _ = (N.comap W.subtype).map W.subtype := by
          rw [hspanW]
    _ = N := by
          ext x
          constructor
          · rintro ⟨w, hwN, rfl⟩
            exact hwN
          · intro hxN
            exact ⟨⟨x, hle hxN⟩, hxN, rfl⟩

/-- The base block of a quotient-pullback basis as a full-row-rank map. -/
noncomputable def submoduleQuotientPullbackBaseFullRowRankMap {ι : Type*}
    (W N : Submodule F2 (ι → F2)) [Module.Finite F2 (N.comap W.subtype)] :
    FullRowRankMap (Fin (Module.finrank F2 (N.comap W.subtype))) ι :=
  FullRowRankMap.ofRows (quotientKernelBasisAmbientRows W N)
    (quotientKernelBasisAmbientRows_linearIndependent W N)

/-- The base block full-row-rank map represents exactly `N` when `N ≤ W`. -/
theorem rowSpace_submoduleQuotientPullbackBaseFullRowRankMap {ι : Type*}
    (W N : Submodule F2 (ι → F2)) [Module.Finite F2 (N.comap W.subtype)]
    (hle : N ≤ W) :
    (submoduleQuotientPullbackBaseFullRowRankMap W N).rowSpace = N := by
  rw [submoduleQuotientPullbackBaseFullRowRankMap, FullRowRankMap.rowSpace_ofRows]
  exact quotientKernelBasisAmbientRows_span_of_le W N hle

/-- The base-coordinate index for the other-three span inside the four-row span. -/
abbrev FourCorrelation.AdaptedBasis.BaseIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :=
  Fin (Module.finrank F2 ((FullRowRankMap.otherThreeRowSpaceSpan A s).comap
    (FullRowRankMap.fourRowSpaceSpan A).subtype))

/-- The full-row-rank map represented by the base block of the Lemma 5.1 adapted basis. -/
noncomputable def FourCorrelation.AdaptedBasis.otherThreeBaseRowMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FullRowRankMap (FourCorrelation.AdaptedBasis.BaseIndex A s) (Fin l) :=
  submoduleQuotientPullbackBaseFullRowRankMap (FullRowRankMap.fourRowSpaceSpan A)
    (FullRowRankMap.otherThreeRowSpaceSpan A s)

/-- The Lemma 5.1 base block represents exactly the other-three rowspace. -/
theorem FourCorrelation.AdaptedBasis.rowSpace_otherThreeBaseRowMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.otherThreeBaseRowMap A s).rowSpace =
      FullRowRankMap.otherThreeRowSpaceSpan A s := by
  exact rowSpace_submoduleQuotientPullbackBaseFullRowRankMap
    (FullRowRankMap.fourRowSpaceSpan A) (FullRowRankMap.otherThreeRowSpaceSpan A s)
    (FullRowRankMap.otherThreeRowSpaceSpan_le_fourRowSpaceSpan A s)

/-- A non-omitted input matrix factors through the Lemma 5.1 base block. -/
noncomputable def FourCorrelation.AdaptedBasis.nonOmittedFactorMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s t : Fin 4) (hts : t ≠ s) :
    FullRowRankMap (Fin i) (FourCorrelation.AdaptedBasis.BaseIndex A s) :=
  FullRowRankMap.factorThroughRowSpace (FourCorrelation.AdaptedBasis.otherThreeBaseRowMap A s) (A t) (by
    rw [FourCorrelation.AdaptedBasis.rowSpace_otherThreeBaseRowMap]
    exact FullRowRankMap.rowSpace_le_otherThreeRowSpaceSpan_of_ne A hts)

/-- Composing the base block with the non-omitted factor map recovers the original map. -/
theorem FourCorrelation.AdaptedBasis.comp_otherThreeBaseRowMap_nonOmittedFactorMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s t : Fin 4) (hts : t ≠ s) :
    (FourCorrelation.AdaptedBasis.otherThreeBaseRowMap A s).comp
        (FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s t hts) = A t := by
  exact FullRowRankMap.comp_factorThroughRowSpace (FourCorrelation.AdaptedBasis.otherThreeBaseRowMap A s)
    (A t) (by
      rw [FourCorrelation.AdaptedBasis.rowSpace_otherThreeBaseRowMap]
      exact FullRowRankMap.rowSpace_le_otherThreeRowSpaceSpan_of_ne A hts)

/--
For `t ≠ s`, the tuple action of `A t` factors through the base block: it equals the action of
`nonOmittedFactorMap A s t hts` applied after the action of `otherThreeBaseRowMap A s`.
-/
theorem FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base {i l : ℕ} {V : Type*}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s t : Fin 4) (hts : t ≠ s)
    (x : HVertex (Fin l) V) :
    tupleLinearMapAction
        ((A t : FullRowRankMap (Fin i) (Fin l)) : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x =
      tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s t hts :
            FullRowRankMap (Fin i) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin i → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2))
        (tupleLinearMapAction
          ((FourCorrelation.AdaptedBasis.otherThreeBaseRowMap A s :
              FullRowRankMap (FourCorrelation.AdaptedBasis.BaseIndex A s) (Fin l)) :
            (FourCorrelation.AdaptedBasis.BaseIndex A s → F2) →ₗ[F2] (Fin l → F2)) x) := by
  rw [tupleLinearMapAction_comp]
  have hcomp := FourCorrelation.AdaptedBasis.comp_otherThreeBaseRowMap_nonOmittedFactorMap A s t hts
  exact congrArg (fun B : FullRowRankMap (Fin i) (Fin l) =>
    tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) hcomp.symm

/-- The fresh rank: the dimension of the image of the four-row span in the quotient by the span
of the rowspaces other than `A s`. -/
abbrev FourCorrelation.AdaptedBasis.FullFreshRank {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) : ℕ :=
  Module.finrank F2 ((FullRowRankMap.fourRowSpaceSpan A).map
    (FullRowRankMap.otherThreeRowSpaceSpan A s).mkQ)

/-- The fresh-coordinate index for the four-row span modulo the other-three span. -/
abbrev FourCorrelation.AdaptedBasis.FreshIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :=
  Fin (FourCorrelation.AdaptedBasis.FullFreshRank A s)

/-- The adapted `base ⊕ fresh` row family of Lemma 5.1, spanning the four-row span. -/
noncomputable def FourCorrelation.AdaptedBasis.baseFreshRows {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → Fin l → F2 :=
  submoduleQuotientPullbackBaseFreshRows (FullRowRankMap.fourRowSpaceSpan A)
    (FullRowRankMap.otherThreeRowSpaceSpan A s)

/--
The explicit base full-row-rank map and the base half of the reordered
quotient-pullback rows have the same ambient rows.
-/
theorem FourCorrelation.AdaptedBasis.otherThreeBaseRowMap_apply_single_eq_baseFreshRows_inl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : FourCorrelation.AdaptedBasis.BaseIndex A s) :
    ((FourCorrelation.AdaptedBasis.otherThreeBaseRowMap A s :
      FullRowRankMap (FourCorrelation.AdaptedBasis.BaseIndex A s) (Fin l)) :
        (FourCorrelation.AdaptedBasis.BaseIndex A s → F2) →ₗ[F2] (Fin l → F2))
      (Pi.single j (1 : F2)) =
      FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl j) := by
  rw [FourCorrelation.AdaptedBasis.otherThreeBaseRowMap]
  rw [submoduleQuotientPullbackBaseFullRowRankMap]
  rw [FullRowRankMap.ofRows_apply_single]
  dsimp [FourCorrelation.AdaptedBasis.baseFreshRows, submoduleQuotientPullbackBaseFreshRows,
    quotientKernelBasisAmbientRows, quotientKernelBasisInclusion]
  simp [submoduleQuotientPullbackCanonicalBasis,
    NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis]
  rfl

/--
The tuple action of the other-three base block is the base-coordinate tuple of
the full adapted `base ⊕ fresh` row family.
-/
theorem FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase
    {i l : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (x : HVertex (Fin l) V) :
    tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.otherThreeBaseRowMap A s :
          FullRowRankMap (FourCorrelation.AdaptedBasis.BaseIndex A s) (Fin l)) :
          (FourCorrelation.AdaptedBasis.BaseIndex A s → F2) →ₗ[F2] (Fin l → F2)) x =
      fun j : FourCorrelation.AdaptedBasis.BaseIndex A s =>
        frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl j)) := by
  ext j
  rw [tupleLinearMapAction]
  rw [FourCorrelation.AdaptedBasis.otherThreeBaseRowMap_apply_single_eq_baseFreshRows_inl]

/-- The adapted base/fresh rows are linearly independent. -/
theorem FourCorrelation.AdaptedBasis.baseFreshRows_linearIndependent {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    LinearIndependent F2 (FourCorrelation.AdaptedBasis.baseFreshRows A s) := by
  exact submoduleQuotientPullbackBaseFreshRows_linearIndependent
    (FullRowRankMap.fourRowSpaceSpan A) (FullRowRankMap.otherThreeRowSpaceSpan A s)

/-- The adapted base/fresh rows span the full four-row span. -/
theorem FourCorrelation.AdaptedBasis.baseFreshRows_span {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Submodule.span F2 (Set.range (FourCorrelation.AdaptedBasis.baseFreshRows A s)) =
      FullRowRankMap.fourRowSpaceSpan A := by
  exact submoduleQuotientPullbackBaseFreshRows_span
    (FullRowRankMap.fourRowSpaceSpan A) (FullRowRankMap.otherThreeRowSpaceSpan A s)

/-- The adapted base/fresh row family as a full-row-rank map. -/
noncomputable def FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FullRowRankMap (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s)
      (Fin l) :=
  FullRowRankMap.ofRows (FourCorrelation.AdaptedBasis.baseFreshRows A s)
    (FourCorrelation.AdaptedBasis.baseFreshRows_linearIndependent A s)

/-- The full adapted base/fresh map evaluates tuples by its adapted rows. -/
theorem FourCorrelation.AdaptedBasis.tupleLinearMapAction_baseFreshFullRowRankMap
    {i l : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (x : HVertex (Fin l) V) :
    tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s :
            FullRowRankMap (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s)
              (Fin l)) :
          (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
            (Fin l → F2)) x =
      fun k => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s k) := by
  ext k
  rw [tupleLinearMapAction]
  rw [FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap]
  rw [FullRowRankMap.ofRows_apply_single]

/-- The adapted base/fresh full-row-rank map represents the full four-row span. -/
theorem FourCorrelation.AdaptedBasis.rowSpace_baseFreshFullRowRankMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s).rowSpace =
      FullRowRankMap.fourRowSpaceSpan A := by
  rw [FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap, FullRowRankMap.rowSpace_ofRows]
  exact FourCorrelation.AdaptedBasis.baseFreshRows_span A s

/--
The fresh rank equals the dimension of the image of the rowspace of `A s` in the quotient by
the span of the other three rowspaces.
-/
theorem FourCorrelation.AdaptedBasis.fullFreshRank_eq_omittedQuotientRank {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FourCorrelation.AdaptedBasis.FullFreshRank A s =
      Module.finrank F2
        ((A s).rowSpace.map (FullRowRankMap.otherThreeRowSpaceSpan A s).mkQ) := by
  rw [FourCorrelation.AdaptedBasis.FullFreshRank]
  rw [FourCorrelation.QuotientRanks.fourRowSpaceSpan_quotientImage_eq_rowSpace_quotientImage]

/-- If the rowspace of `A s` is not contained in the span of the other three, the fresh block is
nonempty: `0 < FullFreshRank A s`. -/
theorem FourCorrelation.AdaptedBasis.fullFreshRank_pos_of_not_le {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    0 < FourCorrelation.AdaptedBasis.FullFreshRank A s := by
  rw [FourCorrelation.AdaptedBasis.fullFreshRank_eq_omittedQuotientRank]
  exact FourCorrelation.QuotientRanks.rowSpace_quotientImage_finrank_pos_of_not_le A s hnot

/-- The dimension of the intersection of the rowspace of `A s` with the span of the other three
rowspaces (the kernel of the quotient map restricted to the rowspace of `A s`). -/
abbrev FourCorrelation.AdaptedBasis.OmittedKernelRank {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) : ℕ :=
  Module.finrank F2
    ((FullRowRankMap.otherThreeRowSpaceSpan A s).comap (A s).rowSpace.subtype)

/--
Rank–nullity for the rowspace of `A s` under the quotient by the other three rowspaces:
`i = OmittedKernelRank A s + FullFreshRank A s`.
-/
theorem FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    i = FourCorrelation.AdaptedBasis.OmittedKernelRank A s + FourCorrelation.AdaptedBasis.FullFreshRank A s := by
  have hsplit := FourCorrelation.QuotientRanks.rowSpace_quotientImage_add_kernelPart_eq A s
  have hfresh := FourCorrelation.AdaptedBasis.fullFreshRank_eq_omittedQuotientRank A s
  calc
    i = Module.finrank F2
          ((A s).rowSpace.map (FullRowRankMap.otherThreeRowSpaceSpan A s).mkQ) +
        FourCorrelation.AdaptedBasis.OmittedKernelRank A s := hsplit.symm
    _ = FourCorrelation.AdaptedBasis.OmittedKernelRank A s +
        Module.finrank F2
          ((A s).rowSpace.map (FullRowRankMap.otherThreeRowSpaceSpan A s).mkQ) := by
          rw [Nat.add_comm]
    _ = FourCorrelation.AdaptedBasis.OmittedKernelRank A s + FourCorrelation.AdaptedBasis.FullFreshRank A s := by
          rw [hfresh]

/-- The factor of `A s` through the adapted `base ⊕ fresh` row map. -/
noncomputable def FourCorrelation.AdaptedBasis.omittedFactorMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FullRowRankMap (Fin i) (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s) :=
  FullRowRankMap.factorThroughRowSpace (FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s) (A s) (by
    rw [FourCorrelation.AdaptedBasis.rowSpace_baseFreshFullRowRankMap]
    exact FullRowRankMap.rowSpace_le_fourRowSpaceSpan A s)

/-- Composing the adapted base/fresh map with the omitted factor recovers `A s`. -/
theorem FourCorrelation.AdaptedBasis.comp_baseFreshFullRowRankMap_omittedFactorMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s).comp
        (FourCorrelation.AdaptedBasis.omittedFactorMap A s) = A s := by
  exact FullRowRankMap.comp_factorThroughRowSpace (FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s)
    (A s) (by
      rw [FourCorrelation.AdaptedBasis.rowSpace_baseFreshFullRowRankMap]
      exact FullRowRankMap.rowSpace_le_fourRowSpaceSpan A s)

/--
The tuple action of `A s` factors through the adapted `base ⊕ fresh` coordinates: it equals the
action of `omittedFactorMap A s` applied after the action of `baseFreshFullRowRankMap A s`.
-/
theorem FourCorrelation.AdaptedBasis.tupleLinearMapAction_omitted_eq_baseFresh {i l : ℕ} {V : Type*}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (x : HVertex (Fin l) V) :
    tupleLinearMapAction
        ((A s : FullRowRankMap (Fin i) (Fin l)) : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x =
      tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.omittedFactorMap A s :
            FullRowRankMap (Fin i) (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s)) :
          (Fin i → F2) →ₗ[F2]
            (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2))
        (tupleLinearMapAction
          ((FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s :
              FullRowRankMap (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s)
                (Fin l)) :
            (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
              (Fin l → F2)) x) := by
  rw [tupleLinearMapAction_comp]
  have hcomp := FourCorrelation.AdaptedBasis.comp_baseFreshFullRowRankMap_omittedFactorMap A s
  exact congrArg (fun B : FullRowRankMap (Fin i) (Fin l) =>
    tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) hcomp.symm

end Grassmann.Pseudorandom
