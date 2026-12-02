import Grassmann.Pseudorandom.FourCorrelation.AdaptedBasis

/-!
# Adapted quotient projections and the normal form of the omitted factor

In the adapted `base ⊕ fresh` row family of `Grassmann.Pseudorandom.FourCorrelation.AdaptedBasis`
the base rows vanish modulo the span of the three rowspaces other than `A s`, and the fresh rows
map to a basis of the quotient image. This file proves these coordinate facts and uses them to
put the omitted factor `omittedFactorMap A s` (the factor of `A s` through the adapted rows) in
normal form, for Lemma 5.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006).

## Main results

* `FourCorrelation.AdaptedProjection.adaptedQuotientMap_eq_quotientImageCoordinateMap_comp_sumRightRestriction`:
  modulo the other three rowspaces only the fresh coordinates remain.
* `FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_surjective` and
  `omittedFreshProjectionMap_ker_finrank`: the omitted factor maps onto the fresh coordinates,
  with kernel of dimension `OmittedKernelRank A s`.
* `omittedDomainSplitMap`: a change of basis of the domain `Fin i → F2` into a kernel block and a
  section of the fresh projection.
* `tupleLinearMapAction_omittedSplit_eq_base_freshShift`: after this change of basis, the kernel
  coordinates of the omitted tuple depend only on the base tuple, and the fresh coordinates are
  the fresh tuple plus a shift depending on the base tuple.

The first part of the file collects general facts on coordinate restrictions of `α ⊕ β → K` and
on quotient-image coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open FullRowRankMap
open scoped BigOperators
open Boolean

/--
Linear maps out of a finite `F₂` coefficient cube are determined by their
values on the standard coordinate vectors.
-/
theorem linearMap_ext_pi_single {κ : Type u} {M : Type v}
    [Fintype κ] [DecidableEq κ] [AddCommMonoid M] [Module F2 M]
    (A B : (κ → F2) →ₗ[F2] M)
    (h : ∀ k, A (Pi.single k (1 : F2)) = B (Pi.single k (1 : F2))) :
    A = B := by
  apply LinearMap.ext
  intro c
  calc
    A c = A (∑ k, c k • Pi.single k (1 : F2)) := by
      rw [piSingleExpansion c]
    _ = ∑ k, c k • A (Pi.single k (1 : F2)) := by
      rw [map_sum]
      simp
    _ = ∑ k, c k • B (Pi.single k (1 : F2)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [h k]
    _ = B (∑ k, c k • Pi.single k (1 : F2)) := by
      rw [map_sum]
      simp
    _ = B c := by
      rw [piSingleExpansion c]

/-- A finite frequency-combination map sends coordinate basis vectors to rows. -/
theorem frequencyCombination_apply_single {κ : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [AddCommMonoid V] [Module F2 V]
    (T : κ → V) (k : κ) :
    frequencyCombination T (Pi.single k (1 : F2)) = T k := by
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [Pi.single_eq_of_ne hjk]
    simp
  · intro hk
    simp at hk

/-- The standard coordinate vectors span the full finite function space. -/
theorem piSingle_span_eq_top {ι : Type u} [Fintype ι] [DecidableEq ι] :
    Submodule.span F2 (Set.range fun i : ι => Pi.single i (1 : F2)) = ⊤ := by
  rw [eq_top_iff]
  intro c _
  rw [← piSingleExpansion c]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩))

/-- Restrict a coefficient vector on `α ⊕ β` to its right/fresh coordinates. -/
def sumRightRestriction (K : Type*) [Semiring K] (α β : Type*) :
    (α ⊕ β → K) →ₗ[K] (β → K) where
  toFun c := fun j => c (Sum.inr j)
  map_add' := by
    intro c d
    rfl
  map_smul' := by
    intro a c
    rfl

/-- Restricting a left/base coordinate basis vector to the right coordinates gives zero. -/
theorem sumRightRestriction_single_inl (α β : Type*) [DecidableEq α] [DecidableEq β]
    (i : α) :
    sumRightRestriction F2 α β (Pi.single (Sum.inl i) (1 : F2)) = 0 := by
  ext j
  simp [sumRightRestriction]

/-- Restricting a right/fresh coordinate basis vector gives the matching basis vector. -/
theorem sumRightRestriction_single_inr (α β : Type*) [DecidableEq α] [DecidableEq β]
    (j : β) :
    sumRightRestriction F2 α β (Pi.single (Sum.inr j) (1 : F2)) =
      Pi.single j (1 : F2) := by
  ext k
  by_cases h : k = j
  · subst k
    simp [sumRightRestriction]
  · have hsum : (Sum.inr k : α ⊕ β) ≠ Sum.inr j := by
      intro hbad
      exact h (Sum.inr.inj hbad)
    dsimp [sumRightRestriction]
    rw [Pi.single_eq_of_ne hsum]
    rw [Pi.single_eq_of_ne h]

/-- Restrict a coefficient vector on `α ⊕ β` to its left/base coordinates. -/
def sumLeftRestriction (K : Type*) [Semiring K] (α β : Type*) :
    (α ⊕ β → K) →ₗ[K] (α → K) where
  toFun c := fun i => c (Sum.inl i)
  map_add' := by
    intro c d
    rfl
  map_smul' := by
    intro a c
    rfl

/-- Combine left and right coordinate maps into a map landing in `α ⊕ β` coordinates. -/
def sumCoordinateCombine (K : Type*) [Semiring K]
    (E α β : Type*) [AddCommMonoid E] [Module K E]
    (left : E →ₗ[K] (α → K)) (right : E →ₗ[K] (β → K)) :
    E →ₗ[K] (α ⊕ β → K) where
  toFun x := fun j => match j with
    | Sum.inl i => left x i
    | Sum.inr k => right x k
  map_add' := by
    intro x y
    ext j
    cases j
    · simp
    · simp
  map_smul' := by
    intro a x
    ext j
    cases j
    · simp
    · simp

/--
Evaluating a combined coefficient vector splits as the sum of the left and
right frequency combinations.
-/
theorem frequencyCombination_sumCoordinateCombine {E α β V : Type*}
    [AddCommMonoid E] [Module F2 E] [Fintype α] [Fintype β]
    [AddCommMonoid V] [Module F2 V]
    (left : E →ₗ[F2] (α → F2)) (right : E →ₗ[F2] (β → F2))
    (y : HVertex (α ⊕ β) V) (c : E) :
    frequencyCombination y (sumCoordinateCombine F2 E α β left right c) =
      frequencyCombination (fun a : α => y (Sum.inl a)) (left c) +
        frequencyCombination (fun b : β => y (Sum.inr b)) (right c) := by
  unfold frequencyCombination
  repeat rw [Fintype.linearCombination_apply]
  rw [Fintype.sum_sum_type]
  rfl

/--
The coordinate map from fresh coefficient vectors to the quotient image, using
the chosen quotient-image basis.
-/
noncomputable def quotientImageCoordinateMap {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (W.map N.mkQ)] :
    (Fin (Module.finrank K (W.map N.mkQ)) → K) →ₗ[K] E ⧸ N :=
  (W.map N.mkQ).subtype.comp (quotientImageFinBasis W N).equivFun.symm.toLinearMap

/-- The quotient-image coordinate map sends coordinate basis vectors to quotient basis vectors. -/
theorem quotientImageCoordinateMap_single {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (W.map N.mkQ)]
    [DecidableEq (Fin (Module.finrank K (W.map N.mkQ)))]
    (j : Fin (Module.finrank K (W.map N.mkQ))) :
    quotientImageCoordinateMap W N (Pi.single j (1 : K)) =
      (quotientImageFinBasis W N j : E ⧸ N) := by
  rw [quotientImageCoordinateMap]
  change ((W.map N.mkQ).subtype)
      ((quotientImageFinBasis W N).equivFun.symm (Pi.single j (1 : K))) =
    (quotientImageFinBasis W N j : E ⧸ N)
  simp

/-- The quotient-image coordinate map is injective. -/
theorem quotientImageCoordinateMap_injective {E : Type u}
    [AddCommGroup E] [Module F2 E]
    (W N : Submodule F2 E) [Module.Finite F2 (W.map N.mkQ)] :
    Function.Injective (quotientImageCoordinateMap W N) := by
  intro c d hcd
  have hsub : (quotientImageFinBasis W N).equivFun.symm c =
      (quotientImageFinBasis W N).equivFun.symm d := by
    apply Subtype.ext
    exact hcd
  exact (quotientImageFinBasis W N).equivFun.symm.injective hsub

/--
The quotient-image coordinate map has range exactly the quotient image
submodule.
-/
theorem quotientImageCoordinateMap_range_eq {E : Type u}
    [AddCommGroup E] [Module F2 E]
    (W N : Submodule F2 E) [Module.Finite F2 (W.map N.mkQ)] :
    LinearMap.range (quotientImageCoordinateMap W N) = W.map N.mkQ := by
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    rw [quotientImageCoordinateMap]
    exact ((quotientImageFinBasis W N).equivFun.symm c).2
  · intro hy
    refine ⟨(quotientImageFinBasis W N).equivFun ⟨y, hy⟩, ?_⟩
    rw [quotientImageCoordinateMap]
    change ((W.map N.mkQ).subtype
        ((quotientImageFinBasis W N).equivFun.symm.toLinearMap
          ((quotientImageFinBasis W N).equivFun ⟨y, hy⟩))) = y
    simp

/--
If an injective map sends a submodule onto the full range of the map, then the
submodule was already all of the source.
-/
theorem submodule_eq_top_of_map_eq_range {K E F : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (U : Submodule K E) (f : E →ₗ[K] F) (hf : Function.Injective f)
    (hmap : U.map f = LinearMap.range f) :
    U = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
  rw [← hmap] at hx
  rcases hx with ⟨u, hu, hux⟩
  have hux' : u = x := hf hux
  simpa [hux'] using hu

/-- The range of a composite linear map is the image of the inner range. -/
theorem linearMap_range_comp_eq_map_range {K D E F : Type*}
    [Semiring K] [AddCommMonoid D] [Module K D] [AddCommMonoid E] [Module K E]
    [AddCommMonoid F] [Module K F]
    (f : E →ₗ[K] F) (g : D →ₗ[K] E) :
    LinearMap.range (f.comp g) = (LinearMap.range g).map f := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨g x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨d, rfl⟩, rfl⟩
    exact ⟨d, rfl⟩

section

/-- A full-row-rank map with as many rows as columns has full rowspace. -/
theorem _root_.Grassmann.FullRowRankMap.rowSpace_eq_top_of_card_eq {κ : Type w} {ι : Type u}
    [Fintype κ] [Fintype ι] (A : FullRowRankMap κ ι)
    (hcard : Fintype.card κ = Fintype.card ι) :
    A.rowSpace = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_rowSpace A]
  rw [Module.finrank_pi]
  exact hcard

/-- Precomposing by a full-rowspace map preserves rowspace. -/
theorem _root_.Grassmann.FullRowRankMap.rowSpace_comp_eq_of_right_rowSpace_eq_top {τ : Type*} {κ : Type w} {ι : Type u}
    (A : FullRowRankMap κ ι) (B : FullRowRankMap τ κ) (hB : B.rowSpace = ⊤) :
    (A.comp B).rowSpace = A.rowSpace := by
  rw [rowSpace_comp_eq_map, hB, Submodule.map_top]
  rfl

end

/-- Base rows in the quotient-pullback base/fresh family vanish modulo `N`. -/
theorem submoduleQuotientPullbackBaseFreshRows_mkQ_inl {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)]
    (i : Fin (Module.finrank K (N.comap W.subtype))) :
    N.mkQ (submoduleQuotientPullbackBaseFreshRows W N (Sum.inl i)) = 0 := by
  dsimp [submoduleQuotientPullbackBaseFreshRows]
  simp [submoduleQuotientPullbackCanonicalBasis,
    NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis]
  exact (quotientKernelFinBasis W N i).2

/--
Fresh rows in the quotient-pullback base/fresh family map to the chosen
quotient-image basis.
-/
theorem submoduleQuotientPullbackBaseFreshRows_mkQ_inr {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)]
    (j : Fin (Module.finrank K (W.map N.mkQ))) :
    N.mkQ (submoduleQuotientPullbackBaseFreshRows W N (Sum.inr j)) =
      (quotientImageFinBasis W N j : E ⧸ N) := by
  dsimp [submoduleQuotientPullbackBaseFreshRows]
  simp [submoduleQuotientPullbackCanonicalBasis,
    NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis]
  exact quotientImageBasisLift_mkQ W N j

/-- The fresh rows remain linearly independent after quotienting by `N`. -/
theorem submoduleQuotientPullbackBaseFreshRows_mkQ_inr_linearIndependent {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    LinearIndependent K (fun j : Fin (Module.finrank K (W.map N.mkQ)) =>
      N.mkQ (submoduleQuotientPullbackBaseFreshRows W N (Sum.inr j))) := by
  have hbasis : LinearIndependent K
      ((W.map N.mkQ).subtype ∘ quotientImageFinBasis W N) :=
    LinearIndependent.map' (quotientImageFinBasis W N).linearIndependent
      (W.map N.mkQ).subtype (Submodule.ker_subtype _)
  convert hbasis using 1
  ext j
  exact submoduleQuotientPullbackBaseFreshRows_mkQ_inr W N j

/-- The quotient images of the fresh rows span the full quotient image. -/
theorem submoduleQuotientPullbackBaseFreshRows_mkQ_inr_span {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    Submodule.span K (Set.range fun j : Fin (Module.finrank K (W.map N.mkQ)) =>
      N.mkQ (submoduleQuotientPullbackBaseFreshRows W N (Sum.inr j))) =
      W.map N.mkQ := by
  have hbasis_map :
      Submodule.span K (((W.map N.mkQ).subtype) ''
        Set.range (quotientImageFinBasis W N)) = W.map N.mkQ := by
    calc
      Submodule.span K (((W.map N.mkQ).subtype) ''
          Set.range (quotientImageFinBasis W N)) =
          (Submodule.span K (Set.range (quotientImageFinBasis W N))).map
            (W.map N.mkQ).subtype := by
            rw [Submodule.map_span]
      _ = (⊤ : Submodule K (W.map N.mkQ)).map (W.map N.mkQ).subtype := by
            rw [(quotientImageFinBasis W N).span_eq]
      _ = W.map N.mkQ := by
            ext y
            constructor
            · rintro ⟨x, _hx, rfl⟩
              exact x.2
            · intro hy
              exact ⟨⟨y, hy⟩, trivial, rfl⟩
  have hset : Set.range (fun j : Fin (Module.finrank K (W.map N.mkQ)) =>
        N.mkQ (submoduleQuotientPullbackBaseFreshRows W N (Sum.inr j))) =
      ((W.map N.mkQ).subtype) '' Set.range (quotientImageFinBasis W N) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨quotientImageFinBasis W N j, ⟨j, rfl⟩,
        (submoduleQuotientPullbackBaseFreshRows_mkQ_inr W N j).symm⟩
    · rintro ⟨q, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, submoduleQuotientPullbackBaseFreshRows_mkQ_inr W N j⟩
  rw [hset]
  exact hbasis_map

/-- Lemma 5.1 specialization: adapted base rows vanish modulo the other-three span. -/
theorem FourCorrelation.AdaptedProjection.baseFreshRows_mkQ_inl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : FourCorrelation.AdaptedBasis.BaseIndex A s) :
    (otherThreeRowSpaceSpan A s).mkQ (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl j)) =
      0 := by
  exact submoduleQuotientPullbackBaseFreshRows_mkQ_inl
    (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s) j

/--
Lemma 5.1 specialization: adapted fresh rows form the chosen quotient-image
basis modulo the other-three span.
-/
theorem FourCorrelation.AdaptedProjection.baseFreshRows_mkQ_inr
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : FourCorrelation.AdaptedBasis.FreshIndex A s) :
    (otherThreeRowSpaceSpan A s).mkQ (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j)) =
      (quotientImageFinBasis (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s) j :
        (Fin l → F2) ⧸ otherThreeRowSpaceSpan A s) := by
  exact submoduleQuotientPullbackBaseFreshRows_mkQ_inr
    (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s) j

/-- Lemma 5.1 specialization: quotient images of the fresh rows are independent. -/
theorem FourCorrelation.AdaptedProjection.baseFreshRows_mkQ_inr_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    LinearIndependent F2 (fun j : FourCorrelation.AdaptedBasis.FreshIndex A s =>
      (otherThreeRowSpaceSpan A s).mkQ (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))) := by
  exact submoduleQuotientPullbackBaseFreshRows_mkQ_inr_linearIndependent
    (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s)

/-- Lemma 5.1 specialization: quotient images of the fresh rows span the quotient image. -/
theorem FourCorrelation.AdaptedProjection.baseFreshRows_mkQ_inr_span
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Submodule.span F2 (Set.range fun j : FourCorrelation.AdaptedBasis.FreshIndex A s =>
      (otherThreeRowSpaceSpan A s).mkQ (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))) =
      (fourRowSpaceSpan A).map (otherThreeRowSpaceSpan A s).mkQ := by
  exact submoduleQuotientPullbackBaseFreshRows_mkQ_inr_span
    (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s)

/-- The quotient map induced by the full adapted base/fresh coordinates. -/
def FourCorrelation.AdaptedProjection.adaptedQuotientMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
      ((Fin l → F2) ⧸ otherThreeRowSpaceSpan A s) :=
  (otherThreeRowSpaceSpan A s).mkQ.comp
    (FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s :
      (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
        (Fin l → F2))

/-- The adapted quotient map kills base coordinate basis vectors. -/
theorem FourCorrelation.AdaptedProjection.adaptedQuotientMap_single_inl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : FourCorrelation.AdaptedBasis.BaseIndex A s) :
    FourCorrelation.AdaptedProjection.adaptedQuotientMap A s (Pi.single (Sum.inl j) (1 : F2)) = 0 := by
  rw [FourCorrelation.AdaptedProjection.adaptedQuotientMap]
  change (otherThreeRowSpaceSpan A s).mkQ
      ((FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s :
        (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
          (Fin l → F2)) (Pi.single (Sum.inl j) (1 : F2))) = 0
  rw [FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap]
  rw [FullRowRankMap.ofRows_apply_single]
  exact FourCorrelation.AdaptedProjection.baseFreshRows_mkQ_inl A s j

/-- The adapted quotient map sends fresh coordinate basis vectors to the quotient basis. -/
theorem FourCorrelation.AdaptedProjection.adaptedQuotientMap_single_inr
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : FourCorrelation.AdaptedBasis.FreshIndex A s) :
    FourCorrelation.AdaptedProjection.adaptedQuotientMap A s (Pi.single (Sum.inr j) (1 : F2)) =
      (quotientImageFinBasis (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s) j :
        (Fin l → F2) ⧸ otherThreeRowSpaceSpan A s) := by
  rw [FourCorrelation.AdaptedProjection.adaptedQuotientMap]
  change (otherThreeRowSpaceSpan A s).mkQ
      ((FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s :
        (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
          (Fin l → F2)) (Pi.single (Sum.inr j) (1 : F2))) =
        (quotientImageFinBasis (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s) j :
          (Fin l → F2) ⧸ otherThreeRowSpaceSpan A s)
  rw [FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap]
  rw [FullRowRankMap.ofRows_apply_single]
  exact FourCorrelation.AdaptedProjection.baseFreshRows_mkQ_inr A s j

/--
The adapted quotient map is exactly the quotient-image coordinate map after
forgetting the base coordinates.  This is the formal version of the Lemma 5.1
coordinate normalization: modulo the other-three span, only the fresh block of
the adapted basis remains.
-/
theorem FourCorrelation.AdaptedProjection.adaptedQuotientMap_eq_quotientImageCoordinateMap_comp_sumRightRestriction
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FourCorrelation.AdaptedProjection.adaptedQuotientMap A s =
      (quotientImageCoordinateMap (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s)).comp
        (sumRightRestriction F2 (FourCorrelation.AdaptedBasis.BaseIndex A s)
          (FourCorrelation.AdaptedBasis.FreshIndex A s)) := by
  apply linearMap_ext_pi_single
  intro k
  cases k with
  | inl j =>
      rw [FourCorrelation.AdaptedProjection.adaptedQuotientMap_single_inl]
      rw [LinearMap.comp_apply]
      rw [sumRightRestriction_single_inl]
      simp [quotientImageCoordinateMap]
  | inr j =>
      rw [FourCorrelation.AdaptedProjection.adaptedQuotientMap_single_inr]
      rw [LinearMap.comp_apply]
      rw [sumRightRestriction_single_inr]
      rw [quotientImageCoordinateMap_single]

/--
The adapted quotient image of the omitted factor is the original omitted
rowspace modulo the other-three span.
-/
theorem FourCorrelation.AdaptedProjection.omittedFactorMap_adaptedQuotientImage_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace.map
        (FourCorrelation.AdaptedProjection.adaptedQuotientMap A s) =
      (A s).rowSpace.map (otherThreeRowSpaceSpan A s).mkQ := by
  rw [FourCorrelation.AdaptedProjection.adaptedQuotientMap]
  rw [Submodule.map_comp]
  rw [← FullRowRankMap.rowSpace_comp_eq_map]
  rw [FourCorrelation.AdaptedBasis.comp_baseFreshFullRowRankMap_omittedFactorMap]

/--
The adapted quotient image of the omitted factor is exactly the span of the
fresh adapted rows after quotienting.
-/
theorem FourCorrelation.AdaptedProjection.omittedFactorMap_adaptedQuotientImage_eq_freshSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace.map
        (FourCorrelation.AdaptedProjection.adaptedQuotientMap A s) =
      Submodule.span F2 (Set.range fun j : FourCorrelation.AdaptedBasis.FreshIndex A s =>
        (otherThreeRowSpaceSpan A s).mkQ (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))) := by
  rw [FourCorrelation.AdaptedProjection.omittedFactorMap_adaptedQuotientImage_eq]
  rw [← FourCorrelation.QuotientRanks.fourRowSpaceSpan_quotientImage_eq_rowSpace_quotientImage]
  rw [← FourCorrelation.AdaptedProjection.baseFreshRows_mkQ_inr_span]

/--
The rowspace of the omitted factor projects onto the whole fresh coordinate space of the adapted
`base ⊕ fresh` coordinates.
-/
theorem FourCorrelation.AdaptedProjection.omittedFactorMap_freshProjection_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace.map
        (sumRightRestriction F2 (FourCorrelation.AdaptedBasis.BaseIndex A s)
          (FourCorrelation.AdaptedBasis.FreshIndex A s)) = ⊤ := by
  refine submodule_eq_top_of_map_eq_range
    ((FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace.map
      (sumRightRestriction F2 (FourCorrelation.AdaptedBasis.BaseIndex A s)
        (FourCorrelation.AdaptedBasis.FreshIndex A s)))
    (quotientImageCoordinateMap (fourRowSpaceSpan A) (otherThreeRowSpaceSpan A s))
    (quotientImageCoordinateMap_injective (fourRowSpaceSpan A)
      (otherThreeRowSpaceSpan A s)) ?_
  calc
      ((FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace.map
            (sumRightRestriction F2 (FourCorrelation.AdaptedBasis.BaseIndex A s)
              (FourCorrelation.AdaptedBasis.FreshIndex A s))).map
          (quotientImageCoordinateMap (fourRowSpaceSpan A)
            (otherThreeRowSpaceSpan A s)) =
          (FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace.map
            ((quotientImageCoordinateMap (fourRowSpaceSpan A)
                (otherThreeRowSpaceSpan A s)).comp
              (sumRightRestriction F2 (FourCorrelation.AdaptedBasis.BaseIndex A s)
                (FourCorrelation.AdaptedBasis.FreshIndex A s))) := by
          rw [Submodule.map_comp]
      _ = (FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace.map
            (FourCorrelation.AdaptedProjection.adaptedQuotientMap A s) := by
          rw [←
            FourCorrelation.AdaptedProjection.adaptedQuotientMap_eq_quotientImageCoordinateMap_comp_sumRightRestriction]
      _ = Submodule.span F2 (Set.range fun j : FourCorrelation.AdaptedBasis.FreshIndex A s =>
            (otherThreeRowSpaceSpan A s).mkQ
              (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))) := by
          exact FourCorrelation.AdaptedProjection.omittedFactorMap_adaptedQuotientImage_eq_freshSpan A s
      _ = LinearMap.range
            (quotientImageCoordinateMap (fourRowSpaceSpan A)
              (otherThreeRowSpaceSpan A s)) := by
          rw [quotientImageCoordinateMap_range_eq]
          rw [← FourCorrelation.AdaptedProjection.baseFreshRows_mkQ_inr_span]

/-- The omitted factor followed by projection to adapted fresh coordinates. -/
noncomputable def FourCorrelation.AdaptedProjection.omittedFreshProjectionMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (Fin i → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.FreshIndex A s → F2) :=
  (sumRightRestriction F2 (FourCorrelation.AdaptedBasis.BaseIndex A s)
    (FourCorrelation.AdaptedBasis.FreshIndex A s)).comp
    (FourCorrelation.AdaptedBasis.omittedFactorMap A s :
      (Fin i → F2) →ₗ[F2]
        (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2))

/-- The omitted fresh-projection map is onto the full fresh coordinate space. -/
theorem FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_range_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    LinearMap.range (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) = ⊤ := by
  rw [FourCorrelation.AdaptedProjection.omittedFreshProjectionMap]
  rw [linearMap_range_comp_eq_map_range]
  exact FourCorrelation.AdaptedProjection.omittedFactorMap_freshProjection_eq_top A s

/-- The omitted fresh-projection map is surjective. -/
theorem FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_surjective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Function.Surjective (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) := by
  exact LinearMap.range_eq_top.mp
    (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_range_eq_top A s)

/--
The kernel of the omitted fresh-projection map has exactly the omitted-kernel
rank from Lemma 5.1.
-/
theorem FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_ker_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Module.finrank F2 (LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)) =
      FourCorrelation.AdaptedBasis.OmittedKernelRank A s := by
  have hrank :=
    LinearMap.finrank_range_add_finrank_ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)
  have hrange :
      Module.finrank F2 (LinearMap.range (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)) =
        FourCorrelation.AdaptedBasis.FullFreshRank A s := by
    rw [FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_range_eq_top]
    rw [finrank_top]
    rw [Module.finrank_pi]
    simp [FourCorrelation.AdaptedBasis.FreshIndex]
  have hdomain : Module.finrank F2 (Fin i → F2) = i := by
    rw [Module.finrank_pi]
    simp
  have hrank_nat : FourCorrelation.AdaptedBasis.FullFreshRank A s +
        Module.finrank F2 (LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)) = i := by
    rw [hrange, hdomain] at hrank
    exact hrank
  have hsplit := FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s
  omega

/--
Every fresh coordinate basis vector has a preimage under the omitted factor,
after projecting to fresh coordinates.
-/
theorem FourCorrelation.AdaptedProjection.exists_omittedFactorPreimage_freshSingle
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : FourCorrelation.AdaptedBasis.FreshIndex A s) :
    ∃ c : Fin i → F2,
      FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s c =
        Pi.single j (1 : F2) := by
  have htop := FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_range_eq_top A s
  have hmem : Pi.single j (1 : F2) ∈
      LinearMap.range (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) := by
    rw [htop]
    trivial
  rcases hmem with ⟨c, hc⟩
  exact ⟨c, hc⟩

/--
Chosen omitted-factor coefficient rows realizing each fresh coordinate basis
vector after fresh projection.
-/
noncomputable def FourCorrelation.AdaptedProjection.freshSectionRows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FourCorrelation.AdaptedBasis.FreshIndex A s → Fin i → F2 :=
  fun j => Classical.choose (FourCorrelation.AdaptedProjection.exists_omittedFactorPreimage_freshSingle A s j)

/-- The chosen fresh-section row realizes its requested fresh coordinate. -/
theorem FourCorrelation.AdaptedProjection.freshSectionRows_spec
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : FourCorrelation.AdaptedBasis.FreshIndex A s) :
    FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s
        (FourCorrelation.AdaptedProjection.freshSectionRows A s j) =
      Pi.single j (1 : F2) :=
  Classical.choose_spec (FourCorrelation.AdaptedProjection.exists_omittedFactorPreimage_freshSingle A s j)

/--
Linear section of the omitted-factor fresh projection, assembled from the
chosen coordinate preimages.
-/
noncomputable def FourCorrelation.AdaptedProjection.freshSectionMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2] (Fin i → F2) :=
  frequencyCombination (FourCorrelation.AdaptedProjection.freshSectionRows A s)

theorem FourCorrelation.AdaptedProjection.freshSectionMap_apply_single
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : FourCorrelation.AdaptedBasis.FreshIndex A s) :
    FourCorrelation.AdaptedProjection.freshSectionMap A s (Pi.single j (1 : F2)) =
      FourCorrelation.AdaptedProjection.freshSectionRows A s j := by
  exact frequencyCombination_apply_single (FourCorrelation.AdaptedProjection.freshSectionRows A s) j

/-- The chosen fresh-section map is a right inverse to the fresh projection. -/
theorem FourCorrelation.AdaptedProjection.freshSectionMap_rightInverse
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s).comp
        (FourCorrelation.AdaptedProjection.freshSectionMap A s) =
      LinearMap.id := by
  apply linearMap_ext_pi_single
  intro j
  rw [LinearMap.comp_apply]
  rw [FourCorrelation.AdaptedProjection.freshSectionMap_apply_single]
  rw [FourCorrelation.AdaptedProjection.freshSectionRows_spec]
  rfl

/-- A fixed basis for the kernel of the omitted fresh-projection map. -/
noncomputable def FourCorrelation.AdaptedProjection.omittedFreshKernelBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Module.Basis (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) F2
      (LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)) :=
  Module.finBasisOfFinrankEq F2
    (LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s))
    (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_ker_finrank A s)

/-- The omitted fresh-projection kernel basis, viewed in the original omitted domain. -/
noncomputable def FourCorrelation.AdaptedProjection.omittedFreshKernelRows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) → Fin i → F2 :=
  fun j => (FourCorrelation.AdaptedProjection.omittedFreshKernelBasis A s j : Fin i → F2)

/-- Kernel rows project to zero fresh coordinates. -/
theorem FourCorrelation.AdaptedProjection.omittedFreshKernelRows_projection_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (j : Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) :
    FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s
        (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s j) = 0 := by
  exact (FourCorrelation.AdaptedProjection.omittedFreshKernelBasis A s j).2

/-- Kernel rows are linearly independent in the original omitted domain. -/
theorem FourCorrelation.AdaptedProjection.omittedFreshKernelRows_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    LinearIndependent F2 (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s) := by
  have hbasis := (FourCorrelation.AdaptedProjection.omittedFreshKernelBasis A s).linearIndependent
  exact LinearIndependent.map' hbasis
    (LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)).subtype
    (Submodule.ker_subtype _)

/-- Kernel rows span exactly the kernel of the omitted fresh-projection map. -/
theorem FourCorrelation.AdaptedProjection.omittedFreshKernelRows_span_eq_ker
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Submodule.span F2 (Set.range (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s)) =
      LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) := by
  have hrange : Set.range (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s) =
      (⇑(LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)).subtype) ''
        Set.range (FourCorrelation.AdaptedProjection.omittedFreshKernelBasis A s) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange]
  calc
    Submodule.span F2
        ((⇑(LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)).subtype) ''
          Set.range (FourCorrelation.AdaptedProjection.omittedFreshKernelBasis A s)) =
        (Submodule.span F2 (Set.range (FourCorrelation.AdaptedProjection.omittedFreshKernelBasis A s))).map
          (LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)).subtype := by
          rw [Submodule.map_span]
    _ = (⊤ : Submodule F2
          (LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s))).map
          (LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)).subtype := by
          rw [(FourCorrelation.AdaptedProjection.omittedFreshKernelBasis A s).span_eq]
    _ = LinearMap.ker (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/-- Fresh-section rows map to an independent standard basis in fresh coordinates. -/
theorem FourCorrelation.AdaptedProjection.freshSectionRows_image_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    LinearIndependent F2
      ((FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) ∘
        FourCorrelation.AdaptedProjection.freshSectionRows A s) := by
  convert Pi.linearIndependent_single_one (FourCorrelation.AdaptedBasis.FreshIndex A s) F2 using 1
  ext j k
  exact congrFun (FourCorrelation.AdaptedProjection.freshSectionRows_spec A s j) k

/-- The fresh-section rows map onto the full range of the fresh projection. -/
theorem FourCorrelation.AdaptedProjection.freshSectionRows_span_map_eq_range
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (Submodule.span F2 (Set.range (FourCorrelation.AdaptedProjection.freshSectionRows A s))).map
        (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) =
      LinearMap.range (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) := by
  calc
    (Submodule.span F2 (Set.range (FourCorrelation.AdaptedProjection.freshSectionRows A s))).map
        (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) =
        Submodule.span F2
          ((FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) ''
            Set.range (FourCorrelation.AdaptedProjection.freshSectionRows A s)) := by
          rw [Submodule.map_span]
    _ = Submodule.span F2 (Set.range
          ((FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) ∘
            FourCorrelation.AdaptedProjection.freshSectionRows A s)) := by
          congr 1
          ext y
          constructor
          · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
            exact ⟨j, rfl⟩
          · rintro ⟨j, rfl⟩
            exact ⟨FourCorrelation.AdaptedProjection.freshSectionRows A s j, ⟨j, rfl⟩, rfl⟩
    _ = Submodule.span F2 (Set.range fun j : FourCorrelation.AdaptedBasis.FreshIndex A s =>
          Pi.single j (1 : F2)) := by
          congr 1
          ext y
          constructor
          · rintro ⟨j, rfl⟩
            exact ⟨j, by
              dsimp [Function.comp_def]
              exact (FourCorrelation.AdaptedProjection.freshSectionRows_spec A s j).symm⟩
          · rintro ⟨j, rfl⟩
            exact ⟨j, by
              dsimp [Function.comp_def]
              exact FourCorrelation.AdaptedProjection.freshSectionRows_spec A s j⟩
    _ = ⊤ := piSingle_span_eq_top
    _ = LinearMap.range (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s) := by
          rw [FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_range_eq_top]

/-- Kernel rows followed by fresh-section rows give the split omitted-domain rows. -/
noncomputable def FourCorrelation.AdaptedProjection.omittedDomainSplitRows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s →
      Fin i → F2 :=
  Sum.elim (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s)
    (FourCorrelation.AdaptedProjection.freshSectionRows A s)

/-- The split omitted-domain rows are linearly independent. -/
theorem FourCorrelation.AdaptedProjection.omittedDomainSplitRows_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    LinearIndependent F2 (FourCorrelation.AdaptedProjection.omittedDomainSplitRows A s) := by
  have hfreshKernel : LinearIndependent F2
      (Sum.elim (FourCorrelation.AdaptedProjection.freshSectionRows A s)
        (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s)) :=
    NormalForm.PullbackBasis.linearIndependent_pullback_completion
      (f := FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)
      (u := FourCorrelation.AdaptedProjection.freshSectionRows A s)
      (v := FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s)
      (FourCorrelation.AdaptedProjection.freshSectionRows_image_linearIndependent A s)
      (FourCorrelation.AdaptedProjection.omittedFreshKernelRows_linearIndependent A s)
      (by rw [FourCorrelation.AdaptedProjection.omittedFreshKernelRows_span_eq_ker])
  let e := Equiv.sumComm (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s))
    (FourCorrelation.AdaptedBasis.FreshIndex A s)
  have hcomp : LinearIndependent F2
      ((Sum.elim (FourCorrelation.AdaptedProjection.freshSectionRows A s)
        (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s)) ∘ e) :=
    hfreshKernel.comp e e.injective
  have hfun :
      ((Sum.elim (FourCorrelation.AdaptedProjection.freshSectionRows A s)
        (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s)) ∘ e) =
        FourCorrelation.AdaptedProjection.omittedDomainSplitRows A s := by
    funext x
    cases x <;> rfl
  rw [hfun] at hcomp
  exact hcomp

/-- The split omitted-domain rows as a full-row-rank map into the original domain. -/
noncomputable def FourCorrelation.AdaptedProjection.omittedDomainSplitMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FullRowRankMap
      (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s)
      (Fin i) :=
  FullRowRankMap.ofRows (FourCorrelation.AdaptedProjection.omittedDomainSplitRows A s)
    (FourCorrelation.AdaptedProjection.omittedDomainSplitRows_linearIndependent A s)

/-- The split omitted-domain index has the same cardinality as the original omitted domain. -/
theorem FourCorrelation.AdaptedProjection.omittedDomainSplitIndex_card
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Fintype.card (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕
      FourCorrelation.AdaptedBasis.FreshIndex A s) = i := by
  rw [Fintype.card_sum]
  simp [FourCorrelation.AdaptedBasis.FreshIndex]
  exact (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm

/-- The split omitted-domain map has full rowspace in the original omitted domain. -/
theorem FourCorrelation.AdaptedProjection.rowSpace_omittedDomainSplitMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s).rowSpace = ⊤ := by
  apply FullRowRankMap.rowSpace_eq_top_of_card_eq
  rw [FourCorrelation.AdaptedProjection.omittedDomainSplitIndex_card]
  simp

/-- The split-domain change preserves the omitted factor rowspace. -/
theorem FourCorrelation.AdaptedProjection.rowSpace_omittedFactorMap_comp_omittedDomainSplitMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    ((FourCorrelation.AdaptedBasis.omittedFactorMap A s).comp
      (FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s)).rowSpace =
      (FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace := by
  exact FullRowRankMap.rowSpace_comp_eq_of_right_rowSpace_eq_top
    (FourCorrelation.AdaptedBasis.omittedFactorMap A s) (FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s)
    (FourCorrelation.AdaptedProjection.rowSpace_omittedDomainSplitMap A s)

/-- Reindex the split omitted-domain coordinates by the original `Fin i` domain. -/
noncomputable def FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Fin i ≃ Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s :=
  (finCongr (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s)).trans
    finSumFinEquiv.symm

/-- The split-domain equivalence is `Fin.cast` followed by the sum/append equivalence. -/
theorem FourCorrelation.AdaptedProjection.finSumFinEquiv_omittedDomainSplitIndexEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) (j : Fin i) :
    finSumFinEquiv (FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s j) =
      Fin.cast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s) j := by
  rw [FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv]
  simp

/-- The split omitted-domain rows reindexed by the original `Fin i` domain. -/
noncomputable def FourCorrelation.AdaptedProjection.omittedDomainSplitFinRows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Fin i → Fin i → F2 :=
  fun j =>
    FourCorrelation.AdaptedProjection.omittedDomainSplitRows A s
      (FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s j)

/-- The `Fin i`-reindexed split omitted-domain rows are linearly independent. -/
theorem FourCorrelation.AdaptedProjection.omittedDomainSplitFinRows_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    LinearIndependent F2 (FourCorrelation.AdaptedProjection.omittedDomainSplitFinRows A s) := by
  exact (FourCorrelation.AdaptedProjection.omittedDomainSplitRows_linearIndependent A s).comp
    (FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s)
    (FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s).injective

/-- The `Fin i`-indexed split omitted-domain change of basis. -/
noncomputable def FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    FullRowRankMap (Fin i) (Fin i) :=
  FullRowRankMap.ofRows (FourCorrelation.AdaptedProjection.omittedDomainSplitFinRows A s)
    (FourCorrelation.AdaptedProjection.omittedDomainSplitFinRows_linearIndependent A s)

/--
The square split-domain map sends an original coordinate basis vector to the
matching basis vector of the explicit `kernel ⊕ fresh` split-domain map.
-/
theorem FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap_apply_single
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) (j : Fin i) :
    ((FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s : FullRowRankMap (Fin i) (Fin i)) :
        (Fin i → F2) →ₗ[F2] (Fin i → F2)) (Pi.single j (1 : F2)) =
      ((FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s :
          FullRowRankMap
            (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s)
            (Fin i)) :
        (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
          (Fin i → F2))
        (Pi.single (FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s j) (1 : F2)) := by
  rw [FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap]
  rw [FourCorrelation.AdaptedProjection.omittedDomainSplitMap]
  rw [FullRowRankMap.ofRows_apply_single]
  rw [FullRowRankMap.ofRows_apply_single]
  rfl

/-- The `Fin i`-indexed split omitted-domain map has full rowspace. -/
theorem FourCorrelation.AdaptedProjection.rowSpace_omittedDomainSplitFinMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s).rowSpace = ⊤ := by
  exact FullRowRankMap.rowSpace_eq_top_of_square
    (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s)

/-- The `Fin i`-indexed split-domain change preserves the omitted factor rowspace. -/
theorem FourCorrelation.AdaptedProjection.rowSpace_omittedFactorMap_comp_omittedDomainSplitFinMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    ((FourCorrelation.AdaptedBasis.omittedFactorMap A s).comp
      (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s)).rowSpace =
      (FourCorrelation.AdaptedBasis.omittedFactorMap A s).rowSpace := by
  exact FullRowRankMap.rowSpace_comp_square_right
    (FourCorrelation.AdaptedBasis.omittedFactorMap A s) (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s)

/--
After applying the adapted base/fresh map, the `Fin i`-indexed split omitted
factor has the same rowspace as the original omitted matrix.
-/
theorem FourCorrelation.AdaptedProjection.rowSpace_baseFresh_omittedFactorMap_splitFin
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    ((FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s).comp
      ((FourCorrelation.AdaptedBasis.omittedFactorMap A s).comp
        (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s))).rowSpace =
      (A s).rowSpace := by
  rw [FullRowRankMap.rowSpace_comp_eq_map]
  rw [FourCorrelation.AdaptedProjection.rowSpace_omittedFactorMap_comp_omittedDomainSplitFinMap]
  rw [← FullRowRankMap.rowSpace_comp_eq_map]
  rw [FourCorrelation.AdaptedBasis.comp_baseFreshFullRowRankMap_omittedFactorMap]

/--
In split omitted-domain coordinates, the omitted fresh projection is exactly
the projection away from the kernel block.
-/
theorem FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_comp_omittedDomainSplitMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s).comp
      (FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s :
        (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
          (Fin i → F2)) =
      sumRightRestriction F2 (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s))
        (FourCorrelation.AdaptedBasis.FreshIndex A s) := by
  apply linearMap_ext_pi_single
  intro k
  cases k with
  | inl j =>
      rw [LinearMap.comp_apply]
      rw [FourCorrelation.AdaptedProjection.omittedDomainSplitMap]
      rw [FullRowRankMap.ofRows_apply_single]
      change (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)
          (FourCorrelation.AdaptedProjection.omittedFreshKernelRows A s j) =
        sumRightRestriction F2 (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s))
          (FourCorrelation.AdaptedBasis.FreshIndex A s) (Pi.single (Sum.inl j) (1 : F2))
      rw [FourCorrelation.AdaptedProjection.omittedFreshKernelRows_projection_zero]
      rw [sumRightRestriction_single_inl]
  | inr j =>
      rw [LinearMap.comp_apply]
      rw [FourCorrelation.AdaptedProjection.omittedDomainSplitMap]
      rw [FullRowRankMap.ofRows_apply_single]
      change (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap A s)
          (FourCorrelation.AdaptedProjection.freshSectionRows A s j) =
        sumRightRestriction F2 (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s))
          (FourCorrelation.AdaptedBasis.FreshIndex A s) (Pi.single (Sum.inr j) (1 : F2))
      rw [FourCorrelation.AdaptedProjection.freshSectionRows_spec]
      rw [sumRightRestriction_single_inr]

/--
The base-coordinate part of the omitted factor after the change of basis
`omittedDomainSplitMap`. The fresh-coordinate part is described by
`FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_comp_omittedDomainSplitMap`.
-/
noncomputable def FourCorrelation.AdaptedProjection.omittedSplitBasePartMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
      (FourCorrelation.AdaptedBasis.BaseIndex A s → F2) :=
  (sumLeftRestriction F2 (FourCorrelation.AdaptedBasis.BaseIndex A s)
    (FourCorrelation.AdaptedBasis.FreshIndex A s)).comp
    ((FourCorrelation.AdaptedBasis.omittedFactorMap A s :
      (Fin i → F2) →ₗ[F2]
        (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2)).comp
      (FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s :
        (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
          (Fin i → F2)))

/--
After the split-domain change, the omitted factor is a coordinate combination:
its base coordinates are `FourCorrelation.AdaptedProjection.omittedSplitBasePartMap`, and its
fresh coordinates are exactly the right block.
-/
theorem FourCorrelation.AdaptedProjection.omittedFactorMap_comp_omittedDomainSplitMap_eq_sumCoordinateCombine
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (FourCorrelation.AdaptedBasis.omittedFactorMap A s :
      (Fin i → F2) →ₗ[F2]
        (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2)).comp
      (FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s :
        (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
          (Fin i → F2)) =
      sumCoordinateCombine F2
        (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2)
        (FourCorrelation.AdaptedBasis.BaseIndex A s) (FourCorrelation.AdaptedBasis.FreshIndex A s)
        (FourCorrelation.AdaptedProjection.omittedSplitBasePartMap A s)
        (sumRightRestriction F2 (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s))
          (FourCorrelation.AdaptedBasis.FreshIndex A s)) := by
  apply LinearMap.ext
  intro c
  ext j
  cases j with
  | inl b =>
      rfl
  | inr f =>
      have hfresh := congrArg (fun L :
          (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
            (FourCorrelation.AdaptedBasis.FreshIndex A s → F2) => L c)
        (FourCorrelation.AdaptedProjection.omittedFreshProjectionMap_comp_omittedDomainSplitMap A s)
      exact congrFun hfresh f

/--
The kernel coordinates of the omitted tuple after the change of basis, as functions of the
adapted base tuple `b`: the `j`-th entry is the combination of `b` given by the base part of the
`j`-th kernel basis vector.
-/
noncomputable def FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart
    {i l : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V) :
    HVertex (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) V :=
  fun j =>
    frequencyCombination b
      (FourCorrelation.AdaptedProjection.omittedSplitBasePartMap A s (Pi.single (Sum.inl j) (1 : F2)))

/--
The shift of the fresh coordinates of the omitted tuple after the change of basis: for a base
tuple `b`, the `j`-th entry is the combination of `b` given by the base part of the `j`-th fresh
section vector.
-/
noncomputable def FourCorrelation.AdaptedProjection.omittedSplitFreshShift
    {i l : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V) :
    HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
  fun j =>
    frequencyCombination b
      (FourCorrelation.AdaptedProjection.omittedSplitBasePartMap A s (Pi.single (Sum.inr j) (1 : F2)))

/--
Normal form of the omitted tuple action after the change of basis `omittedDomainSplitMap`: the
kernel coordinates are `omittedSplitKernelBasePart` of the base tuple, and the fresh coordinates
are the fresh tuple plus `omittedSplitFreshShift` of the base tuple.
-/
theorem FourCorrelation.AdaptedProjection.tupleLinearMapAction_omittedSplit_eq_base_freshShift
    {i l : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (y : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s) V) :
    tupleLinearMapAction
      (((FourCorrelation.AdaptedBasis.omittedFactorMap A s :
        (Fin i → F2) →ₗ[F2]
          (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2)).comp
        (FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s :
          (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
            (Fin i → F2)))) y =
      Sum.elim
        (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s (fun b => y (Sum.inl b)))
        (fun j => y (Sum.inr j) +
          FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s (fun b => y (Sum.inl b)) j) := by
  ext k
  cases k with
  | inl j =>
      rw [tupleLinearMapAction]
      rw [FourCorrelation.AdaptedProjection.omittedFactorMap_comp_omittedDomainSplitMap_eq_sumCoordinateCombine]
      rw [frequencyCombination_sumCoordinateCombine]
      rw [sumRightRestriction_single_inl]
      change frequencyCombination (fun a => y (Sum.inl a))
            (FourCorrelation.AdaptedProjection.omittedSplitBasePartMap A s (Pi.single (Sum.inl j) (1 : F2))) +
          frequencyCombination (fun b => y (Sum.inr b)) 0 =
        frequencyCombination (fun b => y (Sum.inl b))
          (FourCorrelation.AdaptedProjection.omittedSplitBasePartMap A s (Pi.single (Sum.inl j) (1 : F2)))
      rw [map_zero]
      rw [add_zero]
  | inr j =>
      rw [tupleLinearMapAction]
      rw [FourCorrelation.AdaptedProjection.omittedFactorMap_comp_omittedDomainSplitMap_eq_sumCoordinateCombine]
      rw [frequencyCombination_sumCoordinateCombine]
      rw [sumRightRestriction_single_inr]
      rw [frequencyCombination_apply_single]
      change frequencyCombination (fun a => y (Sum.inl a))
            (FourCorrelation.AdaptedProjection.omittedSplitBasePartMap A s (Pi.single (Sum.inr j) (1 : F2))) +
          y (Sum.inr j) =
        y (Sum.inr j) +
          frequencyCombination (fun b => y (Sum.inl b))
            (FourCorrelation.AdaptedProjection.omittedSplitBasePartMap A s (Pi.single (Sum.inr j) (1 : F2)))
      rw [add_comm]

end Grassmann.Pseudorandom
