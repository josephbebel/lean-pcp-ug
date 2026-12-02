import Slice.LowDegreeTest.Lemma62.Claim65FiberCardinality

namespace Slice.LowDegreeTest

open Gaussian

/-!
# Removing fixed endpoints from a Johnson slice

The overlap fibers in Claim 6.5 of TR26-152 are the points of the `r`-slice on `Fin N` that
contain a fixed set `pset` and avoid a disjoint fixed set `qset`. This file identifies such a
fiber with the `(r - |pset|)`-slice on the `M` remaining coordinates, enumerated in increasing
order (`fixedEndpointSliceEquiv`), and with the complementary slice
(`fixedEndpointSliceEquiv_complement`). -/

/-- The coordinates of `Fin N` outside `pset ∪ qset`. -/
def fixedEndpointResidual {N : ℕ} (pset qset : Finset (Fin N)) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)) \ (pset ∪ qset)

lemma fixedEndpointResidual_card {N : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset) :
    (fixedEndpointResidual pset qset).card = N - pset.card - qset.card := by
  unfold fixedEndpointResidual
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  rw [Finset.card_union_of_disjoint hdisjoint]
  simp
  omega

/-- The order-preserving bijection from the `M` residual coordinates to `Fin M`. -/
noncomputable def fixedEndpointResidualEquivFin
    {N M : ℕ} (pset qset : Finset (Fin N))
    (_hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) :
    (↥(fixedEndpointResidual pset qset)) ≃ Fin M :=
  ((fixedEndpointResidual pset qset).orderIsoOfFin hcard).toEquiv.symm

/-- The `k`-th residual coordinate in increasing order, as a map `Fin M → Fin N`. -/
noncomputable def fixedEndpointEmbed
    {N M : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) :
    Fin M → Fin N :=
  fun k => (fixedEndpointResidualEquivFin pset qset hdisjoint hcard).symm k

lemma fixedEndpointEmbed_mem
    {N M : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (k : Fin M) :
    fixedEndpointEmbed pset qset hdisjoint hcard k ∈
      fixedEndpointResidual pset qset :=
  (fixedEndpointResidualEquivFin pset qset hdisjoint hcard).symm k |>.property

lemma fixedEndpointEmbed_mem_not_union
    {N M : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (k : Fin M) :
    fixedEndpointEmbed pset qset hdisjoint hcard k ∉ pset ∪ qset := by
  have hres := fixedEndpointEmbed_mem pset qset hdisjoint hcard k
  simpa [fixedEndpointResidual] using hres

lemma fixedEndpointEmbed_injective
    {N M : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) :
    Function.Injective (fixedEndpointEmbed pset qset hdisjoint hcard) := by
  intro a b hab
  exact (fixedEndpointResidualEquivFin pset qset hdisjoint hcard).symm.injective
    (Subtype.ext hab)

/-- The slice point `T` contains `pset` and is disjoint from `qset`. -/
def fixedEndpointFiberPredicate
    {N r : ℕ} (pset qset : Finset (Fin N)) (T : Slice N r) : Prop :=
  pset ⊆ T.1 ∧ T.1 ∩ qset = ∅

/-- The underlying set of `fixedEndpointSliceMap`: `pset` together with the residual coordinates
indexed by `S`. -/
noncomputable def fixedEndpointSliceMapVal
    {N M s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (S : Slice M s) : Finset (Fin N) :=
  pset ∪ S.1.image (fixedEndpointEmbed pset qset hdisjoint hcard)

/-- Send a point `S` of the `s`-slice on the residual coordinates to the point `pset ∪ S` of the
`r`-slice on `Fin N`, where `|pset| + s = r`. -/
noncomputable def fixedEndpointSliceMap
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (S : Slice M s) : Slice N r := by
  have heinj : Function.Injective (fixedEndpointEmbed pset qset hdisjoint hcard) :=
    fixedEndpointEmbed_injective pset qset hdisjoint hcard
  have himage : (S.1.image (fixedEndpointEmbed pset qset hdisjoint hcard)).card = s := by
    rw [Finset.card_image_of_injective _ heinj]
    exact S.2
  have hdisjointImage : Disjoint pset
      (S.1.image (fixedEndpointEmbed pset qset hdisjoint hcard)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxI
    rcases Finset.mem_image.mp hxI with ⟨k, hk, rfl⟩
    exact fixedEndpointEmbed_mem_not_union pset qset hdisjoint hcard k
      (Finset.mem_union_left _ hxP)
  refine ⟨fixedEndpointSliceMapVal pset qset hdisjoint hcard S, ?_⟩
  dsimp [fixedEndpointSliceMapVal]
  rw [Finset.card_union_of_disjoint hdisjointImage, himage]
  omega

lemma fixedEndpointSliceMap_val
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (S : Slice M s) :
    (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S).1 =
      fixedEndpointSliceMapVal pset qset hdisjoint hcard S := by
  rfl

lemma fixedEndpointSliceMap_mem
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (S : Slice M s) :
    fixedEndpointFiberPredicate pset qset
      (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S) := by
  rw [fixedEndpointFiberPredicate, fixedEndpointSliceMap_val]
  dsimp [fixedEndpointSliceMapVal]
  constructor
  · exact Finset.subset_union_left
  · rw [← Finset.disjoint_iff_inter_eq_empty]
    rw [Finset.disjoint_left]
    intro x hxU hxQ
    rcases Finset.mem_union.mp hxU with hxP | hxI
    · exact (Finset.disjoint_left.mp hdisjoint) hxP hxQ
    · rcases Finset.mem_image.mp hxI with ⟨k, hk, rfl⟩
      exact fixedEndpointEmbed_mem_not_union pset qset hdisjoint hcard k
        (Finset.mem_union_right _ hxQ)

lemma fixedEndpointSliceMap_injective
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) :
    Function.Injective
      (fixedEndpointSliceMap pset qset hdisjoint hcard hpr :
        Slice M s → Slice N r) := by
  intro S T hST
  have hST' : fixedEndpointSliceMapVal pset qset hdisjoint hcard S =
      fixedEndpointSliceMapVal pset qset hdisjoint hcard T := by
    rw [← fixedEndpointSliceMap_val pset qset hdisjoint hcard hpr S,
      ← fixedEndpointSliceMap_val pset qset hdisjoint hcard hpr T]
    exact congrArg Subtype.val hST
  have hST'' := congrArg (fun U : Finset (Fin N) => U \ pset) hST'
  have hSdisjoint : Disjoint pset
      (S.1.image (fixedEndpointEmbed pset qset hdisjoint hcard)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxI
    rcases Finset.mem_image.mp hxI with ⟨k, hk, rfl⟩
    exact fixedEndpointEmbed_mem_not_union pset qset hdisjoint hcard k
      (Finset.mem_union_left _ hxP)
  have hTdisjoint : Disjoint pset
      (T.1.image (fixedEndpointEmbed pset qset hdisjoint hcard)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxI
    rcases Finset.mem_image.mp hxI with ⟨k, hk, rfl⟩
    exact fixedEndpointEmbed_mem_not_union pset qset hdisjoint hcard k
      (Finset.mem_union_left _ hxP)
  simp only [fixedEndpointSliceMapVal] at hST''
  have hSdiff : (pset ∪ S.1.image
      (fixedEndpointEmbed pset qset hdisjoint hcard)) \ pset =
      S.1.image (fixedEndpointEmbed pset qset hdisjoint hcard) := by
    ext x
    by_cases hx : x ∈ pset
    · simp [hx, (Finset.disjoint_left.mp hSdisjoint hx)]
    · simp [hx]
  have hTdiff : (pset ∪ T.1.image
      (fixedEndpointEmbed pset qset hdisjoint hcard)) \ pset =
      T.1.image (fixedEndpointEmbed pset qset hdisjoint hcard) := by
    ext x
    by_cases hx : x ∈ pset
    · simp [hx, (Finset.disjoint_left.mp hTdisjoint hx)]
    · simp [hx]
  rw [hSdiff, hTdiff] at hST''
  apply Subtype.ext
  exact Finset.image_injective
    (fixedEndpointEmbed_injective pset qset hdisjoint hcard) hST''

/-- The fiber of the `r`-slice on `Fin N` consisting of the points that contain `pset` and avoid
`qset`. -/
abbrev fixedEndpointSliceFiber
    {N r : ℕ} (pset qset : Finset (Fin N)) : Type :=
  {T : Slice N r // fixedEndpointFiberPredicate pset qset T}

/-- `fixedEndpointSliceMap` with its codomain restricted to the fiber. -/
noncomputable def fixedEndpointSliceMapFiber
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) :
    Slice M s → fixedEndpointSliceFiber (r := r) pset qset :=
  fun S => ⟨fixedEndpointSliceMap pset qset hdisjoint hcard hpr S,
    fixedEndpointSliceMap_mem pset qset hdisjoint hcard hpr S⟩

lemma fixedEndpointSliceFiber_card
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) :
    Fintype.card (fixedEndpointSliceFiber (r := r) pset qset) = Nat.choose M s := by
  have hps : pset.card ≤ r := by omega
  have hfiltered := claim65_slice_fixed_membership_card pset qset hdisjoint hps
  have hresidual : N - pset.card - qset.card = M := by
    exact (fixedEndpointResidual_card pset qset hdisjoint).symm.trans hcard
  have hrs : r - pset.card = s := by omega
  change Fintype.card
      {T : Slice N r // fixedEndpointFiberPredicate pset qset T} = Nat.choose M s
  rw [Fintype.card_subtype]
  change ((Finset.univ : Finset (Slice N r)).filter
      (fun T => fixedEndpointFiberPredicate pset qset T)).card = _
  rw [hresidual, hrs] at hfiltered
  have hfiltereq :
      ((Finset.univ : Finset (Slice N r)).filter
          (fun T => fixedEndpointFiberPredicate pset qset T)) =
        ((Finset.univ : Finset (Slice N r)).filter
          (fun T => pset ⊆ T.1 ∧ T.1 ∩ qset = ∅)) := by
    apply Finset.filter_congr
    intro T hT
    rfl
  rw [hfiltereq]
  exact hfiltered

lemma fixedEndpointSliceMapFiber_bijective
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) :
    Function.Bijective
      (fixedEndpointSliceMapFiber pset qset hdisjoint hcard hpr) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro S T hST
    exact fixedEndpointSliceMap_injective pset qset hdisjoint hcard hpr
      (congrArg Subtype.val hST)
  · rw [Slice.card]
    exact (fixedEndpointSliceFiber_card pset qset hdisjoint hcard hpr).symm

/-- The bijection between the `s`-slice on the `M` residual coordinates and the fiber of the
`r`-slice fixed by `pset` and `qset`, when `|pset| + s = r`. -/
noncomputable def fixedEndpointSliceEquiv
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) :
    Slice M s ≃ fixedEndpointSliceFiber (r := r) pset qset :=
  Equiv.ofBijective (fixedEndpointSliceMapFiber pset qset hdisjoint hcard hpr)
    (fixedEndpointSliceMapFiber_bijective pset qset hdisjoint hcard hpr)

/-- The bijection between the `s`-slice on the `M` residual coordinates and the fiber of the
`r`-slice fixed by `pset` and `qset`, when `|pset| + (M - s) = r`: complement the residual
slice point, then apply `fixedEndpointSliceEquiv`. -/
noncomputable def fixedEndpointSliceEquiv_complement
    {N M r s : ℕ} (pset qset : Finset (Fin N))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hsm : s ≤ M)
    (hpr : pset.card + (M - s) = r) :
    Slice M s ≃ fixedEndpointSliceFiber (r := r) pset qset :=
  (_root_.Slice.complEquiv hsm).trans
    (fixedEndpointSliceEquiv pset qset hdisjoint hcard hpr)

end Slice.LowDegreeTest
