import Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedFamily
import Grassmann.Pseudorandom.Basis26.FourthRow.AmbientRange

/-!
# The fourth row space and its static window

Part of §7 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006): choosing the rows of `M₄` that display basis (26) for the factor
`λ₄` of equation (29). The *live* coordinates are the variables `K₄` on which `λ₄` is
Fourier-expanded; the *static* coordinates are the rest, held fixed. The *fourth-row live map*
sends a vector of `rowspan(M₄)` to its live coordinates.

Here `M₄` is the fourth factor map and its row space is `Basis26.PhysicalRowSpace A 3`, the span
of the images of the standard basis. The static window `Basis26.FourthRow.staticWindow` is the
subspace of this row space killed by the fourth-row live map. This file shows that every
coefficient vector supported on the static half of the coefficient basis
`Basis26.FourthRow.liveStaticCoefficientBasis` is realized by a vector of the static window
(`Basis26.FourthRow.exists_mem_staticWindow_of_staticCoefficient`), and relates a Kronecker
family of readouts to surjectivity of the readout. These are the row-space and live-vanishing
conditions (`hQmem`, `hQlive`) of the row-basis theorem
`exists_fullRowRankMap_liveProjection_eq_comp_withStatic`; the prescribed static readout
(`hQtheta`) is obtained by forward substitution in
`Basis26.RoutingData.exists_fourthQtStaticFamily_of_triangular`.

## Why coordinate vectors of basis (26) are not used

Basis (26) is built from the quotient tower of the first three rows, and for the fourth row
there is no description of the row space as a span of coordinate vectors of that basis. A
subspace of a coordinate span need not be a coordinate subspace: `span(e₀ + e₁)` lies in
`span(e₀) ⊔ span(e₁)` but contains neither `e₀` nor `e₁`. The generators of §5.3 and
equation (26) are sheared:

* `A₁₀ = {p_i + σ(q_{Ω₁}) + σ(v,w) | i ∈ Ω₁ ∪ Ω₂}`;
* `B_s = {q_j + σ(p_{Δ_{[s+1:m]}}) + σ(v,u,w) | j ∈ Δ_s}`, contributing to `A₉`;
* `A₁₂ = {u_i + σ(q_{Ω₂},v,w) | i ∈ Γ}`.

So, for example, the `p`-coordinate vector selected for the `Ω₁`/`Ω₂` slots lies in the first
row space but need not lie in the fourth, and the normal form removes only specified
correction terms. The static readout cannot ignore the shears either: an `A₉` `p`-correction
can change the selected `Ω` coordinates. The readout matrix of
`Basis26.FourthRow.liveStaticCoefficientBasis` is computed in the module
`Basis26.FourthRowQt.StaticReadout` and is lower triangular; its `Γ` block uses both the `A₁₂`
directions and directions absorbed from the cleared `A₁₁` combinations.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-! ### Generators of the row space -/

/-- Every image `A' x` of the factor map `A' = fourRowSpaceFactorMap A row` lies in its row
space. -/
theorem Basis26.apply_mem_physicalRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (row : Fin 4)
    (x : Fin i → F2) :
    (FullRowRankMap.fourRowSpaceFactorMap A row :
        (Fin i → F2) →ₗ[F2] (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) x ∈
      Basis26.PhysicalRowSpace A row :=
  LinearMap.mem_range_self _ x

/-- The live coordinates read by `basisLeftCoordinateMap` are the `Sum.inl` coordinates of the
representation in the split basis. -/
theorem basisLeftCoordinateMap_apply_eq_repr
    {K : Type*} {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {liveIdx staticIdx : Type*} [Fintype liveIdx]
    (b : Module.Basis (liveIdx ⊕ staticIdx) K V) (v : V) (k : liveIdx) :
    basisLeftCoordinateMap b v k = b.repr v (Sum.inl k) :=
  rfl

/-- The row space of a factor map is the span of its `i` rows, the images of the standard basis.

This is the fourth-row counterpart of `Basis26.secondRowSpace_eq_span_secondRowBlock`; here the
spanning family consists of row vectors, not of a block of basis-(26) coordinate vectors. -/
theorem Basis26.physicalRowSpace_eq_span_physicalRows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (row : Fin 4) :
    Basis26.PhysicalRowSpace A row =
      Submodule.span F2
        (Set.range fun k : Fin i =>
          (FullRowRankMap.fourRowSpaceFactorMap A row :
              (Fin i → F2) →ₗ[F2] (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single k 1)) := by
  classical
  have hb : Submodule.span F2 (Set.range (Pi.basisFun F2 (Fin i))) = ⊤ :=
    (Pi.basisFun F2 (Fin i)).span_eq
  have hrange :
      Basis26.PhysicalRowSpace A row =
        LinearMap.range
          (FullRowRankMap.fourRowSpaceFactorMap A row :
            (Fin i → F2) →ₗ[F2] (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) :=
    rfl
  rw [hrange, LinearMap.range_eq_map, ← hb, Submodule.map_span, ← Set.range_comp]
  simp [Function.comp_def, Pi.basisFun_apply]

/-- The row space of each factor map has dimension `i`. For the fourth row this is the
dimension hypothesis of `exists_fullRowRankMap_liveProjection_eq_comp_withStatic`. -/
theorem Basis26.finrank_physicalRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (row : Fin 4) :
    Module.finrank F2 (Basis26.PhysicalRowSpace A row) = i := by
  rw [FullRowRankMap.finrank_rowSpace]
  exact Fintype.card_fin i

/-! ### The static window

The conditions `hQmem` and `hQlive` of `exists_fullRowRankMap_liveProjection_eq_comp_withStatic`
say together that `Q k` lies in the row space of `M₄` and is killed by the fourth-row live map,
that is, that `Q k` lies in `Basis26.FourthRow.staticWindow`.
-/

/-- The static window of the fourth row: the vectors of the row space of `M₄` killed by the
ambient live map `Basis26.FourthRow.ambientLiveMap`.

The ambient live map is an arbitrary linear extension (`LinearMap.exists_extend`), but on the row
space it equals `Basis26.FourthRow.physicalLiveMap` by
`Basis26.FourthRow.ambientLiveMap_domRestrict`, so the window does not depend on that choice. -/
abbrev Basis26.FourthRow.staticWindow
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Submodule F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  Basis26.PhysicalRowSpace A 3 ⊓
    LinearMap.ker (Basis26.FourthRow.ambientLiveMap A hnormal hUsup S H)

/-! ### Static coefficient vectors in the static window

By `Basis26.FourthRow.physicalToCoefficient_surjective`, every element of the fourth form-(18)
coefficient submodule is the coefficient vector of some vector of `Basis26.PhysicalRowSpace A 3`.
If the coefficient vector is supported on the static half of
`Basis26.FourthRow.liveStaticCoefficientBasis` (indexed by `K4Index ⊕ StaticIndex`), the live
map kills it, because the live map is `k4Map` applied to the live coordinates
`basisLeftCoordinateMap`. So each slot of the static readout reduces to a question about
coefficient vectors: which combination of static basis vectors has the prescribed readout. -/

/-- A coefficient vector supported on the static half of the split coefficient basis is killed
by the fourth-row coefficient live map. -/
theorem Basis26.FourthRow.coefficientLiveMap_reprSymm_static
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (c : Basis26.FourthRow.CoefficientSplitIndex S H →₀ F2)
    (hc : ∀ k : Basis26.FourthRow.K4Index S H, c (Sum.inl k) = 0) :
    Basis26.FourthRow.coefficientLiveMap S H
        ((Basis26.FourthRow.liveStaticCoefficientBasis S H).repr.symm c) = 0 := by
  have hleft :
      basisLeftCoordinateMap (Basis26.FourthRow.liveStaticCoefficientBasis S H)
          ((Basis26.FourthRow.liveStaticCoefficientBasis S H).repr.symm c) = 0 := by
    funext k
    rw [basisLeftCoordinateMap_apply_eq_repr,
      (Basis26.FourthRow.liveStaticCoefficientBasis S H).repr.apply_symm_apply]
    exact hc k
  rw [Basis26.FourthRow.coefficientLiveMap, LinearMap.comp_apply, hleft, map_zero]

/-- Every coefficient vector `c` supported on the static half of the split coefficient basis is
the coefficient vector of some `x` in the static window of the fourth row. -/
theorem Basis26.FourthRow.exists_mem_staticWindow_of_staticCoefficient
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (c : Basis26.FourthRow.CoefficientSplitIndex S H →₀ F2)
    (hc : ∀ k : Basis26.FourthRow.K4Index S H, c (Sum.inl k) = 0) :
    ∃ x : Basis26.PhysicalRowSpace A 3,
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
          Basis26.FourthRow.staticWindow A hnormal hUsup S H ∧
        Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x =
          (Basis26.FourthRow.liveStaticCoefficientBasis S H).repr.symm c := by
  classical
  obtain ⟨x, hx⟩ :=
    Basis26.FourthRow.physicalToCoefficient_surjective A hnormal hPairDis hUsup
      ((Basis26.FourthRow.liveStaticCoefficientBasis S H).repr.symm c)
  refine ⟨x, ⟨x.2, ?_⟩, hx⟩
  -- `ambientLiveMap` agrees with `physicalLiveMap` on the row space.
  have hrestrict :
      Basis26.FourthRow.ambientLiveMap A hnormal hUsup S H
          (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) =
        Basis26.FourthRow.physicalLiveMap A hnormal hUsup S H x := by
    have := Basis26.FourthRow.ambientLiveMap_domRestrict A hnormal hUsup S H
    exact congrArg (fun f => f x) this
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  rw [hrestrict, Basis26.FourthRow.physicalLiveMap,
    LinearMap.comp_apply, hx]
  exact Basis26.FourthRow.coefficientLiveMap_reprSymm_static S H c hc

/-- A family of `W`-preimages of the standard basis vectors under `theta`, one for each slot `k`,
can be chosen as a single function `Q : κ → (Fin d → F2)`. -/
theorem exists_staticKroneckerFamily
    {d : ℕ} {κ : Type*} [DecidableEq κ]
    (W : Submodule F2 (Fin d → F2))
    (theta : (Fin d → F2) →ₗ[F2] (κ → F2))
    (h : ∀ k : κ, ∃ x ∈ W, theta x = Pi.single k 1) :
    ∃ Q : κ → (Fin d → F2),
      (∀ k, Q k ∈ W) ∧ ∀ k, theta (Q k) = Pi.single k 1 := by
  choose Q hQW hQtheta using h
  exact ⟨Q, hQW, hQtheta⟩

/-- If every standard basis vector `Pi.single k 1` has a preimage in `W` under `theta`, then
`theta` maps `W` onto the whole space. -/
theorem map_eq_top_of_forall_single
    {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Submodule F2 (Fin d → F2))
    (theta : (Fin d → F2) →ₗ[F2] (κ → F2))
    (h : ∀ k : κ, ∃ x ∈ W, theta x = Pi.single k 1) :
    Submodule.map theta W = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro y -
  choose Q hQW hQtheta using h
  refine ⟨∑ k : κ, y k • Q k, Submodule.sum_mem _ ?_, ?_⟩
  · intro k _
    exact Submodule.smul_mem _ _ (hQW k)
  · rw [map_sum]
    calc
      (∑ k : κ, theta (y k • Q k)) = ∑ k : κ, y k • Pi.single k (1 : F2) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [map_smul, hQtheta k]
      _ = y := piSingleExpansion y

/-- Conversely, if `theta` maps `W` onto the whole space, every standard basis vector
`Pi.single k 1` has a preimage in `W`. -/
theorem forall_single_of_map_eq_top
    {d : ℕ} {κ : Type*}
    (W : Submodule F2 (Fin d → F2))
    (theta : (Fin d → F2) →ₗ[F2] (κ → F2))
    (h : Submodule.map theta W = ⊤)
    [DecidableEq κ] (k : κ) :
    ∃ x ∈ W, theta x = Pi.single k 1 := by
  have hmem : (Pi.single k 1 : κ → F2) ∈ Submodule.map theta W := by
    rw [h]
    exact Submodule.mem_top
  exact Submodule.mem_map.mp hmem

end Grassmann.Pseudorandom
