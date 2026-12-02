import Grassmann.Pseudorandom.Basis26.ThirdRow.PhysicalSurjectivity
import Grassmann.Pseudorandom.Basis26.ThirdRow.Correction
import Grassmann.Pseudorandom.Basis26.RRowsStaticFamily
import Grassmann.Pseudorandom.NormalForm.LiveProjectionBasis

/-!
# Third-row normalization for basis (26)

Since the live coordinates of the third row space (those of `K₃ = (a, (p+q)_{Δ₀∪Δ₁})`, on which
`λ₃` is Fourier-expanded in §7) are exactly the range of the injective `K₃` map, the row space
of `M₃` has a basis (a full-row-rank matrix `C3` with the same row space) whose live projection
is the `K₃` map read on designated source rows (`Basis26.ThirdRow.exists_normalized`); the
variant `exists_normalized_withRRows` also places the basis vectors of the `rRows` block (the
§5.1 rows common to `M₁, M₂, M₃`) on further designated rows. This representative is used in the
change of variables of equation (29) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

namespace Basis26.ThirdRow

/-- The `K₃` coefficient map `thirdRowMap` at the block counts of a normal form. -/
noncomputable def k3Map
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex → F2) :=
  data.source.thirdRowMap A

/-- The `K₃` map is injective. -/
theorem k3Map_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Function.Injective (k3Map data) :=
  data.source.thirdRowMap_injective A hnormal data.hUsup

/-- The number of `K₃` source indices is at most the number of rows of the third matrix. -/
theorem sourceCard_le_rank
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Fintype.card
        (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) ≤ idx.1 := by
  calc
    Fintype.card
          (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) =
        Module.finrank F2
          (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count → F2) := by
      rw [Module.finrank_fintype_fun_eq_card]
    _ = Module.finrank F2 (LinearMap.range (k3Map data)) :=
      (LinearMap.finrank_range_of_inj (k3Map_injective data hnormal)).symm
    _ = Module.finrank F2
        (LinearMap.range
          (data.source.thirdPhysicalLiveMap A hnormal data.hUsup)) := by
      rw [data.source.thirdPhysicalLiveMap_range A hnormal data.hUsup]
      rfl
    _ ≤ Module.finrank F2
        (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace :=
      LinearMap.finrank_range_le _
    _ = idx.1 := by
      rw [FullRowRankMap.finrank_rowSpace, Fintype.card_fin]

/-- The `K₃` source indices together with the `rRows` indices number at most the rows of the
third matrix. -/
theorem sourceCard_add_rRows_le_rank
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Fintype.card
        (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) +
      Fintype.card data.RRowsIndex ≤ idx.1 := by
  have hthird := NormalForm.Blocks.thirdRowCount data.HN.carriers
  have hpsi := data.HN.carriers.hpsi
  have hr : data.HN.carriers.n0 + data.HN.carriers.n1 +
      data.HN.carriers.n3 = data.HN.carriers.rRows := by
    simpa only [NormalForm.Blocks.r3] using data.r3_eq_rRows
  rw [hr, ← hpsi] at hthird
  unfold FourWiseGeneral.thirdInputRows at hthird
  simp only [Eq29.ClearedK3Index, Basis26.NormalForm.RRowsIndex,
    Fintype.card_sum, Fintype.card_fin]
  rw [← data.countsMatch.sigma1_eq, ← data.countsMatch.sigma2_eq,
    ← data.countsMatch.sigma3_eq, ← data.countsMatch.sigma4_eq,
    ← data.countsMatch.psi7a_eq, ← data.countsMatch.d0Right_eq,
    ← data.countsMatch.delta1_eq, ← data.countsMatch.rRows_eq]
  omega

/-- An injective assignment of the `K₃` source indices and the `rRows` indices to rows of the
third matrix (chosen by cardinality). -/
noncomputable def jointSourceRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count ⊕
      data.RRowsIndex) ↪ Fin idx.1 :=
  Nonempty.some (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_sum]
    exact sourceCard_add_rRows_le_rank data))

/-- The rows of the third matrix assigned to the `K₃` source indices (the left part of
`jointSourceRows`). -/
noncomputable def sourceRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (_hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count ↪ Fin idx.1 :=
  Function.Embedding.inl.trans (jointSourceRows data)

/-- The rows of the third matrix assigned to the `rRows` indices (the right part of
`jointSourceRows`). -/
noncomputable def rRowsSourceRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) : data.RRowsIndex ↪ Fin idx.1 :=
  Function.Embedding.inr.trans (jointSourceRows data)

/-- The rows assigned to the `K₃` indices and to the `rRows` indices are all distinct. -/
theorem sourceRows_sum_rRowsSourceRows_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Function.Injective
      (Sum.elim (sourceRows data hnormal) (rRowsSourceRows data)) := by
  intro first second h
  apply (jointSourceRows data).injective
  rcases first with first | first <;> rcases second with second | second <;>
  simpa only [sourceRows, rRowsSourceRows, Function.Embedding.trans_apply,
    Function.Embedding.inl_apply, Function.Embedding.inr_apply,
    Sum.elim_inl, Sum.elim_inr] using h

/-- Restriction of a vector indexed by the rows of the third matrix to the `K₃` source rows. -/
noncomputable def sourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) :=
  LinearMap.funLeft F2 F2 (sourceRows data hnormal)

/-- Third-row normalization for equation (26): there is a full-row-rank matrix `C3` with the
same row space as `M₃` whose basis-(26) live coordinates are the `K₃` map applied to the
restriction to the `K₃` source rows. -/
theorem exists_normalized
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C3 : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C3.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace ∧
        (data.source.basis26LiveCoordinateMap A hnormal data.hUsup).comp
            ((C3 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          (k3Map data).comp (sourceMap data hnormal) := by
  apply exists_fullRowRankMap_liveProjection_eq_comp
    (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace
    (data.source.basis26LiveCoordinateMap A hnormal data.hUsup)
    (k3Map data)
    (k3Map_injective data hnormal)
    (data.source.thirdPhysicalLiveMap_range A hnormal data.hUsup)
    (sourceRows data hnormal)
    (sourceRows data hnormal).injective
    (by
      rw [FullRowRankMap.finrank_rowSpace]
      exact Fintype.card_fin idx.1)

/-- Third-row normalization with the `rRows` vectors: there is a full-row-rank matrix `C3` with
the same row space as `M₃` such that (1) its live coordinates are the `K₃` map on the `K₃`
source rows, (2) its `rRows` static readout is the restriction to the `rRows` source rows, and
(3) it sends the unit vector of the `j`-th `rRows` source row to `rRowsStaticFamily j`. -/
theorem exists_normalized_withRRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C3 : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C3.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace ∧
        (data.source.basis26LiveCoordinateMap A hnormal data.hUsup).comp
            ((C3 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          (k3Map data).comp (sourceMap data hnormal) ∧
        data.rRowsStaticReadout.comp
            ((C3 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          LinearMap.funLeft F2 F2 (rRowsSourceRows data) ∧
        ∀ j, ((C3 : FullRowRankMap
              (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single (rRowsSourceRows data j) 1) =
          data.rRowsStaticFamily j := by
  apply exists_fullRowRankMap_liveProjection_eq_comp_withStatic
    (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace
    (data.source.basis26LiveCoordinateMap A hnormal data.hUsup)
    (k3Map data)
    (k3Map_injective data hnormal)
    (data.source.thirdPhysicalLiveMap_range A hnormal data.hUsup)
    data.rRowsStaticReadout
    data.rRowsStaticFamily
    data.rRowsStaticFamily_mem_thirdRowSpace
    data.basis26LiveCoordinateMap_rRowsStaticFamily_eq_zero
    data.rRowsStaticReadout_family
    (sourceRows data hnormal)
    (rRowsSourceRows data)
    (sourceRows_sum_rRowsSourceRows_injective data hnormal)
    (by
      rw [FullRowRankMap.finrank_rowSpace]
      exact Fintype.card_fin idx.1)

end Basis26.ThirdRow

end Grassmann.Pseudorandom
