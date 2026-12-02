import Grassmann.Pseudorandom.Basis26.SecondRow.K2Range
import Grassmann.Pseudorandom.Basis26.RRowsStaticFamily
import Grassmann.Pseudorandom.NormalForm.LiveProjectionBasis

/-!
# Normalization of the second row of basis (26)

This file chooses the second matrix `M₂` in the simultaneous basis-(26) display of TR18-006
(Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*), §5.5,
without changing its row space. Its live coefficient map (the map to the coordinates on the
variables of the `K_s` of §7) is the equation-(29) map of
`K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})`, with one distinct source row for every
labeled `K₂` coordinate (`exists_normalized`); `exists_normalized_withRRows` additionally places
the common `rRows` static coordinates (the §5.1 rows shared by exactly three matrices) on their
own source rows.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

namespace Basis26.SecondRow

/-- The equation-(29) map of `K₂` at the block counts of the basis-(26) source. -/
def k2Map
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex → F2) :=
  eq29ClearedK2Map data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count

/-- The second-row `K₂` coefficient map is injective. -/
theorem k2Map_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective (k2Map data) := by
  intro x y hxy
  apply dualFrequencyAction_eq29ClearedK2Map_injective
  rw [dualFrequencyAction_eq_linearMap_apply,
    dualFrequencyAction_eq_linearMap_apply]
  exact hxy

/-- The seven `K₂` blocks fit in the second matrix's source rows: their total size is at most
the rank `idx.1`. -/
theorem sourceCard_le_rank
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Fintype.card
        (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
          data.source.sharedA2.n5 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) ≤ idx.1 := by
  calc
    Fintype.card
          (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
            data.source.sharedA2.n5 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) =
        Module.finrank F2
          (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
            data.source.sharedA2.n5 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count → F2) := by
      rw [Module.finrank_fintype_fun_eq_card]
    _ = Module.finrank F2 (LinearMap.range (k2Map data)) :=
      (LinearMap.finrank_range_of_inj (k2Map_injective data)).symm
    _ = Module.finrank F2
        (LinearMap.range
          (data.source.basis26SecondRowLiveMap A hnormal data.hUsup)) := by
      rw [data.source.basis26SecondRowLiveMap_range A hnormal data.hUsup]
      rfl
    _ ≤ Module.finrank F2
        (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace :=
      LinearMap.finrank_range_le _
    _ = idx.1 := by
      rw [FullRowRankMap.finrank_rowSpace, Fintype.card_fin]

/-- The `K₂` coordinates and the common `rRows` static coordinates together fit in the second
matrix's source rows. -/
theorem sourceCard_add_rRows_le_rank
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Fintype.card
        (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
          data.source.sharedA2.n5 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) +
      Fintype.card data.RRowsIndex ≤ idx.1 := by
  have hsecond := NormalForm.Blocks.secondRowCount data.HN.carriers
  have hpsi := data.HN.carriers.hpsi
  have hr : data.HN.carriers.n0 + data.HN.carriers.n2 +
      data.HN.carriers.n3 = data.HN.carriers.rRows := by
    simpa only [NormalForm.Blocks.r2] using data.r2_eq_rRows
  rw [hr, ← hpsi] at hsecond
  unfold FourWiseGeneral.secondInputRows at hsecond
  simp only [Eq29.ClearedK2Index, Basis26.NormalForm.RRowsIndex,
    Fintype.card_sum, Fintype.card_fin]
  rw [← data.countsMatch.sigma1_eq, ← data.countsMatch.sigma3_eq,
    ← data.countsMatch.phi5_eq, ← data.countsMatch.psi7a_eq,
    ← data.countsMatch.d0Right_eq, ← data.countsMatch.delta1_eq,
    ← data.countsMatch.rRows_eq]
  omega

/-- Assign the `K₂` and common `rRows` coordinates jointly to distinct
second-matrix source rows. -/
noncomputable def jointSourceRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count ⊕
      data.RRowsIndex) ↪ Fin idx.1 :=
  Nonempty.some (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_sum]
    exact sourceCard_add_rRows_le_rank data))

/-- Assign the labeled `K₂` coordinates to distinct second-matrix source rows. -/
noncomputable def sourceRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (_hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count ↪ Fin idx.1 :=
  Function.Embedding.inl.trans (jointSourceRows data)

/-- The source rows assigned to the common `rRows` static coordinates: the right summand of
`jointSourceRows`. -/
noncomputable def rRowsSourceRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) : data.RRowsIndex ↪ Fin idx.1 :=
  Function.Embedding.inr.trans (jointSourceRows data)

/-- The source rows of the `K₂` coordinates and of the `rRows` coordinates are pairwise
distinct. -/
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

/-- Read the equation-(26) `K₂` coordinates from their assigned source rows. -/
noncomputable def sourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) :=
  LinearMap.funLeft F2 F2 (sourceRows data hnormal)

/-- TR18-006 §5.5, equation (26), second-row normalization: there is a
same-rowspace second matrix whose live coefficient map is `K₂` on the labeled source rows. -/
theorem exists_normalized
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C2 : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C2.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace ∧
        (data.source.basis26LiveCoordinateMap A hnormal data.hUsup).comp
            ((C2 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          (k2Map data).comp (sourceMap data hnormal) := by
  apply exists_fullRowRankMap_liveProjection_eq_comp
    (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace
    (data.source.basis26LiveCoordinateMap A hnormal data.hUsup)
    (k2Map data)
    (k2Map_injective data)
    (data.source.basis26SecondRowLiveMap_range A hnormal data.hUsup)
    (sourceRows data hnormal)
    (sourceRows data hnormal).injective
    (by
      rw [FullRowRankMap.finrank_rowSpace]
      exact Fintype.card_fin idx.1)

/-- Equation (26), second-row normalization with the common `rRows` rows: there is a
same-rowspace second matrix whose live map is `K₂` on the labeled source rows, whose
`rRowsStaticReadout` reads off the `rRows` source rows, and which sends those rows to
`rRowsStaticFamily`. -/
theorem exists_normalized_withRRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C2 : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C2.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace ∧
        (data.source.basis26LiveCoordinateMap A hnormal data.hUsup).comp
            ((C2 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          (k2Map data).comp (sourceMap data hnormal) ∧
        data.rRowsStaticReadout.comp
            ((C2 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          LinearMap.funLeft F2 F2 (rRowsSourceRows data) ∧
        ∀ j, ((C2 : FullRowRankMap
              (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single (rRowsSourceRows data j) 1) =
          data.rRowsStaticFamily j := by
  apply exists_fullRowRankMap_liveProjection_eq_comp_withStatic
    (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace
    (data.source.basis26LiveCoordinateMap A hnormal data.hUsup)
    (k2Map data)
    (k2Map_injective data)
    (data.source.basis26SecondRowLiveMap_range A hnormal data.hUsup)
    data.rRowsStaticReadout
    data.rRowsStaticFamily
    data.rRowsStaticFamily_mem_secondRowSpace
    data.basis26LiveCoordinateMap_rRowsStaticFamily_eq_zero
    data.rRowsStaticReadout_family
    (sourceRows data hnormal)
    (rRowsSourceRows data)
    (sourceRows_sum_rRowsSourceRows_injective data hnormal)
    (by
      rw [FullRowRankMap.finrank_rowSpace]
      exact Fintype.card_fin idx.1)

end Basis26.SecondRow

end Grassmann.Pseudorandom
