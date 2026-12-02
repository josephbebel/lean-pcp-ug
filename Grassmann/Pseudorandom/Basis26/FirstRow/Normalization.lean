import Grassmann.Pseudorandom.Basis26.FirstRow.Display
import Grassmann.Pseudorandom.Basis26.FirstRow.K1Range
import Grassmann.Pseudorandom.Basis26.RRowsStaticFamily
import Grassmann.Pseudorandom.NormalForm.LiveProjectionBasis

/-!
# Normalization of the first matrix in basis (26)

The first-row normalization of equation (26) in Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.5, in the form used in §7. The
*live* coordinates are the variables `K_s` on which the restrictions `λ_s` are Fourier-expanded;
for `M₁` they are `K₁ = (p_{Δ₀∪Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆})`. There is a full-row-rank
matrix `C1` with the same row space as `M₁` whose live basis-(26) coefficient map is the
equation-(29) map `K₁` applied to the last input rows (the `K₁` rank tail selected by
`termOneFirstRowK1SourceRow`) (`exists_normalized`). `exists_normalized_withRRows` adds that `C1`
can also be chosen so that its first input rows are the `rRows` static basis vectors (the
basis-(26) copy of the intersection of the first three row spaces), read off by
`rRowsStaticReadout`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

namespace Basis26.FirstRow

/-- The seven `K₁` block counts sum to at most the number `idx.1` of input rows of the first
matrix. -/
theorem sourceRows_le_rank
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.source.sharedA2.n1 + data.source.sharedA2.n2 +
        data.source.a7ComplementCount + data.source.a7Rank +
        data.source.delta1Count + data.source.sharedA2.n5 +
        data.source.sharedA2.n6 ≤ idx.1 := by
  have hfirst := data.hfirst
  have hpsi := data.HN.carriers.hpsi
  unfold FourWiseGeneral.firstInputRows at hfirst
  have h :
      data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right + data.HN.carriers.psi7a +
          data.HN.carriers.delta1 + data.HN.carriers.phi5 +
          data.HN.carriers.phi6 ≤ idx.1 := by
    omega
  rw [data.countsMatch.sigma1_eq,
    data.countsMatch.sigma2_eq,
    data.countsMatch.d0Right_eq,
    data.countsMatch.psi7a_eq,
    data.countsMatch.delta1_eq,
    data.countsMatch.phi5_eq,
    data.countsMatch.phi6_eq] at h
  exact h

/-- The `K₁` count plus the number of common `rRows` static vectors is at most the number of
input rows of the first matrix. -/
theorem sourceCard_add_rRows_le_rank
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Fintype.card
        (Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) +
      Fintype.card data.RRowsIndex ≤ idx.1 := by
  have hfirst := data.hfirst
  have hpsi := data.HN.carriers.hpsi
  unfold FourWiseGeneral.firstInputRows at hfirst
  simp only [Eq29.ClearedK1Index, Basis26.NormalForm.RRowsIndex,
    Fintype.card_sum, Fintype.card_fin]
  rw [← data.countsMatch.sigma1_eq, ← data.countsMatch.sigma2_eq,
    ← data.countsMatch.phi5_eq, ← data.countsMatch.phi6_eq,
    ← data.countsMatch.psi7a_eq, ← data.countsMatch.d0Right_eq,
    ← data.countsMatch.delta1_eq, ← data.countsMatch.rRows_eq]
  omega

/-- Restriction of an input-row vector to the equation-(26) `K₁` rank-tail rows
`termOneFirstRowK1SourceRow`. -/
noncomputable def sourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin idx.1 → F2) →ₗ[F2]
      (Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) :=
  LinearMap.funLeft F2 F2
    (termOneFirstRowK1SourceRow (sourceRows_le_rank data))

/-- The input row of the `j`-th common `rRows` static vector: row `j`, among the first rows. The
`K₁` family occupies the last rows, and `sourceCard_add_rRows_le_rank` makes the two sets of
rows disjoint. -/
def rRowsSourceRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (j : data.RRowsIndex) : Fin idx.1 :=
  ⟨j, by
    have hfit := sourceCard_add_rRows_le_rank data
    have hR : Fintype.card data.RRowsIndex ≤ idx.1 :=
      le_trans (Nat.le_add_left _ _) hfit
    have hR' : Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) ≤ idx.1 := by
      simpa only [Basis26.NormalForm.RRowsIndex, Fintype.card_fin] using hR
    exact lt_of_lt_of_le j.isLt hR'⟩

/-- Distinct common `rRows` coordinates use distinct first-matrix source
rows. -/
theorem rRowsSourceRows_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective (rRowsSourceRows data) := by
  intro first second h
  apply Fin.ext
  have hval : (rRowsSourceRows data first).val =
      (rRowsSourceRows data second).val :=
    congrArg (fun x : Fin idx.1 => x.val) h
  simpa only [rRowsSourceRows] using hval

/-- The `K₁` tail selector `termOneFirstRowK1SourceRow` and the `rRows` selector
`rRowsSourceRows` are jointly injective. -/
theorem sourceRows_sum_rRowsSourceRows_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective
      (Sum.elim
        (termOneFirstRowK1SourceRow (sourceRows_le_rank data))
        (rRowsSourceRows data)) := by
  intro first second h
  rcases first with first | first <;> rcases second with second | second
  · exact congrArg Sum.inl
      (termOneFirstRowK1SourceRow_injective
        (sourceRows_le_rank data) h)
  · exfalso
    have hfit := sourceCard_add_rRows_le_rank data
    have hoffset := termOneFirstRowK1TailOffset_lt_total first
    have hval := congrArg Fin.val h
    simp only [Sum.elim_inl, Sum.elim_inr] at hval
    simp only [Eq29.ClearedK1Index, Basis26.NormalForm.RRowsIndex,
      Fintype.card_sum, Fintype.card_fin] at hfit
    rw [termOneFirstRowK1SourceRow_val] at hval
    dsimp only [rRowsSourceRows] at hval
    omega
  · exfalso
    have hfit := sourceCard_add_rRows_le_rank data
    have hoffset := termOneFirstRowK1TailOffset_lt_total second
    have hval := congrArg Fin.val h
    simp only [Sum.elim_inl, Sum.elim_inr] at hval
    simp only [Eq29.ClearedK1Index, Basis26.NormalForm.RRowsIndex,
      Fintype.card_sum, Fintype.card_fin] at hfit
    rw [termOneFirstRowK1SourceRow_val] at hval
    dsimp only [rRowsSourceRows] at hval
    omega
  · exact congrArg Sum.inr (rRowsSourceRows_injective data h)

/-- The `K₁` coefficient map `eq29ClearedK1Map` of equation (29) at the block counts of the
basis-(26) source. -/
def k1Map
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex → F2) :=
  eq29ClearedK1Map data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count

/-- The first-row `K₁` coefficient map is injective. -/
theorem k1Map_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective (k1Map data) := by
  intro x y hxy
  funext k
  have hx := dualFrequencyAction_eq29ClearedK1Map_target
    data.source.sharedA2.n1 data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count x k
  have hy := dualFrequencyAction_eq29ClearedK1Map_target
    data.source.sharedA2.n1 data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count y k
  rw [dualFrequencyAction_eq_linearMap_apply] at hx hy
  exact hx.symm.trans ((congrFun hxy _).trans hy)

/-- Equation (26), first-row normalization (§5.5): there is a full-row-rank first matrix `C1` with
the row space of `M₁` whose live basis-(26) coefficient map is `k1Map ∘ sourceMap`, that is, `K₁`
applied to the rank-tail input rows. -/
theorem exists_normalized
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C1 : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C1.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace ∧
        (data.source.basis26LiveCoordinateMap A hnormal data.hUsup).comp
            ((C1 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          (k1Map data).comp (sourceMap data) := by
  apply exists_fullRowRankMap_liveProjection_eq_comp
    (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace
    (data.source.basis26LiveCoordinateMap A hnormal data.hUsup)
    (k1Map data)
    (k1Map_injective data)
    (data.source.basis26FirstRowLiveMap_range A hnormal data.hUsup)
    (termOneFirstRowK1SourceRow (sourceRows_le_rank data))
    (termOneFirstRowK1SourceRow_injective (sourceRows_le_rank data))
    (by
      rw [FullRowRankMap.finrank_rowSpace]
      exact Fintype.card_fin idx.1)

/-- Equation (26), first-row normalization together with the common intersection rows: there is a
full-row-rank first matrix `C1` with the row space of `M₁` whose live coefficient map is
`k1Map ∘ sourceMap`, whose `rRowsStaticReadout` is the restriction to the rows
`rRowsSourceRows`, and whose row `rRowsSourceRows j` is the static basis vector
`rRowsStaticFamily j`. -/
theorem exists_normalized_withRRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C1 : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C1.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace ∧
        (data.source.basis26LiveCoordinateMap A hnormal data.hUsup).comp
            ((C1 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          (k1Map data).comp (sourceMap data) ∧
        data.rRowsStaticReadout.comp
            ((C1 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          LinearMap.funLeft F2 F2 (rRowsSourceRows data) ∧
        ∀ j, ((C1 : FullRowRankMap
              (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single (rRowsSourceRows data j) 1) =
          data.rRowsStaticFamily j := by
  apply exists_fullRowRankMap_liveProjection_eq_comp_withStatic
    (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace
    (data.source.basis26LiveCoordinateMap A hnormal data.hUsup)
    (k1Map data)
    (k1Map_injective data)
    (data.source.basis26FirstRowLiveMap_range A hnormal data.hUsup)
    data.rRowsStaticReadout
    data.rRowsStaticFamily
    data.rRowsStaticFamily_mem_firstRowSpace
    data.basis26LiveCoordinateMap_rRowsStaticFamily_eq_zero
    data.rRowsStaticReadout_family
    (termOneFirstRowK1SourceRow (sourceRows_le_rank data))
    (rRowsSourceRows data)
    (sourceRows_sum_rRowsSourceRows_injective data)
    (by
      rw [FullRowRankMap.finrank_rowSpace]
      exact Fintype.card_fin idx.1)

end Basis26.FirstRow

end Grassmann.Pseudorandom
