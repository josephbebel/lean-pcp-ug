import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P4P8SixCell

/-!
# McKay--Wormald: `P₄/P₈` main-term transport

At the level of six-cell carriers, the `P₄/P₈` case is the `P₁/P₅` case with the two endpoint
pairs swapped. This file records that exact transport and deduces the `P₄/P₈` source-moment
bound from the `P₁/P₅` one. The symmetry holds for carriers and profiles; it is not a pointwise
symmetry of the raw `Y₂` intersections.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The endpoint-pair swap `(e₁, e₂) ↦ (e₂, e₁)`; the source choice is left fixed. -/
def mckayWormaldDSwitchingReverseY3SwapEndpointCells
    {n : ℕ} (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (Fin n × Fin n) × (Fin n × Fin n) :=
  (e.2, e.1)

/-- The two-endpoint profile is symmetric in its two endpoint arguments. -/
lemma mckayWormaldDSIncidenceTwoEndpointProfile_comm
    {n : ℕ} (D S : SimpleGraph (Fin n))
    (v a b : Fin n) :
    mckayWormaldDSIncidenceTwoEndpointProfile D S v a b =
      mckayWormaldDSIncidenceTwoEndpointProfile D S v b a := by
  by_cases hab : a = b
  · subst b
    rfl
  · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hab, Ne.symm hab, mul_comm]

/-- Swapping endpoint pairs identifies the two six-edge residual carriers. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_carrier_swap_eq_P4P8
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
        D z (mckayWormaldDSwitchingReverseY3SwapEndpointCells e) =
      mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e := by
  ext u v
  simp only [
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier,
    mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier,
    SimpleGraph.sup_adj]
  tauto

/-- The six-cell injectivity guard is invariant under the endpoint-pair swap. -/
theorem mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_swap_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
        (mckayWormaldDSwitchingReverseY3SwapEndpointCells e) ↔
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e := by
  let p : Fin 6 → Fin 6 := ![2, 1, 0, 5, 4, 3]
  have hp : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hp2 (i : Fin 6) : p (p i) = i := by
    fin_cases i <;> rfl
  have hvec (i : Fin 6) :
      (![e.2.1, z.1.1, e.1.1, e.2.2, z.2.1, e.1.2] : Fin 6 → Fin n) i =
        (![e.1.1, z.1.1, e.2.1, e.1.2, z.2.1, e.2.2] : Fin 6 → Fin n) (p i) := by
    fin_cases i <;> rfl
  constructor
  · intro h
    change Function.Injective
      (![e.2.1, z.1.1, e.1.1, e.2.2, z.2.1, e.1.2] : Fin 6 → Fin n) at h
    intro i j hij
    apply hp
    apply h
    rw [hvec (p i), hvec (p j), hp2 i, hp2 j]
    exact hij
  · intro h
    change Function.Injective
      (![e.1.1, z.1.1, e.2.1, e.1.2, z.2.1, e.2.2] : Fin 6 → Fin n) at h
    intro i j hij
    apply hp
    apply h
    rw [← hvec i, ← hvec j]
    exact hij

/-- The source double-link multiplicity is invariant under the same swap. -/
theorem mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount_swap_eq
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z
        (mckayWormaldDSwitchingReverseY3SwapEndpointCells e) =
      mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e := by
  simp [mckayWormaldDSwitchingReverseY3SwapEndpointCells,
    mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount]
  ac_rfl

/-- The `P₄/P₈` six-cell main-term summand: under the six-cell guard, `2 ^ (source double-link
count)` times the graph-class main term of the `P₄/P₈` non-diagonal residual carrier (or `0` if
no clean residual graph contains it). -/
def mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℝ :=
  if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
    ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
      (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) then
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d)
      else 0)
  else 0

/-- The fixed-`D` `P₄/P₈` six-cell main-term aggregate, the sum of
`mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand` over source choices and
endpoint pairs. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) : ℝ :=
  ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand D z e

/-- The P4/P8 summand is the P1/P5 summand after the endpoint-pair involution. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand_eq_P1P5_swap
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand D z e =
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand D z
        (mckayWormaldDSwitchingReverseY3SwapEndpointCells e) := by
  by_cases hcells :
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
  · have hcells' :=
      (mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_swap_iff z e).mpr hcells
    simp only [mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand,
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand,
      ite_eq_left hcells, ite_eq_left hcells']
    have hcar := mckayWormaldDSwitchingReverseY2Y3P1P5_carrier_swap_eq_P4P8 D z e
    rw [← hcar]
    have hsource := mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount_swap_eq D z e
    rw [hsource]
  · have hcells' : ¬ mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
      (mckayWormaldDSwitchingReverseY3SwapEndpointCells e) := by
      intro h
      exact hcells ((mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_swap_iff z e).mp h)
    simp [mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand,
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand, hcells,
      hcells']

/-- The P4/P8 aggregate reindexes exactly to the P1/P5 aggregate. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate_eq_P1P5
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate (d := d) D =
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate (d := d) D := by
  let eSwap :
      ((Fin n × Fin n) × (Fin n × Fin n)) ≃
        ((Fin n × Fin n) × (Fin n × Fin n)) :=
    { toFun := mckayWormaldDSwitchingReverseY3SwapEndpointCells
      invFun := mckayWormaldDSwitchingReverseY3SwapEndpointCells
      left_inv := by intro e; rfl
      right_inv := by intro e; rfl }
  unfold mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
  apply Fintype.sum_congr
  intro z
  apply Fintype.sum_equiv eSwap
  intro e
  exact mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand_eq_P1P5_swap D z e

/-- The `P₄/P₈` six-cell main-term aggregate satisfies the same three-stratum source-moment
bound as the `P₁/P₅` aggregate, obtained by the endpoint-pair swap. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate_le_sourceMoments
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate (d := d) D ≤
      ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
          ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 2) ^ 2 +
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (4 * (D.edgeFinset.card : ℝ) *
            ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 4) +
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (2 * (D.edgeFinset.card : ℝ) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 4) := by
  have hmassP1 :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2 := by
    intro z e hcells
    have hcells' :=
      (mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_swap_iff z e).mpr hcells
    have h := hmass z
      (mckayWormaldDSwitchingReverseY3SwapEndpointCells e) hcells'
    have hcar :
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e =
          mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z
            (mckayWormaldDSwitchingReverseY3SwapEndpointCells e) := by
      simpa [mckayWormaldDSwitchingReverseY3SwapEndpointCells] using
        mckayWormaldDSwitchingReverseY2Y3P1P5_carrier_swap_eq_P4P8 D z
          (mckayWormaldDSwitchingReverseY3SwapEndpointCells e)
    rw [← hcar] at h
    exact h
  rw [mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate_eq_P1P5
    (d := d) D]
  exact mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate_le_sourceMoments
    (d := d) D hM hGamma hmassP1 hdeg

end
end
end Games.FeigeKilian
