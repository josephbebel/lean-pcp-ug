import PCP.BGHSV05.EccStar.Program.Rank.Slice

/-! Split an integer affine region into residue classes of a fixed stride. -/

namespace PCP.BGHSV05

open scoped BigOperators
open scoped Classical

/-- Quotient indices whose abscissas lie in the given interval. -/
def residueIndexBounds (stride r : ℤ) (bounds : ℤ × ℤ) : ℤ × ℤ :=
  (-((r - bounds.1) / stride), (bounds.2 - r) / stride)

theorem residueIndexBounds_spec (stride r t : ℤ) (hs : 0 < stride) (bounds : ℤ × ℤ) :
    t ∈ Finset.Icc (residueIndexBounds stride r bounds).1 (residueIndexBounds stride r bounds).2 ↔
      r + stride * t ∈ Finset.Icc bounds.1 bounds.2 := by
  simp only [residueIndexBounds, Finset.mem_Icc, neg_le, Int.le_ediv_iff_mul_le hs, neg_mul]
  rw [mul_comm t stride]
  omega

/-- Summing over quotient intervals of the residue classes visits each abscissa once. -/
theorem sum_residueIndexBounds {α : Type*} [AddCommMonoid α] (stride : ℤ) (hs : 0 < stride)
    (bounds : ℤ × ℤ) (f : ℤ → α) :
    (∑ x ∈ Finset.Icc bounds.1 bounds.2, f x) =
      ∑ r ∈ Finset.Ico (0 : ℤ) stride,
        let b := residueIndexBounds stride r bounds
        ∑ t ∈ Finset.Icc b.1 b.2, f (r + stride * t) := by
  classical
  have hm : (Finset.Icc bounds.1 bounds.2 : Set ℤ).MapsTo
      (fun x => x % stride) (Finset.Ico 0 stride : Finset ℤ) := by
    intro x _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hs.ne', Int.emod_lt_of_pos _ hs⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro r hr
  dsimp only
  rw [Finset.mem_Ico] at hr
  symm
  apply Finset.sum_bij (fun t _ => r + stride * t)
  · intro t ht
    exact Finset.mem_filter.mpr ⟨(residueIndexBounds_spec stride r t hs bounds).mp ht, by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]⟩
  · intro t _ u _ he
    have he' : stride * t = stride * u := by omega
    exact mul_left_cancel₀ hs.ne' he'
  · intro x hx
    obtain ⟨hxB, hxR⟩ := Finset.mem_filter.mp hx
    have h : r + stride * (x / stride) = x := by
      rw [← hxR, Int.emod_add_mul_ediv]
    refine ⟨x / stride, (residueIndexBounds_spec stride r _ hs bounds).mpr ?_, h⟩
    rw [h]
    exact hxB
  · intros
    rfl

def residueUpperLine (stride r : ℤ) (row : AffineInequality) : AffineLine :=
  (-(row.1 * (stride / row.2.1)), (row.2.2 - row.1 * r) / row.2.1)

def residueLowerLine (stride r : ℤ) (row : AffineInequality) : AffineLine :=
  (row.1 * (stride / -row.2.1), -((row.2.2 - row.1 * r) / -row.2.1))

def residueFlatRow (stride r : ℤ) (row : AffineInequality) : AffineInequality :=
  (0, row.1 * stride, row.2.2 - row.1 * r)

theorem residueUpperLine_spec (stride r t y : ℤ) (row : AffineInequality)
    (hb : 0 < row.2.1) (hd : row.2.1 ∣ stride) :
    affineInequalityHolds row (r + stride * t) y ↔
      y ≤ affineLineEval (residueUpperLine stride r row) t := by
  unfold affineInequalityHolds affineLineEval residueUpperLine
  have hx : row.2.1 * (stride / row.2.1) = stride :=
    Int.mul_ediv_cancel' hd
  have hq := affineSliceBound_onResidue row.1 row.2.1 row.2.2 r (stride / row.2.1) t hb.ne'
  rw [hx] at hq
  have h := Int.le_ediv_iff_mul_le (a := y) (b := row.2.2 - row.1 * (r + stride * t)) hb
  rw [hq, mul_comm y row.2.1] at h
  rw [neg_mul]
  omega

theorem residueLowerLine_spec (stride r t y : ℤ) (row : AffineInequality)
    (hb : row.2.1 < 0) (hd : -row.2.1 ∣ stride) :
    affineInequalityHolds row (r + stride * t) y ↔
      affineLineEval (residueLowerLine stride r row) t ≤ y := by
  unfold affineInequalityHolds affineLineEval residueLowerLine
  have hx : -row.2.1 * (stride / -row.2.1) = stride :=
    Int.mul_ediv_cancel' hd
  have hq := affineSliceBound_onResidue row.1 (-row.2.1) row.2.2 r
    (stride / -row.2.1) t (by omega)
  rw [hx] at hq
  have h := Int.le_ediv_iff_mul_le (a := -y) (b := row.2.2 - row.1 * (r + stride * t))
    (show 0 < -row.2.1 by omega)
  rw [hq, neg_mul_neg, mul_comm y row.2.1] at h
  dsimp only
  omega

theorem residueFlatRow_spec (stride r t y : ℤ) (row : AffineInequality) (hb : row.2.1 = 0) :
    affineInequalityHolds row (r + stride * t) y ↔
      affineInequalityHolds (residueFlatRow stride r row) 0 t := by
  unfold affineInequalityHolds residueFlatRow
  dsimp only
  rw [hb, zero_mul, add_zero, zero_mul, zero_add, mul_add, ← mul_assoc]
  omega

abbrev residueLowerLines (stride r lo : ℤ) (rows : List AffineInequality) : List AffineLine :=
  (0, lo) :: ((rows.filter fun row => row.2.1 < 0).map (residueLowerLine stride r))

abbrev residueUpperLines (stride r hi : ℤ) (rows : List AffineInequality) : List AffineLine :=
  (0, hi) :: ((rows.filter fun row => 0 < row.2.1).map (residueUpperLine stride r))

def residueFlatRows (stride r : ℤ) (rows : List AffineInequality) : List AffineInequality :=
  ((rows.filter fun row => row.2.1 == 0).map (residueFlatRow stride r))

theorem affineRegion_onResidue (stride r t y : ℤ) (rows : List AffineInequality)
    (bounds : ℤ × ℤ) (hd : ∀ row ∈ rows, row.2.1 ∣ stride ∨ row.2.1 = 0) :
    (bounds.1 ≤ y ∧ y ≤ bounds.2 ∧ ∀ row ∈ rows,
      affineInequalityHolds row (r + stride * t) y) ↔
      (∀ l ∈ residueLowerLines stride r bounds.1 rows, affineLineEval l t ≤ y) ∧
      (∀ u ∈ residueUpperLines stride r bounds.2 rows, y ≤ affineLineEval u t) ∧
      ∀ row ∈ residueFlatRows stride r rows, affineInequalityHolds row 0 t := by
  constructor
  · rintro ⟨hl, hu, hrows⟩
    refine ⟨?_, ?_, ?_⟩
    · intro l hh
      rcases List.mem_cons.mp hh with rfl | hm
      · simpa [affineLineEval] using hl
      · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
        have hm := List.mem_filter.mp hrow
        have hneg : row.2.1 < 0 := of_decide_eq_true hm.2
        have hdiv := (hd row hm.1).resolve_right (ne_of_lt hneg)
        exact (residueLowerLine_spec stride r t y row hneg (neg_dvd.mpr hdiv)).mp (hrows row hm.1)
    · intro u hh
      rcases List.mem_cons.mp hh with rfl | hm
      · simpa [affineLineEval] using hu
      · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
        have hm := List.mem_filter.mp hrow
        have hpos : 0 < row.2.1 := of_decide_eq_true hm.2
        have hdiv := (hd row hm.1).resolve_right hpos.ne'
        exact (residueUpperLine_spec stride r t y row hpos hdiv).mp (hrows row hm.1)
    · intro s hs
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hs
      have hm := List.mem_filter.mp hrow
      exact (residueFlatRow_spec stride r t y row (beq_iff_eq.mp hm.2)).mp (hrows row hm.1)
  · rintro ⟨hl, hu, hflat⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [affineLineEval] using hl (0, bounds.1) List.mem_cons_self
    · simpa [affineLineEval] using hu (0, bounds.2) List.mem_cons_self
    · intro row hm
      rcases lt_trichotomy row.2.1 0 with hneg | hzero | hpos
      · have hdiv := (hd row hm).resolve_right (ne_of_lt hneg)
        apply (residueLowerLine_spec stride r t y row hneg (neg_dvd.mpr hdiv)).mpr
        exact hl _ (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨row, List.mem_filter.mpr ⟨hm, decide_eq_true hneg⟩, rfl⟩))
      · apply (residueFlatRow_spec stride r t y row hzero).mpr
        exact hflat _ (List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hm, beq_iff_eq.mpr hzero⟩, rfl⟩)
      · have hdiv := (hd row hm).resolve_right hpos.ne'
        apply (residueUpperLine_spec stride r t y row hpos hdiv).mpr
        exact hu _ (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨row, List.mem_filter.mpr ⟨hm, decide_eq_true hpos⟩, rfl⟩))

/-- Twice the integer point count in one residue class. The sum depends on the number
of boundary lines, with no scan of the varying abscissa interval. -/
def residueRegionDoubleCount (stride r : ℤ) (rows : List AffineInequality)
    (xBounds yBounds : ℤ × ℤ) : ℤ :=
  let lower := residueLowerLines stride r yBounds.1 rows
  let upper := residueUpperLines stride r yBounds.2 rows
  ∑ i, ∑ j, affineEnvelopePairCount lower.get upper.get i j
    (residueFlatRows stride r rows) (residueIndexBounds stride r xBounds)

theorem residueRegionDoubleCount_eq (stride r : ℤ) (rows : List AffineInequality)
    (xBounds yBounds : ℤ × ℤ) (hd : ∀ row ∈ rows, row.2.1 ∣ stride ∨ row.2.1 = 0) :
    residueRegionDoubleCount stride r rows xBounds yBounds =
      2 * (∑ t ∈ Finset.Icc (residueIndexBounds stride r xBounds).1
        (residueIndexBounds stride r xBounds).2,
        (((Finset.Icc yBounds.1 yBounds.2).filter
          (fun y => ∀ row ∈ rows, affineInequalityHolds row (r + stride * t) y)).card : ℤ)) := by
  classical
  dsimp only [residueRegionDoubleCount]
  rw [sum_affineEnvelopePairCount_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  let lower := residueLowerLines stride r yBounds.1 rows
  let upper := residueUpperLines stride r yBounds.2 rows
  let l := fun i => affineLineEval (lower.get i) t
  let u := fun j => affineLineEval (upper.get j) t
  let i := Classical.choose (existsUnique_firstAffineMaximum l)
  let j := Classical.choose (existsUnique_firstAffineMaximum (fun j => -u j))
  have hl : ∀ a, l a ≤ l i := (Classical.choose_spec (existsUnique_firstAffineMaximum l)).1.1
  have hu : ∀ a, u j ≤ u a := fun a => neg_le_neg_iff.mp
    ((Classical.choose_spec (existsUnique_firstAffineMaximum (fun j => -u j))).1.1 a)
  let flat := ∀ row ∈ residueFlatRows stride r rows, affineInequalityHolds row 0 t
  have hfilter : (Finset.Icc yBounds.1 yBounds.2).filter
      (fun y => ∀ row ∈ rows, affineInequalityHolds row (r + stride * t) y) =
      if flat then Finset.Icc (l i) (u j) else ∅ := by
    ext y
    rw [Finset.mem_filter, Finset.mem_Icc, and_assoc,
      affineRegion_onResidue stride r t y rows yBounds hd]
    change ((∀ a ∈ lower, affineLineEval a t ≤ y) ∧
      (∀ a ∈ upper, y ≤ affineLineEval a t) ∧ flat) ↔ _
    have hll : (∀ a ∈ lower, affineLineEval a t ≤ y) ↔ l i ≤ y := by
      refine ⟨fun h => h _ (List.get_mem lower i), fun h a ha => ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ha
      exact (hl k).trans h
    have huu : (∀ a ∈ upper, y ≤ affineLineEval a t) ↔ y ≤ u j := by
      refine ⟨fun h => h _ (List.get_mem upper j), fun h a ha => ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ha
      exact h.trans (hu k)
    rw [hll, huu]
    by_cases hf : flat <;> simp only [hf, Finset.mem_Icc, ↓reduceIte, Finset.notMem_empty] <;> tauto
  change (if flat then ((u j - l i + 1).toNat : ℤ) else 0) = _
  rw [hfilter]
  by_cases hf : flat <;> simp only [hf, ↓reduceIte, Int.card_Icc, Finset.card_empty, Nat.cast_zero]
  exact congrArg (fun z : ℤ => (z.toNat : ℤ)) (by omega)

/-- Twice the integer point count in a rectangle intersected with affine half-planes.
The stride and the number of rows fix the number of cases in the compact sum. -/
def affineRegionDoubleCount (stride : ℤ) (rows : List AffineInequality)
    (xBounds yBounds : ℤ × ℤ) : ℤ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) stride, residueRegionDoubleCount stride r rows xBounds yBounds

theorem affineRegionDoubleCount_eq (stride : ℤ) (hs : 0 < stride) (rows : List AffineInequality)
    (xBounds yBounds : ℤ × ℤ) (hd : ∀ row ∈ rows, row.2.1 ∣ stride ∨ row.2.1 = 0) :
    affineRegionDoubleCount stride rows xBounds yBounds =
      2 * (((Finset.Icc xBounds.1 xBounds.2).product (Finset.Icc yBounds.1 yBounds.2) |>.filter
        (fun p => ∀ r ∈ rows, affineInequalityHolds r p.1 p.2)).card : ℤ) := by
  classical
  change _ = 2 * (((Finset.Icc (xBounds.1, yBounds.1).1 (xBounds.2, yBounds.2).1).product
    (Finset.Icc (xBounds.1, yBounds.1).2 (xBounds.2, yBounds.2).2) |>.filter
      (fun p => ∀ r ∈ rows, affineInequalityHolds r p.1 p.2)).card : ℤ)
  rw [card_affineRectangle, Nat.cast_sum, sum_residueIndexBounds stride hs xBounds]
  unfold affineRegionDoubleCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [residueRegionDoubleCount_eq stride r rows xBounds yBounds hd]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [card_affineSlice]

end PCP.BGHSV05
