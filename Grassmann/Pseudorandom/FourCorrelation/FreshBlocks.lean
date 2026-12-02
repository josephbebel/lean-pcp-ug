import Grassmann.Pseudorandom.ThreeWise.FreshRowVanish
import Grassmann.Pseudorandom.Expansion.Theorem213

/-!
# Vanishing of four-correlations with a fresh block

In Lemma 5.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), when one rowspace is not contained in the span of the other three, an
adapted basis of linearly independent rows gives one zoom-level factor a nonempty block of fresh
coordinates, and the four-correlation vanishes. This file specializes the mean-zero statement of
Lemma 3.14 to the zoom-level table `theorem213ZoomLevelTable` used in the proof of Theorem 2.15:
the table has zero average over a nonempty fresh block, so every four-fold product in which the
other three factors depend only on the base coordinates has zero average. Variants allow the
fresh factor in any of the four positions, a fresh factor that reads only a function of the base
coordinates, and fresh coordinates translated by a function of the base coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

/-- The zoom-level table of Theorem 2.15 is basis-invariant. -/
theorem theorem213ZoomLevelTable_basisInvariant
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) :
    BasisInvariant (theorem213ZoomLevelTable F idx) := by
  dsimp [theorem213ZoomLevelTable]
  exact zoomLevel_basisInvariant
    (recastTupleFunction_basisInvariant
      (Nat.add_sub_of_le (Nat.lt_succ_iff.mp idx.2)) hBasis)

/--
The zoom-level table of Theorem 2.15, evaluated through a full-row-rank map, depends only on the
rowspace of that map.
-/
theorem theorem213ZoomLevelTable_tupleLinearMapAction_of_rowSpace_eq
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A B : FullRowRankMap (Fin idx.1) (Fin l)) (hrow : A.rowSpace = B.rowSpace)
    (x : HVertex (Fin l) V) :
    theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          (A : (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) =
      theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          (B : (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) := by
  exact FullRowRankMap.basisInvariant_tupleLinearMapAction_of_rowSpace_eq
    (theorem213ZoomLevelTable_basisInvariant hBasis idx) A B hrow x

/--
Lemma 3.14 with an explicit rank-coordinate cast.

If a positive zoom level of rank `i` is viewed as a split `s + t`, then fixing
the first `s` coordinates and averaging over the fresh positive `t` coordinates
gives zero.
-/
theorem avg_zoomLevel_finTupleCast_append_eq_zero_of_pos
    {i s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (h : i = s + t) (a : HVertex (Fin s) V) (ht : 0 < t) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      zoomLevel i n F (finTupleCast h.symm (Fin.append a y))) = 0 := by
  subst i
  simp
  exact avg_zoomLevel_append_eq_zero_of_pos hF a ht

/--
Lemma 5.1, fresh-block mean zero for the table of Theorem 2.15: if `idx = s + t` with `0 < t`,
then for each fixed `a` on the first `s` coordinates the table `f_{=idx}` has zero average over
the last `t` coordinates.
-/
theorem FourCorrelation.FreshBlocks.theorem213ZoomLevelTable_append_fresh_avg_eq_zero
    {l s t : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (a : HVertex (Fin s) V) (ht : 0 < t) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append a y))) = 0 := by
  dsimp [theorem213ZoomLevelTable]
  exact avg_zoomLevel_finTupleCast_append_eq_zero_of_pos
    (recastTupleFunction_basisInvariant
      (Nat.add_sub_of_le (Nat.lt_succ_iff.mp idx.2)) hBasis)
    hidx a ht

/--
Lemma 5.1 for the zoom-level table of Theorem 2.15, after the change to an adapted basis of
linearly independent rows `T : Fin s ⊕ Fin t → ι → F2` with `0 < t`: if the first three factors
depend only on the base coordinates `b`, the average of their product with the table at
`(b, w)` is zero.

The table has zero conditional average over the fresh coordinates `w`, by Lemma 3.14.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_rows_theorem213ZoomLevelTable_eq_zero
    {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Fin s ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (f₁ f₂ f₃ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * f₃ b *
          theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w))) =
      0 := by
  exact four_correlation_linearIndependent_rows_eq_zero
    (Base := Fin s) (Fresh := Fin t) (T := T) hT f₁ f₂ f₃
    (fun w b => theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w)))
    (fun b =>
      FourCorrelation.FreshBlocks.theorem213ZoomLevelTable_append_fresh_avg_eq_zero
        hBasis idx hidx b ht)

/--
Lemma 5.1 vanishing with a larger base: the rows are indexed by `Base ⊕ Fin t`, the first three
factors depend on the base tuple `b`, and the fourth is the table at `(basePart b, w)`. The
average of the product is zero.

This is the form used when the base block spans the whole span of the three non-omitted
rowspaces, while the omitted factor reads only a projection of the base tuple together with its
fresh block.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_eq_zero
    {Base : Type u} {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype Base] [DecidableEq Base] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Base ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (basePart : HVertex Base V → HVertex (Fin s) V)
    (f₁ f₂ f₃ : HVertex Base V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * f₃ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast hidx.symm (Fin.append (basePart b) w))) =
      0 := by
  exact four_correlation_linearIndependent_rows_eq_zero
    (Base := Base) (Fresh := Fin t) (T := T) hT f₁ f₂ f₃
    (fun w b =>
      theorem213ZoomLevelTable F idx
        (finTupleCast hidx.symm (Fin.append (basePart b) w)))
    (fun b =>
      FourCorrelation.FreshBlocks.theorem213ZoomLevelTable_append_fresh_avg_eq_zero
        hBasis idx hidx (basePart b) ht)

/--
The vanishing of `four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_eq_zero`
with the fresh coordinates translated by a function of the base tuple: the fourth factor is the
table at `(basePart b, w + freshShift b)`. Translation does not change the average over `w`.

This is the form used when a section of the omitted factor produces the fresh coordinates as
`w + shift(b)`.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_freshShift_eq_zero
    {Base : Type u} {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype Base] [DecidableEq Base] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Base ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (basePart : HVertex Base V → HVertex (Fin s) V)
    (freshShift : HVertex Base V → HVertex (Fin t) V)
    (f₁ f₂ f₃ : HVertex Base V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * f₃ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast hidx.symm (Fin.append (basePart b)
              (fun j => w j + freshShift b j)))) =
      0 := by
  exact four_correlation_linearIndependent_rows_eq_zero
    (Base := Base) (Fresh := Fin t) (T := T) hT f₁ f₂ f₃
    (fun w b =>
      theorem213ZoomLevelTable F idx
        (finTupleCast hidx.symm (Fin.append (basePart b)
          (fun j => w j + freshShift b j))))
    (fun b => by
      have hzero := FourCorrelation.FreshBlocks.theorem213ZoomLevelTable_append_fresh_avg_eq_zero
        hBasis idx hidx (basePart b) ht
      calc
        Probability.avg (fun w : HVertex (Fin t) V =>
            theorem213ZoomLevelTable F idx
              (finTupleCast hidx.symm (Fin.append (basePart b)
                (fun j => w j + freshShift b j)))) =
            Probability.avg (fun w : HVertex (Fin t) V =>
              theorem213ZoomLevelTable F idx
                (finTupleCast hidx.symm (Fin.append (basePart b) w))) := by
              exact avg_comp_equiv (Equiv.addRight (freshShift b))
                (fun w : HVertex (Fin t) V =>
                  theorem213ZoomLevelTable F idx
                    (finTupleCast hidx.symm (Fin.append (basePart b) w)))
        _ = 0 := hzero)

/--
Base-projection Lemma 5.1 fresh-block zero with the fresh factor in the first
product position.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_first_eq_zero
    {Base : Type u} {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype Base] [DecidableEq Base] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Base ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (basePart : HVertex Base V → HVertex (Fin s) V)
    (f₂ f₃ f₄ : HVertex Base V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        theorem213ZoomLevelTable F idx
            (finTupleCast hidx.symm (Fin.append (basePart b) w)) *
          f₂ b * f₃ b * f₄ b) =
      0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        theorem213ZoomLevelTable F idx
            (finTupleCast hidx.symm (Fin.append (basePart b) w)) *
          f₂ b * f₃ b * f₄ b)
        = Probability.avg (fun x : HVertex ι V =>
            let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
            let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
            f₂ b * f₃ b * f₄ b *
              theorem213ZoomLevelTable F idx
                (finTupleCast hidx.symm (Fin.append (basePart b) w))) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = 0 :=
          FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_eq_zero
            ht T hT hBasis idx hidx basePart f₂ f₃ f₄

/--
Base-projection Lemma 5.1 fresh-block zero with the fresh factor in the second
product position.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_second_eq_zero
    {Base : Type u} {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype Base] [DecidableEq Base] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Base ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (basePart : HVertex Base V → HVertex (Fin s) V)
    (f₁ f₃ f₄ : HVertex Base V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast hidx.symm (Fin.append (basePart b) w)) *
          f₃ b * f₄ b) =
      0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast hidx.symm (Fin.append (basePart b) w)) *
          f₃ b * f₄ b)
        = Probability.avg (fun x : HVertex ι V =>
            let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
            let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
            f₁ b * f₃ b * f₄ b *
              theorem213ZoomLevelTable F idx
                (finTupleCast hidx.symm (Fin.append (basePart b) w))) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = 0 :=
          FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_eq_zero
            ht T hT hBasis idx hidx basePart f₁ f₃ f₄

/--
Base-projection Lemma 5.1 fresh-block zero with the fresh factor in the third
product position.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_third_eq_zero
    {Base : Type u} {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype Base] [DecidableEq Base] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Base ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (basePart : HVertex Base V → HVertex (Fin s) V)
    (f₁ f₂ f₄ : HVertex Base V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast hidx.symm (Fin.append (basePart b) w)) *
          f₄ b) =
      0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast hidx.symm (Fin.append (basePart b) w)) *
          f₄ b)
        = Probability.avg (fun x : HVertex ι V =>
            let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
            let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
            f₁ b * f₂ b * f₄ b *
              theorem213ZoomLevelTable F idx
                (finTupleCast hidx.symm (Fin.append (basePart b) w))) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = 0 :=
          FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_eq_zero
            ht T hT hBasis idx hidx basePart f₁ f₂ f₄

/--
Symmetric Lemma 5.1 fresh-block zero statement with the fresh
`theorem213ZoomLevelTable` factor in the first product position.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_rows_theorem213ZoomLevelTable_first_eq_zero
    {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Fin s ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (f₂ f₃ f₄ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w)) *
          f₂ b * f₃ b * f₄ b) =
      0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w)) *
          f₂ b * f₃ b * f₄ b)
        = Probability.avg (fun x : HVertex ι V =>
            let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
            let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
            f₂ b * f₃ b * f₄ b *
              theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w))) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = 0 :=
          FourCorrelation.FreshBlocks.four_correlation_linearIndependent_rows_theorem213ZoomLevelTable_eq_zero
            ht T hT hBasis idx hidx f₂ f₃ f₄

/--
Symmetric Lemma 5.1 fresh-block zero statement with the fresh
`theorem213ZoomLevelTable` factor in the second product position.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_rows_theorem213ZoomLevelTable_second_eq_zero
    {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Fin s ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (f₁ f₃ f₄ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b *
          theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w)) *
          f₃ b * f₄ b) =
      0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b *
          theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w)) *
          f₃ b * f₄ b)
        = Probability.avg (fun x : HVertex ι V =>
            let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
            let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
            f₁ b * f₃ b * f₄ b *
              theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w))) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = 0 :=
          FourCorrelation.FreshBlocks.four_correlation_linearIndependent_rows_theorem213ZoomLevelTable_eq_zero
            ht T hT hBasis idx hidx f₁ f₃ f₄

/--
Symmetric Lemma 5.1 fresh-block zero statement with the fresh
`theorem213ZoomLevelTable` factor in the third product position.
-/
theorem FourCorrelation.FreshBlocks.four_correlation_linearIndependent_rows_theorem213ZoomLevelTable_third_eq_zero
    {s t l : ℕ} {ι : Type v} {V : Type w}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Fin s ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (hidx : idx.1 = s + t)
    (f₁ f₂ f₄ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b *
          theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w)) *
          f₄ b) =
      0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b *
          theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w)) *
          f₄ b)
        = Probability.avg (fun x : HVertex ι V =>
            let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
            let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
            f₁ b * f₂ b * f₄ b *
              theorem213ZoomLevelTable F idx (finTupleCast hidx.symm (Fin.append b w))) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = 0 :=
          FourCorrelation.FreshBlocks.four_correlation_linearIndependent_rows_theorem213ZoomLevelTable_eq_zero
            ht T hT hBasis idx hidx f₁ f₂ f₄

end Grassmann.Pseudorandom
