import Grassmann.Pseudorandom.FourCorrelation.AdaptedProjection
import Grassmann.Pseudorandom.FourCorrelation.FreshBlocks

/-!
# Fresh-block vanishing

This file combines the adapted base/fresh row construction from the proof of TR18-006
Lemma 5.1 with the analytic vanishing theorem for a fresh block, for the zoom-level tables
`theorem213ZoomLevelTable`. It also transports the original omitted matrix into the split
normal form, and proves Lemma 5.1 for these tables: the four-wise correlation vanishes as
soon as one of the four rowspaces is not contained in the span of the other three (one
theorem per row, and the combined form
`FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_eq_zero_of_exists_not_le`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Grassmann.FullRowRankMap Boolean

universe u

/--
Fresh-block case of TR18-006 Lemma 5.1 in adapted base/fresh coordinates: the
correlation vanishes when the fresh zoom-level table `theorem213ZoomLevelTable` is in the
fourth product position.
-/
theorem FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_fourth_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    (basePart : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V →
      HVertex (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) V)
    (f₁ f₂ f₃ : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
          fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
        let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
          fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
        f₁ b * f₂ b * f₃ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
              (Fin.append (basePart b) w))) =
      0 := by
  exact FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_eq_zero
    (ht := FourCorrelation.AdaptedBasis.fullFreshRank_pos_of_not_le A s hnot)
    (T := FourCorrelation.AdaptedBasis.baseFreshRows A s)
    (hT := FourCorrelation.AdaptedBasis.baseFreshRows_linearIndependent A s)
    (hBasis := hBasis)
    (idx := idx)
    (hidx := FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s)
    (basePart := basePart) f₁ f₂ f₃

/--
Fresh-block case of TR18-006 Lemma 5.1 in adapted base/fresh coordinates, with the omitted
fresh coordinates shifted by a base-dependent term.
-/
theorem FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_fourth_freshShift_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    (basePart : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V →
      HVertex (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) V)
    (freshShift : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V →
      HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V)
    (f₁ f₂ f₃ : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
          fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
        let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
          fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
        f₁ b * f₂ b * f₃ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
              (Fin.append (basePart b) (fun j => w j + freshShift b j)))) =
      0 := by
  exact
    FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_freshShift_eq_zero
      (ht := FourCorrelation.AdaptedBasis.fullFreshRank_pos_of_not_le A s hnot)
      (T := FourCorrelation.AdaptedBasis.baseFreshRows A s)
      (hT := FourCorrelation.AdaptedBasis.baseFreshRows_linearIndependent A s)
      (hBasis := hBasis)
      (idx := idx)
      (hidx := FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s)
      (basePart := basePart)
      (freshShift := freshShift) f₁ f₂ f₃

/--
Fresh-block case of TR18-006 Lemma 5.1, stated for the split-domain normal form of the
omitted factor.
-/
theorem FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_fourth_omittedSplit_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    (f₁ f₂ f₃ : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
          fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
        let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
          fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
        f₁ b * f₂ b * f₃ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
              (Fin.append (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s b)
                (fun j => w j + FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s b j)))) =
      0 := by
  exact
    FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_fourth_freshShift_eq_zero_of_not_le
      hBasis idx A s hnot
      (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s)
      (FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s) f₁ f₂ f₃

/--
The zoom-level table for the original omitted matrix agrees with the table
for the `Fin i`-reindexed split omitted normal form, by rowspace invariance.
-/
theorem FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_omitted_eq_splitFin
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (x : HVertex (Fin l) V) :
    theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
            (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) =
      theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          ((((FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s).comp
            ((FourCorrelation.AdaptedBasis.omittedFactorMap A s).comp
              (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s))) :
              FullRowRankMap (Fin idx.1) (Fin l)) :
            (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) := by
  exact theorem213ZoomLevelTable_tupleLinearMapAction_of_rowSpace_eq hBasis idx
    (A s)
    ((FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s).comp
      ((FourCorrelation.AdaptedBasis.omittedFactorMap A s).comp
        (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s)))
    (by rw [FourCorrelation.AdaptedProjection.rowSpace_baseFresh_omittedFactorMap_splitFin]) x

/--
Reindexing a split tuple by the omitted-domain equivalence is the same as the
rank cast of `Fin.append`.
-/
theorem FourCorrelation.FreshVanishing.sumElim_omittedDomainSplitIndexEquiv_eq_finTupleCast_append
    {i l : ℕ} {V : Type*}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (a : HVertex (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) V)
    (b : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V) (j : Fin i) :
    Sum.elim a b (FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s j) =
      finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
        (Fin.append a b) j := by
  have he := FourCorrelation.AdaptedProjection.finSumFinEquiv_omittedDomainSplitIndexEquiv A s j
  cases hcase : FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s j with
  | inl a0 =>
      rw [hcase] at he
      rw [finTupleCast]
      change a a0 = Fin.append a b
        (Fin.cast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s) j)
      rw [← he]
      simp [finSumFinEquiv_apply_left]
  | inr b0 =>
      rw [hcase] at he
      rw [finTupleCast]
      change b b0 = Fin.append a b
        (Fin.cast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s) j)
      rw [← he]
      simp [finSumFinEquiv_apply_right]

/--
Tuple-action normal form for the `Fin i`-reindexed omitted split.  This is the
form used after rowspace invariance transports the original omitted matrix to
the square split-domain basis.
-/
theorem FourCorrelation.FreshVanishing.tupleLinearMapAction_omittedSplitFin_eq_finTupleCast_base_freshShift
    {i l : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (y : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s) V) :
    tupleLinearMapAction
      (((FourCorrelation.AdaptedBasis.omittedFactorMap A s :
        (Fin i → F2) →ₗ[F2]
          (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2)).comp
        (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s :
          (Fin i → F2) →ₗ[F2] (Fin i → F2)))) y =
      finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
        (Fin.append (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s (fun b => y (Sum.inl b)))
          (fun j => y (Sum.inr j) +
            FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s (fun b => y (Sum.inl b)) j)) := by
  ext j
  rw [tupleLinearMapAction]
  have hcoeff :
      ((FourCorrelation.AdaptedBasis.omittedFactorMap A s :
        (Fin i → F2) →ₗ[F2]
          (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2)).comp
        (FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s :
          (Fin i → F2) →ₗ[F2] (Fin i → F2))) (Pi.single j (1 : F2)) =
      ((FourCorrelation.AdaptedBasis.omittedFactorMap A s :
        (Fin i → F2) →ₗ[F2]
          (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2)).comp
        (FourCorrelation.AdaptedProjection.omittedDomainSplitMap A s :
          (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s) ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s →
            F2) →ₗ[F2] (Fin i → F2)))
          (Pi.single (FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s j) (1 : F2)) := by
    rw [LinearMap.comp_apply]
    rw [LinearMap.comp_apply]
    rw [FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap_apply_single]
  rw [hcoeff]
  have hsplit :=
    congrFun (FourCorrelation.AdaptedProjection.tupleLinearMapAction_omittedSplit_eq_base_freshShift A s y)
      (FourCorrelation.AdaptedProjection.omittedDomainSplitIndexEquiv A s j)
  rw [tupleLinearMapAction] at hsplit
  rw [hsplit]
  rw [FourCorrelation.FreshVanishing.sumElim_omittedDomainSplitIndexEquiv_eq_finTupleCast_append]

/--
The original omitted table equals the adapted kernel/fresh split table.  This
transports the paper's omitted matrix to the normal form used by the
fresh-block zero theorem.
-/
theorem FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_omitted_eq_omittedSplit
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (x : HVertex (Fin l) V) :
    theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
            (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) =
      theorem213ZoomLevelTable F idx
        (let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
          fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
        let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
          fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
        finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
          (Fin.append (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s b)
            (fun j => w j + FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s b j))) := by
  rw [FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_omitted_eq_splitFin hBasis]
  change theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        (((FourCorrelation.AdaptedBasis.baseFreshFullRowRankMap A s :
          FullRowRankMap (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s)
            (Fin l)) :
          (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2) →ₗ[F2]
            (Fin l → F2)).comp
          (((FourCorrelation.AdaptedBasis.omittedFactorMap A s :
            FullRowRankMap (Fin idx.1)
              (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s)) :
            (Fin idx.1 → F2) →ₗ[F2]
              (FourCorrelation.AdaptedBasis.BaseIndex A s ⊕ FourCorrelation.AdaptedBasis.FreshIndex A s → F2)).comp
            ((FourCorrelation.AdaptedProjection.omittedDomainSplitFinMap A s :
              FullRowRankMap (Fin idx.1) (Fin idx.1)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2)))) x) = _
  rw [← tupleLinearMapAction_comp]
  rw [FourCorrelation.FreshVanishing.tupleLinearMapAction_omittedSplitFin_eq_finTupleCast_base_freshShift]
  rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_baseFreshFullRowRankMap]

/--
TR18-006 Lemma 5.1, fourth-row case, for the zoom-level tables `theorem213ZoomLevelTable`.
If the fourth rowspace is not contained in the span of the other
three, the four-wise table correlation is zero.
-/
theorem FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_fourth_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ¬ (A (3 : Fin 4)).rowSpace ≤ otherThreeRowSpaceSpan A (3 : Fin 4)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 := by
  let s : Fin 4 := 3
  have h0 : (0 : Fin 4) ≠ s := by decide
  have h1 : (1 : Fin 4) ≠ s := by decide
  have h2 : (2 : Fin 4) ≠ s := by decide
  let f0 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (0 : Fin 4) h0 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  let f1 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (1 : Fin 4) h1 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  let f2 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (2 : Fin 4) h2 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  have hzero :=
    FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_fourth_omittedSplit_eq_zero_of_not_le
      hBasis idx A s hnot f0 f1 f2
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
        Probability.avg (fun x : HVertex (Fin l) V =>
          let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
            fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
          let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
            fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
          f0 b * f1 b * f2 b *
            theorem213ZoomLevelTable F idx
              (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
                (Fin.append (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s b)
                  (fun j => w j + FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s b j)))) := by
          apply Probability.avg_eq_of_const
          intro x
          dsimp [f0, f1, f2, s]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (3 : Fin 4) (0 : Fin 4) h0 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (3 : Fin 4) (1 : Fin 4) h1 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (3 : Fin 4) (2 : Fin 4) h2 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_omitted_eq_omittedSplit hBasis idx A
            (3 : Fin 4) x]
    _ = 0 := hzero

/--
TR18-006 Lemma 5.1, first-row case, for the zoom-level tables `theorem213ZoomLevelTable`.
If the first rowspace is not contained in the span of the other
three, the four-wise table correlation is zero.
-/
theorem FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_first_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ¬ (A (0 : Fin 4)).rowSpace ≤ otherThreeRowSpaceSpan A (0 : Fin 4)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 := by
  let s : Fin 4 := 0
  have h1 : (1 : Fin 4) ≠ s := by decide
  have h2 : (2 : Fin 4) ≠ s := by decide
  have h3 : (3 : Fin 4) ≠ s := by decide
  let f1 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (1 : Fin 4) h1 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  let f2 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (2 : Fin 4) h2 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  let f3 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (3 : Fin 4) h3 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  have hzero :=
    FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_fourth_omittedSplit_eq_zero_of_not_le
      hBasis idx A s hnot f1 f2 f3
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
        Probability.avg (fun x : HVertex (Fin l) V =>
          let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
            fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
          let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
            fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
          f1 b * f2 b * f3 b *
            theorem213ZoomLevelTable F idx
              (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
                (Fin.append (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s b)
                  (fun j => w j + FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s b j)))) := by
          apply Probability.avg_eq_of_const
          intro x
          dsimp [f1, f2, f3, s]
          rw [FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_omitted_eq_omittedSplit hBasis idx A
            (0 : Fin 4) x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (0 : Fin 4) (1 : Fin 4) h1 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (0 : Fin 4) (2 : Fin 4) h2 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (0 : Fin 4) (3 : Fin 4) h3 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          ring
    _ = 0 := hzero

/--
TR18-006 Lemma 5.1, second-row case, for the zoom-level tables `theorem213ZoomLevelTable`.
If the second rowspace is not contained in the span of the other
three, the four-wise table correlation is zero.
-/
theorem FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_second_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ¬ (A (1 : Fin 4)).rowSpace ≤ otherThreeRowSpaceSpan A (1 : Fin 4)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 := by
  let s : Fin 4 := 1
  have h0 : (0 : Fin 4) ≠ s := by decide
  have h2 : (2 : Fin 4) ≠ s := by decide
  have h3 : (3 : Fin 4) ≠ s := by decide
  let f0 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (0 : Fin 4) h0 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  let f2 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (2 : Fin 4) h2 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  let f3 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (3 : Fin 4) h3 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  have hzero :=
    FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_fourth_omittedSplit_eq_zero_of_not_le
      hBasis idx A s hnot f0 f2 f3
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
        Probability.avg (fun x : HVertex (Fin l) V =>
          let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
            fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
          let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
            fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
          f0 b * f2 b * f3 b *
            theorem213ZoomLevelTable F idx
              (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
                (Fin.append (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s b)
                  (fun j => w j + FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s b j)))) := by
          apply Probability.avg_eq_of_const
          intro x
          dsimp [f0, f2, f3, s]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (1 : Fin 4) (0 : Fin 4) h0 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_omitted_eq_omittedSplit hBasis idx A
            (1 : Fin 4) x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (1 : Fin 4) (2 : Fin 4) h2 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (1 : Fin 4) (3 : Fin 4) h3 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          ring
    _ = 0 := hzero

/--
TR18-006 Lemma 5.1, third-row case, for the zoom-level tables `theorem213ZoomLevelTable`.
If the third rowspace is not contained in the span of the other
three, the four-wise table correlation is zero.
-/
theorem FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_third_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ¬ (A (2 : Fin 4)).rowSpace ≤ otherThreeRowSpaceSpan A (2 : Fin 4)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 := by
  let s : Fin 4 := 2
  have h0 : (0 : Fin 4) ≠ s := by decide
  have h1 : (1 : Fin 4) ≠ s := by decide
  have h3 : (3 : Fin 4) ≠ s := by decide
  let f0 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (0 : Fin 4) h0 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  let f1 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (1 : Fin 4) h1 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  let f3 : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ := fun b =>
    theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        ((FourCorrelation.AdaptedBasis.nonOmittedFactorMap A s (3 : Fin 4) h3 :
          FullRowRankMap (Fin idx.1) (FourCorrelation.AdaptedBasis.BaseIndex A s)) :
          (Fin idx.1 → F2) →ₗ[F2] (FourCorrelation.AdaptedBasis.BaseIndex A s → F2)) b)
  have hzero :=
    FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_fourth_omittedSplit_eq_zero_of_not_le
      hBasis idx A s hnot f0 f1 f3
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
        Probability.avg (fun x : HVertex (Fin l) V =>
          let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
            fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
          let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
            fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
          f0 b * f1 b * f3 b *
            theorem213ZoomLevelTable F idx
              (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
                (Fin.append (FourCorrelation.AdaptedProjection.omittedSplitKernelBasePart A s b)
                  (fun j => w j + FourCorrelation.AdaptedProjection.omittedSplitFreshShift A s b j)))) := by
          apply Probability.avg_eq_of_const
          intro x
          dsimp [f0, f1, f3, s]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (2 : Fin 4) (0 : Fin 4) h0 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (2 : Fin 4) (1 : Fin 4) h1 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          rw [FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_omitted_eq_omittedSplit hBasis idx A
            (2 : Fin 4) x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_nonOmitted_eq_base A
            (2 : Fin 4) (3 : Fin 4) h3 x]
          rw [FourCorrelation.AdaptedBasis.tupleLinearMapAction_otherThreeBaseRowMap_eq_baseFreshBase]
          ring
    _ = 0 := hzero

/--
TR18-006 Lemma 5.1 for the zoom-level tables `theorem213ZoomLevelTable`, all four rows
at once. If some rowspace is not contained in the span of the other three, the four-wise
table correlation (in the fixed order `0, 1, 2, 3`) is zero.
-/
theorem FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_eq_zero_of_exists_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ∃ s : Fin 4, ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 := by
  rcases hnot with ⟨s, hs⟩
  fin_cases s
  · exact FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_first_eq_zero_of_not_le hBasis idx A hs
  · exact FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_second_eq_zero_of_not_le hBasis idx A hs
  · exact FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_third_eq_zero_of_not_le hBasis idx A hs
  · exact FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_fourth_eq_zero_of_not_le hBasis idx A hs

/--
Fresh-block case of TR18-006 Lemma 5.1 in adapted base/fresh coordinates: the
correlation vanishes when the fresh zoom-level table `theorem213ZoomLevelTable` is in the
first product position.
-/
theorem FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_first_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    (basePart : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V →
      HVertex (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) V)
    (f₂ f₃ f₄ : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
          fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
        let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
          fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
        theorem213ZoomLevelTable F idx
            (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
              (Fin.append (basePart b) w)) *
          f₂ b * f₃ b * f₄ b) =
      0 := by
  exact
    FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_first_eq_zero
      (ht := FourCorrelation.AdaptedBasis.fullFreshRank_pos_of_not_le A s hnot)
      (T := FourCorrelation.AdaptedBasis.baseFreshRows A s)
      (hT := FourCorrelation.AdaptedBasis.baseFreshRows_linearIndependent A s)
      (hBasis := hBasis)
      (idx := idx)
      (hidx := FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s)
      (basePart := basePart) f₂ f₃ f₄

/--
Fresh-block case of TR18-006 Lemma 5.1 in adapted base/fresh coordinates: the
correlation vanishes when the fresh zoom-level table `theorem213ZoomLevelTable` is in the
second product position.
-/
theorem FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_second_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    (basePart : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V →
      HVertex (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) V)
    (f₁ f₃ f₄ : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
          fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
        let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
          fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
        f₁ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
              (Fin.append (basePart b) w)) *
          f₃ b * f₄ b) =
      0 := by
  exact
    FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_second_eq_zero
      (ht := FourCorrelation.AdaptedBasis.fullFreshRank_pos_of_not_le A s hnot)
      (T := FourCorrelation.AdaptedBasis.baseFreshRows A s)
      (hT := FourCorrelation.AdaptedBasis.baseFreshRows_linearIndependent A s)
      (hBasis := hBasis)
      (idx := idx)
      (hidx := FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s)
      (basePart := basePart) f₁ f₃ f₄

/--
Fresh-block case of TR18-006 Lemma 5.1 in adapted base/fresh coordinates: the
correlation vanishes when the fresh zoom-level table `theorem213ZoomLevelTable` is in the
third product position.
-/
theorem FourCorrelation.FreshVanishing.adapted_baseFresh_theorem213ZoomLevelTable_third_eq_zero_of_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    (basePart : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V →
      HVertex (Fin (FourCorrelation.AdaptedBasis.OmittedKernelRank A s)) V)
    (f₁ f₂ f₄ : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        let b : HVertex (FourCorrelation.AdaptedBasis.BaseIndex A s) V :=
          fun i => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inl i))
        let w : HVertex (FourCorrelation.AdaptedBasis.FreshIndex A s) V :=
          fun j => frequencyCombination x (FourCorrelation.AdaptedBasis.baseFreshRows A s (Sum.inr j))
        f₁ b * f₂ b *
          theorem213ZoomLevelTable F idx
            (finTupleCast (FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s).symm
              (Fin.append (basePart b) w)) *
          f₄ b) =
      0 := by
  exact
    FourCorrelation.FreshBlocks.four_correlation_linearIndependent_baseProjection_theorem213ZoomLevelTable_third_eq_zero
      (ht := FourCorrelation.AdaptedBasis.fullFreshRank_pos_of_not_le A s hnot)
      (T := FourCorrelation.AdaptedBasis.baseFreshRows A s)
      (hT := FourCorrelation.AdaptedBasis.baseFreshRows_linearIndependent A s)
      (hBasis := hBasis)
      (idx := idx)
      (hidx := FourCorrelation.AdaptedBasis.omittedRank_eq_kernelRank_add_fullFreshRank A s)
      (basePart := basePart) f₁ f₂ f₄

end Grassmann.Pseudorandom
