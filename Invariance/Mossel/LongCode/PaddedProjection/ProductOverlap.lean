import Invariance.Mossel.LongCode.PaddedProjection.FiniteBasis
import Invariance.Mossel.MIST.ProductOverlap

/-!
# Product-overlap interface for padded projection blocks

The long-code projection sampler is a dependent product over right fibers, while the
Majority is Stablest theorem (MIST, Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation
of functions*) is formalized for the right-associated tensor-prefix source `mistPaperPairSource`.
This file proves the exact reindexing between those two finite product encodings, writes the
common-padded projection fiber source as a source sequence of that form
(`projectionFiberCommonPaddedPXY`), and applies a no-common-influence MIST bound to the
projection inner product (`exists_projectionInnerLR_bound_of_commonPaddedNoCommonUpperBound`).
-/

namespace Invariance.Mossel

open UniqueGames
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- Tensor-prefix pair-source weights factor over the finite prefix coordinates. -/
theorem pairTensorPrefixMass_weight_eq_finprod
    (pxy : ℕ → FiniteProbabilityMass (X × Y))
    {n : ℕ}
    (z : NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :
    (pairTensorPrefixMass pxy n).weight z =
      ∏ i : Fin (n + 1),
        (pxy i).weight
          ((nonemptyTensorPowerFinEquiv X n z.1 i),
            (nonemptyTensorPowerFinEquiv Y n z.2 i)) := by
  revert pxy z
  induction n with
  | zero =>
      intro pxy z
      rw [Fin.prod_univ_one]
      rfl
  | succ n ih =>
      intro pxy z
      let pxyTail : ℕ → FiniteProbabilityMass (X × Y) := fun t : ℕ => pxy (t + 1)
      rcases z with ⟨⟨x0, xtail⟩, ⟨y0, ytail⟩⟩
      rw [Fin.prod_univ_succ]
      change
        (pairTensorMass (pxy 0) (pairTensorPrefixMass pxyTail n)).weight
            ((x0, xtail), (y0, ytail))
          =
        (pxy 0).weight (x0, y0) *
          ∏ i : Fin (n + 1),
            (pxyTail i).weight
              ((nonemptyTensorPowerFinEquiv X n xtail i),
                (nonemptyTensorPowerFinEquiv Y n ytail i))
      rw [pairTensorMass_weight]
      rw [ih pxyTail (xtail, ytail)]

/--
The dependent `Fin` product pair law is exactly the tensor-prefix pair source,
transported through the standard right-associated tensor-prefix equivalence.
-/
theorem pairTensorPiMass_const_weight_eq_reindex_pairTensorPrefixMass
    (pxy : ℕ → FiniteProbabilityMass (X × Y))
    {n : ℕ}
    (z : ((i : Fin (n + 1)) → X) × ((i : Fin (n + 1)) → Y)) :
    (pairTensorPiMass n (fun _ : Fin (n + 1) => X)
        (fun _ : Fin (n + 1) => Y) (fun i : Fin (n + 1) => pxy i)).weight z =
      (reindexEquiv
        ((nonemptyTensorPowerFinEquiv X n).prodCongr
          (nonemptyTensorPowerFinEquiv Y n))
        (pairTensorPrefixMass pxy n)).weight z := by
  rw [pairTensorPiMass_weight_eq_finprod]
  unfold reindexEquiv
  rw [pairTensorPrefixMass_weight_eq_finprod pxy]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  simp

/--
Average form of `pairTensorPiMass_const_weight_eq_reindex_pairTensorPrefixMass`. This is the
expectation identity that turns dependent projection-fiber products into averages over the
tensor-prefix source of the MIST theorem.
-/
theorem pairTensorPiMass_const_avg_eq_pairTensorPrefixMass
    (pxy : ℕ → FiniteProbabilityMass (X × Y))
    {n : ℕ}
    (H : (((i : Fin (n + 1)) → X) × ((i : Fin (n + 1)) → Y)) → ℝ) :
    (pairTensorPiMass n (fun _ : Fin (n + 1) => X)
        (fun _ : Fin (n + 1) => Y) (fun i : Fin (n + 1) => pxy i)).avg H =
      (pairTensorPrefixMass pxy n).avg
        (fun z : NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n =>
          H ((nonemptyTensorPowerFinEquiv X n z.1),
            (nonemptyTensorPowerFinEquiv Y n z.2))) := by
  let e :=
    (nonemptyTensorPowerFinEquiv X n).prodCongr
      (nonemptyTensorPowerFinEquiv Y n)
  calc
    (pairTensorPiMass n (fun _ : Fin (n + 1) => X)
        (fun _ : Fin (n + 1) => Y) (fun i : Fin (n + 1) => pxy i)).avg H
        =
      (reindexEquiv e (pairTensorPrefixMass pxy n)).avg H := by
        unfold Probability.FiniteProbabilityMass.avg
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [pairTensorPiMass_const_weight_eq_reindex_pairTensorPrefixMass pxy z]
    _ =
      (pairTensorPrefixMass pxy n).avg
        (fun z : NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n =>
          H ((nonemptyTensorPowerFinEquiv X n z.1),
            (nonemptyTensorPowerFinEquiv Y n z.2))) := by
        trans (pairTensorPrefixMass pxy n).avg
          (fun z : NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n =>
            H (Prod.map (nonemptyTensorPowerFinEquiv X n)
              (nonemptyTensorPowerFinEquiv Y n) z))
        · simpa [e] using
            reindexEquiv_avg e (pairTensorPrefixMass pxy n) H
        · rfl

end FiniteProbabilityMass

namespace ProjectionPaddedProductOverlap

/--
The fiber sizes `|π⁻¹(i)|` of the first `N + 1` projection right coordinates. Values outside the
prefix are set to `0`; `mistPaperPairSource` only reads the prefix.
-/
def projectionFiberSizeSeq {RL N : ℕ} (π : Fin RL → Fin (N + 1)) : ℕ → ℕ :=
  fun i : ℕ =>
    if hi : i < N + 1 then
      Fintype.card (ProjectionFiber π ⟨i, hi⟩)
    else 0

theorem projectionFiberSizeSeq_apply_fin
    {RL N : ℕ} (π : Fin RL → Fin (N + 1)) (j : Fin (N + 1)) :
    projectionFiberSizeSeq π j =
      Fintype.card (ProjectionFiber π j) := by
  unfold projectionFiberSizeSeq
  rw [dite_eq_left j.isLt]

theorem projectionFiberSizeSeq_le
    {RL N D : ℕ} (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    ∀ i : ℕ, projectionFiberSizeSeq π i ≤ D := by
  intro i
  unfold projectionFiberSizeSeq
  by_cases hi : i < N + 1
  · rw [dite_eq_left hi]
    exact hmult ⟨i, hi⟩
  · rw [dite_eq_right hi]
    exact Nat.zero_le D

/--
The one-coordinate source sequence of the common-padded projection fiber product: coordinate `i`
is the joint law `projectionBlockCommonSquarePadJointMass` of a projection block of size
`|π⁻¹(i)|`, padded to the common size `D`.
-/
def projectionFiberCommonPaddedPXY
    (q RL N D : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    ℕ → FiniteProbabilityMass
      (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D ×
        FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) :=
  fun i : ℕ =>
    FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
      q (projectionFiberSizeSeq π i) D ρ hρ
      (projectionFiberSizeSeq_le π hmult i)

theorem projectionFiberCommonPaddedPXY_apply_fin
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (j : Fin (N + 1)) :
    projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult j =
      FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
        q (Fintype.card (ProjectionFiber π j)) D ρ hρ (hmult j) := by
  simp [projectionFiberCommonPaddedPXY, projectionFiberSizeSeq_apply_fin]

/-- Complete left basis sequence for the common-padded projection fiber source. -/
def projectionFiberCommonPaddedLeftBasisSeq
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (CompleteFiniteOrthonormalEnsemble.paperLeftMarginalSeq
          (projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult) i)
        (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D) :=
  CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadLeftBasisSeq
    (q := q) (D := D) hρ0 hρ1
    (projectionFiberSizeSeq π)
    (projectionFiberSizeSeq_le π hmult)

/-- Complete right basis sequence for the common-padded projection fiber source. -/
def projectionFiberCommonPaddedRightBasisSeq
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq
          (projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult) i)
        (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D) :=
  CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadRightBasisSeq
    (q := q) (D := D) hρ0 hρ1
    (projectionFiberSizeSeq π)
    (projectionFiberSizeSeq_le π hmult)

/--
The common-padded dependent projection product is the tensor-prefix source
`mistPaperPairSource`, after the standard tensor-prefix/`Fin` reindexing.
-/
theorem projectionFiberCommonPaddedProductJointMass_avg_eq_mistPaperPairSource
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (H :
      (((j : Fin (N + 1)) → FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) ×
        ((j : Fin (N + 1)) → FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D)) →
        ℝ) :
    (FiniteProbabilityMass.projectionFiberCommonPaddedProductJointMass
        q RL N D ρ hρ π hmult).avg H =
      (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
        (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N).avg
        (fun z =>
          H ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N z.1),
            (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) N z.2))) := by
  unfold FiniteProbabilityMass.projectionFiberCommonPaddedProductJointMass
    CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
  simpa [projectionFiberCommonPaddedPXY_apply_fin] using
    FiniteProbabilityMass.pairTensorPiMass_const_avg_eq_pairTensorPrefixMass
      (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) H

/-- Left marginal averages are unchanged by native fiber-product regrouping. -/
theorem projectionFiberNativeProductJointMass_leftAvg_eq_projectionLRLeftAvg
    {q RL N : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1)) (f : LongCodeRealFunc q RL) :
    (FiniteProbabilityMass.projectionFiberNativeProductJointMass
        q RL N ρ hρ π).leftAvg
        (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb))
      =
    (FiniteProbabilityMass.projectionLRJointMass
        q RL (N + 1) ρ hρ π).leftAvg f := by
  calc
    (FiniteProbabilityMass.projectionFiberNativeProductJointMass
        q RL N ρ hρ π).leftAvg
        (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb))
        =
      (FiniteProbabilityMass.projectionFiberProductJointMass
        q RL (N + 1) ρ hρ π).leftAvg
        (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb)) := by
        unfold Probability.FiniteProbabilityMass.leftAvg
          Probability.FiniteProbabilityMass.avg
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rcases z with ⟨xb, y⟩
        rw [FiniteProbabilityMass.projectionFiberNativeProductJointMass_weight_eq_projectionFiberProduct
          (q := q) (RL := RL) (N := N) hρ π xb y]
    _ =
      (FiniteProbabilityMass.projectionLRJointMass
        q RL (N + 1) ρ hρ π).leftAvg f := by
        exact
          FiniteProbabilityMass.projectionFiberProductJointMass_leftAvg_eq_projectionLRLeftAvg
            (q := q) (RL := RL) (RR := N + 1) hρ π f

/-- Right marginal averages are unchanged by native fiber-product regrouping. -/
theorem projectionFiberNativeProductJointMass_rightAvg_eq_projectionLRRightAvg
    {q RL N : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1)) (g : LongCodeRealFunc q (N + 1)) :
    (FiniteProbabilityMass.projectionFiberNativeProductJointMass
        q RL N ρ hρ π).rightAvg g
      =
    (FiniteProbabilityMass.projectionLRJointMass
        q RL (N + 1) ρ hρ π).rightAvg g := by
  calc
    (FiniteProbabilityMass.projectionFiberNativeProductJointMass
        q RL N ρ hρ π).rightAvg g
        =
      (FiniteProbabilityMass.projectionFiberProductJointMass
        q RL (N + 1) ρ hρ π).rightAvg g := by
        unfold Probability.FiniteProbabilityMass.rightAvg
          Probability.FiniteProbabilityMass.avg
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rcases z with ⟨xb, y⟩
        rw [FiniteProbabilityMass.projectionFiberNativeProductJointMass_weight_eq_projectionFiberProduct
          (q := q) (RL := RL) (N := N) hρ π xb y]
    _ =
      (FiniteProbabilityMass.projectionLRJointMass
        q RL (N + 1) ρ hρ π).rightAvg g := by
        exact
          FiniteProbabilityMass.projectionFiberProductJointMass_rightAvg_eq_projectionLRRightAvg
            (q := q) (RL := RL) (RR := N + 1) hρ π g

/--
The lift of a left long-code observable on `RL` coordinates to the common-padded tensor prefix:
it ignores the padding and regroups the coordinates by projection fiber.
-/
def projectionFiberCommonPaddedLeftLift
    {q RL N D : ℕ} [NeZero q]
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (f : LongCodeRealFunc q RL) :
    FiniteProbabilityMass.NonemptyTensorPowerType
      (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N → ℝ :=
  fun x =>
    f ((projectionFiberPointEquiv (q := q) π).symm
      (FiniteProbabilityMass.projectionFiberCommonPaddedProductLeftCore π hmult
        (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
          (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N x)))

/--
The lift of a right long-code observable on `N + 1` coordinates to the common-padded tensor
prefix: it ignores the padding.
-/
def projectionFiberCommonPaddedRightLift
    {q N D : ℕ} [NeZero q]
    (g : LongCodeRealFunc q (N + 1)) :
    FiniteProbabilityMass.NonemptyTensorPowerType
      (FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) N → ℝ :=
  fun y =>
    g (FiniteProbabilityMass.projectionFiberCommonPaddedProductRightCore
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
        (FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) N y))

/--
Expectation form of the product-level pushforward theorem: the projection inner product equals
the corresponding average of the lifted observables over the tensor-prefix source of the MIST
theorem.
-/
theorem longCodeProjectionInnerLR_eq_mistPaperPairSource_commonPadded
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q (N + 1)) :
    longCodeProjectionInnerLR (q := q) (RL := RL) (RR := N + 1) ρ π f g =
      FiniteProbabilityMass.pairAvg
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
          (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N)
        (projectionFiberCommonPaddedLeftLift π hmult f)
        (projectionFiberCommonPaddedRightLift (D := D) g) := by
  let Fdep :
      ((j : Fin (N + 1)) → FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) →
        ℝ :=
    fun xhat =>
      f ((projectionFiberPointEquiv (q := q) π).symm
        (FiniteProbabilityMass.projectionFiberCommonPaddedProductLeftCore π hmult xhat))
  let Gdep :
      ((j : Fin (N + 1)) → FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) →
        ℝ :=
    fun yhat => g (FiniteProbabilityMass.projectionFiberCommonPaddedProductRightCore yhat)
  have hpush :=
    projectionFiberCommonPaddedProductJointMass_avg_eq_mistPaperPairSource
      (q := q) (RL := RL) (N := N) (D := D) hρ π hmult
      (fun z =>
        Fdep z.1 * Gdep z.2)
  calc
    longCodeProjectionInnerLR (q := q) (RL := RL) (RR := N + 1) ρ π f g
        =
      (FiniteProbabilityMass.projectionFiberCommonPaddedProductJointMass
          q RL N D ρ hρ π hmult).pairProductAvg Fdep Gdep := by
        exact
          FiniteProbabilityMass.longCodeProjectionInnerLR_eq_projectionFiberCommonPaddedProductPairAvg
            (q := q) (RL := RL) (N := N) (D := D) hρ π hmult f g
    _ =
      (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
        (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N).avg
        (fun z =>
          Fdep (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) N z.1) *
          Gdep (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) N z.2)) := by
        simpa [Probability.FiniteProbabilityMass.pairProductAvg] using hpush
    _ =
      FiniteProbabilityMass.pairAvg
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
          (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N)
        (projectionFiberCommonPaddedLeftLift π hmult f)
        (projectionFiberCommonPaddedRightLift (D := D) g) := by
        rfl

/--
The left mean of a lifted common-padded observable is the left marginal mean under the
projection sampler.
-/
theorem projectionFiberCommonPaddedLeftLift_marginal_avg_eq_projectionLR
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (f : LongCodeRealFunc q RL) :
    (FiniteProbabilityMass.marginalLeft
      (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
        (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N)).avg
        (projectionFiberCommonPaddedLeftLift π hmult f)
      =
    (FiniteProbabilityMass.marginalLeft
      (FiniteProbabilityMass.projectionLRJointMass
        q RL (N + 1) ρ hρ π)).avg f := by
  let source :=
    CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
      (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N
  let Fdep :
      ((j : Fin (N + 1)) → FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) →
        ℝ :=
    fun xhat =>
      f ((projectionFiberPointEquiv (q := q) π).symm
        (FiniteProbabilityMass.projectionFiberCommonPaddedProductLeftCore π hmult xhat))
  have hpush :=
    projectionFiberCommonPaddedProductJointMass_avg_eq_mistPaperPairSource
      (q := q) (RL := RL) (N := N) (D := D) hρ π hmult
      (fun z => Fdep z.1)
  calc
    (FiniteProbabilityMass.marginalLeft source).avg
        (projectionFiberCommonPaddedLeftLift π hmult f)
        =
      source.avg
        (fun z =>
          projectionFiberCommonPaddedLeftLift π hmult f z.1) := by
        exact FiniteProbabilityMass.marginalLeft_avg source
          (projectionFiberCommonPaddedLeftLift π hmult f)
    _ =
      (FiniteProbabilityMass.projectionFiberCommonPaddedProductJointMass
        q RL N D ρ hρ π hmult).avg
        (fun z => Fdep z.1) := by
        simpa [source, Fdep, projectionFiberCommonPaddedLeftLift] using hpush.symm
    _ =
      (FiniteProbabilityMass.projectionFiberNativeProductJointMass
        q RL N ρ hρ π).avg
        (fun z => f ((projectionFiberPointEquiv (q := q) π).symm z.1)) := by
        exact
          FiniteProbabilityMass.projectionFiberCommonPaddedProductJointMass_avg_core_eq_nativeProduct
            (q := q) (RL := RL) (N := N) (D := D) hρ π hmult
            (fun z => f ((projectionFiberPointEquiv (q := q) π).symm z.1))
    _ =
      (FiniteProbabilityMass.projectionFiberNativeProductJointMass
        q RL N ρ hρ π).leftAvg
        (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb)) := by
        rfl
    _ =
      (FiniteProbabilityMass.projectionLRJointMass
        q RL (N + 1) ρ hρ π).leftAvg f := by
        exact projectionFiberNativeProductJointMass_leftAvg_eq_projectionLRLeftAvg
          (q := q) (RL := RL) (N := N) hρ π f
    _ =
      (FiniteProbabilityMass.marginalLeft
        (FiniteProbabilityMass.projectionLRJointMass
          q RL (N + 1) ρ hρ π)).avg f := by
        exact (FiniteProbabilityMass.marginalLeft_avg
          (FiniteProbabilityMass.projectionLRJointMass
            q RL (N + 1) ρ hρ π) f).symm

/--
The right mean of a lifted common-padded observable is the right marginal mean under the
projection sampler.
-/
theorem projectionFiberCommonPaddedRightLift_marginal_avg_eq_projectionLR
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (g : LongCodeRealFunc q (N + 1)) :
    (FiniteProbabilityMass.marginalRight
      (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
        (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N)).avg
        (projectionFiberCommonPaddedRightLift (D := D) g)
      =
    (FiniteProbabilityMass.marginalRight
      (FiniteProbabilityMass.projectionLRJointMass
        q RL (N + 1) ρ hρ π)).avg g := by
  let source :=
    CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
      (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N
  let Gdep :
      ((j : Fin (N + 1)) → FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) →
        ℝ :=
    fun yhat => g (FiniteProbabilityMass.projectionFiberCommonPaddedProductRightCore yhat)
  have hpush :=
    projectionFiberCommonPaddedProductJointMass_avg_eq_mistPaperPairSource
      (q := q) (RL := RL) (N := N) (D := D) hρ π hmult
      (fun z => Gdep z.2)
  calc
    (FiniteProbabilityMass.marginalRight source).avg
        (projectionFiberCommonPaddedRightLift (D := D) g)
        =
      source.avg
        (fun z =>
          projectionFiberCommonPaddedRightLift (D := D) g z.2) := by
        exact FiniteProbabilityMass.marginalRight_avg source
          (projectionFiberCommonPaddedRightLift (D := D) g)
    _ =
      (FiniteProbabilityMass.projectionFiberCommonPaddedProductJointMass
        q RL N D ρ hρ π hmult).avg
        (fun z => Gdep z.2) := by
        simpa [source, Gdep, projectionFiberCommonPaddedRightLift] using hpush.symm
    _ =
      (FiniteProbabilityMass.projectionFiberNativeProductJointMass
        q RL N ρ hρ π).avg
        (fun z => g z.2) := by
        exact
          FiniteProbabilityMass.projectionFiberCommonPaddedProductJointMass_avg_core_eq_nativeProduct
            (q := q) (RL := RL) (N := N) (D := D) hρ π hmult
            (fun z => g z.2)
    _ =
      (FiniteProbabilityMass.projectionFiberNativeProductJointMass
        q RL N ρ hρ π).rightAvg g := by
        rfl
    _ =
      (FiniteProbabilityMass.projectionLRJointMass
        q RL (N + 1) ρ hρ π).rightAvg g := by
        exact projectionFiberNativeProductJointMass_rightAvg_eq_projectionLRRightAvg
          (q := q) (RL := RL) (N := N) hρ π g
    _ =
      (FiniteProbabilityMass.marginalRight
        (FiniteProbabilityMass.projectionLRJointMass
          q RL (N + 1) ρ hρ π)).avg g := by
        exact (FiniteProbabilityMass.marginalRight_avg
          (FiniteProbabilityMass.projectionLRJointMass
            q RL (N + 1) ρ hρ π) g).symm

/--
Left block-influence profile (`mistPaperLeftBlockInfluence`) of a lifted common-padded projection
observable.
-/
def projectionFiberCommonPaddedLeftBlockInfluence
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (Lblock : ℕ) (f : LongCodeRealFunc q RL) (j : Fin (N + 1)) : ℝ :=
  CompleteFiniteOrthonormalEnsemble.mistPaperLeftBlockInfluence
    (projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult)
    (projectionFiberCommonPaddedLeftBasisSeq hρ0 hρ1 π hmult)
    N Lblock
    (projectionFiberCommonPaddedLeftLift π hmult f)
    j

/--
Right block-influence profile (`mistPaperRightBlockInfluence`) of a lifted common-padded
projection observable.
-/
def projectionFiberCommonPaddedRightBlockInfluence
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (Lblock : ℕ) (g : LongCodeRealFunc q (N + 1)) (j : Fin (N + 1)) : ℝ :=
  CompleteFiniteOrthonormalEnsemble.mistPaperRightBlockInfluence
    (projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult)
    (projectionFiberCommonPaddedRightBasisSeq hρ0 hρ1 π hmult)
    N Lblock
    (projectionFiberCommonPaddedRightLift (D := D) g)
    j

/--
If for every left coordinate `i` the smaller of the low-degree influences of `f` at `i` and of `g`
at `π i` is at most `individualThresholdForBlockNoCommonTwoConstants CLeft CRight D Θ`, then the
lifted common-padded block profiles satisfy `MistPaperBlockNoCommon` at threshold `Θ`. The block
influences are assumed to be controlled by the individual ones with constants `CLeft`, `CRight`.
-/
theorem mistPaperBlockNoCommon_of_projectionIndividualNoCommon_twoConstants
    {q RL N D Lcoord Lblock : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1),
      (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    (hmult_card : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q (N + 1))
    {CLeft CRight Θ : ℝ}
    (hCLeft_pos : 0 < CLeft) (hCRight_pos : 0 < CRight)
    (hD_pos : 0 < D) (hΘ_pos : 0 < Θ)
    (hA :
      ProjectionBlockInfluence.LeftBlockInfluenceControlled q Lcoord π f
        (projectionFiberCommonPaddedLeftBlockInfluence
          hρ0 hρ1 π hmult_card Lblock f)
        CLeft)
    (hB : ∀ j : Fin (N + 1),
      projectionFiberCommonPaddedRightBlockInfluence
          hρ0 hρ1 π hmult_card Lblock g j
        ≤ CRight *
          ProjectionBlockInfluence.rightInfluence q Lcoord g j)
    (hnoCommon :
      ∀ i : Fin RL,
        min
          (longCodeLowDegreeInfluence (q := q) (R := RL) Lcoord f i)
          (longCodeLowDegreeInfluence (q := q) (R := N + 1) Lcoord g (π i))
          ≤ ProjectionBlockInfluence.individualThresholdForBlockNoCommonTwoConstants
              CLeft CRight D Θ) :
    CompleteFiniteOrthonormalEnsemble.MistPaperBlockNoCommon
      (projectionFiberCommonPaddedPXY
        q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult_card)
      (projectionFiberCommonPaddedLeftBasisSeq hρ0 hρ1 π hmult_card)
      (projectionFiberCommonPaddedRightBasisSeq hρ0 hρ1 π hmult_card)
      N Lblock
      (projectionFiberCommonPaddedLeftLift π hmult_card f)
      (projectionFiberCommonPaddedRightLift (D := D) g)
      Θ := by
  have hblock :
      ProjectionBlockInfluence.BlockNoCommon
        (projectionFiberCommonPaddedLeftBlockInfluence
          hρ0 hρ1 π hmult_card Lblock f)
        (projectionFiberCommonPaddedRightBlockInfluence
          hρ0 hρ1 π hmult_card Lblock g)
        Θ :=
    ProjectionBlockInfluence.individualNoCommon_implies_projectionBlockNoCommon_with_twoConstant_threshold
      (q := q) (RL := RL) (RR := N + 1) (D := D) (L := Lcoord)
      (π := π) (f := f) (g := g)
      (A := projectionFiberCommonPaddedLeftBlockInfluence
        hρ0 hρ1 π hmult_card Lblock f)
      (B := projectionFiberCommonPaddedRightBlockInfluence
        hρ0 hρ1 π hmult_card Lblock g)
      (CLeft := CLeft) (CRight := CRight) (Θ := Θ)
      hCLeft_pos hCRight_pos hD_pos hΘ_pos hmult hA hB hnoCommon
  simpa [CompleteFiniteOrthonormalEnsemble.MistPaperBlockNoCommon,
    ProjectionBlockInfluence.BlockNoCommon,
    projectionFiberCommonPaddedLeftBlockInfluence,
    projectionFiberCommonPaddedRightBlockInfluence] using hblock

/--
A no-common-influence upper bound `MistPaperNoCommonUpperBound` for the common-padded projection
source bounds the projection inner product: for every `ε > 0` there are `L` and `Θ > 0` such that
`[0,1]`-valued `f, g` whose lifts satisfy `MistPaperBlockNoCommon` at threshold `Θ` have inner
product at most `stabThrMax₂ r (E f) (E g) + ε`, with means under the projection sampler.
-/
theorem exists_projectionInnerLR_bound_of_commonPaddedNoCommonUpperBound
    {q RL N D : ℕ} [NeZero q] {ρ r ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (H :
      CompleteFiniteOrthonormalEnsemble.MistPaperNoCommonUpperBound
        (projectionFiberCommonPaddedPXY
          q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult)
        (projectionFiberCommonPaddedLeftBasisSeq hρ0 hρ1 π hmult)
        (projectionFiberCommonPaddedRightBasisSeq hρ0 hρ1 π hmult)
        r)
    (hε : 0 < ε) :
    ∃ L : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q (N + 1)),
        (∀ x : LongCodePoint q RL, 0 ≤ f x) →
        (∀ x : LongCodePoint q RL, f x ≤ 1) →
        (∀ y : LongCodePoint q (N + 1), 0 ≤ g y) →
        (∀ y : LongCodePoint q (N + 1), g y ≤ 1) →
        CompleteFiniteOrthonormalEnsemble.MistPaperBlockNoCommon
          (projectionFiberCommonPaddedPXY
            q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult)
          (projectionFiberCommonPaddedLeftBasisSeq hρ0 hρ1 π hmult)
          (projectionFiberCommonPaddedRightBasisSeq hρ0 hρ1 π hmult)
          N L
          (projectionFiberCommonPaddedLeftLift π hmult f)
          (projectionFiberCommonPaddedRightLift (D := D) g)
          Θ →
        longCodeProjectionInnerLR
            (q := q) (RL := RL) (RR := N + 1) ρ π f g
          ≤
        stabThrMax₂ r
          ((FiniteProbabilityMass.marginalLeft
            (FiniteProbabilityMass.projectionLRJointMass
              q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg f)
          ((FiniteProbabilityMass.marginalRight
            (FiniteProbabilityMass.projectionLRJointMass
              q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg g) + ε := by
  rcases H.bound hε with ⟨L, Θ, hΘ_pos, hbound⟩
  refine ⟨L, Θ, hΘ_pos, ?_⟩
  intro f g hf0 hf1 hg0 hg1 hnoCommon
  let hρ : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨hρ0, le_of_lt hρ1⟩
  have hfg :
      CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight
        (projectionFiberCommonPaddedLeftLift π hmult f)
        (projectionFiberCommonPaddedRightLift (D := D) g) := by
    constructor
    · intro x
      exact ⟨hf0 _, hf1 _⟩
    · intro y
      exact ⟨hg0 _, hg1 _⟩
  have hpaper :=
    hbound N
      (projectionFiberCommonPaddedLeftLift π hmult f)
      (projectionFiberCommonPaddedRightLift (D := D) g)
      hfg hnoCommon
  calc
    longCodeProjectionInnerLR
        (q := q) (RL := RL) (RR := N + 1) ρ π f g
        =
      FiniteProbabilityMass.pairAvg
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
          (projectionFiberCommonPaddedPXY q RL N D ρ hρ π hmult) N)
        (projectionFiberCommonPaddedLeftLift π hmult f)
        (projectionFiberCommonPaddedRightLift (D := D) g) := by
        exact longCodeProjectionInnerLR_eq_mistPaperPairSource_commonPadded
          (q := q) (RL := RL) (N := N) (D := D) hρ π hmult f g
    _ ≤
      stabThrMax₂ r
        ((FiniteProbabilityMass.marginalLeft
          (FiniteProbabilityMass.projectionLRJointMass
            q RL (N + 1) ρ hρ π)).avg f)
        ((FiniteProbabilityMass.marginalRight
          (FiniteProbabilityMass.projectionLRJointMass
            q RL (N + 1) ρ hρ π)).avg g) + ε := by
        simpa [hρ] using
          hpaper.trans_eq
            (by
              rw [projectionFiberCommonPaddedLeftLift_marginal_avg_eq_projectionLR
                (q := q) (RL := RL) (N := N) (D := D) hρ π hmult f]
              rw [projectionFiberCommonPaddedRightLift_marginal_avg_eq_projectionLR
                (q := q) (RL := RL) (N := N) (D := D) hρ π hmult g])

end ProjectionPaddedProductOverlap

end

end Invariance.Mossel
