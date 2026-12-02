import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.QuotientVertexObservation
import UniqueGames.ConstantRegime.CompressedQary.Canonical.Query
import UniqueGames.ConstantRegime.CompressedQary.Core.SmallQueryNoise

/-!
# Binary mixed-Grassmann sampled edge core

This file contains the common query/noise layer for sampled binary mixed-Grassmann edges.  The
base edge family is left abstract so concrete, auxiliary, and split component games can reuse the
same sampled-edge structure and weight normalization proof.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instNeZeroTwo_mixedGrassmannSubsampledEdge : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {r R : ℕ}

/-- Sampled edge over a proof-level base edge family. -/
structure ConsistencySubsampledEdge (Base : Type*) (r : ℕ) where
  base : Base
  srcRaw : SmallQuery 2 r
  noise : SmallQuery 2 r

namespace ConsistencySubsampledEdge

/-- Product representation of a sampled subedge. -/
def equivProd {Base : Type*} :
    ConsistencySubsampledEdge Base r ≃ (Base × SmallQuery 2 r) × SmallQuery 2 r where
  toFun e := ((e.base, e.srcRaw), e.noise)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv e := by
    cases e
    rfl
  right_inv p := by
    rcases p with ⟨⟨base, srcRaw⟩, noise⟩
    rfl

instance instFintype {Base : Type*} [Fintype Base] :
    Fintype (ConsistencySubsampledEdge Base r) := by
  classical
  exact Fintype.ofEquiv _ (equivProd (Base := Base) (r := r)).symm

/-- Target raw query after local noise. -/
def tgtRaw {Base : Type*} (e : ConsistencySubsampledEdge Base r) : SmallQuery 2 r :=
  e.srcRaw + e.noise

/-- Source canonical query. -/
def srcQuery {Base : Type*} (e : ConsistencySubsampledEdge Base r) :
    SmallQuery.CanonQuery 2 r :=
  SmallQuery.canonQuery e.srcRaw

/-- Target canonical query. -/
def tgtQuery {Base : Type*} (e : ConsistencySubsampledEdge Base r) :
    SmallQuery.CanonQuery 2 r :=
  SmallQuery.canonQuery e.tgtRaw

/-- Output shift converting folded raw-query equality into a constraint on canonical labels. -/
def outputShift {Base : Type*} (e : ConsistencySubsampledEdge Base r) :
    LongCodeValue 2 :=
  SmallQuery.queryShift e.srcRaw - SmallQuery.queryShift e.tgtRaw

end ConsistencySubsampledEdge

/-- Sampled subedge weight from a base distribution and the common query/noise layer. -/
def consistencySubsampledWeight {Base : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : Base → NNReal)
    (e : ConsistencySubsampledEdge Base r) : NNReal :=
  baseWeight e.base * uniformObservationWeight e.srcRaw * SmallQuery.noiseWeight ιA hρ e.noise

@[simp]
theorem consistencySubsampledWeight_coe {Base : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : Base → NNReal)
    (e : ConsistencySubsampledEdge Base r) :
    (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ) =
      (baseWeight e.base : ℝ) * (uniformObservationWeight e.srcRaw : ℝ) *
        (SmallQuery.noiseWeight ιA hρ e.noise : ℝ) := by
  simp [consistencySubsampledWeight]

theorem consistencySubsampledWeight_sum_eq_baseWeight_sum {Base : Type*}
    [Fintype Base]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : Base → NNReal) :
    (∑ e : ConsistencySubsampledEdge Base r,
        (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ)) =
      ∑ e : Base, (baseWeight e : ℝ) := by
  classical
  have hraw :
      (∑ x : SmallQuery 2 r, (uniformObservationWeight x : ℝ)) = 1 :=
    uniformObservationWeight_sum_eq_one
  have hnoise :
      (∑ η : SmallQuery 2 r, (SmallQuery.noiseWeight ιA hρ η : ℝ)) = 1 :=
    SmallQuery.sum_noiseWeight_eq_one (q := 2) (r := r) (R := R) ιA hρ
  have hsum_equiv :
      (∑ e : ConsistencySubsampledEdge Base r,
          (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ)) =
        ∑ p : (Base × SmallQuery 2 r) × SmallQuery 2 r,
          (baseWeight p.1.1 : ℝ) * (uniformObservationWeight p.1.2 : ℝ) *
            (SmallQuery.noiseWeight ιA hρ p.2 : ℝ) := by
    exact Fintype.sum_equiv
      (ConsistencySubsampledEdge.equivProd (Base := Base) (r := r))
      (fun e : ConsistencySubsampledEdge Base r =>
        (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ))
      (fun p : (Base × SmallQuery 2 r) × SmallQuery 2 r =>
        (baseWeight p.1.1 : ℝ) * (uniformObservationWeight p.1.2 : ℝ) *
          (SmallQuery.noiseWeight ιA hρ p.2 : ℝ))
      (by
        intro e
        cases e
        rfl)
  rw [hsum_equiv, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro base _hbase
  calc
    ∑ srcRaw : SmallQuery 2 r, ∑ noise : SmallQuery 2 r,
        (baseWeight base : ℝ) * (uniformObservationWeight srcRaw : ℝ) *
          (SmallQuery.noiseWeight ιA hρ noise : ℝ)
      =
        ∑ srcRaw : SmallQuery 2 r,
          (baseWeight base : ℝ) * (uniformObservationWeight srcRaw : ℝ) := by
          apply Finset.sum_congr rfl
          intro srcRaw _hsrc
          rw [← Finset.mul_sum, hnoise]
          ring
    _ = (baseWeight base : ℝ) := by
          rw [← Finset.mul_sum, hraw]
          ring

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
