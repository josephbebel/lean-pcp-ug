import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Partition.Finpartition
import ForMathlib.Order.FinpartitionTwoSets
import ForMathlib.MeasureTheory.FinpartitionMeasure
import Gaussian.Perimeter.L2
import Gaussian.Perimeter.L2Integral
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Basic.ENNReal.Operations

/-!
# Finite-dimensional total variation for vector measures

For an `ℝⁿ`-valued vector measure, `variationPre` takes the supremum of Euclidean
norm sums over finite measurable partitions:

`|v|(s) := sup_{finite measurable partitions of s} ∑ ‖v(sᵢ)‖`.

Finite and countable additivity yield the measure `totalVariation`. The module
also proves domination of vector values and unit-direction linear functionals,
and bounds total variation for measures represented by a density of bounded
Euclidean norm. These are the measure and norm estimates used in polar decomposition;
constructing a polar density is outside this module.
-/

namespace Gaussian

open scoped BigOperators NNReal ENNReal
open _root_.MeasureTheory

noncomputable section

variable {α : Type*} [MeasurableSpace α]
variable {n : ℕ}

namespace VectorVariation
open ForMathlib

lemma ofReal_sqrt_sum_sq_eq_ofReal_sSup_l2DualSet (v : Fin n → ℝ) :
    ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v i) ^ 2)) =
      ENNReal.ofReal (sSup (Gaussian.BV.l2DualSet (n := n) v)) := by
  -- Rewrite the square-root expression using ℓ2-duality.
  simp [Gaussian.BV.sqrt_sum_sq_eq_sSup_l2DualSet (n := n) (v := v)]

/-!
## Variation on measurable sets
-/

/-- A measurable finite partition of a set `s`. We use `Finpartition s` (as a lattice partition)
and additionally require all parts to be measurable. -/
structure MeasurableFinpartition (s : Set α) where
  P : Finpartition s
  measurable : ∀ t ∈ P.parts, MeasurableSet t

/-!
## Finite-dimensional ℓ2 norm lemmas

We use the expression `Real.sqrt (∑ i, (x i)^2)` as a (nonnegative) ℓ2 norm on `Fin n → ℝ`.
The key inequality needed for total-variation σ-additivity is the triangle inequality, proved
from finset Cauchy–Schwarz.
-/

lemma sqrt_sum_sq_add_le (x y : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i : Fin n, (x i) ^ 2) + Real.sqrt (∑ i : Fin n, (y i) ^ 2) := by
  classical
  set A : ℝ := ∑ i : Fin n, (x i) ^ 2
  set B : ℝ := ∑ i : Fin n, (y i) ^ 2
  set C : ℝ := ∑ i : Fin n, x i * y i
  have hA0 : 0 ≤ A := by
    dsimp [A]
    simpa using Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => sq_nonneg (x i))
  have hB0 : 0 ≤ B := by
    dsimp [B]
    simpa using Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => sq_nonneg (y i))
  have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0

  -- Cauchy–Schwarz: `C^2 ≤ A*B`.
  have hcs : C ^ 2 ≤ A * B := by
    simpa [A, B, C, Finset.sum_mul_sq_le_sq_mul_sq, pow_two] using
      (Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n))) (f := x) (g := y))

  -- Hence `C ≤ sqrt A * sqrt B`.
  have hC : C ≤ Real.sqrt A * Real.sqrt B := by
    have habs : |C| ≤ Real.sqrt (A * B) := by
      -- `C^2 ≤ A*B = (sqrt(A*B))^2`, then take abs.
      have hsq : C ^ 2 ≤ (Real.sqrt (A * B)) ^ 2 := by
        simpa [Real.sq_sqrt hAB0] using hcs
      exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have : C ≤ Real.sqrt (A * B) := (le_abs_self C).trans habs
    simpa using (this.trans_eq (Real.sqrt_mul hA0 B))

  -- Expand the LHS: `∑ (x+y)^2 = A + B + 2C`.
  have hsum :
      (∑ i : Fin n, (x i + y i) ^ 2) = A + B + 2 * C := by
    have hterm : ∀ i : Fin n, (x i + y i) ^ 2 = (x i) ^ 2 + (y i) ^ 2 + 2 * (x i * y i) := by
      intro i
      ring
    calc
      (∑ i : Fin n, (x i + y i) ^ 2)
          = ∑ i : Fin n, ((x i) ^ 2 + (y i) ^ 2 + 2 * (x i * y i)) := by
              simp [hterm]
      _ = (∑ i : Fin n, (x i) ^ 2) + (∑ i : Fin n, (y i) ^ 2) + 2 * (∑ i : Fin n, x i * y i) := by
              simp only [mul_comm, mul_assoc, add_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      _ = A + B + 2 * C := by
              simp [A, B, C]

  have hsq :
      (∑ i : Fin n, (x i + y i) ^ 2) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have hC' : 2 * C ≤ 2 * (Real.sqrt A * Real.sqrt B) := by
      nlinarith [hC]
    have hR :
        (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
      have : (Real.sqrt A + Real.sqrt B) ^ 2 =
          (Real.sqrt A) ^ 2 + (Real.sqrt B) ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) := by
        ring
      simpa [Real.sq_sqrt hA0, Real.sq_sqrt hB0, pow_two, two_mul, add_assoc, add_left_comm, add_comm,
        mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (∑ i : Fin n, (x i + y i) ^ 2) = A + B + 2 * C := hsum
      _ ≤ A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
            nlinarith [hC]
      _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by simp only [hR]

  have hy0 : 0 ≤ Real.sqrt A + Real.sqrt B :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have : Real.sqrt (∑ i : Fin n, (x i + y i) ^ 2) ≤ Real.sqrt A + Real.sqrt B := by
    exact (Real.sqrt_le_iff).2 ⟨hy0, hsq⟩
  simpa [A, B] using this

/-!
## Intersecting a finpartition with a measurable set

For the variation σ-additivity proof we need to turn a finpartition of `s ∪ t` into finpartitions
of `s` and of `t` by intersecting every part with `s`/`t` (discarding `∅`).
-/

theorem exists_measurableFinpartition_inter_left
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    {s t : Set α} (hs : MeasurableSet s)
    (Q : MeasurableFinpartition (α := α) (s := s ∪ t)) :
    ∃ Qs : MeasurableFinpartition (α := α) (s := s),
      Qs.P.parts.sum (fun u =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) =
        Q.P.parts.sum (fun u =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v (u ∩ s) i) ^ 2))) := by
  classical
  let f : Set α → Set α := fun u => u ∩ s
  let g : Set α → ENNReal :=
    fun u => ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))

  have hdisj_inter {u₁ u₂ : Set α} (hu₁ : u₁ ∈ Q.P.parts) (hu₂ : u₂ ∈ Q.P.parts) (hne : u₁ ≠ u₂) :
      Disjoint (f u₁) (f u₂) := by
    -- disjointness of parts is preserved under intersection
    exact (Q.P.disjoint hu₁ hu₂ hne).mono (by intro x hx; exact hx.1) (by intro x hx; exact hx.1)

  have hinj :
      Set.InjOn f {u | u ∈ Q.P.parts ∧ f u ≠ ∅} := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have hdisj : Disjoint (f u₁) (f u₂) :=
      hdisj_inter (u₁ := u₁) (u₂ := u₂) hu₁.1 hu₂.1 hne
    have : f u₁ = ∅ := by
      -- equal nonempty sets cannot be disjoint
      have : Disjoint (f u₁) (f u₁) := by simpa [heq] using hdisj
      exact disjoint_self.1 this
    exact hu₁.2 (this ▸ rfl)

  -- Replace the sum over all parts by the sum over those with nonempty intersection with `s`.
  have hsum_filter :
      Q.P.parts.sum (fun u => g (f u)) =
        (Q.P.parts.filter (fun u => f u ≠ ∅)).sum (fun u => g (f u)) := by
    classical
    have :
        (Q.P.parts.filter (fun u => f u ≠ ∅)).sum (fun u => g (f u)) =
          Q.P.parts.sum (fun u => if f u ≠ ∅ then g (f u) else 0) := by
      simp [Finset.sum_filter]
    have hpoint :
        ∀ u ∈ Q.P.parts, g (f u) = if f u ≠ ∅ then g (f u) else 0 := by
      intro u hu
      by_cases hne : f u ≠ ∅
      · simp [hne]
      · have hempty : f u = ∅ := by
          by_contra hne'
          exact hne hne'
        -- `v ∅ = 0` so the norm is `0`.
        have : g (f u) = 0 := by
          have : (∑ i : Fin n, (v (∅ : Set α) i) ^ 2) = 0 := by simp
          simp only [hempty, VectorMeasure.empty, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero, Real.sqrt_zero, ENNReal.ofReal_zero, g]
        simp only [this, hne, ↓reduceIte]
    calc
      Q.P.parts.sum (fun u => g (f u))
          = Q.P.parts.sum (fun u => if f u ≠ ∅ then g (f u) else 0) := by
                refine Finset.sum_congr rfl ?_
                intro u hu
                simpa using (hpoint u hu)
      _ = (Q.P.parts.filter (fun u => f u ≠ ∅)).sum (fun u => g (f u)) := by
                simp only [ne_eq, ite_not, this]

  -- Convert the filtered sum into a sum over the image `f '' parts`.
  have hsum_image :
      (Q.P.parts.filter (fun u => f u ≠ ∅)).sum (fun u => g (f u)) =
        ((Q.P.parts.filter (fun u => f u ≠ ∅)).image f).sum g := by
    refine (Finset.sum_image ?_).symm
    intro u₁ hu₁ u₂ hu₂ hEq
    have hu₁' : u₁ ∈ Q.P.parts ∧ f u₁ ≠ ∅ := by
      simpa [Finset.mem_filter] using hu₁
    have hu₂' : u₂ ∈ Q.P.parts ∧ f u₂ ≠ ∅ := by
      simpa [Finset.mem_filter] using hu₂
    exact hinj ⟨hu₁'.1, hu₁'.2⟩ ⟨hu₂'.1, hu₂'.2⟩ hEq

  -- The nonempty intersections cover s and are pairwise disjoint, so their image
  -- forms a measurable finpartition with the same norm sum.
  let partsS : Finset (Set α) := (Q.P.parts.filter (fun u => f u ≠ ∅)).image f

  have hbot_not_mem : (⊥ : Set α) ∉ partsS := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨u, hu, hEq⟩
    have hu' : f u ≠ ∅ := by
      have : u ∈ Q.P.parts ∧ f u ≠ ∅ := by simpa [partsS, Finset.mem_filter] using hu
      exact this.2
    -- But `f u = ⊥` means `f u = ∅`.
    exact hu' (by simpa [Set.bot_eq_empty] using hEq)

  have hsupIndep : partsS.SupIndep id := by
    -- If `f u₁ = f u₂` and both are nonempty, injectivity gives `u₁ = u₂`, so distinct images come
    -- from distinct original parts and are disjoint.
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    rcases Finset.mem_image.1 ha with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨u₂, hu₂, rfl⟩
    have hu₁' : u₁ ∈ Q.P.parts ∧ f u₁ ≠ ∅ := by
      simpa [partsS, Finset.mem_filter] using hu₁
    have hu₂' : u₂ ∈ Q.P.parts ∧ f u₂ ≠ ∅ := by
      simpa [partsS, Finset.mem_filter] using hu₂
    have hne : u₁ ≠ u₂ := by
      intro hEq
      apply hab
      subst hEq
      rfl
    exact hdisj_inter (u₁ := u₁) (u₂ := u₂) hu₁'.1 hu₂'.1 hne

  have hsup_parts : partsS.sup id = s := by
    ext x
    constructor
    · intro hx
      rcases (by
        simpa [Finset.sup_eq_iSup] using hx) with ⟨a, ha, hxa⟩
      -- Every `a` in `partsS` is of the form `u ∩ s`.
      rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
      exact hxa.2
    · intro hx
      -- Use that `Q` is a finpartition of `s ∪ t`: pick `u ∈ Q.parts` with `x ∈ u`.
      have hxU : x ∈ (s ∪ t) := Or.inl hx
      have hxSup : x ∈ Q.P.parts.sup id := by simpa [Q.P.sup_parts] using hxU
      rcases (by simpa [Finset.sup_eq_iSup] using hxSup) with ⟨u, hu, hxu⟩
      -- Then `x ∈ u ∩ s`, and `u ∩ s ≠ ∅`, so it contributes to `partsS`.
      have hne : f u ≠ ∅ := by
        intro hempty
        have : x ∉ f u := by simp only [hempty, Set.mem_empty_iff_false, not_false_eq_true]
        exact this ⟨hxu, hx⟩
      have hu_filter : u ∈ Q.P.parts.filter (fun u => f u ≠ ∅) := by
        exact Finset.mem_filter.2 ⟨hu, hne⟩
      have ha : f u ∈ partsS := by
        exact Finset.mem_image.2 ⟨u, hu_filter, rfl⟩
      have hxfu : x ∈ f u := ⟨hxu, hx⟩
      simpa [Finset.sup_eq_iSup] using ⟨f u, ha, hxfu⟩

  let P0 : Finpartition s :=
    Finpartition.ofErase (a := s) partsS hsupIndep hsup_parts

  have hmeasP0 : ∀ u ∈ P0.parts, MeasurableSet u := by
    intro a ha
    -- `a` is in `partsS.erase ⊥`, so comes from an original part `u` and hence is measurable.
    have ha' : a ∈ partsS := (Finset.erase_subset _ _) ha
    rcases Finset.mem_image.1 ha' with ⟨u, hu, rfl⟩
    have huQ : u ∈ Q.P.parts := by
      have : u ∈ Q.P.parts ∧ f u ≠ ∅ := by simpa [Finset.mem_filter, partsS] using hu
      exact this.1
    exact (Q.measurable u huQ).inter hs

  refine ⟨⟨P0, hmeasP0⟩, ?_⟩
  -- Relate the sums: `P0.parts = partsS.erase ⊥ = partsS` (since `⊥ ∉ partsS`),
  -- and the reductions `hsum_filter` and `hsum_image` show the desired equality.
  have hparts : P0.parts = partsS := by
    simp only [ne_eq, Finpartition.ofErase_parts, Set.bot_eq_empty, Finset.mem_image,
      Finset.mem_filter, not_exists, not_and, and_imp, imp_self, implies_true,
      Finset.erase_eq_of_notMem, P0, partsS]
  calc
    P0.parts.sum g
        = partsS.sum g := by simp [hparts]
    _ = (Q.P.parts.filter (fun u => f u ≠ ∅)).sum (fun u => g (f u)) := by
          simpa [partsS] using hsum_image.symm
    _ = Q.P.parts.sum (fun u => g (f u)) := by
          simpa using hsum_filter.symm

/-- Intersecting a finpartition with a measurable subset.

This is the form of `exists_measurableFinpartition_inter_left` for `s ⊆ t` and a finpartition
of `t`. -/
theorem exists_measurableFinpartition_inter_of_subset
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (Q : MeasurableFinpartition (α := α) (s := t)) :
    ∃ Qs : MeasurableFinpartition (α := α) (s := s),
      Qs.P.parts.sum (fun u =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) =
        Q.P.parts.sum (fun u =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v (u ∩ s) i) ^ 2))) := by
  classical
  -- Reduce to the `s ∪ (t \ s)` case.
  let t' : Set α := t \ s
  have ht' : MeasurableSet t' := ht.diff hs
  have htEq : s ∪ t' = t := by
    simpa [t', Set.union_eq_left.2 hst] using (Set.union_sdiff_cancel hst)
  -- View `Q` as a finpartition of `s ∪ t'` by copying along `htEq`.
  let P' : Finpartition (s ∪ t') := Q.P.copy htEq.symm
  have hmeasP' : ∀ a ∈ P'.parts, MeasurableSet a := by
    intro a ha
    have : a ∈ Q.P.parts := by simpa [P'] using ha
    exact Q.measurable a this
  let Q' : MeasurableFinpartition (α := α) (s := s ∪ t') := ⟨P', hmeasP'⟩
  rcases exists_measurableFinpartition_inter_left (n := n) (v := v) (s := s) (t := t') hs Q'
    with ⟨Qs, hQs⟩
  refine ⟨Qs, ?_⟩
  simpa [Q', P', t', Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using hQs

lemma measurableFinpartition_nonempty {s : Set α} (hs : MeasurableSet s) :
    Nonempty (MeasurableFinpartition (α := α) (s := s)) := by
  classical
  -- We build an indiscrete finpartition when `s ≠ ∅`, and the empty finpartition otherwise.
  by_cases hse : s = ∅
  · subst hse
    refine ⟨⟨by simpa using (Finpartition.empty (Set α)), ?_⟩⟩
    intro t ht
    simp only [Finpartition.empty_parts, Finset.notMem_empty] at ht
  · refine ⟨⟨Finpartition.indiscrete (a := s) ?_, ?_⟩⟩
    · simpa [Set.bot_eq_empty] using hse
    · intro t ht
      have : t = s := by simpa using (Finset.mem_singleton.1 ht)
      simpa [this] using hs

/-- The variation *premeasure* of `v` on a measurable set `s`, as a supremum over finite measurable
partitions. -/
def variationPre (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (s : Set α) : ENNReal :=
  sSup
    {r : ENNReal |
      ∃ Q : MeasurableFinpartition (α := α) s,
        r =
          Q.P.parts.sum (fun t =>
            ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v t i) ^ 2)))}

lemma variationPre_eq_sSup_ofReal_sSup_l2DualSet
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (s : Set α) :
    variationPre (n := n) v s =
      sSup
        {r : ENNReal |
          ∃ Q : MeasurableFinpartition (α := α) s,
            r =
              Q.P.parts.sum (fun t =>
                ENNReal.ofReal (sSup (Gaussian.BV.l2DualSet (n := n) (v t))))} := by
  classical
  unfold variationPre
  congr 1
  ext r
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨Q, ?_⟩
    refine Finset.sum_congr rfl ?_
    intro t ht
    simpa using (ofReal_sqrt_sum_sq_eq_ofReal_sSup_l2DualSet (n := n) (v := v t))
  · rintro ⟨Q, rfl⟩
    refine ⟨Q, ?_⟩
    refine Finset.sum_congr rfl ?_
    intro t ht
    simpa using (ofReal_sqrt_sum_sq_eq_ofReal_sSup_l2DualSet (n := n) (v := v t)).symm

theorem variationPre_withDensityᵥ_le_ofReal_integral_l2Norm
    {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    (ν : α → (Fin n → ℝ))
    (hν_meas : ∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) μ)
    (hνVec_int : MeasureTheory.Integrable ν μ)
    (hν_int : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ)
    (s : Set α) :
    variationPre (α := α) (n := n) (μ.withDensityᵥ ν) s ≤
      ENNReal.ofReal (∫ x in s, l2Norm (n := n) (ν x) ∂μ) := by
  classical
  -- Unfold and bound each partition-sum by the set integral using the ℓ2 integral inequality.
  unfold variationPre
  refine sSup_le ?_
  rintro r ⟨Q, rfl⟩
  -- First bound each part using `Gaussian.BV.sqrt_sum_sq_setIntegral_le_setIntegral_l2Norm`.
  have hpart (t : Set α) (ht : t ∈ Q.P.parts) :
      ENNReal.ofReal (Real.sqrt (∑ i : Fin n, ((μ.withDensityᵥ ν) t i) ^ 2)) ≤
        ENNReal.ofReal (∫ x in t, l2Norm (n := n) (ν x) ∂μ) := by
    have ht_meas : MeasurableSet t := Q.measurable t ht
    -- `μ.withDensityᵥ ν t = ∫_t ν dμ`.
    have hcoord :
        (fun i : Fin n => (μ.withDensityᵥ ν) t i) = fun i => (∫ x in t, (ν x) i ∂μ) := by
      funext i
      have hwd :
          (μ.withDensityᵥ ν) t = ∫ x in t, ν x ∂μ := by
        simpa using (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := ν) hνVec_int ht_meas)
      have hνInt_restrict : MeasureTheory.Integrable ν (μ.restrict t) := hνVec_int.restrict
      have hEvalInt : ∀ j : Fin n, MeasureTheory.Integrable (fun x => (ν x) j) (μ.restrict t) :=
        (MeasureTheory.integrable_pi_iff (μ := μ.restrict t)).1 hνInt_restrict
      have hEval :
          (∫ x, ν x ∂(μ.restrict t)) i = ∫ x, (ν x) i ∂(μ.restrict t) :=
        MeasureTheory.eval_integral (μ := μ.restrict t) hEvalInt i
      have hL :
          (∫ x in t, ν x ∂μ) i = (∫ x, ν x ∂(μ.restrict t)) i := by
        simp only [MeasureTheory.integral]
      have hR :
          (∫ x in t, (ν x) i ∂μ) = ∫ x, (ν x) i ∂(μ.restrict t) := by
        simp only [MeasureTheory.integral]
      simpa [hwd] using (hL.trans (hEval.trans hR.symm))
    have hI :
        Real.sqrt (∑ i : Fin n, ((μ.withDensityᵥ ν) t i) ^ 2) ≤
          ∫ x in t, l2Norm (n := n) (ν x) ∂μ := by
      have hmeasCoord : ∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) (μ.restrict t) :=
        fun i => (MeasureTheory.AEStronglyMeasurable.restrict (hν_meas i))
      have hint : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) (μ.restrict t) :=
        hν_int.restrict
      simpa [hcoord] using
        (Gaussian.BV.sqrt_sum_sq_setIntegral_le_setIntegral_l2Norm (n := n) (μ := μ) (f := ν)
          (s := t) hmeasCoord hint)
    exact ENNReal.ofReal_le_ofReal hI

  have hsum_parts :
      Q.P.parts.sum (fun t =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, ((μ.withDensityᵥ ν) t i) ^ 2))) ≤
        Q.P.parts.sum (fun t =>
          ENNReal.ofReal (∫ x in t, l2Norm (n := n) (ν x) ∂μ)) := by
    refine Finset.sum_le_sum ?_
    intro t ht
    exact hpart t ht

  -- Now sum of set integrals over parts equals the set integral over `s`.
  have hmeasParts : ∀ t ∈ Q.P.parts, MeasurableSet t := by
    intro t ht
    exact Q.measurable t ht
  have hIntOn : MeasureTheory.IntegrableOn (fun x => l2Norm (n := n) (ν x)) s μ := by
    exact hν_int.integrableOn
  have hIntParts :
      (∫ x in s, l2Norm (n := n) (ν x) ∂μ) =
        Q.P.parts.sum (fun t => ∫ x in t, l2Norm (n := n) (ν x) ∂μ) := by
    simpa using (ForMathlib.Finpartition.integral_sum_parts_eq (μ := μ)
      (f := fun x => l2Norm (n := n) (ν x)) (P := Q.P) hmeasParts hIntOn)

  -- Convert `∑ ofReal (∫_t ...)` into `ofReal (∫_s ...)` using nonnegativity.
  have hnonnegInt : ∀ t : Set α, 0 ≤ ∫ x in t, l2Norm (n := n) (ν x) ∂μ := by
    intro t
    have : 0 ≤ᵐ[μ.restrict t] fun x => l2Norm (n := n) (ν x) := by
      filter_upwards with x
      simp [l2Norm]
    exact MeasureTheory.integral_nonneg_of_ae this

  have hR :
      Q.P.parts.sum (fun t => ENNReal.ofReal (∫ x in t, l2Norm (n := n) (ν x) ∂μ)) =
        ENNReal.ofReal (∫ x in s, l2Norm (n := n) (ν x) ∂μ) := by
    have hsum_ofReal :
        Q.P.parts.sum (fun t => ENNReal.ofReal (∫ x in t, l2Norm (n := n) (ν x) ∂μ)) =
          ENNReal.ofReal (Q.P.parts.sum (fun t => ∫ x in t, l2Norm (n := n) (ν x) ∂μ)) := by
      simpa using
        (ENNReal.ofReal_sum_of_nonneg (s := Q.P.parts)
          (f := fun t => ∫ x in t, l2Norm (n := n) (ν x) ∂μ)
          (by intro t ht; exact hnonnegInt t)).symm
    simpa [hsum_ofReal] using congrArg ENNReal.ofReal hIntParts.symm

  exact hsum_parts.trans_eq hR

@[simp] lemma variationPre_empty (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) :
    variationPre (n := n) v (∅ : Set α) = 0 := by
  classical
  unfold variationPre
  -- The only finpartition of `∅` has no parts, hence the only admissible sum is `0`.
  have hset :
      {r : ENNReal |
          ∃ Q : MeasurableFinpartition (α := α) (s := (∅ : Set α)),
            r =
              Q.P.parts.sum (fun t =>
                ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v t i) ^ 2)))} = {0} := by
    ext r
    constructor
    · rintro ⟨Q, rfl⟩
      have hparts : Q.P.parts = ∅ := by
        simp only [Finpartition.parts_eq_empty_iff, Set.bot_eq_empty]
      simp [hparts]
    · intro hr
      have hr0 : r = 0 := by simpa using hr
      let P0 : Finpartition (∅ : Set α) := by
        simpa using (Finpartition.empty (Set α))
      have hparts : P0.parts = ∅ := by
        simp [P0, Finpartition.empty]
      refine ⟨⟨P0, ?_⟩, ?_⟩
      · intro t ht
        simp only [hparts, Finset.notMem_empty] at ht
      · -- the sum over an empty `parts` finset is `0`
        simp [hr0, hparts]
  simp only [hset, sSup_singleton]

lemma variationPre_nonneg (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (s : Set α) :
    0 ≤ variationPre (n := n) v s := by
  exact bot_le

lemma variationPre_eq_iSup (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (s : Set α) :
    variationPre (n := n) v s =
      ⨆ Q : MeasurableFinpartition (α := α) s,
        Q.P.parts.sum (fun t =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v t i) ^ 2))) := by
  classical
  unfold variationPre
  -- The defining set is the range of the partition-sum functional.
  let F :
      MeasurableFinpartition (α := α) s → ENNReal :=
    fun Q =>
      Q.P.parts.sum (fun t =>
        ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v t i) ^ 2)))
  have hset :
      {r : ENNReal | ∃ Q : MeasurableFinpartition (α := α) s, r = F Q} = Set.range F := by
    ext r
    constructor
    · rintro ⟨Q, rfl⟩
      exact ⟨Q, rfl⟩
    · rintro ⟨Q, rfl⟩
      exact ⟨Q, rfl⟩
  simp [hset, F, sSup_range]

lemma variationPre_mono (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    variationPre (n := n) v s ≤ variationPre (n := n) v t := by
  classical
  unfold variationPre
  refine sSup_le ?_
  intro r hr
  rcases hr with ⟨Q, rfl⟩
  -- Extend the partition by adding the leftover `u := t \ s`.
  let u : Set α := t \ s
  have hu_meas : MeasurableSet u := ht.diff hs

  let parts' : Finset (Set α) := insert u Q.P.parts
  have hdisj : ((parts' : Finset (Set α)) : Set (Set α)).PairwiseDisjoint id := by
    -- existing parts are disjoint, and `u` is disjoint from each old part since old part ⊆ s.
    have hQ : ((Q.P.parts : Finset (Set α)) : Set (Set α)).PairwiseDisjoint id := Q.P.disjoint
    have hu : ∀ a, a ∈ (Q.P.parts : Finset (Set α)) → Disjoint u a := by
      intro a ha
      have ha_le : a ≤ s := Q.P.le ha
      refine Set.disjoint_left.2 ?_
      intro x hx hxA
      have hxS : x ∈ s := ha_le hxA
      exact hx.2 hxS
    simpa [parts'] using
      (hQ.insert (by
        intro a ha hne
        simpa [u, disjoint_comm] using (hu a ha)))

  have hsSupIndep : parts'.SupIndep id :=
    (hdisj.supIndep : parts'.SupIndep id)

  have hsSup : parts'.sup id = t := by
    have hsSup' : parts'.sup id = u ⊔ s := by
      simp only [Finset.sup_insert, id_eq, Q.P.sup_parts, sup_comm, Set.sup_eq_union, parts']
    have : u ⊔ s = t := by
      simpa [u, Set.sup_eq_union] using (Set.union_sdiff_cancel hst)
    simpa [this] using hsSup'

  -- Build the extended finpartition of `t` by erasing `⊥ = ∅` if it appears.
  let P' : Finpartition t := Finpartition.ofErase (a := t) parts' hsSupIndep hsSup
  have hmeasP' : ∀ a ∈ P'.parts, MeasurableSet a := by
    intro a ha
    have ha' : a ∈ parts' := (Finset.erase_subset _ _ ) ha
    rcases Finset.mem_insert.1 ha' with haU | haOld
    · simpa [haU] using hu_meas
    · exact Q.measurable a haOld

  let Q' : MeasurableFinpartition (α := α) (s := t) := ⟨P', hmeasP'⟩

  have hsubset : Q.P.parts ⊆ Q'.P.parts := by
    intro a ha
    have ha' : a ∈ parts' := by
      simpa [parts'] using (Finset.mem_insert_of_mem ha)
    have hne : a ≠ ⊥ := Q.P.ne_bot ha
    exact Finset.mem_erase.2 ⟨hne, ha'⟩

  have hle :
      Q.P.parts.sum (fun a =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v a i) ^ 2))) ≤
        Q'.P.parts.sum (fun a =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v a i) ^ 2))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
    intro a _ _
    exact bot_le

  have hmem :
      Q'.P.parts.sum (fun a =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v a i) ^ 2))) ∈
        {r : ENNReal |
          ∃ Q : MeasurableFinpartition (α := α) (s := t),
            r =
              Q.P.parts.sum (fun a =>
                ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v a i) ^ 2)))} := by
    exact ⟨Q', rfl⟩
  exact le_trans hle (le_sSup hmem)

/-!
## Additivity of the variation premeasure
-/

/-!
## Finite additivity: first inequality (`≥`)

As a stepping stone toward `variationPre_iUnion`, we record the easy direction for unions of two
disjoint measurable sets: the variation on the union dominates the sum of variations.

The converse inequality splits an arbitrary partition of the union into partitions of
each piece and applies the triangle inequality.
-/

theorem variationPre_union_ge_add (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    variationPre (n := n) v (s ∪ t) ≥ variationPre (n := n) v s + variationPre (n := n) v t := by
  classical
  rw [ge_iff_le]
  -- Trivial cases: if one set is empty.
  by_cases hse : s = ∅
  · subst hse
    simp [variationPre_empty (n := n) v, Set.empty_union]  -- `0 + _ ≤ _`
  by_cases hte : t = ∅
  · subst hte
    simp [variationPre_empty (n := n) v, Set.union_empty]  -- `_ + 0 ≤ _`
  have hsne : s ≠ ∅ := hse
  have htne : t ≠ ∅ := hte

  -- Provide the `Nonempty` assumptions needed by `ENNReal.iSup_add_iSup_le`.
  have : Nonempty (MeasurableFinpartition (α := α) (s := s)) := by
    refine ⟨⟨Finpartition.indiscrete (a := s) (by simpa [Set.bot_eq_empty] using hsne), ?_⟩⟩
    intro u hu
    have : u = s := by simpa using (Finset.mem_singleton.1 hu)
    simpa [this] using hs
  have : Nonempty (MeasurableFinpartition (α := α) (s := t)) := by
    refine ⟨⟨Finpartition.indiscrete (a := t) (by simpa [Set.bot_eq_empty] using htne), ?_⟩⟩
    intro u hu
    have : u = t := by simpa using (Finset.mem_singleton.1 hu)
    simpa [this] using ht

  rw [variationPre_eq_iSup (n := n) v s]
  rw [variationPre_eq_iSup (n := n) v t]
  rw [variationPre_eq_iSup (n := n) v (s ∪ t)]
  -- For any partitions `Qs` and `Qt`, their sums add up to an admissible value for `s ∪ t`.
  refine (ENNReal.iSup_add_iSup_le fun Qs Qt => ?_)
  -- Build a finpartition of `s ∪ t` by binding the two-piece finpartition with `Qs` and `Qt`.
  let P0 : Finpartition (s ∪ t) :=
    ForMathlib.Finpartition.twoParts (s := s) (t := t) hst
  let Q0 : ∀ i ∈ P0.parts, Finpartition i :=
    fun i hi =>
      if his : i = s then
        his ▸ Qs.P
      else
        (by
          have hi' : i = s ∨ i = t := by
            have : i ∈ (ForMathlib.Finpartition.twoParts (s := s) (t := t) hst).parts := by
              simpa [P0] using hi
            simpa using
              (ForMathlib.Finpartition.mem_twoParts_parts_iff (s := s) (t := t) (hst := hst) hsne htne).1 this
          have hit : i = t := by
            rcases hi' with his' | hit'
            · exact (his his').elim
            · exact hit'
          exact hit ▸ Qt.P)
  let P : Finpartition (s ∪ t) := P0.bind Q0
  have hmeasP : ∀ u ∈ P.parts, MeasurableSet u := by
    intro u hu
    -- Every part of `P` is a part of `Qs` or of `Qt`.
    rcases (Finpartition.mem_bind (P := P0) (Q := Q0) (b := u)).1 hu with ⟨A, hA, huA⟩
    have hA' : A = s ∨ A = t := by
      have : A ∈ (ForMathlib.Finpartition.twoParts (s := s) (t := t) hst).parts := by
        simpa [P0] using hA
      simpa using
        (ForMathlib.Finpartition.mem_twoParts_parts_iff (s := s) (t := t) (hst := hst) hsne htne).1 this
    rcases hA' with rfl | rfl
    · have huA' : u ∈ Qs.P.parts := by
        simpa [Q0] using huA
      exact Qs.measurable u huA'
    · have huA' : u ∈ Qt.P.parts := by
        -- In the `t`-case the `if`-branch is the negative one (since `s` and `t` are disjoint
        -- and nonempty).
        have hAs : ¬ (A = s) := by
          intro hAs
          have hss : Disjoint s s := by simpa [hAs] using hst
          have hsbot : s = ⊥ := disjoint_self.1 hss
          exact hsne (by simpa [Set.bot_eq_empty] using hsbot)
        simpa [Q0, dite_eq_right hAs] using huA
      exact Qt.measurable u huA'
  let Q : MeasurableFinpartition (α := α) (s := s ∪ t) := ⟨P, hmeasP⟩

  -- Show the combined partition-sum equals the sum of the two original partition-sums.
  have hsum :
      Qs.P.parts.sum (fun u =>
            ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) +
          Qt.P.parts.sum (fun u =>
            ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) =
        Q.P.parts.sum (fun u =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) := by
    classical
    let f : Set α → ENNReal :=
      fun u => ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))
    have hsParts : s ∈ P0.parts := by
      -- `P0` has parts `{s,t}` (since `s,t` are nonempty).
      have hP0parts :
          P0.parts = ({s, t} : Finset (Set α)) := by
        simpa [P0] using
          (ForMathlib.Finpartition.twoParts_parts_of_ne_empty (s := s) (t := t) (hst := hst) hsne htne)
      simp only [hP0parts, Finset.mem_insert, Finset.mem_singleton, true_or]
    have htParts : t ∈ P0.parts := by
      have hP0parts :
          P0.parts = ({s, t} : Finset (Set α)) := by
        simpa [P0] using
          (ForMathlib.Finpartition.twoParts_parts_of_ne_empty (s := s) (t := t) (hst := hst) hsne htne)
      simp only [hP0parts, Finset.mem_insert, Finset.mem_singleton, or_true]

    have hparts :
        P.parts = Qs.P.parts ∪ Qt.P.parts := by
      ext u
      constructor
      · intro hu
        rcases (Finpartition.mem_bind (P := P0) (Q := Q0) (b := u)).1 hu with ⟨A, hA, huA⟩
        have hA' : A = s ∨ A = t := by
          have : A ∈ (ForMathlib.Finpartition.twoParts (s := s) (t := t) hst).parts := by
            simpa [P0] using hA
          simpa using
            (ForMathlib.Finpartition.mem_twoParts_parts_iff (s := s) (t := t) (hst := hst) hsne htne).1 this
        cases hA' with
        | inl hAs =>
            subst A
            have : u ∈ Qs.P.parts := by
              simpa [Q0, dite_eq_left rfl] using huA
            exact Finset.mem_union.2 (Or.inl this)
        | inr hAt =>
            subst A
            have hts : ¬ (t : Set α) = s := by
              intro hts
              have hss : Disjoint s s := by simpa [hts] using hst
              have hsbot : s = ⊥ := disjoint_self.1 hss
              exact hsne (by simpa [Set.bot_eq_empty] using hsbot)
            have : u ∈ Qt.P.parts := by
              simpa [Q0, dite_eq_right hts] using huA
            exact Finset.mem_union.2 (Or.inr this)
      · intro hu
        rcases Finset.mem_union.1 hu with hu | hu
        · -- `u ∈ Qs.P.parts`: `u` lies under the part `s` of `P0`
          have : u ∈ (Q0 s hsParts).parts := by
            simpa [Q0, dite_eq_left rfl] using hu
          exact (Finpartition.mem_bind (P := P0) (Q := Q0) (b := u)).2 ⟨s, hsParts, this⟩
        · -- `u ∈ Qt.P.parts`: `u` lies under the part `t` of `P0`
          have hAs : ¬ (t : Set α) = s := by
            intro hAs
            have hss : Disjoint s s := by simpa [hAs] using hst
            have hsbot : s = ⊥ := disjoint_self.1 hss
            exact hsne (by simpa [Set.bot_eq_empty] using hsbot)
          have : u ∈ (Q0 t htParts).parts := by
            simpa [Q0, dite_eq_right hAs] using hu
          exact (Finpartition.mem_bind (P := P0) (Q := Q0) (b := u)).2 ⟨t, htParts, this⟩

    have hdisj : Disjoint Qs.P.parts Qt.P.parts := by
      refine Finset.disjoint_left.2 ?_
      intro u huS huT
      have huS_le : u ≤ s := Qs.P.le huS
      have huT_le : u ≤ t := Qt.P.le huT
      have hself : Disjoint u u := hst.mono huS_le huT_le
      have hubot : u = ⊥ := disjoint_self.1 hself
      exact (Qs.P.ne_bot huS) hubot

    have : (Qs.P.parts ∪ Qt.P.parts).sum f = Qs.P.parts.sum f + Qt.P.parts.sum f := by
      simpa using (Finset.sum_union hdisj (f := f))
    simp only [hparts, this, f, Q]

  refine le_trans (le_of_eq hsum) ?_
  exact le_iSup (fun Q : MeasurableFinpartition (α := α) (s := s ∪ t) =>
      Q.P.parts.sum (fun u =>
        ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2)))) Q

/-- Finite additivity (`≤`) for disjoint measurable unions.

This is the hard direction: starting from a finpartition of `s ∪ t`, refine it by the two-part
finpartition `{s,t}` and use the triangle inequality plus additivity of `v` on disjoint unions.

This lemma is a stepping stone toward σ-additivity `variationPre_iUnion`. -/
theorem variationPre_union_le_add (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    variationPre (n := n) v (s ∪ t) ≤ variationPre (n := n) v s + variationPre (n := n) v t := by
  classical
  -- The proof is by `sSup_le`: take any measurable finpartition of `s ∪ t` and show its
  -- partition-sum is bounded by `variationPre s + variationPre t`.
  unfold variationPre
  refine sSup_le ?_
  intro r hr
  rcases hr with ⟨Q, rfl⟩
  -- Abbreviation for the Euclidean norm used in `variationPre`.
  let normVec : (Fin n → ℝ) → ENNReal :=
    fun x => ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (x i) ^ 2))
  have normVec_add_le (x y : Fin n → ℝ) :
      normVec (fun i => x i + y i) ≤ normVec x + normVec y := by
    have h :
        Real.sqrt (∑ i : Fin n, (x i + y i) ^ 2) ≤
          Real.sqrt (∑ i : Fin n, (x i) ^ 2) + Real.sqrt (∑ i : Fin n, (y i) ^ 2) :=
      Gaussian.VectorVariation.sqrt_sum_sq_add_le (n := n) x y
    have hx0 : 0 ≤ Real.sqrt (∑ i : Fin n, (x i) ^ 2) := Real.sqrt_nonneg _
    have hy0 : 0 ≤ Real.sqrt (∑ i : Fin n, (y i) ^ 2) := Real.sqrt_nonneg _
    have h' : ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (x i + y i) ^ 2)) ≤
        ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (x i) ^ 2) + Real.sqrt (∑ i : Fin n, (y i) ^ 2)) := by
      exact ENNReal.ofReal_le_ofReal h
    simpa [normVec, ENNReal.ofReal_add hx0 hy0] using h'

  -- Split each part `u` into `u ∩ s` and `u ∩ t`.
  have hsUnion : MeasurableSet (s ∪ t) := hs.union ht
  have hmeas_inter_s : ∀ u ∈ Q.P.parts, MeasurableSet (u ∩ s) := by
    intro u hu
    exact (Q.measurable u hu).inter hs
  have hmeas_inter_t : ∀ u ∈ Q.P.parts, MeasurableSet (u ∩ t) := by
    intro u hu
    exact (Q.measurable u hu).inter ht
  have hdisj_inter (u : Set α) : Disjoint (u ∩ s) (u ∩ t) := by
    exact hst.mono (by intro x hx; exact hx.2) (by intro x hx; exact hx.2)

  -- For each `u`, additivity of `v` on the disjoint union gives
  -- `v u = v(u∩s) + v(u∩t)` on each coordinate.
  have hv_split (u : Set α) (hu : u ∈ Q.P.parts) :
      (fun i : Fin n => v u i) =
        (fun i : Fin n => v (u ∩ s) i + v (u ∩ t) i) := by
    funext i
    -- First rewrite `u` as `(u∩s) ∪ (u∩t)` using that `u ≤ s ∪ t`.
    have hu_le : u ⊆ s ∪ t := by
      intro x hx
      have : x ∈ (s ∪ t) := by
        have hle : u ≤ (s ∪ t) := Q.P.le hu
        exact hle hx
      exact this
    have hunion : u = (u ∩ s) ∪ (u ∩ t) := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ s ∪ t := hu_le hx
        rcases hx' with hx' | hx'
        · exact Or.inl ⟨hx, hx'⟩
        · exact Or.inr ⟨hx, hx'⟩
      · intro hx
        rcases hx with hx | hx <;> exact hx.1
    have hmeas_u : MeasurableSet u := Q.measurable u hu
    have hmeas_us : MeasurableSet (u ∩ s) := hmeas_inter_s u hu
    have hmeas_ut : MeasurableSet (u ∩ t) := hmeas_inter_t u hu
    have hcont : Continuous (fun x : Fin n → ℝ => x i) := by
      simpa using (continuous_apply i)
    let vCoord : MeasureTheory.VectorMeasure α ℝ :=
      v.mapRange (Pi.evalAddMonoidHom (fun _ : Fin n => ℝ) i) hcont
    have := (MeasureTheory.VectorMeasure.of_union (v := vCoord) (A := (u ∩ s)) (B := (u ∩ t))
      (h := hdisj_inter (u := u)) (hA := hmeas_us) (hB := hmeas_ut))
    have hvCoord :
        vCoord u = vCoord (u ∩ s) + vCoord (u ∩ t) := by
      calc
        vCoord u = vCoord ((u ∩ s) ∪ (u ∩ t)) := by
          simpa using congrArg vCoord hunion
        _ = vCoord (u ∩ s) + vCoord (u ∩ t) := this
    -- Unfold `vCoord` (a `mapRange` by coordinate evaluation, definitionally) with `dsimp`;
    -- `simp` would recurse through `continuous_apply`.
    have hvCoord' :
        (Pi.evalAddMonoidHom (fun _ : Fin n => ℝ) i) (v u) =
          (Pi.evalAddMonoidHom (fun _ : Fin n => ℝ) i) (v (u ∩ s)) +
            (Pi.evalAddMonoidHom (fun _ : Fin n => ℝ) i) (v (u ∩ t)) := by
      simpa using (by
        dsimp [vCoord] at hvCoord
        exact hvCoord)
    simpa using hvCoord'

  -- Bound each part using the triangle inequality.
  have hsum_le :
      Q.P.parts.sum (fun u => normVec (fun i => v u i)) ≤
        Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ s) i)) +
          Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ t) i)) := by
    have hpointwise :
        ∀ u ∈ Q.P.parts,
          normVec (fun i => v u i) ≤
            normVec (fun i => v (u ∩ s) i) + normVec (fun i => v (u ∩ t) i) := by
      intro u hu
      have := normVec_add_le (fun i => v (u ∩ s) i) (fun i => v (u ∩ t) i)
      simpa [normVec, hv_split u hu, add_comm, add_left_comm, add_assoc] using this
    calc
      Q.P.parts.sum (fun u => normVec (fun i => v u i))
          ≤ Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ s) i) + normVec (fun i => v (u ∩ t) i)) := by
              refine Finset.sum_le_sum ?_
              intro u hu
              exact hpointwise u hu
      _ = Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ s) i)) +
            Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ t) i)) := by
              simp [Finset.sum_add_distrib]

  -- Intersecting the parts with s and t gives admissible partition sums for
  -- their variations. Only empty intersections can coincide, and they contribute zero.
  have hs_part_bound :
      Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ s) i)) ≤ variationPre (n := n) v s := by
    classical
    rcases exists_measurableFinpartition_inter_left (n := n) (v := v) (s := s) (t := t) hs Q with
      ⟨Qs, hEq⟩
    have hle :
        Qs.P.parts.sum (fun u =>
            ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) ≤
          variationPre (n := n) v s := by
      unfold variationPre
      refine le_sSup ?_
      exact ⟨Qs, rfl⟩
    have : Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ s) i)) =
        Qs.P.parts.sum (fun u =>
            ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) := by
      simpa [normVec] using hEq.symm
    exact this.le.trans hle
  have ht_part_bound :
      Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ t) i)) ≤ variationPre (n := n) v t := by
    classical
    -- The same argument with `s` and `t` swapped.
    have hts : s ∪ t = t ∪ s := by ext x; simp only [Set.mem_union, or_comm]
    let Q' : MeasurableFinpartition (α := α) (s := t ∪ s) :=
      ⟨Q.P.copy hts, by
        intro u hu
        exact Q.measurable u hu⟩
    rcases exists_measurableFinpartition_inter_left (n := n) (v := v) (s := t) (t := s) ht Q' with
      ⟨Qt, hEq⟩
    have hle :
        Qt.P.parts.sum (fun u =>
            ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) ≤
          variationPre (n := n) v t := by
      unfold variationPre
      refine le_sSup ?_
      exact ⟨Qt, rfl⟩
    have : Q.P.parts.sum (fun u => normVec (fun i => v (u ∩ t) i)) =
        Qt.P.parts.sum (fun u =>
            ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v u i) ^ 2))) := by
      simpa [Q', normVec, Set.inter_left_comm, Set.inter_assoc, Set.inter_comm] using hEq.symm
    exact this.le.trans hle

  have := add_le_add hs_part_bound ht_part_bound
  exact le_trans (le_trans hsum_le this) (le_rfl)

/-- σ-additivity of `variationPre` on pairwise disjoint measurable unions.
This supplies the additivity field in the construction of `totalVariation`. -/
theorem variationPre_iUnion
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    {f : ℕ → Set α} (hf₁ : ∀ i, MeasurableSet (f i)) (hf₂ : Pairwise fun i j => Disjoint (f i) (f j)) :
    variationPre (n := n) v (⋃ i, f i) = ∑' i, variationPre (n := n) v (f i) := by
  classical
  -- First reduce to finite unions.
  let s : ℕ → Set α := fun k => ⋃ i < k, f i
  have hs_meas : ∀ k, MeasurableSet (s k) := by
    intro k
    exact MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => hf₁ i
  have hs_disj : ∀ {i j : ℕ}, i ≠ j → Disjoint (f i) (f j) := by
    intro i j hij
    simpa [Pairwise] using hf₂ hij

  have hfinite_add :
      ∀ k, variationPre (n := n) v (s k) =
        Finset.sum (Finset.range k) (fun i => variationPre (n := n) v (f i)) := by
    intro k
    induction k with
    | zero =>
        simp [s, variationPre_empty]
    | succ k ih =>
      have hs' : s (k + 1) = s k ∪ f k := by
        ext x
        constructor
        · intro hx
          rcases (by
            simpa [s, Nat.lt_succ_iff] using hx) with ⟨i, hi, hxi⟩
          rcases lt_or_eq_of_le hi with hi' | hi'
          · left
            have : x ∈ s k := by
              simp [s]
              exact ⟨i, hi', hxi⟩
            exact this
          · right
            simpa [hi'] using hxi
        · intro hx
          rcases hx with hx | hx
          · rcases (by simpa [s] using hx) with ⟨i, hi, hxi⟩
            have : x ∈ s (k + 1) := by
              simp only [Order.lt_add_one_iff, Set.mem_iUnion, exists_prop, s]
              exact ⟨i, Nat.le_of_lt_succ (lt_trans hi (Nat.lt_succ_self k)), hxi⟩
            exact this
          · have : x ∈ s (k + 1) := by
              simp only [Order.lt_add_one_iff, Set.mem_iUnion, exists_prop, s]
              exact ⟨k, le_rfl, hx⟩
            exact this
      have hdisj' : Disjoint (s k) (f k) := by
        refine Set.disjoint_left.2 ?_
        intro x hxS hxFk
        rcases (by
          simpa [s] using hxS) with ⟨i, hi, hxi⟩
        have hik : i ≠ k := ne_of_lt hi
        exact (hs_disj hik).le_bot ⟨hxi, hxFk⟩
      have hs_meas_k : MeasurableSet (s k) := hs_meas k
      have hf_meas_k : MeasurableSet (f k) := hf₁ k
      have hadd :
          variationPre (n := n) v (s k ∪ f k) =
            variationPre (n := n) v (s k) + variationPre (n := n) v (f k) := by
        have hle :
            variationPre (n := n) v (s k ∪ f k) ≤
              variationPre (n := n) v (s k) + variationPre (n := n) v (f k) :=
          variationPre_union_le_add (n := n) v hs_meas_k hf_meas_k hdisj'
        have hge :
            variationPre (n := n) v (s k) + variationPre (n := n) v (f k) ≤
              variationPre (n := n) v (s k ∪ f k) := by
          simpa [ge_iff_le, add_comm, add_left_comm, add_assoc] using
            (variationPre_union_ge_add (n := n) v hs_meas_k hf_meas_k hdisj')
        exact le_antisymm hle hge
      simp [hs', hadd, ih, Finset.sum_range_succ]

  -- Monotone partial unions give the `≥` direction: `tsum ≤ variationPre (⋃ i, f i)`.
  have hge :
      (∑' i, variationPre (n := n) v (f i)) ≤ variationPre (n := n) v (⋃ i, f i) := by
    have hmono_each : ∀ k, variationPre (n := n) v (s k) ≤ variationPre (n := n) v (⋃ i, f i) := by
      intro k
      have hs_sub : s k ⊆ ⋃ i, f i := by
        intro x hx
        rcases (by
          simpa [s] using hx) with ⟨i, hi, hxi⟩
        simp
        exact ⟨i, hxi⟩
      exact variationPre_mono (n := n) v (hs_meas k) (MeasurableSet.iUnion hf₁) hs_sub
    have htsum :
        (∑' i, variationPre (n := n) v (f i)) =
          ⨆ k, ∑ i ∈ Finset.range k, variationPre (n := n) v (f i) := by
      simpa using (ENNReal.tsum_eq_iSup_nat (f := fun i => variationPre (n := n) v (f i)))
    rw [htsum]
    refine iSup_le ?_
    intro k
    have := hmono_each k
    simpa [hfinite_add k] using this

  -- For the upper bound, split each partition cell over the disjoint f i.
  -- Countable additivity of v and the norm bound for a tsum control its contribution.
  have hle :
      variationPre (n := n) v (⋃ i, f i) ≤ ∑' i, variationPre (n := n) v (f i) := by
    classical
    unfold variationPre
    refine sSup_le ?_
    intro r hr
    rcases hr with ⟨Q, rfl⟩

    -- Abbreviation for the Euclidean norm used in `variationPre`.
    let normVec : (Fin n → ℝ) → ENNReal :=
      fun x => ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (x i) ^ 2))

    -- Move to `EuclideanSpace` to use the `enorm_tsum_le_tsum_enorm` inequality.
    let toLp2Add : (Fin n → ℝ) →+ EuclideanSpace ℝ (Fin n) :=
      (WithLp.addEquiv (p := (2 : ℝ≥0∞)) (V := Fin n → ℝ)).symm.toAddMonoidHom
    have hcont_toLp2 : Continuous (fun x : Fin n → ℝ => toLp2Add x) := by
      simpa [toLp2Add] using
        (PiLp.continuous_toLp (p := (2 : ℝ≥0∞)) (β := fun _ : Fin n => ℝ))
    let v2 : MeasureTheory.VectorMeasure α (EuclideanSpace ℝ (Fin n)) :=
      v.mapRange toLp2Add hcont_toLp2

    have normVec_eq_enorm (x : Fin n → ℝ) :
        normVec x = ‖toLp2Add x‖ₑ := by
      -- `‖toLp2 x‖ = √(∑ i, |x i|^2) = √(∑ i, (x i)^2)`.
      have hnorm :
          ‖toLp2Add x‖ = Real.sqrt (∑ i : Fin n, (x i) ^ 2) := by
        simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, WithLp.addEquiv_symm_apply, EuclideanSpace.norm_eq,
          Real.norm_eq_abs, pow_two, abs_mul_abs_self, toLp2Add]
      calc
        normVec x = ENNReal.ofReal ‖toLp2Add x‖ := by simp [normVec, hnorm]
        _ = ‖toLp2Add x‖ₑ := by
              simp only [ofReal_norm]

    have normVec_v2 (s : Set α) :
        normVec (fun i => v s i) = ‖v2 s‖ₑ := by
      simpa [v2, toLp2Add, MeasureTheory.VectorMeasure.mapRange_apply] using
        (normVec_eq_enorm (x := fun i => v s i))

    -- For each part `u`, decompose it into the disjoint union of `u ∩ f i`.
    have part_norm_le (u : Set α) (hu : u ∈ Q.P.parts) :
        normVec (fun i => v u i) ≤ ∑' i, normVec (fun j => v (u ∩ f i) j) := by
      have hu_le : u ⊆ ⋃ i, f i := Q.P.le hu
      have hu_eq : u = ⋃ i, u ∩ f i := by
        ext x
        constructor
        · intro hx
          have hxU : x ∈ ⋃ i, f i := hu_le hx
          rcases Set.mem_iUnion.1 hxU with ⟨i, hxi⟩
          exact Set.mem_iUnion.2 ⟨i, ⟨hx, hxi⟩⟩
        · intro hx
          rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
          exact hxi.1

      have hmeas_u : MeasurableSet u := Q.measurable u hu
      have hmeas_inter : ∀ i, MeasurableSet (u ∩ f i) := by
        intro i
        exact hmeas_u.inter (hf₁ i)
      have hdisj_inter : Pairwise fun i j : ℕ => Disjoint (u ∩ f i) (u ∩ f j) := by
        intro i j hij
        have hfj : Disjoint (f i) (f j) := by simpa [Pairwise] using hf₂ hij
        exact hfj.mono (by intro x hx; exact hx.2) (by intro x hx; exact hx.2)

      have hv2 :
          v2 u = ∑' i, v2 (u ∩ f i) := by
        -- Use σ-additivity of `v2` on disjoint unions.
        have hL : v2 u = v2 (⋃ i : ℕ, u ∩ f i) := by
          simpa using congrArg (fun s : Set α => v2 s) hu_eq
        calc
          v2 u = v2 (⋃ i : ℕ, u ∩ f i) := hL
          _ = ∑' i, v2 (u ∩ f i) := by
                simpa using
                  (MeasureTheory.VectorMeasure.of_disjoint_iUnion (v := v2)
                    (f := fun i : ℕ => u ∩ f i) hmeas_inter hdisj_inter)

      have hEnorm :
          ‖v2 u‖ₑ ≤ ∑' i, ‖v2 (u ∩ f i)‖ₑ := by
        simpa [hv2] using
          (enorm_tsum_le_tsum_enorm (f := fun i : ℕ => v2 (u ∩ f i)))

      simpa [normVec_v2, normVec_v2] using hEnorm

    -- Sum the partwise bounds, then commute `Finset.sum` with `tsum`.
    have hsum_le :
        Q.P.parts.sum (fun u => normVec (fun i => v u i)) ≤
          ∑' i, Q.P.parts.sum (fun u => normVec (fun j => v (u ∩ f i) j)) := by
      have h1 :
          Q.P.parts.sum (fun u => normVec (fun i => v u i)) ≤
            Q.P.parts.sum (fun u => ∑' i, normVec (fun j => v (u ∩ f i) j)) := by
        refine Finset.sum_le_sum ?_
        intro u hu
        exact part_norm_le u hu
      have hswap :
          Q.P.parts.sum (fun u => ∑' i, normVec (fun j => v (u ∩ f i) j)) =
            ∑' i, Q.P.parts.sum (fun u => normVec (fun j => v (u ∩ f i) j)) := by
        have hf_sum :
            ∀ u ∈ Q.P.parts, Summable (fun i : ℕ => normVec (fun j => v (u ∩ f i) j)) := by
          intro _u _hu
          exact ENNReal.summable
        simpa using
          (Summable.tsum_finsetSum (L := .unconditional ℕ)
              (f := fun u i => normVec (fun j => v (u ∩ f i) j)) (s := Q.P.parts) hf_sum).symm
      exact (h1.trans_eq hswap)

    -- For each fixed `i`, the sum over `u ∩ f i` is bounded by `variationPre (f i)`.
    have hsum_le_i (i : ℕ) :
        Q.P.parts.sum (fun u => normVec (fun j => v (u ∩ f i) j)) ≤ variationPre (n := n) v (f i) := by
      have hU_meas : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf₁
      have hfi_sub : f i ⊆ ⋃ j, f j := by
        intro x hx
        exact Set.mem_iUnion.2 ⟨i, hx⟩
      rcases exists_measurableFinpartition_inter_of_subset (n := n) (v := v) (s := f i) (t := ⋃ j, f j)
          (hs := hf₁ i) (ht := hU_meas) hfi_sub Q with ⟨Qi, hQi⟩
      -- `Qi` witnesses the supremum defining `variationPre (f i)`.
      have hle : Qi.P.parts.sum (fun u => normVec (fun j => v u j)) ≤ variationPre (n := n) v (f i) := by
        unfold variationPre
        refine le_sSup ?_
        exact ⟨Qi, rfl⟩
      simpa [normVec, hQi] using hle

    have : Q.P.parts.sum (fun u => normVec (fun i => v u i)) ≤ ∑' i, variationPre (n := n) v (f i) := by
      refine hsum_le.trans ?_
      refine (ENNReal.tsum_le_tsum ?_)
      intro i
      exact hsum_le_i i
    exact this

  exact le_antisymm hle hge

/-- The total variation `|v|` of an `ℝⁿ`-valued vector measure, with the Euclidean norm on `ℝⁿ`:
the measure that agrees with `variationPre v` on measurable sets. -/
def totalVariation (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) : Measure α :=
  Measure.ofMeasurable (fun s _ => variationPre (n := n) v s)
    (by
      -- empty set
      simp only [variationPre_empty])
    (by
      intro f hf₁ hf₂
      -- σ-additivity on disjoint measurable unions
      simpa using (variationPre_iUnion (n := n) v (f := f) hf₁ hf₂))

theorem totalVariation_apply (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (s : Set α)
    (hs : MeasurableSet s) :
    totalVariation (n := n) v s = variationPre (n := n) v s := by
  simp [totalVariation, variationPre, Measure.ofMeasurable_apply, hs]

/-- If `ν` is `μ`-a.e. bounded by `1` in the explicit `l2Norm`, then the total variation of
`μ.withDensityᵥ ν` is dominated by `μ`. This is the basic measure-theoretic inequality behind
polar decomposition and the sharp BV domination. -/
theorem totalVariation_withDensityᵥ_le_of_ae_l2Norm_le_one
    {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    (ν : α → (Fin n → ℝ))
    (hν_meas : ∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) μ)
    (hνVec_int : MeasureTheory.Integrable ν μ)
    (hν_int : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ)
    (hν_bound : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1) :
    totalVariation (α := α) (n := n) (μ.withDensityᵥ ν) ≤ μ := by
  classical
  -- It suffices to prove the inequality on measurable sets.
  refine MeasureTheory.Measure.le_iff.2 ?_
  intro s hs
  -- Reduce `|μ.withDensityᵥ ν| s` to `variationPre` and apply the integral bound.
  have htv :
      totalVariation (α := α) (n := n) (μ.withDensityᵥ ν) s =
        variationPre (α := α) (n := n) (μ.withDensityᵥ ν) s := by
    simpa using totalVariation_apply (α := α) (n := n) (v := μ.withDensityᵥ ν) s hs
  have hvar :
      variationPre (α := α) (n := n) (μ.withDensityᵥ ν) s ≤
        ENNReal.ofReal (∫ x in s, l2Norm (n := n) (ν x) ∂μ) :=
    variationPre_withDensityᵥ_le_ofReal_integral_l2Norm (α := α) (n := n) μ ν
      hν_meas hνVec_int hν_int s
  -- Bound the integral by `μ s` using the a.e. bound `‖ν‖₂ ≤ 1`.
  have hInt_le :
      (∫ x in s, l2Norm (n := n) (ν x) ∂μ) ≤ (μ s).toReal := by
    have hnonneg :
        0 ≤ᵐ[μ.restrict s] fun x => l2Norm (n := n) (ν x) := by
      filter_upwards with x
      simp [l2Norm]
    have h1int : MeasureTheory.Integrable (fun _ : α => (1 : ℝ)) (μ.restrict s) :=
      integrable_const 1
    have hle :
        (fun x => l2Norm (n := n) (ν x)) ≤ᵐ[μ.restrict s] fun _ => (1 : ℝ) := by
      have := MeasureTheory.ae_restrict_of_ae (μ := μ) (s := s) hν_bound
      filter_upwards [this] with x hx
      exact hx
    have hInt_le' :
        (∫ x, l2Norm (n := n) (ν x) ∂(μ.restrict s)) ≤
          ∫ x, (1 : ℝ) ∂(μ.restrict s) := by
      refine MeasureTheory.integral_mono_of_nonneg hnonneg h1int hle
    simpa [MeasureTheory.integral_const, hs, MeasureTheory.Measure.real, Measure.restrict_apply] using hInt_le'
  have hμs : μ s ≠ ⊤ := by
    simp only [ne_eq, measure_ne_top, not_false_eq_true]
  have hnonnegμ : 0 ≤ (μ s).toReal := by simp only [ENNReal.toReal_nonneg]
  have hofReal_le : ENNReal.ofReal (∫ x in s, l2Norm (n := n) (ν x) ∂μ) ≤ μ s := by
    exact (ENNReal.ofReal_le_iff_le_toReal hμs).2 (le_trans hInt_le (le_rfl))
  simpa [htv] using hvar.trans hofReal_le

/-- If `ν` is `μ`-a.e. bounded by `C` in the explicit `l2Norm`, then the total variation of
`μ.withDensityᵥ ν` is dominated by the scaled measure `(ENNReal.ofReal C) • μ`. -/
theorem totalVariation_withDensityᵥ_le_smul_of_ae_l2Norm_le
    {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    (ν : α → (Fin n → ℝ))
    (C : ℝ)
    (hC : 0 ≤ C)
    (hν_meas : ∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) μ)
    (hνVec_int : MeasureTheory.Integrable ν μ)
    (hν_int : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ)
    (hν_bound : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ C) :
    totalVariation (α := α) (n := n) (μ.withDensityᵥ ν) ≤ (ENNReal.ofReal C) • μ := by
  classical
  refine MeasureTheory.Measure.le_iff.2 ?_
  intro s hs
  have htv :
      totalVariation (α := α) (n := n) (μ.withDensityᵥ ν) s =
        variationPre (α := α) (n := n) (μ.withDensityᵥ ν) s := by
    simpa using totalVariation_apply (α := α) (n := n) (v := μ.withDensityᵥ ν) s hs
  have hvar :
      variationPre (α := α) (n := n) (μ.withDensityᵥ ν) s ≤
        ENNReal.ofReal (∫ x in s, l2Norm (n := n) (ν x) ∂μ) :=
    variationPre_withDensityᵥ_le_ofReal_integral_l2Norm (α := α) (n := n) μ ν
      hν_meas hνVec_int hν_int s
  -- Bound the set integral by `C * (μ s).toReal` via the a.e. bound.
  have hInt_le :
      (∫ x in s, l2Norm (n := n) (ν x) ∂μ) ≤ C * (μ s).toReal := by
    have hnonneg :
        0 ≤ᵐ[μ.restrict s] fun x => l2Norm (n := n) (ν x) := by
      filter_upwards with x
      simp [l2Norm]
    have hCint : MeasureTheory.Integrable (fun _ : α => C) (μ.restrict s) :=
      integrable_const C
    have hle :
        (fun x => l2Norm (n := n) (ν x)) ≤ᵐ[μ.restrict s] fun _ => C := by
      have := MeasureTheory.ae_restrict_of_ae (μ := μ) (s := s) hν_bound
      filter_upwards [this] with x hx
      exact hx
    have hInt_le' :
        (∫ x, l2Norm (n := n) (ν x) ∂(μ.restrict s)) ≤ ∫ x, C ∂(μ.restrict s) := by
      refine MeasureTheory.integral_mono_of_nonneg hnonneg hCint hle
    have : (∫ x, C ∂(μ.restrict s)) = C * (μ s).toReal := by
      simp only [integral_const, Measure.real, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, smul_eq_mul,
        mul_comm]
    rw [this] at hInt_le'
    exact hInt_le'
  have hμs : μ s ≠ ⊤ := by
    simp only [ne_eq, measure_ne_top, not_false_eq_true]
  have hofReal_le :
      ENNReal.ofReal (∫ x in s, l2Norm (n := n) (ν x) ∂μ) ≤ (ENNReal.ofReal C) * μ s := by
    have hnonnegμ : 0 ≤ (μ s).toReal := by simp only [ENNReal.toReal_nonneg]
    have hmul_nonneg : 0 ≤ C * (μ s).toReal := mul_nonneg hC hnonnegμ
    have htoReal :
        (∫ x in s, l2Norm (n := n) (ν x) ∂μ) ≤ ((ENNReal.ofReal C) * μ s).toReal := by
      have htoReal_mul :
          ((ENNReal.ofReal C) * μ s).toReal = C * (μ s).toReal := by
        simp only [ENNReal.toReal_mul, hC, ENNReal.toReal_ofReal]
      simpa [htoReal_mul] using hInt_le
    exact (ENNReal.ofReal_le_iff_le_toReal (by
      exact ENNReal.mul_ne_top (by simp) hμs)).2 htoReal
  have : totalVariation (α := α) (n := n) (μ.withDensityᵥ ν) s ≤ (ENNReal.ofReal C) * μ s := by
    simpa [htv] using hvar.trans hofReal_le
  simpa [Measure.smul_apply, smul_eq_mul, mul_assoc] using this

/-- The variation on a measurable set dominates the norm of the vector measure on that set. -/
theorem normVec_le_variationPre
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v s i) ^ 2)) ≤ variationPre (n := n) v s := by
  classical
  by_cases hse : s = ∅
  · subst hse
    -- `variationPre ∅ = 0` and `v ∅ = 0`.
    simp [variationPre_empty]
  · unfold variationPre
    refine le_sSup ?_
    -- Use the one-part finpartition `{s}`.
    refine ⟨⟨Finpartition.indiscrete (a := s) hse, ?_⟩, ?_⟩
    · intro t ht
      have ht' : t = s := by
        simpa [Finpartition.indiscrete] using ht
      simpa [ht'] using hs
    · -- The sum over the unique part is exactly the desired norm.
      simp

/-- `totalVariation v s` dominates the norm of `v s` for measurable `s`. -/
theorem normVec_le_totalVariation
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v s i) ^ 2)) ≤ totalVariation (n := n) v s := by
  simpa [totalVariation_apply (n := n) v s hs] using (normVec_le_variationPre (n := n) v hs)

/-- A linear functional in a fixed direction `w` is dominated by total variation, provided
`‖w‖₂ ≤ 1`. This follows from the ℓ2 structure of `totalVariation` and is used in the sharp
domination of the boundary measure by the perimeter. -/
theorem ofReal_abs_sum_apply_mul_le_totalVariation
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) {s : Set α} (hs : MeasurableSet s)
    (w : Fin n → ℝ) (hw : l2Norm (n := n) w ≤ 1) :
    ENNReal.ofReal |∑ i : Fin n, (v s i) * (w i)| ≤ totalVariation (n := n) v s := by
  -- `|⟪v s, w⟫| ≤ ‖v s‖₂` (since `‖w‖₂ ≤ 1`), then `‖v s‖₂ ≤ |v| s`.
  have hle :
      |∑ i : Fin n, (v s i) * (w i)| ≤ Real.sqrt (∑ i : Fin n, (v s i) ^ 2) := by
    have h :=
      Gaussian.BV.abs_sum_mul_le_l2Norm (n := n) (v := fun i => v s i) (w := w) hw
    simpa [l2Norm] using h
  have hle' :
      ENNReal.ofReal |∑ i : Fin n, (v s i) * (w i)| ≤
        ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (v s i) ^ 2)) :=
    ENNReal.ofReal_le_ofReal hle
  exact hle'.trans (normVec_le_totalVariation (n := n) v hs)

/-!
## Domination from Euclidean dual bounds

A bound `sSup (l2DualSet (v t)) ≤ (μ t).toReal` on each measurable set controls
every partition sum and hence `totalVariation v`. The finite-measure hypothesis
permits conversion between `toReal` and `ENNReal` without introducing a dimension factor.
-/

/-- If `sSup (l2DualSet (v s)) ≤ (μ s).toReal` (that is, `‖v s‖₂ ≤ μ s`) on every measurable set
and `μ` is finite on measurable sets, then `totalVariation v ≤ μ`. -/
theorem totalVariation_le_of_forall_sSup_l2DualSet_le_toReal
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (μ : MeasureTheory.Measure α)
    (hμFinite : ∀ s : Set α, MeasurableSet s → μ s ≠ ⊤)
    (hbound :
      ∀ s : Set α, MeasurableSet s →
        sSup (Gaussian.BV.l2DualSet (n := n) (fun i : Fin n => v s i)) ≤ (μ s).toReal) :
    totalVariation (n := n) v ≤ μ := by
  classical
  -- It suffices to check measurable sets.
  refine MeasureTheory.Measure.le_iff.2 ?_
  intro s hs
  simp [totalVariation_apply (n := n) v s hs]
  rw [variationPre_eq_sSup_ofReal_sSup_l2DualSet (n := n) (v := v) (s := s)]
  refine sSup_le ?_
  intro r hr
  rcases hr with ⟨Q, rfl⟩
  -- Bound each part by `μ t`.
  have hpart :
      ∀ t : Set α, t ∈ Q.P.parts →
        ENNReal.ofReal (sSup (Gaussian.BV.l2DualSet (n := n) (fun i : Fin n => v t i))) ≤ μ t := by
    intro t ht
    have ht_meas : MeasurableSet t := Q.measurable t ht
    have htop : μ t ≠ ⊤ := hμFinite t ht_meas
    have hle_real : sSup (Gaussian.BV.l2DualSet (n := n) (fun i : Fin n => v t i)) ≤ (μ t).toReal :=
      hbound t ht_meas
    exact (ENNReal.ofReal_le_iff_le_toReal htop).2 hle_real
  have hsum_le :
      Q.P.parts.sum (fun t =>
        ENNReal.ofReal (sSup (Gaussian.BV.l2DualSet (n := n) (fun i : Fin n => v t i)))) ≤
        Q.P.parts.sum (fun t => μ t) := by
    refine Finset.sum_le_sum ?_
    intro t ht
    exact hpart t ht
  have hμsum : Q.P.parts.sum (fun t => μ t) = μ s := by
    exact Finpartition.measure_sum_parts_eq (μ := μ) (s := s) Q.P
      (fun t ht => Q.measurable t ht)
  exact hsum_le.trans (by simp only [hμsum, le_refl])

end VectorVariation

end

end Gaussian
