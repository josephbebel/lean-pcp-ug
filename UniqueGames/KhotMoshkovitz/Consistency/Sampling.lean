import UniqueGames.KhotMoshkovitz.Reduction
import Mathlib.Probability.ConditionalProbability

/-!
# The coordinate coupling of the Section 6 consistency test

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6.

The two-block consistency test queries two correlated standard Gaussian points `x` and `y`.
The protected coordinates `H = U'` are shared. Outside `H`, a coordinate of `x` outside
`I = [-s, s]` is copied to `y`, and a coordinate inside `I` is replaced by an independent sample
of the conditional Gaussian law on `I`.

This file defines that coupling (`twoBlockSampleLaw`, `twoBlockLeftQuery`,
`twoBlockRightQuery`), proves that both queries are standard Gaussian
(`twoBlockConsistency_marginals`), and disintegrates the Gaussian law along the random set `U`
of large coordinates (`gaussianMask_disintegration`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace UniqueGames.KhotMoshkovitz

noncomputable section

/-- `resampleInside s (x, y)` is `y` if `x ∈ s` and `x` otherwise: the coordinate `x` is replaced
by the independent sample `y` exactly when it lies in `s`. -/
def resampleInside {α : Type*} (s : Set α) (p : α × α) : α := by
  classical
  exact if p.1 ∈ s then p.2 else p.1

/-- Resampling inside `s` from the conditional law `μ(· | s)` preserves `μ`. The proof splits an
event into its parts inside and outside `s`. -/
theorem map_resampleInside {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Set α) (hs : MeasurableSet s) (hpos : μ s ≠ 0) :
    (μ.prod (cond μ s)).map (resampleInside s) = μ := by
  classical
  let := cond_isProbabilityMeasure (μ := μ) hpos
  have hm : Measurable (resampleInside s : α × α → α) :=
    Measurable.ite (hs.preimage measurable_fst) measurable_snd measurable_fst
  ext t ht
  rw [Measure.map_apply hm ht]
  have hpre : resampleInside s ⁻¹' t =
      (s ×ˢ t) ∪ ((t \ s) ×ˢ Set.univ) := by
    ext p
    by_cases hp : p.1 ∈ s <;> simp [resampleInside, hp]
  have hdis : Disjoint (s ×ˢ t) ((t \ s) ×ˢ Set.univ) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hq.1.2 hp.1
  rw [hpre, measure_union hdis ((ht.diff hs).prod MeasurableSet.univ),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_comm (μ s),
    cond_mul_eq_inter hs t μ, Set.inter_comm s t]
  exact measure_inter_add_sdiff t hs

/-- The law of the coupling: independent pairs `(x i, y i)` with `x i` standard Gaussian and `y i`
distributed as a standard Gaussian conditioned on `[-s, s]`. -/
def twoBlockSampleLaw (n : ℕ) (s : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ => (gaussianReal 0 1).prod (cond (gaussianReal 0 1) (Set.Icc (-s) s)))

/-- The first query `x`. -/
def twoBlockLeftQuery {n : ℕ} (z : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (z i).1

/-- The second query: `x i` on the protected coordinates `i ∈ H`, and
`resampleInside [-s, s] (x i, y i)` elsewhere. -/
def twoBlockRightQuery {n : ℕ} (H : Finset (Fin n)) (s : ℝ)
    (z : Fin n → ℝ × ℝ) : Fin n → ℝ :=
  fun i => if i ∈ H then (z i).1 else resampleInside (Set.Icc (-s) s) (z i)

/-- Both queries of the Section 6 coupling are standard Gaussian. The set of large coordinates
is random here (determined by `x`), not fixed in advance. -/
theorem twoBlockConsistency_marginals (n : ℕ) (H : Finset (Fin n)) {s : ℝ} (hs : 0 < s) :
    (twoBlockSampleLaw n s).map twoBlockLeftQuery = stdGaussianPi n ∧
    (twoBlockSampleLaw n s).map (twoBlockRightQuery H s) = stdGaussianPi n := by
  classical
  have hpos : gaussianReal 0 1 (Set.Icc (-s) s) ≠ 0 := by
    intro h
    have hvol := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  let := cond_isProbabilityMeasure (μ := gaussianReal 0 1) hpos
  have hm : Measurable (resampleInside (Set.Icc (-s) s) : ℝ × ℝ → ℝ) :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst) measurable_snd measurable_fst
  constructor
  · unfold twoBlockSampleLaw twoBlockLeftQuery stdGaussianPi
    rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
    simp
  · have hmH (i : Fin n) : Measurable
        (fun p : ℝ × ℝ => if i ∈ H then p.1 else resampleInside (Set.Icc (-s) s) p) := by
      by_cases hi : i ∈ H
      · simp only [ite_eq_left hi]
        exact measurable_fst
      · simp only [ite_eq_right hi]
        exact hm
    unfold twoBlockSampleLaw twoBlockRightQuery stdGaussianPi
    rw [Measure.pi_map_pi (fun i => (hmH i).aemeasurable)]
    congr 1
    funext i
    by_cases hi : i ∈ H
    · simp [hi]
    · simp only [ite_eq_right hi]
      exact map_resampleInside (gaussianReal 0 1) (Set.Icc (-s) s) measurableSet_Icc hpos

/-- The paper's random set `U`: coordinates outside the small interval. -/
def largeCoordinateMask {n : ℕ} (s : ℝ) (x : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => x i ∉ Set.Icc (-s) s)

/-- Disintegration of the standard Gaussian along the set `U` of large coordinates: restricted
to `{x | largeCoordinateMask s x = U}`, the Gaussian law is the probability of that mask, a
product of `γ(Iᶜ)` over `i ∈ U` and `γ(I)` over `i ∉ U`, times the product of the conditional
laws `γ(· | Iᶜ)` and `γ(· | I)`. Masks of probability zero give the zero measure. -/
theorem gaussianMask_disintegration (n : ℕ) (s : ℝ) (U : Finset (Fin n)) :
    (stdGaussianPi n).restrict {x | largeCoordinateMask s x = U} =
      (∏ i : Fin n, gaussianReal 0 1
        (if i ∈ U then (Set.Icc (-s) s)ᶜ else Set.Icc (-s) s)) •
      Measure.pi (fun i : Fin n => cond (gaussianReal 0 1)
        (if i ∈ U then (Set.Icc (-s) s)ᶜ else Set.Icc (-s) s)) := by
  classical
  let A : Fin n → Set ℝ := fun i =>
    if i ∈ U then (Set.Icc (-s) s)ᶜ else Set.Icc (-s) s
  have hA (i : Fin n) : MeasurableSet (A i) := by
    dsimp [A]
    split_ifs
    · exact measurableSet_Icc.compl
    · exact measurableSet_Icc
  have hfiber : {x : Fin n → ℝ | largeCoordinateMask s x = U} = Set.univ.pi A := by
    ext x
    simp only [Set.mem_ofPred_eq, largeCoordinateMask, Finset.ext_iff,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_pi, Set.mem_univ, forall_const]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ U <;> simp [A, hi]
  change (stdGaussianPi n).restrict {x | largeCoordinateMask s x = U} =
    (∏ i, gaussianReal 0 1 (A i)) • Measure.pi (fun i => cond (gaussianReal 0 1) (A i))
  rw [hfiber, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro T hT
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm, cond_mul_eq_inter (hA i) (T i) (gaussianReal 0 1),
    Measure.restrict_apply (hT i), Set.inter_comm]

end

end UniqueGames.KhotMoshkovitz
