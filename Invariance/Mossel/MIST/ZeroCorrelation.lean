import Invariance.Mossel.MIST.Uniform

/-!
# The case `ρ = 0` of Theorem 6.3

This file proves the case `ρ = 0` of Theorem 6.3 of Mossel, "Gaussian bounds for noise
correlation of functions" (a Majority Is Stablest type bound, abbreviated MIST in Lean names),
with the quantifier order of `Invariance.Mossel.MIST.Uniform`: the low-influence threshold is
chosen before the product length. It then combines this case with the case `0 < ρ < 1` into
`mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix`, covering `0 ≤ ρ < 1`.

The proof of the case `ρ = 0` is exact. Applying the hypothesis of zero maximal correlation to
centered singleton indicators shows that each coordinate law is the product of its marginals.
Independence tensorizes over the finite product, so `E[f g] = E[f] E[g]`, and at `ρ = 0` both
Gaussian benchmarks `stabThrMax₂ 0 μ ν` and `stabThrMin₂ 0 μ ν` equal `μ ν`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/-- Every atom of a finite probability mass has weight at most one. -/
theorem finiteProbabilityMass_weight_le_one
    (prob : FiniteProbabilityMass Ω) (ω : Ω) :
    prob.weight ω ≤ 1 := by
  have hle : prob.weight ω ≤ ∑ x : Ω, prob.weight x :=
    Finset.single_le_sum (fun x _hx => prob.nonneg x) (Finset.mem_univ ω)
  rw [prob.total] at hle
  exact hle

variable [DecidableEq Ω]

/-- The expectation of a singleton indicator is the atom weight. -/
theorem avg_singletonIndicator_eq_weight
    (prob : FiniteProbabilityMass Ω) (a : Ω) :
    prob.avg (fun b : Ω => if b = a then (1 : ℝ) else 0) =
      prob.weight a := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ b : Ω, prob.weight b * (if b = a then (1 : ℝ) else 0))
        = ∑ b : Ω, if b = a then prob.weight b else 0 := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases h : b = a <;> simp [h]
    _ = prob.weight a := by
        simp [Finset.sum_ite_eq']

/--
The centered singleton indicator `1_{b = a} - P(a)` has second moment at most one, so it is an
admissible test function in `maxCorrelationAtMost`.
-/
theorem secondMoment_centered_singletonIndicator_le_one
    (prob : FiniteProbabilityMass Ω) (a : Ω) :
    prob.secondMoment
        (fun b : Ω => (if b = a then (1 : ℝ) else 0) - prob.weight a)
      ≤ 1 := by
  have hpoint : ∀ b : Ω,
      ((if b = a then (1 : ℝ) else 0) - prob.weight a) ^ (2 : ℕ) ≤ 1 := by
    intro b
    have hw0 : 0 ≤ prob.weight a := prob.nonneg a
    have hw1 : prob.weight a ≤ 1 := finiteProbabilityMass_weight_le_one prob a
    by_cases h : b = a
    · have hnonneg : 0 ≤ 1 - prob.weight a := by linarith
      have hle : 1 - prob.weight a ≤ 1 := by linarith
      simp [h, abs_of_nonneg hnonneg, hle]
    · have hle_abs : |prob.weight a| ≤ 1 := by
        rw [abs_of_nonneg hw0]
        exact hw1
      simpa [h, abs_neg] using hle_abs
  calc
    prob.secondMoment
        (fun b : Ω => (if b = a then (1 : ℝ) else 0) - prob.weight a)
        = prob.avg
            (fun b : Ω =>
              ((if b = a then (1 : ℝ) else 0) - prob.weight a) ^ (2 : ℕ)) := by
        rfl
    _ ≤ prob.avg (fun _ : Ω => (1 : ℝ)) := by
        exact prob.avg_le_of_pointwise hpoint
    _ = 1 := by
        exact prob.avg_const 1

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Bilinear expansion of `E[(f - a)(g - b)]` for a left function `f` and a right function `g`
under a joint law on `X × Y`. -/
theorem pairAvg_sub_const_sub_const
    (prob : FiniteProbabilityMass (X × Y)) (f : X → ℝ) (g : Y → ℝ)
    (a b : ℝ) :
    pairAvg prob (fun x => f x - a) (fun y => g y - b) =
      pairAvg prob f g - a * (marginalRight prob).avg g -
        b * (marginalLeft prob).avg f + a * b := by
  unfold pairAvg Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  simp only [marginalLeft, marginalRight]
  let first : X → Y → ℝ := fun x y => prob.weight (x, y) * (f x * g y)
  let right : X → Y → ℝ := fun x y => prob.weight (x, y) * (a * g y)
  let left : X → Y → ℝ := fun x y => prob.weight (x, y) * (b * f x)
  let const : X → Y → ℝ := fun x y => prob.weight (x, y) * (a * b)
  have hpoint : ∀ x y,
      prob.weight (x, y) * ((f x - a) * (g y - b)) =
        first x y - right x y - left x y + const x y := by
    intro x y
    dsimp [first, right, left, const]
    ring
  calc
    (∑ x : X, ∑ y : Y, prob.weight (x, y) * ((f x - a) * (g y - b)))
        = ∑ x : X, ∑ y : Y,
            (first x y - right x y - left x y + const x y) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        refine Finset.sum_congr rfl ?_
        intro y _hy
        exact hpoint x y
    _ = (∑ x : X, ∑ y : Y, first x y) -
          (∑ x : X, ∑ y : Y, right x y) -
          (∑ x : X, ∑ y : Y, left x y) +
          (∑ x : X, ∑ y : Y, const x y) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ x : X, ∑ y : Y, prob.weight (x, y) * (f x * g y)) -
          a * (∑ y : Y, (∑ x : X, prob.weight (x, y)) * g y) -
          b * (∑ x : X, (∑ y : Y, prob.weight (x, y)) * f x) +
          a * b := by
        have hright : (∑ x : X, ∑ y : Y, right x y) =
            a * (∑ y : Y, (∑ x : X, prob.weight (x, y)) * g y) := by
          dsimp [right]
          rw [Finset.sum_comm]
          calc
            (∑ y : Y, ∑ x : X, prob.weight (x, y) * (a * g y))
                = ∑ y : Y, a * ((∑ x : X, prob.weight (x, y)) * g y) := by
                refine Finset.sum_congr rfl ?_
                intro y _hy
                rw [← Finset.sum_mul]
                ring
            _ = a * (∑ y : Y, (∑ x : X, prob.weight (x, y)) * g y) := by
                rw [Finset.mul_sum]
        have hleft : (∑ x : X, ∑ y : Y, left x y) =
            b * (∑ x : X, (∑ y : Y, prob.weight (x, y)) * f x) := by
          dsimp [left]
          calc
            (∑ x : X, ∑ y : Y, prob.weight (x, y) * (b * f x))
                = ∑ x : X, b * ((∑ y : Y, prob.weight (x, y)) * f x) := by
                refine Finset.sum_congr rfl ?_
                intro x _hx
                rw [← Finset.sum_mul]
                ring
            _ = b * (∑ x : X, (∑ y : Y, prob.weight (x, y)) * f x) := by
                rw [Finset.mul_sum]
        have hconst : (∑ x : X, ∑ y : Y, const x y) = a * b := by
          dsimp [const]
          have hprod :
              (∑ x : X, ∑ y : Y, prob.weight (x, y) * (a * b)) =
                ∑ p : X × Y, prob.weight p * (a * b) := by
            exact
              (Fintype.sum_prod_type
                (f := fun p : X × Y => prob.weight p * (a * b))).symm
          rw [hprod]
          rw [← Finset.sum_mul]
          rw [prob.total]
          ring
        dsimp [first] at *
        rw [hright, hleft, hconst]

variable [DecidableEq X] [DecidableEq Y]

/-- The pair average of two singleton indicators is the joint atom weight. -/
theorem pairAvg_singletonIndicators_eq_weight
    (prob : FiniteProbabilityMass (X × Y)) (x : X) (y : Y) :
    pairAvg prob (fun x' => if x' = x then (1 : ℝ) else 0)
        (fun y' => if y' = y then (1 : ℝ) else 0) =
      prob.weight (x, y) := by
  unfold pairAvg Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq']

/--
Centered singleton tests compute the difference between a joint atom and the
product of its marginal atom weights.
-/
theorem pairAvg_centered_singletonIndicators_eq_atom_sub_marginal_mul
    (prob : FiniteProbabilityMass (X × Y)) (x : X) (y : Y) :
    pairAvg prob
        (fun x' : X =>
          (if x' = x then (1 : ℝ) else 0) - (marginalLeft prob).weight x)
        (fun y' : Y =>
          (if y' = y then (1 : ℝ) else 0) - (marginalRight prob).weight y)
      =
      prob.weight (x, y) -
        (marginalLeft prob).weight x * (marginalRight prob).weight y := by
  rw [pairAvg_sub_const_sub_const]
  rw [pairAvg_singletonIndicators_eq_weight]
  rw [avg_singletonIndicator_eq_weight]
  rw [avg_singletonIndicator_eq_weight]
  ring

/--
A joint law on `X × Y` with maximal correlation at most `0` is the product of its marginals.
-/
theorem pairwiseIndependent_of_maxCorrelationAtMost_zero
    {prob : FiniteProbabilityMass (X × Y)}
    (hprob : maxCorrelationAtMost prob 0) :
    pairwiseIndependent prob := by
  intro x y
  let fx : X → ℝ :=
    fun x' => (if x' = x then (1 : ℝ) else 0) - (marginalLeft prob).weight x
  let gy : Y → ℝ :=
    fun y' => (if y' = y then (1 : ℝ) else 0) - (marginalRight prob).weight y
  have hfx_mean : (marginalLeft prob).avg fx = 0 := by
    dsimp [fx]
    rw [Probability.FiniteProbabilityMass.avg_sub_const]
    rw [avg_singletonIndicator_eq_weight]
    ring
  have hgy_mean : (marginalRight prob).avg gy = 0 := by
    dsimp [gy]
    rw [Probability.FiniteProbabilityMass.avg_sub_const]
    rw [avg_singletonIndicator_eq_weight]
    ring
  have hfx_second : (marginalLeft prob).secondMoment fx ≤ 1 := by
    simpa [fx] using
      secondMoment_centered_singletonIndicator_le_one (marginalLeft prob) x
  have hgy_second : (marginalRight prob).secondMoment gy ≤ 1 := by
    simpa [gy] using
      secondMoment_centered_singletonIndicator_le_one (marginalRight prob) y
  have hcorr_abs : |pairAvg prob fx gy| ≤ 0 :=
    hprob fx gy hfx_mean hgy_mean hfx_second hgy_second
  have hcorr_zero : pairAvg prob fx gy = 0 := by
    have hnonneg : 0 ≤ |pairAvg prob fx gy| := abs_nonneg _
    have habs : |pairAvg prob fx gy| = 0 := le_antisymm hcorr_abs hnonneg
    exact abs_eq_zero.mp habs
  have hident :=
    pairAvg_centered_singletonIndicators_eq_atom_sub_marginal_mul prob x y
  dsimp [fx, gy] at hcorr_zero
  rw [hident] at hcorr_zero
  linarith

variable {X₁ Y₁ X₂ Y₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

/-- If two joint laws are each products of their marginals, so is their tensor product. -/
theorem pairwiseIndependent_pairTensorMass
    {prob : FiniteProbabilityMass (X₁ × Y₁)}
    {coord : FiniteProbabilityMass (X₂ × Y₂)}
    (hprob : pairwiseIndependent prob)
    (hcoord : pairwiseIndependent coord) :
    pairwiseIndependent (pairTensorMass prob coord) := by
  intro x y
  rw [pairTensorMass_weight]
  rw [pairTensorMass_marginalLeft_weight]
  rw [pairTensorMass_marginalRight_weight]
  rw [hprob x.1 y.1]
  rw [hcoord x.2 y.2]
  ring

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- If every coordinate law `seq i` is the product of its marginals, so is the law of every
nonempty finite prefix product. -/
theorem pairwiseIndependent_pairTensorPrefixMass
    (seq : ℕ → FiniteProbabilityMass (X × Y))
    (hseq : ∀ i : ℕ, pairwiseIndependent (seq i)) :
    ∀ n : ℕ, pairwiseIndependent (pairTensorPrefixMass seq n)
  | 0 => hseq 0
  | n + 1 => by
      exact pairwiseIndependent_pairTensorMass
        (hseq 0)
        (pairwiseIndependent_pairTensorPrefixMass
          (fun i : ℕ => seq (i + 1)) (fun i => hseq (i + 1)) n)

end FiniteProbabilityMass

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {m : ℕ}

/--
The case `ρ = 0` of Theorem 6.3, in the uniform-prefix form: if every coordinate law has maximal
correlation `0`, then for every `ε > 0` there is `τ ∈ (0, 1/2)` (namely `τ = 1/4`) such that the
two-sided bound holds for every product length and every pair of `[0,1]`-valued functions with
low-degree influences at most `τ`. The influence hypothesis is not used: the prefix law is a
product law, so `E[f g] = E[f] E[g]` exactly.
-/
theorem mossel_thm_MIST_paper_zero_uniformPrefix
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ε : ℝ}
    (hε : 0 < ε)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) 0) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      MistPaperUniformTwoFunctionConclusion PXY EX EY α 0 ε τ := by
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  intro N f g hfg _hInf
  let prob := mistPaperPairSource PXY N
  let μ := (FiniteProbabilityMass.marginalLeft prob).avg f
  let ν := (FiniteProbabilityMass.marginalRight prob).avg g
  have hprefix :
      FiniteProbabilityMass.pairwiseIndependent prob := by
    simpa [prob, mistPaperPairSource] using
      FiniteProbabilityMass.pairwiseIndependent_pairTensorPrefixMass
        PXY
        (fun i : ℕ =>
          FiniteProbabilityMass.pairwiseIndependent_of_maxCorrelationAtMost_zero
            (hmax i))
        N
  have hpair :
      FiniteProbabilityMass.pairAvg prob f g = μ * ν := by
    simpa [μ, ν] using
      FiniteProbabilityMass.pairAvg_eq_mul_marginal_avgs_of_pairwiseIndependent
        hprefix f g
  have hμ : 0 ≤ μ ∧ μ ≤ 1 := by
    simpa [μ] using
      FiniteProbabilityMass.avg_mem_Icc
        (FiniteProbabilityMass.marginalLeft prob) f hfg.1
  have hν : 0 ≤ ν ∧ ν ≤ 1 := by
    simpa [ν] using
      FiniteProbabilityMass.avg_mem_Icc
        (FiniteProbabilityMass.marginalRight prob) g hfg.2
  have hmax0 : stabThrMax₂ 0 μ ν = μ * ν :=
    stabThrMax₂_zero hμ hν
  have hmin0 : stabThrMin₂ 0 μ ν = μ * ν :=
    stabThrMin₂_zero hμ hν
  constructor
  · rw [hpair, hmin0]
    linarith
  · rw [hpair, hmax0]
    linarith

/--
Theorem 6.3 in the uniform-prefix form for `0 ≤ ρ < 1`: if every coordinate law has nonzero atoms
of mass at least `α ∈ (0, 1/2]` and maximal correlation at most `ρ`, then for every `ε > 0` there
is `τ ∈ (0, 1/2)` such that `MistPaperUniformTwoFunctionConclusion` holds.

For `0 < ρ` this is `mossel_thm_MIST_paper_orderedHybrid_finiteAtom_pos_uniformPrefix`; for
`ρ = 0` it is `mossel_thm_MIST_paper_zero_uniformPrefix`.
-/
theorem mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ρ ε : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hε : 0 < ε)
    (hatom : ∀ i : ℕ,
      FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ := by
  by_cases hρpos : 0 < ρ
  · exact
      mossel_thm_MIST_paper_orderedHybrid_finiteAtom_pos_uniformPrefix
        PXY EX EY hα0 hαhalf ⟨hρpos, hρ1⟩ hε hatom hmax
  · have hρeq : ρ = 0 := le_antisymm (le_of_not_gt hρpos) hρ0
    subst ρ
    exact mossel_thm_MIST_paper_zero_uniformPrefix PXY EX EY hε hmax

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
