import Invariance.Mossel.MIST.Pair.WeightedSmoothing
import Invariance.Mossel.Tensorization.MarkovPrefix
import Invariance.Mossel.TensorPrefix.Permutation
import Invariance.Mossel.GaussianThreshold.Independent
import Gaussian.Borell.StabilityBound

/-!
# Variance collapse on a finite prefix

This file contains the finite-dimensional argument behind `mossel_thm_MIST_paper` in
`Invariance.Mossel.MIST.Theorem` (Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation
of functions*, the "Majority is Stablest" type bound, MIST), in which the threshold `τ` is chosen
after the number `n` of coordinates is fixed. Once the low-degree cutoff is at least `n`, every
coefficient counts as low degree, so low-degree influences at most `τ` force variance at most
`n τ` for both functions. The product is then controlled by the finite Cauchy–Schwarz covariance
bound, and products of means lie between `stabThrMin₂` and `stabThrMax₂`. The resulting
threshold depends on `n`; the statement with a threshold uniform in `n` is in
`Invariance.Mossel.MIST.Final`.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/--
If the low-degree cutoff `d` is at least the number `n` of coordinates, the variance of `Q` is at
most the sum of its degree-`d` influences.
-/
theorem variance_le_sum_lowDegreeInfluence_of_fullCutoff
    {d : ℕ} (hd : n ≤ d) :
    Q.variance ≤ ∑ i : Fin n, Q.lowDegreeInfluence d i := by
  classical
  unfold variance lowDegreeInfluence
  calc
    (∑ σ : MultiIndex n m,
        if σ = zeroMultiIndex n m then 0 else Q.coeffSq σ)
        ≤
      ∑ σ : MultiIndex n m,
        ∑ i : Fin n,
          if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0 := by
        refine Finset.sum_le_sum ?_
        intro σ _hσ
        by_cases hzero : σ = zeroMultiIndex n m
        · simp [hzero, zeroMultiIndex]
        · have hdeg : Q.degree σ ≤ d := by
            have hcard : (Q.support σ).card ≤ n := by
              simpa [degree] using Finset.card_le_univ (Q.support σ)
            exact hcard.trans hd
          have hpos : 0 < Q.degree σ :=
            (Q.degree_pos_iff_ne_zeroMultiIndex σ).mpr hzero
          rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
          have hi_ne : σ i ≠ 0 := by
            simpa [support] using hi
          have hsingle :
              (if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0)
                ≤
              ∑ j : Fin n,
                if Q.degree σ ≤ d ∧ σ j ≠ 0 then Q.coeffSq σ else 0 := by
            let term : Fin n → ℝ :=
              fun j : Fin n =>
                if Q.degree σ ≤ d ∧ σ j ≠ 0 then Q.coeffSq σ else 0
            have hsingle' :
                term i ≤ ∑ j : Fin n, term j := by
              exact Finset.single_le_sum
                (s := (Finset.univ : Finset (Fin n))) (f := term)
                (fun j _hj => by
                  by_cases hterm : Q.degree σ ≤ d ∧ σ j ≠ 0
                  · dsimp [term]
                    rw [ite_eq_left hterm]
                    exact Q.coeffSq_nonneg σ
                  · dsimp [term]
                    rw [ite_eq_right hterm])
                (Finset.mem_univ i)
            simpa [term] using hsingle'
          have hterm :
              (if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0)
                = Q.coeffSq σ := by
            simp [hdeg, hi_ne]
          simpa [hzero, hterm] using hsingle
    _ =
      ∑ i : Fin n,
        ∑ σ : MultiIndex n m,
          if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0 := by
        rw [Finset.sum_comm]

/--
If `n ≤ d` and every degree-`d` influence of `Q` is at most `τ`, then the variance of `Q` is at
most `n τ`.
-/
theorem variance_le_card_mul_of_lowDegreeInfluence_le_fullCutoff
    {d : ℕ} {τ : ℝ} (hd : n ≤ d)
    (hsmall : ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ) :
    Q.variance ≤ (n : ℝ) * τ := by
  calc
    Q.variance ≤ ∑ i : Fin n, Q.lowDegreeInfluence d i :=
      Q.variance_le_sum_lowDegreeInfluence_of_fullCutoff hd
    _ ≤ ∑ _i : Fin n, τ :=
      Finset.sum_le_sum fun i _hi => hsmall i
    _ = (n : ℝ) * τ := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end MultilinearCoefficientModel

namespace FiniteProbabilityMass

universe u v

variable {Ω : Type u} [Fintype Ω]

/-- Finite variance is nonnegative. -/
theorem variance_nonneg (p : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    0 ≤ variance p f := by
  rw [variance_eq_avg_sq_sub_avg]
  exact p.avg_nonneg fun ω : Ω => sq_nonneg (f ω - p.avg f)

/-- Tensor-prefix weights are the recursive scalar prefix product. -/
theorem tensorPrefixMass_weight_eq_nonemptyTensorPrefixProduct
    (p : ℕ → FiniteProbabilityMass Ω) :
    ∀ n : ℕ,
      (tensorPrefixMass p n).weight =
        nonemptyTensorPrefixProduct (fun i : ℕ => (p i).weight) n
  | 0 => rfl
  | n + 1 => by
      funext x
      rcases x with ⟨x0, xtail⟩
      change
        (p 0).weight x0 *
            (tensorPrefixMass (fun i : ℕ => p (i + 1)) n).weight xtail =
          (p 0).weight x0 *
            nonemptyTensorPrefixProduct
              (fun i : ℕ => (p (i + 1)).weight) n xtail
      rw [tensorPrefixMass_weight_eq_nonemptyTensorPrefixProduct
        (fun i : ℕ => p (i + 1)) n]

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- The left marginal of the correlated tensor prefix is the tensor prefix of left marginals. -/
theorem pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass
    (p : ℕ → FiniteProbabilityMass (X × Y)) (n : ℕ)
    (f : NonemptyTensorPowerType X n → ℝ) :
    (marginalLeft (pairTensorPrefixMass p n)).avg f =
      (tensorPrefixMass (fun i : ℕ => marginalLeft (p i)) n).avg f := by
  unfold Probability.FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [congrFun (pairTensorPrefixMass_marginalLeft_weight p n) x]
  rw [congrFun
    (tensorPrefixMass_weight_eq_nonemptyTensorPrefixProduct
      (fun i : ℕ => marginalLeft (p i)) n) x]

/-- The right marginal of the correlated tensor prefix is the tensor prefix of right marginals. -/
theorem pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass
    (p : ℕ → FiniteProbabilityMass (X × Y)) (n : ℕ)
    (g : NonemptyTensorPowerType Y n → ℝ) :
    (marginalRight (pairTensorPrefixMass p n)).avg g =
      (tensorPrefixMass (fun i : ℕ => marginalRight (p i)) n).avg g := by
  unfold Probability.FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro y _hy
  rw [congrFun (pairTensorPrefixMass_marginalRight_weight p n) y]
  rw [congrFun
    (tensorPrefixMass_weight_eq_nonemptyTensorPrefixProduct
      (fun i : ℕ => marginalRight (p i)) n) y]

theorem pairTensorPrefixMass_marginalLeft_variance_eq_tensorPrefixMass
    (p : ℕ → FiniteProbabilityMass (X × Y)) (n : ℕ)
    (f : NonemptyTensorPowerType X n → ℝ) :
    variance (marginalLeft (pairTensorPrefixMass p n)) f =
      variance (tensorPrefixMass (fun i : ℕ => marginalLeft (p i)) n) f := by
  unfold variance Probability.FiniteProbabilityMass.secondMoment
  rw [pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass]
  rw [pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass]

theorem pairTensorPrefixMass_marginalRight_variance_eq_tensorPrefixMass
    (p : ℕ → FiniteProbabilityMass (X × Y)) (n : ℕ)
    (g : NonemptyTensorPowerType Y n → ℝ) :
    variance (marginalRight (pairTensorPrefixMass p n)) g =
      variance (tensorPrefixMass (fun i : ℕ => marginalRight (p i)) n) g := by
  unfold variance Probability.FiniteProbabilityMass.secondMoment
  rw [pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass]
  rw [pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass]

/--
Cauchy–Schwarz covariance bound for a distribution on `X × Y`:
`|E[f g] - E f · E g| ≤ √(Var f) √(Var g)`, with `f` and `g` evaluated on the two coordinates.
-/
theorem abs_pairAvg_sub_marginal_avg_mul_le_sqrt_variance_mul_sqrt_variance
    (p : FiniteProbabilityMass (X × Y)) (f : X → ℝ) (g : Y → ℝ) :
    |pairAvg p f g - (marginalLeft p).avg f * (marginalRight p).avg g|
      ≤
    Real.sqrt (variance (marginalLeft p) f) *
      Real.sqrt (variance (marginalRight p) g) := by
  let μ := (marginalLeft p).avg f
  let ν := (marginalRight p).avg g
  let fc : X → ℝ := fun x => f x - μ
  let gc : Y → ℝ := fun y => g y - ν
  have hcenter :
      pairAvg p fc gc = pairAvg p f g - μ * ν := by
    unfold pairAvg fc gc μ ν
    unfold Probability.FiniteProbabilityMass.avg
    have hleftSum :
        (∑ xy : X × Y, p.weight xy * f xy.1) =
          (marginalLeft p).avg f := by
      simpa [Probability.FiniteProbabilityMass.avg] using
        (marginalLeft_avg p f).symm
    have hrightSum :
        (∑ xy : X × Y, p.weight xy * g xy.2) =
          (marginalRight p).avg g := by
      simpa [Probability.FiniteProbabilityMass.avg] using
        (marginalRight_avg p g).symm
    calc
      (∑ xy : X × Y,
          p.weight xy *
            ((f xy.1 - (marginalLeft p).avg f) *
              (g xy.2 - (marginalRight p).avg g)))
          =
        ∑ xy : X × Y,
          (p.weight xy * (f xy.1 * g xy.2) -
            (marginalRight p).avg g * (p.weight xy * f xy.1) -
            (marginalLeft p).avg f * (p.weight xy * g xy.2) +
            ((marginalLeft p).avg f * (marginalRight p).avg g) *
              p.weight xy) := by
          refine Finset.sum_congr rfl ?_
          intro xy _hxy
          ring
      _ =
        (∑ xy : X × Y, p.weight xy * (f xy.1 * g xy.2)) -
          (marginalRight p).avg g *
            (∑ xy : X × Y, p.weight xy * f xy.1) -
          (marginalLeft p).avg f *
            (∑ xy : X × Y, p.weight xy * g xy.2) +
          (marginalLeft p).avg f * (marginalRight p).avg g *
            (∑ xy : X × Y, p.weight xy) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ =
        (∑ xy : X × Y, p.weight xy * (f xy.1 * g xy.2)) -
          (marginalLeft p).avg f * (marginalRight p).avg g := by
          rw [p.total]
          rw [hleftSum, hrightSum]
          ring
  have hleftSecond :
      p.secondMoment (fun xy : X × Y => fc xy.1) =
        variance (marginalLeft p) f := by
    unfold Probability.FiniteProbabilityMass.secondMoment fc μ
    rw [← marginalLeft_avg p
      (fun x : X => (f x - (marginalLeft p).avg f) ^ (2 : ℕ))]
    rw [variance_eq_avg_sq_sub_avg]
  have hrightSecond :
      p.secondMoment (fun xy : X × Y => gc xy.2) =
        variance (marginalRight p) g := by
    unfold Probability.FiniteProbabilityMass.secondMoment gc ν
    rw [← marginalRight_avg p
      (fun y : Y => (g y - (marginalRight p).avg g) ^ (2 : ℕ))]
    rw [variance_eq_avg_sq_sub_avg]
  have hcs :=
    p.abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      (fun xy : X × Y => fc xy.1) (fun xy : X × Y => gc xy.2)
  have hcs' :
      |pairAvg p fc gc|
        ≤ Real.sqrt (variance (marginalLeft p) f) *
          Real.sqrt (variance (marginalRight p) g) := by
    simpa [pairAvg, hleftSecond, hrightSecond] using hcs
  rw [hcenter] at hcs'
  simpa [μ, ν] using hcs'

end FiniteProbabilityMass

/-- For `μ, ν ∈ [0,1]` and `0 ≤ ρ < 1`, `μ ν ≤ stabThrMax₂ ρ μ ν`. -/
theorem mul_le_stabThrMax₂_of_Icc_closed
    {ρ μ ν : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    μ * ν ≤ stabThrMax₂ ρ μ ν := by
  by_cases hρzero : ρ = 0
  · rw [hρzero, stabThrMax₂_zero hμ hν]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρzero)
    simpa [stabThrMax₂] using
      Gaussian.mul_le_borellJ_of_Icc μ ν ρ hμ hν ⟨hρpos, hρ1⟩

/-- For `μ, ν ∈ [0,1]` and `0 ≤ ρ < 1`, `stabThrMin₂ ρ μ ν ≤ μ ν`. -/
theorem stabThrMin₂_le_mul_of_Icc_closed
    {ρ μ ν : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    stabThrMin₂ ρ μ ν ≤ μ * ν := by
  by_cases hρzero : ρ = 0
  · rw [hρzero, stabThrMin₂_zero hμ hν]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρzero)
    have hcomp : 0 ≤ 1 - ν ∧ 1 - ν ≤ 1 := by
      constructor <;> linarith
    have hprod :
        μ * (1 - ν) ≤ borellJ μ (1 - ν) ρ :=
      Gaussian.mul_le_borellJ_of_Icc μ (1 - ν) ρ hμ hcomp ⟨hρpos, hρ1⟩
    unfold stabThrMin₂
    linarith

end

end Invariance.Mossel
