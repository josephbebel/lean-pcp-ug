import Invariance.Mossel.MIST.Recursive.Iteration
import Gaussian.Bivariate.ZeroRectangle

/-!
# The independent case of the Gaussian threshold bounds

The zero-correlation case of the Gaussian threshold benchmarks of Mossel, *Gaussian bounds for
noise correlation of functions*, used in Theorem 1.14 and Theorem 6.6: when the Gaussian
coordinates are independent, the recursive threshold benchmark is exactly the product of the
coordinate means. The file also proves the matching finite statement: approximate pairwise
independence of every recursive split gives an approximate product formula for a list of bounded
observables.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators


noncomputable section

/-- At zero correlation, the two-function upper threshold is the product of means. -/
theorem stabThrMax₂_zero
    {μ ν : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    stabThrMax₂ 0 μ ν = μ * ν := by
  by_cases hμ0 : μ = 0
  · subst μ
    simp [stabThrMax₂, borellJ]
  by_cases hν0 : ν = 0
  · subst ν
    simp [stabThrMax₂, borellJ]
  by_cases hμ1 : μ = 1
  · subst μ
    by_cases hν1 : ν = 1
    · subst ν
      norm_num [stabThrMax₂, borellJ]
    · have hlow : ¬ ((1 : ℝ) ≤ 0 ∨ ν ≤ 0) := by
        intro h
        rcases h with h | h
        · norm_num at h
        · exact hν0 (le_antisymm hν.1 h).symm
      have hcorner : ¬ ((1 : ℝ) ≥ 1 ∧ ν ≥ 1) := by
        intro h
        exact hν1 (le_antisymm hν.2 h.2)
      unfold stabThrMax₂ borellJ
      rw [ite_eq_right hlow]
      rw [ite_eq_right hcorner]
      rw [ite_eq_left (by norm_num : (1 : ℝ) ≥ 1)]
      ring
  by_cases hν1 : ν = 1
  · subst ν
    have hlow : ¬ (μ ≤ 0 ∨ (1 : ℝ) ≤ 0) := by
      intro h
      rcases h with h | h
      · exact hμ0 (le_antisymm hμ.1 h).symm
      · norm_num at h
    have hcorner : ¬ (μ ≥ 1 ∧ (1 : ℝ) ≥ 1) := by
      intro h
      exact hμ1 (le_antisymm hμ.2 h.1)
    have hμ_not_one : ¬ μ ≥ 1 := by
      intro h
      exact hμ1 (le_antisymm hμ.2 h)
    unfold stabThrMax₂ borellJ
    rw [ite_eq_right hlow]
    rw [ite_eq_right hcorner]
    rw [ite_eq_right hμ_not_one]
    rw [ite_eq_left (by norm_num : (1 : ℝ) ≥ 1)]
    ring
  have hμpos : 0 < μ := lt_of_le_of_ne hμ.1 (Ne.symm hμ0)
  have hνpos : 0 < ν := lt_of_le_of_ne hν.1 (Ne.symm hν0)
  have hμlt : μ < 1 := lt_of_le_of_ne hμ.2 hμ1
  have hνlt : ν < 1 := lt_of_le_of_ne hν.2 hν1
  have hlow : ¬ (μ ≤ 0 ∨ ν ≤ 0) := by
    intro h
    rcases h with h | h <;> linarith
  have hcorner : ¬ (μ ≥ 1 ∧ ν ≥ 1) := by
    intro h
    linarith
  have hμ_not_one : ¬ μ ≥ 1 := by
    intro h
    linarith
  have hν_not_one : ¬ ν ≥ 1 := by
    intro h
    linarith
  unfold stabThrMax₂ borellJ
  rw [ite_eq_right hlow]
  rw [ite_eq_right hcorner]
  rw [ite_eq_right hμ_not_one]
  rw [ite_eq_right hν_not_one]
  rw [bivariateGaussian_zero_rectangle]
  rw [stdNormalQuantile_spec μ hμpos hμlt]
  rw [stdNormalQuantile_spec ν hνpos hνlt]

/-- At zero correlation, the two-function lower threshold is the product of means. -/
theorem stabThrMin₂_zero
    {μ ν : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    stabThrMin₂ 0 μ ν = μ * ν := by
  have hcomp : 0 ≤ 1 - ν ∧ 1 - ν ≤ 1 := by
    constructor <;> linarith
  have hJ :
      borellJ μ (1 - ν) 0 = μ * (1 - ν) := by
    simpa [stabThrMax₂] using
      (stabThrMax₂_zero (μ := μ) (ν := 1 - ν) hμ hcomp)
  rw [stabThrMin₂, hJ]
  ring

/-- Products of `[0,1]` list entries still lie in `[0,1]`. -/
theorem list_prod_mem_Icc :
    ∀ (μs : List ℝ), (∀ μ ∈ μs, 0 ≤ μ ∧ μ ≤ 1) →
      0 ≤ μs.prod ∧ μs.prod ≤ 1
  | [], _hμ => by
      simp
  | μ :: μs, hμ => by
      have hhead : 0 ≤ μ ∧ μ ≤ 1 := hμ μ (by simp)
      have htail : 0 ≤ μs.prod ∧ μs.prod ≤ 1 :=
        list_prod_mem_Icc μs (fun ν hν => hμ ν (by simp [hν]))
      constructor
      · simp [List.prod_cons, mul_nonneg hhead.1 htail.1]
      · rw [List.prod_cons]
        calc
          _ ≤ 1 * μs.prod := mul_le_mul_of_nonneg_right hhead.2 htail.1
          _ ≤ 1 := by simpa using htail.2

/--
The recursive upper Gaussian threshold with all zero correlations is exactly
the product of the means.
-/
theorem stabThrMaxList_zero_eq_prod :
    ∀ (ρs μs : List ℝ),
      ρs.length + 1 = μs.length →
      (∀ ρ ∈ ρs, ρ = 0) →
      (∀ μ ∈ μs, 0 ≤ μ ∧ μ ≤ 1) →
      stabThrMaxList ρs μs = μs.prod
  | [], μs, hlen, _hρ, _hμ => by
      cases μs with
      | nil =>
          simp at hlen
      | cons μ μs =>
          cases μs with
          | nil =>
              simp [stabThrMaxList]
          | cons ν μs =>
              simp at hlen
  | ρ :: ρs, μs, hlen, hρ, hμ => by
      cases μs with
      | nil =>
          simp at hlen
      | cons μ μs =>
          have hρ_zero : ρ = 0 := hρ ρ (by simp)
          have htail_len : ρs.length + 1 = μs.length := by
            simp at hlen
            exact hlen
          have htail_zero : ∀ ρ' ∈ ρs, ρ' = 0 := by
            intro ρ' hρ'
            exact hρ ρ' (by simp [hρ'])
          have htail_mem : ∀ ν ∈ μs, 0 ≤ ν ∧ ν ≤ 1 := by
            intro ν hν
            exact hμ ν (by simp [hν])
          have htail :
              stabThrMaxList ρs μs = μs.prod :=
            stabThrMaxList_zero_eq_prod ρs μs htail_len htail_zero htail_mem
          have hhead : 0 ≤ μ ∧ μ ≤ 1 := hμ μ (by simp)
          have hprod_range : 0 ≤ μs.prod ∧ μs.prod ≤ 1 :=
            list_prod_mem_Icc μs htail_mem
          calc
            stabThrMaxList (ρ :: ρs) (μ :: μs)
                = stabThrMax₂ ρ μ (stabThrMaxList ρs μs) := by
                  simp [stabThrMaxList]
            _ = stabThrMax₂ 0 μ μs.prod := by
                  rw [hρ_zero, htail]
            _ = μ * μs.prod :=
                  stabThrMax₂_zero hhead hprod_range
            _ = (μ :: μs).prod := by
                  simp [List.prod_cons]

/--
The recursive lower Gaussian threshold with all zero correlations is exactly
the product of the means.
-/
theorem stabThrMinList_zero_eq_prod :
    ∀ (ρs μs : List ℝ),
      ρs.length + 1 = μs.length →
      (∀ ρ ∈ ρs, ρ = 0) →
      (∀ μ ∈ μs, 0 ≤ μ ∧ μ ≤ 1) →
      stabThrMinList ρs μs = μs.prod
  | [], μs, hlen, _hρ, _hμ => by
      cases μs with
      | nil =>
          simp at hlen
      | cons μ μs =>
          cases μs with
          | nil =>
              simp [stabThrMinList]
          | cons ν μs =>
              simp at hlen
  | ρ :: ρs, μs, hlen, hρ, hμ => by
      cases μs with
      | nil =>
          simp at hlen
      | cons μ μs =>
          have hρ_zero : ρ = 0 := hρ ρ (by simp)
          have htail_len : ρs.length + 1 = μs.length := by
            simp at hlen
            exact hlen
          have htail_zero : ∀ ρ' ∈ ρs, ρ' = 0 := by
            intro ρ' hρ'
            exact hρ ρ' (by simp [hρ'])
          have htail_mem : ∀ ν ∈ μs, 0 ≤ ν ∧ ν ≤ 1 := by
            intro ν hν
            exact hμ ν (by simp [hν])
          have htail :
              stabThrMinList ρs μs = μs.prod :=
            stabThrMinList_zero_eq_prod ρs μs htail_len htail_zero htail_mem
          have hhead : 0 ≤ μ ∧ μ ≤ 1 := hμ μ (by simp)
          have hprod_range : 0 ≤ μs.prod ∧ μs.prod ≤ 1 :=
            list_prod_mem_Icc μs htail_mem
          calc
            stabThrMinList (ρ :: ρs) (μ :: μs)
                = stabThrMin₂ ρ μ (stabThrMinList ρs μs) := by
                  simp [stabThrMinList]
            _ = stabThrMin₂ 0 μ μs.prod := by
                  rw [hρ_zero, htail]
            _ = μ * μs.prod :=
                  stabThrMin₂_zero hhead hprod_range
            _ = (μ :: μs).prod := by
                  simp [List.prod_cons]

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Two-function approximate independence bounds for bounded observables: for all `f, g` with values
in `[0,1]`, `E[f g]` is within `ε` of `E[f] E[g]`. This is the finite statement used in the
independent case of Theorems 1.14 and 6.6 of Mossel's paper.

This is a strong hypothesis on `p` itself: taking `g = f` shows that every `[0,1]`-valued `f` has
variance at most `ε`, so it holds only when `p` is close to a point mass.
-/
structure TwoFunctionIndependentProductBounds
    (p : Probability.FiniteProbabilityMass Ω) (ε : ℝ) : Prop where
  upper :
    ∀ (f g : Ω → ℝ),
      (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
      (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
      p.avg (fun ω : Ω => f ω * g ω)
        ≤ p.avg f * p.avg g + ε
  lower :
    ∀ (f g : Ω → ℝ),
      (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
      (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
      p.avg f * p.avg g - ε
        ≤ p.avg (fun ω : Ω => f ω * g ω)

/--
The independent case of the recursive Majority is Stablest argument. Approximate pairwise
independence of every split gives an approximate product formula for the whole list, with one
copy of the two-function error per recursive split.
-/
theorem listPointwiseProduct_twoSided_of_independentProductBounds
    (p : Probability.FiniteProbabilityMass Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : List (Ω → ℝ))
    (hF : listFunctionsMemIcc F)
    (H : TwoFunctionIndependentProductBounds p ε) :
    (listMeans p F).prod - ((F.length - 1 : ℕ) : ℝ) * ε
        ≤ p.avg (listPointwiseProduct F) ∧
      p.avg (listPointwiseProduct F)
        ≤ (listMeans p F).prod + ((F.length - 1 : ℕ) : ℝ) * ε := by
  induction F with
  | nil =>
      have hprod :
          listPointwiseProduct ([] : List (Ω → ℝ)) = fun _ : Ω => 1 := by
        funext ω
        simp [listPointwiseProduct]
      rw [hprod, Probability.FiniteProbabilityMass.avg_const]
      simp [listMeans]
  | cons f Fs ih =>
      rcases hF with ⟨hf, hFs⟩
      cases Fs with
      | nil =>
          have hprod : listPointwiseProduct [f] = f := by
            funext ω
            simp [listPointwiseProduct]
          rw [hprod]
          simp [listMeans]
      | cons g Gs =>
          let Fs' : List (Ω → ℝ) := g :: Gs
          have hFs' : listFunctionsMemIcc Fs' := hFs
          have htail := ih hFs'
          have hf_mean : 0 ≤ p.avg f ∧ p.avg f ≤ 1 :=
            avg_mem_Icc p f hf
          have htail_fun : ∀ ω : Ω,
              0 ≤ listPointwiseProduct Fs' ω ∧
                listPointwiseProduct Fs' ω ≤ 1 :=
            listPointwiseProduct_mem_Icc hFs'
          let δ : ℝ := ((Fs'.length - 1 : ℕ) : ℝ) * ε
          have hδ_nonneg : 0 ≤ δ :=
            mul_nonneg (Nat.cast_nonneg _) hε
          have htail_lower :
              (listMeans p Fs').prod - δ
                ≤ p.avg (listPointwiseProduct Fs') := by
            simpa [δ, Fs'] using htail.1
          have htail_upper :
              p.avg (listPointwiseProduct Fs')
                ≤ (listMeans p Fs').prod + δ := by
            simpa [δ, Fs'] using htail.2
          have htwo_lower :
              p.avg f * p.avg (listPointwiseProduct Fs') - ε
                ≤ p.avg (listPointwiseProduct (f :: Fs')) := by
            have hbase := H.lower f (listPointwiseProduct Fs') hf htail_fun
            change p.avg f * p.avg (listPointwiseProduct Fs') - ε
              ≤ p.avg (fun ω => f ω * (List.map (fun f => f ω) Fs').prod)
            exact hbase
          have htwo_upper :
              p.avg (listPointwiseProduct (f :: Fs'))
                ≤ p.avg f * p.avg (listPointwiseProduct Fs') + ε := by
            have hbase := H.upper f (listPointwiseProduct Fs') hf htail_fun
            change p.avg (fun ω => f ω * (List.map (fun f => f ω) Fs').prod)
              ≤ p.avg f * p.avg (listPointwiseProduct Fs') + ε
            exact hbase
          have hupper_mul :
              p.avg f * p.avg (listPointwiseProduct Fs')
                ≤ p.avg f * (listMeans p Fs').prod + δ := by
            calc
              p.avg f * p.avg (listPointwiseProduct Fs')
                  ≤ p.avg f * ((listMeans p Fs').prod + δ) :=
                    mul_le_mul_of_nonneg_left htail_upper hf_mean.1
              _ = p.avg f * (listMeans p Fs').prod + p.avg f * δ := by
                    ring
              _ ≤ p.avg f * (listMeans p Fs').prod + δ := by
                    nlinarith [hf_mean.1, hf_mean.2, hδ_nonneg]
          have hlower_mul :
              p.avg f * (listMeans p Fs').prod - δ
                ≤ p.avg f * p.avg (listPointwiseProduct Fs') := by
            have hprod_le :
                (listMeans p Fs').prod
                  ≤ p.avg (listPointwiseProduct Fs') + δ := by
              linarith
            have hprod_mul_le :
                p.avg f * (listMeans p Fs').prod
                  ≤ p.avg f * p.avg (listPointwiseProduct Fs') + δ := by
              calc
                p.avg f * (listMeans p Fs').prod
                    ≤ p.avg f * (p.avg (listPointwiseProduct Fs') + δ) :=
                      mul_le_mul_of_nonneg_left hprod_le hf_mean.1
                _ = p.avg f * p.avg (listPointwiseProduct Fs') + p.avg f * δ := by
                      ring
                _ ≤ p.avg f * p.avg (listPointwiseProduct Fs') + δ := by
                      nlinarith [hf_mean.1, hf_mean.2, hδ_nonneg]
            linarith
          have hbudget :
              (((f :: Fs').length - 1 : ℕ) : ℝ) * ε = δ + ε := by
            simp [Fs', δ]
            ring
          constructor
          · calc
              (listMeans p (f :: Fs')).prod -
                    (((f :: Fs').length - 1 : ℕ) : ℝ) * ε
                  = p.avg f * (listMeans p Fs').prod - (δ + ε) := by
                    rw [hbudget]
                    simp [listMeans, Fs']
              _ ≤ p.avg f * p.avg (listPointwiseProduct Fs') - ε := by
                    linarith
              _ ≤ p.avg (listPointwiseProduct (f :: Fs')) := htwo_lower
          · calc
              p.avg (listPointwiseProduct (f :: Fs'))
                  ≤ p.avg f * p.avg (listPointwiseProduct Fs') + ε :=
                    htwo_upper
              _ ≤ p.avg f * (listMeans p Fs').prod + δ + ε := by
                    linarith
              _ = (listMeans p (f :: Fs')).prod +
                    (((f :: Fs').length - 1 : ℕ) : ℝ) * ε := by
                    rw [hbudget]
                    simp [listMeans, Fs']
                    ring_nf

/--
The independent case in the Gaussian-threshold language: if each two-function split satisfies
the upper and lower threshold bounds at correlation `0`, then the recursive product is within
one accumulated error of the product of the means.
-/
theorem listPointwiseProduct_twoSided_of_zeroThresholdBounds
    (p : Probability.FiniteProbabilityMass Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : List (Ω → ℝ))
    (hF : listFunctionsMemIcc F)
    (hUpper :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ 0 (p.avg f) (p.avg g) + ε)
    (hLower :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        stabThrMin₂ 0 (p.avg f) (p.avg g) - ε
          ≤ p.avg (fun ω : Ω => f ω * g ω)) :
    (listMeans p F).prod - ((F.length - 1 : ℕ) : ℝ) * ε
        ≤ p.avg (listPointwiseProduct F) ∧
      p.avg (listPointwiseProduct F)
        ≤ (listMeans p F).prod + ((F.length - 1 : ℕ) : ℝ) * ε := by
  refine listPointwiseProduct_twoSided_of_independentProductBounds
    p hε F hF ?_
  constructor
  · intro f g hf hg
    have hf_avg : 0 ≤ p.avg f ∧ p.avg f ≤ 1 :=
      avg_mem_Icc p f hf
    have hg_avg : 0 ≤ p.avg g ∧ p.avg g ≤ 1 :=
      avg_mem_Icc p g hg
    have h := hUpper f g hf hg
    rwa [stabThrMax₂_zero hf_avg hg_avg] at h
  · intro f g hf hg
    have hf_avg : 0 ≤ p.avg f ∧ p.avg f ≤ 1 :=
      avg_mem_Icc p f hf
    have hg_avg : 0 ≤ p.avg g ∧ p.avg g ≤ 1 :=
      avg_mem_Icc p g hg
    have h := hLower f g hf hg
    rwa [stabThrMin₂_zero hf_avg hg_avg] at h

/--
Exact independent factorization for a recursive list of bounded observables. This is the finite
core of the independence step for the functions `h_i` in the proof of Theorem 6.6 of Mossel's
paper.
-/
theorem listPointwiseProduct_eq_prod_of_pairProductIndependent
    (p : Probability.FiniteProbabilityMass Ω)
    (F : List (Ω → ℝ))
    (hF : listFunctionsMemIcc F)
    (hPair :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω) = p.avg f * p.avg g) :
    p.avg (listPointwiseProduct F) = (listMeans p F).prod := by
  have htwo :=
    listPointwiseProduct_twoSided_of_independentProductBounds
      p (by norm_num : (0 : ℝ) ≤ 0) F hF
      { upper := by
          intro f g hf hg
          rw [hPair f g hf hg]
          simp
        lower := by
          intro f g hf hg
          rw [hPair f g hf hg]
          simp }
  have hlower :
      (listMeans p F).prod ≤ p.avg (listPointwiseProduct F) := by
    simpa using htwo.1
  have hupper :
      p.avg (listPointwiseProduct F) ≤ (listMeans p F).prod := by
    simpa using htwo.2
  exact le_antisymm hupper hlower

end FiniteProbabilityMass

end

end Invariance.Mossel
