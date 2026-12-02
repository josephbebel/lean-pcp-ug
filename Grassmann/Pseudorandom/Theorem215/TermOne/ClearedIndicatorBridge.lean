import Grassmann.Pseudorandom.Theorem215.TermTwo.StaticLiveSourceFilter

/-!
# Cleared-indicator and Cauchy–Schwarz bounds for source Fourier coefficients

Estimates on sums of four-factor source Fourier coefficients used in the proofs of Lemmas 7.2 and
7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006). For the Term₁ and Term₂ role coordinates, the cleared indicator sum of a
fiber-summed coefficient is at most the sum of absolute source coefficients on the forced
support (reindexing and the triangle inequality). The file also proves the first-third /
second-fourth Cauchy–Schwarz bound for four-factor coefficients on a finite support, its D1
source-filter instances for Term₁ and Term₂, and the reindexing of the positive diagonal fourfold
sum as a filtered `SourceFourFreq` sum.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Term₁ bound: the cleared indicator sum of a fiber-summed source coefficient is at most the sum of
the absolute four-factor source Fourier products over the forced-support filter of the paper,
with no cardinality factor. The proof is a reindexing followed by the triangle inequality.
-/
theorem eq29ClearedIndicatorSum_sourceFourFreqFiberCoeff_le_sum_forcedSupport_abs_termOne
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freqOf :
      MainTheorem.FourierBounds.SourceFourFreq j.1 V →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) :
    eq29ClearedIndicatorSum
        (MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf) ≤
      ∑ q ∈
        (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
          (fun q =>
            freqOf q ∈
              Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1),
        |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
  calc
    eq29ClearedIndicatorSum
        (MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf)
        = ∑ roles :
            (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
              Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
                Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
            MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf
              (Eq29.ClearedFrequency.ofForcedProduct
                ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1).symm roles)) :=
          eq29ClearedIndicatorSum_eq_sum_termOneRoles _
    _ ≤ ∑ roles :
            (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
              Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
                Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
            |MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf
              (Eq29.ClearedFrequency.ofForcedProduct
                ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1).symm roles))| :=
          Finset.sum_le_sum (fun _ _ => le_abs_self _)
    _ ≤ _ :=
          sum_abs_termOneRoles_sourceFourFreqFiberCoeff_le_sum_forcedSupport_sourceFourFreqCoeff_abs
            B F j freqOf

open Boolean
/--
Term₂ bound, the Lemma 7.3 mirror of
`eq29ClearedIndicatorSum_sourceFourFreqFiberCoeff_le_sum_forcedSupport_abs_termOne`.
-/
theorem eq29ClearedIndicatorSum_sourceFourFreqFiberCoeff_le_sum_forcedSupport_abs_termTwo
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freqOf :
      MainTheorem.FourierBounds.SourceFourFreq j.1 V →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) :
    eq29ClearedIndicatorSum
        (MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf) ≤
      ∑ q ∈
        (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
          (fun q =>
            freqOf q ∈
              Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1),
        |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
  calc
    eq29ClearedIndicatorSum
        (MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf)
        = ∑ roles :
            (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
              Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
                Eq29.ClearedFrequency.TermTwoFreq V d0Right),
            MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf
              (Eq29.ClearedFrequency.ofForcedProduct
                ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1).symm roles)) :=
          eq29ClearedIndicatorSum_eq_sum_termTwoRoles _
    _ ≤ ∑ roles :
            (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
              Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
                Eq29.ClearedFrequency.TermTwoFreq V d0Right),
            |MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf
              (Eq29.ClearedFrequency.ofForcedProduct
                ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1).symm roles))| :=
          Finset.sum_le_sum (fun _ _ => le_abs_self _)
    _ ≤ _ :=
          sum_abs_termTwoRoles_sourceFourFreqFiberCoeff_le_sum_forcedSupport_sourceFourFreqCoeff_abs
            B F j freqOf

/--
Cauchy-Schwarz for the source-frequency coefficients on any finite support.
Pairing the first and third factors, and the second and fourth factors, bounds
the sum of absolute four-factor products by
`√(∑ (λ̂₁ * λ̂₃)²) * √(∑ (λ̂₂ * λ̂₄)²)`, with both sums over the same support.
-/
theorem sum_finset_abs_sourceFourFreqCoeff_le_sqrt_pairProduct
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    (S : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)) :
    (∑ q ∈ S, |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q|) ≤
      Real.sqrt
          (∑ q ∈ S,
            (fourierCoeff B (theorem213ZoomLevelTable F j) q.1.1 *
              fourierCoeff B (theorem213ZoomLevelTable F j) q.2.1) ^ 2) *
        Real.sqrt
          (∑ q ∈ S,
            (fourierCoeff B (theorem213ZoomLevelTable F j) q.1.2 *
              fourierCoeff B (theorem213ZoomLevelTable F j) q.2.2) ^ 2) := by
  classical
  exact sum_abs_four_factor_le_sqrt_pair_product_finset S
    (fun q => fourierCoeff B (theorem213ZoomLevelTable F j) q.1.1)
    (fun q => fourierCoeff B (theorem213ZoomLevelTable F j) q.1.2)
    (fun q => fourierCoeff B (theorem213ZoomLevelTable F j) q.2.1)
    (fun q => fourierCoeff B (theorem213ZoomLevelTable F j) q.2.2)

/--
Signed Cauchy–Schwarz bound over a finite support: the signed sum of four-factor source
coefficients is at most `√(∑ (λ̂₁ * λ̂₃)²) * √(∑ (λ̂₂ * λ̂₄)²)` over the same support. The proof
applies the triangle inequality and then
`sum_finset_abs_sourceFourFreqCoeff_le_sqrt_pairProduct`.
-/
theorem sum_finset_sourceFourFreqCoeff_le_sqrt_pairProduct
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    (S : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)) :
    (∑ q ∈ S, MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q) ≤
      Real.sqrt
          (∑ q ∈ S,
            (fourierCoeff B (theorem213ZoomLevelTable F j) q.1.1 *
              fourierCoeff B (theorem213ZoomLevelTable F j) q.2.1) ^ 2) *
        Real.sqrt
          (∑ q ∈ S,
            (fourierCoeff B (theorem213ZoomLevelTable F j) q.1.2 *
              fourierCoeff B (theorem213ZoomLevelTable F j) q.2.2) ^ 2) := by
  calc
    (∑ q ∈ S, MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q)
        ≤ ∑ q ∈ S, |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
          exact Finset.sum_le_sum (fun q _ => le_abs_self _)
    _ ≤
      Real.sqrt
          (∑ q ∈ S,
            (fourierCoeff B (theorem213ZoomLevelTable F j) q.1.1 *
              fourierCoeff B (theorem213ZoomLevelTable F j) q.2.1) ^ 2) *
        Real.sqrt
          (∑ q ∈ S,
            (fourierCoeff B (theorem213ZoomLevelTable F j) q.1.2 *
              fourierCoeff B (theorem213ZoomLevelTable F j) q.2.2) ^ 2) :=
          sum_finset_abs_sourceFourFreqCoeff_le_sqrt_pairProduct B F j S

open Boolean
/--
Term₁ D1 source-filter Cauchy–Schwarz bound: the signed source-filter sum for the `(0,2)` pair is
at most the first-third / second-fourth square-root pair product over the same transported source
filter.
-/
theorem MainTheorem.RoleReindexing.termOne_D1_signedSourceFilter_le_sqrt_pairProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ q ∈
        (Finset.univ :
          Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
          (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q),
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q) ≤
      Real.sqrt
          (∑ q ∈
            (Finset.univ :
              Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
              (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1.1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) q.2.1) ^ 2) *
        Real.sqrt
          (∑ q ∈
            (Finset.univ :
              Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
              (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1.2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) q.2.2) ^ 2) := by
  exact
    sum_finset_sourceFourFreqCoeff_le_sqrt_pairProduct B F idx
      ((Finset.univ :
        Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
        (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q))

open Boolean
/--
Term₂ D1 source-filter Cauchy-Schwarz bound, the `(3,1)` mirror of
`MainTheorem.RoleReindexing.termOne_D1_signedSourceFilter_le_sqrt_pairProduct`.  The
signed Term₂ source-filter sum is bounded by the same first-third /
second-fourth square-root pair product over the transported `(3,1)`
source filter.
-/
theorem MainTheorem.RoleReindexing.termTwo_D1_signedSourceFilter_le_sqrt_pairProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ q ∈
        (Finset.univ :
          Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
          (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 3 1 q),
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q) ≤
      Real.sqrt
          (∑ q ∈
            (Finset.univ :
              Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
              (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 3 1 q),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1.1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) q.2.1) ^ 2) *
        Real.sqrt
          (∑ q ∈
            (Finset.univ :
              Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
              (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 3 1 q),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1.2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) q.2.2) ^ 2) := by
  exact
    sum_finset_sourceFourFreqCoeff_le_sqrt_pairProduct B F idx
      ((Finset.univ :
        Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
        (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 3 1 q))

/--
Reindexing of the positive diagonal fourfold sum as the filtered `SourceFourFreq` sum: the tuple
`q = ((T1,T2),(T3,T4))` has the same coefficient product and the same paired diagonal predicate
as the nested `T4,T3,T2,T1` sum.
-/
theorem sum_abs_diag_sourceFourFreqCoeff_eq_filter
    {l d : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (M0 M2 : (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) :
    (∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          |fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4| *
            if
                dualFrequencyAction M0 (fun k => T1 k + T3 k) =
                  dualFrequencyAction M2 (fun k => T2 k + T4 k) then
              1
            else 0) =
      ∑ q ∈
        (Finset.univ :
          Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
          (fun q =>
            dualFrequencyAction M0 (fun k => q.1.1 k + q.2.1 k) =
              dualFrequencyAction M2 (fun k => q.1.2 k + q.2.2 k)),
        |MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q| := by
  classical
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type, MainTheorem.FourierBounds.sourceFourFreqCoeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T4 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T3 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T1 _
  have hM0 :
      dualFrequencyAction M0 (fun k => T2 k + T4 k) =
        dualFrequencyAction M0 (fun k => T4 k + T2 k) := by
    congr 1
    funext k
    rw [add_comm]
  rw [hM0]
  by_cases hdiag :
      dualFrequencyAction M0 (fun k => T4 k + T2 k) =
        dualFrequencyAction M2 (fun k => T3 k + T1 k)
  · simp only [hdiag, ite_true, mul_one]; congr 1; ring
  · simp [hdiag]

end Grassmann.Pseudorandom
