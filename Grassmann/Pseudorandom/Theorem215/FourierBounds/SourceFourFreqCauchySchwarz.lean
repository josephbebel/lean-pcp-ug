import Grassmann.Pseudorandom.Theorem215.TermOne.RowZeroK3Witness

/-!
# Cauchy–Schwarz over frequency quadruples, and the `M₃` factor of `Term₁`

Fourier-side steps of the proof of Theorem 2.15 (Section 7) of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). Here `f̂`
is the Fourier coefficient of the zoom-level table `theorem213ZoomLevelTable` of Theorem 2.13,
and `SourceFourFreq` is the type of frequency quadruples `((T₁,T₂),(T₃,T₄))`.

## Main results

* `sourceFourFreqCoeff_commonAmbientEq_le_sqrt_fiberSums`: Cauchy–Schwarz for the sum of
  `f̂(T₁)f̂(T₂)f̂(T₃)f̂(T₄)` over the quadruples with `M(T₁+T₃) = M'(T₂+T₄)`.
* `MainTheorem.FourierBounds.m3K3SourceMap_diagonalCoeffSum_eq_fiberSq` and
  `MainTheorem.FourierBounds.m3K3SourceMap_fiberSq_eq_pullbackAvgSq`: Parseval for the Fourier
  coefficients grouped by the fibers of `m3K3SourceMap` (the `M₃` coefficients on the seven
  `K₃` coordinates).
* `sum_termOneCorrectedFirstFactor_mul_m3SharedFrequencyMass_le_someFiber`: the step of
  Lemma 7.2 that applies Lemma A.5 (a sum of products is at most the maximum of the first
  factor times the sum of the second) at the level of frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
Cauchy–Schwarz over frequency quadruples: the sum of `f̂(T₁)f̂(T₂)f̂(T₃)f̂(T₄)` over the
quadruples `((T₁,T₂),(T₃,T₄))` with `Mleft(T₁+T₃) = Mright(T₂+T₄)` is at most the product of
the square roots of `∑_freq (∑_{Mleft(T+T') = freq} f̂(T)f̂(T'))²` and of the same sum for
`Mright`. The proof regroups the quadruple as `((T₁,T₃),(T₂,T₄))` and applies
`sourcePairCoeff_commonAmbientEq_le_sqrt_fiberSums`.
-/
theorem sourceFourFreqCoeff_commonAmbientEq_le_sqrt_fiberSums
    {l d : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (Mleft Mright : (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) :
    (∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V,
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q *
          (if dualFrequencyAction Mleft (fun k => q.1.1 k + q.2.1 k) =
              dualFrequencyAction Mright (fun k => q.1.2 k + q.2.2 k) then
            1 else 0)) ≤
      √(∑ freq : Fin d → V,
          (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
              (if dualFrequencyAction Mleft (fun k => p.1 k + p.2 k) = freq then
                1 else 0)) ^ 2) *
        √(∑ freq : Fin d → V,
          (∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
              (if dualFrequencyAction Mright (fun k => q.1 k + q.2 k) = freq then
                1 else 0)) ^ 2) := by
  classical
  let e :
      MainTheorem.FourierBounds.SourceFourFreq idx.1 V ≃
        (((Fin idx.1 → V) × (Fin idx.1 → V)) ×
          ((Fin idx.1 → V) × (Fin idx.1 → V))) := {
    toFun := fun (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) =>
      ((q.1.1, q.2.1), (q.1.2, q.2.2))
    invFun := fun
        (r :
          ((Fin idx.1 → V) × (Fin idx.1 → V)) ×
            ((Fin idx.1 → V) × (Fin idx.1 → V))) =>
      ((r.1.1, r.2.1), (r.1.2, r.2.2))
    left_inv := by
      intro q
      rcases q with ⟨⟨T1, T2⟩, ⟨T3, T4⟩⟩
      rfl
    right_inv := by
      intro r
      rcases r with ⟨⟨T1, T3⟩, ⟨T2, T4⟩⟩
      rfl }
  rw [show
      (∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V,
          MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q *
            (if dualFrequencyAction Mleft (fun k => q.1.1 k + q.2.1 k) =
                dualFrequencyAction Mright (fun k => q.1.2 k + q.2.2 k) then
              1 else 0)) =
        ∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
          ∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
              (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
              (if dualFrequencyAction Mleft (fun k => p.1 k + p.2 k) =
                  dualFrequencyAction Mright (fun k => q.1 k + q.2 k) then
                1 else 0) by
      calc
        (∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V,
            MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q *
              (if dualFrequencyAction Mleft (fun k => q.1.1 k + q.2.1 k) =
                  dualFrequencyAction Mright (fun k => q.1.2 k + q.2.2 k) then
                1 else 0))
            =
          ∑ r : ((Fin idx.1 → V) × (Fin idx.1 → V)) ×
              ((Fin idx.1 → V) × (Fin idx.1 → V)),
            MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx (e.symm r) *
              (if dualFrequencyAction Mleft
                    (fun k => (e.symm r).1.1 k + (e.symm r).2.1 k) =
                  dualFrequencyAction Mright
                    (fun k => (e.symm r).1.2 k + (e.symm r).2.2 k) then
                1 else 0) := by
              exact (Equiv.sum_comp e.symm
                (fun q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V =>
                  MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q *
                    (if dualFrequencyAction Mleft
                          (fun k => q.1.1 k + q.2.1 k) =
                        dualFrequencyAction Mright
                          (fun k => q.1.2 k + q.2.2 k) then
                      1 else 0))).symm
        _ =
          ∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
            ∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
              (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                  fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
                (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                  fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
                (if dualFrequencyAction Mleft (fun k => p.1 k + p.2 k) =
                    dualFrequencyAction Mright (fun k => q.1 k + q.2 k) then
                  1 else 0) := by
              simp only [Fintype.sum_prod_type, MainTheorem.FourierBounds.sourceFourFreqCoeff]
              apply Finset.sum_congr rfl
              intro T1 _
              apply Finset.sum_congr rfl
              intro T3 _
              apply Finset.sum_congr rfl
              intro T2 _
              apply Finset.sum_congr rfl
              intro T4 _
              simp [e, mul_assoc, mul_comm, mul_left_comm]]
  exact sourcePairCoeff_commonAmbientEq_le_sqrt_fiberSums B F idx Mleft Mright

/--
The inequality of `sourceFourFreqCoeff_commonAmbientEq_le_sqrt_fiberSums` with the left side
written as the iterated sum over `T₄, T₃, T₂, T₁`, the order in which
`commonAmbientPairSqMass_eq_sum_sourceFourFreq` expands a pair-square mass.
-/
theorem sum_diag_sourceFourFreqCoeff_le_sqrt_commonAmbientFiberSums
    {l d : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (Mleft Mright : (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) :
    (∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction Mleft (fun k => T1 k + T3 k) =
                dualFrequencyAction Mright (fun k => T2 k + T4 k) then
              1 else 0)) ≤
      √(∑ freq : Fin d → V,
          (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
              (if dualFrequencyAction Mleft (fun k => p.1 k + p.2 k) = freq then
                1 else 0)) ^ 2) *
        √(∑ freq : Fin d → V,
          (∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
              (if dualFrequencyAction Mright (fun k => q.1 k + q.2 k) = freq then
                1 else 0)) ^ 2) := by
  classical
  rw [show
      (∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
          ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction Mleft (fun k => T1 k + T3 k) =
                  dualFrequencyAction Mright (fun k => T2 k + T4 k) then
                1 else 0)) =
        ∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V,
          MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q *
            (if dualFrequencyAction Mleft (fun k => q.1.1 k + q.2.1 k) =
                dualFrequencyAction Mright (fun k => q.1.2 k + q.2.2 k) then
              1 else 0) by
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
      have hMleft :
          dualFrequencyAction Mleft (fun k => T2 k + T4 k) =
            dualFrequencyAction Mleft (fun k => T4 k + T2 k) := by
        congr 1
        funext k
        rw [add_comm]
      rw [hMleft]
      by_cases hdiag :
          dualFrequencyAction Mleft (fun k => T4 k + T2 k) =
            dualFrequencyAction Mright (fun k => T3 k + T1 k)
      · simp only [hdiag, ite_true]; ring
      · simp [hdiag]]
  exact sourceFourFreqCoeff_commonAmbientEq_le_sqrt_fiberSums B F idx Mleft Mright

open Boolean
/--
The diagonal sum `∑_{T₂,T₄} f̂(T₂)f̂(T₄) [m3K3SourceMap T₂ = m3K3SourceMap T₄]` equals the sum
over `S` of the squared fiber sums `(∑_{m3K3SourceMap T = S} f̂(T))²`. Used for the `M₃` factor of
`Term₁`.
-/
theorem MainTheorem.FourierBounds.m3K3SourceMap_diagonalCoeffSum_eq_fiberSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction data.m3K3SourceMap T2 =
              dualFrequencyAction data.m3K3SourceMap T4 then
            1 else 0)) =
      ∑ S :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 → V,
        (∑ T : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T *
            (if dualFrequencyAction data.m3K3SourceMap T = S then 1 else 0)) ^ 2 := by
  classical
  let coeff : (Fin idx.1 → V) → ℝ :=
    fun T => fourierCoeff B (theorem213ZoomLevelTable F idx) T
  let freq :
      (Fin idx.1 → V) →
        Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
    fun T => dualFrequencyAction data.m3K3SourceMap T
  calc
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction data.m3K3SourceMap T2 =
              dualFrequencyAction data.m3K3SourceMap T4 then
            1 else 0))
        = ∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
            coeff p.1 * coeff p.2 * (if freq p.1 = freq p.2 then 1 else 0) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ S :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 → V,
        (∑ T : Fin idx.1 → V, coeff T * (if freq T = S then 1 else 0)) ^ 2 :=
          (sum_sq_fiberSums_eq_sum_pair_if_eq coeff freq).symm

open Boolean
/--
Parseval along `m3K3SourceMap`: the sum over `S` of the squared fiber sums
`(∑_{m3K3SourceMap T = S} f̂(T))²` equals the average of the square of the zoom-level table
pulled back along `m3K3SourceMap`.
-/
theorem MainTheorem.FourierBounds.m3K3SourceMap_fiberSq_eq_pullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ S :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 → V,
        (∑ T : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T *
            (if dualFrequencyAction data.m3K3SourceMap T = S then 1 else 0)) ^ 2) =
      Probability.avg
        (fun x :
            HVertex
              (Eq29.ClearedK3Index data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3
                data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  exact
    sum_sq_dualFrequencyAction_fiberSums_eq_avg_tupleLinearMapAction_sq
      B hB data.m3K3SourceMap (theorem213ZoomLevelTable F idx)

open Boolean
/-- The `M₃` square mass at a fixed shared frequency `(W, Y, D)`: the sum over the residual
frequency `(Z, B)` of the squared fiber sum of the zoom-level coefficients over the fiber of
`m3K3SourceMap` at `termOneK3SourceOfRoles data shared 0 (Z, B)`. -/
noncomputable def termOneD1M3SharedFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ :=
  let zeroLeft :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  ∑ freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4,
    (∑ T : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T *
        (if dualFrequencyAction data.m3K3SourceMap T =
            termOneK3SourceOfRoles data shared zeroLeft freq then 1 else 0)) ^ 2

open Boolean
/-- Summed over the shared frequencies `(W, Y, D)`, the masses `termOneD1M3SharedFrequencyMass`
are at most the mean square of the zoom-level table pulled back along `m3K3SourceMap`. -/
theorem sum_termOneD1M3SharedFrequencyMass_le_pullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      termOneD1M3SharedFrequencyMass data B F shared) ≤
      Probability.avg
        (fun x :
            HVertex
              (Eq29.ClearedK3Index data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3
                data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  classical
  let K3 :=
    Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1
  let fiberSq : (K3 → V) → ℝ := fun source =>
    (∑ T : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T *
        (if dualFrequencyAction data.m3K3SourceMap T = source then 1 else 0)) ^ 2
  let forced : (K3 → V) → Prop := fun source =>
    (∀ i : Fin data.HN.carriers.psi7a,
      source (Sum.inr (Sum.inl (Sum.inl i))) = 0) ∧
    (∀ i : Fin data.HN.carriers.delta1,
      source (Sum.inr (Sum.inr i)) = 0)
  let zeroLeft :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  have hsubtype :
      (∑ source : TermOneK3RoleSource (V := V) data, fiberSq source.1) ≤
        ∑ source : K3 → V, fiberSq source := by
    calc
      (∑ source : TermOneK3RoleSource (V := V) data, fiberSq source.1) =
          ∑ source ∈ (Finset.univ : Finset (K3 → V)).filter forced,
            fiberSq source := by
        rw [← Finset.sum_subtype_eq_sum_filter]
        have hfinset :
            Finset.subtype forced (Finset.univ : Finset (K3 → V)) =
              (Finset.univ : Finset (TermOneK3RoleSource (V := V) data)) := by
          ext source
          simp [forced, TermOneK3RoleSource]
        rw [hfinset]
      _ ≤ ∑ source ∈ (Finset.univ : Finset (K3 → V)), fiberSq source := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro source _ _
        exact sq_nonneg _
      _ = ∑ source : K3 → V, fiberSq source := rfl
  calc
    (∑ shared, termOneD1M3SharedFrequencyMass data B F shared) =
        ∑ source : TermOneK3RoleSource (V := V) data, fiberSq source.1 := by
      unfold termOneD1M3SharedFrequencyMass
      exact (sum_termOneK3RoleSource_eq_sum_shared_freq data zeroLeft
        (fun source => fiberSq source.1)).symm
    _ ≤ ∑ source : K3 → V, fiberSq source := hsubtype
    _ = _ := MainTheorem.FourierBounds.m3K3SourceMap_fiberSq_eq_pullbackAvgSq
      data B hB F

open Boolean
/-- Lemma A.5 of TR18-006 at the level of frequencies, for `Term₁`: there is a shared frequency
`sharedMax` such that the sum over shared frequencies of
`termOneCorrectedFirstFactor shared * termOneD1M3SharedFrequencyMass shared` is at most
`termOneCorrectedFirstFactor sharedMax` times the mean square of the zoom-level table pulled back
along `m3K3SourceMap`. The proof takes `sharedMax` to maximize `termOneCorrectedFirstFactor`. -/
theorem sum_termOneCorrectedFirstFactor_mul_m3SharedFrequencyMass_le_someFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    ∃ sharedMax :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      (∑ shared :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        termOneCorrectedFirstFactor data B F shared *
          termOneD1M3SharedFrequencyMass data B F shared) ≤
        termOneCorrectedFirstFactor data B F sharedMax *
          Probability.avg
            (fun x :
                HVertex
                  (Eq29.ClearedK3Index data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.sigma3
                    data.HN.carriers.sigma4 data.HN.carriers.psi7a
                    data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
              (theorem213ZoomLevelTable F idx
                (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  let pullbackMass : ℝ :=
    Probability.avg
      (fun x :
          HVertex
            (Eq29.ClearedK3Index data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
        (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2)
  obtain ⟨sharedMax, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset Shared)
      (fun shared => termOneCorrectedFirstFactor data B F shared)
      Finset.univ_nonempty
  refine ⟨sharedMax, ?_⟩
  change (∑ shared : Shared,
      termOneCorrectedFirstFactor data B F shared *
        termOneD1M3SharedFrequencyMass data B F shared) ≤
    termOneCorrectedFirstFactor data B F sharedMax * pullbackMass
  calc
    (∑ shared : Shared,
        termOneCorrectedFirstFactor data B F shared *
          termOneD1M3SharedFrequencyMass data B F shared) ≤
        ∑ shared : Shared,
          termOneCorrectedFirstFactor data B F sharedMax *
            termOneD1M3SharedFrequencyMass data B F shared := by
      apply Finset.sum_le_sum
      intro shared _
      apply mul_le_mul_of_nonneg_right
      · exact hmax shared (by simp)
      · unfold termOneD1M3SharedFrequencyMass
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = termOneCorrectedFirstFactor data B F sharedMax *
        (∑ shared : Shared, termOneD1M3SharedFrequencyMass data B F shared) := by
      rw [Finset.mul_sum]
    _ ≤ termOneCorrectedFirstFactor data B F sharedMax * pullbackMass := by
      apply mul_le_mul_of_nonneg_left
      · exact sum_termOneD1M3SharedFrequencyMass_le_pullbackAvgSq data B hB F
      · exact termOneCorrectedFirstFactor_nonneg data B F sharedMax


end Grassmann.Pseudorandom
