import Gaussian.Anticoncentration.AffineIntervalMass
import Gaussian.Anticoncentration.SmallBall.Basic
import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Gaussian.Parseval
import Invariance.FKMW.Cutoff.LinearSumPoly
open Finset

/-!
# Polynomial form of the Gaussian interval-mass problem

Reductions on the polynomial side for the Gaussian anti-concentration step of the CDF-distance
corollaries of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*.

1. The `𝒢_p`-probability that `harmonicExtension f` lies in an interval equals the standard
   Gaussian probability that the scaled multilinear polynomial `scaledHarmonicPoly f p`
   (`= scaleByCard (√(p(1-p))) (toMultilinearPoly (harmonicExtension f))`) lies in it, so any
   interval-mass bound for that polynomial gives one for `harmonicExtension f`
   (`gaussianMeanP_intervalIndicator_harmonicExtension_le_of_scaledPoly_interval_bound`).
2. Interval-mass bounds for low degree: degree at most `1` with variance `1` (bound `η/√(2π)`),
   and polynomials with nonzero degree-one part, with an error controlled by the Fourier weight
   above degree one.

The general degree-`d` bound comes from the Carbery–Wright inequality
(`cor_cdf_distance_gaussian_explicit_of_carberyWright`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice Gaussian

/-- Indicator of the interval `(σ, σ + η]`, as an `if`. It agrees with `intervalIndicator`, which
is defined in a module this one does not import. -/
def intervalIndicatorLocal (σ η : ℝ) : ℝ → ℝ :=
  fun x => if σ < x ∧ x ≤ σ + η then 1 else 0

/-- The multilinear polynomial `z ↦ F(√(p(1-p)) z)`, where `F` is the harmonic extension of `f`
(`scaledHarmonicPoly_eval`). Under the standard Gaussian it has the distribution of `F` under
`𝒢_p`. -/
def scaledHarmonicPoly {n r : ℕ} (f : Slice n r → ℝ) (p : ℝ) : MultilinearPoly n :=
  MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
    (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))

/-- Affine multilinear polynomial with constant term `c` and singleton coefficients `a i`. -/
def affinePoly {n : ℕ} (c : ℝ) (a : Fin n → ℝ) : MultilinearPoly n :=
  MultilinearPoly.const n c + ∑ i : Fin n, a i • MultilinearPoly.coord n i

@[simp] lemma affinePoly_coeff_empty {n : ℕ} (c : ℝ) (a : Fin n → ℝ) :
    (affinePoly (n := n) c a).coeff ∅ = c := by
  classical
  simp [Finset.empty_ne_singleton, affinePoly, MultilinearPoly.const, MultilinearPoly.coord]

@[simp] lemma affinePoly_coeff_singleton {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (i : Fin n) :
    (affinePoly (n := n) c a).coeff ({i} : Finset (Fin n)) = a i := by
  classical
  simp [affinePoly, MultilinearPoly.const, MultilinearPoly.coord, Finset.mem_univ]

lemma affinePoly_coeff_eq_zero_of_not_empty_or_singleton
    {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    (hS0 : S ≠ ∅) (hS1 : ¬ ∃ i : Fin n, S = ({i} : Finset (Fin n))) :
    (affinePoly (n := n) c a).coeff S = 0 := by
  classical
  have hSi : ∀ i : Fin n, S ≠ ({i} : Finset (Fin n)) := by
    intro i hEq
    exact hS1 ⟨i, hEq⟩
  simp [affinePoly, MultilinearPoly.const, MultilinearPoly.coord, hS0, hSi]

lemma affinePoly_eval
    {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) :
    (affinePoly (n := n) c a).eval x = c + linearFunctional a x := by
  classical
  rw [affinePoly, eval_add, CutoffMassCube.eval_sum_finset]
  have hconst : (MultilinearPoly.const n c).eval x = c := by
    unfold MultilinearPoly.eval MultilinearPoly.const
    rw [Fintype.sum_eq_single ∅]
    · simp
    · intro S hS
      by_cases hSe : S = ∅
      · exact (hS hSe).elim
      · simp [hSe]
  rw [hconst]
  simp [eval_smul, CutoffMassCube.coord_eval, linearFunctional]

lemma eq_affinePoly_of_hasDegreeAtMost_one
    {n : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost 1) :
    q = affinePoly (n := n) (q.coeff ∅) (fun i => q.coeff ({i} : Finset (Fin n))) := by
  classical
  ext S
  by_cases hS0 : S = ∅
  · subst hS0
    simp
  · by_cases hS1 : ∃ i : Fin n, S = ({i} : Finset (Fin n))
    · rcases hS1 with ⟨i, rfl⟩
      simp
    · have hcard : 1 < S.card := by
        have hnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        have hcard_pos : 0 < S.card := Finset.card_pos.mpr hnonempty
        by_contra hle
        have hcard_le_one : S.card ≤ 1 := Nat.le_of_not_gt hle
        have hcard_eq_one : S.card = 1 := le_antisymm hcard_le_one hcard_pos
        rcases Finset.card_eq_one.mp hcard_eq_one with ⟨i, hi⟩
        exact hS1 ⟨i, hi⟩
      have hqS : q.coeff S = 0 := hq S hcard
      simp [affinePoly_coeff_eq_zero_of_not_empty_or_singleton, hS0, hS1, hqS]

lemma gaussianMean_eval_affinePoly
    {n : ℕ} (c : ℝ) (a : Fin n → ℝ) :
    Gaussian.gaussianMean n (fun z => (affinePoly (n := n) c a).eval z) = c := by
  classical
  calc
    Gaussian.gaussianMean n (fun z => (affinePoly (n := n) c a).eval z)
        =
      Gaussian.gaussianMean n (fun z => ((affinePoly (n := n) c a).eval z) * (MultilinearPoly.const n 1).eval z) := by
          simp [MultilinearPoly.const, MultilinearPoly.eval]
    _ =
      ∑ S : Finset (Fin n), (affinePoly (n := n) c a).coeff S * (MultilinearPoly.const n 1).coeff S := by
        simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using
          (Gaussian.Multilinear.gaussianMean_eval_mul
            (n := n) (p := affinePoly (n := n) c a) (q := MultilinearPoly.const n 1))
    _ = c := by
        rw [Fintype.sum_eq_single ∅]
        · simp [MultilinearPoly.const]
        · intro S hS
          by_cases hSe : S = ∅
          · exact (hS hSe).elim
          · simp [MultilinearPoly.const, hSe]

lemma gaussianVariance_eval_eq_sum_singleton_sq_of_hasDegreeAtMost_one
    {n : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost 1) :
    Gaussian.gaussianMean n (fun z => (q.eval z) ^ 2) - (Gaussian.gaussianMean n (fun z => q.eval z)) ^ 2 =
      ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n))) ^ 2 := by
  classical
  let a : Fin n → ℝ := fun i => q.coeff ({i} : Finset (Fin n))
  have hq_aff : q = affinePoly (n := n) (q.coeff ∅) a :=
    eq_affinePoly_of_hasDegreeAtMost_one (n := n) q hq
  have hsq :
      Gaussian.gaussianMean n (fun z => (q.eval z) ^ 2) = (q.coeff ∅) ^ 2 + ∑ i : Fin n, (a i) ^ 2 := by
    rw [hq_aff, gaussianMean_eval_sq_eq_sum_coeff_sq]
    let t : Finset (Finset (Fin n)) :=
      insert ∅ (Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n)))
    have hsum :
        (Finset.univ.sum fun S : Finset (Fin n) =>
          ((affinePoly (n := n) (q.coeff ∅) a).coeff S) ^ 2)
          =
        t.sum (fun S : Finset (Fin n) => ((affinePoly (n := n) (q.coeff ∅) a).coeff S) ^ 2) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro S hS
        exact Finset.mem_univ S
      · intro S hSuniv hSnot
        have hS0 : S ≠ ∅ := by
          intro hEq
          exact hSnot (by simp [t, hEq])
        have hS1 : ¬ ∃ i : Fin n, S = ({i} : Finset (Fin n)) := by
          intro h
          rcases h with ⟨i, hi⟩
          exact hSnot (by simp [t, hi])
        have hcoeff0 :
            (affinePoly (n := n) (q.coeff ∅) a).coeff S = 0 :=
          affinePoly_coeff_eq_zero_of_not_empty_or_singleton
            (n := n) (c := q.coeff ∅) (a := a) S hS0 hS1
        simp [hcoeff0]
    rw [hsum]
    have hnotmem : (∅ : Finset (Fin n)) ∉ Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
      intro h
      simp at h
    rw [Finset.sum_insert hnotmem, Finset.sum_image]
    · simp [a]
    · intro i _ j _ hij
      simpa using Finset.singleton_injective hij
  have hmean : Gaussian.gaussianMean n (fun z => q.eval z) = q.coeff ∅ := by
    rw [hq_aff]
    simpa [a] using gaussianMean_eval_affinePoly (n := n) (c := q.coeff ∅) (a := a)
  calc
    Gaussian.gaussianMean n (fun z => (q.eval z) ^ 2) - (Gaussian.gaussianMean n (fun z => q.eval z)) ^ 2
        = ((q.coeff ∅) ^ 2 + ∑ i : Fin n, (a i) ^ 2) - (q.coeff ∅) ^ 2 := by
            rw [hsq, hmean]
    _ = ∑ i : Fin n, (q.coeff ({i} : Finset (Fin n))) ^ 2 := by
          simp [a]

lemma gaussianMean_intervalIndicatorLocal_eq_real_preimage_Ioc
    {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (σ η : ℝ) :
    Gaussian.gaussianMean n (fun z => intervalIndicatorLocal σ η (u z)) =
      (Gaussian.gaussianPi n).real {z | σ < u z ∧ u z ≤ σ + η} := by
  have hInd :
      (fun z : Fin n → ℝ => intervalIndicatorLocal σ η (u z)) =
        Set.indicator {z : Fin n → ℝ | σ < u z ∧ u z ≤ σ + η} (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : σ < u z ∧ u z ≤ σ + η
    · simp [intervalIndicatorLocal,  Set.indicator, hz]
    · simp [intervalIndicatorLocal,  Set.indicator, hz]
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [hInd, MeasureTheory.integral_indicator]
  · simp [Gaussian.gaussianPi, _root_.gaussianPi, MeasureTheory.Measure.real]
  · exact (hu_meas measurableSet_Ioi).inter (hu_meas measurableSet_Iic)

/-- A multilinear polynomial `q` of degree at most `1` with Gaussian variance `1` lies in an
interval of width `η ≥ 0` with standard Gaussian probability at most `η / √(2π)`. -/
theorem gaussianMean_intervalIndicator_eval_le_of_hasDegreeAtMost_one_var_one
    {n : ℕ} (q : MultilinearPoly n) (σ η : ℝ)
    (hq : q.hasDegreeAtMost 1)
    (hvar :
      Gaussian.gaussianMean n (fun z => (q.eval z) ^ 2) - (Gaussian.gaussianMean n (fun z => q.eval z)) ^ 2 = 1)
    (hη_nonneg : 0 ≤ η) :
    Gaussian.gaussianMean n (fun z => intervalIndicatorLocal σ η (q.eval z))
      ≤ (1 / Real.sqrt (2 * Real.pi)) * η := by
  let a : Fin n → ℝ := fun i => q.coeff ({i} : Finset (Fin n))
  have hq_aff : q = affinePoly (n := n) (q.coeff ∅) a :=
    eq_affinePoly_of_hasDegreeAtMost_one (n := n) q hq
  have hvar_a : ∑ i : Fin n, (a i) ^ 2 = 1 := by
    have hmain := gaussianVariance_eval_eq_sum_singleton_sq_of_hasDegreeAtMost_one (n := n) (q := q) hq
    linarith [hmain, hvar]
  have hmeas : Measurable (fun z : Fin n → ℝ => q.eval z) := by
    rw [hq_aff]
    simpa [affinePoly_eval] using
      (linearFunctional_measurable a).const_add (q.coeff ∅)
  rw [gaussianMean_intervalIndicatorLocal_eq_real_preimage_Ioc
    (n := n) (u := fun z => q.eval z) hmeas (σ := σ) (η := η)]
  rw [hq_aff]
  simpa [affinePoly_eval, a, add_comm, add_left_comm, add_assoc] using
    Gaussian.gaussianPi_real_interval_affine_le
      (n := n) (v := a) (hv := hvar_a) (c := q.coeff ∅) (σ := σ) (η := η) hη_nonneg

/-- Interval mass of a multilinear polynomial `q` with nonzero degree-one part: for `η ≥ 0` and
`t > 0`, `q` lies in `(σ, σ + η]` with standard Gaussian probability at most
`(η + 2t)/√(2π) + (W_{≥2} + ∑_i (q̂({i}) - u_i)²) / t²`, where `W_{≥2}` is the Fourier weight of `q`
above degree one and `u` is the normalized degree-one coefficient vector. -/
theorem gaussianMean_intervalIndicator_eval_le_of_singleton_norm_pos
    {n : ℕ} (q : MultilinearPoly n) (σ η t : ℝ)
    (hsing_pos : 0 < Gaussian.SmallBall.singletonCoeffSqSum q)
    (hη_nonneg : 0 ≤ η)
    (ht : 0 < t) :
    Gaussian.gaussianMean n (fun z => intervalIndicatorLocal σ η (q.eval z))
      ≤
        (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
          (Gaussian.SmallBall.higherCoeffSqSum q +
            ∑ i : Fin n,
              (q.coeff ({i} : Finset (Fin n)) -
                Gaussian.SmallBall.normalizedSingletonCoeff q i) ^ 2) / t ^ 2 := by
  have hmeas : Measurable (fun z : Fin n → ℝ => q.eval z) := by
    exact MultilinearPoly.measurable_eval (n := n) q
  rw [gaussianMean_intervalIndicatorLocal_eq_real_preimage_Ioc
    (n := n) (u := fun z => q.eval z) hmeas (σ := σ) (η := η)]
  exact Gaussian.SmallBall.gaussianPi_real_interval_eval_le_of_singleton_norm_pos
    (n := n) (q := q) (σ := σ) (η := η) (t := t) hsing_pos hη_nonneg ht

lemma scaledHarmonicPoly_eval
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (z : Fin n → ℝ) :
    (scaledHarmonicPoly (n := n) (r := r) f p).eval z =
      harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
  classical
  have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
    (harmonicExtension_spec f).multilinear
  calc
    (scaledHarmonicPoly (n := n) (r := r) f p).eval z
        =
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
        (fun i => Real.sqrt (p * (1 - p)) * z i) := by
          simp [scaledHarmonicPoly, MultilinearPoly.eval_scaleByCard]
    _ =
      harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
          simpa using
            (toMultilinearPoly_eval_eq_of_multilinear
              (n := n) (F := harmonicExtension (n := n) (r := r) f) hf_multi
              (fun i => Real.sqrt (p * (1 - p)) * z i))

lemma gaussianMeanP_intervalIndicator_harmonicExtension_eq_gaussianMean_intervalIndicator_scaledPoly
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p σ η : ℝ) :
    gaussianMeanP n p
      (fun x => intervalIndicatorLocal σ η (harmonicExtension (n := n) (r := r) f x))
      =
    Gaussian.gaussianMean n
      (fun z => intervalIndicatorLocal σ η ((scaledHarmonicPoly (n := n) (r := r) f p).eval z)) := by
  rw [gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled
    (n := n) (r := r) (f := f) (p := p) (ψ := intervalIndicatorLocal σ η)]
  congr 1
  funext z
  simp [scaledHarmonicPoly_eval]

lemma scaledHarmonicPoly_hasDegreeAtMost
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) :
    (scaledHarmonicPoly (n := n) (r := r) f p).hasDegreeAtMost d := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hbase :
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).hasDegreeAtMost d := by
    refine hasDegreeAtMost_of_coeff_zero ?_ ?_
    intro S hS
    simpa using
      harmonicExtension_coeff_zero_of_high_degree (n := n) (r := r) f d hd hdeg S hS
  intro S hS
  have h0 :
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).coeff S = 0 := hbase S hS
  rw [scaledHarmonicPoly, MultilinearPoly.scaleByCard_coeff, h0]
  simp

/-- An interval-mass bound `A` for `scaledHarmonicPoly f p` under the standard Gaussian is an
interval-mass bound for `harmonicExtension f` under `𝒢_p`. -/
theorem gaussianMeanP_intervalIndicator_harmonicExtension_le_of_scaledPoly_interval_bound
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ)
    (p σ η A : ℝ)
    (hinterval :
      Gaussian.gaussianMean n
        (fun z => intervalIndicatorLocal σ η ((scaledHarmonicPoly (n := n) (r := r) f p).eval z))
        ≤ A) :
    gaussianMeanP n p
      (fun x => intervalIndicatorLocal σ η (harmonicExtension (n := n) (r := r) f x))
      ≤ A := by
  rw [gaussianMeanP_intervalIndicator_harmonicExtension_eq_gaussianMean_intervalIndicator_scaledPoly
    (n := n) (r := r) (f := f) (p := p) (σ := σ) (η := η)]
  exact hinterval

/-- If `scaledHarmonicPoly f p` has degree at most `1` and Gaussian variance `1`, then
`harmonicExtension f` lies in an interval of width `η ≥ 0` with `𝒢_p`-probability at most
`η / √(2π)`. -/
theorem gaussianMeanP_intervalIndicator_harmonicExtension_le_of_degreeAtMost_one_var_one
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p σ η : ℝ)
    (hdeg1 : (scaledHarmonicPoly (n := n) (r := r) f p).hasDegreeAtMost 1)
    (hvar1 :
      Gaussian.gaussianMean n
        (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
          (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2 = 1)
    (hη_nonneg : 0 ≤ η) :
    gaussianMeanP n p
      (fun x => intervalIndicatorLocal σ η (harmonicExtension (n := n) (r := r) f x))
      ≤ (1 / Real.sqrt (2 * Real.pi)) * η := by
  refine gaussianMeanP_intervalIndicator_harmonicExtension_le_of_scaledPoly_interval_bound
    (n := n) (r := r) (f := f) (p := p) (σ := σ) (η := η)
    (A := (1 / Real.sqrt (2 * Real.pi)) * η) ?_
  exact gaussianMean_intervalIndicator_eval_le_of_hasDegreeAtMost_one_var_one
    (n := n) (q := scaledHarmonicPoly (n := n) (r := r) f p) (σ := σ) (η := η)
    hdeg1 hvar1 hη_nonneg

/-- `gaussianMean_intervalIndicator_eval_le_of_singleton_norm_pos` transferred to
`harmonicExtension f` under `𝒢_p`. -/
theorem gaussianMeanP_intervalIndicator_harmonicExtension_le_of_scaledPoly_singleton_norm_pos
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p σ η t : ℝ)
    (hsing_pos :
      0 < Gaussian.SmallBall.singletonCoeffSqSum
        (scaledHarmonicPoly (n := n) (r := r) f p))
    (hη_nonneg : 0 ≤ η)
    (ht : 0 < t) :
    gaussianMeanP n p
      (fun x => intervalIndicatorLocal σ η (harmonicExtension (n := n) (r := r) f x))
      ≤
        (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
          (Gaussian.SmallBall.higherCoeffSqSum
              (scaledHarmonicPoly (n := n) (r := r) f p) +
            ∑ i : Fin n,
              (((scaledHarmonicPoly (n := n) (r := r) f p).coeff ({i} : Finset (Fin n))) -
                Gaussian.SmallBall.normalizedSingletonCoeff
                  (scaledHarmonicPoly (n := n) (r := r) f p) i) ^ 2) / t ^ 2 := by
  refine gaussianMeanP_intervalIndicator_harmonicExtension_le_of_scaledPoly_interval_bound
    (n := n) (r := r) (f := f) (p := p) (σ := σ) (η := η)
    (A := (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
      (Gaussian.SmallBall.higherCoeffSqSum
          (scaledHarmonicPoly (n := n) (r := r) f p) +
        ∑ i : Fin n,
          (((scaledHarmonicPoly (n := n) (r := r) f p).coeff ({i} : Finset (Fin n))) -
            Gaussian.SmallBall.normalizedSingletonCoeff
              (scaledHarmonicPoly (n := n) (r := r) f p) i) ^ 2) / t ^ 2) ?_
  exact gaussianMean_intervalIndicator_eval_le_of_singleton_norm_pos
    (n := n) (q := scaledHarmonicPoly (n := n) (r := r) f p) (σ := σ) (η := η) (t := t)
    hsing_pos hη_nonneg ht

/-- If `scaledHarmonicPoly f p` has Gaussian variance `1` and nonzero degree-one part, then for
`η ≥ 0` and `t > 0`, `harmonicExtension f` lies in `(σ, σ + η]` with `𝒢_p`-probability at most
`(η + 2t)/√(2π) + 3 W_{≥2} / t²`, where `W_{≥2}` is the Fourier weight of the scaled polynomial
above degree one. -/
theorem gaussianMeanP_intervalIndicator_harmonicExtension_le_of_scaledPoly_variance_one
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p σ η t : ℝ)
    (hvar1 :
      Gaussian.gaussianMean n
        (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
          (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2 = 1)
    (hsing_pos :
      0 < Gaussian.SmallBall.singletonCoeffSqSum
        (scaledHarmonicPoly (n := n) (r := r) f p))
    (hη_nonneg : 0 ≤ η)
    (ht : 0 < t) :
    gaussianMeanP n p
      (fun x => intervalIndicatorLocal σ η (harmonicExtension (n := n) (r := r) f x))
      ≤
        (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
          3 * Gaussian.SmallBall.higherCoeffSqSum
              (scaledHarmonicPoly (n := n) (r := r) f p) / t ^ 2 := by
  refine gaussianMeanP_intervalIndicator_harmonicExtension_le_of_scaledPoly_interval_bound
    (n := n) (r := r) (f := f) (p := p) (σ := σ) (η := η)
    (A := (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
      3 * Gaussian.SmallBall.higherCoeffSqSum
        (scaledHarmonicPoly (n := n) (r := r) f p) / t ^ 2) ?_
  have hmeas : Measurable (fun z : Fin n → ℝ =>
      (scaledHarmonicPoly (n := n) (r := r) f p).eval z) := by
    exact MultilinearPoly.measurable_eval (n := n) _
  rw [gaussianMean_intervalIndicatorLocal_eq_real_preimage_Ioc
    (n := n)
    (u := fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)
    hmeas (σ := σ) (η := η)]
  exact Gaussian.SmallBall.gaussianPi_real_interval_eval_le_of_variance_one
    (n := n) (q := scaledHarmonicPoly (n := n) (r := r) f p)
    (σ := σ) (η := η) (t := t) hvar1 hsing_pos hη_nonneg ht

end

end

end

end Invariance.FKMW
