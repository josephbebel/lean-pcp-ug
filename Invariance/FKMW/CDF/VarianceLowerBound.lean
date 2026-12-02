import Invariance.FKMW.CDF.BothEndpoints
open Finset

/-!
# Gaussian-side variance lower bound for the CDF corollary

For `f` of degree at most `d` on the slice with variance at least `1`, the Gaussian variance of the
scaled polynomial `scaledHarmonicPoly f p` is at least `1/2` once `n ≥ 8 d² / (p (1-p))`
(`gaussianVar_scaledHarmonicPoly_ge_half`). This discharges the extra hypothesis `hvar_pos` of
`cor_cdf_distance_explicit_of_carberyWright` in the proof of `cor_cdf_distance`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

section Aux

variable {n r : ℕ} [DecidableEq (Fin n)]

lemma degreeProj_add_fun (s : ℕ) (f g : Slice n r → ℝ) :
    degreeProj (m := n) (k := r) s (fun S => f S + g S) =
      fun S => degreeProj (m := n) (k := r) s f S + degreeProj (m := n) (k := r) s g S := by
  have h := map_add (SnCommutant.degreeProjOp (n := n) (r := r) s) f g
  simp only [SnCommutant.degreeProjOp_apply] at h
  funext S
  exact congrFun h S

omit [DecidableEq (Fin n)] in
lemma l2NormSq_const_fun [Nonempty (Slice n r)] (c : ℝ) :
    l2NormSq (n := n) (m := r) (fun _ : Slice n r => c) = c ^ 2 := by
  unfold l2NormSq l2Inner
  rw [show (fun S : Slice n r => c * c) = fun _ => c * c from rfl, avg_const]
  ring

omit [DecidableEq (Fin n)] in
lemma degreeDiagConst_zero_eq_one (hrn : r ≤ n) (p : ℝ) : degreeDiagConst n r p 0 = 1 := by
  rw [degreeDiagConst_zero]
  exact div_self (by exact_mod_cast (Nat.choose_pos hrn).ne')

/-- Adding a constant `c` to a slice function changes only its degree-`0` part, so the `𝒢_p` second
moment of the harmonic extension increases by `(avg f + c)² - (avg f)²`. -/
lemma gaussianSecondMoment_shift
    (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ) (c : ℝ) :
    gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r)
        (fun S => f S + c) x) ^ 2) =
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) +
        ((avg f + c) ^ 2 - (avg f) ^ 2) := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr hrn⟩⟩
  rw [gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
      (n := n) (r := r) hr hrn p hp_pos hp_lt_one,
    gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
      (n := n) (r := r) hr hrn p hp_pos hp_lt_one f]
  rw [Finset.sum_range_succ' _ (maxDeg n r), Finset.sum_range_succ' _ (maxDeg n r)]
  have htail : ∀ s ∈ Finset.range (maxDeg n r),
      degreeDiagConst n r p (s + 1) *
          l2NormSq (n := n) (m := r)
            (degreeProj (m := n) (k := r) (s + 1) (fun S => f S + c)) =
        degreeDiagConst n r p (s + 1) *
          l2NormSq (n := n) (m := r) (degreeProj (m := n) (k := r) (s + 1) f) := by
    intro s _
    have hz := degreeProj_const_eq_zero_of_pos (n := n) (r := r) (s := s + 1) hr hrn
      (Nat.succ_pos s) c
    have h := degreeProj_add_fun (n := n) (r := r) (s + 1) f (fun _ => c)
    rw [h, hz]
    simp
  rw [Finset.sum_congr rfl htail]
  have h0g : degreeProj (m := n) (k := r) 0 (fun S => f S + c) = fun _ => avg f + c := by
    rw [SpectralUtils.degreeProj_zero_eq_avg hr hrn]
    have : avg (fun S : Slice n r => f S + c) = avg f + c := by
      rw [avg_add, avg_const]
    simp [this]
  have h0f : degreeProj (m := n) (k := r) 0 f = fun _ => avg f := SpectralUtils.degreeProj_zero_eq_avg hr hrn f
  rw [h0g, h0f, l2NormSq_const_fun, l2NormSq_const_fun, degreeDiagConst_zero_eq_one hrn.le]
  ring

/-- The constant coefficient of the multilinear polynomial of `harmonicExtension f` is `avg f`. -/
lemma coeffEmpty_harmonicExtension_eq_avg
    (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ) :
    (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).coeff ∅ = avg f := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hshift := gaussianSecondMoment_shift (n := n) (r := r) hr hrn p hp_pos hp_lt_one f 1
  rw [gaussianMeanP_harmonicExtension_sq_eq_sum_coeff_sq_weighted (n := n) (r := r)
      (fun S => f S + 1) p hp_pos hp_lt_one,
    gaussianMeanP_harmonicExtension_sq_eq_sum_coeff_sq_weighted (n := n) (r := r)
      f p hp_pos hp_lt_one] at hshift
  have hHE : harmonicExtension (n := n) (r := r) (fun S => f S + 1) =
      fun x => harmonicExtension (n := n) (r := r) f x + 1 := by
    have h1 : (fun S : Slice n r => f S + 1) = f + (fun _ : Slice n r => (1 : ℝ)) := rfl
    rw [h1, harmonicExtension_add (le_of_lt hrn) f _, harmonicExtension_const (le_of_lt hrn)]
    rfl
  set a : Finset (Fin n) → ℝ :=
    fun U => (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).coeff U with ha
  have hcoef : ∀ U : Finset (Fin n),
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) (fun S => f S + 1))).coeff U =
        a U + (if U = ∅ then 1 else 0) := by
    intro U
    rw [hHE]
    by_cases hU : U = ∅
    · subst hU
      simp [toMultilinearPoly_coeff, a]
    · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
      have h0 := toMultilinearPoly_const_coeff_zero (n := n) 1 U hne
      simp only [toMultilinearPoly_coeff] at h0
      have hsplit : (∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) *
            (harmonicExtension (n := n) (r := r) f (indicatorVec T) + 1)) =
          (∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) *
            harmonicExtension (n := n) (r := r) f (indicatorVec T)) +
          ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * 1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun T _ => by ring)
      simp only [toMultilinearPoly_coeff, hsplit, h0, hU, a, ite_false, add_zero]
  have hsum : ∑ S : Finset (Fin n), (p * (1 - p)) ^ S.card *
        (a S + (if S = ∅ then (1 : ℝ) else 0)) ^ 2 =
      ∑ S : Finset (Fin n), (p * (1 - p)) ^ S.card * a S ^ 2 + (2 * a ∅ + 1) := by
    have hterm : ∀ S : Finset (Fin n), (p * (1 - p)) ^ S.card *
        (a S + (if S = ∅ then (1 : ℝ) else 0)) ^ 2 =
        (p * (1 - p)) ^ S.card * a S ^ 2 + (if S = ∅ then 2 * a ∅ + 1 else 0) := by
      intro S
      by_cases hS : S = ∅
      · subst hS; simp; ring
      · simp [hS]
    rw [Finset.sum_congr rfl (fun S _ => hterm S), Finset.sum_add_distrib]
    simp
  simp only [hcoef] at hshift
  rw [hsum] at hshift
  have : a ∅ = avg f := by nlinarith [hshift]
  simpa [a] using this

/-- Gaussian second moment of `harmonicExtension f` splits into the mean and the centered part. -/
lemma gaussianSecondMoment_eq_avg_sq_add_centered [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ) :
    gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) =
      (avg f) ^ 2 + gaussianMeanP n p (fun x =>
        (harmonicExtension (n := n) (r := r) (CenteredSlice.centered f) x) ^ 2) := by
  have h := gaussianSecondMoment_shift (n := n) (r := r) hr hrn p hp_pos hp_lt_one
    (CenteredSlice.centered f) (avg f)
  have hfun : (fun S : Slice n r => CenteredSlice.centered f S + avg f) = f := by
    funext S
    simp [CenteredSlice.centered_def]
  rw [hfun, CenteredSlice.avg_centered_eq_zero] at h
  rw [h]
  ring

end Aux

/-- The Gaussian variance of `scaledHarmonicPoly f p` is at least `1/2` when `p = r/n ∈ (0, 1)`,
`f` has degree at most `d`, the slice variance of `f` is at least `1`, and
`n ≥ 8 d² / (p (1-p))`. The proof compares the `L²` norms of the centered `f` on the slice and of
its harmonic extension under `μ_p` (`harmonicExtension_norm_cube_comparable`). -/
theorem gaussianVar_scaledHarmonicPoly_ge_half
    {n r : ℕ} (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ 8 * (d : ℝ) ^ 2 / (p * (1 - p)))
    (hVar : 1 ≤ avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2) :
    (1 : ℝ) / 2 ≤
      Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
        (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2 := by
  have hr_pos : 0 < r := CenteredSlice.r_pos_of_prob_ratio (n := n) (r := r) hn_pos hp hp_pos
  have hr_lt_n : r < n := CenteredSlice.r_lt_n_of_prob_ratio (n := n) (r := r) hn_pos hp hp_lt_one
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr_pos hr_lt_n⟩⟩
  -- Second moment of the scaled polynomial.
  have hq2 : Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) =
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) := by
    rw [gaussianMeanP_harmonicExtension_sq_eq_gaussianMean_scaled_sq]
    congr 1
    funext z
    simp [scaledHarmonicPoly_eval]
  -- Mean of the scaled polynomial.
  have hq1 : Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z) =
      avg f := by
    have hmul := Gaussian.Multilinear.gaussianMean_eval_mul
      (scaledHarmonicPoly (n := n) (r := r) f p) (MultilinearPoly.const n 1)
    have hconst_eval : ∀ x : Fin n → ℝ, (MultilinearPoly.const n 1).eval x = 1 := by
      intro x
      unfold MultilinearPoly.eval MultilinearPoly.const
      rw [Fintype.sum_eq_single ∅]
      · simp
      · intro S hS
        simp [hS]
    simp only [hconst_eval, mul_one] at hmul
    rw [hmul]
    have hsum : ∑ S : Finset (Fin n),
        (scaledHarmonicPoly (n := n) (r := r) f p).coeff S * (MultilinearPoly.const n (1 : ℝ)).coeff S =
        (scaledHarmonicPoly (n := n) (r := r) f p).coeff ∅ := by
      rw [Fintype.sum_eq_single ∅]
      · simp [MultilinearPoly.const]
      · intro S hS
        simp [MultilinearPoly.const, hS]
    rw [hsum]
    unfold scaledHarmonicPoly
    simp only [MultilinearPoly.scaleByCard_coeff, Finset.card_empty, pow_zero, one_mul]
    exact coeffEmpty_harmonicExtension_eq_avg (n := n) (r := r) hr_pos hr_lt_n p hp_pos hp_lt_one f
  rw [hq2, hq1, gaussianSecondMoment_eq_avg_sq_add_centered (n := n) (r := r) hr_pos hr_lt_n p
    hp_pos hp_lt_one f]
  -- The remaining quantity is the Gaussian second moment of the centered extension.
  have hG0 : gaussianMeanP n p (fun x =>
        (harmonicExtension (n := n) (r := r) (CenteredSlice.centered f) x) ^ 2) =
      cubeL2Sq n p (fun x => harmonicExtension (n := n) (r := r) (CenteredSlice.centered f)
        (fun i => if x i then 1 else 0)) :=
    (cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP (n := n) (r := r)
      (CenteredSlice.centered f) p hp_pos hp_lt_one).symm
  have hd0 : d ≤ harmonicExtensionDegree (CenteredSlice.centered f) := by
    simpa [harmonicExtensionDegree] using hd
  have hdeg0 : ∀ s : ℕ, d < s → degreeProj s (CenteredSlice.centered f) = 0 :=
    CenteredSlice.degreeProj_vanish_of_centered (n := n) (r := r) f (hr := hr_pos) (hrn := hr_lt_n) hdeg
  have hp_pos' : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hn_pos_R : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_large1 : (n : ℝ) ≥ (d : ℝ) ^ 2 / (p * (1 - p)) := by
    have h8 : (d : ℝ) ^ 2 / (p * (1 - p)) ≤ 8 * (d : ℝ) ^ 2 / (p * (1 - p)) := by
      apply div_le_div_of_nonneg_right _ hp_pos'.le
      nlinarith [sq_nonneg (d : ℝ)]
    exact le_trans h8 hn_large
  have cmp : |avg (fun S : Slice n r => (CenteredSlice.centered f S) ^ 2) -
        cubeL2Sq n p (fun x => harmonicExtension (n := n) (r := r) (CenteredSlice.centered f)
          (fun i => if x i then 1 else 0))| ≤
      (4 * ((d : ℝ) ^ 2 / (p * (1 - p) * n))) *
        avg (fun S : Slice n r => (CenteredSlice.centered f S) ^ 2) :=
    harmonicExtension_norm_cube_comparable (n := n) (r := r) (CenteredSlice.centered f) d hd0 hdeg0 p hp
      (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large1
  have hvar : avg (fun S : Slice n r => (CenteredSlice.centered f S) ^ 2) =
      avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 :=
    CenteredSlice.var_centered_eq_var (n := n) (r := r) f
  have hκ : (d : ℝ) ^ 2 / (p * (1 - p) * n) ≤ 1 / 8 := by
    rw [div_le_iff₀ (mul_pos hp_pos' hn_pos_R)]
    have hmul : 8 * (d : ℝ) ^ 2 ≤ n * (p * (1 - p)) := by
      have := (div_le_iff₀ hp_pos').1 (show 8 * (d : ℝ) ^ 2 / (p * (1 - p)) ≤ n from hn_large)
      linarith
    nlinarith
  have hκ0 : 0 ≤ (d : ℝ) ^ 2 / (p * (1 - p) * n) :=
    div_nonneg (sq_nonneg _) (mul_pos hp_pos' hn_pos_R).le
  rw [hG0]
  set S2 := avg (fun S : Slice n r => (CenteredSlice.centered f S) ^ 2) with hS2
  set C2 := cubeL2Sq n p (fun x => harmonicExtension (n := n) (r := r) (CenteredSlice.centered f)
        (fun i => if x i then 1 else 0)) with hC2
  have hS2ge : 1 ≤ S2 := by rw [hvar]; exact hVar
  have hlow := (abs_le.1 cmp).2
  nlinarith [mul_nonneg hκ0 (by linarith : (0 : ℝ) ≤ S2)]

end

end

end

end Invariance.FKMW
