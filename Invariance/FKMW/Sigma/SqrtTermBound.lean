import Slice.Harmonic.NormComparison
import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Projection.Numeric
open Finset

/-!
# The Gaussian second moment of the centered harmonic extension

`sqrt_gaussianMeanP_harmonicExtension_sub_avg_sq_le_two`: if `f` on the slice has degree at most
`d`, variance at most `1`, `p = r/n ∈ (0, 1)` and `n ≥ d²/(p(1-p))`, then
`√(𝔼_𝒢[(F - avg f)²]) ≤ 2`, where `F` is the harmonic extension of `f`.

The proof writes the Gaussian second moment through the degree decomposition
(`gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst`), bounds each
coefficient `degreeDiagConst n r p s` by `4` for `s ≤ d`, and uses Parseval on the slice.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- For `f` of degree at most `d` with variance at most `1`, `p = r/n ∈ (0, 1)` and
`n ≥ d²/(p(1-p))`: `√(𝔼_𝒢[(harmonicExtension f - avg f)²]) ≤ 2`. -/
lemma sqrt_gaussianMeanP_harmonicExtension_sub_avg_sq_le_two
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1) :
    Real.sqrt (gaussianMeanP n p (fun x =>
      (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ))) ≤ (2 : ℝ) := by
  classical
  have : DecidableEq (Fin n) := Classical.decEq _
  -- Normalize `DecidableEq` to the canonical instance to avoid instance-mismatch in `simp`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst

  have hr_pos : 0 < r :=
    hr_pos_of_hp_pos (n := n) (r := r) (p := p) hn_pos hp hp_pos
  have hr_lt_n : r < n :=
    hr_lt_n_of_hp_lt_one (n := n) (r := r) (p := p) hn_pos hp hp_lt_one
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hr_lt_n
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hnr_posR : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast hnr_pos
  have hnr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  have hnr_posR' : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
    simpa [hnr_cast] using hnr_posR

  -- Nonemptiness of the slice (needed for `avg`/`l2NormSq` lemmas).
  have : Nonempty (Slice n r) :=
    ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr_pos hr_lt_n⟩⟩

  let μ : ℝ := avg f
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  have havg0 : avg f0 = 0 := by
    simpa [f0] using (CenteredSlice.avg_centered_eq_zero (f := f))

  have hhe0 :
      harmonicExtension (n := n) (r := r) f0 =
        fun x => harmonicExtension (n := n) (r := r) f x - μ := by
    simpa [f0, μ] using
      (CenteredSlice.harmonicExtension_centered_eq_sub_avg (hrn := hrn) (f := f))

  have hmoment :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ (2 : ℕ)) =
        gaussianMeanP n p (fun x =>
          (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
    simpa [f0] using
      (CenteredSlice.gaussianCenteredSecondMoment_eq (hrn := hrn) (p := p) (f := f))

  -- `f0` has the same high-degree truncation as `f` since constants live in degree 0.
  have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
    simpa [f0] using
      (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
        (hr := hr_pos) (hrn := hr_lt_n) hdeg)

  -- Coarse bound `degreeDiagConst ≤ 4` for degrees `s ≤ d`.
  have hdegConst_le4 : ∀ s : ℕ, s ≤ d → degreeDiagConst n r p s ≤ (4 : ℝ) := by
    intro s hs_le_d
    have hd_sq_r : d ^ 2 ≤ r :=
      hd_sq_le_r_of_hn_large' (n := n) (r := r) (d := d) (p := p)
        hn_pos hp hp_pos hp_lt_one (by
          simpa [pow_two, Nat.cast_pow] using hn_large)
    have hd_sq_nr : d ^ 2 ≤ n - r :=
      hd_sq_le_n_sub_r_of_hn_large' (n := n) (r := r) (d := d) (p := p)
        hn_pos hp hp_pos hp_lt_one (by
          simpa [pow_two, Nat.cast_pow] using hn_large)
    have hs_sq_r : s ^ 2 ≤ r := le_trans (Nat.pow_le_pow_left hs_le_d 2) hd_sq_r
    have hs_sq_nr : s ^ 2 ≤ n - r := le_trans (Nat.pow_le_pow_left hs_le_d 2) hd_sq_nr
    have hs_le_r : s ≤ r := by
      by_cases hs0 : s = 0
      · subst hs0; exact Nat.zero_le _
      have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      have hs_le_sq : s ≤ s ^ 2 := by
        have h1 : 1 ≤ s := Nat.succ_le_iff.2 hs_pos
        -- `s = s*1 ≤ s*s = s^2`.
        simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          (Nat.mul_le_mul_left s h1)
      exact le_trans hs_le_sq hs_sq_r
    have hs_le_nr : s ≤ n - r := by
      by_cases hs0 : s = 0
      · subst hs0; exact Nat.zero_le _
      have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      have hs_le_sq : s ≤ s ^ 2 := by
        have h1 : 1 ≤ s := Nat.succ_le_iff.2 hs_pos
        simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          (Nat.mul_le_mul_left s h1)
      exact le_trans hs_le_sq hs_sq_nr

    have hcoef_le :
        degreeDiagConst n r p s ≤
          (1 + (s : ℝ) ^ 2 / r) * (1 + (s : ℝ) ^ 2 / (n - r)) := by
      -- The lemma is stated with `p = r/n`.
      simpa [hp] using
        (degreeDiagConst_le_mul_one_add_sq_div_mul_one_add_sq_div (n := n) (r := r) (s := s)
          (hn_pos := hn_pos) (hrn := hrn)
          (hr_pos := hr_pos) (hnr_pos := hnr_pos)
          (hs_le_r := hs_le_r) (hs_le_nr := hs_le_nr)
          (hs_sq_r := hs_sq_r) (hs_sq_nr := hs_sq_nr)
          (p := p) (hp := hp))
    have hcoef_le' :
        degreeDiagConst n r p s ≤
          (1 + (s : ℝ) ^ 2 / r) * (1 + (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ))) := by
      simpa [hnr_cast] using hcoef_le

    have hs_sq_rR : (s : ℝ) ^ 2 ≤ (r : ℝ) := by
      have : ((s ^ 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs_sq_r
      simpa [Nat.cast_pow] using this
    have hs_sq_nrR : (s : ℝ) ^ 2 ≤ ((n - r : ℕ) : ℝ) := by
      have : ((s ^ 2 : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast hs_sq_nr
      simpa [Nat.cast_pow] using this
    have hs_sq_nrR' : (s : ℝ) ^ 2 ≤ (n : ℝ) - (r : ℝ) := by
      simpa [hnr_cast] using hs_sq_nrR

    have hfac1 : 1 + (s : ℝ) ^ 2 / r ≤ (2 : ℝ) := by
      have hdiv : (s : ℝ) ^ 2 / r ≤ (1 : ℝ) := (div_le_one hr_posR).2 hs_sq_rR
      have := add_le_add_left hdiv (1 : ℝ)
      norm_num at this ⊢
      simpa [add_comm] using this
    have hfac2 : 1 + (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ)) ≤ (2 : ℝ) := by
      have hdiv : (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ)) ≤ (1 : ℝ) := (div_le_one hnr_posR').2 hs_sq_nrR'
      have := add_le_add_left hdiv (1 : ℝ)
      norm_num at this ⊢
      simpa [add_comm] using this
    have hprod : (1 + (s : ℝ) ^ 2 / r) * (1 + (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ))) ≤ (4 : ℝ) := by
      have hnonneg1 : 0 ≤ 1 + (s : ℝ) ^ 2 / r := by
        have : 0 ≤ (s : ℝ) ^ 2 / r := div_nonneg (sq_nonneg _) hr_posR.le
        exact add_nonneg (by positivity) this
      have hnonneg2 : 0 ≤ 1 + (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ)) := by
        have : 0 ≤ (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ)) :=
          div_nonneg (sq_nonneg _) hnr_posR'.le
        exact add_nonneg (by positivity) this
      have :=
        mul_le_mul hfac1 hfac2 hnonneg2 (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
      norm_num at this ⊢
      exact this
    exact le_trans hcoef_le' hprod

  -- Diagonalize the Gaussian square and bound each degree contribution by `4`.
  have hgauss_sq_le :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ 2) ≤
        (4 : ℝ) * l2NormSq (n := n) (m := r) f0 := by
    have hdiag :=
      gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
        (n := n) (r := r) (hr := hr_pos) (hrn := hr_lt_n) (p := p) hp_pos hp_lt_one f0
    -- Turn the equality into a bound using pointwise coefficient control.
    have hsum_le :
        (∑ s ∈ Finset.range (maxDeg n r + 1),
              degreeDiagConst n r p s *
                l2NormSq (n := n) (m := r) (degreeProj (m := n) (k := r) s f0))
          ≤
          (∑ s ∈ Finset.range (maxDeg n r + 1),
              (4 : ℝ) *
                l2NormSq (n := n) (m := r) (degreeProj (m := n) (k := r) s f0)) := by
      refine Finset.sum_le_sum ?_
      intro s hs
      have hs_le : s ≤ maxDeg n r := Nat.le_of_lt_succ (Finset.mem_range.1 hs)
      have hL2_nonneg :
          0 ≤ l2NormSq (n := n) (m := r) (degreeProj (m := n) (k := r) s f0) :=
        l2NormSq_nonneg (n := n) (r := r) (degreeProj (m := n) (k := r) s f0)
      by_cases hsd : s ≤ d
      · have hcoef : degreeDiagConst n r p s ≤ (4 : ℝ) := hdegConst_le4 s hsd
        exact mul_le_mul_of_nonneg_right hcoef hL2_nonneg
      · have hsd' : d < s := Nat.lt_of_not_ge hsd
        have hproj0 : degreeProj (m := n) (k := r) s f0 = 0 := hdeg0 s hsd'
        simp [hproj0, l2NormSq, l2Inner, Probability.avg]
    -- Pull out the constant and use Parseval on the slice.
    have hparseval :
        l2NormSq (n := n) (m := r) f0 =
          ∑ s ∈ Finset.range (maxDeg n r + 1),
            l2NormSq (n := n) (m := r) (degreeProj (m := n) (k := r) s f0) :=
      (l2NormSq_eq_sum_degreeProj_l2NormSq (n := n) (r := r) (hr := hr_pos) (hrn := hr_lt_n) f0)
    calc
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ 2)
          =
          ∑ s ∈ Finset.range (maxDeg n r + 1),
            degreeDiagConst n r p s *
              l2NormSq (n := n) (m := r) (degreeProj (m := n) (k := r) s f0) := by
            simpa using hdiag
      _ ≤ ∑ s ∈ Finset.range (maxDeg n r + 1),
            (4 : ℝ) *
              l2NormSq (n := n) (m := r) (degreeProj (m := n) (k := r) s f0) := hsum_le
      _ = (4 : ℝ) *
            ∑ s ∈ Finset.range (maxDeg n r + 1),
              l2NormSq (n := n) (m := r) (degreeProj (m := n) (k := r) s f0) := by
            rw [Finset.mul_sum]
      _ ≤ (4 : ℝ) * l2NormSq (n := n) (m := r) f0 := by
            rw [hparseval]

  -- Use the variance hypothesis to bound `‖f0‖_2^2 ≤ 1`.
  have hf0_l2_le_one : l2NormSq (n := n) (m := r) f0 ≤ (1 : ℝ) := by
    have hvar0 : avg (fun S : Slice n r => f0 S ^ 2) - (avg f0) ^ 2 ≤ 1 := by
      simpa [f0] using (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)
    have hl2 :
        l2NormSq (n := n) (m := r) f0 = avg (fun S : Slice n r => f0 S ^ 2) := by
      simp [l2NormSq, l2Inner, Probability.avg, pow_two]
    simpa [hl2, havg0] using hvar0

  have hgauss_le_four :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ 2) ≤ (4 : ℝ) := by
    have : (4 : ℝ) * l2NormSq (n := n) (m := r) f0 ≤ (4 : ℝ) := by
      have h4 : 0 ≤ (4 : ℝ) := by norm_num
      have := mul_le_mul_of_nonneg_left hf0_l2_le_one h4
      simpa using this
    exact le_trans hgauss_sq_le this

  -- Convert to the desired `sqrt` bound.
  have hsqrt :
      Real.sqrt (gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ (2 : ℕ)))
        ≤ (2 : ℝ) := by
    have h2 : 0 ≤ (2 : ℝ) := by norm_num
    -- `sqrt x ≤ 2` iff `x ≤ 4`.
    have : gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ (2 : ℕ)) ≤ (2 : ℝ) ^ 2 := by
      simpa [show (2 : ℝ) ^ 2 = (4 : ℝ) by norm_num] using hgauss_le_four
    exact (Real.sqrt_le_left h2).2 this

  -- Rewrite `f0` back to `f - avg f`.
  rw [← hmoment]
  exact hsqrt

end

end

end

end Invariance.FKMW
