import Invariance.FKMW.Cutoff.StandardizedWeight
import Mathlib.Algebra.Order.Field.Basic
open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real

/-!
# Cutoff-mixture bound for the triangular bump

The cutoff-mixture bound in the proof of the invariance theorem of Filmus–Kindler–Mossel–Wimmer,
specialized to the triangular bump `triBump σ` and the standardized weight `S`.

The similar-slices bound, valid on interior slices `0 < k < n`, is turned into the step bound
required by `SliceCutoffMixture.abs_cutoff_mixture_sub_le_of_hstep_on_support`; the support of
the cutoff lies in the interior when `n` is large.
-/

section
open Slice Probability Boolean

open StandardizedWeight CutoffBump SliceCutoffMixture

variable {n r : ℕ}

lemma s_pos (hn_pos : 0 < n) {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 < StandardizedWeight.s n p := by
  simpa [StandardizedWeight.s, mul_assoc, mul_left_comm, mul_comm] using
    (SliceCutoffMixture.sqrt_pos_of_hp (n := n) (p := p) hn_pos hp_pos hp_lt_one)

lemma abs_div_le_of_triBump_ne_zero {σ t s : ℝ}
    (hσ_pos : 0 < σ) (hne : CutoffBump.triBump σ (t / s) ≠ 0) :
    |t / s| ≤ σ := by
  have : ¬ σ < |t / s| := by
    intro hlt
    have := CutoffBump.triBump_eq_zero_of_abs_gt (σ := σ) (t := t / s) hσ_pos hlt
    exact hne (by simpa using this)
  exact le_of_not_gt this

lemma abs_sub_le_sigma_mul_s_of_triBump_ne_zero {σ : ℝ} (hσ_pos : 0 < σ)
    {k : ℕ} {s : ℝ} (hs_pos : 0 < s)
    (hne : CutoffBump.triBump σ (((k : ℝ) - (r : ℝ)) / s) ≠ 0) :
    |(k : ℝ) - (r : ℝ)| ≤ σ * s := by
  have habs_le : |((k : ℝ) - (r : ℝ)) / s| ≤ σ :=
    abs_div_le_of_triBump_ne_zero (σ := σ) (t := (k : ℝ) - (r : ℝ)) (s := s) hσ_pos hne
  have := mul_le_mul_of_nonneg_right habs_le (le_of_lt hs_pos)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  simpa [abs_div, abs_of_pos hs_pos, div_eq_mul_inv, hs_ne, mul_assoc, mul_left_comm, mul_comm]
    using this

lemma s_le_cast_r_of_hn_large
    (hn_pos : 0 < n) {p : ℝ} (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {d : ℕ} (hd_pos : 0 < d)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    StandardizedWeight.s n p ≤ (r : ℝ) := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hden_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hn_large' : (d ^ 2 : ℝ) / (p * (1 - p)) ≤ (n : ℝ) := hn_large
  have hd2_ge_one : (1 : ℝ) ≤ (d ^ 2 : ℝ) := by
    have hd1 : (1 : ℕ) ≤ d := Nat.succ_le_iff.2 hd_pos
    have hd_le_sq : d ≤ d ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left d hd1
    have hd2 : (1 : ℕ) ≤ d ^ 2 := le_trans hd1 hd_le_sq
    exact_mod_cast hd2
  have hn_inv : (1 : ℝ) / (p * (1 - p)) ≤ (n : ℝ) := by
    have h1 :
        (1 : ℝ) / (p * (1 - p)) ≤ (d ^ 2 : ℝ) / (p * (1 - p)) := by
      exact div_le_div_of_nonneg_right hd2_ge_one (le_of_lt hden_pos)
    exact le_trans h1 hn_large'

  -- From `n ≥ 1/(p(1-p))` we get `p*n ≥ 1/(1-p)`.
  have hp_mul : p * ((1 : ℝ) / (p * (1 - p))) ≤ p * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hn_inv (le_of_lt hp_pos)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hp_mul' : (1 : ℝ) / (1 - p) ≤ p * (n : ℝ) := by
    have hp_mul'' : p * ((1 - p)⁻¹ * p⁻¹) ≤ p * (n : ℝ) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hp_mul
    have : (1 - p)⁻¹ ≤ p * (n : ℝ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm, hp_ne] using hp_mul''
    simpa [div_eq_mul_inv] using this

  -- `1 - p ≤ 1 ≤ 1/(1-p)`.
  have h_one_le_one_div : (1 : ℝ) ≤ 1 / (1 - p) := by
    have hp1_le_one : 1 - p ≤ 1 := by
      simpa using sub_le_self (1 : ℝ) (le_of_lt hp_pos)
    simpa using (one_le_one_div hp1_pos hp1_le_one)
  have h_one_sub_le : (1 - p) ≤ 1 / (1 - p) := by
    have : (1 - p) ≤ (1 : ℝ) := by
      simpa using sub_le_self (1 : ℝ) (le_of_lt hp_pos)
    exact le_trans this h_one_le_one_div

  have hp_n_ge : (1 - p) ≤ p * (n : ℝ) := le_trans h_one_sub_le hp_mul'

  -- Bound `s ≤ p*n` using `Real.sqrt_le_iff`.
  have hp_n_nonneg : 0 ≤ p * (n : ℝ) := by
    have hn_posR : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    exact mul_nonneg (le_of_lt hp_pos) hn_posR
  have hsq : p * (1 - p) * (n : ℝ) ≤ (p * (n : ℝ)) ^ 2 := by
    -- `(1-p) ≤ p*n` implies `p*(1-p)*n ≤ p*n*p*n`.
    have := mul_le_mul_of_nonneg_right hp_n_ge hp_n_nonneg
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
  have hs_le_pn : StandardizedWeight.s n p ≤ p * (n : ℝ) := by
    have := (Real.sqrt_le_iff).2 ⟨hp_n_nonneg, by
      simpa [StandardizedWeight.s, mul_assoc, mul_left_comm, mul_comm] using hsq⟩
    simpa [StandardizedWeight.s, mul_assoc, mul_left_comm, mul_comm] using this

  have hrnp : (r : ℝ) = (n : ℝ) * p := Invariance.FKMW.cast_r_eq_n_mul_p_of_hp (n := n) (r := r) hn_pos hp
  simpa [hrnp, mul_assoc, mul_left_comm, mul_comm] using hs_le_pn

lemma r_le_n_sub_r_of_hp_le_half (hrn : r ≤ n) (hn_pos : 0 < n)
    {p : ℝ} (hp : p = (r : ℝ) / n) (hp_le_half : p ≤ 1/2) :
    r ≤ n - r := by
  -- From `p = r/n ≤ 1/2` deduce `2*r ≤ n`, hence `r ≤ n-r`.
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hr_div_le : (r : ℝ) / n ≤ (1/2 : ℝ) := by simpa [hp] using hp_le_half
  have h2r_le : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
    have := (div_le_iff₀ hn_posR).1 hr_div_le
    have :=
      mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have h2r_le_nat : 2 * r ≤ n := by exact_mod_cast h2r_le
  have hr_add : r + r ≤ n := by simpa [Nat.two_mul] using h2r_le_nat
  exact (Nat.le_sub_iff_add_le hrn).2 hr_add

/-- Main cutoff-mixture inequality with `φ = triBump σ` and
`g(x) = ψ (harmonicExtensionBool f x)`, using only a step bound on the support of the cutoff. -/
theorem abs_cutoff_mixture_sub_le_triBump_harmonicExtensionBool
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) (hd_pos : 0 < d)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) :
    let g : (Fin n → Bool) → ℝ := fun x => ψ (harmonicExtensionBool f x)
    let φ : ℝ → ℝ := CutoffBump.triBump σ
    let s : ℝ := StandardizedWeight.s n p
    |cubeMeanP n p (fun x => g x * φ (StandardizedWeight.SBool n r p x)) -
        (sliceAvgBool n r g) * cubeMeanP n p (fun x => φ (StandardizedWeight.SBool n r p x))|
      ≤
      (σ * s *
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))))
        * cubeMeanP n p (fun x => φ (StandardizedWeight.SBool n r p x)) := by
  intro g φ s
  classical
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hs_pos : 0 < s := s_pos (n := n) (hn_pos := hn_pos) (p := p) hp_pos hp_lt_one
  have hs_le_r : s ≤ (r : ℝ) :=
    s_le_cast_r_of_hn_large (n := n) (r := r) (hn_pos := hn_pos)
      (p := p) (hp := hp) hp_pos hp_lt_one (d := d) hd_pos hn_large
  have hr_le_nsubr : r ≤ n - r := r_le_n_sub_r_of_hp_le_half (n := n) (r := r) hrn hn_pos hp hp_le_half
  have hs_le_nsubr : s ≤ ((n - r : ℕ) : ℝ) := by
    exact le_trans hs_le_r (by exact_mod_cast hr_le_nsubr)

  have hφ_nonneg : ∀ t, 0 ≤ φ t := by intro t; exact CutoffBump.triBump_nonneg σ t
  have hφ_zero : ∀ t, σ < |t| → φ t = 0 := by
    intro t ht
    exact CutoffBump.triBump_eq_zero_of_abs_gt (σ := σ) (t := t) hσ_pos ht

  have hstepConst_nonneg :
      0 ≤ (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
    exact mul_nonneg (le_of_lt hC_pos) (Real.sqrt_nonneg _)

  -- Step bound restricted to the support of the cutoff.
  have hstep_support :
      ∀ k : ℕ, k ≤ n → φ (((k : ℝ) - (r : ℝ)) / s) ≠ 0 →
        |sliceAvgBool n r g - sliceAvgBool n k g| ≤
          |(r : ℝ) - (k : ℝ)| *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
    intro k hk_le hk_cut_ne
    -- cutoff support => `|k-r| ≤ σ*s` and hence `|k-r| ≤ s`.
    have habs_cast_le : |(k : ℝ) - (r : ℝ)| ≤ σ * s :=
      abs_sub_le_sigma_mul_s_of_triBump_ne_zero (r := r) (σ := σ) hσ_pos (k := k) (s := s) hs_pos hk_cut_ne
    have hσ_le_one : σ ≤ (1 : ℝ) := le_of_lt hσ_lt_one
    have habs_le_s : |(k : ℝ) - (r : ℝ)| ≤ s := by
      have : σ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hσ_le_one (le_of_lt hs_pos)
      exact le_trans habs_cast_le (by simpa using this)
    -- Interior: show `0 < k` and `k < n` (needed by the SimilarSlices lemma).
    have hσs_lt_r : σ * s < (r : ℝ) := by
      have : σ * s < s := by
        simpa using mul_lt_mul_of_pos_right hσ_lt_one hs_pos
      exact lt_of_lt_of_le this hs_le_r
    have hσs_lt_nsubr : σ * s < ((n - r : ℕ) : ℝ) := by
      have : σ * s < s := by
        simpa using mul_lt_mul_of_pos_right hσ_lt_one hs_pos
      exact lt_of_lt_of_le this hs_le_nsubr

    have hk_pos : 0 < k := by
      -- If `k=0`, then `|k-r| = r`, contradiction with `|k-r| ≤ σ*s < r`.
      cases k with
      | zero =>
          have h0 : |(0 : ℝ) - (r : ℝ)| ≤ σ * s := by simpa using habs_cast_le
          have hr_le : (r : ℝ) ≤ σ * s := by
            have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.zero_le r)
            simpa [sub_eq_add_neg, abs_neg, abs_of_nonneg hr_nonneg] using h0
          have : False := (not_lt_of_ge hr_le) hσs_lt_r
          exact this.elim
      | succ k =>
          exact Nat.succ_pos _

    have hk_lt : k < n := by
      -- If `k=n`, then `|k-r| = n-r`, contradiction with `|k-r| ≤ σ*s < n-r`.
      rcases Nat.lt_or_eq_of_le hk_le with hklt | hk_eq
      · exact hklt
      · have : |(n : ℝ) - (r : ℝ)| ≤ σ * s := by
          simpa [hk_eq] using habs_cast_le
        have hnr_le : ((n - r : ℕ) : ℝ) ≤ σ * s := by
          have hnr_nonneg : 0 ≤ (n : ℝ) - (r : ℝ) :=
            sub_nonneg.mpr (Nat.cast_le.2 hrn)
          simpa [abs_of_nonneg hnr_nonneg, Nat.cast_sub hrn] using this
        have : False := (not_lt_of_ge hnr_le) hσs_lt_nsubr
        exact this.elim

    -- Apply the SimilarSlices step bound: cutoff support implies the `|k-r| ≤ √(p(1-p)n)` window.
    have hclose :
        |(k : ℝ) - (r : ℝ)| ≤ Real.sqrt (p * (1 - p) * n) := by
      have h' : |(k : ℝ) - (r : ℝ)| ≤ StandardizedWeight.s n p := by
        -- Use definitional equality (`s` is the `let`-bound `StandardizedWeight.s n p`) without simp rewriting.
        change |(k : ℝ) - (r : ℝ)| ≤ s
        exact habs_le_s
      -- Avoid rewriting `sqrt(a*b)` into `sqrt(a)*sqrt(b)` here; SimilarSlices wants the unfactored form.
      dsimp [StandardizedWeight.s] at h'
      simpa [mul_assoc, mul_left_comm, mul_comm] using h'

    have hstep :=
      abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst_of_abs_sub_le_sqrt_mul
        (n := n) (r := r) (k := k) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ)
        (hVar := hVar) (hMean := hMean)
        (hk_le := hk_le) (hk_pos := hk_pos) (hk_lt := hk_lt)
        (hclose := by simpa [abs_sub_comm] using hclose)
    simpa [g, abs_sub_comm, mul_assoc, mul_left_comm, mul_comm] using hstep

  have hmain :=
    SliceCutoffMixture.abs_cutoff_mixture_sub_le_of_hstep_on_support
      (n := n) (r := r)
      (hn_pos := hn_pos) (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (g := g)
      (φ := φ) (σ := σ)
      (hφ_nonneg := hφ_nonneg)
      (hφ_zero_of_abs_gt := hφ_zero)
      (stepConst :=
        (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))))
      (hstepConst_nonneg := hstepConst_nonneg)
      (by
        intro k hk hcut
        exact hstep_support k hk hcut)
  -- `simp` normalizes the RHS into a slightly different parenthesization (pulling out `√2` and
  -- reordering factors). We realign those factors explicitly so `simp` can close the goal cleanly.
  set s0 : ℝ := Real.sqrt (p * ((n : ℝ) * (1 - p)))
  set A : ℝ :=
    (4 / n) *
      ((1 + (d : ℝ) ^ 2 * 4 / (p * ((n : ℝ) * (1 - p)))) *
        ((d : ℝ) * plikeScalarFactor n p d / (p * (1 - p))))
  set Eφ : ℝ := cubeMeanP n p (fun x => φ ((↑(hammingWeight x) - ↑r) / s0))
  have hs0 : s = s0 := by
    have hs : s = Real.sqrt (p * (1 - p) * (n : ℝ)) := by rfl
    have hargs : p * (1 - p) * (n : ℝ) = p * ((n : ℝ) * (1 - p)) := by
      ac_rfl
    have : Real.sqrt (p * (1 - p) * (n : ℝ)) = s0 := by
      -- unfold `s0` but avoid any `simp` rewriting of square roots
      dsimp [s0]
      exact congrArg Real.sqrt hargs
    exact hs.trans this
  have hrearr :
      C * (σ * (s0 * (Real.sqrt 2 * (Real.sqrt A * Eφ))))
        =
      C * (σ * (Real.sqrt 2 * (Real.sqrt A * (s * Eφ)))) := by
    rw [hs0]
    ac_rfl
  have hmain' :
      |cubeMeanP n p (fun x => g x * φ (StandardizedWeight.SBool n r p x)) -
          sliceAvgBool n r g * cubeMeanP n p (fun x => φ (StandardizedWeight.SBool n r p x))|
        ≤ C * (σ * (s0 * (Real.sqrt 2 * (Real.sqrt A * Eφ)))) := by
    -- `simp` only unfolds the standardized weight and re-associates products; we keep the square roots intact.
    simpa [StandardizedWeight.SBool_def, s0, A, Eφ, mul_assoc, mul_left_comm, mul_comm] using hmain
  simpa [hrearr, s0, A, Eφ, mul_assoc, mul_left_comm, mul_comm] using hmain'

end

end Invariance.FKMW
