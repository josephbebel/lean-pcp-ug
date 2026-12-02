import Slice.Fourier.Noise.StabilityRegularization
import Slice.Fourier.Projection.Complete
import Slice.Johnson.SpectralBounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# `H_ρ` is an averaging operator on the slice

The proof of Theorem 6.3 (Majority is Stablest) of Filmus, Kindler, Mossel and Wimmer, *Invariance
principle on the slice*, uses that the slice noise operator
`H_ρ f = ∑_d ρ^{d(1-(d-1)/n)} f^{=d}` (`harmonicHeat`) maps `[0,1]`-valued functions to
`[0,1]`-valued functions ("`H_{1-δ}` is an averaging operator").  The paper justifies this by the
non-spectral description (a Poisson number of random transpositions).  Here it is proved from the
Johnson walk `P` (`markovOp`, eigenvalue `λ_d = 1 - d(n-d+1)/(r(n-r))` on degree `d`):
with `c = log(1/ρ) · r(n-r)/n` one has `ρ^{d(1-(d-1)/n)} = e^{-c} e^{c λ_d}`, hence

  `H_ρ f = ∑_k e^{-c} c^k/k! · P^k f`,

a convex combination of the averaging operators `P^k` (`harmonicHeat_hasSum_markov`).  The
main result is `harmonicHeat_mem_Icc`.
-/

namespace Invariance.FKMW

section

namespace Applications

namespace Majority
open Slice

open Slice.Fourier

noncomputable section

variable {n r : ℕ}

/-- `P^k f = ∑_s λ_s^k f^{=s}`. -/
lemma markovOp_pow_apply_eq_sum (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ)
    (S : Slice n r) :
    (markovOpLinear ^ k) f S =
      ∑ s ∈ Finset.range (maxDeg n r + 1), eigenval n r s ^ k * degreeProj s f S := by
  induction k generalizing S with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, one_mul]
    exact congr_fun (degreeProj_complete hr hrn f) S
  | succ k ih =>
    have hfun : (markovOpLinear ^ k) f =
        ∑ s ∈ Finset.range (maxDeg n r + 1), (eigenval n r s ^ k) • degreeProj s f := by
      funext T
      rw [ih T, Finset.sum_apply]
      rfl
    rw [pow_succ', Module.End.mul_apply, hfun, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    rw [map_smul, Pi.smul_apply, markovOpLinear_apply,
      markovOp_degreeProj hr hrn s hs' f, smul_eq_mul, pow_succ]
    ring

/-- Powers of the Johnson walk map `[0,1]`-valued functions to `[0,1]`-valued functions. -/
lemma markovOp_pow_mem_Icc (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ)
    (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) (S : Slice n r) :
    0 ≤ (markovOpLinear ^ k) f S ∧ (markovOpLinear ^ k) f S ≤ 1 := by
  refine ⟨markovOpLinear_pow_preserves_nonneg hr hrn k f (fun S => (hf S).1) S, ?_⟩
  have hconst : ∀ k : ℕ, (markovOpLinear ^ k) (fun _ : Slice n r => (1 : ℝ)) = fun _ => 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      exact markovOp_preserves_constants hr hrn 1
  have h := markovOpLinear_pow_preserves_nonneg hr hrn k (fun S => 1 - f S)
    (fun S => by linarith [(hf S).2]) S
  have hsub : (fun S => 1 - f S) = (fun _ : Slice n r => (1 : ℝ)) - f := rfl
  rw [hsub, map_sub, hconst k, Pi.sub_apply] at h
  linarith

/-- `ρ^{s(1-(s-1)/n)} = e^{-c} e^{c λ_s}` with `c = -log ρ · r(n-r)/n`. -/
lemma rpow_heatExp_eq (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ : 0 < ρ) (s : ℕ) :
    ρ ^ ((s : ℝ) * (1 - ((s : ℝ) - 1) / (n : ℝ))) =
      Real.exp (-(-Real.log ρ * (r * (n - r) / n))) *
        Real.exp ((-Real.log ρ * (r * (n - r) / n)) * eigenval n r s) := by
  rw [← Real.exp_add, Real.rpow_def_of_pos hρ]
  congr 1
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnr : (n : ℝ) - r ≠ 0 := by
    have : (r : ℝ) < n := by exact_mod_cast hrn
    linarith
  simp only [eigenval, lambdaDeg]
  field_simp
  ring

/-- `H_ρ f = ∑_k e^{-c} c^k/k! · P^k f` pointwise. -/
lemma harmonicHeat_hasSum_markov (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ : 0 < ρ)
    (f : Slice n r → ℝ) (S : Slice n r) :
    HasSum (fun k : ℕ => Real.exp (-(-Real.log ρ * (r * (n - r) / n))) *
        ((-Real.log ρ * (r * (n - r) / n)) ^ k / (k.factorial : ℝ)) * (markovOpLinear ^ k) f S)
      (harmonicHeat ρ f S) := by
  set c : ℝ := -Real.log ρ * (r * (n - r) / n)
  have hterm : ∀ k : ℕ, Real.exp (-c) * (c ^ k / (k.factorial : ℝ)) * (markovOpLinear ^ k) f S =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        Real.exp (-c) * degreeProj s f S * ((c * eigenval n r s) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [markovOp_pow_apply_eq_sum hr hrn k f S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow c (eigenval n r s)]
    ring
  simp_rw [hterm]
  unfold harmonicHeat
  refine hasSum_sum fun s _ => ?_
  have hexp : HasSum (fun k : ℕ => (c * eigenval n r s) ^ k / (k.factorial : ℝ))
      (Real.exp (c * eigenval n r s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * eigenval n r s)
  have := hexp.mul_left (Real.exp (-c) * degreeProj s f S)
  convert this using 1
  rw [rpow_heatExp_eq hr hrn ρ hρ s]
  ring

/-- **`H_ρ` is an averaging operator**: for `0 < ρ ≤ 1` it maps `[0,1]`-valued slice functions to
`[0,1]`-valued functions. -/
theorem harmonicHeat_mem_Icc (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) (S : Slice n r) :
    0 ≤ harmonicHeat ρ f S ∧ harmonicHeat ρ f S ≤ 1 := by
  set c : ℝ := -Real.log ρ * (r * (n - r) / n) with hc
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ -Real.log ρ := by linarith [Real.log_nonpos hρ0.le hρ1]
    have h2 : (0 : ℝ) ≤ r * (n - r) / n := by
      have : (r : ℝ) ≤ n := by exact_mod_cast hrn.le
      positivity
    exact mul_nonneg h1 h2
  have hw : ∀ k : ℕ, 0 ≤ Real.exp (-c) * (c ^ k / (k.factorial : ℝ)) := fun k => by positivity
  have hH := harmonicHeat_hasSum_markov hr hrn ρ hρ0 f S
  have hW : HasSum (fun k : ℕ => Real.exp (-c) * (c ^ k / (k.factorial : ℝ))) 1 := by
    have hexp : HasSum (fun k : ℕ => c ^ k / (k.factorial : ℝ)) (Real.exp c) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp c
    have := hexp.mul_left (Real.exp (-c))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  constructor
  · exact hasSum_le (fun k => mul_nonneg (hw k) (markovOp_pow_mem_Icc hr hrn k f hf S).1)
      hasSum_zero hH
  · exact hasSum_le (fun k => by
      have := (markovOp_pow_mem_Icc hr hrn k f hf S).2
      have := hw k
      nlinarith) hH hW

end

end Majority

end Applications

end

end Invariance.FKMW
