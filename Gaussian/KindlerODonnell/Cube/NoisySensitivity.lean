import Gaussian.KindlerODonnell.Cube.Intermediate
import Gaussian.KindlerODonnell.Cube.Hypercontractive

/-!
# Kindler–O'Donnell §3.5–3.6: noise-sensitivity lower bounds (Theorems 3.16, 3.17)

This file proves the noise-sensitivity lower bounds of §3.5–3.6 of G. Kindler and R. O'Donnell,
*Gaussian noise sensitivity and Fourier tails*: Theorem 3.16, for functions with small noisy
influences, and Theorem 3.17, a Boolean analogue of Borell's isoperimetric theorem.

## Main results

* `gamma_mul_totInfNoisy_le_one`: `γ · I^{(√(1-γ))}[f] ≤ 1` for `‖f‖₂² ≤ 1` (used in Thm 3.16;
  the constant is sharp: `sup_{γ} γ · max_j j (1-γ)^{(j-1)/2} = 1`, reached at `j = 1`, `γ → 1`).
* `restrExpect_omega_le`: `𝔼_{(R,z)}[ω[f_{R|z}]] ≤ κ^{γ/4}` under the noisy-influence hypothesis.
* Theorem 3.16: `NS_ge_noisy`.
* Theorem 3.17 (Boolean analogue of Borell): `NS_ge_sqrt_var`.

Conventions: `log = log₂` (see `Gaussian.KindlerODonnell.Cube.LevelOne`); `κ ≥ 0` is added as an
explicit hypothesis (it is implied by the influence hypothesis whenever `n ≥ 1`, and avoids
`Real.rpow` of a negative base in the degenerate case `n = 0`).

Notes on Theorem 3.17: the stated exponent `κ^{δ/16}` is right.  The proof applies Theorem 3.16
with `γ = 2^{-j} ≥ δ`, getting `κ^{γ/16} ≤ κ^{δ/16}` when `κ ≤ 1`; when `κ > 1` the claim is
trivial because `√δ Var[f]/(10 log₂^{1.5}(8/δ)) < δ^{1/4}`.  The hypothesis
`Inf_i^{(√(1-δ))} ≤ κ` implies `Inf_i^{(√(1-γ))} ≤ κ` by `InfNoisy_mono`.  The "no large dyadic
increment" case needs `r = ⌊log₂(1/δ)⌋ ≤ log₂(8/δ)`, which is why `log₂` is used.

The proofs combine Corollary 3.12 (`NS_ge_restricted`) with Corollary 3.15
(`restrExpect_fhat_pow_four_le`).
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

/-! ### Auxiliary lemmas (namespace `NSAux`) -/

namespace NSAux

lemma ip_self_eq_one (f : PM n → ℝ) (hf : IsBooleanValued f) : Boolean.Cube.ip f f = 1 := by
  have h : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
    funext x; rcases hf x with h | h <;> rw [h] <;> norm_num
  unfold Boolean.Cube.ip Boolean.Cube.avg
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : (Fintype.card (PM n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma var_nonneg (f : PM n → ℝ) : 0 ≤ Boolean.Cube.var f := by
  rw [Boolean.Cube.var_fourier]; positivity

lemma var_le_one (f : PM n → ℝ) (hf : IsBooleanValued f) : Boolean.Cube.var f ≤ 1 := by
  unfold Boolean.Cube.var; rw [ip_self_eq_one f hf]; nlinarith [sq_nonneg (Boolean.Cube.avg f)]

lemma W_nonneg (j : ℕ) (f : PM n → ℝ) : 0 ≤ W j f := by
  unfold W; positivity

lemma NS_zero (f : PM n → ℝ) : NS 0 f = 0 := by
  simp [NS]

lemma NS_nonneg (f : PM n → ℝ) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ NS δ f := by
  have h := NS_monotoneOn f ⟨le_refl (0 : ℝ), by norm_num⟩ hδ hδ.1
  simpa [NS_zero] using h

/-- `j s^{j-1} ≤ ∑_{m<j} (s²)^m` (AM–GM on reflected pairs). -/
lemma nat_mul_pow_le_geom (s : ℝ) (j : ℕ) :
    (j : ℝ) * s ^ (j - 1) ≤ ∑ m ∈ range j, (s ^ 2) ^ m := by
  have hrefl : ∑ m ∈ range j, (s ^ 2) ^ (j - 1 - m) = ∑ m ∈ range j, (s ^ 2) ^ m :=
    Finset.sum_range_reflect (fun m => (s ^ 2) ^ m) j
  have hpair : ∀ m ∈ range j, 2 * s ^ (j - 1) ≤ (s ^ 2) ^ m + (s ^ 2) ^ (j - 1 - m) := by
    intro m hm
    have hm' : m + (j - 1 - m) = j - 1 := by
      have := Finset.mem_range.mp hm; omega
    have e : s ^ (j - 1) = s ^ m * s ^ (j - 1 - m) := by rw [← pow_add, hm']
    rw [e, ← pow_mul, ← pow_mul, mul_comm 2 m, mul_comm 2 (j - 1 - m), pow_mul, pow_mul]
    nlinarith [sq_nonneg (s ^ m - s ^ (j - 1 - m))]
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, hrefl, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith

/-- `(1 - s²) j s^{j-1} ≤ 1` for `s ∈ [0, 1]`. -/
lemma one_sub_sq_mul_le_one (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (j : ℕ) :
    (1 - s ^ 2) * ((j : ℝ) * s ^ (j - 1)) ≤ 1 := by
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hg := nat_mul_pow_le_geom s j
  have hgeom : (1 - s ^ 2) * ∑ m ∈ range j, (s ^ 2) ^ m = 1 - (s ^ 2) ^ j := by
    have := geom_sum_mul (s ^ 2) j
    linarith
  have hp : 0 ≤ (s ^ 2) ^ j := by positivity
  calc (1 - s ^ 2) * ((j : ℝ) * s ^ (j - 1)) ≤ (1 - s ^ 2) * ∑ m ∈ range j, (s ^ 2) ^ m :=
        mul_le_mul_of_nonneg_left hg h1
    _ ≤ 1 := by rw [hgeom]; linarith

lemma InfNoisy_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin n) (f : PM n → ℝ) : 0 ≤ InfNoisy ρ i f := by
  unfold InfNoisy; positivity

lemma subsetWeight_nonneg {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (R : Finset (Fin n)) :
    0 ≤ subsetWeight δ R := by
  have := hδ.1; have : 0 ≤ 1 - δ := by linarith [hδ.2]
  unfold subsetWeight; positivity

lemma avg_nonneg {F : PM n → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ Boolean.Cube.avg F := by
  unfold Boolean.Cube.avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h x)

lemma omega_nonneg (f : PM n → ℝ) : 0 ≤ omega f := by
  unfold omega; positivity

/-- `restrExpect` of `ω` splits over coordinates. -/
lemma restrExpect_omega_eq (f : PM n → ℝ) (γ : ℝ) :
    restrExpect γ (fun R z => omega (restr R z f)) =
      ∑ i : Fin n, restrExpect γ (fun R z => Boolean.Cube.fhat (restr R z f) {i} ^ 4) := by
  simp only [restrExpect, omega, Boolean.Cube.avg, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.sum_comm]

end NSAux

open NSAux

/-- `γ · I^{(√(1-γ))}[f] ≤ 1` for `γ ∈ [0, 1]` and `𝔼[f²] ≤ 1`. -/
theorem gamma_mul_totInfNoisy_le_one (f : PM n → ℝ) (hf : Boolean.Cube.ip f f ≤ 1) (γ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    γ * totInfNoisy (Real.sqrt (1 - γ)) f ≤ 1 := by
  set s := Real.sqrt (1 - γ) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 1 - γ := Real.sq_sqrt (by linarith [hγ.2])
  have hs1 : s ≤ 1 := by nlinarith [hγ.1]
  have hγs : γ = 1 - s ^ 2 := by linarith
  -- `I^{(ρ)}[f] = ∑_S |S| ρ^{|S|-1} f̂(S)²`
  have hI : totInfNoisy s f = ∑ S : Finset (Fin n), (S.card : ℝ) * (s ^ (S.card - 1) *
      Boolean.Cube.fhat f S ^ 2) := by
    unfold totInfNoisy InfNoisy
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    simp
  rw [hI, Finset.mul_sum]
  calc ∑ S : Finset (Fin n), γ * ((S.card : ℝ) * (s ^ (S.card - 1) * Boolean.Cube.fhat f S ^ 2))
      ≤ ∑ S : Finset (Fin n), Boolean.Cube.fhat f S ^ 2 := by
        refine Finset.sum_le_sum fun S _ => ?_
        have h := one_sub_sq_mul_le_one s hs0 hs1 S.card
        rw [← hγs] at h
        have hsq : 0 ≤ Boolean.Cube.fhat f S ^ 2 := sq_nonneg _
        calc γ * ((S.card : ℝ) * (s ^ (S.card - 1) * Boolean.Cube.fhat f S ^ 2))
            = (γ * ((S.card : ℝ) * s ^ (S.card - 1))) * Boolean.Cube.fhat f S ^ 2 := by ring
          _ ≤ 1 * Boolean.Cube.fhat f S ^ 2 := mul_le_mul_of_nonneg_right h hsq
          _ = Boolean.Cube.fhat f S ^ 2 := one_mul _
    _ = Boolean.Cube.ip f f := Boolean.Cube.parseval_coeffs f
    _ ≤ 1 := hf

/-- From the proof of Theorem 3.16: `𝔼_{(R,z) γ-random}[ω[f_{R|z}]] ≤ κ^{γ/4}`. -/
theorem restrExpect_omega_le (f : PM n → ℝ) (hf : IsBooleanValued f) (γ κ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (hinf : ∀ i, InfNoisy (Real.sqrt (1 - γ)) i f ≤ κ) :
    restrExpect γ (fun R z => omega (restr R z f)) ≤ κ ^ (γ / 4) := by
  set ρ := Real.sqrt (1 - γ)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hκγ : 0 ≤ κ ^ (γ / 4) := Real.rpow_nonneg hκ _
  -- `Inf^{1+γ/4} ≤ Inf · κ^{γ/4}`
  have hpow : ∀ i, InfNoisy ρ i f ^ (1 + γ / 4) ≤ InfNoisy ρ i f * κ ^ (γ / 4) := by
    intro i
    have h0 := InfNoisy_nonneg hρ i f
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith [hγ.1])]; simp
    · rw [Real.rpow_add h, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow h.le (hinf i) (by linarith [hγ.1])) h.le
  have hI := gamma_mul_totInfNoisy_le_one f (le_of_eq (ip_self_eq_one f hf)) γ hγ
  rw [restrExpect_omega_eq]
  calc ∑ i : Fin n, restrExpect γ (fun R z => Boolean.Cube.fhat (restr R z f) {i} ^ 4)
      ≤ ∑ i : Fin n, γ * (InfNoisy ρ i f * κ ^ (γ / 4)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (restrExpect_fhat_pow_four_le f hf i γ hγ).trans
          (mul_le_mul_of_nonneg_left (hpow i) hγ.1)
    _ = (γ * totInfNoisy ρ f) * κ ^ (γ / 4) := by
        unfold totInfNoisy; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ 1 * κ ^ (γ / 4) := mul_le_mul_of_nonneg_right hI hκγ
    _ = κ ^ (γ / 4) := one_mul _

/-- **Theorem 3.16.** For Boolean-valued `f`, `δ ∈ [0, ½]`, `γ ∈ [0, 1]`, `κ ≥ 0`, if
`Inf_i^{(√(1-γ))}[f] ≤ κ` for all `i`, then
`NS_f(γδ) ≥ (γ/2) NS'_f(γ/2) 𝒬(δ) - δ^{1/4} κ^{γ/16}`. -/
theorem NS_ge_noisy (f : PM n → ℝ) (hf : IsBooleanValued f) (δ γ κ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (hinf : ∀ i, InfNoisy (Real.sqrt (1 - γ)) i f ≤ κ) :
    γ / 2 * NSderiv (γ / 2) f * Q δ - δ ^ (1 / 4 : ℝ) * κ ^ (γ / 16) ≤ NS (γ * δ) f := by
  have h := NS_ge_restricted f hf δ γ hδ hγ
  set E := restrExpect γ (fun R z => omega (restr R z f))
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun R _ =>
    mul_nonneg (subsetWeight_nonneg hγ R) (avg_nonneg fun z => omega_nonneg _)
  have hE := restrExpect_omega_le f hf γ κ hγ hκ hinf
  have h4 : E ^ (1 / 4 : ℝ) ≤ κ ^ (γ / 16) := by
    calc E ^ (1 / 4 : ℝ) ≤ (κ ^ (γ / 4)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hE0 hE (by norm_num)
      _ = κ ^ (γ / 16) := by rw [← Real.rpow_mul hκ]; ring_nf
  have hδ4 : 0 ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hδ.1 _
  have := mul_le_mul_of_nonneg_left h4 hδ4
  linarith

namespace NSAux

/-- `L^{3/2} = L √L` for `L ≥ 0`. -/
lemma rpow_three_halves (L : ℝ) (hL : 0 ≤ L) : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add' hL (by norm_num), Real.rpow_one]

/-- The constant bookkeeping of Theorem 3.17:
`(V / (2.5 L)) 𝒬(δ) = √δ V / (10 L^{3/2})` with `L = log₂(8/δ)`. -/
lemma ratio_mul_Q (δ V : ℝ) (hδ : 0 < δ) (hL : 0 < Real.logb 2 (8 / δ)) :
    V / (5 / 2 * Real.logb 2 (8 / δ)) * Q δ =
      Real.sqrt δ / (10 * Real.logb 2 (8 / δ) ^ (3 / 2 : ℝ)) * V := by
  set L := Real.logb 2 (8 / δ)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  rw [rpow_three_halves L hL.le]
  unfold Q
  rw [Real.sqrt_div' _ hL.le]
  field_simp
  ring

/-- Case "large dyadic increment" of Theorem 3.17: if `δ ≤ γ ≤ ½`, `0 ≤ κ ≤ 1`, the noisy
influences at `√(1-γ)` are at most `κ`, and `NS_f(γ) - NS_f(γ/2) ≥ Var[f]/(2.5 log₂(8/δ))`, then
the bound of Theorem 3.17 holds at `δ`. The proof applies Theorem 3.16 at `γ` and the concavity of
`NS_f`. -/
lemma thm317_caseA (f : PM n → ℝ) (hf : IsBooleanValued f) (δ γ κ : ℝ)
    (hδ0 : 0 < δ) (hδγ : δ ≤ γ) (hγ : γ ≤ 1 / 2) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hL : 0 < Real.logb 2 (8 / δ))
    (hinf : ∀ i, InfNoisy (Real.sqrt (1 - γ)) i f ≤ κ)
    (hinc : Boolean.Cube.var f / (5 / 2 * Real.logb 2 (8 / δ)) ≤ NS γ f - NS (γ / 2) f) :
    Real.sqrt δ / (10 * Real.logb 2 (8 / δ) ^ (3 / 2 : ℝ)) * Boolean.Cube.var f -
        δ ^ (1 / 4 : ℝ) * κ ^ (δ / 16) ≤ NS δ f := by
  have hδI : δ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hδ0.le, hδγ.trans hγ⟩
  have h1 := NS_ge_noisy f hf δ γ κ hδI ⟨hδ0.le.trans hδγ, by linarith⟩ hκ hinf
  have h2 := NS_concave_tangent f (γ / 2) γ ⟨by linarith, by linarith⟩
    ⟨by linarith, hγ⟩
  have h3 : NS (γ * δ) f ≤ NS δ f :=
    NS_monotoneOn f ⟨mul_nonneg (by linarith) hδ0.le, by nlinarith⟩ hδI (by nlinarith)
  have h4 : κ ^ (γ / 16) ≤ κ ^ (δ / 16) :=
    Real.rpow_le_rpow_of_exponent_ge' hκ hκ1 (by positivity) (by linarith)
  have hQ := Q_nonneg δ
  have hder : Boolean.Cube.var f / (5 / 2 * Real.logb 2 (8 / δ)) ≤ γ / 2 * NSderiv (γ / 2) f := by
    have : γ / 2 * NSderiv (γ / 2) f = NSderiv (γ / 2) f * (γ - γ / 2) := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_right hder hQ
  rw [ratio_mul_Q δ _ hδ0 hL] at h5
  have h6 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hδ0.le (1 / 4 : ℝ))
  linarith

/-- Case "no large dyadic increment" of Theorem 3.17: if every increment
`NS_f(2^{-(i+1)}) - NS_f(2^{-(i+2)})`, `i < r`, is at most `Var[f]/(2.5 log₂(8/δ))`, where
`2^{-(r+1)} ≤ δ` and `r ≤ log₂(8/δ)`, then telescoping from `NS_f(½) = Var[f]/2` gives
`NS_f(δ) ≥ Var[f]/10`, which implies the bound of Theorem 3.17. -/
lemma thm317_caseB (f : PM n → ℝ) (δ κ : ℝ) (r : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hκ : 0 ≤ κ)
    (hr : (1 / 2 : ℝ) ^ (r + 1) ≤ δ) (hrL : (r : ℝ) ≤ Real.logb 2 (8 / δ))
    (hL1 : 1 ≤ Real.logb 2 (8 / δ))
    (hsmall : ∀ i < r, NS ((1 / 2 : ℝ) ^ (i + 1)) f - NS ((1 / 2 : ℝ) ^ (i + 2)) f ≤
      Boolean.Cube.var f / (5 / 2 * Real.logb 2 (8 / δ))) :
    Real.sqrt δ / (10 * Real.logb 2 (8 / δ) ^ (3 / 2 : ℝ)) * Boolean.Cube.var f -
        δ ^ (1 / 4 : ℝ) * κ ^ (δ / 16) ≤ NS δ f := by
  set L := Real.logb 2 (8 / δ)
  set V := Boolean.Cube.var f
  have hV := var_nonneg f
  have hL0 : 0 < L := by linarith
  have htel : NS (1 / 2) f - NS ((1 / 2 : ℝ) ^ (r + 1)) f ≤ r * (V / (5 / 2 * L)) := by
    have := Finset.sum_range_sub' (fun i => NS ((1 / 2 : ℝ) ^ (i + 1)) f) r
    simp only [zero_add, pow_one] at this
    rw [← this]
    calc ∑ i ∈ range r, (NS ((1 / 2 : ℝ) ^ (i + 1)) f - NS ((1 / 2 : ℝ) ^ (i + 1 + 1)) f)
        ≤ ∑ i ∈ range r, V / (5 / 2 * L) :=
          Finset.sum_le_sum fun i hi => hsmall i (Finset.mem_range.mp hi)
      _ = r * (V / (5 / 2 * L)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrV : (r : ℝ) * (V / (5 / 2 * L)) ≤ 2 / 5 * V := by
    rw [show (r : ℝ) * (V / (5 / 2 * L)) = 2 / 5 * V * (r / L) by field_simp]
    have : (r : ℝ) / L ≤ 1 := (div_le_one hL0).mpr hrL
    nlinarith
  have hmono : NS ((1 / 2 : ℝ) ^ (r + 1)) f ≤ NS δ f :=
    NS_monotoneOn f ⟨by positivity, (hr.trans hδ)⟩ ⟨hδ0.le, hδ⟩ hr
  have hhalf := NS_half f
  -- the main coefficient is at most `1/10`
  have hcoef : Real.sqrt δ / (10 * L ^ (3 / 2 : ℝ)) ≤ 1 / 10 := by
    have hs : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hL32 : 1 ≤ L ^ (3 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmain := mul_le_mul_of_nonneg_right hcoef hV
  have herr : 0 ≤ δ ^ (1 / 4 : ℝ) * κ ^ (δ / 16) :=
    mul_nonneg (Real.rpow_nonneg hδ0.le _) (Real.rpow_nonneg hκ _)
  linarith

/-- Case `κ > 1` of Theorem 3.17: the claimed lower bound is nonpositive, so it holds trivially. -/
lemma thm317_caseK (f : PM n → ℝ) (hf : IsBooleanValued f) (δ κ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (hκ1 : 1 < κ) (hL1 : 1 ≤ Real.logb 2 (8 / δ)) :
    Real.sqrt δ / (10 * Real.logb 2 (8 / δ) ^ (3 / 2 : ℝ)) * Boolean.Cube.var f -
        δ ^ (1 / 4 : ℝ) * κ ^ (δ / 16) ≤ NS δ f := by
  set L := Real.logb 2 (8 / δ)
  have hV0 := var_nonneg f
  have hV1 := var_le_one f hf
  have hL32 : 1 ≤ L ^ (3 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hs0 : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hcoef : Real.sqrt δ / (10 * L ^ (3 / 2 : ℝ)) ≤ Real.sqrt δ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsq : Real.sqrt δ ≤ δ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 (by linarith) (by norm_num)
  have hk : 1 ≤ κ ^ (δ / 16) := Real.one_le_rpow hκ1.le (by positivity)
  have hd4 : 0 ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hδ0.le _
  have h1 : Real.sqrt δ / (10 * L ^ (3 / 2 : ℝ)) * Boolean.Cube.var f ≤ δ ^ (1 / 4 : ℝ) := by
    have h0 : 0 ≤ Real.sqrt δ / (10 * L ^ (3 / 2 : ℝ)) := by positivity
    nlinarith
  have h2 : δ ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 4 : ℝ) * κ ^ (δ / 16) := by nlinarith
  have h3 := NS_nonneg f ⟨hδ0.le, hδ⟩
  linarith

end NSAux

/-- **Theorem 3.17.** For Boolean-valued `f`, `δ ∈ [0, ½]`, `κ ≥ 0`, if
`Inf_i^{(√(1-δ))}[f] ≤ κ` for all `i`, then
`NS_f(δ) ≥ √δ / (10 log₂^{1.5}(8/δ)) · Var[f] - δ^{1/4} κ^{δ/16}`. -/
theorem NS_ge_sqrt_var (f : PM n → ℝ) (hf : IsBooleanValued f) (δ κ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hκ : 0 ≤ κ)
    (hinf : ∀ i, InfNoisy (Real.sqrt (1 - δ)) i f ≤ κ) :
    Real.sqrt δ / (10 * Real.logb 2 (8 / δ) ^ (3 / 2 : ℝ)) * Boolean.Cube.var f -
        δ ^ (1 / 4 : ℝ) * κ ^ (δ / 16) ≤ NS δ f := by
  rcases hδ.1.eq_or_lt with h0 | hδ0
  · subst h0
    simp [NS_zero]
  set L := Real.logb 2 (8 / δ) with hL_def
  have h8 : (2 : ℝ) ≤ 8 / δ := by rw [le_div_iff₀ hδ0]; linarith [hδ.2]
  have hL1 : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8
  have hL0 : 0 < L := by linarith
  by_cases hκ1 : κ ≤ 1
  swap
  · exact NSAux.thm317_caseK f hf δ κ hδ0 hδ.2 (not_le.mp hκ1) hL1
  have hδinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith [hδ.2]
  set r := ⌊Real.logb 2 (1 / δ)⌋₊ with hr_def
  have hlog0 : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg (by norm_num) hδinv
  have hr1 : (r : ℝ) ≤ Real.logb 2 (1 / δ) := Nat.floor_le hlog0
  have hr2 : Real.logb 2 (1 / δ) < r + 1 := Nat.lt_floor_add_one _
  have hrL : (r : ℝ) ≤ L := hr1.trans
    (Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (div_le_div_of_nonneg_right (by norm_num) hδ0.le))
  have hpow1 : (2 : ℝ) ^ r ≤ 1 / δ := by
    have := (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp hr1
    rwa [Real.rpow_natCast] at this
  have hpow2 : 1 / δ < (2 : ℝ) ^ (r + 1) := by
    have := (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mp hr2
    rwa [show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
  have hδr : δ ≤ (1 / 2 : ℝ) ^ r := by
    rw [one_div_pow, le_one_div hδ0 (by positivity)]; exact hpow1
  have hrδ : (1 / 2 : ℝ) ^ (r + 1) ≤ δ := by
    rw [one_div_pow]; exact ((one_div_lt (by positivity) hδ0).mpr hpow2).le
  by_cases hA : ∃ i < r, Boolean.Cube.var f / (5 / 2 * L) ≤
      NS ((1 / 2 : ℝ) ^ (i + 1)) f - NS ((1 / 2 : ℝ) ^ (i + 2)) f
  · obtain ⟨i, hi, hinc⟩ := hA
    set γ := (1 / 2 : ℝ) ^ (i + 1) with hγ_def
    have hγ2 : (1 / 2 : ℝ) ^ (i + 2) = γ / 2 := by rw [hγ_def]; ring
    rw [hγ2] at hinc
    have hδγ : δ ≤ γ := hδr.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have hγh : γ ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (show 1 ≤ i + 1 by omega)
      rwa [pow_one] at this
    refine NSAux.thm317_caseA f hf δ γ κ hδ0 hδγ hγh hκ hκ1 hL0 (fun i' => ?_) hinc
    exact (InfNoisy_mono i' f (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by linarith))).trans (hinf i')
  · push Not at hA
    exact NSAux.thm317_caseB f δ κ r hδ0 hδ.2 hκ hrδ hrL hL1 fun i hi => (hA i hi).le

end Cube
end Gaussian.KindlerODonnell
