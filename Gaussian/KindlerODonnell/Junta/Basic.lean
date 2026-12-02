import Gaussian.KindlerODonnell.Cube.FourierTail
import Gaussian.KindlerODonnell.Junta.Tail

/-!
# Kindler–O'Donnell §3.7: the junta conclusion (Theorem 3.20, Corollary 3.21)

This file proves Theorem 3.20 and Corollary 3.21 of Kindler–O'Donnell, *Gaussian noise
sensitivity and Fourier tails*: a Boolean function with small Fourier tail `W^{>k}[f]` is close
to a junta.

## Main results

* Theorem 3.20: `Wgt_ge_Vr` (Theorem 3.19 with the influence hypothesis only off a set `J`, and
  `Var[f]` replaced by `Vr_{J̄}[f]`; `J = ∅` recovers Theorem 3.19 since `Vr_{[n]}[f] = Var[f]`).
* Corollary 3.21: `close_to_junta` (`W^{>k}[f] ≤ ε/(2C√k log₂^{1.5} k)` ⇒ `f` is `ε`-close to a
  Boolean `r`-junta, `r ≤ (k/ε)^{A k}` with `A` universal).
* Lemmas used in the proof of Corollary 3.21: `card_highInfluence_le`
  (`|{i : Inf_i^{(1-1/(Ck))} > κ}| ≤ Ck/κ`; more precisely `≤ I^{(ρ)}[f]/κ` and
  `I^{(ρ)}[f] ≤ 1/(1-ρ)` for `‖f‖₂ ≤ 1`), `dist_sq_avgOut_eq_Vr`
  (`𝔼[(f - Avg_{J̄} f)²] = Vr_{J̄}[f]`), `dependsOn_avgOut`.

## Errata (recorded in the component's `ERRATA.md`)

* Proof of Cor 3.21: the paper sets `J = {i : Inf_i^{(1-1/(Ck))}[f] ≤ κ}`; it must be the set of
  coordinates with influence `> κ` (so that `J̄` is the low-influence set fed to Theorem 3.20 and
  `|J| ≤ Ck/κ`).
* Sketch of Theorem 3.20 ("prove Theorem 3.19 for `g = f - Avg_{J̄} f`"): it writes
  `Var[g] = Vr_J[f]` for `Vr_{J̄}[f]`. More seriously, the claim that "after Proposition 3.5 all
  subsequent steps work for any `g` with `‖g‖₂ ≤ 1`" has a gap: Corollary 3.12 applies
  Theorem 3.10 (hence Lemma 3.9 / Prop 3.5) to the restrictions `g_{R|z}`, which are not shifted
  Boolean functions when `R` meets `J`, and their level-1 coefficients at `i ∈ J ∩ R` are not
  controlled by the influence hypothesis. Two naive repairs fail: (a) keeping `J` always fixed
  (`R ⊆ J̄`) makes every `g_{R|z}` a shifted Boolean function, but the fourth-moment error `𝔼 ω`
  is then not small (address function: `|J| = m` address bits selecting one of `2^m` coordinates
  has `Inf_i = 2^{-m}` off `J` yet `∑_i 𝔼 ω_i ≍ 1`); (b) restricting `J` at the same rate `γ`
  keeps `𝔼 ω` small but loses `(1-γ)^{|S ∩ J|}` in the level-1 term, fatal at the large scales
  `γ ≈ ½` used by the dyadic argument.
  The repair formalised here uses *two-rate* random restrictions: `J`-coordinates are free with
  the fixed small probability `θ = 2^{-(m+2)} ≍ 1/k`, `J̄`-coordinates with probability
  `γ ∈ [θ, ½]`. Lemma 3.9 is applied only to coordinates off `J` (`noiseOff_ge`); the
  fourth-moment error reduces to Corollary 3.15 at the single rate `θ` by stochastic dominance
  (`pwExpect_fhat_pow_four_le_restrExpect`), giving `𝔼 ω ≤ (γ/θ) κ^{θ/4}`; and the level-1 term
  only loses `(1-θ)^{|S ∩ J|} ≥ ½` for `|S| ≤ k`, larger `S` being charged to `W^{>k}[f]`. The
  dyadic step is then a plain average over the scales (`tail_core`). The statement of
  Theorem 3.20 is unchanged (with `C = 2^{26}`).

## Modules of the proof

* `Gaussian.KindlerODonnell.Junta.Restriction`: product weights, stochastic dominance, two-rate
  moment identities.
* `Gaussian.KindlerODonnell.Junta.Noise`: Theorem 3.10 off `J` (`noiseOff_ge`), two-rate
  Corollary 3.12 (`twoRate_noise_ge`).
* `Gaussian.KindlerODonnell.Junta.Tail`: levelwise comparisons and the dyadic argument
  (`tail_core`).
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

/-! ### Lemmas for Corollary 3.21 -/

/-- `Avg_{J̄} f` depends only on the coordinates in `J`. -/
theorem dependsOn_avgOut (J : Finset (Fin n)) (f : PM n → ℝ) : Boolean.Cube.DependsOn J (avgOut J f) := by
  intro x y hxy
  unfold avgOut
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSJ : S ⊆ J := Finset.mem_powerset.mp hS
  congr 1
  unfold Boolean.Cube.χ
  exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hSJ hi)]

lemma fhat_sub (f g : PM n → ℝ) (T : Finset (Fin n)) :
    Boolean.Cube.fhat (fun x => f x - g x) T = Boolean.Cube.fhat f T - Boolean.Cube.fhat g T := by
  unfold Boolean.Cube.fhat Boolean.Cube.ip Boolean.Cube.avg
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

lemma fhat_avgOut (J : Finset (Fin n)) (f : PM n → ℝ) (T : Finset (Fin n)) :
    Boolean.Cube.fhat (avgOut J f) T = if T ⊆ J then Boolean.Cube.fhat f T else 0 := by
  classical
  have e : (fun x => avgOut J f x * Boolean.Cube.χ T x) =
      fun x => ∑ S ∈ J.powerset, Boolean.Cube.fhat f S * (Boolean.Cube.χ S x * Boolean.Cube.χ T x) := by
    funext x
    unfold avgOut
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [Boolean.Cube.fhat, Boolean.Cube.ip, e, avg_finset_sum]
  simp_rw [Boolean.Cube.avg_const_mul_left, Boolean.Cube.χ_orthonormal]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- `𝔼[(f - Avg_{J̄} f)²] = Vr_{J̄}[f]`. -/
theorem dist_sq_avgOut_eq_Vr (J : Finset (Fin n)) (f : PM n → ℝ) :
    Boolean.Cube.avg (fun x => (f x - avgOut J f x) ^ 2) = Vr Jᶜ f := by
  classical
  have e1 : Boolean.Cube.avg (fun x => (f x - avgOut J f x) ^ 2) =
      Boolean.Cube.ip (fun x => f x - avgOut J f x) (fun x => f x - avgOut J f x) := by
    unfold Boolean.Cube.ip; congr 1; funext x; ring
  rw [e1, ← Boolean.Cube.parseval_coeffs, Vr_eq_fourier, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fhat_sub, fhat_avgOut]
  by_cases hT : T ⊆ J
  · have : ¬ (T ∩ Jᶜ).Nonempty := by
      rintro ⟨i, hi⟩
      rw [Finset.mem_inter, Finset.mem_compl] at hi
      exact hi.2 (hT hi.1)
    simp [hT, this]
  · have : (T ∩ Jᶜ).Nonempty := by
      obtain ⟨i, hiT, hiJ⟩ := Finset.not_subset.mp hT
      exact ⟨i, Finset.mem_inter.mpr ⟨hiT, Finset.mem_compl.mpr hiJ⟩⟩
    simp [hT, this]

/-- `(1-ρ) j ρ^{j-1} ≤ 1` for `ρ ∈ [0, 1)`. -/
lemma one_sub_mul_nat_mul_pow_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (j : ℕ) :
    (1 - ρ) * ((j : ℝ) * ρ ^ (j - 1)) ≤ 1 := by
  have hle : (j : ℝ) * ρ ^ (j - 1) ≤ ∑ i ∈ Finset.range j, ρ ^ i := by
    have : ∀ i ∈ Finset.range j, ρ ^ (j - 1) ≤ ρ ^ i := fun i hi =>
      pow_le_pow_of_le_one h0 h1.le (by have := Finset.mem_range.mp hi; omega)
    have := Finset.sum_le_sum this
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact this
  have hg : (1 - ρ) * ∑ i ∈ Finset.range j, ρ ^ i = 1 - ρ ^ j := by
    have := geom_sum_mul ρ j
    linarith
  have hp : 0 ≤ ρ ^ j := pow_nonneg h0 j
  calc (1 - ρ) * ((j : ℝ) * ρ ^ (j - 1)) ≤ (1 - ρ) * ∑ i ∈ Finset.range j, ρ ^ i :=
        mul_le_mul_of_nonneg_left hle (by linarith)
    _ ≤ 1 := by rw [hg]; linarith

/-- `I^{(ρ)}[f] = ∑_S |S| ρ^{|S|-1} f̂(S)²`. -/
lemma totInfNoisy_eq_sum (ρ : ℝ) (f : PM n → ℝ) :
    totInfNoisy ρ f = ∑ S : Finset (Fin n), (S.card : ℝ) * (ρ ^ (S.card - 1) * Boolean.Cube.fhat f S ^ 2) := by
  classical
  unfold totInfNoisy InfNoisy
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- `(1-ρ) I^{(ρ)}[f] ≤ 1` for `ρ ∈ [0,1)`, `𝔼[f²] ≤ 1`. -/
lemma totInfNoisy_le (f : PM n → ℝ) (hf : Boolean.Cube.ip f f ≤ 1) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (1 - ρ) * totInfNoisy ρ f ≤ 1 := by
  rw [totInfNoisy_eq_sum, Finset.mul_sum]
  calc ∑ S : Finset (Fin n), (1 - ρ) * ((S.card : ℝ) * (ρ ^ (S.card - 1) * Boolean.Cube.fhat f S ^ 2))
      ≤ ∑ S : Finset (Fin n), Boolean.Cube.fhat f S ^ 2 := by
        refine Finset.sum_le_sum fun S _ => ?_
        have := one_sub_mul_nat_mul_pow_le ρ h0 h1 S.card
        have hw := sq_nonneg (Boolean.Cube.fhat f S)
        have e : (1 - ρ) * ((S.card : ℝ) * (ρ ^ (S.card - 1) * Boolean.Cube.fhat f S ^ 2)) =
            ((1 - ρ) * ((S.card : ℝ) * ρ ^ (S.card - 1))) * Boolean.Cube.fhat f S ^ 2 := by ring
        rw [e]
        nlinarith
    _ = Boolean.Cube.ip f f := Boolean.Cube.parseval_coeffs f
    _ ≤ 1 := hf

/-- Few coordinates have large noisy influence: `|{i : Inf_i^{(ρ)}[f] > κ}| · κ ≤ 1/(1-ρ)` for
`ρ ∈ [0, 1)` and `𝔼[f²] ≤ 1`. -/
theorem card_highInfluence_le (f : PM n → ℝ) (hf : Boolean.Cube.ip f f ≤ 1) (ρ κ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    ((univ.filter (fun i : Fin n => κ < InfNoisy ρ i f)).card : ℝ) * κ ≤ 1 / (1 - ρ) := by
  classical
  have hI0 : ∀ i, 0 ≤ InfNoisy ρ i f := fun i => by unfold InfNoisy; positivity
  have hsum : ((univ.filter (fun i : Fin n => κ < InfNoisy ρ i f)).card : ℝ) * κ ≤
      totInfNoisy ρ f := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _i ∈ univ.filter (fun i : Fin n => κ < InfNoisy ρ i f), κ
        ≤ ∑ i ∈ univ.filter (fun i : Fin n => κ < InfNoisy ρ i f), InfNoisy ρ i f :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i, InfNoisy ρ i f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => hI0 i)
  have ht := totInfNoisy_le f hf ρ hρ0 hρ1
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-! ### Theorem 3.20 -/

/-- The fourth-moment error of two-rate restrictions, off `J`:
`𝔼_{(R,z)} ∑_{j ∉ J} \hat{f_{R|z}}(j)⁴ ≤ γ κ^{θ/4} / θ`. -/
theorem twoRate_omega_le (f : PM n → ℝ) (hf : IsBooleanValued f) (J : Finset (Fin n))
    (θ γ κ : ℝ) (hθ0 : 0 < θ) (hθγ : θ ≤ γ) (hγ1 : γ ≤ 1) (hκ : 0 ≤ κ)
    (hinf : ∀ i, i ∉ J → InfNoisy (Real.sqrt (1 - θ)) i f ≤ κ) :
    ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
        Boolean.Cube.avg (fun z => ∑ j ∈ univ \ J, Boolean.Cube.fhat (restr R z f) {j} ^ 4) ≤
      γ * κ ^ (θ / 4) / θ := by
  classical
  have hθ1 : θ ≤ 1 := hθγ.trans hγ1
  set ρ := Real.sqrt (1 - θ)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hp : ∀ i, θ ≤ twoRate J θ γ i ∧ twoRate J θ γ i ≤ 1 := by
    intro i; unfold twoRate; split_ifs
    · exact ⟨le_rfl, hθ1⟩
    · exact ⟨hθγ, hγ1⟩
  have hI0 : ∀ i, 0 ≤ InfNoisy ρ i f := fun i => by unfold InfNoisy; positivity
  have hj : ∀ j ∈ univ \ J, ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
      Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R z f) {j} ^ 4) ≤ γ * (κ ^ (θ / 4) * InfNoisy ρ j f) := by
    intro j hjJ
    have hjJ' : j ∉ J := (Finset.mem_sdiff.mp hjJ).2
    have h1 := pwExpect_fhat_pow_four_le_restrExpect f (twoRate J θ γ) θ hθ0 hp j
    have h2 := restrExpect_fhat_pow_four_le f hf j θ ⟨hθ0.le, hθ1⟩
    have hpj : twoRate J θ γ j = γ := by simp [twoRate, hjJ']
    rw [hpj] at h1
    have hpow : InfNoisy ρ j f ^ (1 + θ / 4) ≤ κ ^ (θ / 4) * InfNoisy ρ j f := by
      rw [Real.rpow_add' (hI0 j) (by positivity), Real.rpow_one]
      have := Real.rpow_le_rpow (hI0 j) (hinf j hjJ') (by positivity : (0 : ℝ) ≤ θ / 4)
      nlinarith [hI0 j]
    have hγ0 : 0 ≤ γ := hθ0.le.trans hθγ
    have h3 : θ * ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
        Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R z f) {j} ^ 4) ≤
        θ * (γ * (κ ^ (θ / 4) * InfNoisy ρ j f)) := by
      calc _ ≤ γ * restrExpect θ (fun R z => Boolean.Cube.fhat (restr R z f) {j} ^ 4) := h1
        _ ≤ γ * (θ * InfNoisy ρ j f ^ (1 + θ / 4)) := mul_le_mul_of_nonneg_left h2 hγ0
        _ ≤ γ * (θ * (κ ^ (θ / 4) * InfNoisy ρ j f)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hθ0.le) hγ0
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hθ0
  have eswap : ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
      Boolean.Cube.avg (fun z => ∑ j ∈ univ \ J, Boolean.Cube.fhat (restr R z f) {j} ^ 4) =
      ∑ j ∈ univ \ J, ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
        Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R z f) {j} ^ 4) := by
    simp_rw [avg_finset_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [eswap]
  have htot : ∑ j ∈ univ \ J, InfNoisy ρ j f ≤ 1 / θ := by
    have h := gamma_mul_totInfNoisy_le_one f (le_of_eq (NSAux.ip_self_eq_one f hf)) θ
      ⟨hθ0.le, hθ1⟩
    have hsub : ∑ j ∈ univ \ J, InfNoisy ρ j f ≤ totInfNoisy ρ f :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hI0 i)
    rw [le_div_iff₀ hθ0]
    nlinarith
  have hK : 0 ≤ κ ^ (θ / 4) := Real.rpow_nonneg hκ _
  calc ∑ j ∈ univ \ J, ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
        Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R z f) {j} ^ 4)
      ≤ ∑ j ∈ univ \ J, γ * (κ ^ (θ / 4) * InfNoisy ρ j f) := Finset.sum_le_sum hj
    _ = γ * κ ^ (θ / 4) * ∑ j ∈ univ \ J, InfNoisy ρ j f := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ γ * κ ^ (θ / 4) * (1 / θ) :=
        mul_le_mul_of_nonneg_left htot (mul_nonneg (hθ0.le.trans hθγ) hK)
    _ = γ * κ ^ (θ / 4) / θ := by ring

lemma sqrt_sqrt_le_of {y s : ℝ} (hs : 0 ≤ s) (h : y ≤ s ^ 4) : Real.sqrt (Real.sqrt y) ≤ s := by
  have h1 : Real.sqrt y ≤ s ^ 2 := by
    calc Real.sqrt y ≤ Real.sqrt (s ^ 4) := Real.sqrt_le_sqrt h
      _ = s ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  calc Real.sqrt (Real.sqrt y) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt h1
    _ = s := Real.sqrt_sq hs

/-- Core of Theorem 3.20: for `k ≤ 2^m`, `θ = 2^{-(m+2)}` and noisy influences
`Inf_i^{(√(1-θ))}[f] ≤ κ` off `J`,
`𝒬(2^{-m}) Vr_{J̄}[f] ≤ (m+2) 2^{20} (W^{>k}[f] + ¼ (2κ^{θ/4})^{1/4})`. -/
theorem Wgt_ge_Vr_core (f : PM n → ℝ) (hf : IsBooleanValued f) (J : Finset (Fin n)) (k m : ℕ)
    (hkm : k ≤ 2 ^ m) (κ : ℝ) (hκ : 0 ≤ κ)
    (hinf : ∀ i, i ∉ J → InfNoisy (Real.sqrt (1 - (1 / 2 : ℝ) ^ (m + 2))) i f ≤ κ) :
    Q ((1 / 2 : ℝ) ^ m) * Vr Jᶜ f ≤ (m + 2) * 2 ^ 20 *
      (Wgt k f + (1 / 4) * Real.sqrt (Real.sqrt (2 * κ ^ ((1 / 2 : ℝ) ^ (m + 2) / 4)))) := by
  set θ : ℝ := (1 / 2 : ℝ) ^ (m + 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := (half_pow_mem _).2
  have hK : 0 ≤ κ ^ (θ / 4) := Real.rpow_nonneg hκ _
  refine tail_core J f k m hkm _ (by positivity) ?_
  intro γ δ hθγ hγ1 hδ0 hδ1 hγδ
  have hγ0 : 0 ≤ γ := hθ0.le.trans hθγ
  have hp : ∀ i, twoRate J θ γ i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; unfold twoRate; split_ifs
    · exact ⟨hθ0.le, hθ1⟩
    · exact ⟨hγ0, hγ1⟩
  have hmain := twoRate_noise_ge f hf J θ γ δ hp ⟨hδ0, hδ1⟩
  have hΩ := twoRate_omega_le f hf J θ γ κ hθ0 hθγ hγ1 hκ hinf
  have hx : (1 / 2 : ℝ) ^ (m + 1) = 2 * θ := by rw [hθ, pow_succ, pow_succ]; ring
  have hbound : δ * ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
      Boolean.Cube.avg (fun z => ∑ j ∈ univ \ J, Boolean.Cube.fhat (restr R z f) {j} ^ 4) ≤
      2 * κ ^ (θ / 4) := by
    calc _ ≤ δ * (γ * κ ^ (θ / 4) / θ) := mul_le_mul_of_nonneg_left hΩ hδ0
      _ = (γ * δ) * κ ^ (θ / 4) / θ := by ring
      _ ≤ (2 * θ) * κ ^ (θ / 4) / θ := by
          rw [← hx]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγδ hK) hθ0.le
      _ = 2 * κ ^ (θ / 4) := by field_simp
  have hsq := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hbound)
  unfold PhiJ GJ
  linarith

/-- `√(1-θ) ≤ 1 - θ/2`. -/
lemma sqrt_one_sub_le_half (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Real.sqrt (1 - θ) ≤ 1 - θ / 2 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- **Theorem 3.20**, with the explicit constant `C = 2^{26}`.

The proof follows the repaired argument described in the module docstring: two-rate random
restrictions, free with probability `θ = 2^{-(m+2)} ≍ 1/k` on `J` and `γ` off `J`, Theorem 3.10
with Lemma 3.9 applied only to coordinates off `J` (`twoRate_noise_ge`, `twoRate_omega_le`), and a
dyadic average over `γ ∈ {2^{-1}, …, 2^{-(m+1)}}` (`tail_core`, via `Wgt_ge_Vr_core`). -/
theorem Wgt_ge_Vr_explicit (n k : ℕ) (f : PM n → ℝ) (J : Finset (Fin n)) (κ : ℝ) (hk : 2 ≤ k)
    (hf : IsBooleanValued f) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hinf : ∀ i, i ∉ J → InfNoisy (1 - 1 / ((2 : ℝ) ^ 26 * k)) i f ≤ κ) :
    1 / Real.sqrt k * (1 / ((2 : ℝ) ^ 26 * Real.logb 2 k ^ (3 / 2 : ℝ))) * Vr Jᶜ f -
        κ ^ (1 / ((2 : ℝ) ^ 26 * k)) ≤ Wgt k f := by
  set C : ℝ := 2 ^ 26 with hC
  set L0 := Nat.log 2 k with hL0
  set m := L0 + 1 with hm
  have hk0 : k ≠ 0 := by omega
  have hpow_le : 2 ^ L0 ≤ k := Nat.pow_log_le_self 2 hk0
  have hlt : k < 2 ^ (L0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hL0pos : 1 ≤ L0 := Nat.log_pos (by norm_num) hk
  have hkm : k ≤ 2 ^ m := hlt.le
  have h2m : (2 : ℝ) ^ m ≤ 2 * k := by
    have : 2 ^ m ≤ 2 * k := by rw [hm, pow_succ]; omega
    exact_mod_cast this
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set θ : ℝ := (1 / 2 : ℝ) ^ (m + 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := (half_pow_mem _).2
  have hhm : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
  have hθlow : 1 / (8 * (k : ℝ)) ≤ θ := by
    have e : θ = (1 / 2 : ℝ) ^ m / 4 := by rw [hθ, pow_add]; norm_num; ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 / 2 : ℝ) ^ m * (2 * k) ≥ (1 / 2 : ℝ) ^ m * 2 ^ m :=
      mul_le_mul_of_nonneg_left h2m (by positivity)
    nlinarith
  -- influence hypothesis at the restriction rate
  have hinf' : ∀ i, i ∉ J → InfNoisy (Real.sqrt (1 - θ)) i f ≤ κ := by
    intro i hi
    refine le_trans (InfNoisy_mono i f (Real.sqrt_nonneg _) ?_) (hinf i hi)
    refine (sqrt_one_sub_le_half θ hθ0.le hθ1).trans ?_
    have : 1 / (C * k) ≤ θ / 2 := by
      have h1 : 1 / (C * k) ≤ 1 / (16 * k) :=
        one_div_le_one_div_of_le (by positivity) (by rw [hC]; nlinarith)
      have h2 : 1 / (16 * (k : ℝ)) = (1 / (8 * (k : ℝ))) / 2 := by field_simp; norm_num
      linarith
    linarith
  have hcore := Wgt_ge_Vr_core f hf J k m hkm κ hκ0 hinf'
  rw [← hθ] at hcore
  set E := (1 / 4) * Real.sqrt (Real.sqrt (2 * κ ^ (θ / 4))) with hE
  set Wk := Wgt k f
  set V := Vr Jᶜ f
  have hV0 : 0 ≤ V := by
    show 0 ≤ Vr Jᶜ f
    rw [Vr_eq_fourier]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the error term
  have hEle : E ≤ κ ^ (1 / (C * k)) := by
    have hexp : 1 / (C * k) ≤ θ / 16 := by
      have h1 : 1 / (C * k) ≤ 1 / (128 * k) :=
        one_div_le_one_div_of_le (by positivity) (by rw [hC]; nlinarith)
      have h2 : 1 / (128 * (k : ℝ)) = (1 / (8 * (k : ℝ))) / 16 := by field_simp; norm_num
      linarith
    have hκ1 : κ ≤ 1 := by linarith
    have hmono : κ ^ (θ / 16) ≤ κ ^ (1 / (C * k)) := by
      rcases hκ0.lt_or_eq with hpos | hzero
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hκ1 hexp
      · subst hzero
        rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    have h4 : (κ ^ (θ / 16)) ^ 4 = κ ^ (θ / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0]; norm_num; ring_nf
    have hs := sqrt_sqrt_le_of (y := 2 * κ ^ (θ / 4)) (s := 2 * κ ^ (θ / 16))
      (by positivity) (by rw [mul_pow, h4]; nlinarith [Real.rpow_nonneg hκ0 (θ / 4)])
    have : 0 ≤ κ ^ (θ / 16) := Real.rpow_nonneg hκ0 _
    rw [hE]
    nlinarith
  -- the main term
  set L := Real.logb 2 k with hL
  have hLge : (L0 : ℝ) ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hpow_le
  have hL1 : 1 ≤ L := le_trans (by exact_mod_cast hL0pos) hLge
  have hm2 : (m : ℝ) + 2 ≤ 4 * L := by
    have : ((m : ℕ) : ℝ) = L0 + 1 := by rw [hm]; push_cast; ring
    rw [this]; have : (1 : ℝ) ≤ L0 := by exact_mod_cast hL0pos
    linarith
  have hm3 : (m : ℝ) + 3 ≤ 5 * L := by
    have : ((m : ℕ) : ℝ) = L0 + 1 := by rw [hm]; push_cast; ring
    rw [this]; have : (1 : ℝ) ≤ L0 := by exact_mod_cast hL0pos
    linarith
  have hQ1 : 1 / (4 * Real.sqrt (10 * k * L)) ≤ Q ((1 / 2 : ℝ) ^ m) := by
    rw [Q_half_pow]
    have hX : 1 / (10 * k * L) ≤ (1 / 2 : ℝ) ^ m / (m + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : 5 * L * 2 ^ m ≤ 10 * k * L := by nlinarith
      have h2 : (1 / 2 : ℝ) ^ m * (5 * L * 2 ^ m) = 5 * L := by
        rw [show (1 / 2 : ℝ) ^ m * (5 * L * 2 ^ m) = 5 * L * ((1 / 2) ^ m * 2 ^ m) by ring, hhm,
          mul_one]
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m)
      linarith
    have hs := Real.sqrt_le_sqrt hX
    rw [one_div, Real.sqrt_inv, ← one_div] at hs
    calc 1 / (4 * Real.sqrt (10 * k * L)) = (1 / 4) * (1 / Real.sqrt (10 * k * L)) := by
          rw [one_div_mul_one_div]
      _ ≤ (1 / 4) * Real.sqrt ((1 / 2 : ℝ) ^ m / (m + 3)) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
  -- compare the stated coefficient with `Q₁ / ((m+2) 2^20)`
  have hsqrt10 : Real.sqrt (10 * k * L) = Real.sqrt 10 * Real.sqrt k * Real.sqrt L := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hs10 : Real.sqrt 10 ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hLpow : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hcoef : 1 / Real.sqrt k * (1 / (C * L ^ (3 / 2 : ℝ))) ≤
      Q ((1 / 2 : ℝ) ^ m) / ((m + 2) * 2 ^ 20) := by
    rw [hLpow]
    refine le_trans ?_ (div_le_div_of_nonneg_right hQ1 (by positivity))
    rw [hsqrt10]
    have hden : (4 * (Real.sqrt 10 * Real.sqrt k * Real.sqrt L)) * ((m + 2) * 2 ^ 20) ≤
        Real.sqrt k * (C * (L * Real.sqrt L)) := by
      have h1 : (4 * (Real.sqrt 10 * Real.sqrt k * Real.sqrt L)) * ((m + 2) * 2 ^ 20) ≤
          (4 * (4 * Real.sqrt k * Real.sqrt L)) * ((4 * L) * 2 ^ 20) := by
        have hsk' := hsk.le; have hsL' := hsL.le
        gcongr
      have h2 : (4 * (4 * Real.sqrt k * Real.sqrt L)) * ((4 * L) * 2 ^ 20) =
          Real.sqrt k * (C * (L * Real.sqrt L)) := by rw [hC]; ring
      linarith
    rw [div_div, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hden
  have hfinal : Q ((1 / 2 : ℝ) ^ m) / ((m + 2) * 2 ^ 20) * V ≤ Wk + E := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have := mul_le_mul_of_nonneg_right hcoef hV0
  linarith

/-- **Theorem 3.20.** There is a universal `C > 0` such that for `k ≥ 2`, Boolean-valued `f`,
`J ⊆ [n]`, and `0 ≤ κ ≤ ½` with `Inf_i^{(1-1/(Ck))}[f] ≤ κ` for all `i ∉ J`,
`W^{>k}[f] ≥ (1/√k) · 1/(C log₂^{1.5} k) · Vr_{J̄}[f] - κ^{1/(Ck)}` (`C = 2^{26}` works,
`Wgt_ge_Vr_explicit`). -/
theorem Wgt_ge_Vr :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ) (f : PM n → ℝ) (J : Finset (Fin n)) (κ : ℝ), 2 ≤ k → IsBooleanValued f →
        0 ≤ κ → κ ≤ 1 / 2 → (∀ i, i ∉ J → InfNoisy (1 - 1 / (C * k)) i f ≤ κ) →
        1 / Real.sqrt k * (1 / (C * Real.logb 2 k ^ (3 / 2 : ℝ))) * Vr Jᶜ f -
            κ ^ (1 / (C * k)) ≤ Wgt k f :=
  ⟨2 ^ 26, by positivity, fun n k f J κ hk hf hκ0 hκ hinf =>
    Wgt_ge_Vr_explicit n k f J κ hk hf hκ0 hκ hinf⟩

/-! ### Corollary 3.21 -/

/-- Rounding to the sign: `1[b ≠ sgn a] ≤ (b - a)²` for `b = ±1`. -/
lemma ne_sign_le_sq (a b : ℝ) (hb : b = 1 ∨ b = -1) :
    (if b ≠ (if 0 ≤ a then 1 else -1) then (1 : ℝ) else 0) ≤ (b - a) ^ 2 := by
  rcases hb with hb | hb <;> subst hb <;> by_cases ha : 0 ≤ a
  · simp [ha]; positivity
  · have h : (1 : ℝ) ≠ -1 := by norm_num
    rw [ite_eq_right ha, ite_eq_left h]; nlinarith
  · have h : (-1 : ℝ) ≠ 1 := by norm_num
    rw [ite_eq_left ha, ite_eq_left h]; nlinarith
  · have : ¬ ((-1 : ℝ) ≠ -1) := by simp
    simp [ha]; positivity

/-- The junta-size arithmetic of Corollary 3.21: with `τ = ε / (2 √k 2^{26} log₂^{1.5} k)` and
`c τ^{2^{26} k} ≤ 2^{26} k`, one has `c ≤ (k/ε)^{(27 + 31·2^{26}) k}`. -/
lemma junta_card_bound (k : ℕ) (ε L τ c : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL1 : 1 ≤ L) (hLk : L ≤ k)
    (hτ : τ = ε / (2 * (Real.sqrt k * 2 ^ 26 * (L * Real.sqrt L))))
    (hc : c * τ ^ ((2 : ℝ) ^ 26 * k) ≤ (2 : ℝ) ^ 26 * k) :
    c ≤ ((k : ℝ) / ε) ^ ((27 + 31 * 2 ^ 26) * (k : ℝ)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hskk : Real.sqrt (k : ℝ) ≤ k := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hsLL : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsL0 : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hsk0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = k / ε := ⟨_, rfl⟩
  rw [← hX]
  have hX2 : 2 ≤ X := by rw [hX, le_div_iff₀ hε0]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hkX : (k : ℝ) ≤ X := by rw [hX, le_div_iff₀ hε0]; nlinarith
  have hεX : 1 / ε ≤ X := by rw [hX, div_le_div_iff_of_pos_right hε0]; linarith
  have hτinv : 1 / τ ≤ X ^ (31 : ℕ) := by
    have e1 : 1 / τ = (2 * 2 ^ 26) * Real.sqrt k * (L * Real.sqrt L) * (1 / ε) := by
      rw [hτ]; field_simp
    have h2C : (2 : ℝ) * 2 ^ 26 ≤ X ^ 27 := by
      have : (2 : ℝ) ^ 27 ≤ X ^ 27 := pow_le_pow_left₀ (by norm_num) hX2 27
      norm_num at this ⊢; linarith
    have hLL : L * Real.sqrt L ≤ X ^ 2 := by
      have : L * Real.sqrt L ≤ (k : ℝ) * k :=
        mul_le_mul hLk (hsLL.trans hLk) hsL0.le (by positivity)
      nlinarith
    have hsX : Real.sqrt k ≤ X := hskk.trans hkX
    rw [e1, show (31 : ℕ) = 27 + 1 + 2 + 1 by norm_num, pow_add, pow_add, pow_add, pow_one]
    gcongr
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (2 : ℝ) ^ 26 * k := ⟨_, rfl⟩
  rw [← he] at hc
  have he1 : 1 ≤ e := by rw [he]; nlinarith
  have hτe : 0 < τ ^ e := Real.rpow_pos_of_pos hτ0 _
  have hc' : c ≤ e * (1 / τ) ^ e := by
    rw [Real.div_rpow zero_le_one hτ0.le, Real.one_rpow, mul_one_div, le_div_iff₀ hτe]
    exact hc
  have hpow1 : (1 / τ) ^ e ≤ X ^ (31 * e) := by
    calc (1 / τ) ^ e ≤ (X ^ (31 : ℕ)) ^ e :=
          Real.rpow_le_rpow (by positivity) hτinv (by linarith)
      _ = X ^ (31 * e) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hpow2 : e ≤ X ^ (27 : ℝ) := by
    have h1 : (2 : ℝ) ^ 26 ≤ X ^ (26 : ℕ) := pow_le_pow_left₀ (by norm_num) hX2 26
    calc e = (2 : ℝ) ^ 26 * k := he
      _ ≤ X ^ (26 : ℕ) * X := mul_le_mul h1 hkX (by positivity) (by positivity)
      _ = X ^ (27 : ℝ) := by rw [← pow_succ, ← Real.rpow_natCast]; norm_num
  have hpos1 : 0 ≤ (1 / τ) ^ e := by positivity
  calc c ≤ e * (1 / τ) ^ e := hc'
    _ ≤ X ^ (27 : ℝ) * X ^ (31 * e) := mul_le_mul hpow2 hpow1 hpos1 (by positivity)
    _ = X ^ (27 + 31 * e) := by rw [← Real.rpow_add hX0]
    _ ≤ X ^ ((27 + 31 * 2 ^ 26) * (k : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
        rw [he]; nlinarith

/-- **Corollary 3.21.** There are universal `C, A > 0` such that if `f` is Boolean-valued,
`k ≥ 2`, `ε ∈ (0, 1)` and `W^{>k}[f] ≤ ε / (2C √k log₂^{1.5} k)`, then there are a set `J` with
`|J| ≤ (k/ε)^{A k}` and a Boolean-valued `g` depending only on `J` with `Pr[f ≠ g] ≤ ε`
(`C = 2^{26}`, `A = 27 + 31·2^{26}`). In the proof, `J` is the set of coordinates with noisy
influence `> κ`; the paper's proof has this inequality reversed (`ERRATA.md`). -/
theorem close_to_junta :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∀ (n k : ℕ) (f : PM n → ℝ) (ε : ℝ), 2 ≤ k → IsBooleanValued f → 0 < ε → ε < 1 →
        Wgt k f ≤ ε / (2 * C * Real.sqrt k * Real.logb 2 k ^ (3 / 2 : ℝ)) →
        ∃ (J : Finset (Fin n)) (g : PM n → ℝ),
          (J.card : ℝ) ≤ ((k : ℝ) / ε) ^ (A * k) ∧ IsBooleanValued g ∧ Boolean.Cube.DependsOn J g ∧
            Boolean.Cube.avg (fun x => if f x ≠ g x then (1 : ℝ) else 0) ≤ ε := by
  refine ⟨2 ^ 26, by positivity, 27 + 31 * 2 ^ 26, by positivity, ?_⟩
  intro n k f ε hk hf hε0 hε1 hW
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2 k := ⟨_, rfl⟩
  rw [← hL] at hW
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; exact hkR
  have hLk : L ≤ k := by
    rw [hL, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hLpow : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsk1 : 1 ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hsL1 : 1 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.sqrt k * 2 ^ 26 * (L * Real.sqrt L) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have h1 : 1 ≤ L * Real.sqrt L := by nlinarith
    have h2 : (1 : ℝ) ≤ Real.sqrt k * 2 ^ 26 := by nlinarith
    rw [hD]; nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ε / (2 * D) := ⟨_, rfl⟩
  have hτeq : ε / (2 * 2 ^ 26 * Real.sqrt k * L ^ (3 / 2 : ℝ)) = τ := by
    rw [hτ, hD, hLpow]; ring_nf
  rw [hτeq] at hW
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 2 := by
    rw [hτ, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (2 : ℝ) ^ 26 * k := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by rw [he]; nlinarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = τ ^ e := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκdef]; exact Real.rpow_pos_of_pos hτ0 _
  have hκτ : κ ≤ τ := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ0 (by linarith) he1
    rwa [Real.rpow_one, ← hκdef] at this
  have hκroot : κ ^ (1 / ((2 : ℝ) ^ 26 * k)) = τ := by
    rw [hκdef, ← Real.rpow_mul hτ0.le, ← he, mul_one_div_cancel (by linarith), Real.rpow_one]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - 1 / ((2 : ℝ) ^ 26 * k) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin n), J = univ.filter (fun i : Fin n => κ < InfNoisy ρ i f) :=
    ⟨_, rfl⟩
  have hinf : ∀ i, i ∉ J → InfNoisy (1 - 1 / ((2 : ℝ) ^ 26 * k)) i f ≤ κ := by
    intro i hi
    rw [hJ] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rwa [← hρ]
  have hthm := Wgt_ge_Vr_explicit n k f J κ hk hf hκ0.le (hκτ.trans hτ1) hinf
  rw [hκroot, ← hL] at hthm
  have hcoef : 1 / Real.sqrt k * (1 / ((2 : ℝ) ^ 26 * L ^ (3 / 2 : ℝ))) = 1 / D := by
    rw [hD, hLpow]; field_simp
  rw [hcoef] at hthm
  have hV : Vr Jᶜ f ≤ ε := by
    have h1 : 1 / D * Vr Jᶜ f ≤ 2 * τ := by linarith
    have h2 : 2 * τ = ε / D := by rw [hτ]; field_simp
    rw [h2, one_div_mul_eq_div, div_le_div_iff_of_pos_right (by linarith)] at h1
    exact h1
  refine ⟨J, fun x => if 0 ≤ avgOut J f x then 1 else -1, ?_, ?_, ?_, ?_⟩
  · -- junta size
    have hρ0 : 0 ≤ ρ := by
      rw [hρ, sub_nonneg, div_le_one (by positivity)]; nlinarith
    have hρ1 : ρ < 1 := by
      rw [hρ]; have : 0 < 1 / ((2 : ℝ) ^ 26 * k) := by positivity
      linarith
    have hcard := card_highInfluence_le f (le_of_eq (NSAux.ip_self_eq_one f hf)) ρ κ hρ0 hρ1
    have h1ρ : 1 / (1 - ρ) = (2 : ℝ) ^ 26 * k := by rw [hρ]; field_simp; ring
    rw [h1ρ, ← hJ, hκdef, he] at hcard
    exact junta_card_bound k ε L τ _ hk hε0 hε1 hL1 hLk (by rw [hτ, hD]) hcard
  · intro x
    dsimp only; split_ifs <;> simp
  · intro x y hxy
    dsimp only
    rw [dependsOn_avgOut J f x y hxy]
  · calc Boolean.Cube.avg (fun x => if f x ≠ (if 0 ≤ avgOut J f x then 1 else -1) then (1 : ℝ) else 0)
        ≤ Boolean.Cube.avg (fun x => (f x - avgOut J f x) ^ 2) :=
          Boolean.Cube.avg_le_avg fun x => ne_sign_le_sq _ _ (hf x)
      _ = Vr Jᶜ f := dist_sq_avgOut_eq_Vr J f
      _ ≤ ε := hV

end Cube
end Gaussian.KindlerODonnell
