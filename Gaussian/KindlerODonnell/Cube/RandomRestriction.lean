import Gaussian.KindlerODonnell.Cube.Defs

/-!
# Kindler–O'Donnell §3.1: random restrictions (Fact 3.1 and the identities used later)

This file proves the identities for random restrictions of functions on the cube used in §3 of
G. Kindler and R. O'Donnell, *Gaussian noise sensitivity and Fourier tails*.

## Main results

* Fact 3.1: for a `δ`-random restriction `(R, z)`,
  `𝔼[Var[f_{R|z}]] = 2 NS_f(δ/2)` (`restrExpect_var`) and
  `𝔼[W^1[f_{R|z}]] = δ NS'_f(δ/2)` (`restrExpect_W1`).
  Stated for all real-valued `f` (the paper states them for Boolean `f`; the proof is spectral).
* `𝔼_R[Vr_R[f]] = 2 NS_f(δ/2)` (`subsetExpect_Vr`), used in the proof of Theorem 3.10.
* Composition of restriction and noise, used in Corollary 3.12:
  `𝔼_{(R,z) γ-random}[NS_{f_{R|z}}(δ)] = NS_f(γ δ)` (`restrExpect_NS`).
* Fourier coefficients of a restriction: `fhat_restr`
  (`\hat{f_{R|z}}(T) = ∑_{S ∩ R = T} f̂(S) χ_{S\R}(z)` for `T ⊆ R`, and `0` otherwise).
* `restr` preserves Boolean-valuedness: `isBooleanValued_restr`.

## Implementation notes

All identities are spectral: the Fourier coefficients of `f_{R|z}` (`fhat_restr`) are averaged over
`z`, and the moments of the `δ`-random subset `R` come from the binomial expansion
`∑_R w_δ(R) ∏_{i∈R} a_i ∏_{i∉R} b_i = ∏_i (δ a_i + (1-δ) b_i)` (`sum_subsetWeight_mul_prod`).
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

lemma isBooleanValued_restr (R : Finset (Fin n)) (z : PM n) (f : PM n → ℝ)
    (hf : IsBooleanValued f) : IsBooleanValued (restr R z f) :=
  fun _ => hf _

/-- Fourier coefficients of a restriction: `\hat{f_{R|z}}(T) = ∑_{S ∩ R = T} f̂(S) χ_{S\R}(z)` for
`T ⊆ R`, and `0` otherwise. -/
theorem fhat_restr (R : Finset (Fin n)) (z : PM n) (f : PM n → ℝ) (T : Finset (Fin n)) :
    Boolean.Cube.fhat (restr R z f) T =
      if T ⊆ R then
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ R = T), Boolean.Cube.fhat f S * Boolean.Cube.χ (S \ R) z
      else 0 := by
  rw [fhat_restr_eq_sum]
  split_ifs with hT
  · rfl
  · refine sum_eq_zero fun S hS => absurd ?_ hT
    rw [← (mem_filter.mp hS).2]
    exact inter_subset_right

/-! ### Moments of a `δ`-random subset -/

lemma subsetWeight_eq_prod (δ : ℝ) (R : Finset (Fin n)) :
    subsetWeight δ R = (∏ _i ∈ R, δ) * ∏ _i ∈ univ \ R, (1 - δ) := by
  rw [subsetWeight, prod_const, prod_const, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]

/-- Binomial expansion against the subset weights:
`∑_R w_δ(R) ∏_{i∈R} a_i ∏_{i∉R} b_i = ∏_i (δ a_i + (1-δ) b_i)`. -/
lemma sum_subsetWeight_mul_prod (δ : ℝ) (a b : Fin n → ℝ) :
    ∑ R : Finset (Fin n), subsetWeight δ R * ((∏ i ∈ R, a i) * ∏ i ∈ univ \ R, b i) =
      ∏ i, (δ * a i + (1 - δ) * b i) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun R _ => ?_
  rw [subsetWeight_eq_prod, prod_mul_distrib, prod_mul_distrib]
  ring

/-- `𝔼_R[ρ^{|S ∩ R|}] = (1 - δ + δρ)^{|S|}`. -/
lemma sum_subsetWeight_pow_inter (δ ρ : ℝ) (S : Finset (Fin n)) :
    ∑ R : Finset (Fin n), subsetWeight δ R * ρ ^ (S ∩ R).card = (1 - δ + δ * ρ) ^ S.card := by
  have h := sum_subsetWeight_mul_prod δ (fun i => if i ∈ S then ρ else 1) (fun _ => 1)
  have e1 : ∀ R : Finset (Fin n),
      (∏ i ∈ R, (if i ∈ S then ρ else 1)) * ∏ _i ∈ univ \ R, (1 : ℝ) = ρ ^ (S ∩ R).card := by
    intro R
    rw [prod_const_one, mul_one, prod_ite_mem, prod_const, inter_comm]
  have e2 : ∏ i, (δ * (if i ∈ S then ρ else 1) + (1 - δ) * 1) = (1 - δ + δ * ρ) ^ S.card := by
    have : ∀ i, δ * (if i ∈ S then ρ else 1) + (1 - δ) * 1 = if i ∈ S then 1 - δ + δ * ρ else 1 := by
      intro i; split_ifs <;> ring
    simp_rw [this]
    rw [prod_ite_mem, univ_inter, prod_const]
  simp_rw [e1] at h
  rw [h, e2]

/-- The subset weights sum to `1` (for every `δ`). -/
lemma sum_subsetWeight (δ : ℝ) : ∑ R : Finset (Fin n), subsetWeight δ R = 1 := by
  have := sum_subsetWeight_pow_inter (n := n) δ 0 ∅
  simpa using this

/-- `Pr_R[S ∩ R = {i}] = δ(1-δ)^{|S|-1}` for `i ∈ S`. -/
lemma sum_subsetWeight_inter_eq_singleton (δ : ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    ∑ R : Finset (Fin n), subsetWeight δ R * (if S ∩ R = {i} then 1 else 0) =
      δ * (1 - δ) ^ (S.card - 1) := by
  have h := sum_subsetWeight_mul_prod δ (fun j => if j ∉ S.erase i then 1 else 0)
    (fun j => if j ≠ i then 1 else 0)
  have e1 : ∀ R : Finset (Fin n),
      (∏ j ∈ R, (if j ∉ S.erase i then (1 : ℝ) else 0)) * ∏ j ∈ univ \ R, (if j ≠ i then 1 else 0)
        = if S ∩ R = {i} then 1 else 0 := by
    intro R
    rw [prod_ite_zero, prod_ite_zero, prod_const_one, prod_const_one, ite_zero_mul_ite_zero,
      mul_one]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      ext j
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hjS, hjR⟩
        by_contra hne
        exact h1 j hjR (mem_erase.mpr ⟨hne, hjS⟩)
      · rintro rfl
        refine ⟨hi, ?_⟩
        by_contra hR
        exact h2 j (mem_sdiff.mpr ⟨mem_univ _, hR⟩) rfl
    · intro hSR
      refine ⟨fun j hjR hj => ?_, fun j hj hji => ?_⟩
      · have : j ∈ S ∩ R := mem_inter.mpr ⟨mem_of_mem_erase hj, hjR⟩
        rw [hSR, mem_singleton] at this
        exact ne_of_mem_erase hj this
      · subst hji
        have : j ∈ S ∩ R := by rw [hSR]; exact mem_singleton_self _
        exact (mem_sdiff.mp hj).2 (mem_inter.mp this).2
  have e2 : ∏ j, (δ * (if j ∉ S.erase i then (1 : ℝ) else 0) + (1 - δ) * (if j ≠ i then 1 else 0))
      = δ * (1 - δ) ^ (S.card - 1) := by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    have hii : i ∉ S.erase i := notMem_erase i S
    simp only [hii, not_false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, mul_one, mul_zero,
      add_zero]
    congr 1
    have : ∀ j ∈ univ.erase i, δ * (if j ∉ S.erase i then (1 : ℝ) else 0) +
        (1 - δ) * (if ¬j = i then 1 else 0) = if j ∈ S then 1 - δ else 1 := by
      intro j hj
      have hji : j ≠ i := ne_of_mem_erase hj
      by_cases hjS : j ∈ S
      · have : j ∈ S.erase i := mem_erase.mpr ⟨hji, hjS⟩
        simp [this, hjS, hji]
      · have : j ∉ S.erase i := fun h => hjS (mem_of_mem_erase h)
        simp [this, hjS, hji]
    rw [prod_congr rfl this, prod_ite_mem, prod_const]
    congr 1
    rw [← card_erase_of_mem hi]
    congr 1
    ext j
    simp
  simp_rw [e1] at h
  rw [h, e2]

/-- `Pr_R[|S ∩ R| = 1] = |S| δ (1-δ)^{|S|-1}`. -/
lemma sum_subsetWeight_card_inter_eq_one (δ : ℝ) (S : Finset (Fin n)) :
    ∑ R : Finset (Fin n), subsetWeight δ R * (if (S ∩ R).card = 1 then 1 else 0) =
      (S.card : ℝ) * (δ * (1 - δ) ^ (S.card - 1)) := by
  have e : ∀ R : Finset (Fin n), (if (S ∩ R).card = 1 then (1 : ℝ) else 0) =
      ∑ i ∈ S, (if S ∩ R = {i} then 1 else 0) := by
    intro R
    by_cases h : (S ∩ R).card = 1
    · obtain ⟨a, ha⟩ := card_eq_one.mp h
      have haS : a ∈ S := mem_of_mem_inter_left (ha ▸ mem_singleton_self a)
      rw [sum_eq_single a]
      · simp [ha]
      · intro b _ hb; simp [ha, Ne.symm hb]
      · intro h'; exact absurd haS h'
    · simp only [h, ↓reduceIte]
      refine (sum_eq_zero fun i _ => ?_).symm
      refine ite_eq_right_iff.mpr fun h' => absurd ?_ h
      rw [h', card_singleton]
  simp_rw [e, mul_sum]
  rw [sum_comm]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => sum_subsetWeight_inter_eq_singleton δ S i hi

/-- Spectral restriction expectations: for any weight `g` on frequencies,
`𝔼_{(R,z)}[∑_T g(T) f̂_{R|z}(T)²] = ∑_S (𝔼_R g(S ∩ R)) f̂(S)²`. -/
lemma restrExpect_spectral (δ : ℝ) (f : PM n → ℝ) (g : Finset (Fin n) → ℝ) :
    restrExpect δ (fun R z => ∑ T : Finset (Fin n), g T * Boolean.Cube.fhat (restr R z f) T ^ 2) =
      ∑ S : Finset (Fin n),
        (∑ R : Finset (Fin n), subsetWeight δ R * g (S ∩ R)) * Boolean.Cube.fhat f S ^ 2 := by
  rw [restrExpect]
  simp_rw [avg_sum_fhat_restr_sq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun R _ => ?_
  ring

/-- Fact 3.1 (first identity): `𝔼[Var[f_{R|z}]] = 2 NS_f(δ/2)`; `subsetExpect_Vr` and
`restrExpect_var` restate it. -/
lemma restrExpect_var_eq (f : PM n → ℝ) (δ : ℝ) :
    restrExpect δ (fun R z => Boolean.Cube.var (restr R z f)) = 2 * NS (δ / 2) f := by
  simp_rw [var_eq_sum]
  rw [restrExpect_spectral, NS_eq_sum, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_mul]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  have e : ∀ R : Finset (Fin n), (if S ∩ R = ∅ then (0 : ℝ) else 1) = 1 - 0 ^ (S ∩ R).card := by
    intro R
    by_cases h : S ∩ R = ∅
    · simp [h]
    · have : (S ∩ R).card ≠ 0 := by simpa [card_eq_zero] using h
      simp [h, zero_pow this]
  simp_rw [e, mul_sub, mul_one, sum_sub_distrib, sum_subsetWeight, sum_subsetWeight_pow_inter]
  ring_nf

/-- `𝔼_R[Vr_R[f]] = 2 NS_f(δ/2)` for a `δ`-random subset `R` (an algebraic identity, valid for
every real `δ`). -/
theorem subsetExpect_Vr (f : PM n → ℝ) (δ : ℝ) :
    subsetExpect δ (fun R => Vr R f) = 2 * NS (δ / 2) f :=
  restrExpect_var_eq f δ

/-- **Fact 3.1 (first identity).** `𝔼[Var[f_{R|z}]] = 2 NS_f(δ/2)`. -/
theorem restrExpect_var (f : PM n → ℝ) (δ : ℝ) :
    restrExpect δ (fun R z => Boolean.Cube.var (restr R z f)) = 2 * NS (δ / 2) f :=
  restrExpect_var_eq f δ

/-- **Fact 3.1 (second identity).** `𝔼[W^1[f_{R|z}]] = δ NS'_f(δ/2)` (corrected `NS'`). -/
theorem restrExpect_W1 (f : PM n → ℝ) (δ : ℝ) :
    restrExpect δ (fun R z => W1 (restr R z f)) = δ * NSderiv (δ / 2) f := by
  simp_rw [W1, W_eq_sum]
  rw [restrExpect_spectral, NSderiv_eq_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_subsetWeight_card_inter_eq_one, show 1 - 2 * (δ / 2) = 1 - δ by ring]
  ring

/-- Restriction composed with noise: `𝔼_{(R,z) γ-random}[NS_{f_{R|z}}(δ)] = NS_f(γ δ)` (an
algebraic identity, valid for all real `γ, δ`; used in Corollary 3.12). -/
theorem restrExpect_NS (f : PM n → ℝ) (γ δ : ℝ) :
    restrExpect γ (fun R z => NS δ (restr R z f)) = NS (γ * δ) f := by
  have e : ∀ R z, NS δ (restr R z f) = ∑ T : Finset (Fin n),
      ((1 / 2) * (1 - (1 - 2 * δ) ^ T.card)) * Boolean.Cube.fhat (restr R z f) T ^ 2 := by
    intro R z
    rw [NS_eq_sum, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    ring
  simp_rw [e]
  rw [restrExpect_spectral, NS_eq_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [mul_sub, mul_one, ← mul_assoc, sum_sub_distrib, ← sum_mul, mul_comm _ (1 / 2 : ℝ),
    mul_assoc (1 / 2 : ℝ), ← mul_sum, sum_subsetWeight, sum_subsetWeight_pow_inter]
  ring_nf

end Cube
end Gaussian.KindlerODonnell
