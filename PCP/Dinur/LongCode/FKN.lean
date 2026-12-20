import Boolean.FKN.Anticoncentration
import PCP.Dinur.LongCode.AppendixB

/-!
# The Friedgut–Kalai–Naor theorem: proving `FKN_FirstTwoLevels`

This file proves the Friedgut–Kalai–Naor (FKN) theorem from the Bonami lemma
(`Boolean.FKN.Bonami`) and the low-degree anticoncentration bound
(`Boolean.FKN.Anticoncentration`): a Boolean function whose Fourier mass above degree `1` is
`δ` has either `f̂(∅)² ≥ 1 − 9601δ` or `f̂({i})² ≥ 1 − 9601δ` for some `i`. Specialized to
long-code words, this is the statement `FKN_FirstTwoLevels` used by the Appendix-B test of
Dinur's paper.

The proof follows O'Donnell, *Analysis of Boolean Functions*, with the explicit constant
`C' = 9601`: with `ℓ` the degree-`≤ 1` part of `f`, anticoncentration of `ℓ²` gives
`Var[ℓ²] ≤ 6400δ` (`var_trunc_sq_le`), and the identity
`Var[ℓ²] = 4·A0·A1 + 2·(A1² − S4)` (`var_trunc_sq_identity`) then forces one level-`≤ 1`
coefficient to carry almost all the mass.

## Main results

* `fkn_firstTwoLevels_mass`, `fkn_firstTwoLevels_generic`: FKN on an arbitrary finite cube.
* `fkn_singleton_coefficients_near_oneSpike`: the singleton coefficients are within squared
  distance `19202δ` of a vector with entries in `{0, 1, -1}`.
* `fkn_FirstTwoLevels`: the long-code statement.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators symmDiff
open Boolean.CubeFourier
open Boolean.FKN

/-! ### The FKN calculation -/

/-- `(f0 - L)² ≥ (|L| - 1)²` when `f0² = 1` (i.e. `f0 = ±1`).  The minimum of
`(f0 - L)²` over `f0 ∈ {±1}` is `(|L| - 1)²`. -/
theorem fkn_calc_min (f0 L : ℝ) (hf0 : f0 ^ 2 = 1) :
    (|L| - 1) ^ 2 ≤ (f0 - L) ^ 2 := by
  have hf0le : f0 ≤ 1 := by nlinarith [hf0, sq_nonneg (f0 - 1)]
  have hf0ge : -1 ≤ f0 := by nlinarith [hf0, sq_nonneg (f0 + 1)]
  rcases le_or_gt 0 L with hL | hL
  · rw [abs_of_nonneg hL]; nlinarith [hf0le, hf0ge, hL]
  · rw [abs_of_neg hL]; nlinarith [hf0le, hf0ge, hL]

/-- **The FKN calculation** (an exercise in O'Donnell's book).  For `0 ≤ δ ≤ 1/1600`
and reals `f0, L` with `f0² = 1` and `|L² − 1| ≥ 39√δ`, we have `(f0 − L)² ≥ 169δ`. -/
theorem fkn_calculation (δ f0 L : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1600)
    (hf0 : f0 ^ 2 = 1) (hLsq : 39 * Real.sqrt δ ≤ |L ^ 2 - 1|) :
    169 * δ ≤ (f0 - L) ^ 2 := by
  -- (L²-1)² ≥ (39√δ)² = 1521·δ
  have hsqrt : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0
  have hsqrtnn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hLsq2 : 1521 * δ ≤ (L ^ 2 - 1) ^ 2 := by
    have habs : (39 * Real.sqrt δ) ^ 2 ≤ |L ^ 2 - 1| ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hLsq
    rw [sq_abs] at habs
    nlinarith [habs, hsqrt]
  -- m := |L|, m ≥ 0, m² = L²
  set m := |L| with hm
  have hmnn : 0 ≤ m := abs_nonneg L
  have hm2 : m ^ 2 = L ^ 2 := sq_abs L
  -- (m²-1)² ≥ 1521δ  (rewrite L² = m²)
  have hkey : 1521 * δ ≤ (m ^ 2 - 1) ^ 2 := by rw [hm2]; exact hLsq2
  -- (f0-L)² ≥ (m-1)²
  have hmin : (m - 1) ^ 2 ≤ (f0 - L) ^ 2 := fkn_calc_min f0 L hf0
  -- reduce to: 169δ ≤ (m-1)²
  refine le_trans ?_ hmin
  rcases le_or_gt m 2 with hm2le | hm2gt
  · -- |L| ≤ 2 ⟹ (m+1)² ≤ 9 ⟹ (m-1)² = (m²-1)²/(m+1)² ≥ 1521δ/9 = 169δ
    have hfac : (m ^ 2 - 1) ^ 2 = (m - 1) ^ 2 * (m + 1) ^ 2 := by ring
    have hbound : (m + 1) ^ 2 ≤ 9 := by nlinarith [hmnn, hm2le]
    nlinarith [hkey, hfac, hbound, sq_nonneg (m - 1), hmnn]
  · -- |L| > 2 ⟹ (m-1)² > 1 ≥ 169δ
    have h169 : 169 * δ ≤ 1 := by nlinarith [hδ]
    nlinarith [hm2gt, h169, hmnn]

/-! ### Orthonormality for character combinations

For `h = ∑_{α ∈ T} c_α χ_α` we have `𝔼[h²] = ∑_{α∈T} c_α²` and `𝔼[h] = ∑_{α∈T,α=∅} c_α`
(`= c_∅` if `∅ ∈ T`, else `0`). -/

section Combo

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `χ_α` as a product over all coordinates. -/
theorem chiB_prod_univ (α : Finset I) (s : I → Bool) :
    chiB α s = ∏ i : I, (if i ∈ α then signOf (s i) else 1) := by
  classical
  rw [chiB_apply, ← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext i; simp

/-- The multiplicative group law of characters: `χ_α · χ_β = χ_{α ∆ β}`. -/
theorem chiB_mul (α β : Finset I) (s : I → Bool) :
    chiB α s * chiB β s = chiB (α ∆ β) s := by
  classical
  rw [chiB_prod_univ, chiB_prod_univ, chiB_prod_univ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases ha : i ∈ α <;> by_cases hb : i ∈ β <;>
    simp [ha, hb, Finset.mem_symmDiff, signOf_sq]

/-- The expectation of a character combination's square is the sum of squared
coefficients (orthonormality). -/
theorem expect_sq_of_combo (T : Finset (Finset I)) (c : Finset I → ℝ) :
    expect (fun x => (∑ α ∈ T, c α * chiB α x) ^ 2)
      = ∑ α ∈ T, (c α) ^ 2 := by
  classical
  -- expand the square into a double sum
  have hsq : (fun x => (∑ α ∈ T, c α * chiB α x) ^ 2)
      = (fun x => ∑ α ∈ T, ∑ β ∈ T, (c α * c β) * (chiB α x * chiB β x)) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    ring
  rw [hsq]
  -- pull expect through the finite double sum
  rw [show (fun x => ∑ α ∈ T, ∑ β ∈ T, (c α * c β) * (chiB α x * chiB β x))
        = (fun x => ∑ p ∈ T ×ˢ T, (c p.1 * c p.2) * (chiB p.1 x * chiB p.2 x)) from by
    funext x; rw [Finset.sum_product]]
  rw [expect_sum]
  rw [show (fun p : Finset I × Finset I =>
        expect (fun x => (c p.1 * c p.2) * (chiB p.1 x * chiB p.2 x)))
      = (fun p : Finset I × Finset I =>
        (c p.1 * c p.2) * (if p.1 = p.2 then (1 : ℝ) else 0)) from by
    funext p; rw [expect_const_mul, expect_chiB_mul_chiB]]
  -- collapse the diagonal
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro α hα
  rw [Finset.sum_eq_single α]
  · rw [ite_eq_left rfl, mul_one, sq]
  · intro β _ hβ; rw [ite_eq_right (fun h => hβ h.symm), mul_zero]
  · intro h; exact absurd hα h

/-- `𝔼[χ_α] = [α = ∅]`. -/
theorem expect_chiB (α : Finset I) :
    expect (fun x => chiB α x) = if α = ∅ then (1 : ℝ) else 0 := by
  have h := expect_chiB_mul_chiB α (∅ : Finset I)
  rw [show (fun x => chiB α x) = (fun x => chiB α x * chiB (∅ : Finset I) x) from by
    funext x; rw [chiB_empty, mul_one]]
  rw [h]

/-- The expectation of a character combination picks out the `∅` coefficient. -/
theorem expect_of_combo (T : Finset (Finset I)) (c : Finset I → ℝ) :
    expect (fun x => ∑ α ∈ T, c α * chiB α x)
      = ∑ α ∈ T.filter (fun α => α = ∅), c α := by
  classical
  rw [expect_sum]
  rw [show (fun α => expect (fun x => c α * chiB α x))
      = (fun α => c α * (if α = ∅ then (1 : ℝ) else 0)) from by
    funext α; rw [expect_const_mul, expect_chiB]]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α = ∅ <;> simp [hα]

/-! ### The degree-`≤ 1` truncation and its moments -/

/-- The degree-`≤ 1` truncation `ℓ = ∑_{|α| ≤ 1} f̂_α χ_α`. -/
noncomputable def trunc (f : (I → Bool) → ℝ) : (I → Bool) → ℝ :=
  fun x => ∑ α ∈ Finset.univ.filter (fun α : Finset I => α.card ≤ 1),
    fourierCoeff f α * chiB α x

/-- `f − ℓ = ∑_{|α| > 1} f̂_α χ_α`. -/
theorem sub_trunc_eq (f : (I → Bool) → ℝ) (x : I → Bool) :
    f x - trunc f x
      = ∑ α ∈ Finset.univ.filter (fun α : Finset I => 1 < α.card),
          fourierCoeff f α * chiB α x := by
  classical
  unfold trunc
  rw [← fourier_inversion f x]
  -- split univ into card ≤ 1 and card > 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset I))
        (fun α => α.card ≤ 1) (fun α => fourierCoeff f α * chiB α x)]
  have hfilt : (Finset.univ.filter (fun α : Finset I => ¬ α.card ≤ 1))
      = Finset.univ.filter (fun α : Finset I => 1 < α.card) := by
    apply Finset.filter_congr; intro α _; simp [not_le]
  rw [hfilt]
  ring

/-- `𝔼[ℓ²] = ∑_{|α| ≤ 1} f̂_α²`. -/
theorem expect_trunc_sq (f : (I → Bool) → ℝ) :
    expect (fun x => (trunc f x) ^ 2)
      = ∑ α ∈ Finset.univ.filter (fun α : Finset I => α.card ≤ 1),
          (fourierCoeff f α) ^ 2 := by
  unfold trunc
  exact expect_sq_of_combo _ _

/-- `𝔼[(f − ℓ)²] = ∑_{|α| > 1} f̂_α²`. -/
theorem expect_sub_trunc_sq (f : (I → Bool) → ℝ) :
    expect (fun x => (f x - trunc f x) ^ 2)
      = ∑ α ∈ Finset.univ.filter (fun α : Finset I => 1 < α.card),
          (fourierCoeff f α) ^ 2 := by
  rw [show (fun x => (f x - trunc f x) ^ 2)
      = (fun x => (∑ α ∈ Finset.univ.filter (fun α : Finset I => 1 < α.card),
          fourierCoeff f α * chiB α x) ^ 2) from by
    funext x; rw [sub_trunc_eq f x]]
  exact expect_sq_of_combo _ _

/-- The Fourier coefficient of a squared character combination:
`((∑_{α∈T} c_α χ_α)²)^(γ) = ∑_{(α,β)∈T×T, α∆β=γ} c_α c_β`. -/
theorem fourierCoeff_combo_sq (T : Finset (Finset I)) (c : Finset I → ℝ) (γ : Finset I) :
    fourierCoeff (fun x => (∑ α ∈ T, c α * chiB α x) ^ 2) γ
      = ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 ∆ p.2 = γ), c p.1 * c p.2 := by
  classical
  unfold fourierCoeff
  -- expand the square
  rw [show (fun x => (∑ α ∈ T, c α * chiB α x) ^ 2 * chiB γ x)
        = (fun x => ∑ p ∈ T ×ˢ T, (c p.1 * c p.2) * (chiB (p.1 ∆ p.2) x * chiB γ x)) from by
    funext x
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro β _
    rw [← chiB_mul]; ring]
  rw [expect_sum]
  rw [show (fun p : Finset I × Finset I =>
        expect (fun x => (c p.1 * c p.2) * (chiB (p.1 ∆ p.2) x * chiB γ x)))
      = (fun p : Finset I × Finset I =>
        (c p.1 * c p.2) * (if p.1 ∆ p.2 = γ then (1 : ℝ) else 0)) from by
    funext p; rw [expect_const_mul, expect_chiB_mul_chiB]]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 ∆ p.2 = γ <;> simp [h]

/-- `|α ∆ β| ≤ |α| + |β|`. -/
theorem card_symmDiff_le (α β : Finset I) : (α ∆ β).card ≤ α.card + β.card := by
  classical
  have hsub : α ∆ β ⊆ α ∪ β := by
    have h : α ∆ β ≤ α ⊔ β := symmDiff_le_sup
    simpa using h
  calc (α ∆ β).card ≤ (α ∪ β).card := Finset.card_le_card hsub
    _ ≤ α.card + β.card := Finset.card_union_le α β

/-- The truncation `ℓ = ∑_{|α|≤1} f̂_α χ_α` has its square of degree `≤ 2`. -/
theorem trunc_sq_degLE_two (f : (I → Bool) → ℝ) (γ : Finset I) (hγ : 2 < γ.card) :
    fourierCoeff (fun x => (trunc f x) ^ 2) γ = 0 := by
  classical
  unfold trunc
  rw [fourierCoeff_combo_sq]
  -- the filtered set is empty
  have hempty : ((Finset.univ.filter (fun α : Finset I => α.card ≤ 1)) ×ˢ
      (Finset.univ.filter (fun α : Finset I => α.card ≤ 1))).filter
      (fun p => p.1 ∆ p.2 = γ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    intro hpγ
    -- |α|,|β| ≤ 1 ⟹ |α∆β| ≤ 2 < |γ|, contradiction with α∆β=γ
    have h1 := card_symmDiff_le p.1 p.2
    rw [hpγ] at h1
    omega
  rw [hempty, Finset.sum_empty]

/-- If `𝔼[g²] = 0` then `g` is pointwise `0`. -/
theorem eq_zero_of_expect_sq_zero (g : (I → Bool) → ℝ)
    (h : expect (fun x => (g x) ^ 2) = 0) (x : I → Bool) : g x = 0 := by
  classical
  unfold expect at h
  have hcard : (0 : ℝ) < (Fintype.card (I → Bool) : ℝ) := by rw [card_cube]; positivity
  have hsum : (∑ x : I → Bool, (g x) ^ 2) = 0 := by
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h (by positivity)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (g x))).mp hsum x
      (Finset.mem_univ x)
  exact pow_eq_zero_iff (by norm_num) |>.mp this

end Combo

/-! ### Assembling the FKN dichotomy for an arbitrary finite Boolean cube

The analytic proof depends only on a finite coordinate type, not on the long-code convention that
the coordinates themselves have type `Fin s → Bool`. We therefore state the theorem for a
generic finite coordinate type and recover the Appendix-B statement as a specialization below. -/

/-- The `±1` encoding of an arbitrary Boolean cube word. -/
noncomputable def boolSign {I : Type*} (A : (I → Bool) → Bool) : (I → Bool) → ℝ :=
  fun x => signOf (A x)

/-- A Walsh coefficient of the `±1` encoding of an arbitrary Boolean cube word. -/
noncomputable def boolCoeff {I : Type*} [Fintype I] [DecidableEq I]
    (A : (I → Bool) → Bool) (α : Finset I) : ℝ :=
  fourierCoeff (boolSign A) α

theorem boolSign_sq {I : Type*} (A : (I → Bool) → Bool) (x : I → Bool) :
    (boolSign A x) ^ 2 = 1 := by
  unfold boolSign
  rw [sq]
  exact signOf_sq (A x)

/-- Parseval normalization for an arbitrary Boolean cube word. -/
theorem sum_boolCoeff_sq_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    (A : (I → Bool) → Bool) :
    (∑ α : Finset I, (boolCoeff A α) ^ 2) = 1 := by
  unfold boolCoeff
  rw [parseval (boolSign A)]
  rw [show (fun x => (boolSign A x) ^ 2) = (fun _ : I → Bool => (1 : ℝ)) from
    funext (fun x => boolSign_sq A x)]
  exact expect_const 1

/-- The level-`0` mass `A0 = Â_∅²`. -/
noncomputable def A0 {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : ℝ := (boolCoeff A ∅) ^ 2

/-- The level-`1` mass `A1 = ∑_{|α|=1} Â_α²`. -/
noncomputable def A1 {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α : Finset (I) => α.card = 1), (boolCoeff A α) ^ 2

/-- The level-`1` fourth-power mass `S4 = ∑_{|α|=1} Â_α⁴`. -/
noncomputable def S4 {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α : Finset (I) => α.card = 1), (boolCoeff A α) ^ 4

/-- The high-degree mass `δ = ∑_{|α|>1} Â_α²`. -/
noncomputable def deltaHi {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α : Finset (I) => 1 < α.card), (boolCoeff A α) ^ 2

theorem A1_nonneg {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : 0 ≤ A1 A :=
  Finset.sum_nonneg (fun _α _ => sq_nonneg _)

theorem A0_nonneg {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : 0 ≤ A0 A := sq_nonneg _

theorem deltaHi_nonneg {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : 0 ≤ deltaHi A :=
  Finset.sum_nonneg (fun _α _ => sq_nonneg _)

/-- **Three-way Parseval split** `A0 + A1 + δ = 1`. -/
theorem parseval_split {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    A0 A + A1 A + deltaHi A = 1 := by
  classical
  have htot := sum_boolCoeff_sq_eq_one A
  -- partition univ into {∅}, {card = 1}, {card > 1}
  set u := (Finset.univ : Finset (Finset (I)))
  -- first split off card ≤ 1 vs card > 1
  rw [← Finset.sum_filter_add_sum_filter_not u (fun α => α.card ≤ 1)
        (fun α => (boolCoeff A α) ^ 2)] at htot
  have hnot : (u.filter (fun α => ¬ α.card ≤ 1))
      = u.filter (fun α : Finset (I) => 1 < α.card) := by
    apply Finset.filter_congr; intro α _; simp [not_le]
  rw [hnot] at htot
  -- now split card ≤ 1 into card = 0 (= ∅) and card = 1
  rw [← Finset.sum_filter_add_sum_filter_not (u.filter (fun α => α.card ≤ 1))
        (fun α => α.card = 0) (fun α => (boolCoeff A α) ^ 2)] at htot
  -- card = 0 part is just {∅}
  have hcard0 : (u.filter (fun α => α.card ≤ 1)).filter (fun α => α.card = 0)
      = {(∅ : Finset (I))} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero, u]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro h; exact ⟨by rw [h]; simp, h⟩
  have hcard1 : (u.filter (fun α => α.card ≤ 1)).filter (fun α => ¬ α.card = 0)
      = u.filter (fun α : Finset (I) => α.card = 1) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
    omega
  rw [hcard0, hcard1] at htot
  rw [Finset.sum_singleton] at htot
  unfold A0 A1 deltaHi
  linarith [htot]

/-! ### The mean of `ℓ²` is `1 − δ` -/

/-- `𝔼[ℓ²] = A0 + A1 = 1 − δ`. -/
theorem expect_trunc_sq_eq {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    expect (fun x => (trunc (boolSign A) x) ^ 2) = 1 - deltaHi A := by
  classical
  rw [expect_trunc_sq (boolSign A)]
  -- ∑_{|α|≤1} Â² = A0 + A1
  have hsplit : (∑ α ∈ Finset.univ.filter (fun α : Finset (I) => α.card ≤ 1),
      (fourierCoeff (boolSign A) α) ^ 2) = A0 A + A1 A := by
    -- split card ≤ 1 into card = 0 and card = 1
    rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun α : Finset (I) => α.card ≤ 1))
          (fun α => α.card = 0) (fun α => (fourierCoeff (boolSign A) α) ^ 2)]
    have hcard0 : (Finset.univ.filter (fun α : Finset (I) => α.card ≤ 1)).filter
        (fun α => α.card = 0) = {(∅ : Finset (I))} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro h; exact ⟨by rw [h]; simp, h⟩
    have hcard1 : (Finset.univ.filter (fun α : Finset (I) => α.card ≤ 1)).filter
        (fun α => ¬ α.card = 0) = Finset.univ.filter (fun α : Finset (I) => α.card = 1) := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hcard0, hcard1, Finset.sum_singleton]
    rfl
  rw [hsplit]
  have hp := parseval_split A
  linarith [hp]

/-- `𝔼[(f − ℓ)²] = δ`. -/
theorem expect_sub_trunc_sq_eq {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    expect (fun x => (boolSign A x - trunc (boolSign A) x) ^ 2) = deltaHi A := by
  rw [expect_sub_trunc_sq (boolSign A)]
  rfl

/-! ### The variance of `ℓ²` and its anticoncentration bound -/

/-- The variance `V = 𝔼[(ℓ² − 𝔼ℓ²)²]` of `ℓ²`, with `𝔼ℓ² = 1 − δ`. -/
noncomputable def varTruncSq {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : ℝ :=
  expect (fun x => ((trunc (boolSign A) x) ^ 2 - (1 - deltaHi A)) ^ 2)

theorem varTruncSq_nonneg {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : 0 ≤ varTruncSq A :=
  Boolean.FKN.expect_nonneg (fun _x => sq_nonneg _)

/-- Pointwise calculation: if the anticoncentration event holds and `V > 6400δ`,
the integrand `(f₀ − L)²` is at least `169δ`.  Here `f₀ = ±1` (`f₀²=1`),
`L = ℓ(x)`, `h = L²`, `μ = 1 − δ`. -/
theorem event_imp_calc (δ V f0 L : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1600)
    (hf0 : f0 ^ 2 = 1) (hVgt : 6400 * δ < V)
    (hevent : (1 / 2) * Real.sqrt V ≤ |L ^ 2 - (1 - δ)|) :
    169 * δ ≤ (f0 - L) ^ 2 := by
  have hsqrtδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0
  have hsqrtδnn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hVnn : 0 ≤ V := by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 6400) hδ0]
  have hsqrtV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hVnn
  -- (1/2)√V > 40√δ  since V > 6400δ = (80√δ)², so √V > 80√δ
  have hsqrtVgt : 80 * Real.sqrt δ < Real.sqrt V := by
    have h1 : (80 * Real.sqrt δ) ^ 2 < (Real.sqrt V) ^ 2 := by
      rw [hsqrtV]; nlinarith [hsqrtδ, hVgt]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg V) h1
  -- δ ≤ √δ  (since 0 ≤ δ ≤ 1)
  have hδle : δ ≤ Real.sqrt δ := by
    nlinarith [hsqrtδ, hsqrtδnn, hδ]
  -- |L² − 1| ≥ 39√δ
  have hLsq : 39 * Real.sqrt δ ≤ |L ^ 2 - 1| := by
    have htri : |L ^ 2 - (1 - δ)| - δ ≤ |L ^ 2 - 1| := by
      have := abs_sub_abs_le_abs_sub (L ^ 2 - (1 - δ)) (L ^ 2 - 1)
      have heq : (L ^ 2 - (1 - δ)) - (L ^ 2 - 1) = δ := by ring
      rw [heq] at this
      rw [abs_of_nonneg hδ0] at this
      linarith [this]
    nlinarith [hevent, hsqrtVgt, hδle, htri]
  exact fkn_calculation δ f0 L hδ0 hδ hf0 hLsq

/-- **The variance bound** `Var[ℓ²] ≤ 6400·δ` for `δ ≤ 1/1600`.  If it failed, low-degree
anticoncentration (`k = 2`) applied to `ℓ²` and the FKN calculation would give
`𝔼[(f − ℓ)²] ≥ 169δ/144`, contradicting `𝔼[(f − ℓ)²] = δ` unless `δ = 0`, and `δ = 0` forces
`Var[ℓ²] = 0`. -/
theorem var_trunc_sq_le {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) (hδ : deltaHi A ≤ 1 / 1600) :
    varTruncSq A ≤ 6400 * deltaHi A := by
  classical
  set δ := deltaHi A with hδdef
  have hδ0 : 0 ≤ δ := deltaHi_nonneg A
  set f := boolSign A with hf
  set ℓ := trunc f with hℓ
  -- by contradiction: suppose V > 6400δ
  by_contra hcon
  push Not at hcon
  have hVgt : 6400 * δ < varTruncSq A := hcon
  -- V > 0
  have hVpos : 0 < varTruncSq A := by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 6400) hδ0]
  -- apply low_deg_anticonc to ℓ² (degree ≤ 2), k = 2, mean μ = 1 - δ
  have hdeg : ∀ γ : Finset (I), 2 < γ.card →
      fourierCoeff (fun x => (ℓ x) ^ 2) γ = 0 := fun γ hγ => trunc_sq_degLE_two f γ hγ
  have hVeq : varTruncSq A = expect (fun x => ((ℓ x) ^ 2 - (1 - δ)) ^ 2) := rfl
  have hanti := Boolean.FKN.low_deg_anticonc (fun x => (ℓ x) ^ 2) 2 (by norm_num)
    hdeg (1 - δ) (varTruncSq A) hVeq hVpos
  -- (1/16)(1/9)^{2-1} = 1/144
  have hconst : (1 / 16) * (1 / 9 : ℝ) ^ (2 - 1) = 1 / 144 := by norm_num
  rw [hconst] at hanti
  -- pointwise lower bound: (f x - ℓ x)² ≥ 169δ · 1_event
  have hptwise : ∀ x : I → Bool,
      169 * δ * (if (1 / 2) * Real.sqrt (varTruncSq A) ≤ |(ℓ x) ^ 2 - (1 - δ)| then (1 : ℝ) else 0)
        ≤ (f x - ℓ x) ^ 2 := by
    intro x
    by_cases hx : (1 / 2) * Real.sqrt (varTruncSq A) ≤ |(ℓ x) ^ 2 - (1 - δ)|
    · rw [ite_eq_left hx, mul_one]
      have hf0 : (f x) ^ 2 = 1 := by rw [hf]; exact boolSign_sq A x
      exact event_imp_calc δ (varTruncSq A) (f x) (ℓ x) hδ0 hδ hf0 hVgt hx
    · rw [ite_eq_right hx, mul_zero]; exact sq_nonneg _
  -- integrate: δ = 𝔼[(f-ℓ)²] ≥ 169δ · Pr[event] ≥ 169δ/144
  have hint : 169 * δ * (1 / 144) ≤ expect (fun x => (f x - ℓ x) ^ 2) := by
    calc 169 * δ * (1 / 144)
        = 169 * δ * expect (fun x => if (1 / 2) * Real.sqrt (varTruncSq A)
              ≤ |(ℓ x) ^ 2 - (1 - δ)| then (1 : ℝ) else 0)
          - 169 * δ * (expect (fun x => if (1 / 2) * Real.sqrt (varTruncSq A)
              ≤ |(ℓ x) ^ 2 - (1 - δ)| then (1 : ℝ) else 0) - 1 / 144) := by ring
      _ ≤ 169 * δ * expect (fun x => if (1 / 2) * Real.sqrt (varTruncSq A)
              ≤ |(ℓ x) ^ 2 - (1 - δ)| then (1 : ℝ) else 0) := by
          have hge : 1 / 144 ≤ expect (fun x => if (1 / 2) * Real.sqrt (varTruncSq A)
              ≤ |(ℓ x) ^ 2 - (1 - δ)| then (1 : ℝ) else 0) := hanti
          nlinarith [hge, mul_nonneg (by norm_num : (0:ℝ) ≤ 169) hδ0]
      _ = expect (fun x => 169 * δ * (if (1 / 2) * Real.sqrt (varTruncSq A)
              ≤ |(ℓ x) ^ 2 - (1 - δ)| then (1 : ℝ) else 0)) := by
          rw [expect_const_mul]
      _ ≤ expect (fun x => (f x - ℓ x) ^ 2) :=
          Boolean.FKN.expect_mono hptwise
  -- but 𝔼[(f-ℓ)²] = δ
  have hδeq : expect (fun x => (f x - ℓ x) ^ 2) = δ := by
    rw [hf, hℓ, hδdef]; exact expect_sub_trunc_sq_eq A
  rw [hδeq] at hint
  -- `169/144 > 1`, so `169δ/144 ≤ δ` forces `δ = 0`.
  have hδzero : δ = 0 := by nlinarith [hint, hδ0]
  -- δ = 0 ⟹ f = ℓ pointwise ⟹ ℓ² = 1 ⟹ V = 0, contradicting hVpos
  have hsub0 : expect (fun x => (f x - ℓ x) ^ 2) = 0 := by rw [hδeq, hδzero]
  have hfℓ : ∀ x, f x - ℓ x = 0 := fun x =>
    eq_zero_of_expect_sq_zero (fun x => f x - ℓ x) hsub0 x
  have hV0 : varTruncSq A = 0 := by
    rw [hVeq, hδzero]
    have : (fun x : I → Bool => ((ℓ x) ^ 2 - (1 - 0)) ^ 2) = (fun _ => 0) := by
      funext x
      have hfx : f x = ℓ x := by linarith [hfℓ x]
      have : (ℓ x) ^ 2 = 1 := by rw [← hfx, hf]; exact boolSign_sq A x
      rw [this]; ring
    rw [this]; exact expect_const 0
  linarith [hVpos, hV0]

/-! ### The Fourier identity for `Var[ℓ²]`

`Var[ℓ²] = 4·A0·A1 + 2·(A1² − S4)`, where `A0 = Â_∅²`, `A1 = ∑_{|α|=1} Â_α²`,
`S4 = ∑_{|α|=1} Â_α⁴`.  See `var_trunc_sq_identity`. -/

/-- `0 ≤ A1² − S4`, since `A1² − S4 = ∑_{α≠β} Â_α²Â_β² ≥ 0` (off-diagonal terms of
`A1² = (∑ Â_α²)²`). -/
theorem A1_sq_sub_S4_nonneg {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) : 0 ≤ A1 A ^ 2 - S4 A := by
  classical
  set T := Finset.univ.filter (fun α : Finset (I) => α.card = 1) with hT
  -- A1² = (∑_{α∈T} Â²)² = ∑_{α,β∈T} Â_α²Â_β²  ;  S4 = ∑_{α∈T} Â_α⁴
  have hA1 : A1 A = ∑ α ∈ T, (boolCoeff A α) ^ 2 := rfl
  have hS4 : S4 A = ∑ α ∈ T, (boolCoeff A α) ^ 4 := rfl
  rw [hA1, hS4, sq, Finset.sum_mul_sum]
  -- ∑_{α,β} Â_α²Â_β² - ∑_α Â_α⁴ = ∑_{α,β, α≠β} Â_α²Â_β² ≥ 0
  rw [show (∑ α ∈ T, ∑ β ∈ T, (boolCoeff A α)^2 * (boolCoeff A β)^2) - ∑ α ∈ T, (boolCoeff A α)^4
        = ∑ α ∈ T, (∑ β ∈ T, (boolCoeff A α)^2 * (boolCoeff A β)^2 - (boolCoeff A α)^4) from by
    rw [← Finset.sum_sub_distrib]]
  apply Finset.sum_nonneg
  intro α hα
  rw [show (boolCoeff A α)^4 = (boolCoeff A α)^2 * (boolCoeff A α)^2 from by ring]
  rw [← Finset.sum_erase_add T _ hα]
  have hrest : 0 ≤ ∑ β ∈ T.erase α, (boolCoeff A α)^2 * (boolCoeff A β)^2 :=
    Finset.sum_nonneg (fun β _ => by positivity)
  linarith [hrest]

/-- The level-`≤ 1` index set (used as `T1` in `ℓ = ∑_{α∈T1} Â_α χ_α`). -/
private noncomputable def T1 (I : Type*) [Fintype I] [DecidableEq I] :
    Finset (Finset I) :=
  Finset.univ.filter (fun α : Finset (I) => α.card ≤ 1)

/-- Membership in `T1`: card `≤ 1`. -/
private theorem mem_T1 {I : Type*} [Fintype I] [DecidableEq I] (α : Finset (I)) :
    α ∈ T1 I ↔ α.card ≤ 1 := by
  simp [T1]

/-- The singleton-`γ` Fourier coefficient of `ℓ²`: `(ℓ²)^({i}) = 2·Â_∅·Â_{i}`. -/
theorem Dcoeff_singleton {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) (i : I) :
    fourierCoeff (fun x => (trunc (boolSign A) x) ^ 2) {i}
      = 2 * boolCoeff A ∅ * boolCoeff A {i} := by
  classical
  let : Nonempty I := ⟨i⟩
  rw [show (fun x => (trunc (boolSign A) x) ^ 2)
        = (fun x => (∑ α ∈ T1 I, fourierCoeff (boolSign A) α * chiB α x) ^ 2) from by
    funext x; rfl]
  rw [fourierCoeff_combo_sq]
  -- the solution set is {(∅,{i}), ({i},∅)}
  have hset : (T1 I ×ˢ T1 I).filter (fun p => p.1 ∆ p.2 = {i})
      = {((∅ : Finset (I)), ({i} : Finset (I))),
         (({i} : Finset (I)), (∅ : Finset (I)))} := by
    ext p
    obtain ⟨p1, p2⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, mem_T1, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨⟨ha, hb⟩, hsym⟩
      -- card p.1 ≤ 1, card p.2 ≤ 1, p.1 ∆ p.2 = {i}
      -- enumerate: p.1 = ∅ or {a}, p.2 = ∅ or {b}
      rw [Finset.card_le_one_iff_subset_singleton] at ha hb
      obtain ⟨a, hax⟩ := ha
      obtain ⟨b, hbx⟩ := hb
      -- p.1 ⊆ {a}, p.2 ⊆ {b}
      rcases Finset.subset_singleton_iff.mp hax with rfl | rfl <;>
        rcases Finset.subset_singleton_iff.mp hbx with rfl | rfl <;>
        simp_all
      · -- ∅, {b}: ∆ = {b} = {i} ⟹ b = i
        rw [show (∅ : Finset (I)) ∆ {b} = {b} from by simp] at hsym
        exact Finset.singleton_inj.mp hsym
      · -- {a}, ∅: ∆ = {a} = {i} ⟹ a = i
        rw [show ({a} : Finset (I)) ∆ ∅ = {a} from by simp] at hsym
        exact Finset.singleton_inj.mp hsym
      · -- {a}, {b}: ∆ = {a}∆{b} = {i}: impossible if a=b (∆=∅); if a≠b card 2
        by_cases hab : a = b
        · subst hab; simp at hsym; exact Finset.singleton_ne_empty i hsym.symm
        · exfalso
          have hcard : ({a} ∆ {b} : Finset (I)).card = 1 := by rw [hsym]; simp
          have hpair : ({a} ∆ {b} : Finset (I)) = {a, b} := by
            ext y
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, hab⟩
              · exact Or.inr ⟨rfl, fun h => hab h.symm⟩
          rw [hpair, Finset.card_pair hab] at hcard
          omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨⟨by simp, by simp⟩, ?_⟩; simp
      · refine ⟨⟨by simp, by simp⟩, ?_⟩; simp
  rw [hset]
  rw [Finset.sum_insert (by
    simp only [Finset.mem_singleton, Prod.ext_iff, not_and]
    intro h; exact absurd h (by simp))]
  rw [Finset.sum_singleton]
  show fourierCoeff (boolSign A) ∅ * fourierCoeff (boolSign A) {i}
      + fourierCoeff (boolSign A) {i} * fourierCoeff (boolSign A) ∅ = _
  rw [show fourierCoeff (boolSign A) ∅ = boolCoeff A ∅ from rfl,
      show fourierCoeff (boolSign A) {i} = boolCoeff A {i} from rfl]
  ring

/-- For a card-`1` set `γ`, `(ℓ²)^(γ) = 2·Â_∅·Â_γ`. -/
theorem Dcoeff_card_one {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) (γ : Finset (I))
    (hγ : γ.card = 1) :
    fourierCoeff (fun x => (trunc (boolSign A) x) ^ 2) γ = 2 * boolCoeff A ∅ * boolCoeff A γ := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hγ
  exact Dcoeff_singleton A i

/-- `D_∅ = 𝔼[ℓ²] = 1 − δ`. -/
theorem Dcoeff_empty {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    fourierCoeff (fun x => (trunc (boolSign A) x) ^ 2) ∅ = 1 - deltaHi A := by
  unfold fourierCoeff
  rw [show (fun x => (trunc (boolSign A) x) ^ 2 * chiB (∅ : Finset (I)) x)
      = (fun x => (trunc (boolSign A) x) ^ 2) from by funext x; rw [chiB_empty, mul_one]]
  exact expect_trunc_sq_eq A

/-- `Var[ℓ²] = ∑_{γ ≠ ∅} (ℓ²)^(γ)²`. -/
theorem varTruncSq_eq_sum {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    varTruncSq A = ∑ γ ∈ Finset.univ.filter (fun γ : Finset (I) => γ ≠ ∅),
      (fourierCoeff (fun x => (trunc (boolSign A) x) ^ 2) γ) ^ 2 := by
  classical
  set h := fun x => (trunc (boolSign A) x) ^ 2 with hh
  set μ := 1 - deltaHi A with hμ
  -- varTruncSq = 𝔼[(h - μ)²] = 𝔼[h²] - μ²
  have hμmean : expect h = μ := by rw [hh, hμ]; exact expect_trunc_sq_eq A
  have hexp : varTruncSq A = expect (fun x => (h x) ^ 2) - μ ^ 2 := by
    rw [show varTruncSq A = expect (fun x => (h x - μ) ^ 2) from rfl]
    rw [show (fun x => (h x - μ) ^ 2) = (fun x => (h x)^2 + ((-2)*μ) * h x + μ^2) from by
      funext x; ring]
    rw [show (fun x => (h x)^2 + ((-2)*μ) * h x + μ^2)
        = (fun x => ((fun y => (h y)^2 + ((-2)*μ) * h y) x) + (fun _ => μ^2) x) from rfl]
    rw [Boolean.Bonami.expect_add]
    rw [show (fun y => (h y)^2 + ((-2)*μ) * h y)
        = (fun y => (fun z => (h z)^2) y + (fun z => ((-2)*μ) * h z) y) from rfl]
    rw [Boolean.Bonami.expect_add, expect_const, expect_const_mul, hμmean]
    ring
  -- 𝔼[h²] = ∑_γ D_γ²  (Parseval on h)
  rw [hexp, ← parseval h]
  -- μ² = D_∅²
  have hμD : μ = fourierCoeff h ∅ := by rw [hh, hμ]; exact (Dcoeff_empty A).symm
  rw [hμD]
  -- ∑_γ D_γ² - D_∅² = ∑_{γ≠∅} D_γ²
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (I)))
        (fun γ => γ ≠ ∅) (fun γ => (fourierCoeff h γ) ^ 2)]
  have hnot : (Finset.univ.filter (fun γ : Finset (I) => ¬ γ ≠ ∅))
      = {(∅ : Finset (I))} := by
    ext γ; simp
  rw [hnot, Finset.sum_singleton]
  ring

/-- For distinct `i, j`, the card-`2` Fourier coefficient of `ℓ²`:
`(ℓ²)^({i,j}) = 2·Â_{i}·Â_{j}`. -/
theorem Dcoeff_pair {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) (i j : I) (hij : i ≠ j) :
    fourierCoeff (fun x => (trunc (boolSign A) x) ^ 2) {i, j}
      = 2 * boolCoeff A {i} * boolCoeff A {j} := by
  classical
  let : Nonempty I := ⟨i⟩
  rw [show (fun x => (trunc (boolSign A) x) ^ 2)
        = (fun x => (∑ α ∈ T1 I, fourierCoeff (boolSign A) α * chiB α x) ^ 2) from by
    funext x; rfl]
  rw [fourierCoeff_combo_sq]
  have hset : (T1 I ×ˢ T1 I).filter (fun p => p.1 ∆ p.2 = {i, j})
      = {(({i} : Finset (I)), ({j} : Finset (I))),
         (({j} : Finset (I)), ({i} : Finset (I)))} := by
    ext p
    obtain ⟨p1, p2⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, mem_T1, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨⟨ha, hb⟩, hsym⟩
      rw [Finset.card_le_one_iff_subset_singleton] at ha hb
      obtain ⟨a, hax⟩ := ha
      obtain ⟨b, hbx⟩ := hb
      rcases Finset.subset_singleton_iff.mp hax with rfl | rfl <;>
        rcases Finset.subset_singleton_iff.mp hbx with rfl | rfl
      · -- ∅, ∅: ∆ = ∅ ≠ {i,j}
        exfalso
        rw [show (∅ : Finset (I)) ∆ ∅ = ∅ from by simp] at hsym
        have : i ∈ ({i, j} : Finset (I)) := by simp
        rw [← hsym] at this; simp at this
      · -- ∅, {b}: ∆ = {b}, card 1 ≠ 2
        exfalso
        rw [show (∅ : Finset (I)) ∆ {b} = {b} from by simp] at hsym
        have : ({b} : Finset (I)).card = 2 := by rw [hsym, Finset.card_pair hij]
        simp at this
      · -- {a}, ∅: ∆ = {a}, card 1
        exfalso
        rw [show ({a} : Finset (I)) ∆ ∅ = {a} from by simp] at hsym
        have : ({a} : Finset (I)).card = 2 := by rw [hsym, Finset.card_pair hij]
        simp at this
      · -- {a}, {b}: ∆ = {a}∆{b} = {i,j}
        by_cases hab : a = b
        · exfalso; subst hab
          rw [show ({a} : Finset (I)) ∆ {a} = ∅ from by simp] at hsym
          have : i ∈ ({i, j} : Finset (I)) := by simp
          rw [← hsym] at this; simp at this
        · -- {a,b} = {i,j}: either (a=i,b=j) or (a=j,b=i)
          have hpair : ({a} ∆ {b} : Finset (I)) = {a, b} := by
            ext y
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, hab⟩
              · exact Or.inr ⟨rfl, fun h => hab h.symm⟩
          rw [hpair] at hsym
          -- {a,b} = {i,j} with a≠b, i≠j ⟹ (a=i∧b=j) ∨ (a=j∧b=i)
          have hai : a ∈ ({i, j} : Finset (I)) := by rw [← hsym]; simp
          have hbi : b ∈ ({i, j} : Finset (I)) := by rw [← hsym]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hai hbi
          rcases hai with rfl | rfl
          · rcases hbi with rfl | rfl
            · exact absurd rfl hab
            · exact Or.inl ⟨rfl, rfl⟩
          · rcases hbi with rfl | rfl
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hab
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨⟨by simp, by simp⟩, ?_⟩
        ext y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, hij⟩
          · exact Or.inr ⟨rfl, fun h => hij h.symm⟩
      · refine ⟨⟨by simp, by simp⟩, ?_⟩
        ext y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact Or.inr h
          · exact Or.inl h
        · rintro (rfl | rfl)
          · exact Or.inr ⟨rfl, fun h => hij h⟩
          · exact Or.inl ⟨rfl, fun h => hij h.symm⟩
  rw [hset]
  rw [Finset.sum_insert (by
    simp only [Finset.mem_singleton, Prod.ext_iff, not_and]
    intro h; exact absurd h (by simp [hij]))]
  rw [Finset.sum_singleton]
  show fourierCoeff (boolSign A) {i} * fourierCoeff (boolSign A) {j}
      + fourierCoeff (boolSign A) {j} * fourierCoeff (boolSign A) {i} = _
  rw [show fourierCoeff (boolSign A) {i} = boolCoeff A {i} from rfl,
      show fourierCoeff (boolSign A) {j} = boolCoeff A {j} from rfl]
  ring

/-- The card-`1` part of `∑_{γ≠∅} D_γ²` equals `4·A0·A1`. -/
theorem sum_card_one_Dcoeff_sq {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    (∑ γ ∈ Finset.univ.filter (fun γ : Finset (I) => γ.card = 1),
      (fourierCoeff (fun x => (trunc (boolSign A) x) ^ 2) γ) ^ 2)
      = 4 * A0 A * A1 A := by
  classical
  rw [show A1 A = ∑ γ ∈ Finset.univ.filter (fun γ : Finset (I) => γ.card = 1),
      (boolCoeff A γ) ^ 2 from rfl]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [Finset.mem_filter] at hγ
  rw [Dcoeff_card_one A γ hγ.2]
  unfold A0
  ring

/-- The card-`1` sets are exactly the singletons `{i}`. -/
theorem filter_card_one_eq_image {I : Type*} [Fintype I] [DecidableEq I] :
    Finset.univ.filter (fun γ : Finset (I) => γ.card = 1)
      = Finset.univ.image (fun i : I => {i}) := by
  classical
  ext γ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h; exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩; simp

/-- A sum over card-`1` sets re-indexes over elements via `i ↦ {i}`. -/
theorem sum_card_one_eq_sum_elem {I : Type*} [Fintype I] [DecidableEq I] (g : Finset (I) → ℝ) :
    (∑ γ ∈ Finset.univ.filter (fun γ : Finset (I) => γ.card = 1), g γ)
      = ∑ i : I, g {i} := by
  classical
  rw [filter_card_one_eq_image, Finset.sum_image]
  intro a _ b _ hab; exact Finset.singleton_inj.mp hab

/-- `A1` re-indexed over elements: `A1 = ∑_{i} Â_{i}²`. -/
theorem A1_eq_sum_elem {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    A1 A = ∑ i : I, (boolCoeff A {i}) ^ 2 :=
  sum_card_one_eq_sum_elem (fun γ => (boolCoeff A γ) ^ 2)

/-- `S4` re-indexed over elements: `S4 = ∑_{i} Â_{i}⁴`. -/
theorem S4_eq_sum_elem {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    S4 A = ∑ i : I, (boolCoeff A {i}) ^ 4 :=
  sum_card_one_eq_sum_elem (fun γ => (boolCoeff A γ) ^ 4)

/-- The card-`2` part of `∑_{γ≠∅} D_γ²` equals `2·(A1² − S4)`. -/
theorem sum_card_two_Dcoeff_sq {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    (∑ γ ∈ Finset.univ.filter (fun γ : Finset (I) => γ.card = 2),
      (fourierCoeff (fun x => (trunc (boolSign A) x) ^ 2) γ) ^ 2)
      = 2 * (A1 A ^ 2 - S4 A) := by
  classical
  set D := fun γ : Finset (I) =>
    (fourierCoeff (fun x => (trunc (boolSign A) x) ^ 2) γ) ^ 2 with hD
  set LHS := ∑ γ ∈ Finset.univ.filter (fun γ : Finset (I) => γ.card = 2), D γ
  -- the off-diagonal of univ; map ψ (i,j) = {i, j}
  set offD := (Finset.univ : Finset (I)).offDiag with hoffD
  set ψ : (I) × (I) → Finset (I) :=
    fun p => {p.1, p.2} with hψ
  -- ψ maps offDiag into card-2 sets
  have hmaps : ∀ p ∈ offD, ψ p ∈ Finset.univ.filter (fun γ : Finset (I) => γ.card = 2) := by
    intro p hp
    rw [hoffD, Finset.mem_offDiag] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hψ]
    exact Finset.card_pair hp.2.2
  -- (1) fiberwise: ∑_{offDiag} D(ψ p) = ∑_{|γ|=2} (fiber-sum) = ∑_{|γ|=2} 2·D γ
  have hfib : (∑ p ∈ offD, D (ψ p)) = 2 * LHS := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => D (ψ p))]
    rw [show (2 * LHS) = ∑ γ ∈ Finset.univ.filter (fun γ : Finset (I) => γ.card = 2),
        2 * D γ from by rw [Finset.mul_sum]]
    apply Finset.sum_congr rfl
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    -- the fiber {p ∈ offD : ψ p = γ} has exactly the 2 orientations of γ
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hγ
    have hfiber : offD.filter (fun p => ψ p = {i, j})
        = {(i, j), (j, i)} := by
      ext p; obtain ⟨p1, p2⟩ := p
      simp only [Finset.mem_filter, hoffD, Finset.mem_offDiag, Finset.mem_univ, true_and,
        hψ, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hne, hset⟩
        have hp1 : p1 ∈ ({i, j} : Finset (I)) := by rw [← hset]; simp
        have hp2 : p2 ∈ ({i, j} : Finset (I)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hne
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hij, rfl⟩
        · exact ⟨fun h => hij h.symm, by rw [Finset.pair_comm]⟩
    rw [hfiber]
    rw [Finset.sum_insert (by
      simp only [Finset.mem_singleton, Prod.ext_iff, not_and]
      intro h; exact absurd h hij)]
    rw [Finset.sum_singleton]
    -- D(ψ(i,j)) + D(ψ(j,i)) = 2·D{i,j}  since {j,i} = {i,j}
    rw [hψ]
    simp only
    rw [show ({j, i} : Finset (I)) = {i, j} from Finset.pair_comm j i]
    ring
  -- (2) direct: ∑_{offDiag} D(ψ p) = 4·(A1²−S4)
  have hdirect : (∑ p ∈ offD, D (ψ p)) = 4 * (A1 A ^ 2 - S4 A) := by
    -- D(ψ(i,j)) = (2 Â_i Â_j)² = 4 Â_i² Â_j²
    have hval : ∀ p ∈ offD, D (ψ p) = 4 * (boolCoeff A {p.1})^2 * (boolCoeff A {p.2})^2 := by
      intro p hp
      rw [hoffD, Finset.mem_offDiag] at hp
      rw [hD, hψ]
      simp only
      rw [Dcoeff_pair A p.1 p.2 hp.2.2]
      ring
    rw [Finset.sum_congr rfl hval]
    -- ∑_{offDiag} 4 Â_i² Â_j² = 4·((∑Â²)² − ∑Â⁴) = 4(A1²−S4)
    rw [show (∑ p ∈ offD, 4 * (boolCoeff A {p.1})^2 * (boolCoeff A {p.2})^2)
        = 4 * ∑ p ∈ offD, (boolCoeff A {p.1})^2 * (boolCoeff A {p.2})^2 from by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring]
    congr 1
    -- ∑_{offDiag} c_i c_j = (∑ c)² − ∑ c²
    rw [A1_eq_sum_elem, S4_eq_sum_elem]
    set c := fun i : I => (boolCoeff A {i}) ^ 2 with hc
    -- (∑c)² = ∑_{univ²} c_i c_j  ;  offDiag = univ² minus diag
    have hfull : (∑ i : I, c i) ^ 2
        = ∑ p ∈ (Finset.univ : Finset (I)) ×ˢ Finset.univ, c p.1 * c p.2 := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    have hdiag : (∑ i : I, c i * c i)
        = ∑ p ∈ (Finset.univ : Finset (I)).diag, c p.1 * c p.2 := by
      rw [Finset.sum_diag]
    -- diag ∪ offDiag = univ², disjoint
    have hunion : (Finset.univ : Finset (I)).diag ∪
        (Finset.univ : Finset (I)).offDiag
        = (Finset.univ : Finset (I)) ×ˢ Finset.univ := Finset.diag_union_offDiag _
    have hdisj : Disjoint (Finset.univ : Finset (I)).diag
        (Finset.univ : Finset (I)).offDiag := Finset.disjoint_diag_offDiag _
    have hsplit : (∑ p ∈ (Finset.univ : Finset (I)) ×ˢ Finset.univ, c p.1 * c p.2)
        = (∑ p ∈ (Finset.univ : Finset (I)).diag, c p.1 * c p.2)
          + ∑ p ∈ (Finset.univ : Finset (I)).offDiag, c p.1 * c p.2 := by
      rw [← hunion, Finset.sum_union hdisj]
    rw [hoffD]
    rw [show (∑ i : I, (boolCoeff A {i}) ^ 4)
        = ∑ i : I, c i * c i from by
      apply Finset.sum_congr rfl; intro i _; rw [hc]; ring]
    rw [hdiag] at *
    rw [hfull, hsplit]
    ring
  have : 2 * LHS = 4 * (A1 A ^ 2 - S4 A) := by rw [← hfib, hdirect]
  linarith [this]

/-- **The Fourier identity for the variance of `ℓ²`** (as in O'Donnell's proof of FKN):
`Var[ℓ²] = 4·A0·A1 + 2·(A1² − S4)`. -/
theorem var_trunc_sq_identity {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    varTruncSq A = 4 * A0 A * A1 A + 2 * (A1 A ^ 2 - S4 A) := by
  classical
  rw [varTruncSq_eq_sum A]
  set h := fun x => (trunc (boolSign A) x) ^ 2 with hh
  -- split {γ ≠ ∅} by card: card = 1, card = 2, card ≥ 3 (which vanish)
  -- first peel off card = 1
  rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun γ : Finset (I) => γ ≠ ∅))
        (fun γ => γ.card = 1) (fun γ => (fourierCoeff h γ) ^ 2)]
  have hf1 : (Finset.univ.filter (fun γ : Finset (I) => γ ≠ ∅)).filter
      (fun γ => γ.card = 1) = Finset.univ.filter (fun γ : Finset (I) => γ.card = 1) := by
    ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; refine ⟨?_, h⟩; intro he; rw [he] at h; simp at h
  rw [hf1, sum_card_one_Dcoeff_sq A]
  -- the rest: {γ≠∅, card ≠ 1} = card = 2 (since card ≥ 3 vanish)
  rw [show (4 * A0 A * A1 A + 2 * (A1 A ^ 2 - S4 A))
      = 4 * A0 A * A1 A + 2 * (A1 A ^ 2 - S4 A) from rfl]
  congr 1
  rw [← sum_card_two_Dcoeff_sq A]
  -- ∑_{γ≠∅, card≠1} D² = ∑_{card=2} D²  (card 0 excluded, card≥3 are 0)
  rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.univ.filter (fun γ : Finset (I) => γ ≠ ∅)).filter
          (fun γ => ¬ γ.card = 1))
        (fun γ => γ.card = 2) (fun γ => (fourierCoeff h γ) ^ 2)]
  have hf2 : ((Finset.univ.filter (fun γ : Finset (I) => γ ≠ ∅)).filter
      (fun γ => ¬ γ.card = 1)).filter (fun γ => γ.card = 2)
      = Finset.univ.filter (fun γ : Finset (I) => γ.card = 2) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩; exact h
    · intro h; refine ⟨⟨?_, by omega⟩, h⟩
      intro he; rw [he] at h; simp at h
  rw [hf2]
  -- the card ≥ 3 part vanishes
  have hzero : (∑ γ ∈ ((Finset.univ.filter (fun γ : Finset (I) => γ ≠ ∅)).filter
      (fun γ => ¬ γ.card = 1)).filter (fun γ => ¬ γ.card = 2),
      (fourierCoeff h γ) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    have hcard : 2 < γ.card := by
      obtain ⟨⟨hne, hn1⟩, hn2⟩ := hγ
      have hpos : 0 < γ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    rw [hh, trunc_sq_degLE_two (boolSign A) γ hcard]
    ring
  rw [hzero, add_zero]

/-- From `Var[ℓ²] = 4A0A1 + 2(A1²−S4) ≤ 6400δ` and both terms `≥ 0`:
`A0·A1 ≤ 1600δ`. -/
theorem A0_mul_A1_le {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) (hδ : deltaHi A ≤ 1 / 1600) :
    A0 A * A1 A ≤ 1600 * deltaHi A := by
  have hid := var_trunc_sq_identity A
  have hle := var_trunc_sq_le A hδ
  have hpos := A1_sq_sub_S4_nonneg A
  rw [hid] at hle
  linarith [hle, hpos]

/-- From `Var[ℓ²] = 4A0A1 + 2(A1²−S4) ≤ 6400δ` and `A0·A1 ≥ 0`:
`A1² − S4 ≤ 3200δ`. -/
theorem A1_sq_sub_S4_le {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) (hδ : deltaHi A ≤ 1 / 1600) :
    A1 A ^ 2 - S4 A ≤ 3200 * deltaHi A := by
  have hid := var_trunc_sq_identity A
  have hle := var_trunc_sq_le A hδ
  have hAA : 0 ≤ A0 A * A1 A := mul_nonneg (A0_nonneg A) (A1_nonneg A)
  rw [hid] at hle
  linarith [hle, hAA]

/-- If `A1 > 0` there is a singleton `{i}` with `S4 ≤ Â_{i}² · A1` (the maximal
level-`1` coefficient dominates the fourth-power sum). -/
theorem exists_max_singleton {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) (hA1 : 0 < A1 A) :
    ∃ i : I, S4 A ≤ (boolCoeff A {i}) ^ 2 * A1 A := by
  classical
  set T := Finset.univ.filter (fun α : Finset (I) => α.card = 1) with hT
  -- T is nonempty (else A1 = 0)
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : A1 A = 0 := by rw [show A1 A = ∑ α ∈ T, (boolCoeff A α)^2 from rfl, h, Finset.sum_empty]
    linarith [hA1, this]
  -- pick α* ∈ T maximizing Â_α²
  obtain ⟨αs, hαsT, hmax⟩ := T.exists_max_image (fun α => (boolCoeff A α) ^ 2) hTne
  -- αs has card 1, so αs = {i}
  have hcard : αs.card = 1 := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hαsT; exact hαsT
  rw [Finset.card_eq_one] at hcard
  obtain ⟨i, hi⟩ := hcard
  refine ⟨i, ?_⟩
  -- S4 = ∑_{α∈T} Â_α⁴ ≤ ∑_{α∈T} Â_αs² · Â_α² = Â_αs² · A1
  have hS4 : S4 A = ∑ α ∈ T, (boolCoeff A α) ^ 4 := rfl
  have hbound : (∑ α ∈ T, (boolCoeff A α) ^ 4) ≤ ∑ α ∈ T, (boolCoeff A αs) ^ 2 * (boolCoeff A α) ^ 2 := by
    apply Finset.sum_le_sum
    intro α hα
    have hm := hmax α hα
    have : (boolCoeff A α) ^ 4 = (boolCoeff A α) ^ 2 * (boolCoeff A α) ^ 2 := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  rw [hS4]
  rw [show (∑ α ∈ T, (boolCoeff A αs) ^ 2 * (boolCoeff A α) ^ 2)
      = (boolCoeff A αs) ^ 2 * ∑ α ∈ T, (boolCoeff A α) ^ 2 from by rw [Finset.mul_sum]] at hbound
  rw [hi] at hbound
  exact hbound

/-! ### The main theorem -/

/-- `deltaHi A` is the high-degree mass appearing in `FKN_FirstTwoLevels`. -/
theorem deltaHi_eq_contract {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) :
    deltaHi A
      = ∑ α ∈ Finset.univ.filter (fun α : Finset (I) => 1 < α.card),
          (boolCoeff A α) ^ 2 := rfl

/-- The case `A1 ≥ 1/2`: if `δ = deltaHi A < 1/9601`, some singleton has
`Â_{i}² ≥ 1 − 9601δ`. -/
theorem fkn_right_case {I : Type*} [Fintype I] [DecidableEq I]
    (A : (I → Bool) → Bool) (δ : ℝ)
    (hδdef : δ = deltaHi A) (hδ0 : 0 ≤ δ) (hδsmall : δ < 1 / 9601)
    (hA1 : 1 / 2 ≤ A1 A) :
    ∃ i : I, (boolCoeff A {i}) ^ 2 ≥ 1 - 9601 * δ := by
  have hδ1600 : deltaHi A ≤ 1 / 1600 := by rw [← hδdef]; linarith [hδsmall]
  have hA1pos : 0 < A1 A := by linarith [hA1]
  have hA0A1 : A0 A * A1 A ≤ 1600 * δ := by rw [hδdef]; exact A0_mul_A1_le A hδ1600
  have hS4 : A1 A ^ 2 - S4 A ≤ 3200 * δ := by rw [hδdef]; exact A1_sq_sub_S4_le A hδ1600
  have hps := parseval_split A
  obtain ⟨i, hi⟩ := exists_max_singleton A hA1pos
  refine ⟨i, ?_⟩
  -- A0 ≤ 3200δ  (from A0·A1 ≤ 1600δ and A1 ≥ 1/2)
  have hA0 : A0 A ≤ 3200 * δ := by nlinarith [hA0A1, hA1, A0_nonneg A]
  -- Â_{i}² ≥ A1 − 6400δ  (from S4 ≤ Â_{i}²·A1, S4 ≥ A1² − 3200δ, A1 ≥ 1/2)
  have hÂ : (boolCoeff A {i}) ^ 2 ≥ A1 A - 6400 * δ := by
    nlinarith [hi, hS4, hA1, hA1pos, hδ0, sq_nonneg (boolCoeff A {i})]
  -- A1 = 1 − δ − A0 ≥ 1 − 3201δ
  exact (by nlinarith [hÂ, hA0, hps])

/-- The case `A1 < 1/2`: if `δ = deltaHi A < 1/9601`, then `Â_∅² ≥ 1 − 9601δ`. -/
theorem fkn_left_case {I : Type*} [Fintype I] [DecidableEq I]
    (A : (I → Bool) → Bool) (δ : ℝ)
    (hδdef : δ = deltaHi A) (hδ0 : 0 ≤ δ) (hδsmall : δ < 1 / 9601)
    (hA1 : A1 A < 1 / 2) :
    (boolCoeff A ∅) ^ 2 ≥ 1 - 9601 * δ := by
  have hδ1600 : deltaHi A ≤ 1 / 1600 := by rw [← hδdef]; linarith [hδsmall]
  have hA0A1 : A0 A * A1 A ≤ 1600 * δ := by rw [hδdef]; exact A0_mul_A1_le A hδ1600
  have hps := parseval_split A
  -- A0 = 1 − δ − A1 > 1/4  (since A1 < 1/2, δ < 1/4)
  have hδ14 : δ < 1 / 4 := by linarith [hδsmall]
  have hA0gt : A0 A > 1 / 4 := by linarith [hps, hA1, hδ14]
  -- A1 ≤ 6400δ  (from A0·A1 ≤ 1600δ and A0 > 1/4)
  have hA1le : A1 A ≤ 6400 * δ := by nlinarith [hA0A1, hA0gt, A1_nonneg A, hδ0]
  -- A0 = 1 − δ − A1 ≥ 1 − 6401δ
  exact (by
    have : A0 A ≥ 1 - 6401 * δ := by linarith [hps, hA1le]
    rw [show A0 A = (boolCoeff A ∅) ^ 2 from rfl] at this
    linarith [this, hδ0])

/-- FKN with the error parameter equal to the high-degree Fourier mass `δ = deltaHi A`:
either `Â_∅² ≥ 1 − 9601δ` or `Â_{i}² ≥ 1 − 9601δ` for some `i`. -/
theorem fkn_firstTwoLevels_mass {I : Type*} [Fintype I] [DecidableEq I]
    (A : (I → Bool) → Bool) :
    (boolCoeff A ∅) ^ 2 ≥ 1 - 9601 * deltaHi A ∨
      ∃ i : I, (boolCoeff A {i}) ^ 2 ≥ 1 - 9601 * deltaHi A := by
  have hδ0 : 0 ≤ deltaHi A := deltaHi_nonneg A
  rcases le_or_gt (1 / 9601 : ℝ) (deltaHi A) with hbig | hsmall
  · left
    have hright : 1 - 9601 * deltaHi A ≤ 0 := by nlinarith [hbig]
    nlinarith [sq_nonneg (boolCoeff A ∅)]
  · rcases le_or_gt (1 / 2 : ℝ) (A1 A) with hA1big | hA1small
    · right
      exact fkn_right_case A (deltaHi A) rfl hδ0 hsmall hA1big
    · left
      exact fkn_left_case A (deltaHi A) rfl hδ0 hsmall hA1small

/-- The singleton coefficients of a Boolean function are close to a signed spike: there is
`t : I → ℝ` with entries in `{0, 1, -1}` such that `∑_i (Â_{i} − t_i)² ≤ 19202·deltaHi A`.
(The `t` built in the proof has at most one nonzero entry; the statement does not record
this.) This is the coefficient form of FKN used when an affine function is
compared to a Boolean function. -/
theorem fkn_singleton_coefficients_near_oneSpike {I : Type*} [Fintype I] [DecidableEq I]
    (A : (I → Bool) → Bool) :
    ∃ t : I → ℝ,
      (∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1) ∧
      (∑ i : I, (boolCoeff A {i} - t i) ^ 2) ≤ 19202 * deltaHi A := by
  classical
  have hparseval := parseval_split A
  have hδ0 := deltaHi_nonneg A
  rcases fkn_firstTwoLevels_mass A with hconstant | ⟨j, hj⟩
  · refine ⟨fun _ => 0, fun i => Or.inl rfl, ?_⟩
    rw [show (∑ i : I, (boolCoeff A {i} - 0) ^ 2) = A1 A by
      simp only [sub_zero, A1_eq_sum_elem]]
    have hconstant' : A0 A ≥ 1 - 9601 * deltaHi A := hconstant
    nlinarith [A1_nonneg A]
  · let s : ℝ := if 0 ≤ boolCoeff A {j} then 1 else -1
    refine ⟨fun i => if i = j then s else 0, ?_, ?_⟩
    · intro i
      by_cases hij : i = j
      · subst i
        simp only [ite_eq_left, s]
        split_ifs <;> simp
      · simp [hij]
    · have hjA1 : (boolCoeff A {j}) ^ 2 ≤ A1 A := by
        rw [A1_eq_sum_elem]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (boolCoeff A {i}))
          (Finset.mem_univ j)
      have hA1le : A1 A ≤ 1 := by
        nlinarith [A0_nonneg A]
      have hjunit : (boolCoeff A {j}) ^ 2 ≤ 1 := le_trans hjA1 hA1le
      have hs : (boolCoeff A {j} - s) ^ 2 ≤ 1 - (boolCoeff A {j}) ^ 2 := by
        unfold s
        split_ifs with hsign
        · nlinarith [sq_nonneg (boolCoeff A {j} - 1)]
        · have hneg : boolCoeff A {j} < 0 := lt_of_not_ge hsign
          nlinarith [sq_nonneg (boolCoeff A {j} + 1)]
      have hsum :
          (∑ i : I, (boolCoeff A {i} - (if i = j then s else 0)) ^ 2) =
            (boolCoeff A {j} - s) ^ 2 + (A1 A - (boolCoeff A {j}) ^ 2) := by
        rw [A1_eq_sum_elem]
        have herase :
            (∑ i ∈ Finset.univ.erase j,
              (boolCoeff A {i} - (if i = j then s else 0)) ^ 2) =
              ∑ i ∈ Finset.univ.erase j, (boolCoeff A {i}) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [hij]
        have hleft := Finset.sum_erase_add
          (Finset.univ : Finset I)
          (fun i => (boolCoeff A {i} - (if i = j then s else 0)) ^ 2)
          (Finset.mem_univ j)
        have hright := Finset.sum_erase_add
          (Finset.univ : Finset I) (fun i => (boolCoeff A {i}) ^ 2)
          (Finset.mem_univ j)
        simp only [ite_eq_left] at hleft
        rw [herase] at hleft
        nlinarith [hleft, hright]
      rw [hsum]
      nlinarith [A0_nonneg A, A1_nonneg A]

/-- Fourier coefficients commute with pointwise subtraction. -/
theorem fourierCoeff_sub {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → Bool) → ℝ) (alpha : Finset I) :
    fourierCoeff (fun x => f x - g x) alpha = fourierCoeff f alpha - fourierCoeff g alpha := by
  unfold fourierCoeff
  rw [show (fun x => (f x - g x) * chiB alpha x) =
      (fun x => f x * chiB alpha x + (-1) * (g x * chiB alpha x)) by
    funext x
    ring]
  rw [Boolean.Bonami.expect_add, expect_const_mul]
  ring

/-- An affine Walsh function with prescribed constant and singleton coefficients. -/
noncomputable def affineWalsh {I : Type*} [Fintype I] [DecidableEq I]
    (c0 : ℝ) (c : I → ℝ) : (I → Bool) → ℝ :=
  fun x => c0 + ∑ i : I, c i * chiB {i} x

/-- Fourier coefficients of an affine Walsh function. -/
theorem fourierCoeff_affineWalsh {I : Type*} [Fintype I] [DecidableEq I]
    (c0 : ℝ) (c : I → ℝ) (alpha : Finset I) :
    fourierCoeff (affineWalsh c0 c) alpha =
      c0 * (if alpha = ∅ then 1 else 0) +
        ∑ i : I, c i * (if ({i} : Finset I) = alpha then 1 else 0) := by
  classical
  unfold fourierCoeff affineWalsh
  rw [show (fun x => (c0 + ∑ i : I, c i * chiB {i} x) * chiB alpha x) =
      (fun x => c0 * chiB alpha x +
        ∑ i : I, c i * (chiB {i} x * chiB alpha x)) by
    funext x
    rw [add_mul, Finset.sum_mul]
    ring_nf]
  rw [Boolean.Bonami.expect_add, expect_const_mul, expect_chiB]
  have hsum :
      expect (fun x => ∑ i : I, c i * (chiB {i} x * chiB alpha x)) =
        ∑ i : I, expect (fun x => c i * (chiB {i} x * chiB alpha x)) := by
    simpa using
      expect_sum (I := I) (Finset.univ : Finset I)
        (fun i x => c i * (chiB {i} x * chiB alpha x))
  rw [hsum]
  apply congrArg (fun z => c0 * (if alpha = ∅ then 1 else 0) + z)
  apply Finset.sum_congr rfl
  intro i _
  rw [expect_const_mul, expect_chiB_mul_chiB]

/-- For an affine Walsh function `c0 + ∑ c_i χ_{i}`, the squared distance from the `±1`
encoding of `A` is `(Â_∅ − c0)² + ∑_i (Â_{i} − c_i)² + deltaHi A`. -/
theorem expect_boolSign_sub_affineWalsh_sq {I : Type*} [Fintype I] [DecidableEq I]
    (A : (I → Bool) → Bool) (c0 : ℝ) (c : I → ℝ) :
    expect (fun x => (boolSign A x - affineWalsh c0 c x) ^ 2) =
      (boolCoeff A ∅ - c0) ^ 2 +
        ∑ i : I, (boolCoeff A {i} - c i) ^ 2 + deltaHi A := by
  classical
  let e : (I → Bool) → ℝ := fun x => boolSign A x - affineWalsh c0 c x
  have hparseval := parseval e
  have htotal : (∑ alpha : Finset I, (fourierCoeff e alpha) ^ 2) =
      expect (fun x => (e x) ^ 2) := hparseval
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset I)) (fun alpha => alpha.card ≤ 1)
    (fun alpha => (fourierCoeff e alpha) ^ 2)] at htotal
  have hhigh : (Finset.univ.filter (fun alpha : Finset I => ¬ alpha.card ≤ 1)) =
      Finset.univ.filter (fun alpha : Finset I => 1 < alpha.card) := by
    apply Finset.filter_congr
    intro alpha _
    omega
  rw [hhigh] at htotal
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun alpha : Finset I => alpha.card ≤ 1))
    (fun alpha => alpha.card = 0) (fun alpha => (fourierCoeff e alpha) ^ 2)] at htotal
  have hzero :
      (Finset.univ.filter (fun alpha : Finset I => alpha.card ≤ 1)).filter
        (fun alpha => alpha.card = 0) = {(∅ : Finset I)} := by
    ext alpha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      subst alpha
      simp
  have hone :
      (Finset.univ.filter (fun alpha : Finset I => alpha.card ≤ 1)).filter
        (fun alpha => ¬ alpha.card = 0) =
          Finset.univ.filter (fun alpha : Finset I => alpha.card = 1) := by
    ext alpha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hzero, hone, Finset.sum_singleton] at htotal
  rw [sum_card_one_eq_sum_elem] at htotal
  have hempty : fourierCoeff (affineWalsh c0 c) ∅ = c0 := by
    rw [fourierCoeff_affineWalsh]
    simp
  have hsingle (i : I) : fourierCoeff (affineWalsh c0 c) {i} = c i := by
    rw [fourierCoeff_affineWalsh]
    simp
  have hhighCoeff (alpha : Finset I) (halpha : alpha ∈
      Finset.univ.filter (fun alpha : Finset I => 1 < alpha.card)) :
      fourierCoeff (affineWalsh c0 c) alpha = 0 := by
    rw [fourierCoeff_affineWalsh]
    have hcard : 1 < alpha.card := (Finset.mem_filter.mp halpha).2
    have hne0 : alpha ≠ ∅ := by
      intro h
      rw [h] at hcard
      simp at hcard
    rw [ite_eq_right hne0, mul_zero]
    rw [zero_add]
    apply Finset.sum_eq_zero
    intro i _
    have hne : ({i} : Finset I) ≠ alpha := by
      intro h
      rw [← h] at hcard
      simp at hcard
    rw [ite_eq_right hne, mul_zero]
  have heempty : fourierCoeff e ∅ = boolCoeff A ∅ - c0 := by
    rw [fourierCoeff_sub, hempty]
    rfl
  have hesingle (i : I) : fourierCoeff e {i} = boolCoeff A {i} - c i := by
    rw [fourierCoeff_sub, hsingle]
    rfl
  have hehigh :
      (∑ alpha ∈ Finset.univ.filter (fun alpha : Finset I => 1 < alpha.card),
        (fourierCoeff e alpha) ^ 2) = deltaHi A := by
    unfold deltaHi
    apply Finset.sum_congr rfl
    intro alpha halpha
    rw [fourierCoeff_sub, hhighCoeff alpha halpha, sub_zero]
    rfl
  rw [heempty] at htotal
  simp_rw [hesingle] at htotal
  rw [hehigh] at htotal
  exact htotal.symm

/-- **The Friedgut–Kalai–Naor theorem on an arbitrary finite Boolean cube.** There is a
constant `C' > 0` (the proof takes `C' = 9601`) such that for every finite cube and every `A`,
if the Fourier mass of `A` above degree `1` is less than `ρ > 0`, then `Â_∅² ≥ 1 − C'ρ` or
`Â_{i}² ≥ 1 − C'ρ` for some coordinate `i`. -/
theorem fkn_firstTwoLevels_generic :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (A : (I → Bool) → Bool) (ρ : ℝ),
        0 < ρ →
        (∑ α ∈ Finset.univ.filter (fun α : Finset I => 1 < α.card),
          (boolCoeff A α) ^ 2) < ρ →
        (boolCoeff A ∅) ^ 2 ≥ 1 - C' * ρ ∨
          ∃ i : I, (boolCoeff A {i}) ^ 2 ≥ 1 - C' * ρ := by
  refine ⟨9601, by norm_num, ?_⟩
  intro I _ _ A ρ hρpos hW
  -- δ = high-degree mass < ρ
  set δ := deltaHi A with hδdef
  have hδeq : δ = ∑ α ∈ Finset.univ.filter (fun α : Finset I => 1 < α.card),
      (boolCoeff A α) ^ 2 := deltaHi_eq_contract A
  have hδρ : δ < ρ := by rw [hδeq]; exact hW
  have hδ0 : 0 ≤ δ := deltaHi_nonneg A
  -- case on ρ ≥ 1/9601
  rcases le_or_gt (1 / 9601 : ℝ) ρ with hρbig | hρsmall
  · -- `1 − C'ρ ≤ 0 ≤ A0`, so the first disjunct holds.
    left
    have : 1 - 9601 * ρ ≤ 0 := by nlinarith [hρbig]
    have h0 : (0 : ℝ) ≤ (boolCoeff A ∅) ^ 2 := sq_nonneg _
    linarith [this, h0]
  · -- ρ < 1/9601: the dichotomy
    have hδsmall : δ < 1 / 9601 := lt_trans hδρ hρsmall
    rcases le_or_gt (1 / 2 : ℝ) (A1 A) with hA1big | hA1small
    · right
      obtain ⟨i, hi⟩ := fkn_right_case A δ hδdef hδ0 hδsmall hA1big
      exact ⟨i, by linarith [hi, hδρ]⟩
    · left
      have hi := fkn_left_case A δ hδdef hδ0 hδsmall hA1small
      linarith [hi, hδρ]

/-- **The Friedgut–Kalai–Naor theorem** (`FKN_FirstTwoLevels`, used by the Appendix-B inner
tester), obtained by specializing the generic finite-cube theorem to the long-code coordinate
type. -/
theorem fkn_FirstTwoLevels : FKN_FirstTwoLevels := by
  obtain ⟨C', hC', hgeneric⟩ := fkn_firstTwoLevels_generic
  refine ⟨C', hC', ?_⟩
  intro s A ρ hρpos hW
  have hW' :
      (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card),
        (boolCoeff A α) ^ 2) < ρ := by
    change (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card),
      (fourierCoeff (fun x => signOf (A x)) α) ^ 2) < ρ
    change (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card),
      (fourierCoeff (fun x => signOf (A x)) α) ^ 2) < ρ at hW
    exact hW
  change (boolCoeff A ∅) ^ 2 ≥ 1 - C' * ρ ∨
    ∃ i : Fin s → Bool, (boolCoeff A {i}) ^ 2 ≥ 1 - C' * ρ
  exact hgeneric A ρ hρpos hW'

end LongCode
end
end PCP.Dinur
