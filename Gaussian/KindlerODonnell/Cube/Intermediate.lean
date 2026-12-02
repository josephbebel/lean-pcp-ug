import Gaussian.KindlerODonnell.Cube.QFunction
import Mathlib.Analysis.Convex.Mul
import Boolean.Hypercontractivity.ConcaveJensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Kindler–O'Donnell §3.4–3.5: the intermediate theorem (Theorems 3.10, 1.4, Corollary 3.12)

This file proves the intermediate theorem of §3.4–3.5 of G. Kindler and R. O'Donnell, *Gaussian
noise sensitivity and Fourier tails*: a lower bound on the noise sensitivity of a Boolean function
in terms of its level-one Fourier weight, and its consequences Theorem 1.4 and Corollary 3.12.

## Main results

* Theorem 3.10: `NS_ge_Q` : `NS_f(δ) ≥ ½ 𝒬(W^1[f] δ) - ½ 𝒬(√(δ ω[f]))`, `δ ∈ [0, ½]`.
* Auxiliary first-moment bound of the proof (via the exact second moment):
  `subsetExpect_abs_dev_le` (`𝔼_R |∑ a_i (R_i - δ)| ≤ √(δ ∑ a_i²)` for a `δ`-random `R`).
* Theorem 1.4, with explicit universal constants quantified first: `NS_ge_sqrt`.
* Corollary 3.12: `NS_ge_restricted`.

`Gaussian/KindlerODonnell/ERRATA.md` (proof of Theorem 3.10): the paper applies Lemma 3.9 with a
`2δ`-random subset `R` (correctly getting `𝔼_R Vr_R[f] = 2 NS_f(δ)`) but then "isolates the mean
`W^1[f]·δ`"; the mean of `∑ f̂(i)² R_i` is `2δ W^1[f]` and the variance proxy is `2δ ω[f]`.  The
stated inequality is still true: use a `δ`-random subset instead, giving
`2 NS_f(δ/2) ≥ 𝒬(δ W^1) - 𝒬(√(δ ω))`, and `NS_f(δ) ≥ NS_f(δ/2)` (`NS_monotoneOn`).  (The argument
with a `2δ`-random subset proves the variant with `2δ` in both places, which neither implies nor
is implied by the stated form.)

Theorem 1.4 (paper: "`∑ f̂(i)² ≥ Ω(1)` and `|f̂(i)| ≪ √δ/ln(1/δ)` ⇒ `NS_f(δ) ≥ Ω(√(δ/ln(1/δ)))`")
is formalised with the `Ω(1)` level-1 mass as an explicit parameter `w`, constants first:
`∃ c > 0, ∃ η > 0, ∀ n f δ w, … w ≤ W^1[f] → (∀ i, |f̂(i)| ≤ η w² √δ / ln(1/δ)) →
 c w √(δ/ln(1/δ)) ≤ NS_f(δ)`.  It follows from Theorem 3.10 with `𝒬(δW^1) ≥ w 𝒬(δ)`,
`ω ≤ max_i f̂(i)² · W^1`, `log₂(8/δ) ≤ 16 ln(1/δ)` for `δ ≤ ½`, and `𝒬(x) ≤ ¼ √x` on `[0,1]`.
The proof takes `η = 1/64`, `c = 1/64`: main term `½ w 𝒬(δ) ≥ (w/32) √(δ/ln(1/δ))`
(`Q_ge_sqrt_div_log`), error term `½ 𝒬(√(δω)) ≤ (w/64) √(δ/ln(1/δ))`
(`sqrt_sqrt_delta_omega_le`).

## Implementation notes

The proof of Theorem 3.10 applies Fact 3.8 (`Q_add_ge_sub`) and Lemma 3.9 (`Q_le_Vr`) pointwise in
`R`, then Jensen for the concave `𝒬` (`Q_concaveOn`) over the finite weights `subsetWeight`, and
the first-moment bound `subsetExpect_abs_dev_le`.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}


/-! ### Random-subset weights -/

lemma subsetWeight_eq_prod_ite (δ : ℝ) (R : Finset (Fin n)) :
    subsetWeight δ R = ∏ i, (if i ∈ R then δ else 1 - δ) := by
  rw [← Finset.prod_mul_prod_compl R]
  rw [Finset.prod_congr rfl (fun i (hi : i ∈ R) => ite_eq_left hi),
    Finset.prod_congr rfl (fun i (hi : i ∈ Rᶜ) => ite_eq_right (Finset.mem_compl.mp hi))]
  simp [subsetWeight, Finset.prod_const, Finset.card_compl]

/-- Expectation of a product of coordinatewise functions over a `δ`-random subset. -/
lemma sum_subsetWeight_mul_prod_bool (δ : ℝ) (h : Fin n → Bool → ℝ) :
    ∑ R : Finset (Fin n), subsetWeight δ R * ∏ i, h i (decide (i ∈ R)) =
      ∏ i, (δ * h i true + (1 - δ) * h i false) := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [subsetWeight_eq_prod_ite, ← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl R]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]

lemma subsetWeight_nonneg_Icc (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (R : Finset (Fin n)) :
    0 ≤ subsetWeight δ R := by
  unfold subsetWeight
  have := hδ.1; have : 0 ≤ 1 - δ := by linarith [hδ.2]
  positivity

lemma sum_subsetWeight_eq_one (δ : ℝ) : ∑ R : Finset (Fin n), subsetWeight δ R = 1 := by
  have := sum_subsetWeight_mul_prod_bool (n := n) δ (fun _ _ => 1)
  simpa using this

lemma subsetExpect_const (δ c : ℝ) : subsetExpect (n := n) δ (fun _ => c) = c := by
  simp [subsetExpect, ← Finset.sum_mul, sum_subsetWeight_eq_one]

lemma subsetExpect_mono (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) {F G : Finset (Fin n) → ℝ}
    (h : ∀ R, F R ≤ G R) : subsetExpect δ F ≤ subsetExpect δ G :=
  Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (h R) (subsetWeight_nonneg_Icc δ hδ R)

lemma subsetExpect_sub (δ : ℝ) (F G : Finset (Fin n) → ℝ) :
    subsetExpect δ (fun R => F R - G R) = subsetExpect δ F - subsetExpect δ G := by
  simp [subsetExpect, mul_sub, Finset.sum_sub_distrib]

/-- Second moment of the centred subset indicators. -/
lemma subsetExpect_dev_mul (δ : ℝ) (i j : Fin n) :
    subsetExpect δ (fun R => ((if i ∈ R then 1 else 0) - δ) * ((if j ∈ R then 1 else 0) - δ)) =
      if i = j then δ * (1 - δ) else 0 := by
  unfold subsetExpect
  set d : Bool → ℝ := fun b => (if b then 1 else 0) - δ with hd
  have key := sum_subsetWeight_mul_prod_bool (n := n) δ
    (fun k b => (if k = i then d b else 1) * (if k = j then d b else 1))
  have hL : ∀ R : Finset (Fin n),
      ∏ k, (if k = i then d (decide (k ∈ R)) else 1) * (if k = j then d (decide (k ∈ R)) else 1) =
        ((if i ∈ R then 1 else 0) - δ) * ((if j ∈ R then 1 else 0) - δ) := by
    intro R
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp [hd]
  simp only [hL] at key
  rw [key]
  by_cases hij : i = j
  · subst hij
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp [hd]; ring
  · rw [ite_eq_right hij]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hij, hd]; ring

/-- Exact second moment: `𝔼(∑_i a_i (1_{i∈R} - δ))² = δ(1-δ) ∑ a_i²`. -/
lemma subsetExpect_sq_dev (a : Fin n → ℝ) (δ : ℝ) :
    subsetExpect δ (fun R => (∑ i, a i * ((if i ∈ R then 1 else 0) - δ)) ^ 2) =
      δ * (1 - δ) * ∑ i, a i ^ 2 := by
  have hexp : ∀ R : Finset (Fin n), (∑ i, a i * ((if i ∈ R then 1 else 0) - δ)) ^ 2 =
      ∑ i, ∑ j, a i * a j *
        (((if i ∈ R then 1 else 0) - δ) * ((if j ∈ R then 1 else 0) - δ)) := by
    intro R
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hlin : subsetExpect δ (fun R => (∑ i, a i * ((if i ∈ R then 1 else 0) - δ)) ^ 2) =
      ∑ i, ∑ j, a i * a j * subsetExpect δ
        (fun R => ((if i ∈ R then 1 else 0) - δ) * ((if j ∈ R then 1 else 0) - δ)) := by
    simp only [subsetExpect, hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun R _ => by ring
  rw [hlin]
  simp only [subsetExpect_dev_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- First-moment bound from the proof of Theorem 3.10: for a `δ`-random subset `R`,
`𝔼|∑_i a_i (1_{i∈R} - δ)| ≤ √(δ ∑_i a_i²)`, `δ ∈ [0, 1]` (Jensen for `t ↦ t²` and
`subsetExpect_sq_dev`). -/
theorem subsetExpect_abs_dev_le (a : Fin n → ℝ) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    subsetExpect δ (fun R => |∑ i, a i * ((if i ∈ R then 1 else 0) - δ)|) ≤
      Real.sqrt (δ * ∑ i, a i ^ 2) := by
  set X : Finset (Fin n) → ℝ := fun R => ∑ i, a i * ((if i ∈ R then 1 else 0) - δ) with hX
  have h2 : subsetExpect δ (fun R => X R ^ 2) = δ * (1 - δ) * ∑ i, a i ^ 2 :=
    subsetExpect_sq_dev a δ
  have hJ : subsetExpect δ (fun R => |X R|) ^ 2 ≤ subsetExpect δ (fun R => X R ^ 2) := by
    have := (convexOn_pow 2).map_sum_le (t := Finset.univ) (w := fun R => subsetWeight δ R)
      (p := fun R => |X R|) (fun R _ => subsetWeight_nonneg_Icc δ hδ R) (sum_subsetWeight_eq_one δ)
      (fun R _ => Set.mem_Ici.mpr (abs_nonneg _))
    simpa [subsetExpect, smul_eq_mul, sq_abs] using this
  have hsq : subsetExpect δ (fun R => |X R|) ^ 2 ≤ δ * ∑ i, a i ^ 2 := by
    refine hJ.trans (h2.le.trans ?_)
    have : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have := mul_nonneg (sq_nonneg δ) this
    nlinarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-! ### Level-one bookkeeping -/

lemma W1_eq_sum (f : PM n → ℝ) : W1 f = ∑ i, Boolean.Cube.fhat f {i} ^ 2 := by
  unfold W1 W
  have h : univ.filter (fun S : Finset (Fin n) => S.card = 1) =
      (univ : Finset (Fin n)).map ⟨fun i => {i}, Finset.singleton_injective⟩ := by
    ext S; simp [Finset.card_eq_one, eq_comm]
  rw [h, Finset.sum_map]
  rfl

lemma ip_self_of_isBooleanValued (f : PM n → ℝ) (hf : IsBooleanValued f) : Boolean.Cube.ip f f = 1 := by
  have h1 : ∀ x, f x * f x = 1 := fun x => by rcases hf x with h | h <;> simp [h]
  simp only [Boolean.Cube.ip, h1, Boolean.Cube.avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : (0 : ℝ) < Fintype.card (PM n) := by exact_mod_cast Fintype.card_pos
  field_simp

lemma W_level_nonneg (j : ℕ) (f : PM n → ℝ) : 0 ≤ W j f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma W1_le_one (f : PM n → ℝ) (hf : IsBooleanValued f) : W1 f ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [W1_eq_sum]; simp
  rw [← ip_self_of_isBooleanValued f hf, ← sum_W_eq]
  exact Finset.single_le_sum (f := fun j => W j f) (fun j _ => W_level_nonneg j f)
    (Finset.mem_range.mpr (by omega))

lemma W1_nonneg (f : PM n → ℝ) : 0 ≤ W1 f := W_level_nonneg 1 f

lemma sum_fhat_sq_le_W1 (f : PM n → ℝ) (R : Finset (Fin n)) :
    ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 ≤ W1 f := by
  rw [W1_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
    fun _ _ _ => sq_nonneg _

lemma fhat_sq_le_one (f : PM n → ℝ) (hf : IsBooleanValued f) (i : Fin n) :
    Boolean.Cube.fhat f {i} ^ 2 ≤ 1 := by
  have := sum_fhat_sq_le_W1 f {i}
  simp only [Finset.sum_singleton] at this
  exact this.trans (W1_le_one f hf)

lemma omega_fhat_nonneg (f : PM n → ℝ) : 0 ≤ omega f :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma omega_le_W1 (f : PM n → ℝ) (hf : IsBooleanValued f) : omega f ≤ W1 f := by
  rw [W1_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := fhat_sq_le_one f hf i
  have h0 := sq_nonneg (Boolean.Cube.fhat f {i})
  nlinarith

lemma omega_le_one (f : PM n → ℝ) (hf : IsBooleanValued f) : omega f ≤ 1 :=
  (omega_le_W1 f hf).trans (W1_le_one f hf)

/-- The centred level-one mass of `R` written as a sum of centred indicators. -/
lemma sum_dev_eq (a : Fin n → ℝ) (δ : ℝ) (R : Finset (Fin n)) :
    ∑ i, a i * ((if i ∈ R then 1 else 0) - δ) = ∑ i ∈ R, a i - δ * ∑ i, a i := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Theorem 3.10.** For Boolean-valued `f` and `δ ∈ [0, ½]`,
`NS_f(δ) ≥ ½ 𝒬(W^1[f] · δ) - ½ 𝒬(√(δ · ω[f]))`. -/
theorem NS_ge_Q (f : PM n → ℝ) (hf : IsBooleanValued f) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (1 / 2) * Q (W1 f * δ) - (1 / 2) * Q (Real.sqrt (δ * omega f)) ≤ NS δ f := by
  have hδ1 : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, by linarith [hδ.2]⟩
  set a : Fin n → ℝ := fun i => Boolean.Cube.fhat f {i} ^ 2 with ha
  set t : Finset (Fin n) → ℝ := fun R => ∑ i, a i * ((if i ∈ R then 1 else 0) - δ) with htdef
  have hW1 : W1 f = ∑ i, a i := W1_eq_sum f
  have hW0 := W1_nonneg f
  have hW1le := W1_le_one f hf
  have ht : ∀ R, t R = ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 - δ * W1 f := fun R => by
    rw [hW1]; exact sum_dev_eq a δ R
  have hsR : ∀ R : Finset (Fin n), 0 ≤ ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 ∧
      ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 ≤ 1 := fun R =>
    ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, (sum_fhat_sq_le_W1 f R).trans hW1le⟩
  have hδW : 0 ≤ δ * W1 f ∧ δ * W1 f ≤ 1 :=
    ⟨mul_nonneg hδ.1 hW0, by nlinarith [hδ1.2, hδ.1]⟩
  have htabs : ∀ R, |t R| ∈ Set.Icc (0 : ℝ) 1 := fun R => by
    refine ⟨abs_nonneg _, ?_⟩
    rw [ht R, abs_le]
    constructor <;> linarith [hsR R, hδW]
  -- pointwise: Fact 3.8 and Lemma 3.9
  have hpt : ∀ R, Q (δ * W1 f) - Q |t R| ≤ Vr R f := fun R => by
    have h38 := Q_add_ge_sub (δ * W1 f) (t R) hδW.1 (by rw [ht R]; linarith [hsR R])
      hδW.2 (by rw [ht R]; linarith [hsR R])
    have h39 := Q_le_Vr f hf R
    rw [ht R, add_sub_cancel] at h38
    rw [ht R]
    linarith
  have hE1 : Q (δ * W1 f) - subsetExpect δ (fun R => Q |t R|) ≤ subsetExpect δ (fun R => Vr R f) := by
    rw [← subsetExpect_const (n := n) δ (Q (δ * W1 f)), ← subsetExpect_sub]
    exact subsetExpect_mono δ hδ1 hpt
  -- Jensen for the concave `𝒬`
  have hJ : subsetExpect δ (fun R => Q |t R|) ≤ Q (subsetExpect δ (fun R => |t R|)) := by
    have := Q_concaveOn.le_map_sum (t := Finset.univ) (w := fun R => subsetWeight δ R)
      (p := fun R => |t R|) (fun R _ => subsetWeight_nonneg_Icc δ hδ1 R) (sum_subsetWeight_eq_one δ)
      (fun R _ => htabs R)
    simpa [subsetExpect, smul_eq_mul] using this
  -- the first absolute moment
  have hom : ∑ i, a i ^ 2 = omega f := by
    simp only [ha, omega]; exact Finset.sum_congr rfl fun i _ => by ring
  have hdev : subsetExpect δ (fun R => |t R|) ≤ Real.sqrt (δ * omega f) := by
    rw [← hom]; exact subsetExpect_abs_dev_le a δ hδ1
  have hsq1 : Real.sqrt (δ * omega f) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
    have := omega_le_one f hf; have := omega_fhat_nonneg f
    nlinarith [hδ1.2, hδ.1]
  have hEt0 : 0 ≤ subsetExpect δ (fun R => |t R|) :=
    Finset.sum_nonneg fun R _ => mul_nonneg (subsetWeight_nonneg_Icc δ hδ1 R) (abs_nonneg _)
  have hmono : Q (subsetExpect δ (fun R => |t R|)) ≤ Q (Real.sqrt (δ * omega f)) :=
    Q_monotoneOn ⟨hEt0, hdev.trans hsq1.2⟩ hsq1 hdev
  -- `𝔼_R Vr_R[f] = 2 NS_f(δ/2) ≤ 2 NS_f(δ)` (`Gaussian/KindlerODonnell/ERRATA.md`: `δ`-random subset)
  have hVr : subsetExpect δ (fun R => Vr R f) ≤ 2 * NS δ f := by
    rw [subsetExpect_Vr f δ]
    have := NS_monotoneOn f (show δ / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) from
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩) hδ (by linarith [hδ.1])
    simp only at this
    linarith
  rw [mul_comm (W1 f) δ]
  linarith

/-! ### Constant chase for Theorem 1.4 -/

lemma log_two_le_log_inv (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log 2 ≤ Real.log (1 / δ) := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hδ0]; linarith

lemma quarter_lt_log_two : 1 / 4 < Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at this; linarith

/-- `𝒬(δ) ≥ (1/16) √(δ / ln(1/δ))` for `δ ∈ (0, ½]`. -/
lemma Q_ge_sqrt_div_log (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.sqrt (δ / Real.log (1 / δ)) / 16 ≤ Q δ := by
  set L := Real.log (1 / δ) with hLdef
  have hL2 := log_two_le_log_inv δ hδ0 hδ
  have hl2 := quarter_lt_log_two
  have hLpos : 0 < L := by linarith
  have hlog8 : Real.log (8 / δ) = 3 * Real.log 2 + L := by
    rw [show (8 : ℝ) / δ = 2 ^ 3 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast; ring
  have hlogb : Real.logb 2 (8 / δ) = 3 + L / Real.log 2 := by
    rw [Real.logb, hlog8]; field_simp
  have hLl : L / Real.log 2 ≤ 4 * L := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hpos : 0 < Real.logb 2 (8 / δ) := by rw [hlogb]; positivity
  have hle : Real.logb 2 (8 / δ) ≤ 16 * L := by rw [hlogb]; nlinarith
  have hdiv : δ / (16 * L) ≤ δ / Real.logb 2 (8 / δ) :=
    div_le_div_of_nonneg_left hδ0.le hpos hle
  have hsq : Real.sqrt (δ / (16 * L)) = Real.sqrt (δ / L) / 4 := by
    rw [show δ / (16 * L) = (δ / L) * (1 / 4) ^ 2 by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  unfold Q
  have := Real.sqrt_le_sqrt hdiv
  rw [hsq] at this
  linarith

/-- Error term of Theorem 1.4: with `|f̂(i)| ≤ (1/64) w² √δ / ln(1/δ)`,
`√(√(δ ω[f])) ≤ (w/8) √(δ / ln(1/δ))`. -/
lemma sqrt_sqrt_delta_omega_le (f : PM n → ℝ) (hf : IsBooleanValued f) (δ w : ℝ) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (hw : 0 < w)
    (hcoef : ∀ i : Fin n, |Boolean.Cube.fhat f {i}| ≤ 1 / 64 * w ^ 2 * Real.sqrt δ / Real.log (1 / δ)) :
    Real.sqrt (Real.sqrt (δ * omega f)) ≤ w / 8 * Real.sqrt (δ / Real.log (1 / δ)) := by
  set L := Real.log (1 / δ) with hLdef
  have hLpos : 0 < L := by linarith [log_two_le_log_inv δ hδ0 hδ, quarter_lt_log_two]
  set M := 1 / 64 * w ^ 2 * Real.sqrt δ / L with hM
  have hM0 : 0 ≤ M := by positivity
  have hfM : ∀ i, Boolean.Cube.fhat f {i} ^ 2 ≤ M ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoef i) 2
  have hom : omega f ≤ M ^ 2 := by
    calc omega f = ∑ i, Boolean.Cube.fhat f {i} ^ 2 * Boolean.Cube.fhat f {i} ^ 2 := by
          unfold omega; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, M ^ 2 * Boolean.Cube.fhat f {i} ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hfM i) (sq_nonneg _)
      _ = M ^ 2 * W1 f := by rw [W1_eq_sum, Finset.mul_sum]
      _ ≤ M ^ 2 := by
          have := W1_le_one f hf; have := sq_nonneg M; nlinarith
  set B := w ^ 2 * δ / (64 * L) with hB
  have hB0 : 0 ≤ B := by positivity
  have hδM : δ * M ^ 2 = B ^ 2 := by
    rw [hM, hB, div_pow, mul_pow, mul_pow, Real.sq_sqrt hδ0.le]
    field_simp
  have h1 : Real.sqrt (δ * omega f) ≤ B := by
    rw [← Real.sqrt_sq hB0, ← hδM]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hom hδ0.le)
  have hS : B = (w / 8 * Real.sqrt (δ / L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hB]; field_simp; ring
  have h2 := Real.sqrt_le_sqrt h1
  rw [hS, Real.sqrt_sq (by positivity)] at h2
  exact h2

/-- **Theorem 1.4** (explicit form, constants first). There are `c, η > 0` such that for every
Boolean-valued `f`, `δ ∈ (0, ½]` and `w > 0` with `w ≤ W^1[f]` and
`|f̂(i)| ≤ η w² √δ / ln(1/δ)` for all `i`, `NS_f(δ) ≥ c w √(δ / ln(1/δ))`. Here `w` is the
paper's `Ω(1)` lower bound on `∑ f̂(i)²`. -/
theorem NS_ge_sqrt :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (f : PM n → ℝ) (δ w : ℝ), IsBooleanValued f → 0 < δ → δ ≤ 1 / 2 → 0 < w →
        w ≤ W1 f →
        (∀ i : Fin n, |Boolean.Cube.fhat f {i}| ≤ η * w ^ 2 * Real.sqrt δ / Real.log (1 / δ)) →
        c * w * Real.sqrt (δ / Real.log (1 / δ)) ≤ NS δ f := by
  refine ⟨1 / 64, by norm_num, 1 / 64, by norm_num, ?_⟩
  intro n f δ w hf hδ0 hδ hw hwW hcoef
  have hδI : δ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hδ0.le, hδ⟩
  have h310 := NS_ge_Q f hf δ hδI
  have hW1le := W1_le_one f hf
  have hw1 : w ≤ 1 := hwW.trans hW1le
  set S := Real.sqrt (δ / Real.log (1 / δ)) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  -- main term: `𝒬(W^1 δ) ≥ 𝒬(w δ) ≥ w 𝒬(δ) ≥ w S / 16`
  have hδ1 : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, by linarith⟩
  have hmain : w * (S / 16) ≤ Q (W1 f * δ) := by
    have hQd := Q_ge_sqrt_div_log δ hδ0 hδ
    have hmul := Q_mul_ge w δ ⟨hw.le, hw1⟩ hδ1
    have hmono : Q (w * δ) ≤ Q (W1 f * δ) :=
      Q_monotoneOn ⟨by positivity, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        (mul_le_mul_of_nonneg_right hwW hδ0.le)
    have := mul_le_mul_of_nonneg_left hQd hw.le
    linarith
  -- error term: `𝒬(√(δω)) ≤ ¼ √√(δω) ≤ w S / 32`
  have herr : Q (Real.sqrt (δ * omega f)) ≤ 1 / 4 * (w / 8 * S) := by
    have hmem : Real.sqrt (δ * omega f) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
      have := omega_le_one f hf; have := omega_fhat_nonneg f
      nlinarith
    have := Q_le_quarter_sqrt _ hmem
    have h2 := sqrt_sqrt_delta_omega_le f hf δ w hδ0 hδ hw (by simpa [mul_div_assoc] using hcoef)
    linarith
  nlinarith

/-! ### Random-restriction expectations (Corollary 3.12) -/

lemma restrExpect_mono (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {F G : Finset (Fin n) → PM n → ℝ}
    (h : ∀ R z, F R z ≤ G R z) : restrExpect γ F ≤ restrExpect γ G :=
  Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (Boolean.Cube.avg_le_avg (h R))
    (subsetWeight_nonneg_Icc γ hγ R)

lemma restrExpect_lin (γ a b : ℝ) (F G : Finset (Fin n) → PM n → ℝ) :
    restrExpect γ (fun R z => a * F R z - b * G R z) =
      a * restrExpect γ F - b * restrExpect γ G := by
  simp only [restrExpect, Boolean.Cube.avg, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun z _ => by ring

/-- Jensen for `t ↦ t^{1/4}` over a random restriction. -/
lemma restrExpect_rpow_le (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (F : Finset (Fin n) → PM n → ℝ)
    (hF : ∀ R z, 0 ≤ F R z) :
    restrExpect γ (fun R z => F R z ^ (1 / 4 : ℝ)) ≤ restrExpect γ F ^ (1 / 4 : ℝ) := by
  have hin : ∀ R, Boolean.Cube.avg (fun z : PM n => F R z ^ (1 / 4 : ℝ)) ≤
      Boolean.Cube.avg (fun z : PM n => F R z) ^ (1 / 4 : ℝ) := fun R =>
    Boolean.Cube.avg_rpow_le_rpow_avg (1 / 4) (by norm_num) (by norm_num) (F R) (hF R)
  have hA : ∀ R, 0 ≤ Boolean.Cube.avg (fun z : PM n => F R z) := fun R => by
    simpa [Boolean.Cube.avg] using
      (Boolean.Cube.avg_le_avg (f := fun _ : PM n => (0 : ℝ)) (g := F R) (hF R))
  calc restrExpect γ (fun R z => F R z ^ (1 / 4 : ℝ))
      ≤ ∑ R : Finset (Fin n), subsetWeight γ R * Boolean.Cube.avg (fun z : PM n => F R z) ^ (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hin R)
          (subsetWeight_nonneg_Icc γ hγ R)
    _ ≤ restrExpect γ F ^ (1 / 4 : ℝ) := by
        have := (Real.concaveOn_rpow (p := 1 / 4) (by norm_num) (by norm_num)).le_map_sum
          (t := Finset.univ) (w := fun R => subsetWeight γ R)
          (p := fun R => Boolean.Cube.avg (fun z : PM n => F R z))
          (fun R _ => subsetWeight_nonneg_Icc γ hγ R) (sum_subsetWeight_eq_one γ)
          (fun R _ => Set.mem_Ici.mpr (hA R))
        simpa [restrExpect, smul_eq_mul] using this

/-- Pointwise weakening of Theorem 3.10 used in Corollary 3.12:
`NS_g(δ) ≥ ½ W^1[g] 𝒬(δ) - ⅛ δ^{1/4} ω[g]^{1/4}`. -/
lemma NS_ge_W1_mul_Q (g : PM n → ℝ) (hg : IsBooleanValued g) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    1 / 2 * Q δ * W1 g - 1 / 8 * δ ^ (1 / 4 : ℝ) * omega g ^ (1 / 4 : ℝ) ≤ NS δ g := by
  have h310 := NS_ge_Q g hg δ hδ
  have hδ1 : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, by linarith [hδ.2]⟩
  have hW := W1_le_one g hg
  have hmul := Q_mul_ge (W1 g) δ ⟨W1_nonneg g, hW⟩ hδ1
  have hom0 := omega_fhat_nonneg g
  have hmem : Real.sqrt (δ * omega g) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
    have := omega_le_one g hg
    nlinarith [hδ1.2, hδ1.1]
  have hq := Q_le_quarter_sqrt _ hmem
  have hrp : Real.sqrt (Real.sqrt (δ * omega g)) = δ ^ (1 / 4 : ℝ) * omega g ^ (1 / 4 : ℝ) := by
    have h0 : 0 ≤ δ * omega g := mul_nonneg hδ1.1 hom0
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0,
      Real.mul_rpow hδ1.1 hom0]
    norm_num
  rw [hrp] at hq
  linarith

/-- **Corollary 3.12.** For Boolean-valued `f`, `δ ∈ [0, ½]`, `γ ∈ [0, 1]`, with `(R, z)` a
`γ`-random restriction:
`NS_f(γδ) ≥ (γ/2) NS'_f(γ/2) 𝒬(δ) - δ^{1/4} 𝔼[ω[f_{R|z}]]^{1/4}`. -/
theorem NS_ge_restricted (f : PM n → ℝ) (hf : IsBooleanValued f) (δ γ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    γ / 2 * NSderiv (γ / 2) f * Q δ -
        δ ^ (1 / 4 : ℝ) * restrExpect γ (fun R z => omega (restr R z f)) ^ (1 / 4 : ℝ) ≤
      NS (γ * δ) f := by
  have hpt := fun R z => NS_ge_W1_mul_Q (restr R z f) (isBooleanValued_restr R z f hf) δ hδ
  have havg := restrExpect_mono γ hγ hpt
  rw [restrExpect_lin γ (1 / 2 * Q δ) (1 / 8 * δ ^ (1 / 4 : ℝ)) (fun R z => W1 (restr R z f))
      (fun R z => omega (restr R z f) ^ (1 / 4 : ℝ)),
    restrExpect_NS f γ δ, restrExpect_W1 f γ] at havg
  have hJ := restrExpect_rpow_le γ hγ (fun R z => omega (restr R z f))
    (fun R z => omega_fhat_nonneg _)
  set E := restrExpect γ (fun R z => omega (restr R z f)) with hE
  have hd0 : 0 ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hδ.1 _
  have hE0 : 0 ≤ E ^ (1 / 4 : ℝ) := by
    have h0 : 0 ≤ restrExpect γ (fun R z => omega (restr R z f) ^ (1 / 4 : ℝ)) := by
      have := restrExpect_mono γ hγ (F := fun _ _ => (0 : ℝ))
        (G := fun R z => omega (restr R z f) ^ (1 / 4 : ℝ))
        (fun R z => Real.rpow_nonneg (omega_fhat_nonneg _) _)
      simpa [restrExpect, Boolean.Cube.avg] using this
    exact h0.trans hJ
  have hmulJ := mul_le_mul_of_nonneg_left hJ hd0
  nlinarith

end Cube
end Gaussian.KindlerODonnell
