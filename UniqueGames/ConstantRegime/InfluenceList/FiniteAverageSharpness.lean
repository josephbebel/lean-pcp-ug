import Mathlib.Analysis.SpecificLimits.Basic
import Probability.Average.Basic

/-!
# Sharpness of finite `L²/L¹` profile bounds

The Doob variance-profile route uses finite averages of nonnegative coordinate
profiles.  This file records the sharp point-mass obstruction: without extra
structure, the best constant in

`avg (v^2) ≤ H * (avg v)^2`

is the cardinality of the underlying finite space.  This is the reason the
remaining Rao/MOO input must be a genuine hypercontractive or bounded-degree
statement, not a bookkeeping upgrade of the finite Cauchy estimate.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- The real-valued point-mass profile at `x₀`. -/
def finitePointMassProfile
    {Ω : Type*} [DecidableEq Ω] (x₀ : Ω) : Ω → ℝ :=
  fun x => if x = x₀ then 1 else 0

theorem sum_finitePointMassProfile
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x₀ : Ω) :
    (∑ x : Ω, finitePointMassProfile x₀ x) = 1 := by
  classical
  unfold finitePointMassProfile
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro x _hx hx_ne
    simp [hx_ne]
  · intro hx_not_mem
    exact (hx_not_mem (Finset.mem_univ x₀)).elim

theorem sum_sq_finitePointMassProfile
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x₀ : Ω) :
    (∑ x : Ω, finitePointMassProfile x₀ x ^ (2 : ℕ)) = 1 := by
  classical
  unfold finitePointMassProfile
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro x _hx hx_ne
    simp [hx_ne]
  · intro hx_not_mem
    exact (hx_not_mem (Finset.mem_univ x₀)).elim

/--
The finite `L²/L¹` profile inequality is sharp on point masses: the optimal
constant is at least the cardinality of the finite space.
-/
theorem avg_sq_finitePointMassProfile_eq_card_mul_avg_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (x₀ : Ω) :
    Probability.avg (fun x : Ω => finitePointMassProfile x₀ x ^ (2 : ℕ))
      =
    (Fintype.card Ω : ℝ) *
      (Probability.avg (finitePointMassProfile x₀)) ^ (2 : ℕ) := by
  have hcard_pos_nat : 0 < Fintype.card Ω :=
    Fintype.card_pos_iff.mpr inferInstance
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast hcard_pos_nat.ne'
  unfold Probability.avg
  rw [sum_sq_finitePointMassProfile, sum_finitePointMassProfile]
  field_simp [hcard_ne]

/--
Any constant smaller than the cardinality fails for the point-mass profile.
This is the usable obstruction form for variance-profile APIs.
-/
theorem not_avg_sq_finitePointMassProfile_le_H_mul_avg_sq_of_lt_card
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (x₀ : Ω) {H : ℝ} (hH : H < Fintype.card Ω) :
    ¬
      Probability.avg (fun x : Ω => finitePointMassProfile x₀ x ^ (2 : ℕ))
        ≤
      H * (Probability.avg (finitePointMassProfile x₀)) ^ (2 : ℕ) := by
  intro h
  have hcard_pos_nat : 0 < Fintype.card Ω :=
    Fintype.card_pos_iff.mpr inferInstance
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast hcard_pos_nat
  have havg_eq :
      Probability.avg (finitePointMassProfile x₀) =
        1 / (Fintype.card Ω : ℝ) := by
    unfold Probability.avg
    rw [sum_finitePointMassProfile]
  have havg_sq_pos :
      0 < (Probability.avg (finitePointMassProfile x₀)) ^ (2 : ℕ) := by
    rw [havg_eq]
    positivity
  have hsharp :=
    avg_sq_finitePointMassProfile_eq_card_mul_avg_sq (Ω := Ω) x₀
  rw [hsharp] at h
  have hgap_pos :
      0 < ((Fintype.card Ω : ℝ) - H) *
        (Probability.avg (finitePointMassProfile x₀)) ^ (2 : ℕ) :=
    mul_pos (sub_pos.mpr hH) havg_sq_pos
  have hgap_nonpos :
      ((Fintype.card Ω : ℝ) - H) *
        (Probability.avg (finitePointMassProfile x₀)) ^ (2 : ℕ) ≤ 0 := by
    nlinarith
  linarith

/--
A bounded two-valued product profile on the Boolean cube.  This is the
finite-product obstruction relevant to smoothed point-mass examples: the
profile is everywhere in `[0, 1]`, but its `L²/L¹` ratio still grows
exponentially with dimension.
-/
def boundedTwoValueProductProfile (n : ℕ) : (Fin n → Bool) → ℝ :=
  fun x => ∏ i : Fin n, if x i then (1 : ℝ) else (1 / 2 : ℝ)

theorem sum_boundedTwoValueProductProfile (n : ℕ) :
    (∑ x : Fin n → Bool, boundedTwoValueProductProfile n x) =
      (3 / 2 : ℝ) ^ n := by
  unfold boundedTwoValueProductProfile
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset Bool))
    (g := fun _i : Fin n => fun t : Bool => if t then (1 : ℝ) else (1 / 2 : ℝ))
  rw [Fintype.piFinset_univ] at h
  convert h using 1
  rw [div_pow]
  norm_num

theorem avg_boundedTwoValueProductProfile (n : ℕ) :
    Probability.avg (boundedTwoValueProductProfile n) = (3 / 4 : ℝ) ^ n := by
  unfold Probability.avg
  rw [sum_boundedTwoValueProductProfile]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  rw [hcard]
  rw [← div_pow]
  norm_num

theorem avg_sq_boundedTwoValueProductProfile (n : ℕ) :
    Probability.avg (fun x : Fin n → Bool =>
        (boundedTwoValueProductProfile n x) ^ (2 : ℕ)) =
      (5 / 8 : ℝ) ^ n := by
  have hpoint : ∀ x : Fin n → Bool,
      (boundedTwoValueProductProfile n x) ^ (2 : ℕ) =
        ∏ i : Fin n, if x i then (1 : ℝ) else (1 / 4 : ℝ) := by
    intro x
    unfold boundedTwoValueProductProfile
    rw [← Finset.prod_pow]
    congr with i
    by_cases hxi : x i = true
    · simp [hxi]
    · simp [hxi]
      norm_num
  unfold Probability.avg
  have hsum :
      (∑ x : Fin n → Bool, (∏ i : Fin n, if x i then (1 : ℝ) else (1 / 4 : ℝ))) =
        (5 / 4 : ℝ) ^ n := by
    have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset Bool))
      (g := fun _i : Fin n => fun t : Bool => if t then (1 : ℝ) else (1 / 4 : ℝ))
    rw [Fintype.piFinset_univ] at h
    convert h using 1
    rw [div_pow]
    norm_num
  rw [show (∑ x : Fin n → Bool,
      boundedTwoValueProductProfile n x ^ (2 : ℕ)) =
        ∑ x : Fin n → Bool,
          (∏ i : Fin n, if x i then (1 : ℝ) else (1 / 4 : ℝ)) by
    exact Finset.sum_congr rfl fun x _hx => hpoint x]
  rw [hsum]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  rw [hcard]
  rw [← div_pow]
  norm_num

/--
No dimension-free constant can bound `avg(v^2)` by `H * avg(v)^2` for bounded
two-valued product profiles.  The exact ratio is `(10 / 9)^n`, so it is
unbounded in the dimension.
-/
theorem exists_boundedTwoValueProductProfile_not_avg_sq_le_H_mul_avg_sq
    (H : ℝ) :
    ∃ n : ℕ,
      ¬ Probability.avg (fun x : Fin n → Bool =>
            (boundedTwoValueProductProfile n x) ^ (2 : ℕ))
          ≤
        H * (Probability.avg (boundedTwoValueProductProfile n)) ^ (2 : ℕ) := by
  have hbase : (1 : ℝ) < 10 / 9 := by
    norm_num
  have htendsto :=
    tendsto_pow_atTop_atTop_of_one_lt (r := (10 / 9 : ℝ)) hbase
  have hevent : ∀ᶠ n : ℕ in Filter.atTop, H + 1 ≤ (10 / 9 : ℝ) ^ n :=
    Filter.tendsto_atTop.mp htendsto (H + 1)
  rcases Filter.Eventually.exists hevent with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  intro hle
  have hle' : (5 / 8 : ℝ) ^ n ≤ H * ((3 / 4 : ℝ) ^ n) ^ (2 : ℕ) := by
    simp [avg_boundedTwoValueProductProfile n,
      avg_sq_boundedTwoValueProductProfile n] at hle
    exact hle
  have hden_pos : 0 < (9 / 16 : ℝ) ^ n := by
    positivity
  have hden_eq : ((3 / 4 : ℝ) ^ n) ^ (2 : ℕ) = (9 / 16 : ℝ) ^ n := by
    rw [← pow_mul]
    rw [mul_comm n 2, pow_mul]
    norm_num
  rw [hden_eq] at hle'
  have hratio_le : (5 / 8 : ℝ) ^ n / (9 / 16 : ℝ) ^ n ≤ H :=
    (div_le_iff₀ hden_pos).mpr hle'
  have hratio_eq :
      (5 / 8 : ℝ) ^ n / (9 / 16 : ℝ) ^ n = (10 / 9 : ℝ) ^ n := by
    rw [← div_pow]
    norm_num
  rw [hratio_eq] at hratio_le
  linarith

end

end UniqueGames.ConstantRegime
