import Boolean.Noise.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Entropy tensorization on the cube

The entropy tensorization inequality `Ent(u) ≤ ∑_i avg(Ent_i u)` for nonnegative `u`
(`Ent_le_sum_entCond`), the step that lifts the sharp two-point log-Sobolev inequality to the cube
(see `Boolean.Hypercontractivity.LogSobolev`).

The proof conditions on one coordinate at a time: `Ent(u) = Ent(C₁ i u) + avg(Ent_i u)`
(`Ent_decomp_C₁`), and averaging over another coordinate does not increase the average
conditional entropy along `i` (`avg_entCond_C_S_le`), by joint convexity of the two-point
entropy gap `gap` (`gap_midpoint_le_avg`, from the two-term log-sum inequality `log_sum_two`).

We work with the finite-average operator `avg` and the coordinate conditional expectations
`C₁ i` / `C_S S` from `Boolean.Noise.ConditionalExpectation`.
-/

namespace Boolean.Cube

noncomputable section

open Classical
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma mul_castNat_one_real (t : ℝ) : t * ((↑(1 : ℕ) : ℝ)) = t := by
  norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma mul_rawCast_one_real (t : ℝ) : t * (Nat.rawCast 1 : ℝ) = t := by
  norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma rawCast_one_mul_real (t : ℝ) : (Nat.rawCast 1 : ℝ) * t = t := by
  norm_num

/-! ### Entropy and conditional entropy along one coordinate -/

/-- Entropy functional `Ent(u) = E[u log u] - E[u] log E[u]`. -/
noncomputable def Ent (u : Ω ι → ℝ) : ℝ :=
  avg (fun x => u x * Real.log (u x)) - (avg u) * Real.log (avg u)

/-- Conditional entropy along coordinate `i`:
`Ent_i(u)(x) = E_i[u log u](x) - E_i[u](x) log(E_i[u](x))`. -/
noncomputable def entCond (i : ι) (u : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x =>
    C₁ i (fun y => u y * Real.log (u y)) x
      - (C₁ i u x) * Real.log (C₁ i u x)

omit [Fintype ι] in
lemma entCond_def (i : ι) (u : Ω ι → ℝ) (x : Ω ι) :
    entCond (ι := ι) i u x
      = ((u x * Real.log (u x) + u (flipAt i x) * Real.log (u (flipAt i x))) / 2)
        - ((u x + u (flipAt i x)) / 2) * Real.log ((u x + u (flipAt i x)) / 2) := by
  simp only [entCond, C₁, flipAt, sub_eq_add_neg]

omit [Fintype ι] in
lemma entCond_nonneg (i : ι) {u : Ω ι → ℝ} (hu : ∀ x, 0 ≤ u x) :
    ∀ x, 0 ≤ entCond (ι := ι) i u x := by
  intro x
  -- Jensen for the convex function `x ↦ x * log x` on `[0,∞)`.
  have hconv := Real.convexOn_mul_log
  set a : ℝ := u x
  set b : ℝ := u (flipAt i x)
  have ha : 0 ≤ a := by simpa [a] using hu x
  have hb : 0 ≤ b := by simpa [b] using hu (flipAt i x)
  have hj :=
    hconv.2 ha hb
      (by norm_num : (0 : ℝ) ≤ (1 / 2))
      (by norm_num : (0 : ℝ) ≤ (1 / 2))
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  -- Normalize the Jensen inequality by clearing the `1/2` scalars.
  have hφ₂ :
      (a + b) * Real.log ((a + b) / 2) ≤ a * Real.log a + b * Real.log b := by
    have hj' :
        ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) * Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b)
          ≤ (1 / 2 : ℝ) * (a * Real.log a) + (1 / 2 : ℝ) * (b * Real.log b) := by
      simpa only [one_div, smul_eq_mul] using hj
    have hj₂ := mul_le_mul_of_nonneg_left hj' (by norm_num : (0 : ℝ) ≤ 2)
    have hL :
        (a + b) * Real.log ((a + b) / 2)
          = 2 * (((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) * Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b)) := by
      ring_nf
    have hR :
        2 * ((1 / 2 : ℝ) * (a * Real.log a) + (1 / 2 : ℝ) * (b * Real.log b))
          = a * Real.log a + b * Real.log b := by
      ring_nf
    calc
      (a + b) * Real.log ((a + b) / 2)
          = 2 * (((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) * Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b)) := by
              simp only [hL, one_div]
      _ ≤ 2 * ((1 / 2 : ℝ) * (a * Real.log a) + (1 / 2 : ℝ) * (b * Real.log b)) := hj₂
      _ = a * Real.log a + b * Real.log b := hR
  have hφ :
      ((a + b) / 2) * Real.log ((a + b) / 2) ≤ (a * Real.log a + b * Real.log b) / 2 := by
    have := mul_le_mul_of_nonneg_left hφ₂ (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using this
  exact sub_nonneg.mpr (by simpa [entCond_def (ι := ι) i u x, a, b] using hφ)

/-! ### Small algebra for `avg` -/

lemma avg_mul_const (c : ℝ) (f : Ω ι → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  have h := avg_linear (ι := ι) c f (fun _ => 0)
  simpa [avg] using h

lemma avg_add (f g : Ω ι → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simpa [one_mul] using (avg_linear (ι := ι) 1 f g)

lemma avg_sub (f g : Ω ι → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  calc
    avg (fun x => f x - g x)
        = avg (fun x => f x + (-g x)) := by
            congr 1
    _ = avg f + avg (fun x => -g x) := by
            simp only [avg_add]
    _ = avg f + (-1) * avg g := by
            simpa [mul_assoc] using (avg_mul_const (ι := ι) (-1) g)
    _ = avg f - avg g := by ring

lemma Ent_const (c : ℝ) :
    Ent (ι := ι) (fun _ : Ω ι => c) = 0 := by
  by_cases h : (Fintype.card (Ω ι)) = 0
  · -- Empty cube
    simp only [Ent, avg, h, CharP.cast_eq_zero, div_zero, Finset.sum_const, Finset.card_univ,
      zero_nsmul, mul_zero, Real.log_zero, sub_self]
  · have : avg (fun _ : Ω ι => c) = c := by
      classical
      unfold avg
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Nat.cast_pow, Nat.cast_ofNat, one_div, Finset.sum_const, nsmul_eq_mul, ne_eq,
        pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and, not_false_eq_true, inv_mul_cancel_left₀]
    simp [Ent, avg, mul_left_comm, mul_comm]

/-- Conditioning on one coordinate: `Ent(u) = Ent(C₁ i u) + avg(Ent_i u)`. -/
lemma Ent_decomp_C₁ (i : ι) (u : Ω ι → ℝ) :
    Ent (ι := ι) u = Ent (ι := ι) (C₁ i u) + avg (entCond (ι := ι) i u) := by
  classical
  have havg_u : avg (C₁ i u) = avg u := C₁_avg_preserve (ι := ι) i u
  have havg_ulog :
      avg (C₁ i (fun y => u y * Real.log (u y))) = avg (fun y => u y * Real.log (u y)) := by
    simpa using (C₁_avg_preserve (ι := ι) i (fun y => u y * Real.log (u y)))
  unfold Ent entCond
  have havg_entCond :
      avg (entCond (ι := ι) i u)
        =
        avg (C₁ i (fun y => u y * Real.log (u y)))
          - avg (fun x => (C₁ i u x) * Real.log (C₁ i u x)) := by
    -- expand the definition of `entCond` and push the subtraction through `avg`
    change avg (fun x => C₁ i (fun y => u y * Real.log (u y)) x
        - (C₁ i u x) * Real.log (C₁ i u x))
      = avg (C₁ i (fun y => u y * Real.log (u y)))
        - avg (fun x => (C₁ i u x) * Real.log (C₁ i u x))
    exact
      (avg_sub (ι := ι)
        (f := fun x => C₁ i (fun y => u y * Real.log (u y)) x)
        (g := fun x => (C₁ i u x) * Real.log (C₁ i u x)))
  calc
    avg (fun x => u x * Real.log (u x)) - avg u * Real.log (avg u)
        = avg (C₁ i (fun y => u y * Real.log (u y))) - avg u * Real.log (avg u) := by
            simp only [havg_ulog]
    _ = (avg (fun x => (C₁ i u x) * Real.log (C₁ i u x)) - avg (C₁ i u) * Real.log (avg (C₁ i u)))
          + (avg (C₁ i (fun y => u y * Real.log (u y)))
              - avg (fun x => (C₁ i u x) * Real.log (C₁ i u x))) := by
            rw [← havg_u]
            ring
    _ = (avg (fun x => (C₁ i u x) * Real.log (C₁ i u x)) - avg (C₁ i u) * Real.log (avg (C₁ i u)))
          + avg (entCond (ι := ι) i u) := by
            simp only [C₁_def, flipAt, sub_add_sub_cancel', havg_entCond]
    _ = Ent (ι := ι) (C₁ i u) + avg (entCond (ι := ι) i u) := by
            simp only [C₁_def, flipAt, Ent]

/-! ### Log-sum inequality (two terms) and convexity of the conditional entropy gap -/

/-- The two-term log-sum inequality:
`(a₁+a₂) log((a₁+a₂)/(b₁+b₂)) ≤ a₁ log(a₁/b₁) + a₂ log(a₂/b₂)` for nonnegative `aᵢ, bᵢ`
with `b₁ + b₂ > 0` and `aᵢ = 0` whenever `bᵢ = 0`. -/
lemma log_sum_two
    {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hb : 0 < b₁ + b₂)
    (hzero₁ : b₁ = 0 → a₁ = 0) (hzero₂ : b₂ = 0 → a₂ = 0) :
    (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂))
      ≤ a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := by
  by_cases hb₁0 : b₁ = 0
  · have ha₁0 : a₁ = 0 := hzero₁ hb₁0
    subst hb₁0; subst ha₁0
    simp only [zero_add] at hb
    simp only [add_comm, add_zero, div_zero, Real.log_zero, mul_zero, zero_add, le_refl]
  by_cases hb₂0 : b₂ = 0
  · have ha₂0 : a₂ = 0 := hzero₂ hb₂0
    subst hb₂0; subst ha₂0
    simp only [add_zero] at hb
    simp only [add_zero, div_zero, Real.log_zero, mul_zero, add_comm, zero_add, le_refl]
  have hb₁pos : 0 < b₁ := lt_of_le_of_ne' hb₁ hb₁0
  have hb₂pos : 0 < b₂ := lt_of_le_of_ne' hb₂ hb₂0
  have hb_ne : b₁ + b₂ ≠ 0 := ne_of_gt hb
  have hconv := Real.convexOn_mul_log
  set w₁ : ℝ := b₁ / (b₁ + b₂)
  set w₂ : ℝ := b₂ / (b₁ + b₂)
  have hw₁ : 0 ≤ w₁ := div_nonneg hb₁ (le_of_lt hb)
  have hw₂ : 0 ≤ w₂ := div_nonneg hb₂ (le_of_lt hb)
  have hw : w₁ + w₂ = 1 := by
    unfold w₁ w₂
    field_simp [hb_ne]
  have hx₁ : 0 ≤ a₁ / b₁ := div_nonneg ha₁ (le_of_lt hb₁pos)
  have hx₂ : 0 ≤ a₂ / b₂ := div_nonneg ha₂ (le_of_lt hb₂pos)
  have hj := hconv.2 hx₁ hx₂ hw₁ hw₂ hw
  have hb_nonneg : 0 ≤ b₁ + b₂ := le_of_lt hb
  have hj' := mul_le_mul_of_nonneg_left hj hb_nonneg
  -- the weighted mean of `a₁/b₁, a₂/b₂` with weights `bᵢ/(b₁+b₂)`
  have hmix :
      w₁ * (a₁ / b₁) + w₂ * (a₂ / b₂) = (a₁ + a₂) / (b₁ + b₂) := by
    unfold w₁ w₂
    field_simp [hb_ne]
  have hR :
      (b₁ + b₂) * (w₁ * ((a₁ / b₁) * Real.log (a₁ / b₁)) + w₂ * ((a₂ / b₂) * Real.log (a₂ / b₂)))
        = a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := by
    unfold w₁ w₂
    field_simp [hb_ne]
  have hL :
      (b₁ + b₂) * (((a₁ + a₂) / (b₁ + b₂)) * Real.log ((a₁ + a₂) / (b₁ + b₂)))
        = (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) := by
    field_simp [hb_ne]
  have hL' :
      (b₁ + b₂) * ((w₁ * (a₁ / b₁) + w₂ * (a₂ / b₂)) * Real.log (w₁ * (a₁ / b₁) + w₂ * (a₂ / b₂)))
        = (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) := by
    simpa [hmix] using hL
  have hR' :
      (b₁ + b₂) * (w₁ * ((a₁ / b₁) * Real.log (a₁ / b₁)) + w₂ * ((a₂ / b₂) * Real.log (a₂ / b₂)))
        = a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := hR
  have : (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂))
      ≤ a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := by
    have := hj'
    simpa [hL', hR'] using this
  exact this

/-- The two-point entropy gap function. -/
noncomputable def gap (a b : ℝ) : ℝ :=
  (a * Real.log a + b * Real.log b) / 2 - ((a + b) / 2) * Real.log ((a + b) / 2)

lemma gap_eq_log_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap a b = (a * Real.log (a / ((a + b) / 2)) + b * Real.log (b / ((a + b) / 2))) / 2 := by
  set m : ℝ := (a + b) / 2
  by_cases hm : m = 0
  · have hab : a = 0 ∧ b = 0 := by
      have : a + b = 0 := by
        have : (a + b) / 2 = 0 := by simpa [m] using hm
        nlinarith
      constructor <;> nlinarith
    rcases hab with ⟨ha0, hb0⟩
    simp only [gap, ha0, Real.log_zero, mul_zero, hb0, add_zero, zero_div, sub_self, hm, div_zero,
      m]
  · have hm' : m ≠ 0 := hm
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0
        simp only [gap, Real.log_zero, mul_zero, add_zero, zero_div, sub_self, add_self_div_two,
          div_zero, m]
      · have hm_b : m = b / 2 := by simp only [zero_add, m]
        have hm_ne : m ≠ 0 := by simp only [hm_b, ne_eq, div_eq_zero_iff, hb0,
          OfNat.ofNat_ne_zero, or_self, not_false_eq_true]
        have hb_div : b / (b / 2) = (2 : ℝ) := by
          field_simp [hb0]
        have hb2ne : (b / 2) ≠ 0 := by
          simp only [div_eq_mul_inv, ne_eq, mul_eq_zero, hb0, inv_eq_zero, OfNat.ofNat_ne_zero,
            or_self, not_false_eq_true]
        have hlogdiv : Real.log (b / (b / 2)) = Real.log b - Real.log (b / 2) := by
          simpa using (Real.log_div hb0 hb2ne)
        calc
          gap 0 b
              = (b * Real.log b) / 2 - (b / 2) * Real.log (b / 2) := by
                  simp only [gap, Real.log_zero, mul_zero, zero_add]
          _ = (b / 2) * (Real.log b - Real.log (b / 2)) := by ring
          _ = (b / 2) * Real.log (b / (b / 2)) := by
                  simp only [hlogdiv]
          _ = (b / 2) * Real.log 2 := by simp only [hb_div]
          _ = (b * Real.log 2) / 2 := by ring
          _ = (b * Real.log (b / m)) / 2 := by
                  simp only [hm_b, hb_div]
          _ = (0 * Real.log (0 / m) + b * Real.log (b / m)) / 2 := by ring
    · by_cases hb0 : b = 0
      · subst hb0
        have hm_a : m = a / 2 := by simp only [add_zero, m]
        have hm_ne : m ≠ 0 := by simp only [hm_a, ne_eq, div_eq_zero_iff, ha0,
          OfNat.ofNat_ne_zero, or_self, not_false_eq_true]
        have ha_div : a / (a / 2) = (2 : ℝ) := by
          field_simp [ha0]
        have ha2ne : (a / 2) ≠ 0 := by
          simp only [div_eq_mul_inv, ne_eq, mul_eq_zero, ha0, inv_eq_zero, OfNat.ofNat_ne_zero,
            or_self, not_false_eq_true]
        have hlogdiv : Real.log (a / (a / 2)) = Real.log a - Real.log (a / 2) := by
          simpa using (Real.log_div ha0 ha2ne)
        calc
          gap a 0
              = (a * Real.log a) / 2 - (a / 2) * Real.log (a / 2) := by
                  simp only [gap, Real.log_zero, mul_zero, add_zero]
          _ = (a / 2) * (Real.log a - Real.log (a / 2)) := by ring
          _ = (a / 2) * Real.log (a / (a / 2)) := by simp only [hlogdiv]
          _ = (a / 2) * Real.log 2 := by simp only [ha_div]
          _ = (a * Real.log 2) / 2 := by ring
          _ = (a * Real.log (a / m)) / 2 := by
                  simp only [hm_a, ha_div]
          _ = (a * Real.log (a / m) + 0 * Real.log (0 / m)) / 2 := by ring
      · -- both nonzero: rewrite `log (· / m)` as `log · - log m` and rearrange.
        have hloga : Real.log (a / m) = Real.log a - Real.log m := by
          simpa using (Real.log_div ha0 hm')
        have hlogb : Real.log (b / m) = Real.log b - Real.log m := by
          simpa using (Real.log_div hb0 hm')
        have hrhs :
            (a * Real.log (a / m) + b * Real.log (b / m)) / 2
              = (a * Real.log a + b * Real.log b) / 2 - (a + b) / 2 * Real.log m := by
          simp only [hloga, sub_eq_add_neg, mul_add, mul_neg, hlogb]
          ring_nf
        simp only [gap, sub_eq_add_neg, hrhs, m]

omit [Fintype ι] in
/-- The conditional entropy along `i` at `x` is the two-point gap of `u x` and `u (flipAt i x)`. -/
lemma entCond_eq_gap (i : ι) (u : Ω ι → ℝ) (x : Ω ι) :
    entCond (ι := ι) i u x = gap (u x) (u (flipAt i x)) := by
  simp only [entCond_def (ι := ι) i u x, flipAt, gap]

/-- Midpoint convexity of the two-point entropy gap in both arguments jointly, for nonnegative
inputs. -/
lemma gap_midpoint_le_avg
    {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    gap ((a₀ + a₁) / 2) ((b₀ + b₁) / 2)
      ≤ (gap a₀ b₀ + gap a₁ b₁) / 2 := by
  classical
  set m₀ : ℝ := (a₀ + b₀) / 2
  set m₁ : ℝ := (a₁ + b₁) / 2
  have hm₀ : 0 ≤ m₀ := by dsimp only [m₀]; nlinarith
  have hm₁ : 0 ≤ m₁ := by dsimp only [m₁]; nlinarith
  by_cases hm0 : m₀ + m₁ = 0
  · -- then all inputs are zero
    have hm₀0 : m₀ = 0 := by nlinarith [hm₀, hm₁, hm0]
    have hm₁0 : m₁ = 0 := by nlinarith [hm₀, hm₁, hm0]
    have ha₀0 : a₀ = 0 := by
      have : (a₀ + b₀) / 2 = 0 := by simpa [m₀] using hm₀0
      nlinarith
    have hb₀0 : b₀ = 0 := by
      have : (a₀ + b₀) / 2 = 0 := by simpa [m₀] using hm₀0
      nlinarith
    have ha₁0 : a₁ = 0 := by
      have : (a₁ + b₁) / 2 = 0 := by simpa [m₁] using hm₁0
      nlinarith
    have hb₁0 : b₁ = 0 := by
      have : (a₁ + b₁) / 2 = 0 := by simpa [m₁] using hm₁0
      nlinarith
    simp only [gap, ha₀0, ha₁0, add_zero, zero_div, Real.log_zero, mul_zero, hb₀0, hb₁0, sub_self,
      le_refl]
  · have hmpos : 0 < m₀ + m₁ := lt_of_le_of_ne' (by nlinarith [hm₀, hm₁]) hm0
    have hMne : (m₀ + m₁) ≠ 0 := ne_of_gt hmpos
    have hza₀ : m₀ = 0 → a₀ = 0 := by
      intro h; have : (a₀ + b₀) / 2 = 0 := by simpa [m₀] using h
      nlinarith
    have hza₁ : m₁ = 0 → a₁ = 0 := by
      intro h; have : (a₁ + b₁) / 2 = 0 := by simpa [m₁] using h
      nlinarith
    have hzb₀ : m₀ = 0 → b₀ = 0 := by
      intro h; have : (a₀ + b₀) / 2 = 0 := by simpa [m₀] using h
      nlinarith
    have hzb₁ : m₁ = 0 → b₁ = 0 := by
      intro h; have : (a₁ + b₁) / 2 = 0 := by simpa [m₁] using h
      nlinarith
    have hlog_a :
        (a₀ + a₁) * Real.log ((a₀ + a₁) / (m₀ + m₁))
          ≤ a₀ * Real.log (a₀ / m₀) + a₁ * Real.log (a₁ / m₁) :=
      log_sum_two ha₀ ha₁ hm₀ hm₁ hmpos hza₀ hza₁
    have hlog_b :
        (b₀ + b₁) * Real.log ((b₀ + b₁) / (m₀ + m₁))
          ≤ b₀ * Real.log (b₀ / m₀) + b₁ * Real.log (b₁ / m₁) :=
      log_sum_two hb₀ hb₁ hm₀ hm₁ hmpos hzb₀ hzb₁
    -- Rewrite `gap a b` into the `x * log (x/m)` form.
    have hg0 : gap a₀ b₀ = (a₀ * Real.log (a₀ / m₀) + b₀ * Real.log (b₀ / m₀)) / 2 := by
      simpa [m₀] using (gap_eq_log_div a₀ b₀ ha₀ hb₀)
    have hg1 : gap a₁ b₁ = (a₁ * Real.log (a₁ / m₁) + b₁ * Real.log (b₁ / m₁)) / 2 := by
      simpa [m₁] using (gap_eq_log_div a₁ b₁ ha₁ hb₁)
    have hgL_raw :
        gap ((a₀ + a₁) / 2) ((b₀ + b₁) / 2)
          =
          ((((a₀ + a₁) / 2) *
                Real.log (((a₀ + a₁) / 2) / (((a₀ + a₁) / 2 + (b₀ + b₁) / 2) / 2)))
              + (((b₀ + b₁) / 2) *
                Real.log (((b₀ + b₁) / 2) / (((a₀ + a₁) / 2 + (b₀ + b₁) / 2) / 2)))) / 2 := by
      simpa using
        (gap_eq_log_div ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) (by nlinarith) (by nlinarith))
    have hmean :
        (((a₀ + a₁) / 2 + (b₀ + b₁) / 2) / 2) = (m₀ + m₁) / 2 := by
      dsimp only [m₀, m₁]
      ring
    have hdivA :
        ((a₀ + a₁) / 2) / ((m₀ + m₁) / 2) = (a₀ + a₁) / (m₀ + m₁) := by
      field_simp [hMne]
    have hdivB :
        ((b₀ + b₁) / 2) / ((m₀ + m₁) / 2) = (b₀ + b₁) / (m₀ + m₁) := by
      field_simp [hMne]
    have hgL :
        4 * gap ((a₀ + a₁) / 2) ((b₀ + b₁) / 2)
          =
          (a₀ + a₁) * Real.log ((a₀ + a₁) / (m₀ + m₁))
            + (b₀ + b₁) * Real.log ((b₀ + b₁) / (m₀ + m₁)) := by
      have : 4 * gap ((a₀ + a₁) / 2) ((b₀ + b₁) / 2)
            = 4 * ((((a₀ + a₁) / 2) *
                Real.log (((a₀ + a₁) / 2) / (((a₀ + a₁) / 2 + (b₀ + b₁) / 2) / 2)))
              + (((b₀ + b₁) / 2) *
                Real.log (((b₀ + b₁) / 2) / (((a₀ + a₁) / 2 + (b₀ + b₁) / 2) / 2)))) / 2 := by
        rw [hgL_raw]
        ring_nf
      simp only [this, hmean, hdivA, hdivB]
      ring_nf
    have hsum := add_le_add hlog_a hlog_b
    -- Turn `hsum` into a statement about `4*gap(mid) ≤ 2*gap0 + 2*gap1`.
    have hmain :
        4 * gap ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ≤ 2 * gap a₀ b₀ + 2 * gap a₁ b₁ := by
      have hsum' :
          (a₀ + a₁) * Real.log ((a₀ + a₁) / (m₀ + m₁))
            + (b₀ + b₁) * Real.log ((b₀ + b₁) / (m₀ + m₁))
            ≤ (a₀ * Real.log (a₀ / m₀) + b₀ * Real.log (b₀ / m₀))
              + (a₁ * Real.log (a₁ / m₁) + b₁ * Real.log (b₁ / m₁)) := by
        simpa [add_assoc, add_left_comm, add_comm] using hsum
      have hg0' : 2 * gap a₀ b₀ = a₀ * Real.log (a₀ / m₀) + b₀ * Real.log (b₀ / m₀) := by
        calc
          2 * gap a₀ b₀ = 2 * ((a₀ * Real.log (a₀ / m₀) + b₀ * Real.log (b₀ / m₀)) / 2) := by
              simp only [hg0]
          _ = a₀ * Real.log (a₀ / m₀) + b₀ * Real.log (b₀ / m₀) := by ring
      have hg1' : 2 * gap a₁ b₁ = a₁ * Real.log (a₁ / m₁) + b₁ * Real.log (b₁ / m₁) := by
        calc
          2 * gap a₁ b₁ = 2 * ((a₁ * Real.log (a₁ / m₁) + b₁ * Real.log (b₁ / m₁)) / 2) := by
              simp only [hg1]
          _ = a₁ * Real.log (a₁ / m₁) + b₁ * Real.log (b₁ / m₁) := by ring
      simpa only [hgL, hg0', hg1', add_assoc, ge_iff_le] using hsum'
    -- divide by 4 to obtain the desired midpoint inequality
    have hmain' := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
    linarith [hmain']

omit [Fintype ι] in
/-- Conditional entropy is convex under averaging another coordinate. -/
lemma entCond_C₁_le_C₁_entCond
    {i j : ι} {u : Ω ι → ℝ} (hu : ∀ x, 0 ≤ u x) :
    ∀ x, entCond (ι := ι) i (C₁ j u) x ≤ C₁ j (entCond (ι := ι) i u) x := by
  intro x
  have hcomm := flipAt_comm (ι := ι) i j x
  -- values on the {i,j}-square
  set a₀ : ℝ := u x
  set a₁ : ℝ := u (flipAt j x)
  set b₀ : ℝ := u (flipAt i x)
  set b₁ : ℝ := u (flipAt j (flipAt i x))
  have ha₀ : 0 ≤ a₀ := by simpa [a₀] using hu x
  have ha₁ : 0 ≤ a₁ := by simpa [a₁] using hu (flipAt j x)
  have hb₀ : 0 ≤ b₀ := by simpa [b₀] using hu (flipAt i x)
  have hb₁ : 0 ≤ b₁ := by simpa [b₁] using hu (flipAt j (flipAt i x))
  have hgap := gap_midpoint_le_avg ha₀ ha₁ hb₀ hb₁
  -- LHS: entCond i (C₁ j u) x = gap( (a₀+a₁)/2, (b₀+b₁)/2 )
  have hlhs :
      entCond (ι := ι) i (C₁ j u) x = gap ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) := by
    simp only [entCond_eq_gap (ι := ι) i (C₁ j u) x, C₁, flipAt, a₀, a₁, b₀, b₁]
  -- RHS: C₁ j (entCond i u) x = (gap a₀ b₀ + gap a₁ b₁)/2
  have hrhs :
      C₁ j (entCond (ι := ι) i u) x = (gap a₀ b₀ + gap a₁ b₁) / 2 := by
    unfold C₁
    rw [entCond_eq_gap (ι := ι) (i := i) (u := u) (x := x)]
    rw [entCond_eq_gap (ι := ι) (i := i) (u := u) (x := flipAt j x)]
    -- Commute the flips in the second gap.
    rw [hcomm]
  calc
    entCond (ι := ι) i (C₁ j u) x
        = gap ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) := hlhs
    _ ≤ (gap a₀ b₀ + gap a₁ b₁) / 2 := hgap
    _ = C₁ j (entCond (ι := ι) i u) x := by simpa [hrhs] using (Eq.symm hrhs)

lemma avg_entCond_C₁_le (i j : ι) {u : Ω ι → ℝ} (hu : ∀ x, 0 ≤ u x) :
    avg (entCond (ι := ι) i (C₁ j u)) ≤ avg (entCond (ι := ι) i u) := by
  classical
  have hptw := entCond_C₁_le_C₁_entCond (ι := ι) (i := i) (j := j) hu
  have havg : avg (entCond (ι := ι) i (C₁ j u)) ≤ avg (C₁ j (entCond (ι := ι) i u)) :=
    avg_le_avg hptw
  -- `avg (C₁ j g) = avg g`
  simpa [C₁_avg_preserve (ι := ι) j (entCond (ι := ι) i u)] using havg

/-- Averaging over the coordinates of a set `S` with `i ∉ S` does not increase the average
conditional entropy along `i`. -/
lemma avg_entCond_C_S_le (i : ι) (S : Finset ι) (hi : i ∉ S) {u : Ω ι → ℝ}
    (hu : ∀ x, 0 ≤ u x) :
    avg (entCond (ι := ι) i (C_S S u)) ≤ avg (entCond (ι := ι) i u) := by
  classical
  -- Induction on `S`, keeping the hypothesis `i ∉ S`.
  refine S.induction_on (motive := fun S => i ∉ S →
      avg (entCond (ι := ι) i (C_S S u)) ≤ avg (entCond (ι := ι) i u)) ?h0 ?hstep hi
  · intro _
    simp only [C_S_empty, le_refl]
  · intro j S hj IH hi'
    have hiS : i ∉ S := by
      intro hiS
      exact hi' (Finset.mem_insert_of_mem hiS)
    have huCS : ∀ x, 0 ≤ C_S S u x := C_S_nonneg (ι := ι) (S := S) hu
    have hCS : C_S (insert j S) u = C₁ j (C_S S u) := by
      simp only [hj, not_false_eq_true, C_insert]
    calc
      avg (entCond (ι := ι) i (C_S (insert j S) u))
          = avg (entCond (ι := ι) i (C₁ j (C_S S u))) := by simp only [hCS]
      _ ≤ avg (entCond (ι := ι) i (C_S S u)) := by
            simpa using (avg_entCond_C₁_le (ι := ι) (i := i) (j := j) huCS)
      _ ≤ avg (entCond (ι := ι) i u) := IH hiS

/-! ### Entropy tensorization -/

/-- **Entropy tensorization**: for nonnegative `u` on the cube,
`Ent(u) ≤ ∑_i avg(Ent_i u)`. -/
theorem Ent_le_sum_entCond (u : Ω ι → ℝ) (hu : ∀ x, 0 ≤ u x) :
    Ent (ι := ι) u ≤ ∑ i : ι, avg (entCond (ι := ι) i u) := by
  classical
  -- Inductively condition on an increasing set `S` of coordinates.
  have step :
      ∀ S : Finset ι, Ent (ι := ι) u ≤ Ent (ι := ι) (C_S S u) + ∑ i ∈ S, avg (entCond (ι := ι) i u) := by
    intro S
    refine S.induction_on ?h0 ?hstep
    · simp
    · intro i S hi IH
      have hiS : i ∉ S := hi
      -- Decompose `Ent(C_S S u)` along `i`.
      have hdec := Ent_decomp_C₁ (ι := ι) (i := i) (u := C_S S u)
      have hCS : C_S (insert i S) u = C₁ i (C_S S u) := by
        simp only [hi, not_false_eq_true, C_insert]
      have hbnd :
          avg (entCond (ι := ι) i (C_S S u)) ≤ avg (entCond (ι := ι) i u) := by
        exact avg_entCond_C_S_le (ι := ι) (i := i) (S := S) hiS hu
      have :
          Ent (ι := ι) u
            ≤ Ent (ι := ι) (C_S (insert i S) u)
              + avg (entCond (ι := ι) i u)
              + ∑ j ∈ S, avg (entCond (ι := ι) j u) := by
        have IH' := IH
        -- `Ent(C_S S u) = Ent(C_S (insert i S) u) + avg(entCond i (C_S S u))`
        have hdec' :
            Ent (ι := ι) (C_S S u)
              = Ent (ι := ι) (C_S (insert i S) u) + avg (entCond (ι := ι) i (C_S S u)) := by
          simpa [hCS] using hdec
        nlinarith [IH', hdec', hbnd]
      simpa [Finset.sum_insert, hi, add_assoc, add_left_comm, add_comm] using this
  -- Apply the step with `S = univ` and use `C_univ_const` to kill `Ent(C_univ u)`.
  have hfinal := step (Finset.univ : Finset ι)
  have hconst : Ent (ι := ι) (C_S (Finset.univ : Finset ι) u) = 0 := by
    -- `C_S univ u` is the constant `avg u` (`C_univ_const`).
    simp only [C_univ_const, Ent_const]
  simpa [hconst] using hfinal

end
end Boolean.Cube
