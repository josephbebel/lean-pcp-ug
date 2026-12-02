import Mathlib.Analysis.Real.Sqrt
import Gaussian.Perimeter.Basic
open Finset

/-!
# Explicit ℓ2 estimates on `Fin n → ℝ`

This file collects lemmas about the explicit Euclidean norm `l2Norm` used in the Gaussian BV and
perimeter files (the default `Norm` on `Fin n → ℝ` is the sup norm): the triangle and reverse
triangle inequalities, the dual characterization `‖v‖₂ = sSup {∑ vᵢ wᵢ | ‖w‖₂ ≤ 1}`, and the
comparison `‖v‖₂ ≤ ‖v‖₁`. They are kept apart from the finite-perimeter definitions so that they
can be imported without the Gauss–Green development.
-/

namespace Gaussian

open scoped BigOperators

open Real

noncomputable section

variable {n : ℕ}

namespace BV

/-- Normalize a vector to the explicit ℓ2 unit ball (`0` when the norm is `0`). -/
def l2Unit (v : Fin n → ℝ) : Fin n → ℝ :=
  if _ : l2Norm (n := n) v = 0 then 0 else (l2Norm (n := n) v)⁻¹ • v

lemma measurable_l2Unit : Measurable (l2Unit (n := n)) := by
  classical
  refine Measurable.ite ?_ measurable_const ?_
  · exact _root_.measurableSet_eq_fun (measurable_l2Norm (n := n)) measurable_const
  · have hInv : Measurable fun v : Fin n → ℝ => (l2Norm (n := n) v)⁻¹ :=
      (measurable_l2Norm (n := n)).inv
    change Measurable ((fun v : Fin n → ℝ => (l2Norm (n := n) v)⁻¹) •
      (fun v : Fin n → ℝ => v))
    exact hInv.smul measurable_id

lemma coord_eq_zero_of_l2Norm_eq_zero {v : Fin n → ℝ}
    (hv : l2Norm (n := n) v = 0) (i : Fin n) :
    v i = 0 := by
  have hcoord : |v i| ≤ l2Norm (n := n) v := abs_coord_le_l2Norm (n := n) v i
  have : |v i| = 0 := by
    apply le_antisymm
    · simpa [hv] using hcoord
    · exact abs_nonneg (v i)
  exact abs_eq_zero.mp this

lemma l2Norm_l2Unit_le_one (v : Fin n → ℝ) :
    l2Norm (n := n) (l2Unit (n := n) v) ≤ 1 := by
  classical
  by_cases hv : l2Norm (n := n) v = 0
  · have hvzero : v = 0 := by
      funext i
      have hcoord : |v i| ≤ l2Norm (n := n) v := abs_coord_le_l2Norm (n := n) v i
      have : |v i| = 0 := by
        apply le_antisymm
        · simpa [hv] using hcoord
        · exact abs_nonneg (v i)
      exact abs_eq_zero.mp this
    subst hvzero
    simp [l2Unit, l2Norm]
  · have hvpos : 0 < l2Norm (n := n) v := by
      exact lt_of_le_of_ne (by simp [l2Norm]) (Ne.symm hv)
    have hnorm :
        l2Norm (n := n) ((l2Norm (n := n) v)⁻¹ • v) = 1 := by
      calc
        l2Norm (n := n) ((l2Norm (n := n) v)⁻¹ • v)
            = |(l2Norm (n := n) v)⁻¹| * l2Norm (n := n) v := by
                simpa using
                  (l2Norm_smul (n := n) (c := (l2Norm (n := n) v)⁻¹) (v := v))
        _ = (l2Norm (n := n) v)⁻¹ * l2Norm (n := n) v := by
              simp [abs_of_pos (inv_pos.2 hvpos)]
        _ = 1 := by
              field_simp [ne_of_gt hvpos]
    simp [l2Unit, hv, hnorm]

lemma l2Norm_l2Unit_eq_one_of_ne_zero {v : Fin n → ℝ}
    (hv : l2Norm (n := n) v ≠ 0) :
    l2Norm (n := n) (l2Unit (n := n) v) = 1 := by
  have hvpos : 0 < l2Norm (n := n) v := by
    exact lt_of_le_of_ne (by simp [l2Norm]) (Ne.symm hv)
  calc
    l2Norm (n := n) (l2Unit (n := n) v)
        = l2Norm (n := n) ((l2Norm (n := n) v)⁻¹ • v) := by
            simp [l2Unit, hv]
    _ = |(l2Norm (n := n) v)⁻¹| * l2Norm (n := n) v := by
          simpa using (l2Norm_smul (n := n) (c := (l2Norm (n := n) v)⁻¹) (v := v))
    _ = (l2Norm (n := n) v)⁻¹ * l2Norm (n := n) v := by
          simp [abs_of_pos (inv_pos.2 hvpos)]
    _ = 1 := by
          field_simp [ne_of_gt hvpos]

lemma sum_mul_l2Unit_eq_l2Norm (v : Fin n → ℝ) :
    (∑ i : Fin n, v i * (l2Unit (n := n) v i)) = l2Norm (n := n) v := by
  classical
  by_cases hv : l2Norm (n := n) v = 0
  · have : v = 0 := by
      funext i
      have hcoord : |v i| ≤ l2Norm (n := n) v := abs_coord_le_l2Norm (n := n) v i
      have : |v i| = 0 := by
        apply le_antisymm
        · simpa [hv] using hcoord
        · exact abs_nonneg (v i)
      exact abs_eq_zero.mp this
    subst this
    simp [l2Unit, l2Norm]
  · have hvpos : 0 < l2Norm (n := n) v := by
      exact lt_of_le_of_ne (by simp [l2Norm]) (Ne.symm hv)
    have hsum :
        (∑ i : Fin n, v i * ((l2Norm (n := n) v)⁻¹ • v) i) =
          (l2Norm (n := n) v)⁻¹ * (∑ i : Fin n, (v i) ^ 2) := by
      simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_comm, pow_two]
    have hsq :
        (l2Norm (n := n) v) ^ 2 = (∑ i : Fin n, (v i) ^ 2) := by
      have hS0 : 0 ≤ ∑ i : Fin n, (v i) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      simp [l2Norm, Real.sq_sqrt hS0]
    calc
      (∑ i : Fin n, v i * (l2Unit (n := n) v i))
          = (∑ i : Fin n, v i * ((l2Norm (n := n) v)⁻¹ • v) i) := by
              simp [l2Unit, hv]
      _ = (l2Norm (n := n) v)⁻¹ * (∑ i : Fin n, (v i) ^ 2) := hsum
      _ = (l2Norm (n := n) v)⁻¹ * ((l2Norm (n := n) v) ^ 2) := by simp [hsq]
      _ = l2Norm (n := n) v := by
            field_simp [ne_of_gt hvpos]

/-- The set `{∑ i, vᵢ wᵢ | ‖w‖₂ ≤ 1}` of pairings of `v` with vectors in the closed ℓ2 unit
ball; its supremum is `l2Norm v` (`l2Norm_eq_sSup_l2DualSet`). -/
def l2DualSet (v : Fin n → ℝ) : Set ℝ :=
  {t | ∃ w : Fin n → ℝ, l2Norm (n := n) w ≤ 1 ∧ t = ∑ i : Fin n, v i * w i}

lemma sSup_l2DualSet_le_of_forall
    (v : Fin n → ℝ) (C : ℝ)
    (h : ∀ w : Fin n → ℝ, l2Norm (n := n) w ≤ 1 → (∑ i : Fin n, v i * w i) ≤ C) :
    sSup (l2DualSet (n := n) v) ≤ C := by
  classical
  -- Use `csSup_le` since `ℝ` is only conditionally complete.
  refine csSup_le ?_ ?_
  · -- nonempty (`w = 0` gives `t = 0`)
    refine ⟨0, ?_⟩
    refine ⟨0, ?_, ?_⟩
    · simp [l2Norm]
    · simp
  · intro t ht
    rcases ht with ⟨w, hw, rfl⟩
    exact h w hw

lemma sSup_l2DualSet_le_of_forall_abs
    (v : Fin n → ℝ) (C : ℝ)
    (h : ∀ w : Fin n → ℝ, l2Norm (n := n) w ≤ 1 → |∑ i : Fin n, v i * w i| ≤ C) :
    sSup (l2DualSet (n := n) v) ≤ C := by
  refine sSup_l2DualSet_le_of_forall (n := n) (v := v) (C := C) ?_
  intro w hw
  have := h w hw
  exact (le_abs_self _).trans this

lemma abs_sum_mul_le_l2Norm_mul_l2Norm (v w : Fin n → ℝ) :
    |∑ i : Fin n, v i * w i| ≤ l2Norm (n := n) v * l2Norm (n := n) w := by
  classical
  -- Triangle inequality, then Cauchy–Schwarz on absolute values.
  have htri :
      |∑ i : Fin n, v i * w i| ≤ ∑ i : Fin n, |v i * w i| := by
    simpa using
      (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => v i * w i))
  have habs : ∑ i : Fin n, |v i * w i| = ∑ i : Fin n, |v i| * |w i| := by
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [abs_mul]
  have hcs :
      ∑ i : Fin n, |v i| * |w i| ≤
        √(∑ i : Fin n, (|v i|) ^ 2) * √(∑ i : Fin n, (|w i|) ^ 2) := by
    simpa using
      (Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => |v i|) (g := fun i : Fin n => |w i|))
  calc
    |∑ i : Fin n, v i * w i|
        ≤ ∑ i : Fin n, |v i * w i| := htri
    _ = ∑ i : Fin n, |v i| * |w i| := habs
    _ ≤ √(∑ i : Fin n, (|v i|) ^ 2) * √(∑ i : Fin n, (|w i|) ^ 2) := hcs
    _ = l2Norm (n := n) v * l2Norm (n := n) w := by
          simp [l2Norm, sq_abs]

lemma abs_sum_mul_le_l2Norm (v w : Fin n → ℝ) (hw : l2Norm (n := n) w ≤ 1) :
    |∑ i : Fin n, v i * w i| ≤ l2Norm (n := n) v := by
  have h :=
    abs_sum_mul_le_l2Norm_mul_l2Norm (n := n) (v := v) (w := w)
  have h0 : 0 ≤ l2Norm (n := n) v := by
    simp [l2Norm]
  calc
    |∑ i : Fin n, v i * w i| ≤ l2Norm (n := n) v * l2Norm (n := n) w := h
    _ ≤ l2Norm (n := n) v * 1 := by
          exact mul_le_mul_of_nonneg_left hw h0
    _ = l2Norm (n := n) v := by simp

lemma l2Norm_add_le (v w : Fin n → ℝ) :
    l2Norm (n := n) (v + w) ≤ l2Norm (n := n) v + l2Norm (n := n) w := by
  classical
  -- This is the Minkowski inequality in finite dimensions, proved via finset Cauchy–Schwarz.
  set A : ℝ := ∑ i : Fin n, (v i) ^ 2
  set B : ℝ := ∑ i : Fin n, (w i) ^ 2
  set C : ℝ := ∑ i : Fin n, v i * w i
  have hA0 : 0 ≤ A := by
    dsimp [A]
    simpa using Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => sq_nonneg (v i))
  have hB0 : 0 ≤ B := by
    dsimp [B]
    simpa using Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => sq_nonneg (w i))
  have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  -- Cauchy–Schwarz: `C^2 ≤ A*B`.
  have hcs : C ^ 2 ≤ A * B := by
    simpa [A, B, C, Finset.sum_mul_sq_le_sq_mul_sq, pow_two] using
      (Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n))) (f := v) (g := w))
  have hC : C ≤ Real.sqrt A * Real.sqrt B := by
    have habs : |C| ≤ Real.sqrt (A * B) := by
      have hsq : C ^ 2 ≤ (Real.sqrt (A * B)) ^ 2 := by
        simpa [Real.sq_sqrt hAB0] using hcs
      exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have : C ≤ Real.sqrt (A * B) := (le_abs_self C).trans habs
    simpa using (this.trans_eq (Real.sqrt_mul hA0 B))
  have hsum :
      (∑ i : Fin n, (v i + w i) ^ 2) = A + B + 2 * C := by
    have hterm : ∀ i : Fin n, (v i + w i) ^ 2 = (v i) ^ 2 + (w i) ^ 2 + 2 * (v i * w i) := by
      intro i
      ring
    calc
      (∑ i : Fin n, (v i + w i) ^ 2)
          = ∑ i : Fin n, ((v i) ^ 2 + (w i) ^ 2 + 2 * (v i * w i)) := by
              simp [hterm]
      _ = (∑ i : Fin n, (v i) ^ 2) + (∑ i : Fin n, (w i) ^ 2) + 2 * (∑ i : Fin n, v i * w i) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_comm,
                add_assoc]
      _ = A + B + 2 * C := by
              simp [A, B, C]
  have hRHS0 : 0 ≤ Real.sqrt A + Real.sqrt B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsqrt : Real.sqrt (∑ i : Fin n, (v i + w i) ^ 2) ≤ Real.sqrt A + Real.sqrt B := by
    refine (Real.sqrt_le_iff).2 ?_
    constructor
    · exact hRHS0
    · -- `(√A + √B)² = A + B + 2√A√B` bounds `A + B + 2C`.
      have : (∑ i : Fin n, (v i + w i) ^ 2) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
        have : A + B + 2 * C ≤ A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
          nlinarith [hC]
        have hs : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
          ring_nf
          simp [pow_two, Real.mul_self_sqrt hA0, Real.mul_self_sqrt hB0,
            mul_comm, add_left_comm, add_comm]
        simpa [hsum, hs] using this
      simpa using this
  simpa [l2Norm, A, B, add_comm, add_left_comm, add_assoc] using hsqrt

lemma l2Norm_sub_ge_l2Norm_sub_l2Norm (v w : Fin n → ℝ) :
    l2Norm (n := n) (v - w) ≥ l2Norm (n := n) v - l2Norm (n := n) w := by
  -- Reverse triangle inequality from Minkowski:
  -- `‖v‖₂ = ‖(v-w)+w‖₂ ≤ ‖v-w‖₂ + ‖w‖₂`.
  have h := l2Norm_add_le (n := n) (v := v - w) (w := w)
  have hv : l2Norm (n := n) v ≤ l2Norm (n := n) (v - w) + l2Norm (n := n) w := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
  linarith

lemma l2Norm_finsetSum_smul_le
    {ι : Type*} (t : Finset ι) (s : ι → ℝ) (c : ι → Fin n → ℝ) :
    l2Norm (n := n) (∑ i ∈ t, (s i) • (c i)) ≤ ∑ i ∈ t, |s i| * l2Norm (n := n) (c i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [l2Norm]
  · intro i t hi ht
    -- Split off `i` and use Minkowski + the IH.
    have h1 :
        l2Norm (n := n) ((s i) • (c i) + (∑ j ∈ t, (s j) • (c j))) ≤
          l2Norm (n := n) ((s i) • (c i)) + l2Norm (n := n) (∑ j ∈ t, (s j) • (c j)) := by
      simpa using (l2Norm_add_le (n := n) (v := (s i) • (c i)) (w := (∑ j ∈ t, (s j) • (c j))))
    have h2 :
        l2Norm (n := n) ((s i) • (c i)) + l2Norm (n := n) (∑ j ∈ t, (s j) • (c j)) ≤
          (|s i| * l2Norm (n := n) (c i)) + ∑ j ∈ t, |s j| * l2Norm (n := n) (c j) := by
      have hs : l2Norm (n := n) ((s i) • (c i)) = |s i| * l2Norm (n := n) (c i) := by
        simpa using (l2Norm_smul (n := n) (c := s i) (v := c i))
      nlinarith [ht, hs]
    simpa [Finset.sum_insert hi, add_assoc, add_left_comm, add_comm, Finset.sum_add_distrib] using
      le_trans h1 h2

lemma exists_vector_l2Norm_le_one_eq_l2Norm (v : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, l2Norm (n := n) w ≤ 1 ∧ (∑ i : Fin n, v i * w i) = l2Norm (n := n) v := by
  classical
  by_cases hv0 : l2Norm (n := n) v = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [l2Norm]
    · have : v = 0 := by
        -- `l2Norm v = 0` forces all coordinates to be `0`, by `abs_coord_le_l2Norm`.
        funext i
        have : |v i| ≤ l2Norm (n := n) v := abs_coord_le_l2Norm (n := n) v i
        have : |v i| ≤ 0 := by simpa [hv0] using this
        have : v i = 0 := by
          have habs : |v i| = 0 := le_antisymm this (abs_nonneg _)
          simpa using abs_eq_zero.mp habs
        simp [this]
      subst this
      simp [l2Norm]
  · -- Choose `w = v / ‖v‖₂`.
    let w : Fin n → ℝ := (l2Norm (n := n) v)⁻¹ • v
    have hw1 : l2Norm (n := n) w ≤ 1 := by
      have hvpos : 0 < l2Norm (n := n) v :=
        lt_of_le_of_ne (by simp [l2Norm]) (Ne.symm hv0)
      have : l2Norm (n := n) w = |(l2Norm (n := n) v)⁻¹| * l2Norm (n := n) v := by
        simpa [w] using (l2Norm_smul (n := n) (c := (l2Norm (n := n) v)⁻¹) (v := v))
      have hinv : |(l2Norm (n := n) v)⁻¹| = (l2Norm (n := n) v)⁻¹ := by
        simp [abs_of_pos (inv_pos.2 hvpos)]
      calc
        l2Norm (n := n) w
            = (l2Norm (n := n) v)⁻¹ * l2Norm (n := n) v := by simp [this, hinv]
        _ = 1 := by simpa [mul_assoc] using (inv_mul_cancel₀ (a := l2Norm (n := n) v) hv0)
        _ ≤ 1 := le_rfl
    have hdot :
        (∑ i : Fin n, v i * w i) = l2Norm (n := n) v := by
      have hvpos : 0 < l2Norm (n := n) v :=
        lt_of_le_of_ne (by simp [l2Norm]) (Ne.symm hv0)
      -- `∑ v_i (v_i / ‖v‖₂) = ‖v‖₂⁻¹ ∑ v_i²`
      have :
          (∑ i : Fin n, v i * w i) =
            (l2Norm (n := n) v)⁻¹ * (∑ i : Fin n, (v i) ^ 2) := by
        simp [w, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_comm,
          pow_two]
      have hsq : l2Norm (n := n) v ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
        have hS0 : 0 ≤ ∑ i : Fin n, (v i) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        simp [l2Norm, Real.sq_sqrt hS0]
      calc
        (∑ i : Fin n, v i * w i)
            = (l2Norm (n := n) v)⁻¹ * (∑ i : Fin n, (v i) ^ 2) := this
        _ = (l2Norm (n := n) v)⁻¹ * (l2Norm (n := n) v ^ 2) := by simp [hsq]
        _ = l2Norm (n := n) v := by
              field_simp [hv0]
    exact ⟨w, hw1, hdot⟩

/-- Dual characterization of the Euclidean norm: `‖v‖₂ = sSup {∑ i, vᵢ wᵢ | ‖w‖₂ ≤ 1}`. -/
lemma l2Norm_eq_sSup_l2DualSet (v : Fin n → ℝ) :
    l2Norm (n := n) v = sSup (l2DualSet (n := n) v) := by
  classical
  have hne : (l2DualSet (n := n) v).Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨0, ?_, by simp⟩
    simp [l2Norm]
  have hbdd : BddAbove (l2DualSet (n := n) v) := by
    refine ⟨l2Norm (n := n) v, ?_⟩
    intro t ht
    rcases ht with ⟨w, hw, rfl⟩
    have hle : |∑ i : Fin n, v i * w i| ≤ l2Norm (n := n) v :=
      abs_sum_mul_le_l2Norm (n := n) (v := v) (w := w) hw
    exact (le_abs_self _).trans hle
  -- Upper bound: every element of the dual set is ≤ `‖v‖₂`.
  have h_upper : sSup (l2DualSet (n := n) v) ≤ l2Norm (n := n) v := by
    refine csSup_le hne ?_
    intro t ht
    rcases ht with ⟨w, hw, rfl⟩
    have hle : |∑ i : Fin n, v i * w i| ≤ l2Norm (n := n) v :=
      abs_sum_mul_le_l2Norm (n := n) (v := v) (w := w) hw
    exact (le_abs_self _).trans hle
  -- Lower bound: the set contains `‖v‖₂` (take `w = v/‖v‖₂`).
  have h_lower : l2Norm (n := n) v ≤ sSup (l2DualSet (n := n) v) := by
    rcases exists_vector_l2Norm_le_one_eq_l2Norm (n := n) (v := v) with ⟨w, hw, hwEq⟩
    have hwMem : (∑ i : Fin n, v i * w i) ∈ l2DualSet (n := n) v := ⟨w, hw, rfl⟩
    have hle : (∑ i : Fin n, v i * w i) ≤ sSup (l2DualSet (n := n) v) :=
      le_csSup hbdd hwMem
    simpa [hwEq] using hle
  exact le_antisymm h_lower h_upper

lemma sqrt_sum_sq_eq_sSup_l2DualSet (v : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, (v i) ^ 2) = sSup (l2DualSet (n := n) v) := by
  simpa [l2Norm] using (l2Norm_eq_sSup_l2DualSet (n := n) v)

/-- If a set `t` is dense in the ℓ2-unit ball, and `|∑ i, u i * w i| ≤ 1` holds for all `w ∈ t`,
then `‖u‖₂ ≤ 1`. -/
theorem l2Norm_le_one_of_forall_abs_sum_mul_le_one_of_dense
    (u : Fin n → ℝ) (t : Set (Fin n → ℝ))
    (h_dense : {w | l2Norm (n := n) w ≤ 1} ⊆ closure t)
    (hbound : ∀ w : Fin n → ℝ, w ∈ t → |∑ i : Fin n, u i * w i| ≤ (1 : ℝ)) :
    l2Norm (n := n) u ≤ 1 := by
  classical
  -- For fixed `u`, the set `{w | |⟪u,w⟫| ≤ 1}` is closed by continuity.
  let φ : (Fin n → ℝ) → ℝ := fun w => ∑ i : Fin n, u i * w i
  have hcont : Continuous φ := by
    refine continuous_finsetSum (s := (Finset.univ : Finset (Fin n))) ?_
    intro i _hi
    exact continuous_const.mul (continuous_apply i)
  have hclosed : IsClosed {w : Fin n → ℝ | |φ w| ≤ (1 : ℝ)} := by
    have hclosed' : IsClosed {r : ℝ | |r| ≤ (1 : ℝ)} :=
      isClosed_le continuous_abs continuous_const
    simpa [Set.preimage] using hclosed'.preimage (continuous_abs.comp hcont)

  have ht_subset : t ⊆ {w : Fin n → ℝ | |φ w| ≤ (1 : ℝ)} := by
    intro w hw
    simpa [φ] using hbound w hw
  have hunit_subset :
      {w : Fin n → ℝ | l2Norm (n := n) w ≤ 1} ⊆ {w : Fin n → ℝ | |φ w| ≤ (1 : ℝ)} := by
    intro w hw
    have : w ∈ closure t := h_dense hw
    have : w ∈ closure {w : Fin n → ℝ | |φ w| ≤ (1 : ℝ)} :=
      closure_mono ht_subset this
    simpa [hclosed.closure_eq] using this

  have hsSup_le : sSup (l2DualSet (n := n) u) ≤ (1 : ℝ) := by
    refine sSup_l2DualSet_le_of_forall_abs (n := n) (v := u) (C := (1 : ℝ)) ?_
    intro a ha
    have : |φ a| ≤ (1 : ℝ) := by
      have := hunit_subset (by simpa using ha)
      simpa [φ] using this
    simpa [φ, mul_comm] using this
  simpa [l2Norm_eq_sSup_l2DualSet (n := n) u] using hsSup_le

lemma l2Norm_le_sqrt_card_mul_of_abs_le (v : Fin n → ℝ) (C : ℝ) (hC : ∀ i : Fin n, |v i| ≤ C) :
    l2Norm (n := n) v ≤ Real.sqrt n * C := by
  classical
  cases n with
  | zero =>
      simp [l2Norm]
  | succ n =>
      have hC0 : 0 ≤ C := le_trans (abs_nonneg (v 0)) (hC 0)
      by_cases hCeq : C = 0
      · subst hCeq
        have hv0 : v = 0 := by
          funext i
          have : |v i| = 0 := le_antisymm (hC i) (abs_nonneg _)
          exact abs_eq_zero.mp this
        subst hv0
        simp [l2Norm]
      · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCeq)
        let u : Fin (Nat.succ n) → ℝ := (C⁻¹ : ℝ) • v
        have hu : ∀ i : Fin (Nat.succ n), |u i| ≤ (1 : ℝ) := by
          intro i
          have hCinv : 0 ≤ (C⁻¹ : ℝ) := le_of_lt (inv_pos.2 hCpos)
          have : |(C⁻¹ : ℝ) * v i| ≤ (C⁻¹ : ℝ) * C := by
            calc
              |(C⁻¹ : ℝ) * v i| = (C⁻¹ : ℝ) * |v i| := by
                simp [abs_mul, abs_of_nonneg hCinv]
              _ ≤ (C⁻¹ : ℝ) * C := mul_le_mul_of_nonneg_left (hC i) hCinv
          simpa [u, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hCeq, mul_assoc] using this
        have hl2u : l2Norm (n := Nat.succ n) u ≤ Real.sqrt (Nat.succ n) := by
          simpa [l2Norm, pow_two] using
            (l2Norm_le_sqrt_card_of_abs_le_one (n := Nat.succ n) (v := u) (by simpa using hu))
        have hscale : v = (C : ℝ) • u := by
          funext i
          have : v i = C * (C⁻¹ * v i) := by
            calc
              v i = (1 : ℝ) * v i := by simp
              _ = (C * C⁻¹) * v i := by simp [mul_inv_cancel₀ hCeq]
              _ = C * (C⁻¹ * v i) := by ring
          simpa [u, Pi.smul_apply, smul_eq_mul, mul_assoc] using this
        -- `l2Norm v = C * l2Norm u` (since `C ≥ 0`)
        calc
          l2Norm (n := Nat.succ n) v = l2Norm (n := Nat.succ n) ((C : ℝ) • u) := by
            simp [hscale]
          _ = |C| * l2Norm (n := Nat.succ n) u := by
            simpa using (l2Norm_smul (n := Nat.succ n) (c := C) (v := u))
          _ = C * l2Norm (n := Nat.succ n) u := by simp [abs_of_nonneg hC0]
          _ ≤ C * Real.sqrt (Nat.succ n) := mul_le_mul_of_nonneg_left hl2u hC0
          _ = Real.sqrt (Nat.succ n) * C := by ring

lemma l2Norm_le_sum_abs (v : Fin n → ℝ) :
    l2Norm (n := n) v ≤ ∑ i : Fin n, |v i| := by
  classical
  -- Compare via `sqrt`: show `∑ v_i^2 ≤ (∑ |v_i|)^2`.
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, |v i| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hs0 : 0 ≤ ∑ i : Fin n, (v i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hle_sq : (∑ i : Fin n, (v i) ^ 2) ≤ (∑ i : Fin n, |v i|) ^ 2 := by
    -- `∑ v_i^2 = ∑ |v_i|^2` and `∑ a_i^2 ≤ (∑ a_i)^2` for `a_i ≥ 0`.
    have habs_sq : (∑ i : Fin n, (v i) ^ 2) = ∑ i : Fin n, (|v i|) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [sq_abs]
    -- `(∑ a_i)^2 = ∑_i ∑_j a_i a_j` dominates `∑ a_i^2`.
    let a : Fin n → ℝ := fun i => |v i|
    have ha0 : ∀ i, 0 ≤ a i := fun _ => abs_nonneg _
    have hterm_le (i : Fin n) :
        a i * a i ≤ ∑ j : Fin n, a i * a j := by
      have hmem : i ∈ (Finset.univ : Finset (Fin n)) := by simp
      have hnonneg : ∀ j : Fin n, 0 ≤ a i * a j := by
        intro j
        exact mul_nonneg (ha0 i) (ha0 j)
      simpa using
        (Finset.single_le_sum (f := fun j : Fin n => a i * a j)
          (by intro j hj; exact hnonneg j) hmem)
    have hsum_le :
        (∑ i : Fin n, a i * a i) ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact hterm_le i
    have hdouble :
        (∑ i : Fin n, ∑ j : Fin n, a i * a j) = (∑ i : Fin n, a i) * (∑ j : Fin n, a j) := by
      simp [Finset.sum_mul_sum]
    have :
        (∑ i : Fin n, (a i) ^ 2) ≤ (∑ i : Fin n, a i) ^ 2 := by
      calc
        (∑ i : Fin n, (a i) ^ 2) = ∑ i : Fin n, a i * a i := by simp [pow_two]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j := hsum_le
        _ = (∑ i : Fin n, a i) * (∑ j : Fin n, a j) := hdouble
        _ = (∑ i : Fin n, a i) ^ 2 := by simp [pow_two]
    simpa [a, habs_sq] using this
  have hsqrt : Real.sqrt (∑ i : Fin n, (v i) ^ 2) ≤ Real.sqrt ((∑ i : Fin n, |v i|) ^ 2) :=
    Real.sqrt_le_sqrt hle_sq
  have hsqrt_rhs : Real.sqrt ((∑ i : Fin n, |v i|) ^ 2) = ∑ i : Fin n, |v i| := by
    simp only [sqrt_sq_eq_abs, abs_of_nonneg hsum_nonneg]
  simpa [l2Norm, hsqrt_rhs] using hsqrt

/-- A near-maximizer for the ℓ2 dual characterization: for any `ε > 0`, there exists a direction
`w` with `‖w‖₂ ≤ 1` such that `∑ vᵢ wᵢ` is within `ε` of `sSup (l2DualSet v)`. -/
lemma exists_l2DualSet_near_sSup
    (v : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin n → ℝ, l2Norm (n := n) w ≤ 1 ∧
      sSup (l2DualSet (n := n) v) - ε < ∑ i : Fin n, v i * w i := by
  classical
  have hne : (l2DualSet (n := n) v).Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨0, ?_, ?_⟩
    · simp only [l2Norm, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, sqrt_zero,
        zero_le_one]
    · simp only [Pi.zero_apply, mul_zero, sum_const_zero]
  have hbdd : BddAbove (l2DualSet (n := n) v) := by
    refine ⟨l2Norm (n := n) v, ?_⟩
    intro t ht
    rcases ht with ⟨w, hw, rfl⟩
    -- Cauchy–Schwarz gives the bound.
    have h := abs_sum_mul_le_l2Norm (n := n) (v := v) (w := w) hw
    exact (le_abs_self _).trans h
  have hlt : sSup (l2DualSet (n := n) v) - ε < sSup (l2DualSet (n := n) v) := by linarith
  rcases exists_lt_of_lt_csSup (s := l2DualSet (n := n) v) hne hlt with ⟨t, ht, htlt⟩
  rcases ht with ⟨w, hw, rfl⟩
  exact ⟨w, hw, htlt⟩

end BV

end

end Gaussian
