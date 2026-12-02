import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PCP.DHK.Filler.CoordinateSection

/-!
# Size bounds for coordinate homogeneous filler directions

The normalized directions of `F^(n+1)` include those whose first coordinate is `1`, one for each
tail in `F^n`. This gives `|F|^n ≤ |CoordinateDirection F (n+1)|`. Combined with elementary
growth estimates, it yields the condition `m |F| log |F| ≤ |CoordinateDirection F m|` needed by
the homogeneous random filler, for every dimension `m ≥ 4`
(`coordinateDirection_budget_of_dimension_ge_four`).
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} [Field F] [DecidableEq F]

/-- The index `j - 1 : Fin n` of a nonzero index `j : Fin (n + 1)`. -/
def coordinateDirectionTailIndex {n : ℕ}
    (j : Fin (n + 1)) (hj : j ≠ 0) : Fin n :=
  ⟨j.val - 1, by
    have hpos : 0 < j.val := by
      by_contra hzero
      have hv : j.val = 0 := Nat.eq_zero_of_not_pos hzero
      apply hj
      ext
      exact hv
    omega⟩

/--
The embedding of `Fin n → F` into the normalized directions of `F^(n+1)` sending a tail `a` to
the vector `(1, a)`, whose first nonzero coordinate is `0`.
-/
def coordinateDirectionFirstZeroEmbedding (F : Type*) [Field F] [DecidableEq F]
    (n : ℕ) :
    (Fin n → F) ↪ CoordinateDirection F (n + 1) where
  toFun := fun a =>
    { point := fun j => if hj : j = 0 then 1 else a (coordinateDirectionTailIndex j hj)
      first := 0
      first_eq_one := by simp
      zero_of_lt_first := by
        intro j hj
        have hv : j.val < (0 : Fin (n + 1)).val := hj
        simp at hv }
  inj' := by
    intro a b h
    funext k
    have hp :=
      congrArg (fun d : CoordinateDirection F (n + 1) => d.point (Fin.succ k)) h
    simpa [coordinateDirectionTailIndex] using hp

/-- `|F|^n ≤ |CoordinateDirection F (n + 1)|`. -/
theorem card_field_pow_le_card_coordinateDirection_succ
    [Fintype F] (n : ℕ) :
    Fintype.card F ^ n ≤ Fintype.card (CoordinateDirection F (n + 1)) := by
  simpa [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_embedding (coordinateDirectionFirstZeroEmbedding F n)

/--
For `0 < m`, if `m |F| log |F| ≤ |F|^(m-1)`, then
`m |F| log |F| ≤ |CoordinateDirection F m|`.
-/
theorem coordinateDirection_budget_of_field_pow_pred
    [Fintype F] {m : ℕ} (hm : 0 < m)
    (hpow :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card F : ℝ) ^ (m - 1)) :
    (m : ℝ) * (Fintype.card F : ℝ) *
        Real.log (Fintype.card F : ℝ) ≤
      (Fintype.card (CoordinateDirection F m) : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨n, rfl⟩
  have hcard_nat :=
    card_field_pow_le_card_coordinateDirection_succ (F := F) n
  have hcard :
      ((Fintype.card F ^ n : ℕ) : ℝ) ≤
        (Fintype.card (CoordinateDirection F (n + 1)) : ℝ) := by
    exact_mod_cast hcard_nat
  have hpow' :
      ((Fintype.card F : ℝ) ^ n) ≤
        (Fintype.card (CoordinateDirection F (n + 1)) : ℝ) := by
    norm_num [Nat.cast_pow] at hcard ⊢
    exact hcard
  have hm_sub : n + 1 - 1 = n := by omega
  rw [hm_sub] at hpow
  exact hpow.trans hpow'

/-- For `m ≥ 6`, `m ≤ 2^(m-3)`. -/
theorem nat_le_two_pow_sub_three (m : ℕ) (hm : 6 ≤ m) :
    m ≤ 2 ^ (m - 3) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n _hn ih =>
      calc
        n + 1 ≤ 2 * n := by omega
        _ ≤ 2 * 2 ^ (n - 3) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1 - 3) := by
          have hn3 : n + 1 - 3 = (n - 3) + 1 := by omega
          rw [hn3, pow_succ]
          ring

/-- If `q ≥ 2` and `m ≥ 6`, then `m ≤ q^(m-3)`. -/
theorem nat_le_base_pow_sub_three {q m : ℕ} (hq : 2 ≤ q) (hm : 6 ≤ m) :
    m ≤ q ^ (m - 3) := by
  exact (nat_le_two_pow_sub_three m hm).trans
    (pow_le_pow_left' hq (m - 3))

/-- For `m ≥ 4`, `m ≤ 2 · 2^(m-3)`. -/
theorem nat_le_two_mul_two_pow_sub_three (m : ℕ) (hm : 4 ≤ m) :
    m ≤ 2 * 2 ^ (m - 3) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n _hn ih =>
      calc
        n + 1 ≤ 2 * n := by omega
        _ ≤ 2 * (2 * 2 ^ (n - 3)) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (n + 1 - 3) := by
          have hn3 : n + 1 - 3 = (n - 3) + 1 := by omega
          rw [hn3, pow_succ]
          ring

/-- If `q ≥ 2` and `m ≥ 4`, then `m ≤ 2 q^(m-3)`. -/
theorem nat_le_two_mul_base_pow_sub_three {q m : ℕ} (hq : 2 ≤ q) (hm : 4 ≤ m) :
    m ≤ 2 * q ^ (m - 3) := by
  exact (nat_le_two_mul_two_pow_sub_three m hm).trans
    (Nat.mul_le_mul_left 2 (pow_le_pow_left' hq (m - 3)))

/-- For natural `q ≥ 2`, `log q ≤ q / 2`. -/
theorem nat_log_le_half_self (q : ℕ) (hq : 2 ≤ q) :
    Real.log (q : ℝ) ≤ (q : ℝ) / 2 := by
  induction q, hq using Nat.le_induction with
  | base =>
      have hlog : Real.log (2 : ℝ) ≤ (2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      norm_num at hlog ⊢
      exact hlog
  | succ n hn ih =>
      have hn_pos_nat : 0 < n := by omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
      have hn_nonzero : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hratio_pos : 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
      have hratio_nonzero : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≠ 0 :=
        ne_of_gt hratio_pos
      have hlog_ratio :
          Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
            (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      have hratio_simpl :
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 = 1 / (n : ℝ) := by
        field_simp [hn_nonzero]
        norm_num
      have hlog_ratio' :
          Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
        rw [hratio_simpl] at hlog_ratio
        exact hlog_ratio
      have hinv_le_half : 1 / (n : ℝ) ≤ 1 / 2 := by
        have hn_two : (2 : ℝ) ≤ n := by exact_mod_cast hn
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn_two
      have hlog_succ :
          Real.log (((n + 1 : ℕ) : ℝ)) =
            Real.log (n : ℝ) +
              Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← Real.log_mul hn_nonzero hratio_nonzero]
        field_simp [hn_nonzero]
      calc
        Real.log (((n + 1 : ℕ) : ℝ)) =
            Real.log (n : ℝ) +
              Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := hlog_succ
        _ ≤ (n : ℝ) / 2 + 1 / (n : ℝ) := by linarith
        _ ≤ (n : ℝ) / 2 + 1 / 2 := by linarith
        _ = ((n + 1 : ℕ) : ℝ) / 2 := by
          norm_num
          ring

omit [DecidableEq F] in
/--
For `m ≥ 6`, `m |F| log |F| ≤ |F|^(m-1)`, using `log q ≤ q`.
-/
theorem field_card_log_budget_le_pow_pred
    [Fintype F] {m : ℕ} (hm : 6 ≤ m) :
    (m : ℝ) * (Fintype.card F : ℝ) *
        Real.log (Fintype.card F : ℝ) ≤
      (Fintype.card F : ℝ) ^ (m - 1) := by
  let qn : ℕ := Fintype.card F
  let q : ℝ := Fintype.card F
  have hq_nat : 2 ≤ qn := by
    dsimp [qn]
    exact Fintype.one_lt_card (α := F)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hlog : Real.log q ≤ q := Real.log_le_self hq_pos.le
  have hnat_m : m ≤ qn ^ (m - 3) :=
    nat_le_base_pow_sub_three hq_nat hm
  have hnat : m * qn ^ 2 ≤ qn ^ (m - 1) := by
    calc
      m * qn ^ 2 ≤ qn ^ (m - 3) * qn ^ 2 :=
        Nat.mul_le_mul_right (qn ^ 2) hnat_m
      _ = qn ^ ((m - 3) + 2) := by rw [← pow_add]
      _ = qn ^ (m - 1) := by
        congr
        omega
  have hreal : (m : ℝ) * q ^ (2 : ℕ) ≤ q ^ (m - 1) := by
    dsimp [q, qn] at hnat ⊢
    exact_mod_cast hnat
  have hmul : q * Real.log q ≤ q * q :=
    mul_le_mul_of_nonneg_left hlog hq_pos.le
  have hleft : (m : ℝ) * (q * Real.log q) ≤ (m : ℝ) * (q * q) :=
    mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg m)
  have hrewrite_left :
      (m : ℝ) * q * Real.log q = (m : ℝ) * (q * Real.log q) := by
    ring
  have hrewrite_right :
      (m : ℝ) * (q * q) = (m : ℝ) * q ^ (2 : ℕ) := by
    ring
  rw [← hrewrite_left, hrewrite_right] at hleft
  exact hleft.trans hreal

omit [DecidableEq F] in
/--
For `m ≥ 4`, `m |F| log |F| ≤ |F|^(m-1)`, using `log q ≤ q / 2`.
-/
theorem field_card_log_budget_le_pow_pred_of_four_le
    [Fintype F] {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * (Fintype.card F : ℝ) *
        Real.log (Fintype.card F : ℝ) ≤
      (Fintype.card F : ℝ) ^ (m - 1) := by
  let qn : ℕ := Fintype.card F
  let q : ℝ := Fintype.card F
  have hq_nat : 2 ≤ qn := by
    dsimp [qn]
    exact Fintype.one_lt_card (α := F)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hlog : Real.log q ≤ q / 2 := by
    dsimp [q, qn]
    exact nat_log_le_half_self (Fintype.card F) hq_nat
  have hnat_m : m ≤ 2 * qn ^ (m - 3) :=
    nat_le_two_mul_base_pow_sub_three hq_nat hm
  have hnat : m * qn ^ 2 ≤ 2 * qn ^ (m - 1) := by
    calc
      m * qn ^ 2 ≤ (2 * qn ^ (m - 3)) * qn ^ 2 :=
        Nat.mul_le_mul_right (qn ^ 2) hnat_m
      _ = 2 * (qn ^ (m - 3) * qn ^ 2) := by ring
      _ = 2 * qn ^ ((m - 3) + 2) := by rw [← pow_add]
      _ = 2 * qn ^ (m - 1) := by
        congr
        omega
  have hreal : (m : ℝ) * q ^ (2 : ℕ) / 2 ≤ q ^ (m - 1) := by
    have hnat_real :
        ((m * qn ^ 2 : ℕ) : ℝ) ≤ ((2 * qn ^ (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    dsimp [q, qn]
    norm_num [Nat.cast_pow] at hnat_real ⊢
    nlinarith
  have hmul : q * Real.log q ≤ q * (q / 2) :=
    mul_le_mul_of_nonneg_left hlog hq_pos.le
  have hleft : (m : ℝ) * (q * Real.log q) ≤ (m : ℝ) * (q * (q / 2)) :=
    mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg m)
  have hrewrite_left :
      (m : ℝ) * q * Real.log q = (m : ℝ) * (q * Real.log q) := by
    ring
  have hrewrite_right :
      (m : ℝ) * (q * (q / 2)) = (m : ℝ) * q ^ (2 : ℕ) / 2 := by
    ring
  rw [← hrewrite_left, hrewrite_right] at hleft
  exact hleft.trans hreal

/--
For `m ≥ 6`, `m |F| log |F| ≤ |CoordinateDirection F m|`.
-/
theorem coordinateDirection_budget_of_dimension_ge_six
    [Fintype F] {m : ℕ} (hm : 6 ≤ m) :
    (m : ℝ) * (Fintype.card F : ℝ) *
        Real.log (Fintype.card F : ℝ) ≤
      (Fintype.card (CoordinateDirection F m) : ℝ) := by
  exact coordinateDirection_budget_of_field_pow_pred
    (F := F) (m := m) (by omega)
    (field_card_log_budget_le_pow_pred (F := F) (m := m) hm)

/--
For `m ≥ 4`, `m |F| log |F| ≤ |CoordinateDirection F m|`: the direction count needed by the
homogeneous coordinate random filler.
-/
theorem coordinateDirection_budget_of_dimension_ge_four
    [Fintype F] {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * (Fintype.card F : ℝ) *
        Real.log (Fintype.card F : ℝ) ≤
      (Fintype.card (CoordinateDirection F m) : ℝ) := by
  exact coordinateDirection_budget_of_field_pow_pred
    (F := F) (m := m) (by omega)
    (field_card_log_budget_le_pow_pred_of_four_le (F := F) (m := m) hm)

end HadLintest

end

end PCP.DHK
