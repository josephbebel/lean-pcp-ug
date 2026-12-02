import PCP.DHK.Filler.CoordinateSection
import PCP.DHK.Filler.HomogeneousRandom
import PCP.DHK.SubspaceAgreement.LinearFunctionalCount

/-!
# Homogeneous random fillers from the coordinate section

This file applies the homogeneous random-filler construction over an orbit section
(`exists_homogeneousHadamardFillerData_of_orbit_field_budget`) to the section of `F^m` given by
the vectors whose first nonzero coordinate is `1` (`CoordinateDirection F m`). The resulting
filler is homogeneous by construction. With `a = √(m log |F| / N)`, where `N` is the number of
projective directions, it agrees with every linear function on at most a
`1 / |F^m| + 1 / |F| + a` fraction, and with at most `1 / |F^m| + 1 / |F| + 1 / √|F|` when
`m |F| log |F| ≤ N`. The lower bound on `N` is proved in `PCP.DHK.Filler.CoordinateSize`.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

open scoped BigOperators

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
variable [Fintype (HadAmbient F m →ₗ[F] F)]

omit [Fintype F] [DecidableEq F] [Fintype (HadAmbient F m →ₗ[F] F)] in
/-- For `0 < m` there is at least one coordinate direction in `F^m`. -/
theorem coordinateDirection_nonempty_of_pos (hm : 0 < m) :
    Nonempty (CoordinateDirection F m) := by
  classical
  let i : Fin m := ⟨0, hm⟩
  refine ⟨
    { point := fun j => if j = i then (1 : F) else 0
      first := i
      first_eq_one := by simp [i]
      zero_of_lt_first := ?_ }⟩
  intro j hj
  have hj_ne : j ≠ i := by
    intro hji
    rw [hji] at hj
    exact (lt_self_iff_false i).mp hj
  simp [hj_ne]

/--
For `a > 0` with `(number of linear functions) · exp(-2a²N) < 1`, where `N` is the number of
coordinate directions, there is a homogeneous filler word whose agreement with every linear
function is at most `1 / |F^m| + (1 / |F| + a)`.
-/
theorem exists_homogeneousHadamardFillerData_of_coordinate_field_budget
    [Fintype (CoordinateDirection F m)]
    [Fintype Fˣ]
    [Nonempty (CoordinateDirection F m)]
    {a : ℝ} (ha : 0 < a)
    (hbudget :
      (Fintype.card (HadAmbient F m →ₗ[F] F) : ℝ) *
          Real.exp (-(2 * a ^ (2 : ℕ) *
            (Fintype.card (CoordinateDirection F m) : ℝ))) < 1) :
    ∃ Fill : HadamardFillerData F m,
      HomogeneousWord Fill.filler ∧
        Fill.agreementBound =
          1 / (Fintype.card (HadAmbient F m) : ℝ) +
            (1 / (Fintype.card F : ℝ) + a) := by
  exact exists_homogeneousHadamardFillerData_of_orbit_field_budget
    (F := F) (m := m)
    (Dir := CoordinateDirection F m)
    (S := coordinateHomogeneousOrbitSection (F := F) (m := m))
    ha hbudget

omit [DecidableEq F] in
/--
For `0 < m` and `a = √(m log |F| / N)`, where `N` is the number of coordinate directions, the
union-bound condition `|F|^m · exp(-2a²N) < 1` holds.
-/
theorem homogeneousCoordinateFiller_sqrtLog_direction_budget_lt_one
    [Fintype (CoordinateDirection F m)]
    [Nonempty (CoordinateDirection F m)]
    (hm : 0 < m) :
    let a : ℝ :=
      Real.sqrt (((m : ℝ) * Real.log (Fintype.card F : ℝ)) /
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (Fintype.card (HadAmbient F m →ₗ[F] F) : ℝ) *
        Real.exp (-(2 * a ^ (2 : ℕ) *
          (Fintype.card (CoordinateDirection F m) : ℝ))) <
      1 := by
  classical
  intro a
  let q : ℝ := Fintype.card F
  let N : ℝ := Fintype.card (CoordinateDirection F m)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hq_one : 1 < q := by
    dsimp [q]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hlog_pos : 0 < Real.log q := Real.log_pos hq_one
  have hm_pos : 0 < (m : ℝ) := by
    exact_mod_cast hm
  have hN_pos : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have harg_nonneg : 0 ≤ ((m : ℝ) * Real.log q) / N := by
    positivity
  have ha_sq : a ^ (2 : ℕ) = ((m : ℝ) * Real.log q) / N := by
    dsimp [a, q, N]
    exact Real.sq_sqrt harg_nonneg
  have hcard_linear :
      (Fintype.card (HadAmbient F m →ₗ[F] F) : ℝ) = q ^ m := by
    dsimp [q]
    norm_num [card_linearFunctional_eq_field_pow (F := F) (m := m)]
  have hqpow_exp : q ^ m = Real.exp ((m : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul]
    rw [Real.exp_log hq_pos]
  have hexpArg :
      -(2 * a ^ (2 : ℕ) * N) = -(2 * ((m : ℝ) * Real.log q)) := by
    rw [ha_sq]
    field_simp [hN_ne]
  rw [hcard_linear, hqpow_exp, hexpArg, ← Real.exp_add]
  have hsum :
      (m : ℝ) * Real.log q + -(2 * ((m : ℝ) * Real.log q)) =
        -((m : ℝ) * Real.log q) := by
    ring
  rw [hsum]
  exact Real.exp_lt_one_iff.mpr (by nlinarith)

/--
For `0 < m` there is a homogeneous filler word whose agreement with every linear function is at
most `1 / |F^m| + (1 / |F| + √(m log |F| / N))`, where `N` is the number of coordinate
directions.
-/
theorem exists_homogeneousHadamardFillerData_of_coordinate_sqrtLog_direction
    [Fintype (CoordinateDirection F m)]
    [Fintype Fˣ]
    (hm : 0 < m) :
    ∃ Fill : HadamardFillerData F m,
      HomogeneousWord Fill.filler ∧
        Fill.agreementBound =
          1 / (Fintype.card (HadAmbient F m) : ℝ) +
            (1 / (Fintype.card F : ℝ) +
              Real.sqrt (((m : ℝ) * Real.log (Fintype.card F : ℝ)) /
                (Fintype.card (CoordinateDirection F m) : ℝ))) := by
  classical
  let : Nonempty (CoordinateDirection F m) :=
    coordinateDirection_nonempty_of_pos (F := F) (m := m) hm
  exact exists_homogeneousHadamardFillerData_of_coordinate_field_budget
    (F := F) (m := m)
    (a := Real.sqrt (((m : ℝ) * Real.log (Fintype.card F : ℝ)) /
      (Fintype.card (CoordinateDirection F m) : ℝ)))
    (by
      have hq_one : 1 < (Fintype.card F : ℝ) := by
        exact_mod_cast (Fintype.one_lt_card (α := F))
      have hlog_pos : 0 < Real.log (Fintype.card F : ℝ) :=
        Real.log_pos hq_one
      have hm_pos : 0 < (m : ℝ) := by
        exact_mod_cast hm
      have hN_pos : 0 < (Fintype.card (CoordinateDirection F m) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      positivity)
    (homogeneousCoordinateFiller_sqrtLog_direction_budget_lt_one
      (F := F) (m := m) hm)

/--
For `0 < m` and `m |F| log |F| ≤ N`, where `N` is the number of coordinate directions, there is a
homogeneous filler word whose agreement with every linear function is at most
`1 / |F^m| + (1 / |F| + 1 / √|F|)`.
-/
theorem exists_homogeneousHadamardFillerData_of_coordinate_inv_sqrt_field_card_bound
    [Fintype (CoordinateDirection F m)]
    [Fintype Fˣ]
    (hm : 0 < m)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    ∃ Fill : HadamardFillerData F m,
      HomogeneousWord Fill.filler ∧
        Fill.agreementBound =
          1 / (Fintype.card (HadAmbient F m) : ℝ) +
            (1 / (Fintype.card F : ℝ) +
              1 / Real.sqrt (Fintype.card F : ℝ)) := by
  classical
  let q : ℝ := Fintype.card F
  let N : ℝ := Fintype.card (CoordinateDirection F m)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hN_pos : 0 < N := by
    dsimp [N]
    have : Nonempty (CoordinateDirection F m) :=
      coordinateDirection_nonempty_of_pos (F := F) (m := m) hm
    exact_mod_cast Fintype.card_pos
  have hratio_le : ((m : ℝ) * Real.log q) / N ≤ 1 / q := by
    rw [div_le_iff₀ hN_pos]
    field_simp [ne_of_gt hq_pos]
    simpa [mul_comm, mul_left_comm, mul_assoc, q, N] using hDir
  have hsqrt_le :
      Real.sqrt (((m : ℝ) * Real.log q) / N) ≤ 1 / Real.sqrt q := by
    calc
      Real.sqrt (((m : ℝ) * Real.log q) / N) ≤ Real.sqrt (1 / q) :=
        Real.sqrt_le_sqrt hratio_le
      _ = 1 / Real.sqrt q := by
        rw [Real.sqrt_div zero_le_one q, Real.sqrt_one]
  rcases exists_homogeneousHadamardFillerData_of_coordinate_sqrtLog_direction
      (F := F) (m := m) hm with
    ⟨Fill, hhom, hFill⟩
  refine ⟨
    { filler := Fill.filler
      agreementBound :=
        1 / (Fintype.card (HadAmbient F m) : ℝ) +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ))
      agreement_le := ?_ },
    hhom,
    rfl⟩
  intro L
  have hbase := Fill.agreement_le L
  rw [hFill] at hbase
  dsimp [q, N] at hsqrt_le
  linarith

end HadLintest

end

end PCP.DHK
