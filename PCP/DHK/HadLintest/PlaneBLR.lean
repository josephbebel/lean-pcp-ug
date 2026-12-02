import PCP.DHK.HadLintest.Linearity
import PCP.LinearAlgebra.LinearFunctionalAgreement
import Codes.ListDecoding.LocalDecoding
import Codes.Hadamard.Basic

/-!
# Plane BLR pairs versus global BLR pairs

For the plane-vs-point linearity test of Moshkovitz–Raz: over a finite field, the pair
`(u 0 • z + u 1 • y, v 0 • z + v 1 • y)` for uniform `z, y ∈ F^m` is uniform on `F^m × F^m` for
each nonsingular `2 × 2` parameter matrix `(u, v)`. A uniform parameter matrix is singular with
probability at most `2 / |F|`, so any event on BLR pairs has probability under the plane sampler
at most its global probability plus `2 / |F|` (`planeBLRPairEventProb_le_global_add_two_div_card`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability PCP.HadLintest Codes

variable {F : Type*} {m : ℕ}

section PlaneDeterminant

variable [Field F]

/-- Determinant of the two plane-parameter rows used by the plane BLR sampler. -/
def planeParamDet (u v : HadPlaneParam F) : F :=
  u 0 * v 1 - u 1 * v 0

/-- For fixed first row `u`, the determinant is a linear functional of `v`. -/
def planeParamDetLinear (u : HadPlaneParam F) : HadPlaneParam F →ₗ[F] F where
  toFun v := planeParamDet u v
  map_add' v w := by
    simp [planeParamDet]
    ring
  map_smul' c v := by
    simp [planeParamDet]
    ring

@[simp]
theorem planeParamDetLinear_apply (u v : HadPlaneParam F) :
    planeParamDetLinear u v = planeParamDet u v := rfl

omit [Field F] in
theorem planeParam_ext_fin_two {u v : HadPlaneParam F}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem planeParamDetLinear_exists_ne_zero_of_left_ne_zero
    {u : HadPlaneParam F} (hu : u ≠ 0) :
    ∃ v : HadPlaneParam F, planeParamDetLinear u v ≠ 0 := by
  classical
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      exact planeParam_ext_fin_two h0 h1
    let v : HadPlaneParam F := fun i => if i = 0 then (1 : F) else 0
    refine ⟨v, ?_⟩
    simp [v, planeParamDet, h0, h1]
  · let v : HadPlaneParam F := fun i => if i = 1 then (1 : F) else 0
    refine ⟨v, ?_⟩
    simp [v, planeParamDet, h0]

theorem planeParamDet_zero_eventProb_eq_inv_card_of_left_ne_zero
    [Fintype F] [DecidableEq F] {u : HadPlaneParam F} (hu : u ≠ 0) :
    eventProb (fun v : HadPlaneParam F => planeParamDet u v = 0) =
      1 / (Fintype.card F : ℝ) := by
  rcases planeParamDetLinear_exists_ne_zero_of_left_ne_zero (F := F) hu with ⟨v₀, hv₀⟩
  exact linearMapFiber_eventProb (K := F) (V := HadPlaneParam F)
    (f := planeParamDetLinear u) (x₀ := v₀) hv₀ 0

theorem planeParam_coord_zero_eventProb
    [Fintype F] [DecidableEq F] (i : Fin 2) :
    eventProb (fun u : HadPlaneParam F => u i = 0) =
      1 / (Fintype.card F : ℝ) := by
  classical
  let coord : HadPlaneParam F →ₗ[F] F :=
    {
    toFun u := u i
    map_add' u v := rfl
    map_smul' c u := rfl
    }
  let basis : HadPlaneParam F := fun j => if j = i then (1 : F) else 0
  have hbasis : coord basis ≠ 0 := by
    simp [coord, basis]
  exact linearMapFiber_eventProb (K := F) (V := HadPlaneParam F)
    (f := coord) (x₀ := basis) hbasis 0

/--
A uniform `2 × 2` parameter matrix is singular with probability at most `2 / |F|`.
-/
theorem planeParamDet_zero_eventProb_le_two_div_card
    [Fintype F] [DecidableEq F] :
    eventProb (fun uv : HadPlaneParam F × HadPlaneParam F =>
      planeParamDet uv.1 uv.2 = 0) ≤
        2 / (Fintype.card F : ℝ) := by
  classical
  rw [eventProb_prod_eq_avg_right]
  have hfiber :
      ∀ u : HadPlaneParam F,
        eventProb (fun v : HadPlaneParam F => planeParamDet u v = 0) ≤
          Agreement.propIndicator (u = 0) + 1 / (Fintype.card F : ℝ) := by
    intro u
    by_cases hu : u = 0
    · have hprob := eventProb_le_one
          (fun v : HadPlaneParam F => planeParamDet u v = 0)
      have hnonneg : 0 ≤ 1 / (Fintype.card F : ℝ) :=
        div_nonneg zero_le_one (Nat.cast_nonneg _)
      calc
        eventProb (fun v : HadPlaneParam F => planeParamDet u v = 0)
            ≤ 1 := hprob
        _ ≤ Agreement.propIndicator (u = 0) + 1 / (Fintype.card F : ℝ) := by
              simp [Agreement.propIndicator, hu]
    · rw [planeParamDet_zero_eventProb_eq_inv_card_of_left_ne_zero (F := F) hu]
      simp [Agreement.propIndicator, hu]
  have havg :
      Probability.avg (fun u : HadPlaneParam F =>
        eventProb (fun v : HadPlaneParam F => planeParamDet u v = 0)) ≤
        Probability.avg (fun u : HadPlaneParam F =>
          Agreement.propIndicator (u = 0) + 1 / (Fintype.card F : ℝ)) :=
    Probability.avg_le_avg' hfiber
  have hzero_le :
      eventProb (fun u : HadPlaneParam F => u = 0) ≤
        1 / (Fintype.card F : ℝ) := by
    have hsubset :
        ∀ u : HadPlaneParam F, u = 0 → u 0 = 0 := by
      intro u hu
      simp [hu]
    exact (eventProb_mono hsubset).trans_eq
      (planeParam_coord_zero_eventProb (F := F) 0)
  have hrewrite :
      Probability.avg (fun u : HadPlaneParam F =>
          Agreement.propIndicator (u = 0) + 1 / (Fintype.card F : ℝ)) =
        eventProb (fun u : HadPlaneParam F => u = 0) +
          1 / (Fintype.card F : ℝ) := by
    rw [avg_add_const]
    rfl
  calc
    Probability.avg (fun u : HadPlaneParam F =>
        eventProb (fun v : HadPlaneParam F => planeParamDet u v = 0))
        ≤ Probability.avg (fun u : HadPlaneParam F =>
          Agreement.propIndicator (u = 0) + 1 / (Fintype.card F : ℝ)) := havg
    _ = eventProb (fun u : HadPlaneParam F => u = 0) +
          1 / (Fintype.card F : ℝ) := hrewrite
    _ ≤ 1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
          linarith
    _ = 2 / (Fintype.card F : ℝ) := by ring

end PlaneDeterminant

section PairComparison

variable [Field F]

theorem inv_mul_sub_mul_cancel {a b x : F} (h : a - b ≠ 0) :
    (a - b)⁻¹ * (a * x - b * x) = x := by
  calc
    (a - b)⁻¹ * (a * x - b * x) = ((a - b)⁻¹ * (a - b)) * x := by ring
    _ = x := by rw [inv_mul_cancel₀ h, one_mul]

theorem inv_mul_matrix_left_second_cancel {a b c d x y : F}
    (h : a * d - c * b ≠ 0) :
    (a * d - c * b)⁻¹ *
      (-(a * (c * x)) + -(c * (b * y)) + (a * (c * x) + a * (d * y))) = y := by
  calc
    (a * d - c * b)⁻¹ *
        (-(a * (c * x)) + -(c * (b * y)) + (a * (c * x) + a * (d * y)))
        = ((a * d - c * b)⁻¹ * (a * d - c * b)) * y := by ring
    _ = y := by rw [inv_mul_cancel₀ h, one_mul]

theorem matrix_inverse_right_first_cancel {a b c d x y : F}
    (h : a * d - c * b ≠ 0) :
    a * ((a * d - c * b)⁻¹ * (d * x - b * y)) +
        (-(c * (b * ((a * d - c * b)⁻¹ * x))) +
          a * (b * ((a * d - c * b)⁻¹ * y))) = x := by
  calc
    a * ((a * d - c * b)⁻¹ * (d * x - b * y)) +
        (-(c * (b * ((a * d - c * b)⁻¹ * x))) +
          a * (b * ((a * d - c * b)⁻¹ * y)))
        = ((a * d - c * b)⁻¹ * (a * d - c * b)) * x := by ring
    _ = x := by rw [inv_mul_cancel₀ h, one_mul]

theorem matrix_inverse_right_second_cancel {a b c d x y : F}
    (h : a * d - c * b ≠ 0) :
    c * ((a * d - c * b)⁻¹ * (d * x - b * y)) +
        (-(c * (d * ((a * d - c * b)⁻¹ * x))) +
          a * (d * ((a * d - c * b)⁻¹ * y))) = y := by
  calc
    c * ((a * d - c * b)⁻¹ * (d * x - b * y)) +
        (-(c * (d * ((a * d - c * b)⁻¹ * x))) +
          a * (d * ((a * d - c * b)⁻¹ * y)))
        = ((a * d - c * b)⁻¹ * (a * d - c * b)) * y := by ring
    _ = y := by rw [inv_mul_cancel₀ h, one_mul]

/--
The ambient pair of points with parameters `u` and `v` in the plane spanned by `(z, y)`.
-/
def planePairMap (u v : HadPlaneParam F)
    (zy : HadAmbient F m × HadAmbient F m) :
    HadAmbient F m × HadAmbient F m :=
  (LinTestSample.planeLinearMap zy.1 zy.2 u,
    LinTestSample.planeLinearMap zy.1 zy.2 v)

/-- For a nonsingular parameter matrix `(u, v)`, `planePairMap u v` as a bijection of
`F^m × F^m`. -/
def planePairMapEquivOfDetNeZero
    (u v : HadPlaneParam F) (hdet : planeParamDet u v ≠ 0) :
    HadAmbient F m × HadAmbient F m ≃ HadAmbient F m × HadAmbient F m where
  toFun := planePairMap u v
  invFun XY :=
    ((planeParamDet u v)⁻¹ • (v 1 • XY.1 - u 1 • XY.2),
      (planeParamDet u v)⁻¹ • ((-v 0) • XY.1 + u 0 • XY.2))
  left_inv zy := by
    have hdetD : u 0 * v 1 - v 0 * u 1 ≠ 0 := by
      simpa [planeParamDet, mul_comm] using hdet
    ext i <;>
      simp [planePairMap, LinTestSample.planeLinearMap_apply, planeParamDet,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    · simpa [mul_comm, mul_left_comm, mul_assoc] using
        inv_mul_sub_mul_cancel (F := F) (a := u 0 * v 1) (b := v 0 * u 1)
          (x := zy.1 i) hdetD
    · simpa [mul_comm, mul_left_comm, mul_assoc] using
        inv_mul_matrix_left_second_cancel (F := F)
          (a := u 0) (b := u 1) (c := v 0) (d := v 1)
          (x := zy.1 i) (y := zy.2 i) hdetD
  right_inv XY := by
    have hdetD : u 0 * v 1 - v 0 * u 1 ≠ 0 := by
      simpa [planeParamDet, mul_comm] using hdet
    ext i <;>
      simp [planePairMap, LinTestSample.planeLinearMap_apply, planeParamDet,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    · simpa [mul_comm, mul_left_comm, mul_assoc] using
        matrix_inverse_right_first_cancel (F := F)
          (a := u 0) (b := u 1) (c := v 0) (d := v 1)
          (x := XY.1 i) (y := XY.2 i) hdetD
    · simpa [mul_comm, mul_left_comm, mul_assoc] using
        matrix_inverse_right_second_cancel (F := F)
          (a := u 0) (b := u 1) (c := v 0) (d := v 1)
          (x := XY.1 i) (y := XY.2 i) hdetD

theorem planePairMap_eventProb_eq_of_det_ne_zero
    [Fintype F] (u v : HadPlaneParam F) (hdet : planeParamDet u v ≠ 0)
    (E : HadAmbient F m × HadAmbient F m → Prop) :
    eventProb (fun zy : HadAmbient F m × HadAmbient F m =>
      E (planePairMap u v zy)) =
        eventProb E := by
  exact eventProb_equiv (planePairMapEquivOfDetNeZero (F := F) (m := m) u v hdet)
    (fun zy : HadAmbient F m × HadAmbient F m => E (planePairMap u v zy))
    E
    (fun _zy => Iff.rfl)

/-- The probability of an event in a uniform pair of ambient points. -/
def globalBLRPairEventProb [Fintype F]
    (E : HadAmbient F m × HadAmbient F m → Prop) : ℝ :=
  eventProb E

/-- The probability of the same event for the pair `planePairMap u v (z, y)`, over uniform
parameters `u, v` and a uniform plane `(z, y)`. -/
def planeBLRPairEventProb [Fintype F]
    (E : HadAmbient F m × HadAmbient F m → Prop) : ℝ :=
  eventProb (fun sample :
      (HadPlaneParam F × HadPlaneParam F) ×
        (HadAmbient F m × HadAmbient F m) =>
    E (planePairMap sample.1.1 sample.1.2 sample.2))

/--
Any event on pairs has probability under the plane sampler at most its global probability plus
`2 / |F|`: the two distributions agree on every nonsingular parameter matrix, and the singular
ones have mass at most `2 / |F|`.
-/
theorem planeBLRPairEventProb_le_global_add_two_div_card
    [Fintype F] [DecidableEq F]
    (E : HadAmbient F m × HadAmbient F m → Prop) :
    planeBLRPairEventProb (F := F) (m := m) E ≤
      globalBLRPairEventProb (F := F) (m := m) E +
        2 / (Fintype.card F : ℝ) := by
  classical
  unfold planeBLRPairEventProb
  rw [eventProb_prod_eq_avg_right]
  let G : ℝ := globalBLRPairEventProb (F := F) (m := m) E
  have hfiber :
      ∀ uv : HadPlaneParam F × HadPlaneParam F,
        eventProb (fun zy : HadAmbient F m × HadAmbient F m =>
          E (planePairMap uv.1 uv.2 zy)) ≤
            G + Agreement.propIndicator (planeParamDet uv.1 uv.2 = 0) := by
    intro uv
    by_cases hdet : planeParamDet uv.1 uv.2 = 0
    · have hprob := eventProb_le_one
          (fun zy : HadAmbient F m × HadAmbient F m =>
            E (planePairMap uv.1 uv.2 zy))
      have hG_nonneg : 0 ≤ G := by
        exact eventProb_nonneg E
      simpa [G, Agreement.propIndicator, hdet] using
        hprob.trans (by linarith)
    · have heq := planePairMap_eventProb_eq_of_det_ne_zero
        (F := F) (m := m) uv.1 uv.2 hdet E
      rw [heq]
      simp [G, globalBLRPairEventProb, Agreement.propIndicator, hdet]
  have havg :
      Probability.avg (fun uv : HadPlaneParam F × HadPlaneParam F =>
        eventProb (fun zy : HadAmbient F m × HadAmbient F m =>
          E (planePairMap uv.1 uv.2 zy))) ≤
        Probability.avg (fun uv : HadPlaneParam F × HadPlaneParam F =>
          G + Agreement.propIndicator (planeParamDet uv.1 uv.2 = 0)) :=
    Probability.avg_le_avg' hfiber
  have hrewrite :
      Probability.avg (fun uv : HadPlaneParam F × HadPlaneParam F =>
          G + Agreement.propIndicator (planeParamDet uv.1 uv.2 = 0)) =
        G + eventProb (fun uv : HadPlaneParam F × HadPlaneParam F =>
          planeParamDet uv.1 uv.2 = 0) := by
    unfold eventProb Probability.avg
    rw [Finset.sum_add_distrib]
    have hcard : (Fintype.card (HadPlaneParam F × HadPlaneParam F) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [Agreement.propIndicator, Finset.sum_const, nsmul_eq_mul, add_div]
  calc
    Probability.avg (fun uv : HadPlaneParam F × HadPlaneParam F =>
        eventProb (fun zy : HadAmbient F m × HadAmbient F m =>
          E (planePairMap uv.1 uv.2 zy)))
        ≤ Probability.avg (fun uv : HadPlaneParam F × HadPlaneParam F =>
          G + Agreement.propIndicator (planeParamDet uv.1 uv.2 = 0)) := havg
    _ = G + eventProb (fun uv : HadPlaneParam F × HadPlaneParam F =>
          planeParamDet uv.1 uv.2 = 0) := hrewrite
    _ ≤ G + 2 / (Fintype.card F : ℝ) := by
          have hsing := planeParamDet_zero_eventProb_le_two_div_card (F := F)
          nlinarith

end PairComparison

end HadLintest

end

end PCP.DHK
