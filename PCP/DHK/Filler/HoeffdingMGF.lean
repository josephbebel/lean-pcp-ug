import Mathlib.Probability.Moments.SubGaussian
import Probability.Average.Integral
import PCP.DHK.Filler.ProductIndependence

/-!
# Hoeffding moment bound for random fillers

This file proves the one-coordinate Hoeffding bound used in the random-filler argument of
Moshkovitz–Raz (MR, Proposition C.1), as used by Dinur–Harsha–Kindler (DHK): the centered
agreement indicator of a uniformly random value has moment generating function at most
`exp(λ²/8)`, by mathlib's sub-Gaussian bound for bounded mean-zero variables. Combined with the
product bound of `PCP.DHK.Filler.ProductIndependence` and the union bound, this gives a filler
word with agreement at most `1 / |F| + a` with every linear function whenever
`|F|^m · exp(-2a² |F^m|) < 1` (`exists_hadamardFillerData_of_field_pow_budget`), and in
particular agreement at most `1 / |F| + √(m log |F| / |F^m|)`
(`exists_hadamardFillerData_of_sqrtLog_fieldPow`).
-/

namespace PCP.DHK

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

noncomputable section

namespace HadLintest

variable {V F : Type*}


/--
Hoeffding's lemma for one coordinate: for a uniformly random value `a : F`, the centered
agreement indicator satisfies `E[exp(λ X)] ≤ exp(λ²/8)`.
-/
theorem centeredAgreementCoordinate_mgf_le_exp_sq_div_eight
    [Fintype F] [DecidableEq F] [Nonempty F] (target : V → F) (x : V) (lam : ℝ) :
    Probability.avg
        (fun a : F =>
          Real.exp (lam * centeredAgreementCoordinate target x a)) ≤
      Real.exp (lam ^ (2 : ℕ) / 8) := by
  classical
  let : MeasurableSpace F := ⊤
  let μ : Measure F := ProbabilityTheory.uniformOn (Set.univ : Set F)
  let X : F → ℝ := fun a => centeredAgreementCoordinate target x a
  have hmeas : AEMeasurable X μ := by
    exact (measurable_of_countable X).aemeasurable
  have hmem :
      ∀ᵐ a ∂μ,
        X a ∈ Set.Icc (-(1 / (Fintype.card F : ℝ)))
          (1 - 1 / (Fintype.card F : ℝ)) := by
    exact Filter.Eventually.of_forall
      (fun a => centeredAgreementCoordinate_mem_Icc target x a)
  have hmean : μ[X] = 0 := by
    rw [Probability.uniformOn_univ_integral_eq_avg]
    exact avg_centeredAgreementCoordinate_eq_zero target x
  have hsub :=
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (X := X) (μ := μ)
      (a := -(1 / (Fintype.card F : ℝ)))
      (b := 1 - 1 / (Fintype.card F : ℝ)) hmeas hmem hmean
  have hmgf := hsub.mgf_le lam
  have havg_mgf :
      Probability.avg
          (fun a : F =>
            Real.exp (lam * centeredAgreementCoordinate target x a)) =
        ProbabilityTheory.mgf X μ lam := by
    rw [ProbabilityTheory.mgf]
    rw [Probability.uniformOn_univ_integral_eq_avg]
  have hwidth :
      ((((‖(1 - 1 / (Fintype.card F : ℝ)) -
          (-(1 / (Fintype.card F : ℝ)))‖₊ / 2) ^ 2 : NNReal) : ℝ) *
          lam ^ (2 : ℕ) / 2) =
        lam ^ (2 : ℕ) / 8 := by
    ring_nf
    norm_num
    ring
  calc
    Probability.avg
        (fun a : F =>
          Real.exp (lam * centeredAgreementCoordinate target x a)) =
        ProbabilityTheory.mgf X μ lam := havg_mgf
    _ ≤ Real.exp
        ((((‖(1 - 1 / (Fintype.card F : ℝ)) -
              (-(1 / (Fintype.card F : ℝ)))‖₊ / 2) ^ 2 : NNReal) : ℝ) *
            lam ^ (2 : ℕ) / 2) := hmgf
    _ = Real.exp (lam ^ (2 : ℕ) / 8) := by
      rw [hwidth]

/--
For `a > 0` with `|F|^m · exp(-2a² |F^m|) < 1`, there is a filler word with agreement at most
`1 / |F| + a` with every linear function on `F^m`.
-/
theorem exists_hadamardFillerData_of_field_pow_budget
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    [Fintype (HadAmbient F m →ₗ[F] F)]
    {a : ℝ} (ha : 0 < a)
    (hbudget :
      ((Fintype.card F ^ m : ℕ) : ℝ) *
          Real.exp (-(2 * a ^ (2 : ℕ) *
            (Fintype.card (HadAmbient F m) : ℝ))) <
        1) :
    ∃ Fill : HadamardFillerData F m,
      Fill.agreementBound = 1 / (Fintype.card F : ℝ) + a := by
  classical
  refine exists_hadamardFillerData_of_coordinate_mgf_field_pow
    (F := F) (m := m) ha ?_ hbudget
  intro L x
  exact centeredAgreementCoordinate_mgf_le_exp_sq_div_eight
    (V := HadAmbient F m) (F := F) (fun y => L y) x (4 * a)

/--
For `m > 0` and `a = √(m log |F| / |F^m|)`, the union bound `|F|^m · exp(-2a² |F^m|)` is
strictly less than one.
-/
theorem randomFiller_sqrtLog_fieldPow_budget_lt_one
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 0 < m) :
    let a : ℝ :=
      Real.sqrt (((m : ℝ) * Real.log (Fintype.card F : ℝ)) /
        (Fintype.card (HadAmbient F m) : ℝ))
    ((Fintype.card F ^ m : ℕ) : ℝ) *
        Real.exp (-(2 * a ^ (2 : ℕ) *
          (Fintype.card (HadAmbient F m) : ℝ))) <
      1 := by
  classical
  intro a
  let q : ℝ := Fintype.card F
  let N : ℝ := Fintype.card (HadAmbient F m)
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
  have hcast_pow : ((Fintype.card F ^ m : ℕ) : ℝ) = q ^ m := by
    dsimp [q]
    norm_num
  have hqpow_exp : q ^ m = Real.exp ((m : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul]
    rw [Real.exp_log hq_pos]
  have hexpArg :
      -(2 * a ^ (2 : ℕ) * N) = -(2 * ((m : ℝ) * Real.log q)) := by
    rw [ha_sq]
    field_simp [hN_ne]
  rw [hcast_pow, hqpow_exp, hexpArg, ← Real.exp_add]
  have hsum :
      (m : ℝ) * Real.log q + -(2 * ((m : ℝ) * Real.log q)) =
        -((m : ℝ) * Real.log q) := by
    ring
  rw [hsum]
  exact Real.exp_lt_one_iff.mpr (by nlinarith)

/--
MR Proposition C.1, random-filler form: for `m > 0` there is a filler word with agreement at most
`1 / |F| + √(m log |F| / |F^m|)` with every linear function on `F^m`.
-/
theorem exists_hadamardFillerData_of_sqrtLog_fieldPow
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    [Fintype (HadAmbient F m →ₗ[F] F)] (hm : 0 < m) :
    ∃ Fill : HadamardFillerData F m,
      Fill.agreementBound =
        1 / (Fintype.card F : ℝ) +
          Real.sqrt (((m : ℝ) * Real.log (Fintype.card F : ℝ)) /
            (Fintype.card (HadAmbient F m) : ℝ)) := by
  exact exists_hadamardFillerData_of_field_pow_budget
    (F := F) (m := m)
    (a := Real.sqrt (((m : ℝ) * Real.log (Fintype.card F : ℝ)) /
      (Fintype.card (HadAmbient F m) : ℝ)))
    (by
      have hq_one : 1 < (Fintype.card F : ℝ) := by
        exact_mod_cast (Fintype.one_lt_card (α := F))
      have hlog_pos : 0 < Real.log (Fintype.card F : ℝ) :=
        Real.log_pos hq_one
      have hm_pos : 0 < (m : ℝ) := by
        exact_mod_cast hm
      positivity)
    (randomFiller_sqrtLog_fieldPow_budget_lt_one (F := F) (m := m) hm)

/--
For `m > 0` and `m |F| log |F| ≤ |F^m|`, there is a filler word with agreement at most
`1 / |F| + 1 / √|F|` with every linear function on `F^m`.
-/
theorem exists_hadamardFillerData_of_inv_sqrt_field_card_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    [Fintype (HadAmbient F m →ₗ[F] F)] (hm : 0 < m)
    (hN :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadAmbient F m) : ℝ)) :
    ∃ Fill : HadamardFillerData F m,
      Fill.agreementBound =
        1 / (Fintype.card F : ℝ) + 1 / Real.sqrt (Fintype.card F : ℝ) := by
  classical
  let q : ℝ := Fintype.card F
  let N : ℝ := Fintype.card (HadAmbient F m)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hN_pos : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos
  have hratio_le : ((m : ℝ) * Real.log q) / N ≤ 1 / q := by
    dsimp [q, N] at hN ⊢
    field_simp [ne_of_gt hN_pos, ne_of_gt hq_pos]
    nlinarith
  have hsqrt_le :
      Real.sqrt (((m : ℝ) * Real.log q) / N) ≤ 1 / Real.sqrt q := by
    calc
      Real.sqrt (((m : ℝ) * Real.log q) / N) ≤ Real.sqrt (1 / q) :=
        Real.sqrt_le_sqrt hratio_le
      _ = 1 / Real.sqrt q := by
        rw [Real.sqrt_div zero_le_one q, Real.sqrt_one]
  rcases exists_hadamardFillerData_of_sqrtLog_fieldPow (F := F) (m := m) hm with
    ⟨Fill, hFill⟩
  refine ⟨{ filler := Fill.filler
            agreementBound :=
              1 / (Fintype.card F : ℝ) + 1 / Real.sqrt (Fintype.card F : ℝ)
            agreement_le := ?_ }, rfl⟩
  intro L
  have hbase := Fill.agreement_le L
  rw [hFill] at hbase
  dsimp [q, N] at hsqrt_le
  linarith

end HadLintest

end

end PCP.DHK
