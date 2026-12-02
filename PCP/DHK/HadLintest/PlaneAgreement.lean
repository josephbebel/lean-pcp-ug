import Mathlib.Analysis.MeanInequalitiesPow
import PCP.DHK.HadLintest.PlaneBLR

/-!
# Plane-local linear agreement for the plane-vs-point test

For each sampled plane `(z, y)`, the conditional acceptance probability of the plane-vs-point
linearity test of Moshkovitz–Raz (MR) is at most the best agreement of the plane restriction of
the tested word with a bivariate linear form (`planeBestLinearAgreement`). Averaging over planes
gives MR's local agreement inequality (`linTestAcceptProb_le_avg_planeBestLinearAgreement`), and
Jensen's inequality gives the cubic averaged form
(`linTestAcceptProb_cube_le_avg_planeBestLinearAgreement_cube`) used before the local BLR step.
The local bound also holds for randomized oracles.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} {m : ℕ}

section FiniteJensen

variable {Ω : Type*}

/-- Finite uniform Jensen for nonnegative functions and natural powers. -/
theorem avg_pow_le_avg_pow_of_nonneg [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (n : ℕ) :
    Probability.avg f ^ n ≤ Probability.avg (fun ω : Ω => f ω ^ n) := by
  classical
  unfold Probability.avg
  let N : ℝ := Fintype.card Ω
  have hN_pos : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  let w : Ω → ℝ := fun _ => 1 / N
  have hw_nonneg : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ w ω := by
    intro ω hω
    exact div_nonneg zero_le_one (le_of_lt hN_pos)
  have hw_sum : ∑ ω ∈ (Finset.univ : Finset Ω), w ω = 1 := by
    simp [w, N, Finset.sum_const, nsmul_eq_mul, hN_ne]
  have hz : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ f ω := by
    intro ω hω
    exact hf ω
  have hJ := Real.pow_arith_mean_le_arith_mean_pow
    (s := (Finset.univ : Finset Ω)) (w := w) (z := f)
    hw_nonneg hw_sum hz n
  have hleft :
      (∑ ω ∈ (Finset.univ : Finset Ω), w ω * f ω) =
        (∑ ω : Ω, f ω) / N := by
    calc
      (∑ ω ∈ (Finset.univ : Finset Ω), w ω * f ω)
          = ∑ ω : Ω, f ω * (1 / N) := by
            apply Finset.sum_congr rfl
            intro ω _hω
            simp [w, mul_comm]
      _ = (∑ ω : Ω, f ω) * (1 / N) := by
            rw [← Finset.sum_mul]
      _ = (∑ ω : Ω, f ω) / N := by
            ring
  have hright :
      (∑ ω ∈ (Finset.univ : Finset Ω), w ω * f ω ^ n) =
        (∑ ω : Ω, f ω ^ n) / N := by
    calc
      (∑ ω ∈ (Finset.univ : Finset Ω), w ω * f ω ^ n)
          = ∑ ω : Ω, f ω ^ n * (1 / N) := by
            apply Finset.sum_congr rfl
            intro ω _hω
            simp [w, mul_comm]
      _ = (∑ ω : Ω, f ω ^ n) * (1 / N) := by
            rw [← Finset.sum_mul]
      _ = (∑ ω : Ω, f ω ^ n) / N := by
            ring
  simpa [N, hleft, hright] using hJ

/-- Cubic Jensen in the direction used for MR's `Lin^3` averaging step. -/
theorem avg_cube_le_avg_cube_of_nonneg [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    Probability.avg f ^ (3 : ℕ) ≤ Probability.avg (fun ω : Ω => f ω ^ (3 : ℕ)) :=
  avg_pow_le_avg_pow_of_nonneg f hf 3

end FiniteJensen

section PlaneAgreement

variable [Field F] [Fintype F]

/-- Standard basis vector in the two-parameter plane. -/
def planeBasisParam (i : Fin 2) : HadPlaneParam F :=
  fun j => if j = i then 1 else 0

/-- The bivariate linear form with coefficient vector `c`. -/
def planeLinearForm (c : HadPlaneParam F) : HadPlaneParam F →ₗ[F] F where
  toFun t := c 0 * t 0 + c 1 * t 1
  map_add' t u := by
    simp [Pi.add_apply]
    ring
  map_smul' a t := by
    simp [Pi.smul_apply]
    ring

/-- Coefficients of a linear form on the two-parameter plane. -/
def planeLinearFormCoeffs (ell : HadPlaneParam F →ₗ[F] F) : HadPlaneParam F :=
  fun i => ell (planeBasisParam i)

omit [Fintype F] in
theorem planeLinearForm_coeffs_apply
    (ell : HadPlaneParam F →ₗ[F] F) (t : HadPlaneParam F) :
    planeLinearForm (planeLinearFormCoeffs ell) t = ell t := by
  let e0 : HadPlaneParam F := planeBasisParam 0
  let e1 : HadPlaneParam F := planeBasisParam 1
  have ht : t = t 0 • e0 + t 1 • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1, planeBasisParam]
  calc
    planeLinearForm (planeLinearFormCoeffs ell) t
        = t 0 * ell e0 + t 1 * ell e1 := by
          simp [planeLinearForm, planeLinearFormCoeffs, e0, e1, mul_comm]
    _ = ell (t 0 • e0) + ell (t 1 • e1) := by
          simp [map_smul]
    _ = ell (t 0 • e0 + t 1 • e1) := by
          rw [map_add]
    _ = ell t := by
          rw [← ht]

/-- Agreement of the plane restriction of `f` with coefficient-linear form `c`. -/
def planeRestrictionAgreementProbCoeff
    (f : HadAmbient F m → F) (z y : HadAmbient F m) (c : HadPlaneParam F) : ℝ :=
  eventProb (fun t : HadPlaneParam F =>
    planeLinearForm c t = f (LinTestSample.planeLinearMap z y t))

/-- Agreement of the plane restriction of `f` with an arbitrary plane-linear map. -/
def planeRestrictionAgreementProb
    (f : HadAmbient F m → F) (z y : HadAmbient F m)
    (ell : HadPlaneParam F →ₗ[F] F) : ℝ :=
  eventProb (fun t : HadPlaneParam F =>
    ell t = f (LinTestSample.planeLinearMap z y t))

theorem planeRestrictionAgreementProb_eq_coeff
    (f : HadAmbient F m → F) (z y : HadAmbient F m)
    (ell : HadPlaneParam F →ₗ[F] F) :
    planeRestrictionAgreementProb f z y ell =
      planeRestrictionAgreementProbCoeff f z y (planeLinearFormCoeffs ell) := by
  unfold planeRestrictionAgreementProb planeRestrictionAgreementProbCoeff
  apply congrArg eventProb
  funext t
  apply propext
  rw [planeLinearForm_coeffs_apply]

/-- Best linear agreement of the plane restriction, maximized over bivariate coefficients. -/
def planeBestLinearAgreement
    (f : HadAmbient F m → F) (z y : HadAmbient F m) : ℝ :=
  let values : Finset ℝ :=
    (Finset.univ : Finset (HadPlaneParam F)).image
      (fun c => planeRestrictionAgreementProbCoeff f z y c)
  values.max' (by
    classical
    refine Finset.image_nonempty.mpr ?_
    exact ⟨0, Finset.mem_univ _⟩)

theorem planeRestrictionAgreementProbCoeff_le_best
    (f : HadAmbient F m → F) (z y : HadAmbient F m) (c : HadPlaneParam F) :
    planeRestrictionAgreementProbCoeff f z y c ≤ planeBestLinearAgreement f z y := by
  classical
  unfold planeBestLinearAgreement
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)

theorem planeRestrictionAgreementProb_le_best
    (f : HadAmbient F m → F) (z y : HadAmbient F m)
    (ell : HadPlaneParam F →ₗ[F] F) :
    planeRestrictionAgreementProb f z y ell ≤ planeBestLinearAgreement f z y := by
  rw [planeRestrictionAgreementProb_eq_coeff]
  exact planeRestrictionAgreementProbCoeff_le_best f z y (planeLinearFormCoeffs ell)

theorem planeBestLinearAgreement_nonneg
    (f : HadAmbient F m → F) (z y : HadAmbient F m) :
    0 ≤ planeBestLinearAgreement f z y := by
  have hzero := planeRestrictionAgreementProbCoeff_le_best f z y (0 : HadPlaneParam F)
  exact (eventProb_nonneg _).trans hzero

theorem planeBestLinearAgreement_le_one
    (f : HadAmbient F m → F) (z y : HadAmbient F m) :
    planeBestLinearAgreement f z y ≤ 1 := by
  classical
  unfold planeBestLinearAgreement
  apply Finset.max'_le
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨c, _hc, rfl⟩
  exact eventProb_le_one _

/-- Conditional line-test acceptance probability after fixing the sampled plane. -/
def linTestViewAcceptProb
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (z y : HadAmbient F m) : ℝ :=
  eventProb (fun t : HadPlaneParam F => linTestAcceptsAt f A z y t)

theorem linTestViewAcceptProb_le_planeBestLinearAgreement
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (z y : HadAmbient F m) :
    linTestViewAcceptProb f A z y ≤ planeBestLinearAgreement f z y := by
  unfold linTestViewAcceptProb linTestAcceptsAt
  exact planeRestrictionAgreementProb_le_best f z y (A (z, y))

/-- A line-test sample is equivalently a sampled plane together with a parameter point. -/
def linTestSampleViewParamEquiv :
    LinTestSample F m ≃ (HadAmbient F m × HadAmbient F m) × HadPlaneParam F where
  toFun R := ((R.z, R.y), R.t)
  invFun R := { z := R.1.1, y := R.1.2, t := R.2 }
  left_inv R := by
    cases R
    rfl
  right_inv R := by
    cases R with
    | mk zy t =>
      cases zy
      rfl

theorem linTestAcceptProb_eq_avg_viewAcceptProb
    (f : HadAmbient F m → F) (A : LinTestOracle F m) :
    linTestAcceptProb f A =
      Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
        linTestViewAcceptProb f A zy.1 zy.2) := by
  let E : (HadAmbient F m × HadAmbient F m) × HadPlaneParam F → Prop :=
    fun sample => linTestAcceptsAt f A sample.1.1 sample.1.2 sample.2
  have hequiv :
      linTestAcceptProb f A = eventProb E := by
    unfold linTestAcceptProb
    exact eventProb_equiv
      (linTestSampleViewParamEquiv (F := F) (m := m))
      (fun R : LinTestSample F m => linTestAccepts f A R)
      E
      (fun R => linTestAccepts_iff_acceptsAt f A R)
  have hfubini :
      eventProb E =
        Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
          linTestViewAcceptProb f A zy.1 zy.2) := by
    rw [eventProb_prod_eq_avg_right (A := HadAmbient F m × HadAmbient F m)
      (B := HadPlaneParam F) E]
    rfl
  exact hequiv.trans hfubini

/--
MR's plane-local conditioning inequality: line-test acceptance is at most the
average over sampled planes of the best bivariate linear agreement.
-/
theorem linTestAcceptProb_le_avg_planeBestLinearAgreement
    (f : HadAmbient F m → F) (A : LinTestOracle F m) :
    linTestAcceptProb f A ≤
      Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
        planeBestLinearAgreement f zy.1 zy.2) := by
  rw [linTestAcceptProb_eq_avg_viewAcceptProb]
  exact Probability.avg_le_avg' fun zy =>
    linTestViewAcceptProb_le_planeBestLinearAgreement f A zy.1 zy.2

/--
MR's Jensen step for local agreements: if `p` is bounded by the average local
linear agreement, then `p^3` is bounded by the average local cubic agreement.
-/
theorem cube_le_avg_planeBestLinearAgreement_cube_of_accept_le
    [Nonempty (HadAmbient F m)]
    (f : HadAmbient F m → F) {p : ℝ}
    (hp_nonneg : 0 ≤ p)
    (hp_le :
      p ≤ Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
        planeBestLinearAgreement f zy.1 zy.2)) :
    p ^ (3 : ℕ) ≤
      Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
        planeBestLinearAgreement f zy.1 zy.2 ^ (3 : ℕ)) := by
  have havg_nonneg :
      ∀ zy : HadAmbient F m × HadAmbient F m,
        0 ≤ planeBestLinearAgreement f zy.1 zy.2 := by
    intro zy
    exact planeBestLinearAgreement_nonneg f zy.1 zy.2
  have hp_cube_le_avg_cube :
      p ^ (3 : ℕ) ≤
        Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
          planeBestLinearAgreement f zy.1 zy.2) ^ (3 : ℕ) :=
    cube_le_cube_of_nonneg_le hp_nonneg hp_le
  exact hp_cube_le_avg_cube.trans
    (avg_cube_le_avg_cube_of_nonneg
      (fun zy : HadAmbient F m × HadAmbient F m =>
        planeBestLinearAgreement f zy.1 zy.2)
      havg_nonneg)

/-- The cube of the acceptance probability with oracle `A` is at most the average over planes of
the cubed best local linear agreement. -/
theorem linTestAcceptProb_cube_le_avg_planeBestLinearAgreement_cube
    [Nonempty (HadAmbient F m)]
    (f : HadAmbient F m → F) (A : LinTestOracle F m) :
    linTestAcceptProb f A ^ (3 : ℕ) ≤
      Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
        planeBestLinearAgreement f zy.1 zy.2 ^ (3 : ℕ)) := by
  exact cube_le_avg_planeBestLinearAgreement_cube_of_accept_le
    f (eventProb_nonneg _) (linTestAcceptProb_le_avg_planeBestLinearAgreement f A)

section ProbabilisticOracle

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Conditional acceptance probability for a probabilistic line-test oracle. -/
def randomOracleViewAcceptProb
    (f : HadAmbient F m → F) (A : Ω → LinTestOracle F m)
    (z y : HadAmbient F m) : ℝ :=
  Probability.avg (fun ω : Ω => linTestViewAcceptProb f (A ω) z y)

theorem randomOracleViewAcceptProb_le_planeBestLinearAgreement
    (f : HadAmbient F m → F) (A : Ω → LinTestOracle F m)
    (z y : HadAmbient F m) :
    randomOracleViewAcceptProb f A z y ≤ planeBestLinearAgreement f z y := by
  unfold randomOracleViewAcceptProb
  have hpoint :
      Probability.avg (fun ω : Ω => linTestViewAcceptProb f (A ω) z y) ≤
        Probability.avg (fun _ω : Ω => planeBestLinearAgreement f z y) :=
    Probability.avg_le_avg' fun ω => linTestViewAcceptProb_le_planeBestLinearAgreement f (A ω) z y
  have hconst :
      Probability.avg (fun _ω : Ω => planeBestLinearAgreement f z y) =
        planeBestLinearAgreement f z y := by
    unfold Probability.avg
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
  exact hpoint.trans_eq hconst

end ProbabilisticOracle

end PlaneAgreement

end HadLintest

end

end PCP.DHK
