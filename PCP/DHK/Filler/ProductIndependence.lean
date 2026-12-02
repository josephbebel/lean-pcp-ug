import PCP.DHK.Filler.Exponential
import Codes.ListDecoding.LocalDecoding
import Probability.Average.Product

/-!
# Product independence for uniformly random finite functions

This file proves the product step in the random-filler argument of Moshkovitz–Raz (MR) used by
Dinur–Harsha–Kindler (DHK). A uniformly random function has independent uniform coordinates, so
the average of a product of coordinate observables factors into the product of their averages
(`Probability.Average.Product`). Applied to exponentials of centered agreement indicators, this
bounds the moment generating function of the centered agreement count by one-coordinate bounds
(`randomFunction_centeredAgreement_mgf_le_exp_card_mul_of_coordinate_mgf`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Codes Probability

variable {V F : Type*}


/-- The centered agreement indicator `1[a = target x] - 1 / |F|` at the point `x`. -/
def centeredAgreementCoordinate
    [Fintype F] (target : V → F) (x : V) (a : F) : ℝ :=
  Agreement.propIndicator (a = target x) - 1 / (Fintype.card F : ℝ)

/-- The centered coordinate indicator has mean zero under a uniform field value. -/
theorem avg_centeredAgreementCoordinate_eq_zero
    [Fintype F] [DecidableEq F] [Nonempty F] (target : V → F) (x : V) :
    Probability.avg (fun a : F => centeredAgreementCoordinate target x a) = 0 := by
  classical
  have hsingle :
      eventProb (fun a : F => a = target x) =
        1 / (Fintype.card F : ℝ) :=
    eventProb_singleton_eq_inv_card (target x)
  have hcard : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := F))
  calc
    Probability.avg (fun a : F => centeredAgreementCoordinate target x a) =
        eventProb (fun a : F => a = target x) -
          1 / (Fintype.card F : ℝ) := by
      unfold centeredAgreementCoordinate eventProb Probability.avg
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul, Agreement.propIndicator]
      field_simp [hcard]
    _ = 0 := by
      rw [hsingle]
      ring

/-- A centered agreement coordinate always lies in an interval of length one. -/
theorem centeredAgreementCoordinate_mem_Icc
    [Fintype F] (target : V → F) (x : V) (a : F) :
    centeredAgreementCoordinate target x a ∈
      Set.Icc (-(1 / (Fintype.card F : ℝ)))
        (1 - 1 / (Fintype.card F : ℝ)) := by
  classical
  unfold centeredAgreementCoordinate
  by_cases h : a = target x
  · simp [Agreement.propIndicator, h]
  · simp [Agreement.propIndicator, h]

/--
The centered agreement count is the sum of its centered coordinate
indicators.
-/
theorem randomFunctionAgreementExcessSum_eq_sum_centeredCoordinate
    [Fintype V] [Nonempty V] [Fintype F]
    (target : V → F) (filler : V → F) :
    randomFunctionAgreementExcessSum target filler =
      ∑ x : V, centeredAgreementCoordinate target x (filler x) := by
  classical
  have hcardV : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := V))
  unfold randomFunctionAgreementExcessSum centeredAgreementCoordinate eventProb Probability.avg
  field_simp [hcardV]
  rw [Finset.sum_sub_distrib]
  simp [Agreement.propIndicator, Finset.sum_const, nsmul_eq_mul]
  ring

/--
If every coordinate satisfies `E[exp(λ X_x)] ≤ exp c`, then the centered agreement count `S` of a
uniformly random word satisfies `E[exp(λ S)] ≤ exp(|V| c)`.
-/
theorem randomFunction_centeredAgreement_mgf_le_exp_card_mul_of_coordinate_mgf
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype F] [Nonempty F]
    (target : V → F) {lam c : ℝ}
    (hcoord :
      ∀ x : V,
        Probability.avg
            (fun a : F =>
              Real.exp (lam * centeredAgreementCoordinate target x a)) ≤
          Real.exp c) :
    Probability.avg
        (fun filler : V → F =>
          Real.exp (lam * randomFunctionAgreementExcessSum target filler)) ≤
      Real.exp ((Fintype.card V : ℝ) * c) := by
  classical
  let w : V → F → ℝ :=
    fun x a => Real.exp (lam * centeredAgreementCoordinate target x a)
  have hexp_point :
      ∀ filler : V → F,
        Real.exp (lam * randomFunctionAgreementExcessSum target filler) =
          ∏ x : V, w x (filler x) := by
    intro filler
    rw [randomFunctionAgreementExcessSum_eq_sum_centeredCoordinate target filler]
    have hsum :
        lam * (∑ x : V, centeredAgreementCoordinate target x (filler x)) =
          ∑ x : V, lam * centeredAgreementCoordinate target x (filler x) := by
      rw [Finset.mul_sum]
    rw [hsum]
    simpa [w] using
      (Real.exp_sum
        (s := (Finset.univ : Finset V))
        (f := fun x => lam * centeredAgreementCoordinate target x (filler x)))
  have hfactor :
      Probability.avg
          (fun filler : V → F =>
            Real.exp (lam * randomFunctionAgreementExcessSum target filler)) =
        ∏ x : V, Probability.avg (w x) := by
    calc
      Probability.avg
          (fun filler : V → F =>
            Real.exp (lam * randomFunctionAgreementExcessSum target filler))
          =
        Probability.avg (fun filler : V → F => ∏ x : V, w x (filler x)) := by
          apply Probability.avg_eq_of_const
          exact hexp_point
      _ = ∏ x : V, Probability.avg (w x) :=
          Probability.avg_randomFunction_prod_eq_prod_avg w
  rw [hfactor]
  calc
    (∏ x : V, Probability.avg (w x)) ≤ ∏ _x : V, Real.exp c := by
      apply Finset.prod_le_prod₀
      · intro x _hx
        exact Probability.avg_nonneg fun a : F => Real.exp_nonneg _
      · intro x _hx
        simpa [w] using hcoord x
    _ = Real.exp ((Fintype.card V : ℝ) * c) := by
      simp [Finset.prod_const, Real.exp_nat_mul]

/--
If every coordinate satisfies `E[exp(λ X_x)] ≤ exp(λ²/8)`, then
`E[exp(λ S)] ≤ exp(λ² |V| / 8)`, the hypothesis of
`randomFunction_agreement_gt_inv_add_le_exp_of_mgf`.
-/
theorem randomFunction_centeredAgreement_mgf_le_exp_card_mul_sq_div_eight
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype F] [Nonempty F]
    (target : V → F) {lam : ℝ}
    (hcoord :
      ∀ x : V,
        Probability.avg
            (fun a : F =>
              Real.exp (lam * centeredAgreementCoordinate target x a)) ≤
          Real.exp (lam ^ (2 : ℕ) / 8)) :
    Probability.avg
        (fun filler : V → F =>
          Real.exp (lam * randomFunctionAgreementExcessSum target filler)) ≤
      Real.exp (lam ^ (2 : ℕ) * (Fintype.card V : ℝ) / 8) := by
  have h :=
    randomFunction_centeredAgreement_mgf_le_exp_card_mul_of_coordinate_mgf
      (V := V) (F := F) target (lam := lam) (c := lam ^ (2 : ℕ) / 8) hcoord
  have hexp :
      (Fintype.card V : ℝ) * (lam ^ (2 : ℕ) / 8) =
        lam ^ (2 : ℕ) * (Fintype.card V : ℝ) / 8 := by
    ring
  simpa [hexp] using h

/--
If every coordinate satisfies the Hoeffding bound at `λ = 4a` and
`|F|^m · exp(-2a² |F^m|) < 1`, then there is a filler word with agreement at most `1 / |F| + a`
with every linear function on `F^m`.
-/
theorem exists_hadamardFillerData_of_coordinate_mgf_field_pow
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    [Fintype (HadAmbient F m →ₗ[F] F)]
    {a : ℝ} (ha : 0 < a)
    (hcoord :
      ∀ (L : HadAmbient F m →ₗ[F] F) (x : HadAmbient F m),
        Probability.avg
            (fun value : F =>
              Real.exp ((4 * a) *
                centeredAgreementCoordinate
                  (V := HadAmbient F m) (F := F) (fun y => L y) x value)) ≤
          Real.exp ((4 * a) ^ (2 : ℕ) / 8))
    (hbudget :
      ((Fintype.card F ^ m : ℕ) : ℝ) *
          Real.exp (-(2 * a ^ (2 : ℕ) *
            (Fintype.card (HadAmbient F m) : ℝ))) <
        1) :
    ∃ Fill : HadamardFillerData F m,
      Fill.agreementBound = 1 / (Fintype.card F : ℝ) + a := by
  classical
  refine exists_hadamardFillerData_of_centeredAgreement_mgf_field_pow
    (F := F) (m := m) ha ?_ hbudget
  intro L
  simpa using
    randomFunction_centeredAgreement_mgf_le_exp_card_mul_sq_div_eight
      (V := HadAmbient F m) (F := F) (fun x => L x)
      (lam := 4 * a) (hcoord L)

end HadLintest

end

end PCP.DHK
