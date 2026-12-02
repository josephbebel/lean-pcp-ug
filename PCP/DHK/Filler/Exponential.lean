import Probability.Events.ExponentialTail
import PCP.DHK.Filler.Basic

/-!
# Exponential tail bound for random fillers

In the random-filler argument of Moshkovitz–Raz (MR) used by Dinur–Harsha–Kindler (DHK) for the
Hadamard linearity test, a Hoeffding bound on the exponential moment of the centered agreement
with a fixed linear function gives, by Markov's inequality, the tail bound
`P(agreement > 1 / |F| + a) ≤ exp(-2a²|V|)`. If these bounds summed over all linear functions
are less than one, a union bound yields a filler with agreement at most `1 / |F| + a`. The
moment bound is a hypothesis here; it is proved in `PCP.DHK.Filler.ProductIndependence` and
`PCP.DHK.Filler.HoeffdingMGF`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability Probability.HadLintest

variable {V F : Type*}

/--
The centered agreement count `N * (agr - 1 / |F|)` of a word `filler` with a fixed target word,
where `agr` is the fraction of points where they agree and `N = |V|`.
-/
def randomFunctionAgreementExcessSum
    [Fintype V] [Fintype F] (target : V → F) (filler : V → F) : ℝ :=
  (Fintype.card V : ℝ) *
    (eventProb (fun x : V => filler x = target x) -
      1 / (Fintype.card F : ℝ))

/--
If the centered agreement count satisfies the Hoeffding moment bound
`E[exp(4a · S)] ≤ exp((4a)² |V| / 8)` for some `a > 0`, then the probability that a uniformly
random word agrees with `target` on more than a `1 / |F| + a` fraction is at most
`exp(-2a² |V|)`.
-/
theorem randomFunction_agreement_gt_inv_add_le_exp_of_mgf
    [Fintype V] [Nonempty V] [DecidableEq F] [Fintype F] [Fintype (V → F)]
    (target : V → F) {a : ℝ} (ha : 0 < a)
    (hmgf :
      Probability.avg
          (fun filler : V → F =>
            Real.exp ((4 * a) * randomFunctionAgreementExcessSum target filler)) ≤
        Real.exp (((4 * a) ^ (2 : ℕ)) * (Fintype.card V : ℝ) / 8)) :
    eventProb
        (fun filler : V → F =>
          1 / (Fintype.card F : ℝ) + a <
            eventProb (fun x : V => filler x = target x)) ≤
      Real.exp (-(2 * a ^ (2 : ℕ) * (Fintype.card V : ℝ))) := by
  classical
  let N : ℝ := Fintype.card V
  let qinv : ℝ := 1 / (Fintype.card F : ℝ)
  let S : (V → F) → ℝ := randomFunctionAgreementExcessSum target
  have hN_pos : 0 < N := by
    simpa [N] using (by
      exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty V) : (0 : ℝ) < (Fintype.card V : ℝ))
  have hevent :
      (fun filler : V → F =>
          qinv + a < eventProb (fun x : V => filler x = target x)) =
        (fun filler : V → F => a * N < S filler) := by
    funext filler
    apply propext
    constructor
    · intro hfiller
      have hp :
          a < eventProb (fun x : V => filler x = target x) - qinv := by
        linarith
      have hmul := mul_lt_mul_of_pos_right hp hN_pos
      simpa [S, randomFunctionAgreementExcessSum, N, qinv, mul_comm, mul_left_comm,
        mul_assoc] using hmul
    · intro hfiller
      have hmul :
          a * N <
            (eventProb (fun x : V => filler x = target x) - qinv) * N := by
        simpa [S, randomFunctionAgreementExcessSum, N, qinv, mul_comm, mul_left_comm,
          mul_assoc] using hfiller
      have hp : a < eventProb (fun x : V => filler x = target x) - qinv := by
        nlinarith
      linarith
  rw [show
      (fun filler : V → F =>
          1 / (Fintype.card F : ℝ) + a <
            eventProb (fun x : V => filler x = target x)) =
        (fun filler : V → F =>
          qinv + a < eventProb (fun x : V => filler x = target x)) by
        simp [qinv]]
  rw [hevent]
  simpa [S, N] using
    eventProb_centeredSum_gt_le_exp_neg_two_mul_sq
      (Ω := V → F) S (a := a) (N := N) ha hmgf

/--
`randomFunction_agreement_gt_inv_add_le_exp_of_mgf` for the agreement of a random filler word
with a linear function on `F^m`.
-/
theorem randomFiller_linearAgreement_gt_inv_add_le_exp_of_mgf
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (L : HadAmbient F m →ₗ[F] F) {a : ℝ} (ha : 0 < a)
    (hmgf :
      Probability.avg
          (fun filler : HadamardFillerWord F m =>
            Real.exp ((4 * a) *
              randomFunctionAgreementExcessSum
                (V := HadAmbient F m) (F := F) (fun x => L x) filler)) ≤
        Real.exp (((4 * a) ^ (2 : ℕ)) *
          (Fintype.card (HadAmbient F m) : ℝ) / 8)) :
    eventProb
        (fun filler : HadamardFillerWord F m =>
          1 / (Fintype.card F : ℝ) + a < linearAgreementProb filler L) ≤
      Real.exp (-(2 * a ^ (2 : ℕ) *
        (Fintype.card (HadAmbient F m) : ℝ))) := by
  simpa [linearAgreementProb] using
    randomFunction_agreement_gt_inv_add_le_exp_of_mgf
      (V := HadAmbient F m) (F := F) (fun x => L x) ha hmgf

/--
If the Hoeffding moment bound holds for every linear function and
`|F|^m · exp(-2a² |F^m|) < 1`, then there is a filler word with agreement at most `1 / |F| + a`
with every linear function.
-/
theorem exists_hadamardFillerData_of_centeredAgreement_mgf_field_pow
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    [Fintype (HadAmbient F m →ₗ[F] F)]
    {a : ℝ} (ha : 0 < a)
    (hmgf :
      ∀ L : HadAmbient F m →ₗ[F] F,
        Probability.avg
            (fun filler : HadamardFillerWord F m =>
              Real.exp ((4 * a) *
                randomFunctionAgreementExcessSum
                  (V := HadAmbient F m) (F := F) (fun x => L x) filler)) ≤
          Real.exp (((4 * a) ^ (2 : ℕ)) *
            (Fintype.card (HadAmbient F m) : ℝ) / 8))
    (hbudget :
      ((Fintype.card F ^ m : ℕ) : ℝ) *
          Real.exp (-(2 * a ^ (2 : ℕ) *
            (Fintype.card (HadAmbient F m) : ℝ))) <
        1) :
    ∃ Fill : HadamardFillerData F m,
      Fill.agreementBound = 1 / (Fintype.card F : ℝ) + a := by
  classical
  refine exists_hadamardFillerData_of_uniform_bad_bound_field_pow
    (F := F) (m := m)
    (θ := 1 / (Fintype.card F : ℝ) + a)
    (η := Real.exp (-(2 * a ^ (2 : ℕ) *
      (Fintype.card (HadAmbient F m) : ℝ)))) ?_ hbudget
  intro L
  exact randomFiller_linearAgreement_gt_inv_add_le_exp_of_mgf
    (F := F) (m := m) L ha (hmgf L)

end HadLintest

end

end PCP.DHK
