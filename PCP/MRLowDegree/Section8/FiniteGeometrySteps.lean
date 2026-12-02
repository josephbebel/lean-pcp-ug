import PCP.MRLowDegree.Section8.Canonical.SamplerCounting
import PCP.MRLowDegree.Section8.Chart.Diagonal
import PCP.Composition.Soundness
import PCP.Composition.PaperSoundness
import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite counting and probability steps for Section 8

Elementary finite counting and probability lemmas used in Sections 7 and 8 of Moshkovitz–Raz
(MR), *Sub-constant error low degree test of almost-linear size*, in particular in Lemma 8.1. The
geometric arguments prove that certain maps have fibers of constant size, or that certain events
are rare; the lemmas here turn such facts into the cardinality and probability statements the
proofs need:

* decompositions and averages along a map with constant fibers (uniform pushforward, Fubini);
* conditioning a uniform sample on a large event;
* conversion between probability bounds and counting bounds;
* Jensen's inequality `(E Z)² ≤ E[Z²]` and the two-sample form `Pr[E]²`, with removal of the
  diagonal pairs;
* subtracting a bad event, and extracting a witness from a positive probability.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open Probability

noncomputable section

/-! ## Counting along maps with constant fibers -/

/--
The domain of a map `sample : Ω → Point` is equivalent to the sigma type of its fibers.
-/
def finiteFiberTotalEquivSigma {Ω Point : Type*} (sample : Ω → Point) :
    Ω ≃ Sigma (fun point : Point => {ω : Ω // sample ω = point}) where
  toFun ω := ⟨sample ω, ⟨ω, rfl⟩⟩
  invFun pointFiber := pointFiber.2.1
  left_inv ω := by rfl
  right_inv pointFiber := by
    rcases pointFiber with ⟨point, ω, hω⟩
    cases hω
    rfl

/-- Cardinal decomposition of a finite domain as the sum of target-fiber sizes. -/
theorem card_eq_sum_fiber_cards {Ω Point : Type*}
    [Fintype Ω] [Fintype Point] [DecidableEq Point]
    (sample : Ω → Point) :
    Fintype.card Ω = ∑ point : Point, Fintype.card {ω : Ω // sample ω = point} := by
  classical
  rw [Fintype.card_congr (finiteFiberTotalEquivSigma sample), Fintype.card_sigma]

/--
If every fiber of `sample : Ω → Point` has `N` points, then `|Ω| = |Point| * N`.
-/
theorem card_eq_target_mul_of_constant_fiber {Ω Point : Type*}
    [Fintype Ω] [Fintype Point] [DecidableEq Point]
    (sample : Ω → Point) (N : ℕ)
    (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N) :
    Fintype.card Ω = Fintype.card Point * N := by
  classical
  rw [card_eq_sum_fiber_cards sample]
  calc
    (∑ point : Point, Fintype.card {ω : Ω // sample ω = point}) =
        ∑ _point : Point, N := by
          apply Finset.sum_congr rfl
          intro point _hpoint
          exact hfiber point
    _ = Fintype.card Point * N := by
          simp [Finset.sum_const, Nat.mul_comm]

/--
If all fibers of a dependent sigma type have the same nonzero cardinality, the uniform average
over the sigma type is the average over the base of the uniform fiber averages.

This is the Fubini form of the paper's "counting in several manners" steps.
-/
theorem avg_sigma_eq_avg_fiber_avg_of_fiber_card_const
    {α : Type*} {β : α → Type*}
    [Fintype α] [Nonempty α] [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (N : ℕ) (hcard : ∀ a, Fintype.card (β a) = N)
    (Z : Sigma β → ℝ) :
    Probability.avg Z = Probability.avg (fun a : α => Probability.avg (fun b : β a => Z ⟨a, b⟩)) := by
  classical
  have hN_pos_nat : 0 < N := by
    rcases (inferInstance : Nonempty α) with ⟨a⟩
    rw [← hcard a]
    exact Fintype.card_pos
  have hN_ne : (N : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hN_pos_nat
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hcard_sigma :
      Fintype.card (Sigma β) = Fintype.card α * N := by
    rw [Fintype.card_sigma]
    calc
      (∑ a : α, Fintype.card (β a)) = ∑ _a : α, N := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact hcard a
      _ = Fintype.card α * N := by
        simp
  have hinner :
      (∑ a : α, (∑ b : β a, Z ⟨a, b⟩) / (Fintype.card (β a) : ℝ)) =
        ∑ a : α, (∑ b : β a, Z ⟨a, b⟩) / (N : ℝ) := by
    apply Finset.sum_congr rfl
    intro a _ha
    rw [hcard a]
  unfold Probability.avg
  rw [Fintype.sum_sigma, hcard_sigma, Nat.cast_mul, hinner]
  field_simp [hN_ne, hα_ne]
  have hsum_div :
      (∑ a : α, (∑ b : β a, Z ⟨a, b⟩) / (N : ℝ)) =
        (∑ a : α, ∑ b : β a, Z ⟨a, b⟩) / (N : ℝ) := by
    calc
      (∑ a : α, (∑ b : β a, Z ⟨a, b⟩) / (N : ℝ)) =
          ∑ a : α, (∑ b : β a, Z ⟨a, b⟩) * (N : ℝ)⁻¹ := by
            apply Finset.sum_congr rfl
            intro a _ha
            rw [div_eq_mul_inv]
      _ = (∑ a : α, ∑ b : β a, Z ⟨a, b⟩) * (N : ℝ)⁻¹ := by
            rw [Finset.sum_mul]
      _ = (∑ a : α, ∑ b : β a, Z ⟨a, b⟩) / (N : ℝ) := by
            rw [div_eq_mul_inv]
  rw [hsum_div]
  rw [mul_comm (N : ℝ), div_mul_cancel₀ _ hN_ne]

/--
If the map `sample` has nonempty fibers of constant size, the uniform average over `Ω` is the
average over `Point` of the uniform averages over the fibers.

In Lemma 8.1, `sample` sends an ordered transverse hyperplane pair `(s₁, s₂)` to its
codimension-two intersection `a`, and the geometric input is that all fibers `S_a` have the same
cardinality.
-/
theorem avg_eq_avg_map_fiber_avg_of_fiber_card_const
    {Ω Point : Type*} [Fintype Ω] [Fintype Point] [DecidableEq Point] [Nonempty Point]
    (sample : Ω → Point)
    [∀ point : Point, Nonempty {ω : Ω // sample ω = point}]
    (N : ℕ)
    (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N)
    (Z : Ω → ℝ) :
    Probability.avg Z =
      Probability.avg
        (fun point : Point =>
          Probability.avg (fun ω : {ω : Ω // sample ω = point} => Z ω.1)) := by
  classical
  let β : Point → Type _ := fun point => {ω : Ω // sample ω = point}
  let e : Ω ≃ Sigma β := finiteFiberTotalEquivSigma sample
  have hreindex :
      Probability.avg Z = Probability.avg (fun pointFiber : Sigma β => Z pointFiber.2.1) := by
    unfold Probability.avg
    rw [Fintype.card_congr e]
    congr 1
    exact
      Fintype.sum_equiv e
        (fun ω : Ω => Z ω)
        (fun pointFiber : Sigma β => Z pointFiber.2.1)
        (fun _ω => rfl)
  rw [hreindex]
  exact
    avg_sigma_eq_avg_fiber_avg_of_fiber_card_const
      (α := Point) (β := β) N hfiber
      (fun pointFiber : Sigma β => Z pointFiber.2.1)

/--
Event-probability version of
`avg_eq_avg_map_fiber_avg_of_fiber_card_const`.
-/
theorem eventProb_eq_avg_map_fiber_eventProb_of_fiber_card_const
    {Ω Point : Type*} [Fintype Ω] [Fintype Point] [DecidableEq Point] [Nonempty Point]
    (sample : Ω → Point)
    [∀ point : Point, Nonempty {ω : Ω // sample ω = point}]
    (N : ℕ)
    (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N)
    (E : Ω → Prop) :
    eventProb E =
      Probability.avg
        (fun point : Point =>
          eventProb (fun ω : {ω : Ω // sample ω = point} => E ω.1)) := by
  classical
  change Probability.avg (fun ω : Ω => if E ω then (1 : ℝ) else 0) =
    Probability.avg
      (fun point : Point =>
        Probability.avg
          (fun ω : {ω : Ω // sample ω = point} =>
            if E ω.1 then (1 : ℝ) else 0))
  exact avg_eq_avg_map_fiber_avg_of_fiber_card_const sample N hfiber
    (fun ω : Ω => if E ω then (1 : ℝ) else 0)

/--
If the map `sample` has nonempty fibers of constant size, the pushforward of the uniform
distribution on `Ω` is the uniform distribution on `Point`.

In MR Lemma 8.1 this takes the uniform transverse ordered pair to a uniform codimension-two flat,
once the number `|S_a|` of transverse ordered pairs over `a` is shown to be independent of `a`.
-/
theorem eventProb_preimage_eq_eventProb_of_fiber_card_const
    {Ω Point : Type*} [Fintype Ω] [Fintype Point] [DecidableEq Point] [Nonempty Point]
    (sample : Ω → Point)
    [∀ point : Point, Nonempty {ω : Ω // sample ω = point}]
    (N : ℕ)
    (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N)
    (E : Point → Prop) :
    eventProb (fun ω : Ω => E (sample ω)) = eventProb E := by
  classical
  rw [eventProb_eq_avg_map_fiber_eventProb_of_fiber_card_const sample N hfiber]
  unfold eventProb Probability.avg
  apply congrArg (fun x : ℝ => x / (Fintype.card Point : ℝ))
  apply Finset.sum_congr rfl
  intro point _hpoint
  have hevent :
      (fun ω : {ω : Ω // sample ω = point} => E (sample ω.1)) =
        fun _ω : {ω : Ω // sample ω = point} => E point := by
    funext ω
    rw [ω.2]
  rw [hevent]
  by_cases hE : E point
  · have hcard : (Fintype.card {ω : Ω // sample ω = point} : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := {ω : Ω // sample ω = point}))
    simp [hE, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [hE]

/--
Average version of `eventProb_preimage_eq_eventProb_of_fiber_card_const`: if the map `sample` has
nonempty fibers of constant size, the uniform average of `g ∘ sample` over `Ω` equals the uniform
average of `g` over `Point`.
-/
theorem avg_preimage_eq_avg_of_fiber_card_const
    {Ω Point : Type*} [Fintype Ω] [Fintype Point] [DecidableEq Point] [Nonempty Point]
    (sample : Ω → Point)
    [∀ point : Point, Nonempty {ω : Ω // sample ω = point}]
    (N : ℕ)
    (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N)
    (g : Point → ℝ) :
    Probability.avg (fun ω : Ω => g (sample ω)) = Probability.avg g := by
  classical
  rw [avg_eq_avg_map_fiber_avg_of_fiber_card_const sample N hfiber
    (fun ω : Ω => g (sample ω))]
  refine Probability.avg_eq_of_const (fun point => ?_)
  have hconst :
      (fun ω : {ω : Ω // sample ω = point} => g (sample ω.1)) =
        fun _ω : {ω : Ω // sample ω = point} => g point := by
    funext ω
    rw [ω.2]
  rw [hconst]
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card {ω : Ω // sample ω = point} : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hcard]

/-- A map with nonempty fibers of constant size satisfies `PointMarginalDomination`. -/
theorem pointMarginalDomination_of_fiber_card_const
    {Ω Point : Type*} [Fintype Ω] [Fintype Point] [DecidableEq Point] [Nonempty Point]
    (sample : Ω → Point)
    [∀ point : Point, Nonempty {ω : Ω // sample ω = point}]
    (N : ℕ)
    (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N) :
    PointMarginalDomination sample := by
  intro E
  exact le_of_eq (eventProb_preimage_eq_eventProb_of_fiber_card_const sample N hfiber E)

/-! ## Conditioning and restricted-sampler lower bounds -/

/--
Conditioning a uniform finite sample on a nonempty predicate `Good` multiplies an event
probability by at most `|Ω| / |Good|`.

In MR §8 this moves a list-decoding event proved for all ordered pairs to the sampler restricted
to pairs with a given incidence. The paper absorbs the ratio into its slack parameters.
-/
theorem eventProb_subtype_preimage_le_card_div_card_subtype_mul
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Good E : Ω → Prop) [DecidablePred Good] [DecidablePred E]
    (hΩ_pos : 0 < Fintype.card Ω)
    (hGood_pos : 0 < Fintype.card {ω : Ω // Good ω}) :
    eventProb (fun ω : {ω : Ω // Good ω} => E ω.1) ≤
      (Fintype.card Ω : ℝ) / (Fintype.card {ω : Ω // Good ω} : ℝ) *
        eventProb E := by
  classical
  have hsub_event :
      eventProb (fun ω : {ω : Ω // Good ω} => E ω.1) =
        (Fintype.card {ω : {ω : Ω // Good ω} // E ω.1} : ℝ) /
          (Fintype.card {ω : Ω // Good ω} : ℝ) := by
    rw [eventProb_eq_card_subtype_div]
  have hfull_event :
      eventProb E = (Fintype.card {ω : Ω // E ω} : ℝ) /
        (Fintype.card Ω : ℝ) := by
    rw [eventProb_eq_card_subtype_div]
  have hcard :
      Fintype.card {ω : {ω : Ω // Good ω} // E ω.1} ≤
        Fintype.card {ω : Ω // E ω} := by
    let toFull :
        {ω : {ω : Ω // Good ω} // E ω.1} → {ω : Ω // E ω} :=
      fun ω => ⟨ω.1.1, ω.2⟩
    have hinj : Function.Injective toFull := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {ω : Ω // E ω} => z.1) hxy
    exact Fintype.card_le_of_injective toFull hinj
  have hcard_real :
      (Fintype.card {ω : {ω : Ω // Good ω} // E ω.1} : ℝ) ≤
        Fintype.card {ω : Ω // E ω} := by
    exact_mod_cast hcard
  have hΩ_real_pos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast hΩ_pos
  have hGood_real_pos : (0 : ℝ) < Fintype.card {ω : Ω // Good ω} := by
    exact_mod_cast hGood_pos
  calc
    eventProb (fun ω : {ω : Ω // Good ω} => E ω.1)
        =
          (Fintype.card {ω : {ω : Ω // Good ω} // E ω.1} : ℝ) /
            (Fintype.card {ω : Ω // Good ω} : ℝ) := hsub_event
    _ ≤
          (Fintype.card {ω : Ω // E ω} : ℝ) /
            (Fintype.card {ω : Ω // Good ω} : ℝ) := by
        exact div_le_div_of_nonneg_right hcard_real hGood_real_pos.le
    _ =
          (Fintype.card Ω : ℝ) /
              (Fintype.card {ω : Ω // Good ω} : ℝ) *
            ((Fintype.card {ω : Ω // E ω} : ℝ) /
              (Fintype.card Ω : ℝ)) := by
        field_simp [hΩ_real_pos.ne', hGood_real_pos.ne']
    _ =
          (Fintype.card Ω : ℝ) /
              (Fintype.card {ω : Ω // Good ω} : ℝ) *
            eventProb E := by
        rw [hfull_event]

/--
Conditional bad-event bound from a lower bound on the conditioning event.

If `Bad` has ambient probability at most `δ` and the conditioning predicate
`Good` has ambient probability at least `η > 0`, then the probability of `Bad`
inside the uniform `Good`-subtype is at most `δ / η`.
-/
theorem eventProb_subtype_bad_le_div_of_eventProb_bad_le_of_le_eventProb_good
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Good Bad : Ω → Prop) [DecidablePred Good] [DecidablePred Bad]
    [Nonempty {ω : Ω // Good ω}]
    {δ η : ℝ}
    (hBad : eventProb Bad ≤ δ)
    (hGood : η ≤ eventProb Good)
    (hη_pos : 0 < η) :
    eventProb (fun ω : {ω : Ω // Good ω} => Bad ω.1) ≤ δ / η := by
  classical
  have hΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos
  have hGood_pos : 0 < Fintype.card {ω : Ω // Good ω} := Fintype.card_pos
  have hcond :=
    eventProb_subtype_preimage_le_card_div_card_subtype_mul
      (Ω := Ω) Good Bad hΩ_pos hGood_pos
  have hGood_card :
      η * (Fintype.card Ω : ℝ) ≤
        (Fintype.card {ω : Ω // Good ω} : ℝ) := by
    rw [eventProb_eq_card_subtype_div Good] at hGood
    have hΩ_real_pos : (0 : ℝ) < Fintype.card Ω := by
      exact_mod_cast hΩ_pos
    rw [le_div_iff₀ hΩ_real_pos] at hGood
    exact hGood
  have hratio :
      (Fintype.card Ω : ℝ) / (Fintype.card {ω : Ω // Good ω} : ℝ) ≤
        1 / η := by
    have hGood_real_pos : (0 : ℝ) < Fintype.card {ω : Ω // Good ω} := by
      exact_mod_cast hGood_pos
    field_simp [hGood_real_pos.ne', hη_pos.ne']
    nlinarith [hGood_card]
  calc
    eventProb (fun ω : {ω : Ω // Good ω} => Bad ω.1)
        ≤
          (Fintype.card Ω : ℝ) /
              (Fintype.card {ω : Ω // Good ω} : ℝ) *
            eventProb Bad := hcond
    _ ≤ (1 / η) * δ := by
        exact mul_le_mul hratio hBad (eventProb_nonneg Bad) (by positivity)
    _ = δ / η := by ring

/--
Restricted-sampler lower bound with the exact conditioning loss.

If an ambient event `E` has probability at least `1 - δ`, and the conditioning
event `Good` has probability at least `η > 0`, then `E` has probability at
least `1 - δ/η` under the uniform `Good`-subtype.
-/
theorem eventProb_subtype_event_ge_one_sub_div_of_eventProb_ge_of_le_eventProb_good
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Good E : Ω → Prop) [DecidablePred Good] [DecidablePred E]
    [Nonempty {ω : Ω // Good ω}]
    {δ η : ℝ}
    (hE : 1 - δ ≤ eventProb E)
    (hGood : η ≤ eventProb Good)
    (hη_pos : 0 < η) :
    1 - δ / η ≤ eventProb (fun ω : {ω : Ω // Good ω} => E ω.1) := by
  classical
  have hbad : eventProb (fun ω : Ω => ¬ E ω) ≤ δ := by
    have hcomp := eventProb_not_eq_one_sub E
    rw [hcomp]
    linarith
  have hsub_bad :
      eventProb (fun ω : {ω : Ω // Good ω} => ¬ E ω.1) ≤ δ / η :=
    eventProb_subtype_bad_le_div_of_eventProb_bad_le_of_le_eventProb_good
      (Ω := Ω) Good (fun ω : Ω => ¬ E ω) hbad hGood hη_pos
  have hsub_comp :=
    eventProb_not_eq_one_sub
      (Ω := {ω : Ω // Good ω})
      (E := fun ω : {ω : Ω // Good ω} => E ω.1)
  rw [hsub_comp] at hsub_bad
  linarith

/--
Restricted-sampler lower bound from a small excluded event.

If `E` has ambient probability at least `1 - δ`, and the excluded event
`¬ Good` has probability at most `ε < 1`, then conditioning on `Good` preserves
`E` with probability at least `1 - δ/(1 - ε)`.
-/
theorem eventProb_subtype_event_ge_one_sub_div_one_sub_of_eventProb_ge_of_not_good_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Good E : Ω → Prop) [DecidablePred Good] [DecidablePred E]
    [Nonempty {ω : Ω // Good ω}]
    {δ ε : ℝ}
    (hE : 1 - δ ≤ eventProb E)
    (hNotGood : eventProb (fun ω : Ω => ¬ Good ω) ≤ ε)
    (hε_lt_one : ε < 1) :
    1 - δ / (1 - ε) ≤
      eventProb (fun ω : {ω : Ω // Good ω} => E ω.1) := by
  classical
  have hGood : 1 - ε ≤ eventProb Good := by
    have hcomp := eventProb_not_eq_one_sub Good
    rw [hcomp] at hNotGood
    linarith
  exact
    eventProb_subtype_event_ge_one_sub_div_of_eventProb_ge_of_le_eventProb_good
      (Ω := Ω) Good E hE hGood (by linarith)

/--
Additive form of the previous bound: if `Pr[E] ≥ 1 - δ`, `Pr[¬ Good] ≤ ε < 1` and
`δ / (1 - ε) ≤ δ + ε`, then `E` has probability at least `1 - δ - ε` under the uniform
`Good`-subtype.
-/
theorem eventProb_subtype_event_ge_one_sub_delta_sub_epsilon
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Good E : Ω → Prop) [DecidablePred Good] [DecidablePred E]
    [Nonempty {ω : Ω // Good ω}]
    {δ ε : ℝ}
    (hE : 1 - δ ≤ eventProb E)
    (hNotGood : eventProb (fun ω : Ω => ¬ Good ω) ≤ ε)
    (hε_lt_one : ε < 1)
    (hslack : δ / (1 - ε) ≤ δ + ε) :
    1 - δ - ε ≤
      eventProb (fun ω : {ω : Ω // Good ω} => E ω.1) := by
  have h :=
    eventProb_subtype_event_ge_one_sub_div_one_sub_of_eventProb_ge_of_not_good_le
      (Ω := Ω) Good E hE hNotGood hε_lt_one
  linarith

/--
If a fiber is contained in a finite bad event with at most `N` points, then the
fiber has at most `N` points.
-/
theorem finiteFiberPreimageFinset_card_le_of_subset {Ω Point : Type*} [Fintype Ω]
    (sample : Ω → Point) (Bad : Ω → Prop) (point : Point) {N : ℕ}
    [DecidablePred Bad]
    (hsubset : ∀ ω : Ω, sample ω = point → Bad ω)
    (hbad : ((Finset.univ : Finset Ω).filter Bad).card ≤ N) :
    (finiteFiberPreimageFinset sample point).card ≤ N := by
  classical
  exact (Finset.card_le_card (by
    intro ω hω
    simp [finiteFiberPreimageFinset] at hω ⊢
    exact hsubset ω hω)).trans hbad

/--
If the sample space has size `|Point| * N` and `Pr[E] ≤ 1 / |Point|`, then `|E| ≤ N`.
-/
theorem card_event_le_of_eventProb_le_inv_card_of_card_eq_mul
    {Ω Point : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Point] [Nonempty Point]
    (E : Ω → Prop) [DecidablePred E] (N : ℕ)
    (hcard : Fintype.card Ω = Fintype.card Point * N)
    (hprob : eventProb E ≤ 1 / (Fintype.card Point : ℝ)) :
    ((Finset.univ : Finset Ω).filter E).card ≤ N := by
  classical
  by_cases hN : N = 0
  · have hΩ : Fintype.card Ω = 0 := by
      simp [hcard, hN]
    have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hΩ
    simp [hN]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hpoint_pos_nat : 0 < Fintype.card Point := Fintype.card_pos
    have hpoint_pos : (0 : ℝ) < (Fintype.card Point : ℝ) := by
      exact_mod_cast hpoint_pos_nat
    have hNposR : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast hNpos
    have hden_pos : (0 : ℝ) < (Fintype.card Point : ℝ) * (N : ℝ) :=
      mul_pos hpoint_pos hNposR
    have hprob_card :
        (Fintype.card {ω : Ω // E ω} : ℝ) /
            ((Fintype.card Point : ℝ) * (N : ℝ)) ≤
          1 / (Fintype.card Point : ℝ) := by
      have hprob' := hprob
      rw [eventProb_eq_card_subtype_div E, hcard] at hprob'
      simpa [Nat.cast_mul] using hprob'
    have hbad_real : (Fintype.card {ω : Ω // E ω} : ℝ) ≤ (N : ℝ) := by
      have hmul := (div_le_iff₀ hden_pos).mp hprob_card
      have hright :
          (1 / (Fintype.card Point : ℝ)) *
              ((Fintype.card Point : ℝ) * (N : ℝ)) = (N : ℝ) := by
        field_simp [ne_of_gt hpoint_pos]
      nlinarith
    have hbad_nat : Fintype.card {ω : Ω // E ω} ≤ N := by
      exact_mod_cast hbad_real
    simpa [Fintype.card_subtype] using hbad_nat

/--
If `Pr[E] ≤ 1 / |Point|`, then `|E| ≤ ⌊|Ω| / |Point|⌋`. No factorization of `|Ω|` is needed:
the probability bound gives `|E| * |Point| ≤ |Ω|`.
-/
theorem card_event_le_card_div_of_eventProb_le_inv_card
    {Ω Point : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Point] [Nonempty Point]
    (E : Ω → Prop) [DecidablePred E]
    (hprob : eventProb E ≤ 1 / (Fintype.card Point : ℝ)) :
    ((Finset.univ : Finset Ω).filter E).card ≤
      Fintype.card Ω / Fintype.card Point := by
  classical
  have hpoint_pos_nat : 0 < Fintype.card Point := Fintype.card_pos
  have hpoint_pos : (0 : ℝ) < (Fintype.card Point : ℝ) := by
    exact_mod_cast hpoint_pos_nat
  -- From `|E|/|Ω| ≤ 1/|Point|` deduce `|E| * |Point| ≤ |Ω|`.
  have hmul_nat : ((Finset.univ : Finset Ω).filter E).card * Fintype.card Point ≤
      Fintype.card Ω := by
    have hcardE : ((Finset.univ : Finset Ω).filter E).card =
        Fintype.card {ω : Ω // E ω} := by
      rw [Fintype.card_subtype]
    have hprob' := hprob
    rw [eventProb_eq_card_subtype_div E] at hprob'
    by_cases hΩ : (Fintype.card Ω : ℝ) = 0
    · -- `|Ω| = 0` makes `Ω` empty, so the filter is empty.
      have : Fintype.card Ω = 0 := by exact_mod_cast hΩ
      have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp this
      simp
    · have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hΩ)
      have hmul_real :
          (Fintype.card {ω : Ω // E ω} : ℝ) * (Fintype.card Point : ℝ) ≤
            (Fintype.card Ω : ℝ) := by
        rw [div_le_div_iff₀ hΩ_pos hpoint_pos] at hprob'
        simpa [one_mul] using hprob'
      have hmul_real' :
          (((Finset.univ : Finset Ω).filter E).card : ℝ) *
              (Fintype.card Point : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        rw [hcardE]; exact hmul_real
      exact_mod_cast hmul_real'
  exact (Nat.le_div_iff_mul_le hpoint_pos_nat).mpr hmul_nat

/--
If the fiber of `sample` over `point` has probability at most `1 / |Point|`, it has at most
`⌊|Ω| / |Point|⌋` points.
-/
theorem finiteFiberPreimageFinset_card_le_of_eventProb_fiber_le_inv_card
    {Ω Point : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Point] [Nonempty Point]
    (sample : Ω → Point)
    (point : Point)
    (hprob :
      eventProb (fun ω : Ω => sample ω = point) ≤ 1 / (Fintype.card Point : ℝ)) :
    (finiteFiberPreimageFinset sample point).card ≤
      Fintype.card Ω / Fintype.card Point := by
  classical
  have hcount := card_event_le_card_div_of_eventProb_le_inv_card
    (Point := Point) (E := fun ω : Ω => sample ω = point) hprob
  simpa [finiteFiberPreimageFinset] using hcount

/--
If every point of `Point` is hit by `sample` with probability at most `1 / |Point|`, then
`sample` satisfies `PointMarginalDomination`: every event in `Point` has at most its uniform
mass, by the union bound over its points. The counting analogue is
`pointMarginalDomination_of_card_fiber_le_expected`.
-/
theorem pointMarginalDomination_of_singleton_eventProb_le_uniform
    {Ω Point : Type*} [Fintype Ω] [Fintype Point] [Nonempty Point]
    (sample : Ω → Point)
    (hfiber :
      ∀ point : Point,
        eventProb (fun ω : Ω => sample ω = point) ≤
          1 / (Fintype.card Point : ℝ)) :
    PointMarginalDomination sample := by
  classical
  intro E
  have hpre_eq :
      (fun ω : Ω => E (sample ω)) =
        fun ω : Ω => ∃ point : {point : Point // E point}, sample ω = point.1 := by
    funext ω
    apply propext
    constructor
    · intro hE
      exact ⟨⟨sample ω, hE⟩, rfl⟩
    · rintro ⟨point, hpoint⟩
      rw [hpoint]
      exact point.2
  rw [hpre_eq]
  have hunion := eventProb_exists_le_sum
    (Ω := Ω) (ι := {point : Point // E point})
    (E := fun point ω => sample ω = point.1)
  have hsum_le :
      (∑ point : {point : Point // E point},
          eventProb (fun ω : Ω => sample ω = point.1)) ≤
        ∑ _point : {point : Point // E point}, 1 / (Fintype.card Point : ℝ) := by
    apply Finset.sum_le_sum
    intro point _hpoint
    exact hfiber point.1
  have htarget :
      (∑ _point : {point : Point // E point}, 1 / (Fintype.card Point : ℝ)) =
        eventProb E := by
    rw [eventProb_eq_card_subtype_div E]
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  exact hunion.trans (hsum_le.trans (le_of_eq htarget))

/-! ## Uniform averages, Jensen's inequality and diagonal masses -/

/-- Monotonicity of the finite uniform average. -/
theorem avg_le_avg_of_pointwise {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    Probability.avg f ≤ Probability.avg g := by
  classical
  unfold Probability.avg
  apply div_le_div_of_nonneg_right
  · exact Finset.sum_le_sum fun ω _hω => hfg ω
  · exact Nat.cast_nonneg _

/-- The finite uniform average of a constant function is that constant. -/
theorem avg_const_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (c : ℝ) :
    Probability.avg (fun _ω : Ω => c) = c := by
  classical
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hcard]

/-- The finite uniform average commutes with pointwise subtraction. -/
theorem avg_sub_eq_sub_avg {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℝ) :
    Probability.avg (fun ω : Ω => f ω - g ω) = Probability.avg f - Probability.avg g := by
  classical
  unfold Probability.avg
  rw [Finset.sum_sub_distrib]
  ring

/--
Jensen's inequality for the uniform average: `(E Z)² ≤ E[Z²]`.

This is the convexity step in MR Lemma 8.1, applied after the hyperplane/point consistency
assumption has been rewritten as an average of fiber probabilities.
-/
theorem avg_sq_le_avg_square {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) :
    Probability.avg Z ^ 2 ≤ Probability.avg (fun ω : Ω => Z ω ^ 2) := by
  classical
  unfold Probability.avg
  simpa using
    (sum_div_card_sq_le_sum_sq_div_card
      (s := (Finset.univ : Finset Ω)) (f := Z))

/--
If `0 ≤ γ ≤ E Z`, then `γ² ≤ E[Z²]`.
-/
theorem sq_le_avg_square_of_le_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma) (hgamma : gamma ≤ Probability.avg Z) :
    gamma ^ 2 ≤ Probability.avg (fun ω : Ω => Z ω ^ 2) := by
  have hJ := avg_sq_le_avg_square Z
  nlinarith

/--
Jensen's inequality for averages of fiber probabilities: if `0 ≤ γ` is at most the average over
`a` of `Pr_{Ω a}[E a]`, then `γ²` is at most the average of the squares.

In Lemma 8.1 this is applied to `a, x ↦ Pr_{s ⊃ a}[I_{s,a,x}]`.
-/
theorem sq_le_avg_fiber_eventProb_square_of_le_avg_fiber_eventProb
    {A : Type*} {Ω : A → Type*} [Fintype A] [Nonempty A]
    [∀ a, Fintype (Ω a)]
    (E : ∀ a, Ω a → Prop) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (hgamma : gamma ≤ Probability.avg (fun a : A => eventProb (E a))) :
    gamma ^ 2 ≤ Probability.avg (fun a : A => eventProb (E a) ^ 2) :=
  sq_le_avg_square_of_le_avg
    (fun a : A => eventProb (E a)) hgamma_nonneg hgamma

/--
If `0 < H` and every fiber has cardinality at least `H`, the average over `a` of `1 / |Ω a|`,
the diagonal mass of two independent samples in the fiber, is at most `1 / H`.

In MR Lemma 8.1: given the common codimension-two space, the two sampled hyperplanes coincide
with probability at most `1 / H`.
-/
theorem avg_inv_card_le_inv_card_of_card_ge
    {A : Type*} {Ω : A → Type*} [Fintype A] [Nonempty A]
    [∀ a, Fintype (Ω a)] {H : ℕ}
    (hHpos : 0 < H) (hcard : ∀ a : A, H ≤ Fintype.card (Ω a)) :
    Probability.avg (fun a : A => 1 / (Fintype.card (Ω a) : ℝ)) ≤
      1 / (H : ℝ) := by
  have hpoint :
      Probability.avg (fun a : A => 1 / (Fintype.card (Ω a) : ℝ)) ≤
        Probability.avg (fun _a : A => 1 / (H : ℝ)) := by
    apply avg_le_avg_of_pointwise
    intro a
    have hHreal : 0 < (H : ℝ) := by exact_mod_cast hHpos
    have hcardreal : (H : ℝ) ≤ (Fintype.card (Ω a) : ℝ) := by
      exact_mod_cast hcard a
    exact one_div_le_one_div_of_le hHreal hcardreal
  rw [avg_const_eq] at hpoint
  exact hpoint

/-! ## Product probability and diagonal-removal steps -/

/-- Independent product events multiply under the finite uniform distribution. -/
theorem eventProb_prod_and_eq_mul
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (E : A → Prop) (G : B → Prop) :
    eventProb (fun p : A × B => E p.1 ∧ G p.2) = eventProb E * eventProb G := by
  classical
  rw [eventProb_prod_eq_avg_right]
  have hfiber : ∀ a : A,
      eventProb (fun b : B => E a ∧ G b) =
        (if E a then (1 : ℝ) else 0) * eventProb G := by
    intro a
    by_cases ha : E a
    · simp [ha]
    · simp [ha, eventProb_false]
  calc
    Probability.avg (fun a : A => eventProb (fun b : B => E a ∧ G b)) =
        Probability.avg (fun a : A => (if E a then (1 : ℝ) else 0) * eventProb G) := by
          exact Probability.avg_eq_of_const hfiber
    _ = eventProb E * eventProb G := by
          unfold eventProb Probability.avg
          rw [← Finset.sum_mul]
          ring

/-- The probability that two independent samples both satisfy `E` is `Pr[E]^2`. -/
theorem eventProb_prod_same_event_and_eq_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    eventProb (fun p : Ω × Ω => E p.1 ∧ E p.2) = eventProb E ^ 2 := by
  rw [eventProb_prod_and_eq_mul E E]
  ring

/--
If `0 ≤ γ ≤ Pr[E]`, then two independent samples both satisfy `E` with probability at least
`γ²`.
-/
theorem sq_le_eventProb_prod_same_event_of_le_eventProb
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma) (hgamma : gamma ≤ eventProb E) :
    gamma ^ 2 ≤ eventProb (fun p : Ω × Ω => E p.1 ∧ E p.2) := by
  rw [eventProb_prod_same_event_and_eq_sq]
  nlinarith [eventProb_nonneg E]

/--
Removing the diagonal from a pair event costs at most the diagonal mass
`1 / |Ω|`.
-/
theorem eventProb_event_and_not_diag_ge_sub_inv_card
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (E : Ω × Ω → Prop) :
    eventProb E - 1 / (Fintype.card Ω : ℝ) ≤
      eventProb (fun p : Ω × Ω => E p ∧ p.1 ≠ p.2) := by
  classical
  let Strict : Ω × Ω → Prop := fun p => E p ∧ p.1 ≠ p.2
  let Diag : Ω × Ω → Prop := fun p => p.1 = p.2
  have hcover : eventProb E ≤ eventProb (fun p : Ω × Ω => Strict p ∨ Diag p) := by
    apply eventProb_mono
    intro p hp
    by_cases hdiag : p.1 = p.2
    · exact Or.inr hdiag
    · exact Or.inl ⟨hp, hdiag⟩
  have hor :
      eventProb (fun p : Ω × Ω => Strict p ∨ Diag p) ≤
        eventProb Strict + eventProb Diag :=
    eventProb_or_le Strict Diag
  have hdiag : eventProb Diag = 1 / (Fintype.card Ω : ℝ) := by
    simpa [Diag] using eventProb_section8PairDiagonal_eq_inv_card (V := Ω)
  change eventProb E - 1 / (Fintype.card Ω : ℝ) ≤ eventProb Strict
  nlinarith

/--
If `0 ≤ γ ≤ Pr[E]`, two independent samples are distinct and both satisfy `E` with probability
at least `γ² - 1 / |Ω|` (the diagonal correction of Lemma 8.1).
-/
theorem sq_sub_inv_card_le_eventProb_prod_same_event_and_ne_of_le_eventProb
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (E : Ω → Prop) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma) (hgamma : gamma ≤ eventProb E) :
    gamma ^ 2 - 1 / (Fintype.card Ω : ℝ) ≤
      eventProb (fun p : Ω × Ω => E p.1 ∧ E p.2 ∧ p.1 ≠ p.2) := by
  have hsq := sq_le_eventProb_prod_same_event_of_le_eventProb E hgamma_nonneg hgamma
  have hdiag := eventProb_event_and_not_diag_ge_sub_inv_card
    (Ω := Ω) (fun p : Ω × Ω => E p.1 ∧ E p.2)
  have hdiag' :
      (eventProb (fun p : Ω × Ω => E p.1 ∧ E p.2)) -
          1 / (Fintype.card Ω : ℝ) ≤
        eventProb (fun p : Ω × Ω => E p.1 ∧ E p.2 ∧ p.1 ≠ p.2) := by
    simpa [and_assoc] using hdiag
  nlinarith

/--
Fiberwise independent sampling converts squared event probabilities into
probabilities of two independent samples satisfying the same event.
-/
theorem avg_fiber_pair_eventProb_same_event_eq_avg_eventProb_square
    {A : Type*} {Ω : A → Type*} [Fintype A]
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (E : ∀ a, Ω a → Prop) :
    Probability.avg
        (fun a : A =>
          eventProb (fun p : Ω a × Ω a => E a p.1 ∧ E a p.2)) =
      Probability.avg (fun a : A => eventProb (E a) ^ 2) := by
  apply Probability.avg_eq_of_const
  intro a
  exact eventProb_prod_same_event_and_eq_sq (E a)

/--
The convexity step in pair-sampling form: if the average fiber event probability is at least
`γ ≥ 0`, then after choosing a base point and two independent fiber elements, both fiber events
occur with probability at least `γ²`.
-/
theorem sq_le_avg_fiber_pair_eventProb_same_event_of_le_avg_fiber_eventProb
    {A : Type*} {Ω : A → Type*} [Fintype A] [Nonempty A]
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (E : ∀ a, Ω a → Prop) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (hgamma : gamma ≤ Probability.avg (fun a : A => eventProb (E a))) :
    gamma ^ 2 ≤
      Probability.avg
        (fun a : A =>
          eventProb (fun p : Ω a × Ω a => E a p.1 ∧ E a p.2)) := by
  rw [avg_fiber_pair_eventProb_same_event_eq_avg_eventProb_square E]
  exact sq_le_avg_fiber_eventProb_square_of_le_avg_fiber_eventProb
    E hgamma_nonneg hgamma

/--
Averaged diagonal removal: under the hypothesis of the previous lemma, two independent fiber
elements are distinct and both satisfy the event with probability at least
`γ² - E_a[1 / |Ω_a|]`.
-/
theorem sq_sub_avg_inv_card_le_avg_fiber_pair_eventProb_and_ne_of_le_avg_fiber_eventProb
    {A : Type*} {Ω : A → Type*} [Fintype A] [Nonempty A]
    [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)] [∀ a, Nonempty (Ω a)]
    (E : ∀ a, Ω a → Prop) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (hgamma : gamma ≤ Probability.avg (fun a : A => eventProb (E a))) :
    gamma ^ 2 - Probability.avg (fun a : A => 1 / (Fintype.card (Ω a) : ℝ)) ≤
      Probability.avg
        (fun a : A =>
          eventProb
            (fun p : Ω a × Ω a => E a p.1 ∧ E a p.2 ∧ p.1 ≠ p.2)) := by
  let Pair : A → ℝ := fun a =>
    eventProb (fun p : Ω a × Ω a => E a p.1 ∧ E a p.2)
  let Strict : A → ℝ := fun a =>
    eventProb (fun p : Ω a × Ω a => E a p.1 ∧ E a p.2 ∧ p.1 ≠ p.2)
  let DiagCost : A → ℝ := fun a => 1 / (Fintype.card (Ω a) : ℝ)
  have hpair :
      gamma ^ 2 ≤ Probability.avg Pair := by
    exact sq_le_avg_fiber_pair_eventProb_same_event_of_le_avg_fiber_eventProb
      E hgamma_nonneg hgamma
  have hdiagPoint : ∀ a : A, Pair a - DiagCost a ≤ Strict a := by
    intro a
    have hdiag :=
      eventProb_event_and_not_diag_ge_sub_inv_card
        (Ω := Ω a) (fun p : Ω a × Ω a => E a p.1 ∧ E a p.2)
    simpa [Pair, Strict, DiagCost, and_assoc] using hdiag
  have hdiagAvg :
      Probability.avg (fun a : A => Pair a - DiagCost a) ≤ Probability.avg Strict :=
    avg_le_avg_of_pointwise hdiagPoint
  have hsub :
      Probability.avg (fun a : A => Pair a - DiagCost a) =
        Probability.avg Pair - Probability.avg DiagCost :=
    avg_sub_eq_sub_avg Pair DiagCost
  change
    gamma ^ 2 - Probability.avg DiagCost ≤ Probability.avg Strict
  nlinarith

/--
The previous bound when every fiber has at least `H` elements: the probability is at least
`γ² - 1 / H`. This is the probability step of MR Lemma 8.1, given the geometric lower bound on
the fiber sizes.
-/
theorem sq_sub_inv_card_le_avg_fiber_pair_eventProb_and_ne_of_le_avg_fiber_eventProb
    {A : Type*} {Ω : A → Type*} [Fintype A] [Nonempty A]
    [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)] [∀ a, Nonempty (Ω a)]
    {H : ℕ} (hHpos : 0 < H)
    (hcard : ∀ a : A, H ≤ Fintype.card (Ω a))
    (E : ∀ a, Ω a → Prop) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (hgamma : gamma ≤ Probability.avg (fun a : A => eventProb (E a))) :
    gamma ^ 2 - 1 / (H : ℝ) ≤
      Probability.avg
        (fun a : A =>
          eventProb
            (fun p : Ω a × Ω a => E a p.1 ∧ E a p.2 ∧ p.1 ≠ p.2)) := by
  have hvariable :=
    sq_sub_avg_inv_card_le_avg_fiber_pair_eventProb_and_ne_of_le_avg_fiber_eventProb
      E hgamma_nonneg hgamma
  have hdiag :
      Probability.avg (fun a : A => 1 / (Fintype.card (Ω a) : ℝ)) ≤
        1 / (H : ℝ) :=
    avg_inv_card_le_inv_card_of_card_ge hHpos hcard
  nlinarith

/-! ## Subtracting bad events and extracting witnesses -/

/--
Discarding a bad event costs at most its probability: `Pr[E ∧ ¬ Bad] ≥ Pr[E] - Pr[Bad]`.
-/
theorem eventProb_and_not_ge_sub {Ω : Type*} [Fintype Ω]
    (E Bad : Ω → Prop) :
    eventProb E - eventProb Bad ≤ eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω) := by
  classical
  let Good : Ω → Prop := fun ω => E ω ∧ ¬ Bad ω
  have hcover : eventProb E ≤ eventProb (fun ω : Ω => Good ω ∨ Bad ω) := by
    apply eventProb_mono
    intro ω hE
    by_cases hBad : Bad ω
    · exact Or.inr hBad
    · exact Or.inl ⟨hE, hBad⟩
  have hor :
      eventProb (fun ω : Ω => Good ω ∨ Bad ω) ≤ eventProb Good + eventProb Bad :=
    eventProb_or_le Good Bad
  change eventProb E - eventProb Bad ≤ eventProb Good
  nlinarith

/--
If `Pr[E] ≥ γ` and `Pr[Bad] ≤ δ`, then `Pr[E ∧ ¬ Bad] ≥ γ - δ`.
-/
theorem sub_le_eventProb_and_not_of_le_of_eventProb_le {Ω : Type*} [Fintype Ω]
    (E Bad : Ω → Prop) {gamma delta : ℝ}
    (hE : gamma ≤ eventProb E) (hBad : eventProb Bad ≤ delta) :
    gamma - delta ≤ eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω) := by
  have h := eventProb_and_not_ge_sub E Bad
  nlinarith

/-- An event of positive probability has a witness. -/
theorem exists_event_of_eventProb_pos {Ω : Type*} [Fintype Ω] (E : Ω → Prop)
    (hpos : 0 < eventProb E) : ∃ ω : Ω, E ω := by
  classical
  by_contra hnone
  have hfalse : E = fun _ω : Ω => False := by
    funext ω
    apply propext
    constructor
    · intro hE
      exact False.elim (hnone ⟨ω, hE⟩)
    · intro h
      exact False.elim h
  rw [hfalse, eventProb_false] at hpos
  linarith

/-- An event whose probability is at least some `η > 0` has a witness. -/
theorem exists_event_of_pos_le_eventProb {Ω : Type*} [Fintype Ω] (E : Ω → Prop)
    {eta : ℝ} (heta_pos : 0 < eta) (heta : eta ≤ eventProb E) :
    ∃ ω : Ω, E ω :=
  exists_event_of_eventProb_pos E (lt_of_lt_of_le heta_pos heta)

end

end
end PCP.MRLowDegree
