import PCP.Composition.Soundness
import PCP.LDT.Sampling

/-!
# Averaging for the going-up step

The probabilistic part of Section 8 (going up one dimension) of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*. If `p(a, x)` is the conditional
probability that a hyperplane through a core `a` agrees with the point value at `x`, then two
independent hyperplanes both agree with that point with probability `p(a, x)²`, and Jensen's
inequality turns an average lower bound `E p ≥ γ` into `E p² ≥ γ²`.

The final theorems subtract the probability of a bad event (degenerate geometry, or a failure of
the polynomial argument) that a geometric argument shows covers every two-hyperplane success not
in the desired event: the desired event then has probability at least `γ² − β`.
-/

namespace PCP.MRLowDegree
section



open scoped BigOperators
open Probability

noncomputable section

variable {Core Hyper Point : Type*}

/--
If every ideal success outcome is either an actual success or a bad/degenerate
outcome, then actual success has probability at least ideal success minus the
bad probability.
-/
theorem eventProb_ge_sub_of_event_imp_or
    {Ω : Type*} [Fintype Ω] {Ideal Actual Bad : Ω → Prop}
    (hcover : ∀ ω : Ω, Ideal ω → Actual ω ∨ Bad ω) :
    eventProb Ideal - eventProb Bad ≤ eventProb Actual := by
  have hmono : eventProb Ideal ≤ eventProb (fun ω : Ω => Actual ω ∨ Bad ω) :=
    eventProb_mono hcover
  have hor :
      eventProb (fun ω : Ω => Actual ω ∨ Bad ω) ≤
        eventProb Actual + eventProb Bad := by
    have h := eventProb_union3_le
      (Ω := Ω)
      (Bad := fun ω : Ω => Actual ω ∨ Bad ω)
      (A := Actual) (B := Bad) (C := fun _ω : Ω => False)
      (by
        intro ω hω
        rcases hω with hActual | hBad
        · exact Or.inl hActual
        · exact Or.inr (Or.inl hBad))
    simpa using h
  linarith

/-- The full product-space event for one successful hyperplane over a core-point pair. -/
def oneHyperplaneSuccessEvent
    (success : Core → Hyper → Point → Prop)
    (sample : (Core × Point) × Hyper) : Prop :=
  success sample.1.1 sample.2 sample.1.2

/-- Conditional point-success probability for one sampled hyperplane. -/
def corePointSuccessProb [Fintype Hyper]
    (success : Core → Hyper → Point → Prop) (cx : Core × Point) : ℝ :=
  eventProb fun h : Hyper => success cx.1 h cx.2

/-- Conditional point-success probability for two independent sampled hyperplanes. -/
def twoHyperplaneSuccessProb [Fintype Hyper]
    (success : Core → Hyper → Point → Prop) (cx : Core × Point) : ℝ :=
  eventProb fun hh : Hyper × Hyper =>
    success cx.1 hh.1 cx.2 ∧ success cx.1 hh.2 cx.2

/-- The product-space event that two independent hyperplanes both succeed at a core-point
pair. -/
def twoHyperplaneSuccessEvent
    (success : Core → Hyper → Point → Prop)
    (sample : (Core × Point) × (Hyper × Hyper)) : Prop :=
  success sample.1.1 sample.2.1 sample.1.2 ∧
    success sample.1.1 sample.2.2 sample.1.2

/-- Product-space probability equals the average conditional one-hyperplane success. -/
theorem eventProb_oneHyperplaneSuccessEvent_eq_avg
    [Fintype Core] [Fintype Point] [Fintype Hyper]
    (success : Core → Hyper → Point → Prop) :
    eventProb (oneHyperplaneSuccessEvent success) =
      Probability.avg (fun cx : Core × Point => corePointSuccessProb success cx) := by
  rw [eventProb_prod_eq_avg_right]
  rfl

/--
For two independent uniform samples, the probability that both satisfy the same
predicate is the square of the one-sample probability.
-/
theorem eventProb_two_independent_success_eq_sq
    [Fintype Hyper] [Nonempty Hyper] (P : Hyper → Prop) :
    eventProb (fun hh : Hyper × Hyper => P hh.1 ∧ P hh.2) =
      eventProb P ^ (2 : ℕ) := by
  classical
  rw [eventProb_prod_eq_avg_right]
  have hfiber : ∀ h : Hyper,
      eventProb (fun h' : Hyper => P h ∧ P h') =
        (if P h then eventProb P else 0) := by
    intro h
    unfold eventProb Probability.avg
    by_cases hh : P h
    · simp [hh]
    · simp [hh]
  simp_rw [hfiber]
  unfold Probability.avg
  have hsum :
      (∑ h : Hyper, if P h then eventProb P else 0) =
        (∑ h : Hyper, if P h then (1 : ℝ) else 0) * eventProb P := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _hh
    by_cases hp : P h <;> simp [hp]
  rw [hsum]
  unfold eventProb Probability.avg
  ring_nf

/-- The two-hyperplane conditional success probability is the square of the one-hyperplane one. -/
theorem twoHyperplaneSuccessProb_eq_sq
    [Fintype Hyper] [Nonempty Hyper]
    (success : Core → Hyper → Point → Prop) (cx : Core × Point) :
    twoHyperplaneSuccessProb success cx =
      corePointSuccessProb success cx ^ (2 : ℕ) := by
  exact eventProb_two_independent_success_eq_sq
    (P := fun h : Hyper => success cx.1 h cx.2)

/--
If the average one-hyperplane success probability is at least `γ ≥ 0`, then the average
probability that two independent hyperplanes both succeed is at least `γ²`.
-/
theorem avg_twoHyperplaneSuccessProb_ge_sq_of_avg_corePointSuccess
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper]
    (success : Core → Hyper → Point → Prop) {γ : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγ :
      γ ≤ Probability.avg (fun cx : Core × Point => corePointSuccessProb success cx)) :
    γ ^ (2 : ℕ) ≤
      Probability.avg (fun cx : Core × Point => twoHyperplaneSuccessProb success cx) := by
  calc
    γ ^ (2 : ℕ)
        ≤ Probability.avg
            (fun cx : Core × Point => corePointSuccessProb success cx ^ (2 : ℕ)) :=
          sq_le_avg_sq_of_le_avg
            (fun cx : Core × Point => corePointSuccessProb success cx)
            hγ_nonneg hγ
    _ = Probability.avg (fun cx : Core × Point => twoHyperplaneSuccessProb success cx) := by
          apply congrArg Probability.avg
          funext cx
          rw [twoHyperplaneSuccessProb_eq_sq]

/-- Product-space probability equals the average of the conditional two-hyperplane probabilities. -/
theorem eventProb_twoHyperplaneSuccessEvent_eq_avg
    [Fintype Core] [Fintype Point] [Fintype Hyper]
    (success : Core → Hyper → Point → Prop) :
    eventProb (twoHyperplaneSuccessEvent success) =
      Probability.avg (fun cx : Core × Point => twoHyperplaneSuccessProb success cx) := by
  rw [eventProb_prod_eq_avg_right]
  rfl

/-- The same bound for the product-space event: `γ² ≤ eventProb (twoHyperplaneSuccessEvent
success)`. -/
theorem eventProb_twoHyperplaneSuccessEvent_ge_sq_of_avg_corePointSuccess
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper]
    (success : Core → Hyper → Point → Prop) {γ : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγ :
      γ ≤ Probability.avg (fun cx : Core × Point => corePointSuccessProb success cx)) :
    γ ^ (2 : ℕ) ≤ eventProb (twoHyperplaneSuccessEvent success) := by
  rw [eventProb_twoHyperplaneSuccessEvent_eq_avg]
  exact avg_twoHyperplaneSuccessProb_ge_sq_of_avg_corePointSuccess
    success hγ_nonneg hγ

/--
The same bound with the hypothesis on the product-space one-hyperplane event:
`γ ≤ eventProb (oneHyperplaneSuccessEvent success)` with `γ ≥ 0` gives
`γ² ≤ eventProb (twoHyperplaneSuccessEvent success)`.
-/
theorem eventProb_twoHyperplaneSuccessEvent_ge_sq_of_oneHyperplaneSuccess
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper]
    (success : Core → Hyper → Point → Prop) {γ : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success)) :
    γ ^ (2 : ℕ) ≤ eventProb (twoHyperplaneSuccessEvent success) := by
  apply eventProb_twoHyperplaneSuccessEvent_ge_sq_of_avg_corePointSuccess
    success hγ_nonneg
  rw [← eventProb_oneHyperplaneSuccessEvent_eq_avg]
  exact hγ

/--
If the average one-hyperplane success probability is at least `γ ≥ 0`, every two-hyperplane
success lies in `Actual` or in `Bad`, and `eventProb Bad ≤ β`, then
`γ² − β ≤ eventProb Actual`.
-/
theorem eventProb_actual_ge_sq_sub_bad_of_avg_corePointSuccess
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper]
    (success : Core → Hyper → Point → Prop)
    (Actual Bad : (Core × Point) × (Hyper × Hyper) → Prop) {γ β : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγ :
      γ ≤ Probability.avg (fun cx : Core × Point => corePointSuccessProb success cx))
    (hcover :
      ∀ sample : (Core × Point) × (Hyper × Hyper),
        twoHyperplaneSuccessEvent success sample → Actual sample ∨ Bad sample)
    (hBad : eventProb Bad ≤ β) :
    γ ^ (2 : ℕ) - β ≤ eventProb Actual := by
  have hideal :=
    eventProb_twoHyperplaneSuccessEvent_ge_sq_of_avg_corePointSuccess
      success hγ_nonneg hγ
  have hactual :=
    eventProb_ge_sub_of_event_imp_or
      (Ω := (Core × Point) × (Hyper × Hyper))
      (Ideal := twoHyperplaneSuccessEvent success)
      (Actual := Actual) (Bad := Bad) hcover
  nlinarith

/--
The same bound with the hypothesis on the product-space one-hyperplane event:
`γ ≤ eventProb (oneHyperplaneSuccessEvent success)` gives `γ² − β ≤ eventProb Actual`.
-/
theorem eventProb_actual_ge_sq_sub_bad_of_oneHyperplaneSuccess
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper]
    (success : Core → Hyper → Point → Prop)
    (Actual Bad : (Core × Point) × (Hyper × Hyper) → Prop) {γ β : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hcover :
      ∀ sample : (Core × Point) × (Hyper × Hyper),
        twoHyperplaneSuccessEvent success sample → Actual sample ∨ Bad sample)
    (hBad : eventProb Bad ≤ β) :
    γ ^ (2 : ℕ) - β ≤ eventProb Actual := by
  apply eventProb_actual_ge_sq_sub_bad_of_avg_corePointSuccess
    success Actual Bad hγ_nonneg
  · rw [← eventProb_oneHyperplaneSuccessEvent_eq_avg]
    exact hγ
  · exact hcover
  · exact hBad

/--
The bound with two bad events, as in the split of MR Section 8 into bad geometry (`BadGeom`,
probability `≤ β`) and failure of the polynomial argument (`BadPoly`, probability `≤ ζ`):
`γ² − (β + ζ) ≤ eventProb Actual`.
-/
theorem eventProb_actual_ge_sq_sub_two_bad_of_oneHyperplaneSuccess
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper]
    (success : Core → Hyper → Point → Prop)
    (Actual BadGeom BadPoly : (Core × Point) × (Hyper × Hyper) → Prop)
    {γ β ζ : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hcover :
      ∀ sample : (Core × Point) × (Hyper × Hyper),
        twoHyperplaneSuccessEvent success sample →
          Actual sample ∨ BadGeom sample ∨ BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ β)
    (hBadPoly : eventProb BadPoly ≤ ζ) :
    γ ^ (2 : ℕ) - (β + ζ) ≤ eventProb Actual := by
  let Bad : (Core × Point) × (Hyper × Hyper) → Prop :=
    fun sample => BadGeom sample ∨ BadPoly sample
  have hBad : eventProb Bad ≤ β + ζ := by
    have hor :
        eventProb Bad ≤ eventProb BadGeom + eventProb BadPoly := by
      have h := eventProb_union3_le
        (Ω := (Core × Point) × (Hyper × Hyper))
        (Bad := Bad)
        (A := BadGeom) (B := BadPoly) (C := fun _sample => False)
        (by
          intro sample hsample
          rcases hsample with hgeom | hpoly
          · exact Or.inl hgeom
          · exact Or.inr (Or.inl hpoly))
      simpa [Bad] using h
    linarith
  apply eventProb_actual_ge_sq_sub_bad_of_oneHyperplaneSuccess
    success Actual Bad hγ_nonneg hγ ?_ hBad
  intro sample hsample
  exact hcover sample hsample

end

end
end PCP.MRLowDegree
