import Probability.Average.Lemmas
import Mathlib.Algebra.BigOperators.Field

/-!
# Uniform event probabilities on finite types

`eventProb E` is the probability of `E` under the uniform distribution on a finite type, defined
as the uniform average of its indicator.  This file proves its basic order properties, the
probability of constant events, finite union bounds (including the three-event bound used in
the distributional-soundness lemma of the composition theorem of Dinur–Harsha–Kindler,
"Polynomially low error PCPs with polyloglog n queries via modular composition", Lemma 4.2 in
the arXiv version), invariance under equivalences of sample spaces, and that the fiber
probabilities of a map sum to one.
-/

namespace Probability

open scoped BigOperators

noncomputable section

/-- The real indicator of a proposition: `1` if `P` holds and `0` otherwise. -/
noncomputable def propIndicator (P : Prop) : ℝ := by
  classical
  exact if P then (1 : ℝ) else 0

/-- Probability of an event under the uniform distribution on a finite type. -/
def eventProb {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact Probability.avg fun ω : Ω => if E ω then (1 : ℝ) else 0

/-- Event probability is monotone under implication. -/
theorem eventProb_mono {Ω : Type*} [Fintype Ω]
    {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    eventProb E ≤ eventProb F := by
  classical
  unfold eventProb
  have hpoint :
      ∀ ω : Ω,
        (if E ω then (1 : ℝ) else 0) ≤
          (if F ω then (1 : ℝ) else 0) := by
    intro ω
    by_cases hE : E ω
    · have hF : F ω := h ω hE
      simp [hE, hF]
    · by_cases hF : F ω <;> simp [hE, hF]
  exact Probability.avg_le_avg hpoint

/-- The probability of an impossible event is zero. -/
@[simp]
theorem eventProb_false {Ω : Type*} [Fintype Ω] :
    eventProb (fun _ : Ω => False) = 0 := by
  classical
  simp [eventProb, Probability.avg]

/-- Uniform probability of a constant event over a nonempty finite sample space. -/
theorem eventProb_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Prop) :
    eventProb (fun _ : Ω => P) = propIndicator P := by
  classical
  change Probability.avg (fun _ : Ω => propIndicator P) = propIndicator P
  exact Probability.avg_const _

/-- Event probabilities are nonnegative. -/
theorem eventProb_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    0 ≤ eventProb E := by
  classical
  unfold eventProb Probability.avg
  exact div_nonneg
    (Finset.sum_nonneg fun ω _hω => by
      by_cases hE : E ω <;> simp [hE])
    (Nat.cast_nonneg _)

/-- Finite union bound indexed by a finite type. -/
theorem eventProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (E : ι → Ω → Prop) :
  eventProb (fun ω : Ω => ∃ i : ι, E i ω)
      ≤ ∑ i : ι, eventProb (E i) := by
  classical
  let ExistsEvent : Ω → Prop := fun ω : Ω => ∃ i : ι, E i ω
  let : DecidablePred ExistsEvent := Classical.decPred ExistsEvent
  have hpoint :
      ∀ ω : Ω,
        (if ExistsEvent ω then (1 : ℝ) else 0)
          ≤ ∑ i : ι, if E i ω then (1 : ℝ) else 0 := by
    intro ω
    by_cases hex : ExistsEvent ω
    · rcases hex with ⟨i, hi⟩
      have hsingle :
          (1 : ℝ) ≤ ∑ i : ι, if E i ω then (1 : ℝ) else 0 := by
        have hnonneg :
            ∀ j ∈ (Finset.univ : Finset ι),
              0 ≤ if E j ω then (1 : ℝ) else 0 := by
          intro j _hj
          by_cases hj : E j ω <;> simp [hj]
        have hle :=
          Finset.single_le_sum
            (s := (Finset.univ : Finset ι))
            (f := fun j : ι => if E j ω then (1 : ℝ) else 0)
            hnonneg (Finset.mem_univ i)
        simpa [hi] using hle
      have hleft :
          (if ExistsEvent ω then (1 : ℝ) else 0) = 1 :=
        ite_eq_left ⟨i, hi⟩
      rw [hleft]
      exact hsingle
    · have hzero :
          (∑ i : ι, if E i ω then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _hi
        have hi : ¬ E i ω := by
          intro hEi
          exact hex ⟨i, hEi⟩
        simp [hi]
      simp [hex, hzero]
  change Probability.avg (fun ω : Ω => if ExistsEvent ω then (1 : ℝ) else 0) ≤ _
  calc
    Probability.avg (fun ω : Ω => if ExistsEvent ω then (1 : ℝ) else 0) ≤
        Probability.avg (fun ω : Ω => ∑ i : ι, if E i ω then (1 : ℝ) else 0) :=
      Probability.avg_le_avg hpoint
    _ = ∑ i : ι, eventProb (E i) :=
      Probability.avg_sum_comm (fun ω i => if E i ω then (1 : ℝ) else 0)

/--
Three-event union bound: if every outcome of `Bad` belongs to one of the events `A`, `B`, `C`,
then `eventProb Bad ≤ eventProb A + eventProb B + eventProb C`.
-/
theorem eventProb_union3_le {Ω : Type*} [Fintype Ω]
    {Bad A B C : Ω → Prop}
    (hBad : ∀ ω, Bad ω → A ω ∨ B ω ∨ C ω) :
    eventProb Bad ≤ eventProb A + eventProb B + eventProb C := by
  classical
  unfold eventProb
  have hpoint :
      ∀ ω : Ω,
        (if Bad ω then (1 : ℝ) else 0) ≤
          (if A ω then (1 : ℝ) else 0) +
            (if B ω then (1 : ℝ) else 0) +
              (if C ω then (1 : ℝ) else 0) := by
    intro ω
    let a : ℝ := if A ω then 1 else 0
    let b : ℝ := if B ω then 1 else 0
    let c : ℝ := if C ω then 1 else 0
    have ha : 0 ≤ a := by
      by_cases hA : A ω <;> simp [a, hA]
    have hb : 0 ≤ b := by
      by_cases hB : B ω <;> simp [b, hB]
    have hc : 0 ≤ c := by
      by_cases hC : C ω <;> simp [c, hC]
    by_cases hbad : Bad ω
    · have hone : 1 ≤ a + b + c := by
        rcases hBad ω hbad with hA | hB | hC
        · have hAone : a = 1 := by simp [a, hA]
          nlinarith
        · have hBone : b = 1 := by simp [b, hB]
          nlinarith
        · have hCone : c = 1 := by simp [c, hC]
          nlinarith
      simpa [a, b, c, hbad] using hone
    · have hnonneg : 0 ≤ a + b + c := by nlinarith
      simpa [a, b, c, hbad] using hnonneg
  have havg := Probability.avg_le_avg hpoint
  rwa [Probability.avg_add, Probability.avg_add] at havg

/--
Numerical form of the three-event union bound: if `Bad ⊆ A ∪ B ∪ C` and the three events have
probabilities at most `δA`, `δB`, `δC`, then `eventProb Bad ≤ δA + δB + δC`. In the
distributional-soundness lemma of Dinur–Harsha–Kindler (Lemma 4.2) the three events are the
inner-soundness, agreement and outer-soundness failures.
-/
theorem eventProb_union3_le_of_bounds {Ω : Type*} [Fintype Ω]
    {Bad A B C : Ω → Prop} {δA δB δC : ℝ}
    (hBad : ∀ ω, Bad ω → A ω ∨ B ω ∨ C ω)
    (hA : eventProb A ≤ δA)
    (hB : eventProb B ≤ δB)
    (hC : eventProb C ≤ δC) :
    eventProb Bad ≤ δA + δB + δC := by
  have h := eventProb_union3_le (Ω := Ω) hBad
  nlinarith

/-- Finite uniform probability is invariant under equivalence of sample spaces. -/
theorem eventProb_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (E : Ω → Prop) (F : Ω' → Prop)
    (h : ∀ ω, E ω ↔ F (e ω)) :
    eventProb E = eventProb F := by
  classical
  unfold eventProb
  simp_rw [h]
  exact Probability.avg_equiv e (fun ω' => if F ω' then (1 : ℝ) else 0)

/--
For a finite nonempty domain, the probabilities of the fibers of any map sum
to one.

Each sample belongs to exactly one fiber; the proof averages this pointwise identity. -/
theorem sum_eventProb_eq_one_of_unique {Ω β : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype β] [DecidableEq β]
    (f : Ω → β) :
    (∑ b : β, eventProb (fun ω : Ω => f ω = b)) = 1 := by
  classical
  -- Rewrite each fiber probability as the average of a `propIndicator`.
  change (∑ b : β, Probability.avg (fun ω : Ω => propIndicator (f ω = b))) = 1
  rw [← Probability.avg_sum_comm]
  have hpoint :
      ∀ ω : Ω, (∑ b : β, propIndicator (f ω = b)) = 1 := by
    intro ω
    rw [Finset.sum_eq_single (f ω)]
    · simp [propIndicator]
    · intro b _hb hbne
      simp [propIndicator, hbne.symm]
    · intro hmem
      simp at hmem
  simp_rw [hpoint]
  exact Probability.avg_const 1

end

end Probability
