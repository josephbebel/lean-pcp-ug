import Probability.Average.L2
import Probability.Events.ProductConditioning
import Mathlib.Data.Finset.Max

/-! # Agreement bounds from two sampled coordinates -/

namespace Probability

noncomputable section

/-- Some fibre has at least the uniform mass of one output symbol and at least the
probability that two independently sampled inputs have equal outputs. -/
theorem exists_fiber_mass_ge_collision {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (f : X → Y) :
    ∃ y : Y, 1 / (Fintype.card Y : ℝ) ≤ eventProb (fun x => f x = y) ∧
      eventProb (fun xy : X × X => f xy.1 = f xy.2) ≤ eventProb (fun x => f x = y) := by
  classical
  let : Nonempty Y := Nonempty.map f inferInstance
  let mass := fun y : Y => eventProb (fun x => f x = y)
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image Finset.univ mass (by simp)
  have hmass : ∀ b, mass b ≤ mass y := fun b => hmax b (Finset.mem_univ b)
  refine ⟨y, ?_, ?_⟩
  · have hmean : avg mass = 1 / (Fintype.card Y : ℝ) := by
      calc
        avg mass = eventProb (fun xy : X × Y => f xy.1 = xy.2) :=
          (eventProb_prod_eq_avg_left (fun xy : X × Y => f xy.1 = xy.2)).symm
        _ = avg (fun x : X => eventProb (fun b : Y => b = f x)) := by
          rw [eventProb_prod_eq_avg_right]
          apply congrArg avg
          funext x
          congr 1
          funext b
          exact propext eq_comm
        _ = 1 / (Fintype.card Y : ℝ) := by
          simp only [eventProb_singleton_eq_inv_card, avg_const]
    calc
      1 / (Fintype.card Y : ℝ) = avg mass := hmean.symm
      _ ≤ avg (fun _ : Y => mass y) := avg_le_avg hmass
      _ = mass y := avg_const _
  · rw [eventProb_prod_eq_avg_right]
    calc
      avg (fun x : X => eventProb (fun z : X => f x = f z)) ≤ avg (fun _ : X => mass y) := by
        apply avg_le_avg
        intro x
        have he : (fun z : X => f x = f z) = fun z => f z = f x := by
          funext z
          exact propext eq_comm
        rw [he]
        exact hmass (f x)
      _ = mass y := avg_const _

/-- A bound for two distinct parameters gives a second-moment bound for the
one-parameter acceptance probability. The diagonal contributes the single-read
probability divided by the number of parameters. -/
theorem sq_eventProb_le_of_pair_bound {S T : Type*}
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (A : S → T → Prop) {b : ℝ}
    (hpair : ∀ t u : T, t ≠ u → eventProb (fun s => A s t ∧ A s u) ≤ b) :
    let p := eventProb (fun st : S × T => A st.1 st.2)
    let d := 1 / (Fintype.card T : ℝ)
    p ^ 2 ≤ d * p + (1 - d) * b := by
  classical
  let p := eventProb (fun st : S × T => A st.1 st.2)
  let d := 1 / (Fintype.card T : ℝ)
  let mass := fun t : T => eventProb (fun s => A s t)
  let pair := fun t u : T => eventProb (fun s => A s t ∧ A s u)
  change p ^ 2 ≤ d * p + (1 - d) * b
  have hp : p = avg mass := eventProb_prod_eq_avg_left _
  have hrow (t : T) :
      avg (pair t) ≤ d * mass t + (1 - d) * b := by
    let upper := fun u : T =>
      mass t * propIndicator (u = t) + b * propIndicator (u ≠ t)
    calc
      avg (pair t) ≤ avg upper := by
        apply avg_le_avg
        intro u
        rcases eq_or_ne u t with rfl | hut
        · simp [pair, upper, mass, propIndicator]
        · simpa [upper, propIndicator, hut] using hpair t u hut.symm
      _ = d * mass t + (1 - d) * b := by
        rw [show upper = fun u =>
          mass t * propIndicator (u = t) + b * propIndicator (u ≠ t) from rfl,
          avg_add, avg_mul_left, avg_mul_left]
        change mass t * eventProb (fun u : T => u = t) +
          b * eventProb (fun u : T => u ≠ t) = _
        rw [eventProb_not_eq_one_sub, eventProb_singleton_eq_inv_card]
        dsimp only [d]
        ring
  have hpairs : avg (fun s : S => eventProb (A s) ^ 2) =
      avg (fun t : T => avg (pair t)) := by
    have hsq (s : S) : eventProb (A s) ^ 2 =
        eventProb (fun tu : T × T => A s tu.1 ∧ A s tu.2) := by
      rw [eventProb_prod_eq_avg_right, pow_two]
      have hf (t : T) :
          eventProb (fun u : T => A s t ∧ A s u) =
            eventProb (A s) * propIndicator (A s t) := by
        by_cases ht : A s t <;>
          simp [ht, propIndicator, eventProb_false]
      simp_rw [hf, avg_mul_left]
      rfl
    simp_rw [hsq]
    rw [← eventProb_prod_eq_avg_right (fun stu : S × (T × T) =>
      A stu.1 stu.2.1 ∧ A stu.1 stu.2.2), eventProb_prod_eq_avg_left,
      avg_prod_eq_avg_right]
  calc
    p ^ 2 ≤ avg (fun s : S => eventProb (A s) ^ 2) := by
      rw [show p = avg (fun s => eventProb (A s)) from eventProb_prod_eq_avg_right _]
      exact sq_avg_le_avg_sq_finite _
    _ = avg (fun t : T => avg (pair t)) := hpairs
    _ ≤ avg (fun t : T => d * mass t + (1 - d) * b) := avg_le_avg hrow
    _ = d * p + (1 - d) * b := by rw [avg_add, avg_mul_left, avg_const, hp]

end

end Probability
