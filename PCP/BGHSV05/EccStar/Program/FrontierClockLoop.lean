import PCP.BGHSV05.Machine.LayeredEval.FrontierFold

/-! Native counted iteration with cumulative bounds. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def liveSweepClockEncoding : ℕ ↪ List Bool :=
  (⟨fun n => List.replicate n (), fun _ _ h => by
    simpa only [List.length_replicate] using congrArg List.length h⟩ : ℕ ↪ List Unit).trans
    (encList encUnit)

theorem streamState_unitClock {α : Type} (step : α → α) (init : α) (clock j : ℕ) :
    streamState init (fun p : α × Unit => step p.1) (List.replicate clock ()) j =
      step^[min j clock] init := by
  rw [streamState, List.take_replicate]
  generalize min j clock = n
  induction n generalizing init with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

def clockedLoopEncoding {σ : Type} (enc : σ ↪ List Bool) := encPair enc liveSweepClockEncoding

def clockedLoop {σ : Type} (next : σ → σ) (p : σ × ℕ) : σ := next^[p.2] p.1

noncomputable def clockedLoopBudget {σ : Type} (enc : σ ↪ List Bool) (next : σ → σ)
    (roundCost : σ → ℕ) (p : σ × ℕ) : ℕ :=
  let state j := next^[j] p.1
  let width := (Finset.range (p.2 + 1)).sup (fun j => (enc (state j)).length)
  (clockedLoopEncoding enc p).length +
    (∑ j ∈ Finset.range p.2, (5 * (enc (state j)).length + 2 * roundCost (state j) +
      (enc (state (j + 1))).length + 3)) + width + 1

/-- Iterate a native transition on a unary clock, charging the states actually visited. -/
theorem computableInTimeAndSpace_clockedLoop {σ : Type} {enc : σ ↪ List Bool}
    {next : σ → σ} {roundCost : σ → ℕ}
    (hround : ComputableInO next enc enc roundCost roundCost) :
    ∃ C : ℕ, ComputableInTimeAndSpace (clockedLoop next) (clockedLoopEncoding enc) enc
      (fun p => C * clockedLoopBudget enc next roundCost p)
      (fun p => C * clockedLoopBudget enc next roundCost p) := by
  let step (p : σ × Unit) := next p.1
  let round (p : σ × Unit) := (encPair enc encUnit p).length + roundCost p.1
  have hs : ComputableInO step (encPair enc encUnit) enc round round :=
    hround.comp' (ComputableInO.fst enc encUnit)
  let W (x : σ × List Unit) := (Finset.range (x.2.length + 1)).sup
    (fun j => (enc (streamState x.1 step x.2 j)).length)
  let charge (x : σ × List Unit) (j : ℕ) :=
    let s := streamState x.1 step x.2 j
    2 * round (s, ()) + (enc s).length + (enc (step (s, ()))).length + 1
  obtain ⟨C, h⟩ := computableInTimeAndSpace_foldLayerStream hs charge W
    (fun x j hj => by
      cases x.2[j]
      simp [charge, encUnit_apply, Nat.two_mul, Nat.add_assoc])
    (fun x j hj => Finset.le_sup (f := fun i => (enc (streamState x.1 step x.2 i)).length)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    (fun _ _ _ => by simp [encUnit_apply])
  obtain ⟨k, Q, hQ, tm, htm⟩ := h
  refine ⟨C, k, Q, hQ, tm, fun p => ?_⟩
  have hh := htm (p.1, List.replicate p.2 ())
  have hstate (j : ℕ) (hj : j ≤ p.2) :
      streamState p.1 step (List.replicate p.2 ()) j = (next)^[j] p.1 := by
    change streamState p.1 (fun q : σ × Unit => next q.1)
      (List.replicate p.2 ()) j = _
    rw [streamState_unitClock, Nat.min_eq_left hj]
  have hwidth : W (p.1, List.replicate p.2 ()) = (Finset.range (p.2 + 1)).sup
      (fun j => (enc ((next)^[j] p.1)).length) := by
    simp only [W, List.length_replicate]
    apply Finset.sup_congr rfl
    intro j hj
    rw [hstate j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hsum : (∑ j ∈ Finset.range p.2, charge (p.1, List.replicate p.2 ()) j) =
      ∑ j ∈ Finset.range p.2, (5 * (enc ((next)^[j] p.1)).length +
        2 * roundCost ((next)^[j] p.1) +
        (enc ((next)^[j + 1] p.1)).length + 3) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [charge]
    rw [hstate j (Nat.le_of_lt (Finset.mem_range.mp hj)), Function.iterate_succ_apply']
    simp only [round, step, length_encPair, encUnit_apply, List.length_nil, Nat.add_zero]
    omega
  simp only [List.length_replicate, hstate p.2 le_rfl, hwidth, hsum] at hh
  exact hh

end PCP.BGHSV05
