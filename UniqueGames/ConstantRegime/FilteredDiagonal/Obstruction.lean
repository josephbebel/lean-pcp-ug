import UniqueGames.LongCode.CosetRounding

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Obstruction

Finite-probability obstruction lemmas behind the filtered-diagonal route.

These are the exact event-theoretic statements used in the note:

* a support-`2` affine impostor contains the intersection of two dictator-zero events, hence gets
  coefficient at least `p₁ + p₂ - 1`;
* a support-`3` affine impostor contains the intersection of three dictator-zero events, hence
  gets coefficient at least `p₁ + p₂ + p₃ - 2`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section EventAverages

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Fintype α] [Nonempty α] in
theorem indicator_pair_intersection_ge_sum_sub_one
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    ∀ x,
      (if A x ∧ B x then (1 : ℝ) else 0)
        ≥
      (if A x then 1 else 0) + (if B x then 1 else 0) - 1 := by
  intro x
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

omit [Fintype α] [Nonempty α] in
theorem indicator_triple_intersection_ge_sum_sub_two
    (A B C : α → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred C] :
    ∀ x,
      (if A x ∧ B x ∧ C x then (1 : ℝ) else 0)
        ≥
      (if A x then 1 else 0) + (if B x then 1 else 0) + (if C x then 1 else 0) - 2 := by
  intro x
  by_cases hA : A x <;> by_cases hB : B x <;> by_cases hC : C x <;> simp [hA, hB, hC] <;> linarith

theorem avg_indicator_pair_containing_intersection_ge_sum_sub_one
    (A B Z : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred Z]
    (hcontain : ∀ x, A x → B x → Z x) :
    avg (fun x : α => if Z x then (1 : ℝ) else 0)
      ≥
    avg (fun x : α => if A x then (1 : ℝ) else 0)
      + avg (fun x : α => if B x then (1 : ℝ) else 0)
      - 1 := by
  have hcontainAvg :
      avg (fun x : α => if A x ∧ B x then (1 : ℝ) else 0)
        ≤
      avg (fun x : α => if Z x then (1 : ℝ) else 0) := by
    refine Probability.avg_le_avg ?_
    intro x
    by_cases hAB : A x ∧ B x
    · have hZ : Z x := hcontain x hAB.1 hAB.2
      simp [hAB, hZ]
    · by_cases hZ : Z x
      · simp [hAB, hZ]
      · simp [hAB, hZ]
  have hpair :
      avg (fun x : α => if A x then (1 : ℝ) else 0)
        + avg (fun x : α => if B x then (1 : ℝ) else 0)
        - 1
        ≤
      avg (fun x : α => if A x ∧ B x then (1 : ℝ) else 0) := by
    have hpoint :
        avg (fun x : α =>
          (if A x then (1 : ℝ) else 0) + (if B x then (1 : ℝ) else 0) - 1)
          ≤
        avg (fun x : α => if A x ∧ B x then (1 : ℝ) else 0) := by
      refine Probability.avg_le_avg ?_
      intro x
      exact indicator_pair_intersection_ge_sum_sub_one A B x
    have hrewrite :
        avg (fun x : α =>
          (if A x then (1 : ℝ) else 0) + (if B x then (1 : ℝ) else 0) - 1)
          =
        avg (fun x : α => if A x then (1 : ℝ) else 0)
          + avg (fun x : α => if B x then (1 : ℝ) else 0)
          - 1 := by
      let f : α → ℝ := fun x => (if A x then (1 : ℝ) else 0) + (if B x then (1 : ℝ) else 0)
      calc
        avg (fun x : α =>
            (if A x then (1 : ℝ) else 0) + (if B x then (1 : ℝ) else 0) - 1)
          =
        avg (fun x : α => f x - 1) := by simp [f]
        _ = avg f - 1 := by
          calc
            avg (fun x : α => f x - 1) = avg f - avg (fun _ : α => (1 : ℝ)) := by
              simpa using
                (Probability.avg_sub (f := f) (g := fun _ : α => (1 : ℝ)))
            _ = avg f - 1 := by
              have hconst : avg (fun _ : α => (1 : ℝ)) = 1 := by
                simpa using (Probability.avg_const (α := α) (c := (1 : ℝ)))
              rw [hconst]
        _ =
        avg (fun x : α => if A x then (1 : ℝ) else 0)
          + avg (fun x : α => if B x then (1 : ℝ) else 0)
          - 1 := by
          simp [f, Probability.avg_add]
    rwa [hrewrite] at hpoint
  exact le_trans hpair hcontainAvg

theorem avg_indicator_triple_containing_intersection_ge_sum_sub_two
    (A B C Z : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred Z]
    (hcontain : ∀ x, A x → B x → C x → Z x) :
    avg (fun x : α => if Z x then (1 : ℝ) else 0)
      ≥
    avg (fun x : α => if A x then (1 : ℝ) else 0)
      + avg (fun x : α => if B x then (1 : ℝ) else 0)
      + avg (fun x : α => if C x then (1 : ℝ) else 0)
      - 2 := by
  have hcontainAvg :
      avg (fun x : α => if A x ∧ B x ∧ C x then (1 : ℝ) else 0)
        ≤
      avg (fun x : α => if Z x then (1 : ℝ) else 0) := by
    refine Probability.avg_le_avg ?_
    intro x
    by_cases hABC : A x ∧ B x ∧ C x
    · have hZ : Z x := hcontain x hABC.1 hABC.2.1 hABC.2.2
      simp [hABC, hZ]
    · by_cases hZ : Z x
      · simp [hABC, hZ]
      · simp [hABC, hZ]
  have htriple :
      avg (fun x : α => if A x then (1 : ℝ) else 0)
        + avg (fun x : α => if B x then (1 : ℝ) else 0)
        + avg (fun x : α => if C x then (1 : ℝ) else 0)
        - 2
        ≤
      avg (fun x : α => if A x ∧ B x ∧ C x then (1 : ℝ) else 0) := by
    have hpoint :
        avg (fun x : α =>
          (if A x then (1 : ℝ) else 0)
            + (if B x then (1 : ℝ) else 0)
            + (if C x then (1 : ℝ) else 0) - 2)
          ≤
        avg (fun x : α => if A x ∧ B x ∧ C x then (1 : ℝ) else 0) := by
      refine Probability.avg_le_avg ?_
      intro x
      exact indicator_triple_intersection_ge_sum_sub_two A B C x
    have hrewrite :
        avg (fun x : α =>
          (if A x then (1 : ℝ) else 0)
            + (if B x then (1 : ℝ) else 0)
            + (if C x then (1 : ℝ) else 0) - 2)
          =
        avg (fun x : α => if A x then (1 : ℝ) else 0)
          + avg (fun x : α => if B x then (1 : ℝ) else 0)
          + avg (fun x : α => if C x then (1 : ℝ) else 0)
          - 2 := by
      let f : α → ℝ := fun x =>
        (if A x then (1 : ℝ) else 0)
          + (if B x then (1 : ℝ) else 0)
          + (if C x then (1 : ℝ) else 0)
      calc
        avg (fun x : α =>
            (if A x then (1 : ℝ) else 0)
              + (if B x then (1 : ℝ) else 0)
              + (if C x then (1 : ℝ) else 0) - 2)
          =
        avg (fun x : α => f x - 2) := by simp [f]
        _ = avg f - 2 := by
          calc
            avg (fun x : α => f x - 2) = avg f - avg (fun _ : α => (2 : ℝ)) := by
              simpa using
                (Probability.avg_sub (f := f) (g := fun _ : α => (2 : ℝ)))
            _ = avg f - 2 := by
              have hconst : avg (fun _ : α => (2 : ℝ)) = 2 := by
                simpa using (Probability.avg_const (α := α) (c := (2 : ℝ)))
              rw [hconst]
        _ =
        avg (fun x : α => if A x then (1 : ℝ) else 0)
          + avg (fun x : α => if B x then (1 : ℝ) else 0)
          + avg (fun x : α => if C x then (1 : ℝ) else 0)
          - 2 := by
          simp [f, Probability.avg_add]
    rwa [hrewrite] at hpoint
  exact le_trans htriple hcontainAvg

theorem avg_indicator_triple_containing_intersection_ge_one_sub_three_mul
    (A B C Z : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred Z]
    (ε : ℝ)
    (hcontain : ∀ x, A x → B x → C x → Z x)
    (hA : 1 - ε ≤ avg (fun x : α => if A x then (1 : ℝ) else 0))
    (hB : 1 - ε ≤ avg (fun x : α => if B x then (1 : ℝ) else 0))
    (hC : 1 - ε ≤ avg (fun x : α => if C x then (1 : ℝ) else 0)) :
    1 - 3 * ε ≤ avg (fun x : α => if Z x then (1 : ℝ) else 0) := by
  have hZ :=
    avg_indicator_triple_containing_intersection_ge_sum_sub_two
      (A := A) (B := B) (C := C) (Z := Z) hcontain
  linarith

end EventAverages

end

end UniqueGames.ConstantRegime
