import UniqueGames.LongCode.Soundness.Abstract

/-!
# Candidate lists from influence bounds

Abstract candidate-list lemmas for the long-code gadget.

These are the elementary consequences of any local soundness theorem phrased in terms of a
family of influence numbers `Inf i a`: if acceptance above the baseline forces some influence
to be at least `τ`, the candidate set is nonempty, and a bound on the total influence bounds its
size. No Fourier analysis is used; the file proves only this counting step.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Candidate coordinates whose influence is at least `τ` on some answer fiber. -/
def longCodeCandidateSet
    {q R : ℕ} [NeZero q] (Inf : Fin R → LongCodeValue q → ℝ) (τ : ℝ) : Finset (Fin R) :=
  Finset.univ.filter fun i => ∃ a : LongCodeValue q, τ ≤ Inf i a

/-- If acceptance probability `acc` exceeds the baseline `B + δ`, and all influences below `τ`
would force `acc ≤ B + δ`, then some coordinate has influence at least `τ` on some answer fiber,
so the candidate set is nonempty. -/
theorem longCodeCandidateSet_nonempty_of_aboveBaseline
    {q R : ℕ} [NeZero q] (Inf : Fin R → LongCodeValue q → ℝ)
    (τ acc B δ : ℝ)
    (hlocal : (∀ i : Fin R, ∀ a : LongCodeValue q, Inf i a < τ) → acc ≤ B + δ)
    (hacc : B + δ < acc) :
    (longCodeCandidateSet Inf τ).Nonempty := by
  classical
  by_contra hempty
  have hlt : ∀ i : Fin R, ∀ a : LongCodeValue q, Inf i a < τ := by
    intro i a
    by_contra hge
    have hi : i ∈ longCodeCandidateSet Inf τ := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨a, not_lt.mp hge⟩⟩
    exact hempty ⟨i, hi⟩
  have := hlocal hlt
  linarith

/-- If all influences are nonnegative and their total is at most `T`, then at most `T / τ`
coordinates have influence at least `τ > 0` on some answer fiber. -/
theorem longCodeCandidateSet_card_le_of_totalInfluence_le
    {q R : ℕ} [NeZero q] (Inf : Fin R → LongCodeValue q → ℝ)
    (τ T : ℝ)
    (hτ : 0 < τ)
    (hnonneg : ∀ i : Fin R, ∀ a : LongCodeValue q, 0 ≤ Inf i a)
    (htotal : ∑ i : Fin R, ∑ a : LongCodeValue q, Inf i a ≤ T) :
    ((longCodeCandidateSet Inf τ).card : ℝ) ≤ T / τ := by
  classical
  let S := longCodeCandidateSet Inf τ
  have hmember :
      ∀ i : Fin R, i ∈ S → τ ≤ ∑ a : LongCodeValue q, Inf i a := by
    intro i hi
    have hi' : ∃ a : LongCodeValue q, τ ≤ Inf i a := by
      have hiS : i ∈ longCodeCandidateSet Inf τ := by
        simpa [S] using hi
      exact (Finset.mem_filter.mp hiS).2
    rcases hi' with ⟨a, ha⟩
    calc
      τ ≤ Inf i a := ha
      _ ≤ ∑ b : LongCodeValue q, Inf i b := by
            exact Finset.single_le_sum (fun b hb => hnonneg i b) (Finset.mem_univ a)
  have hsum :
      (S.card : ℝ) * τ ≤ S.sum (fun i => ∑ a : LongCodeValue q, Inf i a) := by
    calc
      (S.card : ℝ) * τ = S.sum (fun _ => τ) := by simp
      _ ≤ S.sum (fun i => ∑ a : LongCodeValue q, Inf i a) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hmember i hi
  have hsub :
      S.sum (fun i => ∑ a : LongCodeValue q, Inf i a)
        ≤ ∑ i : Fin R, ∑ a : LongCodeValue q, Inf i a := by
    have hsubset : S ⊆ Finset.univ := by
      intro i hi
      exact Finset.mem_univ i
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun i hi hnot => by
        exact Finset.sum_nonneg (fun a ha => hnonneg i a))
  have hbound : (S.card : ℝ) * τ ≤ T := le_trans hsum (le_trans hsub htotal)
  exact (le_div_iff₀ hτ).2 (by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbound)

end

end
end UniqueGames
