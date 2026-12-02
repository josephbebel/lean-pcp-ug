import UniqueGames.LongCode.InfluenceBudget
import UniqueGames.LongCode.Verifier

/-!
# Influence-list bounds for cloud fibers

Influence-list bounds for the cloud functions of the composed long-code verifier.

This specializes the candidate-set bound `longCodeCandidateSet_card_le_of_partition` to the cloud
averages `g_{u,a}` of a folded proof family: at most `L · (1 - 1/q) / τ` coordinates have
degree-`≤ L` influence at least `τ` on some cloud fiber.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- For a folded proof family and `τ > 0`, at most `L · (1 - 1/q) / τ` coordinates `i` have
degree-`≤ L` influence at least `τ` on some cloud fiber `g_{u,a}` of `u`. -/
theorem longCodeCloudCandidateSet_card_le
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (u : G.U) (L : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ((longCodeCandidateSet
        (q := q) (R := R)
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ).card : ℝ)
      ≤
    ((L : ℝ) * (1 - 1 / q)) / τ := by
  apply longCodeCandidateSet_card_le_of_partition
    (q := q) (R := R) (L := L) (τ := τ) hτ
  · intro a x
    exact longCodeCloudFiber_nonneg (q := q) G F u a x
  · intro x
    exact sum_longCodeCloudFiber_eq_one (q := q) G F u x
  · intro a
    exact avg_longCodeCloudFiber_eq_inv (q := q) G F hF u a

end

end
end UniqueGames
