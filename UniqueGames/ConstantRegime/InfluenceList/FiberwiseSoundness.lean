import UniqueGames.ConstantRegime.InfluenceList.NoCommonExistence

/-!
# UniqueGames.ConstantRegime.InfluenceList.FiberwiseSoundness

Paper-facing q-ary long-code soundness consequences of the no-common-influence
theorem.  The statements here expand the local edge inequality and the folded
outer-verifier bound, so downstream code can plug in the analytic no-common
theorem without reopening the local/list-soundness abstraction.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
Fiberwise q-ary long-code soundness from the existential no-common theorem.

For every local error, the no-common theorem supplies a degree cutoff and an
influence threshold.  With those parameters, every balanced pair of q-ary
long-code fibers has transported noisy acceptance bounded by the Borell
partition benchmark, except on edges whose decoded influence lists are
compatible.
-/
theorem qaryFiberwiseInfluenceListLocalSoundness_of_noCommon
    {q : ℕ} [NeZero q] {ρ eps : ℝ}
    (H : TwoFunctionNoCommonInfluenceInvarianceExistsQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (heps : 0 < eps) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {R : ℕ} [NeZero R],
          ∀ (π : Equiv.Perm (Fin R))
            (h0 h1 : LongCodeInfluencePartition q R),
            LongCodeInfluencePartitionNonneg h0 →
            LongCodeInfluencePartitionNonneg h1 →
            LongCodeInfluencePartitionSumsToOne h0 →
            LongCodeInfluencePartitionSumsToOne h1 →
            LongCodeInfluencePartitionBalanced h0 →
            LongCodeInfluencePartitionBalanced h1 →
              longCodeTransportedPartitionCrossAcceptance
                  (q := q) (R := R) π ρ h0 h1
                ≤
              longCodeBorellPartitionBenchmark q ρ eps +
                (1 - longCodeBorellPartitionBenchmark q ρ eps) *
                  (if longCodeScoreListsCompatible
                      (q := q) (R := R) L θ π h0 h1
                   then 1 else 0) := by
  rcases exists_influenceListLocalSoundness_of_twoFunctionNoCommonExistence
      (q := q) (ρ := ρ) (eps := eps) H hρ heps with
    ⟨L, θ, hθ, hlocal⟩
  refine ⟨L, θ, hθ, ?_⟩
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  exact hlocal π h0 h1 h0non h1non h0sum h1sum h0bal h1bal

section

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Q-ary long-code partition soundness from the no-common theorem and outer
list-soundness.

This is the direct averaged version of the fiberwise statement for arbitrary
balanced vertex partitions.  The list-size condition is exactly the score-list
cardinality bound produced by thresholding degree-`Ldeg` influences.
-/
theorem _root_.UniqueGames.PermutationOuter.innerQaryLongCodeSoundness_of_noCommon_listSound
    {q : ℕ} [NeZero q] {ρ eps ν : ℝ} {N : ℕ}
    (H : TwoFunctionNoCommonInfluenceInvarianceExistsQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (heps : 0 < eps)
    (hListSound : G.ListSound N ν)
    (hBench_le_one : longCodeBorellPartitionBenchmark q ρ eps ≤ 1) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        (((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
          ∀ P : G.VertexPartitionFamily q,
            G.innerValue (q := q) ρ P ≤
              longCodeBorellPartitionBenchmark q ρ eps +
                (1 - longCodeBorellPartitionBenchmark q ρ eps) * ν) := by
  rcases H heps with ⟨Ldeg, θ, hθ, hanalytic⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro hN P
  exact G.innerValue_le_of_twoFunction_borellBenchmark_listSound
    (q := q) (ρ := ρ) (ε := eps) (θ := θ) (ν := ν)
    (Ldeg := Ldeg) (N := N)
    hanalytic hρ hListSound P hθ hN hBench_le_one

/--
Folded q-ary long-code soundness from the no-common theorem and outer
list-soundness.

This is the paper-facing soundness statement for actual folded long-code proof
families: once the no-common theorem has chosen `Ldeg` and `θ`, any outer game
whose list soundness covers lists of size `((Ldeg : ℝ) * (1 - 1 / q)) / θ`
has folded value at most the Borell partition benchmark plus the surviving
outer list value.
-/
theorem _root_.UniqueGames.PermutationOuter.foldedQaryLongCodeSoundness_of_noCommon_listSound
    {q : ℕ} [NeZero q] {ρ eps ν : ℝ} {N : ℕ}
    (H : TwoFunctionNoCommonInfluenceInvarianceExistsQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (heps : 0 < eps)
    (hListSound : G.ListSound N ν)
    (hBench_le_one : longCodeBorellPartitionBenchmark q ρ eps ≤ 1) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        (((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
          ∀ F : G.FoldedProofFamily q,
            G.foldedInnerValue (q := q) ρ F ≤
              longCodeBorellPartitionBenchmark q ρ eps +
                (1 - longCodeBorellPartitionBenchmark q ρ eps) * ν) := by
  rcases H heps with ⟨Ldeg, θ, hθ, hanalytic⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro hN F
  exact G.foldedInnerValue_le_of_twoFunction_borellBenchmark_listSound
    (q := q) (ρ := ρ) (ε := eps) (θ := θ) (ν := ν)
    (Ldeg := Ldeg) (N := N)
    hanalytic hρ hListSound F hθ hN hBench_le_one

end

end

end UniqueGames.ConstantRegime
