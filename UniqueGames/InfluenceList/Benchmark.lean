import UniqueGames.InfluenceList.Verifier

/-!
# Borell benchmark for influence-list soundness

The analytic theorem is usually stated per answer fiber with error `ε / q`.  After summing over
the `q` fibers, the local partition benchmark is `q * Γ_ρ(1 / q) + ε`, where `Γ_ρ` is Borell's
Gaussian noise-stability function `borelGamma`.  This file restates the local and global
soundness theorems with these benchmarks.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/-- Per-fiber Borell benchmark with the local error split over q answer fibers. -/
def longCodeBorellFiberBenchmark (q : ℕ) [NeZero q] (ρ ε : ℝ) : ℝ :=
  borelGamma ρ (1 / q) + ε / q

/-- Summed q-ary partition Borell benchmark. -/
def longCodeBorellPartitionBenchmark (q : ℕ) [NeZero q] (ρ ε : ℝ) : ℝ :=
  (q : ℝ) * borelGamma ρ (1 / q) + ε

/-- Summing q copies of the per-fiber benchmark gives the partition benchmark. -/
theorem q_mul_longCodeBorellFiberBenchmark_eq
    (q : ℕ) [NeZero q] (ρ ε : ℝ) :
    (q : ℝ) * longCodeBorellFiberBenchmark q ρ ε =
      longCodeBorellPartitionBenchmark q ρ ε := by
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  unfold longCodeBorellFiberBenchmark longCodeBorellPartitionBenchmark
  field_simp [hq]

/--
Local list soundness from the two-function theorem stated with the standard
per-fiber Borell benchmark.
-/
theorem influenceListLocalSoundness_of_twoFunction_borellBenchmark
    {q : ℕ} [NeZero q] {ρ ε θ : ℝ} {L : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ
        (longCodeBorellFiberBenchmark q ρ ε) L θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    LongCodeInfluenceListLocalSoundness q ρ
      (longCodeBorellPartitionBenchmark q ρ ε) L θ := by
  exact influenceListLocalSoundness_of_twoFunction
    (q := q) (ρ := ρ)
    (fiberBound := longCodeBorellFiberBenchmark q ρ ε)
    (τ := longCodeBorellPartitionBenchmark q ρ ε)
    (θ := θ) (L := L)
    hanalytic hρ
    (le_of_eq (q_mul_longCodeBorellFiberBenchmark_eq q ρ ε))

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Global pair-edge soundness with the partition Borell benchmark `τ = q * Γ_ρ(1/q) + ε`: the inner
value is at most `τ + (1 - τ) * ν` when the outer game is `(N, ν)`-list-sound.
-/
theorem innerValue_le_of_twoFunction_borellBenchmark_listSound
    {q : ℕ} [NeZero q] {ρ ε θ ν : ℝ} {Ldeg N : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ
        (longCodeBorellFiberBenchmark q ρ ε) Ldeg θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hListSound : G.ListSound N ν)
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hτ_le_one : longCodeBorellPartitionBenchmark q ρ ε ≤ 1) :
    G.innerValue (q := q) ρ P ≤
      longCodeBorellPartitionBenchmark q ρ ε +
        (1 - longCodeBorellPartitionBenchmark q ρ ε) * ν := by
  exact G.innerValue_le_of_listSound
    (q := q) (ρ := ρ)
    (τ := longCodeBorellPartitionBenchmark q ρ ε)
    (θ := θ) (ν := ν) (Ldeg := Ldeg) (N := N)
    (influenceListLocalSoundness_of_twoFunction_borellBenchmark
      (q := q) (ρ := ρ) (ε := ε) (θ := θ) (L := Ldeg)
      hanalytic hρ)
    hListSound P hθ hN hτ_le_one

/--
The same soundness bound for a family of folded long-code proofs, with the partition Borell
benchmark.
-/
theorem foldedInnerValue_le_of_twoFunction_borellBenchmark_listSound
    {q : ℕ} [NeZero q] {ρ ε θ ν : ℝ} {Ldeg N : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ
        (longCodeBorellFiberBenchmark q ρ ε) Ldeg θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hListSound : G.ListSound N ν)
    (F : G.FoldedProofFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hτ_le_one : longCodeBorellPartitionBenchmark q ρ ε ≤ 1) :
    G.foldedInnerValue (q := q) ρ F ≤
      longCodeBorellPartitionBenchmark q ρ ε +
        (1 - longCodeBorellPartitionBenchmark q ρ ε) * ν := by
  exact G.innerValue_le_of_twoFunction_borellBenchmark_listSound
    hanalytic hρ hListSound F.toVertexPartitionFamily hθ hN hτ_le_one

end PermutationOuter

end

end
end UniqueGames
