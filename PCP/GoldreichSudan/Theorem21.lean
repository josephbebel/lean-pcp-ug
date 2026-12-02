import PCP.GoldreichSudan.Theorem57.Family

/-!
# Goldreich–Sudan Theorem 2.1

Theorem 2.1 of Goldreich–Sudan (*Locally Testable Codes and PCPs of Almost-Linear Length*): for
every `c > 1/2` there are binary linear codes of block length at most `exp((log k)^c) * k` for
message length `k`, with constant relative distance and a 25-query tester. It is derived from
the code family of Theorem 5.7 (`theorem57`), first with a fixed rejection slack and then with a
slack sequence tending to zero.
-/

namespace PCP.GoldreichSudan
section

open Filter
open scoped Topology

noncomputable section

/-- **Theorem 2.1** (Goldreich–Sudan §2.1), with a fixed slack. For every `c > 1/2` there are
constants `kappa, rho, Lambda > 0` such that for every `kZero` and every slack `0 < o < 3/4`
there is an injective binary linear code with message length `k ≥ kZero`, block length
`M ≤ exp((log k)^c) * k`, relative distance at least `rho`, and a 25-query tester rejecting
words at distance `epsilon` with probability at least `kappa * epsilon - Lambda * o`. -/
theorem theorem21_fixedSlack (c : ℝ) (hc : 1 / 2 < c) :
    ∃ kappa rho Lambda : ℝ,
      0 < kappa ∧ 0 < rho ∧ 0 < Lambda ∧
      ∀ kZero : ℕ, ∀ o : ℝ, 0 < o → o < 3 / 4 →
        ∃ k M : ℕ, kZero ≤ k ∧ k ≤ M ∧
          ∃ C : Code (ZMod 2) k M,
            IsLinearCode C ∧ Function.Injective C.encode ∧ rho ≤ C.minDistance ∧
              ∃ (Rand : Type) (_ : Fintype Rand), Nonempty Rand ∧
                Nonempty (CodewordTester (ZMod 2) C.codewords 25 Rand
                  (fun epsilon => kappa * epsilon - Lambda * o)) ∧
                (M : ℝ) ≤ Real.exp ((Real.log k) ^ c) * (k : ℝ) :=
  theorem57 c hc

/-- **Theorem 2.1** (Goldreich–Sudan), with one unbounded family and additive rejection slack
tending to zero. For every `c > 1/2` there are constants `kappa, rho, Lambda > 0` and slacks
`o j → 0` such that for each `j` there is an injective binary linear code with message length
`k ≥ j + 1`, block length `M ≤ exp((log k)^c) * k`, relative distance at least `rho`, and a
25-query tester on its codeword set with rejection `kappa * epsilon - Lambda * o j`. -/
theorem theorem21 (c : ℝ) (hc : 1 / 2 < c) :
    ∃ kappa rho Lambda : ℝ,
      0 < kappa ∧ 0 < rho ∧ 0 < Lambda ∧
      ∃ o : ℕ → ℝ, (∀ j, 0 < o j ∧ o j < 3 / 4) ∧
        Filter.Tendsto o Filter.atTop (nhds 0) ∧
        ∀ j : ℕ, ∃ k M : ℕ, j + 1 ≤ k ∧ k ≤ M ∧
          ∃ C : Code (ZMod 2) k M,
            IsLinearCode C ∧ Function.Injective C.encode ∧ rho ≤ C.minDistance ∧
              ∃ (Rand : Type) (_ : Fintype Rand), Nonempty Rand ∧
                Nonempty (CodewordTester (ZMod 2) C.codewords 25 Rand
                  (fun epsilon => kappa * epsilon - Lambda * o j)) ∧
                (M : ℝ) ≤ Real.exp ((Real.log k) ^ c) * (k : ℝ) := by
  obtain ⟨kappa, rho, Lambda, hkappa, hrho, hLambda, hfamily⟩ := theorem21_fixedSlack c hc
  let o : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2)
  have ho : ∀ j, 0 < o j ∧ o j < 3 / 4 := by
    intro j
    have hhalf : o j ≤ 1 / 2 := by
      dsimp [o]
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨by dsimp [o]; positivity, by linarith⟩
  have hzero : Filter.Tendsto o Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    convert h using 1
    funext j
    dsimp [o]
    push_cast
    congr 1
    ring
  refine ⟨kappa, rho, Lambda, hkappa, hrho, hLambda, o, ho, hzero, ?_⟩
  intro j
  exact hfamily (j + 1) (o j) (ho j).1 (ho j).2

end

end
end PCP.GoldreichSudan
