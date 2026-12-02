import Slice.LowDegreeTest.Section7.MatchingMarginal
import Slice.LowDegreeTest.Section4.Proposition42
import PCP.BSVW03.LowDegree.IterationArithmetic

/-!
# The terminal matching completion (TR26-152, Section 7)

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). At the last step of the large-distance iteration in Section 7, Proposition 4.2
gives one perfect matching of the remaining vertices whose restriction is farther than `ε₀` from
degree `d`. Under the uniform distribution that matching has probability `1 / #matchings`, so
the event has at least this probability (`terminalCompletionProbability_ge_inv_card`).
Equations (25) and (26) then bound the number of matchings on `2 * n₀` vertices by `(2n₀)!` and
by `N!` for any `N ≥ 2 * n₀`.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- A perfect matching is determined by the equivalence listing its ordered left and right
endpoints. This injection gives the factorial bound on the number of matchings. -/
theorem matchingVertexEquiv_injective {n : ℕ} :
    Function.Injective (matchingVertexEquiv (n := n)) := by
  intro M N h
  apply perfectMatching_ext_edge
  intro k
  have hleft : M.left k = N.left k := by
    simpa using congrArg (fun V => V (Sum.inl k)) h
  have hright : M.right k = N.right k := by
    simpa using congrArg (fun V => V (Sum.inr k)) h
  simp [matchingEdge, hleft, hright]

/-- The number of indexed perfect matchings on `2*n` vertices is at most
`(2*n)!`, as used in equation (25). -/
theorem card_perfectMatching_le_factorial (n : ℕ) :
    Fintype.card (PerfectMatching n) ≤ Nat.factorial (2 * n) := by
  calc
    Fintype.card (PerfectMatching n) ≤
        Fintype.card ((Fin n ⊕ Fin n) ≃ Fin (2 * n)) :=
      Fintype.card_le_of_injective (matchingVertexEquiv (n := n))
        matchingVertexEquiv_injective
    _ = Nat.factorial (2 * n) := by
      obtain ⟨M⟩ := perfectMatching_nonempty n
      rw [Fintype.card_equiv (matchingVertexEquiv M)]
      simp [two_mul]

/-- If `ε₀` is below both the mixed distance of `f` and `(1/2)^(d+3)`, then a uniformly random
perfect matching `M` satisfies `ε₀ < δ_d(f^{(M)})` with probability at least
`1 / #(PerfectMatching n₀)`. -/
theorem terminalCompletionProbability_ge_inv_card
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (epsilon0 : ℚ)
    (hglobal : epsilon0 < mixedFunctionDistance (d := d) f)
    (hcutoff : epsilon0 < (1 / 2 : ℚ) ^ (d + 3)) :
    1 / (Fintype.card (PerfectMatching n₀) : ℝ) ≤
      Probability.eventProb (fun M : PerfectMatching n₀ =>
        (epsilon0 : ℝ) <
          (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  obtain ⟨M, hM⟩ := proposition42 hn hd hnd f
  have hepsilon :
      epsilon0 <
        min (mixedFunctionDistance (d := d) f)
          ((1 / 2 : ℚ) ^ (d + 3)) :=
    lt_min hglobal hcutoff
  have hsuccess :
      epsilon0 < matchingRestrictionDistance (d := d) M f :=
    hepsilon.trans_le hM
  apply PCP.BSVW03.one_div_card_le_eventProb_of_mem
  exact_mod_cast hsuccess

/-- Equation (25): under the hypotheses of `terminalCompletionProbability_ge_inv_card`, the
event `ε₀ < δ_d(f^{(M)})` has probability at least `1 / (2n₀)!`. -/
theorem equation25_terminalCompletionProbability_ge
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (epsilon0 : ℚ)
    (hglobal : epsilon0 < mixedFunctionDistance (d := d) f)
    (hcutoff : epsilon0 < (1 / 2 : ℚ) ^ (d + 3)) :
    1 / (Nat.factorial (2 * n₀) : ℝ) ≤
      Probability.eventProb (fun M : PerfectMatching n₀ =>
        (epsilon0 : ℝ) <
          (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  have hcardpos :
      (0 : ℝ) < Fintype.card (PerfectMatching n₀) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (perfectMatching_nonempty n₀)
  calc
    1 / (Nat.factorial (2 * n₀) : ℝ) ≤
        1 / (Fintype.card (PerfectMatching n₀) : ℝ) := by
      apply one_div_le_one_div_of_le hcardpos
      exact_mod_cast card_perfectMatching_le_factorial n₀
    _ ≤ _ :=
      terminalCompletionProbability_ge_inv_card hn hd hnd f epsilon0
        hglobal hcutoff

/-- Equation (26): the bound of equation (25) with `(2n₀)!` replaced by `N!` for any
`N ≥ 2 * n₀`. In the paper, `N = 2 * (d + 1)^C`, and `2 * n₀ = n - 2 * (p + 1)` is the number of
vertices left at the last step. -/
theorem equation26_terminalCompletionProbability_ge
    {n₁ n₀ d N : ℕ} {G : Type*} [AddCommGroup G]
    (hvertices : 2 * n₀ ≤ N)
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (epsilon0 : ℚ)
    (hglobal : epsilon0 < mixedFunctionDistance (d := d) f)
    (hcutoff : epsilon0 < (1 / 2 : ℚ) ^ (d + 3)) :
    1 / (Nat.factorial N : ℝ) ≤
      Probability.eventProb (fun M : PerfectMatching n₀ =>
        (epsilon0 : ℝ) <
          (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  have hfactorial :
      Nat.factorial (2 * n₀) ≤ Nat.factorial N :=
    Nat.factorial_le hvertices
  calc
    1 / (Nat.factorial N : ℝ) ≤
        1 / (Nat.factorial (2 * n₀) : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast hfactorial
    _ ≤ _ :=
      equation25_terminalCompletionProbability_ge hn hd hnd f epsilon0
        hglobal hcutoff

end

end Slice.LowDegreeTest
