import Hardness.ThreeLin.Regular.ArithmeticFrontier
import Hardness.BhangaleKhot.Sparsify.FrontierTheorem13

namespace Hardness.BhangaleKhot.Sparsify

open Cslib.Complexity Hardness.ThreeLin

theorem theorem_1_3_frontier_npHard :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∃ a b : ℝ, 0 < b ∧ ∃ hgap : b < a,
        (D : ℝ) / (C * Real.log D ^ 2) ≤ a / b ∧
        ∀ {α : Type} {enc : α ↪ List Bool} {L : Set α}, L ∈ NP enc →
          PromiseProblem.RPReducible enc bundledGraphEncoding.embedding
            (PromiseProblem.ofSet L) (boundedDegreeISGap D a b hgap) := by
  apply theorem_1_3_frontier_npHard_of_exactThreeLin frontierArithmeticRegularizer
    frontierArithmeticRegularizer_computableInPolyTime
  intro ε hε hgap
  have hhard := GapExactThreeLin_npHard hε (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 4 < 1 - ε by linarith)
  rw [show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at hhard
  refine ⟨GapExactThreeLin (1 - ε) (3 / 4), hhard, ?_, ?_⟩
  · intro F hF
    obtain ⟨hlen, hvalue⟩ := mem_yes_GapExactThreeLin.mp hF
    exact ⟨fun c hc => (hlen c hc).1, hvalue⟩
  · intro F hF
    obtain ⟨hlen, hvalue⟩ := (mem_no_GapExactThreeLin hgap).mp hF
    exact ⟨fun c hc => (hlen c hc).1, hvalue⟩

end Hardness.BhangaleKhot.Sparsify
