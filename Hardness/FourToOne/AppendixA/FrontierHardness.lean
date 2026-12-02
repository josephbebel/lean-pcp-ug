import Hardness.Feige.Dinur.ArithmeticFrontier
import Hardness.FourToOne.AppendixA.FrontierColoring

namespace Hardness.Feige

open Cslib.Complexity UniqueGames.DKKMS DinurCNF Hardness.FourToOne.AppendixA

/-- Proposition 2.1.2 for the base game, via the Frontier SAT reduction and base-game encoder. -/
theorem frontierBaseGame_npHard :
    ∃ (ε : ℝ) (_hε : 0 < ε) (hε1 : 1 - ε < 1),
      ε < 1 ∧ PromiseProblem.NPHard bundledGameEncoding.embedding
        (shapedGameGap Hardness.FourToOne.TheoremA2Slice.IsBaseGameShape (1 - ε) hε1) := by
  obtain ⟨B, δ, hδ, hB, hhard⟩ := frontierBoundedCNF_npHard
  obtain ⟨ε, hε, hε1, hbase⟩ := boundedCNFGap_reduces_baseGame hB hδ
  exact ⟨ε, hε, by linarith, hε1, hhard.trans hbase⟩

end Hardness.Feige

namespace Hardness.FourToOne

open AppendixA
open Cslib.Complexity Turing.MultiTapeTM Cslib.PCP.Encoded Cslib.PCP.HadamardTester
open Cslib.PCP.ConstraintGraph.Amplification.Arithmetic Hardness.Feige.DinurCNF

attribute [local irreducible] Cslib.PCP.ConstraintGraph.Amplification.Arithmetic.gap

/-- Theorem A.2 from the concrete Frontier base game and its fixed-repetition encoder. -/
theorem frontierTheoremA2_npHard :
    ∃ (γ : ℝ) (hγ : 0 < γ), γ < 1 ∧ ∀ (u : ℕ) (hu : 0 < u),
      PromiseProblem.NPHard UniqueGames.DKKMS.bundledGameEncoding.embedding
        (shapedGameGap (fun G => IsTheoremA2Instance G u)
          ((2 : ℝ) ^ (-(γ * (u : ℝ))))
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
            (neg_neg_of_pos (mul_pos hγ (by exact_mod_cast hu))))) := by
  obtain ⟨ε, hε, hsep, hε1, hhard⟩ := Hardness.Feige.frontierBaseGame_npHard
  obtain ⟨γ, hγ, hγ1, hred⟩ := theoremA2_of_frontierBase hε hε1
    (PromiseProblem.PolyTimeReducible.refl UniqueGames.DKKMS.bundledGameEncoding.embedding
      (shapedGameGap TheoremA2Slice.IsBaseGameShape (1 - ε) hsep))
  exact ⟨γ, hγ, hγ1, fun u hu => hhard.trans (hred u hu)⟩

/-- The Appendix A hypergraph-colouring hardness from Frontier's concrete SAT gap theorem. -/
theorem frontierHypergraphColoring_npHard :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : ℕ) (hc : 2 ≤ c),
      ∃ (ε : ℝ) (hε : 0 < ε), ε < 1 ∧ Real.exp (-Real.exp (K * (c : ℝ) ^ 3)) ≤ ε ∧
        PromiseProblem.NPHard encBits (hypergraphColoringGap c hc ε hε) := by
  obtain ⟨K, hK, h⟩ := boundedGraphGap_reduces_hypergraphColoring (by decide)
    selectedAlphabetBits id encConstraintTable arithmeticGapDegree gap_pos
  refine ⟨K, hK, fun c hc => ?_⟩
  obtain ⟨ε, hε, hε1, hbound, hred⟩ := h c hc
  exact ⟨ε, hε, hε1, hbound,
    PromiseProblem.npHard_of_polyTimeReducible_SAT (sat_reduces_arithmeticGapGraph.trans hred)⟩

end Hardness.FourToOne
