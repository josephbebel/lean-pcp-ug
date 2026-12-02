import Hardness.ThreeLin.FoldedEnumeration.GraphGap
import Hardness.ThreeLin.Regular.ArithmeticFrontier
import CslibFrontier.Computability.PCP.Encoded.GapTheorem

/-!
# The CNF-to-3LIN reduction through the folded equation writer

Frontier supplies the constraint-graph gap. The graph-game construction
and folded test produce the raw gap, and the arithmetic expander
regularizer converts its three-quarter soundness specialization.
-/

namespace Hardness.ThreeLin.FoldedEnumeration

open Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM UniqueGames.DKKMS
open Cslib.PCP.ConstraintGraph.Amplification.Arithmetic

-- Use the fixed numerical gap through its bounds.
attribute [local irreducible] gap

theorem gapGraph_cnf_computableInPolyTime :
    ComputableInPolyTime (gapGraph : CNF ℕ → Graph RelationTable) encCNF
      (Graph.encoding (encConstraintTable (α := SelectedAlphabet))) := by
  exact isPolyTime_gapGraph (enc := encNat) (formula := fun φ : CNF ℕ => φ)
    (ComputableInPolyTime.id' (encIn := encCNF))

/-- The promise satisfied by the outputs of Frontier's arithmetic gap reduction. -/
noncomputable def frontierDinurGap : PromiseProblem (Graph RelationTable) :=
  encodedGraphGap gap gap_pos

/-- Frontier's encoded Dinur reduction into the selected-alphabet graph promise. -/
theorem sat_reduces_encodedGraphGap :
    PromiseProblem.PolyTimeReducible encCNF
      (Graph.encoding (encConstraintTable (α := SelectedAlphabet)))
      (PromiseProblem.ofSet SAT) frontierDinurGap := by
  refine ⟨(gapGraph : CNF ℕ → Graph RelationTable), gapGraph_cnf_computableInPolyTime, ?_, ?_⟩
  · intro φ hφ
    change (gapGraph φ).WellFormed ∧ ((gapGraph φ).toGraph id).Satisfiable
    exact ⟨wellFormed_gapGraph φ, (satisfiable_gapGraph_iff φ).mpr hφ⟩
  · intro φ hφ
    change (gapGraph φ).WellFormed ∧ gap ≤ ((gapGraph φ).toGraph id).unsatVal
    exact ⟨wellFormed_gapGraph φ, gap_le_unsatVal_gapGraph φ hφ⟩

/-- The folded construction reduces CNF satisfiability to the raw 3LIN gap. -/
theorem sat_reduces_foldedRawThreeLinGap {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : 1 / 2 + δ < 1 - ε) :
    PromiseProblem.PolyTimeReducible encCNF rawEncoding.embedding (PromiseProblem.ofSet SAT)
      (rawThreeLinGap ε (1 / 2 + δ) hgap) :=
  sat_reduces_encodedGraphGap.trans (encodedGraphGap_reduces_foldedRaw gap_pos gap_le_one hε hδ hgap)

/-- The raw gap obtained by the folded writer is NP-hard. -/
theorem foldedRawThreeLinGap_npHard {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : 1 / 2 + δ < 1 - ε) :
    PromiseProblem.NPHard rawEncoding.embedding (rawThreeLinGap ε (1 / 2 + δ) hgap) :=
  PromiseProblem.npHard_of_polyTimeReducible_SAT (sat_reduces_foldedRawThreeLinGap hε hδ hgap)

/-- Compose the folded writer with the arithmetic expander regularizer. -/
theorem sat_reduces_foldedRegularThreeLinGap {ε : ℝ} (hε : 0 < ε)
    (hgap : regularizationSoundness frontierArithmeticRegularizer < 1 - ε) :
    PromiseProblem.PolyTimeReducible encCNF bundledThreeLinEncoding.embedding
      (PromiseProblem.ofSet SAT)
      (regularThreeLinGap ε (regularizationSoundness frontierArithmeticRegularizer) hgap) := by
  have hraw : (3 / 4 : ℝ) < 1 - ε :=
    (show (3 / 4 : ℝ) ≤ 24 / 25 by norm_num).trans_lt ((le_max_left _ _).trans_lt hgap)
  obtain ⟨f, hf, hy, hn⟩ :=
    sat_reduces_foldedRawThreeLinGap hε (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 4 < 1 - ε by linarith)
  have h : PromiseProblem.PolyTimeReducible encCNF rawEncoding.embedding
      (PromiseProblem.ofSet SAT) (rawThreeLinGap ε (3 / 4) hraw) := by
    refine ⟨f, hf, hy, ?_⟩
    intro φ hφ τ
    exact (hn hφ τ).trans_eq (by norm_num)
  exact h.trans (regularThreeLinGap_reduces _ hε hgap frontierArithmeticRegularizer_computableInPolyTime)

end Hardness.ThreeLin.FoldedEnumeration
