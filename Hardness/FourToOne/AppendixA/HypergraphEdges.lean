import Hardness.FourToOne.AppendixA.HypergraphCells
import Hardness.FourToOne.AppendixA.HypergraphWire

/-!
# Edge, constraint, agreement and window tests for the Appendix A hypergraph

Lookups in the bit-string encoding of a bundled game: `edgeAt` reads its edge table and
`constraintAt` its constraint table. On top of them, `agreeAccept` and `windowAccept` are the digit
forms of the two coordinate conditions of the layered edge relation `LayerEdge`: agreement outside
the window `{i, …, j-1}`, and edges of the game inside it. Each test is polynomial-time and agrees
with its set-level counterpart on encoded games.
-/

noncomputable section

namespace Hardness.FourToOne.HypergraphEncoder

open RepeatedEncoder
open scoped BigOperators

theorem edgeAt_encode (G : UniqueGames.DKKMS.BundledGame) (a : Fin G.nA) (b : Fin G.nB) :
    edgeAt G.encode a b ↔ (a, b) ∈ G.game.edges := by
  have h : (a, b) ∈ UniqueGames.DKKMS.BundledGame.decodeEdges G.nA G.nB G.edgeBits ↔
      (a, b) ∈ G.game.edges := by rw [UniqueGames.DKKMS.BundledGame.decodeEdges_edgeBits]
  simpa only [UniqueGames.DKKMS.BundledGame.decodeEdges, Finset.mem_filter,
    Finset.mem_univ, true_and, UniqueGames.DKKMS.bitAt, edgeAt, edgeTable_encode,
    header_one_encode, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using h

theorem constraintAt_encode (G : UniqueGames.DKKMS.BundledGame)
    (a : Fin G.nA) (b : Fin G.nB) (α : Fin G.sA) (β : Fin G.sB) :
    constraintAt G.encode a b α β ↔ (α, β) ∈ G.game.constraint (a, b) := by
  have h : (α, β) ∈ UniqueGames.DKKMS.BundledGame.decodeConstraint
      G.nA G.nB G.sA G.sB G.constraintBits (a, b) ↔ (α, β) ∈ G.game.constraint (a, b) := by
    rw [UniqueGames.DKKMS.BundledGame.decodeConstraint_constraintBits]
  simpa only [UniqueGames.DKKMS.BundledGame.decodeConstraint, Finset.mem_filter,
    Finset.mem_univ, true_and, UniqueGames.DKKMS.bitAt, constraintAt, constraintTable_encode,
    header_one_encode, header_two_encode, header_three_encode, finProdFinEquiv_apply_val,
    Nat.add_comm, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm] using h


theorem agreeAccept_iff (p q ℓ i j : ℕ) (v w : AppendixA.Layered.Vec (Fin p) (Fin q) ℓ) :
    agreeAccept p q (ℓ - 1) i j (Numbering.sumVecEquiv p q (ℓ - 1) v)
      (Numbering.sumVecEquiv p q (ℓ - 1) w) ↔
      ∀ k : Fin (ℓ - 1), k.val + 1 < i ∨ j ≤ k.val + 1 → v k = w k := by
  unfold agreeAccept
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  simpa only [Equiv.symm_apply_apply, TableFill.digit, digit] using
    (Numbering.sumVecEquiv_symm_coord_eq p q (ℓ - 1)
      (Numbering.sumVecEquiv p q (ℓ - 1) v) (Numbering.sumVecEquiv p q (ℓ - 1) w) k).symm

theorem windowAccept_iff (G : UniqueGames.DKKMS.BundledGame) (ℓ i j : ℕ)
    (v w : AppendixA.Layered.Vec (Fin G.nA) (Fin G.nB) ℓ) :
    windowAccept (ℓ - 1) G.encode G.nA G.nB i j
      (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) v)
      (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) w) ↔
      ∀ k : Fin (ℓ - 1), i ≤ k.val + 1 → k.val + 1 < j →
        ∀ a b, v k = Sum.inl a → w k = Sum.inr b → (a, b) ∈ G.game.edges := by
  have hcell : ∀ (a : Fin G.nA) (b : Fin G.nB),
      (if (edgeTable G.encode).getD (a.val * G.nB + b.val) false then 1 else 0) =
        if (a, b) ∈ G.game.edges then 1 else 0 := by
    intro a b
    have h := edgeAt_encode G a b
    simp only [edgeAt, header_one_encode] at h
    simp only [h]
  have h := AppendixA.layerEdgeWindow_iff_count G.nA G.nB ℓ i j
    (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) v)
    (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) w) G.game.edges
    (fun index => if (edgeTable G.encode).getD index false then 1 else 0) hcell
  simp only [Equiv.symm_apply_apply] at h
  unfold windowAccept
  rw [Fin.sum_univ_eq_sum_range
    (fun k => TableFill.edgeVal G.nA G.nB i j
      (digit (G.nA + G.nB) (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) v))
      (digit (G.nA + G.nB) (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) w))
      (fun index => if (edgeTable G.encode).getD index false then 1 else 0) k) (ℓ - 1)]
  exact h.symm

end Hardness.FourToOne.HypergraphEncoder
