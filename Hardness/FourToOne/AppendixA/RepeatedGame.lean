import UniqueGames.DKKMS.GameEncoding
import Games.LabelCover.Transport
import Mathlib.Algebra.BigOperators.Fin

/-! The bundled parallel repetition and its table coordinates. -/

namespace Hardness.FourToOne.TheoremA2Slice

open Games

variable {X Y : Type*}

/-- The edge set of the `u`-fold repetition: question pairs that are edges in every coordinate. -/
def repeatEdges [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × Y)) (u : ℕ) : Finset ((Fin u → X) × (Fin u → Y)) :=
  Finset.univ.filter fun p => ∀ i, (p.1 i, p.2 i) ∈ E

theorem mem_repeatEdges [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {E : Finset (X × Y)} {u : ℕ} {p : (Fin u → X) × (Fin u → Y)} :
    p ∈ repeatEdges E u ↔ ∀ i, (p.1 i, p.2 i) ∈ E := by
  rw [repeatEdges, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- The repeated edge set is the `u`-fold product, so it has `|E|^u` elements. -/
theorem card_repeatEdges [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × Y)) (u : ℕ) : (repeatEdges E u).card = E.card ^ u := by
  classical
  have hbij : (repeatEdges E u).card
      = (Fintype.piFinset fun _ : Fin u => E).card := by
    refine Finset.card_bij' (fun p _ => fun i => (p.1 i, p.2 i))
      (fun f _ => (fun i => (f i).1, fun i => (f i).2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Fintype.mem_piFinset]
      exact mem_repeatEdges.1 hp
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      exact mem_repeatEdges.2 hf
    · intro p _; rfl
    · intro f _; funext i; rfl
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem repeatEdges_nonempty [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {E : Finset (X × Y)} (hE : E.Nonempty) (u : ℕ) : (repeatEdges E u).Nonempty := by
  obtain ⟨e, he⟩ := hE
  exact ⟨(fun _ => e.1, fun _ => e.2), mem_repeatEdges.2 fun _ => he⟩

/-- The `u`-fold repetition of a bundled game, before `Fin`-indexing. -/
def repeatLabelCover (G : UniqueGames.DKKMS.BundledGame) (u : ℕ) :
    LabelCover (Fin u → Fin G.nA) (Fin u → Fin G.nB) (Fin u → Fin G.sA) (Fin u → Fin G.sB) where
  edges := repeatEdges G.game.edges u
  constraint := fun e =>
    Finset.univ.filter fun q => ∀ i, (q.1 i, q.2 i) ∈ G.game.constraint (e.1 i, e.2 i)
  edges_nonempty := repeatEdges_nonempty G.game.edges_nonempty u

/-- **The `u`-fold repetition of a bundled game.**  This is what the encoder of Theorem A.2 has to
write out, and pinning `f`'s output to it is what keeps `exists_repeatedGameEncoder_mem_FP` from
being trivially true. -/
def repeatBundled (G : UniqueGames.DKKMS.BundledGame) (u : ℕ) : UniqueGames.DKKMS.BundledGame where
  nA := G.nA ^ u
  nB := G.nB ^ u
  sA := G.sA ^ u
  sB := G.sB ^ u
  game := (repeatLabelCover G u).congr finFunctionFinEquiv finFunctionFinEquiv
    finFunctionFinEquiv finFunctionFinEquiv

@[simp] theorem repeatBundled_sA (G : UniqueGames.DKKMS.BundledGame) (u : ℕ) :
    (repeatBundled G u).sA = G.sA ^ u := rfl

@[simp] theorem repeatBundled_sB (G : UniqueGames.DKKMS.BundledGame) (u : ℕ) :
    (repeatBundled G u).sB = G.sB ^ u := rfl

theorem repeatBundled_edges (G : UniqueGames.DKKMS.BundledGame) (u : ℕ) :
    (repeatBundled G u).game.edges
      = (repeatEdges G.game.edges u).image
          fun e => (finFunctionFinEquiv e.1, finFunctionFinEquiv e.2) := rfl

/-- **The edge table, per cell.**  Radix `(nA, nB)`, `u` digits: the cell at `(a, b)` is set
exactly when every coordinate of the decoded pair is an edge of `G`. -/
theorem mem_repeatEdges_image (G : UniqueGames.DKKMS.BundledGame) (u : ℕ)
    (a : Fin (G.nA ^ u)) (b : Fin (G.nB ^ u)) :
    (a, b) ∈ (repeatEdges G.game.edges u).image
        (fun e => (finFunctionFinEquiv e.1, finFunctionFinEquiv e.2))
      ↔ ∀ i : Fin u,
          (finFunctionFinEquiv.symm a i, finFunctionFinEquiv.symm b i) ∈ G.game.edges :=
  (Games.LabelCover.mem_image_equivProd _ _).trans mem_repeatEdges

/-- **The constraint table, per cell**, before `Fin`-indexing.  Radix `(nA, nB, sA, sB)`,
`u` digits.  The transported form is one `Games.LabelCover.mem_image_equivProd` away. -/
theorem mem_repeatLabelCover_constraint (G : UniqueGames.DKKMS.BundledGame) (u : ℕ)
    (e : (Fin u → Fin G.nA) × (Fin u → Fin G.nB))
    (p : (Fin u → Fin G.sA) × (Fin u → Fin G.sB)) :
    p ∈ (repeatLabelCover G u).constraint e
      ↔ ∀ i, (p.1 i, p.2 i) ∈ G.game.constraint (e.1 i, e.2 i) := by
  show p ∈ Finset.univ.filter
      (fun q : (Fin u → Fin G.sA) × (Fin u → Fin G.sB) =>
        ∀ i, (q.1 i, q.2 i) ∈ G.game.constraint (e.1 i, e.2 i)) ↔ _
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)


/-- **`G`'s edge table, read by coordinates.**  Bit `a·nB + b` is the edge indicator of `(a, b)`.
This is the address the leaf computes. -/
theorem edgeBits_getD_coord (G : UniqueGames.DKKMS.BundledGame) (a : Fin G.nA) (b : Fin G.nB) :
    G.edgeBits.getD ((a : ℕ) * G.nB + (b : ℕ)) false = decide ((a, b) ∈ G.game.edges) := by
  have hidx : (a : ℕ) * G.nB + (b : ℕ) = ((finProdFinEquiv (a, b) : Fin (G.nA * G.nB)) : ℕ) := by
    show _ = (b : ℕ) + G.nB * (a : ℕ)
    ring
  rw [hidx]
  have h := UniqueGames.DKKMS.bitAt_ofFn
    (fun i : Fin (G.nA * G.nB) => decide (finProdFinEquiv.symm i ∈ G.game.edges))
    (finProdFinEquiv (a, b))
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- **`G`'s constraint table, read by coordinates.**  Bit
`(a·nB + b)·(sA·sB) + (α·sB + β)` says whether the label pair `(α, β)` satisfies the constraint
at the edge `(a, b)`. -/
theorem constraintBits_getD_coord (G : UniqueGames.DKKMS.BundledGame) (a : Fin G.nA) (b : Fin G.nB)
    (α : Fin G.sA) (β : Fin G.sB) :
    G.constraintBits.getD
        (((a : ℕ) * G.nB + (b : ℕ)) * (G.sA * G.sB) + ((α : ℕ) * G.sB + (β : ℕ))) false
      = decide ((α, β) ∈ G.game.constraint (a, b)) := by
  have hidx : ((a : ℕ) * G.nB + (b : ℕ)) * (G.sA * G.sB) + ((α : ℕ) * G.sB + (β : ℕ))
      = ((finProdFinEquiv (finProdFinEquiv (a, b), finProdFinEquiv (α, β)) :
          Fin (G.nA * G.nB * (G.sA * G.sB))) : ℕ) := by
    show _ = ((β : ℕ) + G.sB * (α : ℕ)) + G.sA * G.sB * ((b : ℕ) + G.nB * (a : ℕ))
    ring
  rw [hidx]
  have h := UniqueGames.DKKMS.bitAt_ofFn
    (fun i : Fin (G.nA * G.nB * (G.sA * G.sB)) =>
      decide (finProdFinEquiv.symm (finProdFinEquiv.symm i).2 ∈
        G.game.constraint (finProdFinEquiv.symm (finProdFinEquiv.symm i).1)))
    (finProdFinEquiv (finProdFinEquiv (a, b), finProdFinEquiv (α, β)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact h

end Hardness.FourToOne.TheoremA2Slice
