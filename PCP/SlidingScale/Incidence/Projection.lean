import PCP.Dinur.Powering.Multiset
import PCP.Dinur.Unsat
import PCP.EncodedLabelCover.Projection

/-!
# The constant-gap incidence projection test for Table 1, row 2

From a constraint graph `G` over an alphabet `S`, `incidenceProjection` builds a projection
Label-Cover game.  Its left vertices are the edge occurrences of `G` (the edge list is a
multiset, so parallel edges are separate occurrences), labelled by a pair in `S × S`; its right
vertices are the vertices of `G`, labelled by a symbol of `S`; and there is one edge for each
occurrence and each of its two endpoints.  The test accepts when the pair satisfies the
constraint and its value at the chosen endpoint is the endpoint's label; on a self-loop the two
coordinates of the pair must also agree, so both incidences of the loop test the same
symbol.  Testing a uniformly chosen endpoint loses at most a factor two in the gap:
the value is at most `1 - UNSAT(G)/2` (`incidenceProjection_soundness`).  The game is
left-regular of degree 2 and, for a `d`-regular `G`, right-regular of degree `d`.
-/

namespace PCP.SlidingScale

open PCP.Dinur PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.MultisetPowering
open PCP
open scoped BigOperators

noncomputable section

variable {V S : Type*} [DecidableEq V] [DecidableEq S]

/-- The incidence projection game of `G`: an occurrence labelled by a pair `a` projects to the
pair's value at the tested endpoint when `a` satisfies the constraint (with equal coordinates
on a self-loop), and rejects otherwise. -/
def incidenceProjection (G : ConstraintGraph V S) (hE : 0 < G.numEdges) :
    ProjectionLabelCoverMultigraph (Occ G) V (Dart G) (S × S) S where
  left := Prod.fst
  right := dartSrc G
  project := fun e a =>
    if a ∈ (occAt G e.1).rel ∧
        ((occAt G e.1).fst = (occAt G e.1).snd → a.1 = a.2) then
      some (if e.2 then a.1 else a.2)
    else none
  edge_nonempty := ⟨(⟨0, by rw [occList_length]; exact hE⟩, false)⟩

/-- The two endpoint checks on one occurrence recover the original constraint. -/
theorem incidenceProjection_both_checks (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (L : (Occ G → S × S) × (V → S)) (e : Occ G)
    (ht : (incidenceProjection G hE).SatisfiesEdge L (e, true))
    (hf : (incidenceProjection G hE).SatisfiesEdge L (e, false)) :
    SatisfiesEdge L.2 (occAt G e) := by
  simp only [ProjectionLabelCoverMultigraph.SatisfiesEdge, incidenceProjection,
    dartSrc_true, dartSrc_false, ite_true] at ht hf
  split_ifs at ht hf <;> simp_all [SatisfiesEdge]
  rwa [← ht, ← hf, Prod.mk.eta]

/-- Counting form of soundness: the number of accepted edges of the incidence game plus the
number of constraints of `G` violated by the vertex labeling is at most `2 |E(G)|`. -/
theorem incidenceProjection_accept_count (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (L : (Occ G → S × S) × (V → S)) :
    ((Finset.univ : Finset (Dart G)).filter
      ((incidenceProjection G hE).SatisfiesEdge L)).card + G.unsatCount L.2
      ≤ 2 * G.numEdges := by
  classical
  have hlocal (e : Occ G) :
      (if (incidenceProjection G hE).SatisfiesEdge L (e, true) then 1 else 0 : ℕ) +
        (if (incidenceProjection G hE).SatisfiesEdge L (e, false) then 1 else 0) +
        (if ¬ SatisfiesEdge L.2 (occAt G e) then 1 else 0) ≤ 2 := by
    by_cases ht : (incidenceProjection G hE).SatisfiesEdge L (e, true)
    · by_cases hf : (incidenceProjection G hE).SatisfiesEdge L (e, false)
      · have hs := incidenceProjection_both_checks G hE L e ht hf
        simp [ht, hf, hs]
      · simp only [ht, hf, ite_true, ite_false]
        split_ifs <;> omega
    · simp only [ht, ite_false]
      split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Occ G)))
    (fun e _ => hlocal e)
  have hunsat : (∑ e : Occ G, if ¬ SatisfiesEdge L.2 (occAt G e) then 1 else 0 : ℕ)
      = G.unsatCount L.2 := by
    rw [Finset.sum_boole, ← Fintype.card_subtype]
    exact card_occ_subtype G (fun e => ¬ SatisfiesEdge L.2 e)
  have haccept : ((Finset.univ : Finset (Dart G)).filter
        ((incidenceProjection G hE).SatisfiesEdge L)).card =
      ∑ e : Occ G,
        ((if (incidenceProjection G hE).SatisfiesEdge L (e, true) then 1 else 0 : ℕ) +
          (if (incidenceProjection G hE).SatisfiesEdge L (e, false) then 1 else 0)) := by
    have hc : (∑ d : Dart G,
        if (incidenceProjection G hE).SatisfiesEdge L d then 1 else 0 : ℕ) =
        ((Finset.univ : Finset (Dart G)).filter
          ((incidenceProjection G hE).SatisfiesEdge L)).card :=
      Finset.sum_boole _ _
    rw [← hc]
    exact Fintype.sum_prod_type _ |>.trans (by simp only [Fintype.sum_bool])
  rw [haccept]
  rw [Finset.sum_add_distrib, hunsat] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    occList_length, smul_eq_mul, Nat.mul_comm] using hsum

/-- The incidence test loses at most a factor two in the constraint gap. -/
theorem incidenceProjection_soundness [Fintype V] [Fintype S] [Nonempty S]
    (G : ConstraintGraph V S) (hE : 0 < G.numEdges) :
    (incidenceProjection G hE).ValueAtMost (1 - G.UNSAT / 2) := by
  intro L
  have hc := incidenceProjection_accept_count G hE L
  have hcR :
      (((Finset.univ : Finset (Dart G)).filter
        ((incidenceProjection G hE).SatisfiesEdge L)).card : ℝ) + G.unsatCount L.2
        ≤ 2 * (G.numEdges : ℝ) := by exact_mod_cast hc
  have hpos : (0 : ℝ) < G.numEdges := by exact_mod_cast hE
  have hgap := G.UNSAT_le L.2
  rw [unsatFracOn, le_div_iff₀ hpos] at hgap
  unfold ProjectionLabelCoverMultigraph.satFrac
  have hcard : Fintype.card (Dart G) = 2 * G.numEdges := by
    simp [Dart, Occ, occList_length, Nat.mul_comm]
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  nlinarith

/-- Completeness: a satisfying assignment of `G`, with each occurrence labelled by the pair of
its endpoint values, satisfies every edge of the incidence game. -/
theorem incidenceProjection_completeness (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (hsat : G.Satisfiable) : (incidenceProjection G hE).CompletelySatisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  refine ⟨(fun e => (σ (occAt G e).fst, σ (occAt G e).snd), σ), ?_⟩
  rintro ⟨e, t⟩
  have hrel := hσ (occAt G e) (occAt_mem_edges G e)
  have hloop : (occAt G e).fst = (occAt G e).snd →
      σ (occAt G e).fst = σ (occAt G e).snd := fun h => congrArg σ h
  cases t <;> simp [ProjectionLabelCoverMultigraph.SatisfiesEdge, incidenceProjection,
    dartSrc, dartEdge, show (σ (occAt G e).fst, σ (occAt G e).snd) ∈
      (occAt G e).rel from hrel] <;> exact hloop

/-- Every occurrence has exactly two endpoint checks, including self-loops. -/
theorem incidenceProjection_leftRegular (G : ConstraintGraph V S) (hE : 0 < G.numEdges) :
    (incidenceProjection G hE).LeftRegular 2 := by
  intro e
  let equiv : {d : Dart G // d.1 = e} ≃ Bool :=
    { toFun := fun d => d.1.2
      invFun := fun t => ⟨(e, t), rfl⟩
      left_inv := by
        rintro ⟨⟨r, t⟩, h⟩
        change r = e at h
        subst r
        rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr equiv).trans Fintype.card_bool

/-- If `G` is `d`-regular, the incidence game is right-regular of degree `d`. -/
theorem incidenceProjection_rightRegular (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    {d : ℕ} (hreg : G.IsRegular d) : (incidenceProjection G hE).RightRegular d := by
  intro v
  change Fintype.card (OutgoingDart G v) = d
  rw [card_outgoingDart, hreg v]

end

end PCP.SlidingScale
