import Hardness.Feige.Dinur.FrontierWriter
import Hardness.Feige.Dinur.FrontierFinite
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction

namespace Hardness.Feige.DinurCNF

open Cslib.PCP.Encoded FrontierFinite

noncomputable section

variable {A C : Type} [Fintype A]

omit [Fintype A] in
theorem pbit_eq_getD {N : ℕ} (label : A ≃ (Fin N → Bool)) (a b : A) (i : ℕ) :
    pbit N label a b i = (List.ofFn (label a) ++ List.ofFn (label b)).getD i false := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < N
  · rw [List.getElem?_append_left (by simpa using hi)]
    simp [pbit, hi]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi)]
    by_cases h : i - N < N
    · simp [pbit, hi, h]
    · simp [pbit, hi, h]

theorem frontierPairBlock_eq {N : ℕ} (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool)
    (G : Graph C) (hG : G.WellFormed) (e : Fin G.edges.length)
    (p : Fin (Fintype.card (A × A))) :
    frontierPairBlock label eval G.vertices (G.edges.get e, e.val) p =
      pairBlock N label (G.toFiniteGraph eval hG) e p := by
  unfold frontierPairBlock pairBlock rejects
  simp only [Graph.toFiniteGraph]
  have hlit : (fun i =>
      (if i < N then N * (G.edges.get e).src + i else
        N * (G.edges.get e).dst + (i - N),
       !((List.ofFn (label ((Fintype.equivFin (A × A)).symm p).1) ++
         List.ofFn (label ((Fintype.equivFin (A × A)).symm p).2)).getD i false))) =
      litOf N label (G.toFiniteGraph eval hG) e p := by
    funext i
    simp only [litOf, xvar, Graph.toFiniteGraph, pairOf, pbit_eq_getD]
  rw [hlit]
  have hrej : (!(eval (G.edges.get e).constraint (pairOf p).1 (pairOf p).2)) =
      decide (¬ eval (G.edges.get e).constraint (pairOf p).1 (pairOf p).2 = true) := by
    cases eval (G.edges.get e).constraint (pairOf p).1 (pairOf p).2 <;> simp
  rw [show (Fintype.equivFin (A × A)).symm p = pairOf p from rfl, hrej]
  simp only [decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; simp_all)

theorem frontierCNF_eq {N : ℕ} (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool)
    (G : Graph C) (hG : G.WellFormed) :
    frontierCNF label eval G = cnfB N label (G.toFiniteGraph eval hG) := by
  have hzip : G.edges.zipIdx = (List.finRange G.edges.length).map fun i => (G.edges.get i, i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [List.getElem_zipIdx]
  unfold frontierCNF cnfB cnfList dummyClause
  rw [hzip, List.flatMap_map]
  congr 2
  apply List.flatMap_congr
  intro e _
  unfold edgeBlock
  exact List.flatMap_congr fun p _ => frontierPairBlock_eq label eval G hG e p

theorem frontierCNF_satisfiable {N : ℕ} (hN : 2 ≤ N) (label : A ≃ (Fin N → Bool))
    (eval : C → A → A → Bool) (G : Graph C) (hG : G.WellFormed)
    (hs : (G.toGraph eval).Satisfiable) : (frontierCNF label eval G).Satisfiable := by
  obtain ⟨a, ha⟩ := hs
  rw [frontierCNF_eq label eval G hG]
  apply cnfB_satisfiable label _ hN
  exact ⟨fun i => a i.val, fun e => ha e⟩

theorem frontierCNF_numClauses_pos {N : ℕ} (label : A ≃ (Fin N → Bool))
    (eval : C → A → A → Bool) (G : Graph C) :
    0 < (frontierCNF label eval G).numClauses := by
  simp [frontierCNF, ofList]

theorem frontierCNF_boundedOcc {N : ℕ} (hN : 2 ≤ N) (label : A ≃ (Fin N → Bool))
    (eval : C → A → A → Bool) (G : Graph C) (hG : G.WellFormed) (D : ℕ)
    (hD : ∀ v : Fin G.vertices,
      (Finset.univ.filter fun e : Fin G.edges.length =>
        (G.edges.get e).src = v.val ∨ (G.edges.get e).dst = v.val).card ≤ D) :
    (frontierCNF label eval G).BoundedOcc
      (3 + 3 * (Fintype.card (A × A) * (2 * N - 2)) * (D + 1)) := by
  rw [frontierCNF_eq label eval G hG]
  apply occ_le label _ hN D
  intro v
  let H := G.toFiniteGraph eval hG
  have he : (Finset.univ.filter fun e => H.src e = v ∨ H.dst e = v) =
      Finset.univ.filter (fun e : Fin G.edges.length =>
        (G.edges.get e).src = v.val ∨ (G.edges.get e).dst = v.val) := by
    apply Finset.filter_congr
    intro e _
    exact or_congr Fin.ext_iff Fin.ext_iff
  change (Finset.univ.filter fun e => H.src e = v ∨ H.dst e = v).card ≤ D
  rw [he]
  exact hD v

theorem frontierCNF_unsatFrac_ge [Nonempty A] {N : ℕ} (hN : 2 ≤ N) (label : A ≃ (Fin N → Bool))
    (eval : C → A → A → Bool) (G : Graph C) (hG : G.WellFormed) (γ : ℝ) (hγ : 0 < γ)
    (hgap : γ ≤ (G.toGraph eval).unsatVal) (τ : ℕ → Bool) :
    γ / (1 + ((Fintype.card (A × A) * (2 * N - 2) : ℕ) : ℝ)) ≤
      (frontierCNF label eval G).unsatFrac τ := by
  rw [frontierCNF_eq label eval G hG]
  rw [← G.unsatVal_toFiniteGraph eval hG] at hgap
  exact unsatFrac_ge label _ hN γ hγ hgap τ

open Cslib.Complexity in
/-- The bounded-occurrence source promise for the base-game reduction. -/
def boundedCNFGap (B : ℕ) (δ : ℝ) (hδ : 0 < δ) : PromiseProblem CNFB where
  yes := {ψ | 0 < ψ.numClauses ∧ ψ.BoundedOcc B ∧ ψ.Satisfiable}
  no := {ψ | 0 < ψ.numClauses ∧ ψ.BoundedOcc B ∧ ∀ τ, δ ≤ ψ.unsatFrac τ}
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    intro ψ hy hn
    obtain ⟨_, _, τ, hτ⟩ := hy
    have hz : ψ.unsatFrac τ = 0 := by
      simp only [CNFB.unsatFrac, CNFB.unsatCount_eq_zero_iff.mpr hτ, Nat.cast_zero, zero_div]
    exact (not_le_of_gt hδ) (hz ▸ hn.2.2 τ)

/-- Bound the incident edge occurrences at each vertex, counting parallel edges separately. -/
def incidentDegreeLE (G : Graph C) (D : ℕ) : Prop :=
  ∀ v : Fin G.vertices, (Finset.univ.filter fun e : Fin G.edges.length =>
    (G.edges.get e).src = v.val ∨ (G.edges.get e).dst = v.val).card ≤ D

open Cslib.Complexity in
/-- The Dinur graph promise with a fixed bound on incident edge occurrences. -/
def boundedGraphGap [Nonempty A] (eval : C → A → A → Bool) (D : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    PromiseProblem (Graph C) where
  yes := {G | G.WellFormed ∧ incidentDegreeLE G D ∧ (G.toGraph eval).Satisfiable}
  no := {G | G.WellFormed ∧ incidentDegreeLE G D ∧ γ ≤ (G.toGraph eval).unsatVal}
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    intro G hy hn
    have hz := (G.toGraph eval).unsatVal_eq_zero_iff.mpr hy.2.2
    exact (not_le_of_gt hγ) (hz ▸ hn.2.2)

open Cslib.Complexity in
/-- Dinur's graph-to-CNF stage as a verified Frontier promise reduction. -/
theorem boundedGraphGap_reduces_cnf [Nonempty A] [Finite C] {N : ℕ}
    (hN : 2 ≤ N) (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool)
    (encC : C ↪ List Bool) (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    let B := 3 + 3 * (Fintype.card (A × A) * (2 * N - 2)) * (D + 1)
    let δ := γ / (1 + ((Fintype.card (A × A) * (2 * N - 2) : ℕ) : ℝ))
    PromiseProblem.PolyTimeReducible (Graph.encoding encC) cnfBEncoding
      (boundedGraphGap eval D γ hγ) (boundedCNFGap B δ (div_pos hγ (by positivity))) := by
  intro B δ
  refine ⟨frontierCNF label eval, frontierCNF_computableInPolyTime label eval encC, ?_, ?_⟩
  · intro G hG
    exact ⟨frontierCNF_numClauses_pos label eval G,
      frontierCNF_boundedOcc hN label eval G hG.1 D hG.2.1,
      frontierCNF_satisfiable hN label eval G hG.1 hG.2.2⟩
  · intro G hG
    exact ⟨frontierCNF_numClauses_pos label eval G,
      frontierCNF_boundedOcc hN label eval G hG.1 D hG.2.1,
      frontierCNF_unsatFrac_ge hN label eval G hG.1 γ hγ hG.2.2⟩

end

end Hardness.Feige.DinurCNF
