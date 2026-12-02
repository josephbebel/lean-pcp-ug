import Hardness.Feige.Dinur.Chain
import CslibFrontier.Computability.PCP.ConstraintGraph

/-!
# A constraint graph as a bounded-occurrence 3CNF formula

Labels are `N`-bit strings (`enc : α ≃ (Fin N → Bool)`); label `a` of vertex `v` lives in the
variables `N v, ..., N v + N - 1`.  For every edge `e` and every ordered pair `(a, b)` of labels
that the edge's constraint rejects, the `2N`-literal clause "the tail label is not `a`, or the head
label is not `b`" is split by a chain (`Hardness.Feige.DinurCNF.chainClause`) with fresh auxiliary
variables into `2N - 2` three-literal clauses.  One always-true dummy clause makes the formula
nonempty.

The clause list is the concatenation over edge indices, so parallel edges keep their full weight.

## Main results

* `unsatFrac_ge`: if every labelling violates at least a `γ` fraction of the edges, every
  assignment violates at least a `γ / (1 + |α|² (2N - 2))` fraction of the clauses;
* `cnfB_satisfiable`: a satisfiable constraint graph gives a satisfiable formula;
* `occ_le`: if every vertex has degree at most `D`, every variable occurs in at most
  `3 + 3 |α|² (2N - 2) (D + 1)` clause positions.
-/

noncomputable section

namespace Hardness.Feige.DinurCNF.FrontierFinite

open Cslib.PCP

variable {n m : ℕ}

section Defs

variable {α : Type} [Fintype α] (N : ℕ) (enc : α ≃ (Fin N → Bool))

/-- The number of ordered pairs of labels. -/
abbrev nPairs (α : Type) [Fintype α] : ℕ := Fintype.card (α × α)

/-- The enumeration of ordered pairs of labels by `Fin (nPairs α)`. -/
def pairOf : Fin (nPairs α) ≃ α × α := (Fintype.equivFin (α × α)).symm

/-- Bit `ℓ` of the concatenated encodings of a pair of labels; `false` out of range. -/
def pbit (x y : α) (ℓ : ℕ) : Bool :=
  if h : ℓ < N then enc x ⟨ℓ, h⟩ else if h2 : ℓ - N < N then enc y ⟨ℓ - N, h2⟩ else false

variable (G : ConstraintGraph (Fin n) (Fin m) α)

/-- The variable carrying bit `ℓ` of the pair of labels at the ends of edge `e`. -/
def xvar (e : Fin m) (ℓ : ℕ) : ℕ :=
  if ℓ < N then N * (G.src e).val + ℓ else N * (G.dst e).val + (ℓ - N)

/-- The auxiliary variables of the chain of edge `e` and pair `p`. -/
def auxVar (G : ConstraintGraph (Fin n) (Fin m) α) (e : Fin m) (p : Fin (nPairs α)) (s : ℕ) : ℕ :=
  N * n + ((e.val * nPairs α + p.val) * (2 * N - 3) + s)

/-- Literal `ℓ` of the exclusion clause: true when the edge's bit differs from the pair's. -/
def litOf (e : Fin m) (p : Fin (nPairs α)) (ℓ : ℕ) : ℕ × Bool :=
  (xvar N G e ℓ, !pbit N enc (pairOf p).1 (pairOf p).2 ℓ)

open Classical in
/-- The edge's constraint rejects the pair. -/
def rejects (e : Fin m) (p : Fin (nPairs α)) : Bool :=
  decide (¬ G.rel e (pairOf p).1 (pairOf p).2)

/-- The clauses of one rejected pair. -/
def pairBlock (e : Fin m) (p : Fin (nPairs α)) : List Cl :=
  if rejects G e p then
    (List.range (2 * N - 2)).map (chainClause (litOf N enc G e p) (auxVar N G e p) (2 * N))
  else []

/-- The clauses of one edge occurrence. -/
def edgeBlock (e : Fin m) : List Cl :=
  (List.finRange (nPairs α)).flatMap (pairBlock N enc G e)

/-- The always-true clause that makes the formula nonempty. -/
def dummyClause : Cl := Cl.mk3 (0, true) (0, false) (0, true)

/-- The clause list of a constraint graph: the dummy clause, then the blocks of all edges in
order. -/
def cnfList : List Cl :=
  dummyClause :: (List.finRange m).flatMap (edgeBlock N enc G)

/-- The 3CNF formula of a constraint graph, with clause list `cnfList`. -/
def cnfB : CNFB := ofList (cnfList N enc G)

theorem cnfB_numClauses_pos : 0 < (cnfB N enc G).numClauses := by
  simp [cnfB, ofList, cnfList]

end Defs

section Gap

variable {α : Type} [Fintype α] {N : ℕ} (enc : α ≃ (Fin N → Bool)) (G : ConstraintGraph (Fin n) (Fin m) α)

theorem pbit_inj {x y x' y' : α}
    (h : ∀ ℓ < 2 * N, pbit N enc x y ℓ = pbit N enc x' y' ℓ) : x = x' ∧ y = y' := by
  constructor
  · apply enc.injective
    funext j
    have := h j.val (by omega)
    simpa [pbit, j.isLt] using this
  · apply enc.injective
    funext j
    have := h (N + j.val) (by omega)
    simpa [pbit, j.isLt] using this

/-- The labelling an assignment of the bit variables decodes to. -/
def lab (G : ConstraintGraph (Fin n) (Fin m) α) (τ : ℕ → Bool) : (Fin n → α) := fun v => enc.symm fun j => τ (N * v.val + j.val)

theorem xvar_lab (τ : ℕ → Bool) (e : Fin m) (ℓ : ℕ) (hℓ : ℓ < 2 * N) :
    τ (xvar N G e ℓ) = pbit N enc (lab enc G τ (G.src e)) (lab enc G τ (G.dst e)) ℓ := by
  by_cases h : ℓ < N
  · simp [xvar, pbit, lab, h]
  · have h2 : ℓ - N < N := by omega
    simp [xvar, pbit, lab, h, h2]

theorem litSat_iff (τ : ℕ → Bool) (e : Fin m) (p : Fin (nPairs α)) (ℓ : ℕ) :
    τ (litOf N enc G e p ℓ).1 = (litOf N enc G e p ℓ).2 ↔
      τ (xvar N G e ℓ) ≠ pbit N enc (pairOf p).1 (pairOf p).2 ℓ := by
  simp only [litOf]
  cases τ (xvar N G e ℓ) <;> cases pbit N enc (pairOf p).1 (pairOf p).2 ℓ <;> simp

/-- An edge unsatisfied by the decoded labelling has a violated clause in its block. -/
theorem exists_violated (hN : 2 ≤ N) (τ : ℕ → Bool) (e : Fin m)
    (he : e ∈ G.unsatEdges (lab enc G τ)) :
    ∃ p : Fin (nPairs α), ∃ c ∈ pairBlock N enc G e p, ¬ Cl.Sat τ c := by
  set p : Fin (nPairs α) := (pairOf (α := α)).symm (lab enc G τ (G.src e), lab enc G τ (G.dst e))
    with hp
  have hpo : pairOf p = (lab enc G τ (G.src e), lab enc G τ (G.dst e)) := by
    simp [hp]
  have hrej : rejects G e p = true := by
    rw [rejects, hpo]
    simpa only [ConstraintGraph.mem_unsatEdges, ConstraintGraph.Satisfies,
      decide_eq_true_eq] using he
  have hlit : ∀ ℓ < 2 * N, τ (litOf N enc G e p ℓ).1 ≠ (litOf N enc G e p ℓ).2 := by
    intro ℓ hℓ h
    rw [litSat_iff, xvar_lab enc G τ e ℓ hℓ, hpo] at h
    exact h rfl
  obtain ⟨s, hs, hv⟩ := chain_rejects (litOf N enc G e p) (auxVar N G e p) τ (2 * N) (by omega) hlit
  refine ⟨p, _, ?_, hv⟩
  rw [pairBlock, if_pos hrej]
  exact List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩

theorem card_unsat_le_unsatCount (hN : 2 ≤ N) (τ : ℕ → Bool) :
    (G.unsatEdges (lab enc G τ)).card ≤ (cnfB N enc G).unsatCount τ := by
  classical
  rw [cnfB, ofList_unsatCount, cnfList, List.countP_cons, List.countP_flatMap]
  refine le_trans ?_ (Nat.le_add_right _ _)
  show _ ≤ ((List.finRange m).map
    fun e => (edgeBlock N enc G e).countP fun c => decide (¬ Cl.Sat τ c)).sum
  rw [← Fin.sum_univ_def]
  rw [ConstraintGraph.unsatEdges, Finset.card_filter]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : e ∈ G.unsatEdges (lab enc G τ)
  · rw [if_pos (by simpa [ConstraintGraph.unsatEdges] using he)]
    obtain ⟨p, c, hc, hv⟩ := exists_violated enc G hN τ e he
    exact List.countP_pos_iff.2 ⟨c, List.mem_flatMap.2 ⟨p, List.mem_finRange p, hc⟩, by simpa using hv⟩
  · rw [if_neg (by simpa [ConstraintGraph.unsatEdges] using he)]
    exact Nat.zero_le _


theorem length_pairBlock_le (e : Fin m) (p : Fin (nPairs α)) :
    (pairBlock N enc G e p).length ≤ 2 * N - 2 := by
  unfold pairBlock
  split_ifs <;> simp

theorem length_edgeBlock_le (e : Fin m) :
    (edgeBlock N enc G e).length ≤ nPairs α * (2 * N - 2) := by
  unfold edgeBlock
  rw [List.length_flatMap]
  refine le_trans (List.sum_le_card_nsmul _ (2 * N - 2) ?_) (by simp)
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact length_pairBlock_le enc G e p

theorem numClauses_le :
    (cnfB N enc G).numClauses ≤ 1 + m * (nPairs α * (2 * N - 2)) := by
  rw [cnfB, ofList_numClauses, cnfList, List.length_cons, List.length_flatMap, Nat.add_comm]
  refine Nat.add_le_add_left (le_trans (List.sum_le_card_nsmul _ (nPairs α * (2 * N - 2)) ?_)
    (by simp)) 1
  intro x hx
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
  exact length_edgeBlock_le enc G e


/-- The gap transfers to the formula. For `N ≥ 2` and nonempty `α`: if the graph has
unsatisfiability value at least `γ > 0`, every assignment leaves at least a `γ / (1 + K)` fraction
of the clauses unsatisfied, where `K = nPairs α · (2N - 2)` bounds the number of clauses per
edge. -/
theorem unsatFrac_ge [Nonempty α] (hN : 2 ≤ N) (γ : ℝ) (hγ : 0 < γ) (hG : γ ≤ G.unsatVal) (τ : ℕ → Bool) :
    γ / (1 + (nPairs α * (2 * N - 2) : ℕ)) ≤ (cnfB N enc G).unsatFrac τ := by
  have h1 : γ ≤ G.unsatFrac (lab enc G τ) := hG.trans (G.unsatVal_le _)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      simp [ConstraintGraph.unsatFrac, h] at h1
      linarith
    · exact h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2R : γ * m ≤ ((G.unsatEdges (lab enc G τ)).card : ℝ) := by
    simpa only [ConstraintGraph.unsatFrac, Fintype.card_fin, le_div_iff₀ hmR] using h1
  have h3 : (G.unsatEdges (lab enc G τ)).card ≤ (cnfB N enc G).unsatCount τ :=
    card_unsat_le_unsatCount enc G hN τ
  have h4 := numClauses_le enc G
  set K : ℕ := nPairs α * (2 * N - 2) with hK
  have hpos := cnfB_numClauses_pos N enc G
  have hposR : (0 : ℝ) < (cnfB N enc G).numClauses := by exact_mod_cast hpos
  have h3R : ((G.unsatEdges (lab enc G τ)).card : ℝ) ≤ (cnfB N enc G).unsatCount τ := by
    exact_mod_cast h3
  have h4R : ((cnfB N enc G).numClauses : ℝ) ≤ m * (1 + K) := by
    have : (cnfB N enc G).numClauses ≤ m * (1 + K) := by nlinarith
    exact_mod_cast this
  rw [CNFB.unsatFrac, div_le_div_iff₀ (by positivity) hposR]
  have : γ * (cnfB N enc G).numClauses ≤ γ * (m * (1 + K)) :=
    mul_le_mul_of_nonneg_left h4R hγ.le
  nlinarith

end Gap

section Complete

open Classical

variable {α : Type} [Fintype α] {N : ℕ} (enc : α ≃ (Fin N → Bool)) (G : ConstraintGraph (Fin n) (Fin m) α)

/-- The assignment of the bit variables carrying a labelling. -/
def prim (G : ConstraintGraph (Fin n) (Fin m) α) (a : (Fin n → α)) (x : ℕ) : Bool :=
  if h : x / N < n then
    (if h2 : x % N < N then enc (a ⟨x / N, h⟩) ⟨x % N, h2⟩ else false)
  else false

theorem prim_eq (hN : 0 < N) (a : (Fin n → α)) (v : Fin n) (j : Fin N) :
    prim enc G a (N * v.val + j.val) = enc (a v) j := by
  have h1 : (N * v.val + j.val) / N = v.val := by
    rw [Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have h2 : (N * v.val + j.val) % N = j.val := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt j.isLt
  simp [prim, h1, h2]

/-- Whether literal `j` of the exclusion clause of (edge `e`, pair `p`) is true under the primary
assignment of `a`; out-of-range indices are `false`. -/
def litTrueN (a : (Fin n → α)) (e p j : ℕ) : Bool :=
  if he : e < m then
    (if hp : p < nPairs α then
      decide (prim enc G a (xvar N G ⟨e, he⟩ j) = !pbit N enc (pairOf ⟨p, hp⟩).1 (pairOf ⟨p, hp⟩).2 j)
    else false)
  else false

/-- The auxiliary assignment: variable `N n + (q (2N-3) + s)` with `q = e |P| + p` records
whether some literal `j ≥ s + 2` of the exclusion clause of `(e, p)` is true. -/
def auxVal (a : (Fin n → α)) (x : ℕ) : Bool :=
  let idx := x - N * n
  decide (∃ j, idx % (2 * N - 3) + 2 ≤ j ∧ j < 2 * N ∧
    litTrueN enc G a (idx / (2 * N - 3) / nPairs α) (idx / (2 * N - 3) % nPairs α) j = true)

/-- The full satisfying assignment built from a labelling. -/
def tau (a : (Fin n → α)) (x : ℕ) : Bool :=
  if x < N * n then prim enc G a x else auxVal enc G a x

theorem xvar_lt (hN : 0 < N) (e : Fin m) (ℓ : ℕ) (hℓ : ℓ < 2 * N) :
    xvar N G e ℓ < N * n := by
  unfold xvar
  split_ifs with h
  · have := (G.src e).isLt
    nlinarith
  · have := (G.dst e).isLt
    have h' : ℓ - N < N := by omega
    nlinarith

theorem prim_xvar (hN : 0 < N) (a : (Fin n → α)) (e : Fin m) (ℓ : ℕ) (hℓ : ℓ < 2 * N) :
    prim enc G a (xvar N G e ℓ) = pbit N enc (a (G.src e)) (a (G.dst e)) ℓ := by
  by_cases h : ℓ < N
  · have := prim_eq enc G hN a (G.src e) ⟨ℓ, h⟩
    simp only [xvar, if_pos h, pbit, dif_pos h]
    exact this
  · have h2 : ℓ - N < N := by omega
    have := prim_eq enc G hN a (G.dst e) ⟨ℓ - N, h2⟩
    simp only [xvar, if_neg h, pbit, dif_neg h, dif_pos h2]
    exact this

theorem tau_xvar (hN : 0 < N) (a : (Fin n → α)) (e : Fin m) (ℓ : ℕ) (hℓ : ℓ < 2 * N) :
    tau enc G a (xvar N G e ℓ) = pbit N enc (a (G.src e)) (a (G.dst e)) ℓ := by
  rw [tau, if_pos (xvar_lt G hN e ℓ hℓ)]
  exact prim_xvar enc G hN a e ℓ hℓ

theorem tau_aux (hN : 2 ≤ N) (a : (Fin n → α)) (e : Fin m) (p : Fin (nPairs α))
    (s : ℕ) (hs : s < 2 * N - 3) :
    tau enc G a (auxVar N G e p s) = true ↔
      ∃ j, s + 2 ≤ j ∧ j < 2 * N ∧
        tau enc G a (xvar N G e j) = !pbit N enc (pairOf p).1 (pairOf p).2 j := by
  have hP : 0 < nPairs α := lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hb : 0 < 2 * N - 3 := by omega
  have hge : ¬ auxVar N G e p s < N * n := by simp [auxVar]
  rw [tau, if_neg hge, auxVal]
  have hidx : auxVar N G e p s - N * n = (e.val * nPairs α + p.val) * (2 * N - 3) + s := by
    simp [auxVar]
  simp only [hidx, decide_eq_true_eq]
  have h1 : ((e.val * nPairs α + p.val) * (2 * N - 3) + s) % (2 * N - 3) = s := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hs
  have h2 : ((e.val * nPairs α + p.val) * (2 * N - 3) + s) / (2 * N - 3) = e.val * nPairs α + p.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hs, Nat.add_zero]
  have h3 : (e.val * nPairs α + p.val) / nPairs α = e.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt p.isLt, Nat.add_zero]
  have h4 : (e.val * nPairs α + p.val) % nPairs α = p.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt p.isLt
  rw [h1, h2, h3, h4]
  refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj => ?_
  rw [tau_xvar enc G (by omega) a e j hj, litTrueN, dif_pos e.isLt, dif_pos p.isLt,
    decide_eq_true_eq, prim_xvar enc G (by omega) a e j hj]

/-- Completeness: for `N ≥ 2`, if the constraint graph is satisfiable then so is its formula. -/
theorem cnfB_satisfiable (hN : 2 ≤ N) (hG : G.Satisfiable) : (cnfB N enc G).Satisfiable := by
  obtain ⟨a, ha⟩ := hG
  refine ⟨tau enc G a, ?_⟩
  rw [cnfB, ofList_sat_iff]
  intro c hc
  rw [cnfList, List.mem_cons] at hc
  rcases hc with rfl | hc
  · rw [dummyClause, Cl.sat_mk3]
    cases tau enc G a 0 <;> simp
  · obtain ⟨e, _, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨p, _, hc⟩ := List.mem_flatMap.1 hc
    rw [pairBlock] at hc
    split_ifs at hc with hrej
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
      have hs' := List.mem_range.1 hs
      refine chain_accepts (litOf N enc G e p) (auxVar N G e p) (tau enc G a) (2 * N) (by omega)
        ?_ ?_ s hs'
      · by_contra hno
        push Not at hno
        have hall : ∀ ℓ < 2 * N,
            pbit N enc (a (G.src e)) (a (G.dst e)) ℓ = pbit N enc (pairOf p).1 (pairOf p).2 ℓ := by
          intro ℓ hℓ
          have h1 := hno ℓ hℓ
          rw [litOf, tau_xvar enc G (by omega) a e ℓ hℓ] at h1
          simp only at h1
          revert h1
          cases pbit N enc (a (G.src e)) (a (G.dst e)) ℓ <;>
            cases pbit N enc (pairOf p).1 (pairOf p).2 ℓ <;> simp
        obtain ⟨h1, h2⟩ := pbit_inj enc hall
        have hsat := ha e
        simp only [ConstraintGraph.Satisfies] at hsat
        rw [h1, h2] at hsat
        simp [rejects, hsat] at hrej
      · intro s hs
        exact tau_aux enc G hN a e p s hs
    · simp at hc

end Complete

section Occ

open Classical

variable {α : Type} [Fintype α] {N : ℕ} (enc : α ≃ (Fin N → Bool)) (G : ConstraintGraph (Fin n) (Fin m) α)

theorem Cl.occ_le (x : ℕ) (c : Cl) : Cl.occ x c ≤ 3 := by
  unfold Cl.occ
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- The edges whose block can mention variable `x`. -/
def relevant (x : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun e =>
    (∃ ℓ < 2 * N, xvar N G e ℓ = x) ∨ ∃ (p : Fin (nPairs α)) (s : ℕ), s < 2 * N - 3 ∧ auxVar N G e p s = x

theorem occ_edgeBlock_eq_zero (x : ℕ) (e : Fin m) (he : e ∉ relevant (N := N) G x) :
    ((edgeBlock N enc G e).map (Cl.occ x)).sum = 0 := by
  rw [List.sum_eq_zero_iff]
  intro n hn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
  obtain ⟨p, _, hc⟩ := List.mem_flatMap.1 hc
  rw [pairBlock] at hc
  split_ifs at hc with hrej
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
    rw [Cl.occ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    apply he
    rw [relevant, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases chainClause_var (litOf N enc G e p) (auxVar N G e p) (2 * N) s (List.mem_range.1 hs) i with
      ⟨ℓ, hℓ, h⟩ | ⟨t, ht, h⟩
    · left; exact ⟨ℓ, hℓ, by rw [← hi]; exact h⟩
    · right; exact ⟨p, t, ht, by rw [← hi]; exact h⟩
  · simp at hc

theorem occ_edgeBlock_le (x : ℕ) (e : Fin m) :
    ((edgeBlock N enc G e).map (Cl.occ x)).sum ≤ 3 * (nPairs α * (2 * N - 2)) := by
  refine le_trans (List.sum_le_card_nsmul _ 3 ?_) ?_
  · intro n hn
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hn
    exact Cl.occ_le x c
  · rw [List.length_map, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (length_edgeBlock_le enc G e)

theorem auxVar_edge (hN : 2 ≤ N) (e : Fin m) (p : Fin (nPairs α)) (s : ℕ)
    (hs : s < 2 * N - 3) :
    (auxVar N G e p s - N * n) / (2 * N - 3) / nPairs α = e.val := by
  have hP : 0 < nPairs α := lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hb : 0 < 2 * N - 3 := by omega
  have hidx : auxVar N G e p s - N * n = (e.val * nPairs α + p.val) * (2 * N - 3) + s := by
    simp [auxVar]
  rw [hidx, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hs, Nat.add_zero, Nat.mul_comm,
    Nat.mul_add_div hP, Nat.div_eq_of_lt p.isLt, Nat.add_zero]

theorem xvar_div (hN : 0 < N) (e : Fin m) (ℓ : ℕ) (hℓ : ℓ < 2 * N) :
    xvar N G e ℓ / N = if ℓ < N then (G.src e).val else (G.dst e).val := by
  unfold xvar
  split_ifs with h
  · rw [Nat.mul_add_div hN, Nat.div_eq_of_lt h, Nat.add_zero]
  · rw [Nat.mul_add_div hN, Nat.div_eq_of_lt (by omega), Nat.add_zero]

theorem card_relevant_le (hN : 2 ≤ N) (D : ℕ)
    (hD : ∀ v : Fin n,
      (Finset.univ.filter fun e : Fin m => G.src e = v ∨ G.dst e = v).card ≤ D)
    (x : ℕ) : (relevant (N := N) G x).card ≤ D + 1 := by
  have hsplit : relevant (N := N) G x ⊆
      (Finset.univ.filter fun e : Fin m => ∃ ℓ < 2 * N, xvar N G e ℓ = x) ∪
      (Finset.univ.filter fun e : Fin m =>
        ∃ (p : Fin (nPairs α)) (s : ℕ), s < 2 * N - 3 ∧ auxVar N G e p s = x) := by
    intro e he
    rw [relevant, Finset.mem_filter] at he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases he.2 with h | h
    · left; exact ⟨Finset.mem_univ _, h⟩
    · right; exact ⟨Finset.mem_univ _, h⟩
  refine le_trans (Finset.card_le_card hsplit) (le_trans (Finset.card_union_le _ _) ?_)
  refine Nat.add_le_add ?_ ?_
  · by_cases hne : ∃ e0 : Fin m, ∃ ℓ < 2 * N, xvar N G e0 ℓ = x
    · obtain ⟨e0, ℓ0, hℓ0, h0⟩ := hne
      have hxd := xvar_div G (by omega) e0 ℓ0 hℓ0
      rw [h0] at hxd
      have hv : x / N < n := by
        rw [hxd]; split_ifs
        · exact (G.src e0).isLt
        · exact (G.dst e0).isLt
      refine le_trans (Finset.card_le_card ?_) (hD ⟨x / N, hv⟩)
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨ℓ, hℓ, h⟩ := he
      have hd := xvar_div G (by omega) e ℓ hℓ
      rw [h] at hd
      split_ifs at hd
      · left; exact Fin.ext hd.symm
      · right; exact Fin.ext hd.symm
    · push Not at hne
      rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e _ h => by
        obtain ⟨ℓ, hℓ, h⟩ := h; exact hne e ℓ hℓ h)]
      exact Nat.zero_le _
  · rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨p, s, hs, h⟩ := ha
    obtain ⟨p', s', hs', h'⟩ := hb
    apply Fin.ext
    rw [← auxVar_edge G hN a p s hs, ← auxVar_edge G hN b p' s' hs', h, h']

/-- Bounded occurrence: for `N ≥ 2`, if every vertex is incident to at most `D` edges then every
variable occurs in at most `3 + 3 · nPairs α · (2N - 2) · (D + 1)` clause positions. -/
theorem occ_le (hN : 2 ≤ N) (D : ℕ)
    (hD : ∀ v : Fin n,
      (Finset.univ.filter fun e : Fin m => G.src e = v ∨ G.dst e = v).card ≤ D)
    (x : ℕ) :
    ((cnfB N enc G).occ x).card ≤ 3 + 3 * (nPairs α * (2 * N - 2)) * (D + 1) := by
  rw [cnfB, ofList_occ, cnfList, List.map_cons, List.sum_cons]
  refine Nat.add_le_add (Cl.occ_le x _) ?_
  rw [List.map_flatMap]
  simp only [List.flatMap, List.sum_flatten, List.map_map]
  show ((List.finRange m).map
    fun e => ((edgeBlock N enc G e).map (Cl.occ x)).sum).sum ≤ _
  rw [← Fin.sum_univ_def,
    ← Finset.sum_subset (Finset.subset_univ (relevant (N := N) G x))
      (fun e _ he => occ_edgeBlock_eq_zero enc G x e he)]
  calc _ ≤ ∑ e ∈ relevant (N := N) G x, 3 * (nPairs α * (2 * N - 2)) :=
        Finset.sum_le_sum fun e _ => occ_edgeBlock_le enc G x e
    _ = (relevant (N := N) G x).card * (3 * (nPairs α * (2 * N - 2))) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (D + 1) * (3 * (nPairs α * (2 * N - 2))) :=
        Nat.mul_le_mul_right _ (card_relevant_le G hN D hD x)
    _ = _ := by ring

end Occ

end Hardness.Feige.DinurCNF.FrontierFinite

end
