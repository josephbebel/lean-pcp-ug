import Hardness.Feige.Theorem211.BoundedOccurrence
import PCP.Dinur.Unsat

/-!
# Constant-alphabet constraint graphs to gap 3CNF

Encode each eight-symbol label in three bits. For every edge and every symbol
pair, split the six-bit exclusion clause into four three-literal clauses, using
three fresh auxiliary variables. Allowed pairs contribute four tautologies.
Thus the clause count is exactly 256 times the edge count (`encode_numClauses`), and each violated
edge forces a distinct violated clause. The formula is satisfiable when the graph is
(`encode_satisfiable`), and every assignment violates at least a `UNSAT / 256` fraction of its
clauses (`encode_gap`).
-/

noncomputable section

namespace Hardness.Feige.GraphToCNF

open scoped BigOperators Classical
open PCP.Dinur PCP.Dinur.ConstraintGraph
open BoundedOccurrence (Clause clauseSat formula formula_unsatCount formula_clauses)

/-- A fixed identification of the eight labels with three-bit strings. -/
def bits : Fin 8 ≃ (Fin 3 → Bool) := Fintype.equivOfCardEq (by simp)

/-- The chain that splits a six-literal clause `l` into four three-literal clauses, with
auxiliary variables `v 0`, `v 1`, `v 2`. -/
def chain (l : Fin 6 → ℕ × Bool) (v : Fin 3 → ℕ) : Fin 4 → Clause :=
  ![![l 0, l 1, (v 0, true)],
    ![(v 0, false), l 2, (v 1, true)],
    ![(v 1, false), l 3, (v 2, true)],
    ![(v 2, false), l 4, l 5]]

/-- The values of the chain's auxiliary variables that satisfy it when the six-literal clause is
satisfied: auxiliary `j` records that none of the first `j + 2` literals holds (`b` gives which
literals hold). -/
def chainAux (b : Fin 6 → Bool) : Fin 3 → Bool :=
  ![!(b 0 || b 1), !(b 0 || b 1 || b 2), !(b 0 || b 1 || b 2 || b 3)]

/-- When all exclusion literals fail, every assignment to the auxiliaries rejects a clause. -/
theorem chain_rejects (l : Fin 6 → ℕ × Bool) (v : Fin 3 → ℕ) (a : ℕ → Bool)
    (hl : ∀ i, a (l i).1 ≠ (l i).2) : ∃ j, ¬clauseSat a (chain l v j) := by
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  cases hv0 : a (v 0) <;> cases hv1 : a (v 1) <;> cases hv2 : a (v 2) <;>
    simp_all [chain, clauseSat, Fin.exists_fin_succ]

/-- A satisfied long clause extends to the chain by recording its unsatisfied prefixes. -/
theorem chain_accepts (l : Fin 6 → ℕ × Bool) (v : Fin 3 → ℕ) (a : ℕ → Bool)
    (hl : ∃ i, a (l i).1 = (l i).2)
    (hv : ∀ i, a (v i) = chainAux (fun i => decide (a (l i).1 = (l i).2)) i) :
    ∀ j, clauseSat a (chain l v j) := by
  intro j
  fin_cases j <;>
    simp [chain, clauseSat, Fin.exists_fin_succ, hv, chainAux] at * <;> tauto

variable {V : Type*} [Fintype V]

/-- Edge occurrences of `G`, indexed by position in a list of its edges. -/
abbrev EdgeIndex (G : ConstraintGraph V (Fin 8)) := Fin G.edges.toList.length
/-- An ordered pair of labels. -/
abbrev Pair := Fin 8 × Fin 8
/-- The variables of the formula: three label bits for each vertex, and three chain auxiliaries for
each edge occurrence and label pair. -/
abbrev Var (G : ConstraintGraph V (Fin 8)) :=
  (V × Fin 3) ⊕ (EdgeIndex G × Pair × Fin 3)
/-- Clause indices: an edge occurrence, a label pair, and a position in the chain. -/
abbrev ClauseIndex (G : ConstraintGraph V (Fin 8)) := EdgeIndex G × Pair × Fin 4

/-- The natural-number name of a variable, from a fixed enumeration of `Var G`. -/
def name (G : ConstraintGraph V (Fin 8)) (v : Var G) : ℕ := (Fintype.equivFin (Var G) v).val

/-- The edge at an edge index. -/
def edge (G : ConstraintGraph V (Fin 8)) (e : EdgeIndex G) := G.edges.toList.get e

/-- The six literals of the exclusion clause of edge `e` and label pair `p`: the label bits of the
two endpoints, each required to differ from the corresponding bit of `p`. -/
def literals (G : ConstraintGraph V (Fin 8)) (e : EdgeIndex G) (p : Pair) : Fin 6 → ℕ × Bool :=
  ![(name G (.inl ((edge G e).fst, 0)), !(bits p.1 0)),
    (name G (.inl ((edge G e).fst, 1)), !(bits p.1 1)),
    (name G (.inl ((edge G e).fst, 2)), !(bits p.1 2)),
    (name G (.inl ((edge G e).snd, 0)), !(bits p.2 0)),
    (name G (.inl ((edge G e).snd, 1)), !(bits p.2 1)),
    (name G (.inl ((edge G e).snd, 2)), !(bits p.2 2))]

/-- The auxiliary variables of the chain of edge `e` and label pair `p`. -/
def auxiliary (G : ConstraintGraph V (Fin 8)) (e : EdgeIndex G) (p : Pair) (i : Fin 3) : ℕ :=
  name G (.inr (e, p, i))

/-- The clause at index `(e, p, j)`: a tautology when the constraint of edge `e` accepts `p`,
otherwise clause `j` of the chain of the exclusion clause of `p`. -/
def clause (G : ConstraintGraph V (Fin 8)) (c : ClauseIndex G) : Clause :=
  if c.2.1 ∈ (edge G c.1).rel then ![(0, true), (0, false), (0, true)]
  else chain (literals G c.1 c.2.1) (auxiliary G c.1 c.2.1) c.2.2

/-- The 3CNF formula of `G`, with `256` clauses per edge occurrence; parallel edges and repeated
clauses keep their multiplicity. -/
def encode (G : ConstraintGraph V (Fin 8)) : CNFB :=
  formula (Finset.univ.val.map (clause G))

/-- The labelling decoded from an assignment: the label of `v` is read from its three bits. -/
def decoded (G : ConstraintGraph V (Fin 8)) (a : ℕ → Bool) (v : V) : Fin 8 :=
  bits.symm fun i => a (name G (.inl (v, i)))

/-- The pair selected by an assignment falsifies all six literals in its exclusion clause. -/
theorem literals_decoded (G : ConstraintGraph V (Fin 8)) (a : ℕ → Bool) (e : EdgeIndex G) :
    ∀ i, a (literals G e (decoded G a (edge G e).fst, decoded G a (edge G e).snd) i).1 ≠
      (literals G e (decoded G a (edge G e).fst, decoded G a (edge G e).snd) i).2 := by
  intro i
  fin_cases i <;> simp [literals, decoded]

/-- The uniform block size gives the exact normalization used in the gap estimate. -/
theorem encode_numClauses (G : ConstraintGraph V (Fin 8)) :
    (encode G).numClauses = 256 * G.numEdges := by
  simp [encode, formula, BoundedOccurrence.length_enumerate, ClauseIndex, EdgeIndex, Pair,
    numEdges, Nat.mul_comm]

/-- The number of clauses of `encode G` violated by `a`, as a sum over edges, label pairs and
chain positions. -/
theorem encode_unsatCount (G : ConstraintGraph V (Fin 8)) (a : ℕ → Bool) :
    (encode G).unsatCount a =
      ∑ e : EdgeIndex G, ∑ p : Pair, ∑ j : Fin 4,
        if ¬clauseSat a (clause G (e, p, j)) then 1 else 0 := by
  rw [encode, formula_unsatCount, Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter fun c : ClauseIndex G => ¬clauseSat a (clause G c)).card = _
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

/-- Each rejected graph edge charges a clause in its own occurrence block. -/
theorem unsatCount_le_encode (G : ConstraintGraph V (Fin 8)) (a : ℕ → Bool) :
    G.unsatCount (decoded G a) ≤ (encode G).unsatCount a := by
  have hmap : Finset.univ.val.map (edge G) = G.edges := by
    unfold edge
    rw [Fin.univ_def]
    change ((List.finRange G.edges.toList.length).map G.edges.toList.get :
      Multiset (ConstraintEdge V (Fin 8))) = _
    rw [← List.ofFn_eq_map, List.ofFn_get, Multiset.coe_toList]
  have hcount : G.unsatCount (decoded G a) = ∑ e : EdgeIndex G,
      if ¬SatisfiesEdge (decoded G a) (edge G e) then 1 else 0 := by
    unfold ConstraintGraph.unsatCount unsatEdges
    conv_lhs => rw [← hmap]
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter fun e : EdgeIndex G =>
      ¬SatisfiesEdge (decoded G a) (edge G e)).card = _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcount, encode_unsatCount]
  apply Finset.sum_le_sum
  intro e he
  by_cases hs : SatisfiesEdge (decoded G a) (edge G e)
  · simp [hs]
  · let p : Pair := (decoded G a (edge G e).fst, decoded G a (edge G e).snd)
    have hp : p ∉ (edge G e).rel := hs
    obtain ⟨j, hj⟩ := chain_rejects (literals G e p) (auxiliary G e p) a
      (literals_decoded G a e)
    have hbad : ¬clauseSat a (clause G (e, p, j)) := by
      simp only [clause, hp, ite_false]
      exact hj
    have hinner : 1 ≤ ∑ j : Fin 4,
        if ¬clauseSat a (clause G (e, p, j)) then (1 : ℕ) else 0 := by
      calc
        1 = (if ¬clauseSat a (clause G (e, p, j)) then (1 : ℕ) else 0) := by simp [hbad]
        _ ≤ _ := Finset.single_le_sum
          (f := fun j : Fin 4 => if ¬clauseSat a (clause G (e, p, j)) then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have houter : (∑ j : Fin 4, if ¬clauseSat a (clause G (e, p, j)) then (1 : ℕ) else 0) ≤
        ∑ p : Pair, ∑ j : Fin 4, if ¬clauseSat a (clause G (e, p, j)) then (1 : ℕ) else 0 :=
      Finset.single_le_sum
        (f := fun p : Pair => ∑ j : Fin 4,
          if ¬clauseSat a (clause G (e, p, j)) then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    simp only [hs, not_false_eq_true, ite_true]
    exact hinner.trans houter

/-- Number a finite Boolean assignment, with a fixed default outside its variable range. -/
def numbered (G : ConstraintGraph V (Fin 8)) (b : Var G → Bool) (x : ℕ) : Bool :=
  if h : x < Fintype.card (Var G) then b ((Fintype.equivFin (Var G)).symm ⟨x, h⟩) else false

theorem numbered_name (G : ConstraintGraph V (Fin 8)) (b : Var G → Bool) (v : Var G) :
    numbered G b (name G v) = b v := by
  have h := (Fintype.equivFin (Var G) v).isLt
  unfold numbered
  split_ifs with hx
  · change b ((Fintype.equivFin (Var G)).symm ((Fintype.equivFin (Var G)) v)) = b v
    rw [Equiv.symm_apply_apply]
  · exact (hx h).elim

/-- The assignment that writes the bits of the labelling `σ` and sets every auxiliary to `false`. -/
def base (G : ConstraintGraph V (Fin 8)) (σ : V → Fin 8) : ℕ → Bool :=
  numbered G (fun w => w.elim (fun v => bits (σ v.1) v.2) (fun _ => false))

/-- The assignment that writes the bits of the labelling `σ` and sets the chain auxiliaries by
`chainAux`, so that every chain whose six-literal clause holds is satisfied. -/
def completed (G : ConstraintGraph V (Fin 8)) (σ : V → Fin 8) : ℕ → Bool :=
  numbered G (fun w => w.elim (fun v => bits (σ v.1) v.2)
    (fun v => chainAux (fun i => decide
      (base G σ (literals G v.1 v.2.1 i).1 = (literals G v.1 v.2.1 i).2)) v.2.2))

/-- Adding chain witnesses leaves every original vertex bit unchanged. -/
theorem completed_literal (G : ConstraintGraph V (Fin 8)) (σ : V → Fin 8)
    (e : EdgeIndex G) (p : Pair) (i : Fin 6) :
    completed G σ (literals G e p i).1 = base G σ (literals G e p i).1 := by
  fin_cases i <;> simp [literals, completed, base, numbered_name]

/-- Any symbol pair different from the actual endpoint labels satisfies its exclusion clause. -/
theorem literals_satisfied (G : ConstraintGraph V (Fin 8)) (σ : V → Fin 8)
    (e : EdgeIndex G) (p : Pair) (hp : (σ (edge G e).fst, σ (edge G e).snd) ≠ p) :
    ∃ i, base G σ (literals G e p i).1 = (literals G e p i).2 := by
  by_contra h
  push Not at h
  have hf : bits (σ (edge G e).fst) = bits p.1 := by
    funext i
    fin_cases i
    · have := h 0; simp [literals, base, numbered_name] at this; exact this
    · have := h 1; simp [literals, base, numbered_name] at this; exact this
    · have := h 2; simp [literals, base, numbered_name] at this; exact this
  have hs : bits (σ (edge G e).snd) = bits p.2 := by
    funext i
    fin_cases i
    · have := h 3; simp [literals, base, numbered_name] at this; exact this
    · have := h 4; simp [literals, base, numbered_name] at this; exact this
    · have := h 5; simp [literals, base, numbered_name] at this; exact this
  exact hp (Prod.ext (bits.injective hf) (bits.injective hs))

/-- Perfect completeness of the truth-table and clause-chain reduction. -/
theorem encode_satisfiable (G : ConstraintGraph V (Fin 8)) (hG : G.Satisfiable) :
    (encode G).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hG
  refine ⟨completed G σ, CNFB.unsatCount_eq_zero_iff.mp ?_⟩
  rw [encode_unsatCount]
  apply Finset.sum_eq_zero
  intro e he
  apply Finset.sum_eq_zero
  intro p hp
  have hclause : ∀ j, clauseSat (completed G σ) (clause G (e, p, j)) := by
    by_cases hr : p ∈ (edge G e).rel
    · intro j
      simp [clause, hr, clauseSat, Fin.exists_fin_succ]
    · have hp' : (σ (edge G e).fst, σ (edge G e).snd) ≠ p := by
        intro heq
        apply hr
        rw [← heq]
        exact hσ _ (Multiset.mem_toList.mp (List.get_mem _ _))
      have hl := literals_satisfied G σ e p hp'
      intro j
      simp only [clause, hr, ite_false]
      apply chain_accepts _ _ _ _ _ j
      · obtain ⟨i, hi⟩ := hl
        exact ⟨i, (completed_literal G σ e p i).trans hi⟩
      · intro i
        simp only [completed, auxiliary, numbered_name, Sum.elim_inr]
        congr 2
        funext k
        rw [← completed_literal G σ e p k]
        rfl
  exact Finset.sum_eq_zero fun j _ => by simp [hclause j]

/-- A factor of 256 is the only gap loss in this constant-alphabet conversion. -/
theorem encode_gap (G : ConstraintGraph V (Fin 8)) (a : ℕ → Bool) :
    G.UNSAT / 256 ≤ (encode G).unsatFrac a := by
  have hg := G.UNSAT_le (decoded G a)
  have hc : (G.unsatCount (decoded G a) : ℝ) ≤ ((encode G).unsatCount a : ℝ) := by
    exact_mod_cast unsatCount_le_encode G a
  have h := div_le_div_of_nonneg_right hg (by norm_num : (0 : ℝ) ≤ 256)
  apply h.trans
  unfold unsatFracOn CNFB.unsatFrac
  rw [encode_numClauses, Nat.cast_mul, Nat.cast_ofNat, div_div]
  rw [mul_comm (G.numEdges : ℝ) 256]
  exact div_le_div_of_nonneg_right hc (by positivity)

end Hardness.Feige.GraphToCNF
