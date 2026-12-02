import PCP.Dinur.LongCode.Prop73
import PCP.Dinur.LongCode.Folding
import PCP.Dinur.LongCode.Encoding
import PCP.Dinur.LongCode.Gadget
import PCP.Dinur.AssignmentTester
import PCP.Dinur.LongCode.ParityBranch

/-!
# The Section 7 long-code assignment tester for a fixed source alphabet

This file builds Dinur's Section 7 long-code assignment tester as a
`ConstraintGraph.ListDecoderTester` (hence an `AssignmentTester`) from the long-code toolkit.
The declarations take the Appendix-B Friedgut–Kalai–Naor (FKN) statement `FKN_FirstTwoLevels` as
a hypothesis; `PCP.Dinur.LongCode.concreteLongCodeAssignmentTester`
(`PCP.Dinur.LongCode.AssignmentTesterConcrete`) discharges it with the theorem
`fkn_FirstTwoLevels`.

The soundness factor `betaS` depends on the source alphabet `S` through `sE S`, `deltaS` and
the gadget edge count. This suffices for composition over a fixed alphabet, but it is not the
uniform constant-rejection tester of Theorem 5.1 / Lemma 1.8 that Dinur's main step uses.

## The gadget vertex type

For a source constraint graph over `(V, S)` the gadget graph has alphabet `Σ₀ = Fin 8` and
vertex type `GVar V S`:

* `X w i`: encoding bits of the source vertex `w`, shared by all edges at `w`
  (one per `i : Fin (nS S)`);
* `L e f`: per-edge long-code positions `f : LongCodeInput (sE S)`;
* `ZT e r`: per-edge `T`-branch answer variables, one per coin `r : BCoin (sE S)`;
* `ZP e p`: per-edge parity-branch answer variables, one per `(i,f)`.

The long-code word of an edge `e` is read off the `L`-positions,
`rawWord e τ' f = bitOfVal (τ' (L e f))`, and the tested word is its folding
`Aedge e τ' = foldedOf (psiE e.rel) (rawWord e τ')`. The decoded source value at vertex `w` is
`decodeVal τ' w = dec (X-bits of w)`.

## Main results

* `gadget_reject_lb`: if the decoded assignment violates `e`, at least a `betaS c` fraction of
  the edges of `gadgetGraph e` are unsatisfied (the per-edge bound of Lemma 7.2).
* `gadgetGraph_sat_lift`: if `σ` satisfies `e`, the lift `liftAssign σ` satisfies
  `gadgetGraph e`.
* `longCodeListDecoderTester`, `longCodeAssignmentTester`: the resulting testers.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators
open PCP.Dinur.ConstraintGraph

universe u v

variable {V : Type u} {S : Type v}
variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ### A `Fintype`/`DecidableEq` for `ConstraintEdge`

`ConstraintEdge V S` is `{fst snd : V, rel : Finset (S × S)}`, equivalent to
`V × V × Finset (S × S)`; all factors are Fintypes (with `DecidableEq`). -/

/-- `ConstraintEdge V S` as an `Equiv` to `V × V × Finset (S × S)`. -/
def constraintEdgeEquiv : ConstraintEdge V S ≃ V × V × Finset (S × S) where
  toFun e := (e.fst, e.snd, e.rel)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨a, b, c⟩; rfl

instance : DecidableEq (ConstraintEdge V S) :=
  constraintEdgeEquiv.decidableEq

instance : Fintype (ConstraintEdge V S) :=
  Fintype.ofEquiv _ constraintEdgeEquiv.symm

/-! ### The gadget vertex type `GVar` -/

/-- The vertex type of the §7 gadget graph for a source over `(V, S)`. -/
inductive GVar (V : Type u) (S : Type v) [Fintype S] where
  /-- Shared per-vertex encoding bits. -/
  | X : V → Fin (nS S) → GVar V S
  /-- Per-edge long-code positions. -/
  | L : ConstraintEdge V S → LongCodeInput (sE S) → GVar V S
  /-- Per-edge `T`-branch answer variables. -/
  | ZT : ConstraintEdge V S → BCoin (sE S) → GVar V S
  /-- Per-edge parity-branch answer variables. -/
  | ZP : ConstraintEdge V S → (Fin (sE S) × LongCodeInput (sE S)) → GVar V S

/-- A sum of products of finite types equivalent to `GVar V S` (`gVarEquiv`), used to obtain
the `Fintype` and `DecidableEq` instances of `GVar V S`. -/
abbrev GVarModel (V : Type u) (S : Type v) [Fintype S] :=
  (V × Fin (nS S)) ⊕
  ((ConstraintEdge V S × LongCodeInput (sE S)) ⊕
  ((ConstraintEdge V S × BCoin (sE S)) ⊕
   (ConstraintEdge V S × (Fin (sE S) × LongCodeInput (sE S)))))

/-- The equivalence `GVar V S ≃ GVarModel V S`. -/
def gVarEquiv : GVar V S ≃ GVarModel V S where
  toFun
    | .X w i => Sum.inl (w, i)
    | .L e f => Sum.inr (Sum.inl (e, f))
    | .ZT e r => Sum.inr (Sum.inr (Sum.inl (e, r)))
    | .ZP e p => Sum.inr (Sum.inr (Sum.inr (e, p)))
  invFun
    | Sum.inl (w, i) => .X w i
    | Sum.inr (Sum.inl (e, f)) => .L e f
    | Sum.inr (Sum.inr (Sum.inl (e, r))) => .ZT e r
    | Sum.inr (Sum.inr (Sum.inr (e, p))) => .ZP e p
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance : DecidableEq (GVarModel V S) :=
  let : DecidableEq (ConstraintEdge V S) := inferInstance
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _
      (@instDecidableEqProd _ _ inferInstance inferInstance)
      (@instDecidableEqSum _ _
        (@instDecidableEqProd _ _ inferInstance inferInstance)
        (@instDecidableEqProd _ _ inferInstance inferInstance)))

instance : DecidableEq (GVar V S) :=
  gVarEquiv.decidableEq

instance : Fintype (GVar V S) :=
  Fintype.ofEquiv _ gVarEquiv.symm

instance [Nonempty V] [Nonempty S] : Nonempty (GVar V S) :=
  ⟨.X (Classical.arbitrary V) ⟨0, by have := Fintype.card_pos (α := S); omega⟩⟩

/-! ### Folding fixes a satisfying dictator -/

/-- For a `ψ`-satisfying dictator (`ψ a = true`), folding-by-construction returns the
dictator unchanged: `foldedOf ψ (Acode a) = Acode a`.  (Both `rep`-branches reduce to
`f a` using `ψ a = true`.) -/
theorem foldedOf_Acode_eq {s : ℕ} {ψ : LongCodeInput s} {a : Fin s → Bool}
    (ha : ψ a = true) :
    foldedOf ψ (Acode a) = Acode a := by
  classical
  funext f
  simp only [foldedOf, Acode_apply]
  -- rep ψ f is andPsi ψ f or psiCompl ψ (andPsi ψ f), sgn matches
  unfold rep sgn
  by_cases hle : key (andPsi ψ f) ≤ key (psiCompl ψ (andPsi ψ f))
  · simp only [hle, ite_true, Bool.false_xor]
    show (andPsi ψ f) a = f a
    simp only [andPsi, ha, Bool.and_true]
  · simp only [hle, ite_false]
    show xor true (psiCompl ψ (andPsi ψ f) a) = f a
    simp only [psiCompl, andPsi, negInput, ha, Bool.and_true]
    cases f a <;> rfl

/-! ### The proof-to-word, decoder, and `X`-bit assembly -/

variable [Nonempty S]

/-- The raw long-code word read off the `L`-positions of edge `e`. -/
def rawWord (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8)) :
    LongCodeWord (sE S) := fun f => bitOfVal (τ' (GVar.L e f))

/-- The **tested word** for edge `e`: the folded version of `rawWord e τ'`. -/
noncomputable def Aedge (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8)) :
    LongCodeWord (sE S) := foldedOf (psiE e.rel) (rawWord e τ')

/-- The decoded source value at vertex `w`: `dec` of the `X`-bits. -/
noncomputable def decodeVal (τ' : Assignment (GVar V S) (Fin 8)) : Assignment V S :=
  fun w => dec (fun i => bitOfVal (τ' (GVar.X w i)))

/-- The combined `X`-bit assignment of edge `e` as a single `Fin (sE S) → Bool`:
the left half is `e.fst`'s `X`-bits, the right half is `e.snd`'s. -/
noncomputable def sigmaE (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8)) :
    Fin (sE S) → Bool :=
  fun k => Sum.elim (fun i => bitOfVal (τ' (GVar.X e.fst i)))
    (fun i => bitOfVal (τ' (GVar.X e.snd i))) (finSumFinEquiv.symm k)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- `leftBits (sigmaE e τ')` is exactly `e.fst`'s `X`-bits. -/
theorem leftBits_sigmaE (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8)) :
    leftBits (sigmaE e τ') = fun i => bitOfVal (τ' (GVar.X e.fst i)) := by
  funext i
  simp only [leftBits, sigmaE]
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- `rightBits (sigmaE e τ')` is exactly `e.snd`'s `X`-bits. -/
theorem rightBits_sigmaE (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8)) :
    rightBits (sigmaE e τ') = fun i => bitOfVal (τ' (GVar.X e.snd i)) := by
  funext i
  simp only [rightBits, sigmaE]
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- `dec (leftBits (sigmaE e τ')) = decodeVal τ' e.fst`. -/
theorem dec_leftBits_sigmaE (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    dec (leftBits (sigmaE e τ')) = decodeVal τ' e.fst := by
  rw [leftBits_sigmaE]; rfl

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- `dec (rightBits (sigmaE e τ')) = decodeVal τ' e.snd`. -/
theorem dec_rightBits_sigmaE (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    dec (rightBits (sigmaE e τ')) = decodeVal τ' e.snd := by
  rw [rightBits_sigmaE]; rfl

/-! ### The folded read at a location

For a queried location `g`, the tested word reads `Aedge e τ' g`.  By the
defining equation of `foldedOf`,
`Aedge e τ' g = xor (sgn (psiE e.rel) g) (bitOfVal (τ' (GVar.L e (rep (psiE e.rel) g))))`,
so a gadget edge enforcing `triple z j = xor (sgn (psiE e.rel) g) (bitOfVal yval)`
on a valid `yval = τ' (GVar.L e (rep (psiE e.rel) g))` exactly enforces
`triple z j = Aedge e τ' g`. -/

/-- The vertex storing the canonical representative of location `g` for edge `e`. -/
noncomputable def locVar (e : ConstraintEdge V S) (g : LongCodeInput (sE S)) : GVar V S :=
  GVar.L e (rep (psiE e.rel) g)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The defining unfolding of `Aedge` at a location `g`. -/
theorem Aedge_apply (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8))
    (g : LongCodeInput (sE S)) :
    Aedge e τ' g = xor (sgn (psiE e.rel) g) (bitOfVal (τ' (locVar e g))) := by
  simp only [Aedge, foldedOf, rawWord, locVar]

/-- The shared `X`-vertex of edge `e`'s circuit coordinate `i : Fin (sE S)`:
the left half maps to `e.fst`'s `X`-vars, the right half to `e.snd`'s. -/
noncomputable def xVar (e : ConstraintEdge V S) (i : Fin (sE S)) : GVar V S :=
  Sum.elim (fun k => GVar.X e.fst k) (fun k => GVar.X e.snd k) (finSumFinEquiv.symm i)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The `X`-vertex read recovers `sigmaE`: `bitOfVal (τ' (xVar e i)) = sigmaE e τ' i`. -/
theorem bitOfVal_xVar (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8))
    (i : Fin (sE S)) :
    bitOfVal (τ' (xVar e i)) = sigmaE e τ' i := by
  simp only [xVar, sigmaE]
  rcases h : finSumFinEquiv.symm i with k | k <;> simp

/-! ### The `T`-branch gadget edges -/

/-- The `T`-branch gadget edge for coin `r` and queried index `j`: connects the
answer variable `ZT e r` to the canonical-representative L-vertex of the `j`-th
queried location.  The constraint checks predicate-satisfaction of the answer,
validity of the L-value, and `j`-th folded consistency. -/
noncomputable def tEdge (e : ConstraintEdge V S) (r : BCoin (sE S)) (j : Fin 3) :
    ConstraintEdge (GVar V S) (Fin 8) where
  fst := GVar.ZT e r
  snd := locVar e (bLoc r j)
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    bPred r (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    isBit p.2 = true ∧
    triple p.1 j = xor (sgn (psiE e.rel) (bLoc r j)) (bitOfVal p.2))

/-! ### The parity-branch gadget edges -/

/-- The parity-branch 3-bit predicate: `c = a ⊕ b` (the parity-consistency check
`σ_i = A(f) ⊕ A(f+e_i)`). -/
def parityPred (a b c : Bool) : Bool := decide (c = xor a b)

/-- The parity-branch gadget edge for `(i, f)` and queried index `j`.

* `j = 0` queries `A(f)`   via the folded L-vertex of `f`;
* `j = 1` queries `A(f+e_i)` via the folded L-vertex of `addBasis i f`;
* `j = 2` queries `σ(x_i)` via the shared X-vertex `xVar e i` (a direct bit read).

The answer variable `ZP e (i,f)` stores the claimed triple `z`; the constraint
checks `parityPred (z 0) (z 1) (z 2)` and the `j`-th consistency. -/
noncomputable def pEdge (e : ConstraintEdge V S) (i : Fin (sE S))
    (f : LongCodeInput (sE S)) (j : Fin 3) :
    ConstraintEdge (GVar V S) (Fin 8) where
  fst := GVar.ZP e (i, f)
  snd :=
    if j = 0 then locVar e f
    else if j = 1 then locVar e (addBasis i f)
    else xVar e i
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    parityPred (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    (if j = 0 then
        isBit p.2 = true ∧ triple p.1 j = xor (sgn (psiE e.rel) f) (bitOfVal p.2)
      else if j = 1 then
        isBit p.2 = true ∧
          triple p.1 j = xor (sgn (psiE e.rel) (addBasis i f)) (bitOfVal p.2)
      else
        triple p.1 j = bitOfVal p.2))

/-! ### The gadget graph and its edge count -/

/-- The `T`-branch edge multiset: one edge per `(r, j) ∈ BCoin × Fin 3`. -/
noncomputable def tEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (GVar V S) (Fin 8)) :=
  (Finset.univ : Finset (BCoin (sE S) × Fin 3)).val.map (fun rj => tEdge e rj.1 rj.2)

/-- The parity-branch edge multiset: one edge per
`((i,f), j) ∈ (Fin (sE S) × LongCodeInput (sE S)) × Fin 3`. -/
noncomputable def pEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (GVar V S) (Fin 8)) :=
  (Finset.univ : Finset ((Fin (sE S) × LongCodeInput (sE S)) × Fin 3)).val.map
    (fun pj => pEdge e pj.1.1 pj.1.2 pj.2)

/-- The **satisfiability-witness edge**: a self-loop at `X e.fst ⟨0,_⟩` whose relation is all
of `Fin 8 × Fin 8` when `e.rel` is nonempty (hence always satisfied) and empty when
`e.rel = ∅` (hence never satisfied).

It makes the gadget reject on an unsatisfiable local constraint (`e.rel = ∅`), where the
long-code branches give no soundness. It does not affect completeness: completeness concerns
only assignments `σ` satisfying `e`, which requires `e.rel` to be nonempty. -/
noncomputable def wEdge (e : ConstraintEdge V S) :
    ConstraintEdge (GVar V S) (Fin 8) where
  fst := GVar.X e.fst ⟨0, by have := Fintype.card_pos (α := S); unfold nS; omega⟩
  snd := GVar.X e.fst ⟨0, by have := Fintype.card_pos (α := S); unfold nS; omega⟩
  rel := if e.rel.Nonempty then Finset.univ else ∅

/-- **The §7 gadget graph** for source edge `e`: `T`-branch edges, parity-branch
edges, and the single satisfiability-witness edge. -/
noncomputable def gadgetGraph (e : ConstraintEdge V S) :
    ConstraintGraph (GVar V S) (Fin 8) where
  edges := tEdges e + pEdges e + {wEdge e}

/-- The uniform gadget edge count:
`3·|BCoin| + 3·(|Fin (sE S)|·|LongCodeInput (sE S)|) + 1` (the `+1` is the witness edge). -/
def gadgetEdgesCount : ℕ :=
  3 * Fintype.card (BCoin (sE S)) +
    3 * (Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))) + 1

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- `tEdges` has exactly `3·|BCoin|` edges. -/
theorem tEdges_card (e : ConstraintEdge V S) :
    Multiset.card (tEdges e) = 3 * Fintype.card (BCoin (sE S)) := by
  rw [tEdges, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
  ring

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- `pEdges` has exactly `3·(|Fin (sE S)|·|LongCodeInput (sE S)|)` edges. -/
theorem pEdges_card (e : ConstraintEdge V S) :
    Multiset.card (pEdges e) =
      3 * (Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))) := by
  rw [pEdges, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod,
    show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
  ring

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- **Edge count.** Every gadget graph has exactly `gadgetEdgesCount` edges. -/
theorem gadgetGraph_numEdges (e : ConstraintEdge V S) :
    (gadgetGraph e).numEdges = gadgetEdgesCount (S := S) := by
  unfold ConstraintGraph.numEdges gadgetGraph gadgetEdgesCount
  rw [Multiset.card_add, Multiset.card_add, tEdges_card, pEdges_card,
    Multiset.card_singleton]

omit [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The gadget edge count is positive. -/
theorem gadgetEdgesCount_pos : 0 < gadgetEdgesCount (S := S) := by
  unfold gadgetEdgesCount
  have hb : 0 < Fintype.card (BCoin (sE S)) := Fintype.card_pos
  omega

/-! ### `T`-branch count bound -/

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- If a `T`-branch edge `tEdge e r j` is satisfied by `τ'`, then the gadget check
`gadgetCheck (bPred r) z v j` holds, with `z = triple (τ' (ZT e r))` the answer
triple and `v k = Aedge e τ' (bLoc r k)` the true (folded) queried values. -/
theorem tEdge_sat_imp_gadgetCheck (e : ConstraintEdge V S) (r : BCoin (sE S))
    (j : Fin 3) (τ' : Assignment (GVar V S) (Fin 8))
    (hsat : SatisfiesEdge τ' (tEdge e r j)) :
    gadgetCheck (bPred r) (triple (τ' (GVar.ZT e r)))
      (fun k => Aedge e τ' (bLoc r k)) j := by
  simp only [SatisfiesEdge, tEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hsat
  obtain ⟨hpred, _hvalid, hcons⟩ := hsat
  refine ⟨hpred, ?_⟩
  show triple (τ' (GVar.ZT e r)) j = Aedge e τ' (bLoc r j)
  rw [Aedge_apply, locVar]
  exact hcons

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- Contrapositive: a violated gadget check forces the corresponding `T`-edge to be
unsatisfied. -/
theorem tEdge_unsat_of_gadgetCheck_violated (e : ConstraintEdge V S)
    (r : BCoin (sE S)) (j : Fin 3) (τ' : Assignment (GVar V S) (Fin 8))
    (hviol : ¬ gadgetCheck (bPred r) (triple (τ' (GVar.ZT e r)))
      (fun k => Aedge e τ' (bLoc r k)) j) :
    ¬ SatisfiesEdge τ' (tEdge e r j) :=
  fun hsat => hviol (tEdge_sat_imp_gadgetCheck e r j τ' hsat)

/-- For a coin `r` on which the Appendix-B test rejects `Aedge e τ'`, a query index at which
the gadget check of the answer `ZT e r` fails; `0` for an accepting coin. -/
noncomputable def tViolIndex (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (r : BCoin (sE S)) : Fin 3 := by
  classical
  by_cases h : (ConcreteAppendixBTest (sE S)).acceptsOn (Aedge e τ') r = false
  · exact (exists_violated_of_reject (bPred r)
      (fun k => Aedge e τ' (bLoc r k)) (triple (τ' (GVar.ZT e r)))
      (by
        have := h
        simpa [LongCodeTest.acceptsOn, ConcreteAppendixBTest_loc,
          ConcreteAppendixBTest_pred] using this)).choose
  · exact 0

/-- The `T`-edge `tEdge e r (tViolIndex e τ' r)` charged to coin `r`. -/
noncomputable def tChosenEdge (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (r : BCoin (sE S)) :
    ConstraintEdge (GVar V S) (Fin 8) :=
  tEdge e r (tViolIndex e τ' r)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The chosen `T`-edge map is injective in `r` (recoverable from `.fst = ZT e r`). -/
theorem tChosenEdge_injective (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    Function.Injective (tChosenEdge e τ') := by
  intro r₁ r₂ h
  have : (tChosenEdge e τ' r₁).fst = (tChosenEdge e τ' r₂).fst := by rw [h]
  simpa [tChosenEdge, tEdge] using this

/-- The coins on which the Appendix-B test rejects the folded word `Aedge e τ'`. -/
noncomputable def tRejectFinset (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) : Finset (BCoin (sE S)) := by
  classical
  exact Finset.univ.filter
    (fun r => (ConcreteAppendixBTest (sE S)).acceptsOn (Aedge e τ') r = false)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- For a rejecting coin, the chosen `T`-edge is unsatisfied. -/
theorem tChosenEdge_unsat (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) {r : BCoin (sE S)}
    (hr : r ∈ tRejectFinset e τ') :
    ¬ SatisfiesEdge τ' (tChosenEdge e τ' r) := by
  classical
  have hrej : (ConcreteAppendixBTest (sE S)).acceptsOn (Aedge e τ') r = false := by
    simpa [tRejectFinset, Finset.mem_filter] using hr
  have hviol : ¬ gadgetCheck (bPred r) (triple (τ' (GVar.ZT e r)))
      (fun k => Aedge e τ' (bLoc r k)) (tViolIndex e τ' r) := by
    unfold tViolIndex
    rw [dite_eq_left hrej]
    exact (exists_violated_of_reject (bPred r)
      (fun k => Aedge e τ' (bLoc r k)) (triple (τ' (GVar.ZT e r)))
      (by
        simpa [LongCodeTest.acceptsOn, ConcreteAppendixBTest_loc,
          ConcreteAppendixBTest_pred] using hrej)).choose_spec
  exact tEdge_unsat_of_gadgetCheck_violated e r (tViolIndex e τ' r) τ' hviol

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The chosen `T`-edge of any coin lies in the `T`-edge multiset. -/
theorem tChosenEdge_mem (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (r : BCoin (sE S)) :
    tChosenEdge e τ' r ∈ tEdges e := by
  rw [tEdges, Multiset.mem_map]
  exact ⟨(r, tViolIndex e τ' r), Finset.mem_univ _, rfl⟩

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- **`T`-branch count bound.**  The number of `T`-edges unsatisfied by `τ'` is at
least the number of coins on which the Appendix-B test rejects the folded word
`Aedge e τ'`. -/
theorem tEdges_unsat_ge (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    (ConcreteAppendixBTest (sE S)).rejectCount (Aedge e τ') ≤
      Multiset.card ((tEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  classical
  set img : Multiset (ConstraintEdge (GVar V S) (Fin 8)) :=
    (tRejectFinset e τ').val.map (tChosenEdge e τ') with himg
  have hnodup : img.Nodup := by
    rw [himg]; exact (tRejectFinset e τ').nodup.map (tChosenEdge_injective e τ')
  have hmem : ∀ f ∈ img, f ∈ (tEdges e).filter (fun f => ¬ SatisfiesEdge τ' f) := by
    intro f hf
    rw [himg, Multiset.mem_map] at hf
    obtain ⟨r, hrmem, hre⟩ := hf
    have hrmem' : r ∈ tRejectFinset e τ' := Finset.mem_val.mp hrmem
    subst hre
    rw [Multiset.mem_filter]
    exact ⟨tChosenEdge_mem e τ' r, tChosenEdge_unsat e τ' hrmem'⟩
  have hle : img ≤ (tEdges e).filter (fun f => ¬ SatisfiesEdge τ' f) :=
    Multiset.le_iff_count.mpr (fun f => by
      by_cases hf : f ∈ img
      · rw [Multiset.count_eq_one_of_mem hnodup hf]
        exact Multiset.count_pos.mpr (hmem f hf)
      · rw [Multiset.count_eq_zero.mpr hf]; exact Nat.zero_le _)
  have hcard := Multiset.card_le_card hle
  have himgcard : Multiset.card img =
      (ConcreteAppendixBTest (sE S)).rejectCount (Aedge e τ') := by
    rw [himg, Multiset.card_map, ← Finset.card_def]
    exact congrArg Finset.card
      (Finset.filter_congr_decidable Finset.univ
        (fun r => (ConcreteAppendixBTest (sE S)).acceptsOn (Aedge e τ') r = false) _)
  rw [← himgcard]; exact hcard

/-! ### Parity-branch count bound -/

/-- The three queried values of the parity check for `(i, f)`: `A(f)`, `A(f+e_i)`,
and `σ(x_i) = sigmaE e τ' i`. -/
noncomputable def vParity (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (i : Fin (sE S))
    (f : LongCodeInput (sE S)) (k : Fin 3) : Bool :=
  if k = 0 then Aedge e τ' f
  else if k = 1 then Aedge e τ' (addBasis i f)
  else sigmaE e τ' i

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The parity predicate on `vParity` equals the parity-consistency check on
`(sigmaE e τ', Aedge e τ')`. -/
theorem parityPred_vParity (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (i : Fin (sE S))
    (f : LongCodeInput (sE S)) :
    parityPred (vParity e τ' i f 0) (vParity e τ' i f 1) (vParity e τ' i f 2)
      = parityCheck (sigmaE e τ') (Aedge e τ') i f := by
  have e0 : vParity e τ' i f 0 = Aedge e τ' f := by simp [vParity]
  have e1 : vParity e τ' i f 1 = Aedge e τ' (addBasis i f) := by simp [vParity]
  have e2 : vParity e τ' i f 2 = sigmaE e τ' i := by
    simp only [vParity]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [e0, e1, e2, parityPred, parityCheck]

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- If a parity-branch edge `pEdge e i f j` is satisfied by `τ'`, then the gadget
check `gadgetCheck parityPred z (vParity …) j` holds. -/
theorem pEdge_sat_imp_gadgetCheck (e : ConstraintEdge V S) (i : Fin (sE S))
    (f : LongCodeInput (sE S)) (j : Fin 3) (τ' : Assignment (GVar V S) (Fin 8))
    (hsat : SatisfiesEdge τ' (pEdge e i f j)) :
    gadgetCheck parityPred (triple (τ' (GVar.ZP e (i, f))))
      (vParity e τ' i f) j := by
  refine ⟨?_, ?_⟩
  · -- predicate
    have := hsat
    simp only [SatisfiesEdge, pEdge, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  show triple (τ' (GVar.ZP e (i, f))) j = vParity e τ' i f j
  by_cases h0 : j = 0
  · subst h0
    have hc : triple (τ' (GVar.ZP e (i, f))) 0 =
        xor (sgn (psiE e.rel) f) (bitOfVal (τ' (locVar e f))) := by
      simp only [SatisfiesEdge, pEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hsat
      exact hsat.2.2
    rw [hc, vParity, ite_eq_left rfl, Aedge_apply]
  · by_cases h1 : j = 1
    · subst h1
      have hc : triple (τ' (GVar.ZP e (i, f))) 1 =
          xor (sgn (psiE e.rel) (addBasis i f)) (bitOfVal (τ' (locVar e (addBasis i f)))) := by
        simp only [SatisfiesEdge, pEdge, Finset.mem_filter, Finset.mem_univ, true_and,
          ite_eq_right (by decide : (1 : Fin 3) ≠ 0)] at hsat
        exact hsat.2.2
      rw [hc, vParity, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl, Aedge_apply]
    · -- j = 2
      have h2 : j = 2 := by omega
      subst h2
      have hc : triple (τ' (GVar.ZP e (i, f))) 2 = bitOfVal (τ' (xVar e i)) := by
        simp only [SatisfiesEdge, pEdge, Finset.mem_filter, Finset.mem_univ, true_and,
          ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)] at hsat
        exact hsat.2
      rw [hc, vParity, ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
        ite_eq_right (by decide : (2 : Fin 3) ≠ 1), bitOfVal_xVar]

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- Contrapositive for the parity branch: a violated gadget check forces the
corresponding parity edge to be unsatisfied. -/
theorem pEdge_unsat_of_gadgetCheck_violated (e : ConstraintEdge V S) (i : Fin (sE S))
    (f : LongCodeInput (sE S)) (j : Fin 3) (τ' : Assignment (GVar V S) (Fin 8))
    (hviol : ¬ gadgetCheck parityPred (triple (τ' (GVar.ZP e (i, f))))
      (vParity e τ' i f) j) :
    ¬ SatisfiesEdge τ' (pEdge e i f j) :=
  fun hsat => hviol (pEdge_sat_imp_gadgetCheck e i f j τ' hsat)

/-- For a parity check `p = (i, f)` that fails on `(sigmaE e τ', Aedge e τ')`, a query index at
which the gadget check of the answer `ZP e p` fails; `0` otherwise. -/
noncomputable def pViolIndex (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (p : Fin (sE S) × LongCodeInput (sE S)) :
    Fin 3 := by
  classical
  by_cases h : parityCheck (sigmaE e τ') (Aedge e τ') p.1 p.2 = false
  · exact (exists_violated_of_reject parityPred
      (vParity e τ' p.1 p.2) (triple (τ' (GVar.ZP e (p.1, p.2))))
      (by rw [parityPred_vParity]; exact h)).choose
  · exact 0

/-- The parity edge `pEdge e i f (pViolIndex e τ' (i, f))` charged to the check `(i, f)`. -/
noncomputable def pChosenEdge (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (p : Fin (sE S) × LongCodeInput (sE S)) :
    ConstraintEdge (GVar V S) (Fin 8) :=
  pEdge e p.1 p.2 (pViolIndex e τ' p)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The chosen parity edge map is injective in `(i,f)` (recoverable from
`.fst = ZP e (i,f)`). -/
theorem pChosenEdge_injective (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    Function.Injective (pChosenEdge e τ') := by
  intro p₁ p₂ h
  have hfst : (pChosenEdge e τ' p₁).fst = (pChosenEdge e τ' p₂).fst := by rw [h]
  simp only [pChosenEdge, pEdge, GVar.ZP.injEq, Prod.mk.injEq, true_and] at hfst
  exact Prod.ext hfst.1 hfst.2

/-- The parity checks `(i, f)` that fail on `(sigmaE e τ', Aedge e τ')`. -/
noncomputable def pFailFinset (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    Finset (Fin (sE S) × LongCodeInput (sE S)) := by
  classical
  exact Finset.univ.filter
    (fun p => parityCheck (sigmaE e τ') (Aedge e τ') p.1 p.2 = false)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- For a failing pair, the chosen parity edge is unsatisfied. -/
theorem pChosenEdge_unsat (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8))
    {p : Fin (sE S) × LongCodeInput (sE S)} (hp : p ∈ pFailFinset e τ') :
    ¬ SatisfiesEdge τ' (pChosenEdge e τ' p) := by
  classical
  have hfail : parityCheck (sigmaE e τ') (Aedge e τ') p.1 p.2 = false := by
    simpa [pFailFinset, Finset.mem_filter] using hp
  have hviol : ¬ gadgetCheck parityPred (triple (τ' (GVar.ZP e (p.1, p.2))))
      (vParity e τ' p.1 p.2) (pViolIndex e τ' p) := by
    unfold pViolIndex
    rw [dite_eq_left hfail]
    exact (exists_violated_of_reject parityPred
      (vParity e τ' p.1 p.2) (triple (τ' (GVar.ZP e (p.1, p.2))))
      (by rw [parityPred_vParity]; exact hfail)).choose_spec
  exact pEdge_unsat_of_gadgetCheck_violated e p.1 p.2 (pViolIndex e τ' p) τ' hviol

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The chosen parity edge lies in the parity edge multiset. -/
theorem pChosenEdge_mem (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (p : Fin (sE S) × LongCodeInput (sE S)) :
    pChosenEdge e τ' p ∈ pEdges e := by
  rw [pEdges, Multiset.mem_map]
  exact ⟨(p, pViolIndex e τ' p), Finset.mem_univ _, rfl⟩

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- **Parity-branch count bound.**  The number of parity edges unsatisfied by `τ'`
is at least the number of failing parity pairs of `(sigmaE e τ', Aedge e τ')`. -/
theorem pEdges_unsat_ge (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    (Finset.univ.filter (fun p : Fin (sE S) × LongCodeInput (sE S) =>
        parityCheck (sigmaE e τ') (Aedge e τ') p.1 p.2 = false)).card ≤
      Multiset.card ((pEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  classical
  set img : Multiset (ConstraintEdge (GVar V S) (Fin 8)) :=
    (pFailFinset e τ').val.map (pChosenEdge e τ') with himg
  have hnodup : img.Nodup := by
    rw [himg]; exact (pFailFinset e τ').nodup.map (pChosenEdge_injective e τ')
  have hmem : ∀ f ∈ img, f ∈ (pEdges e).filter (fun f => ¬ SatisfiesEdge τ' f) := by
    intro f hf
    rw [himg, Multiset.mem_map] at hf
    obtain ⟨p, hpmem, hpe⟩ := hf
    have hpmem' : p ∈ pFailFinset e τ' := Finset.mem_val.mp hpmem
    subst hpe
    rw [Multiset.mem_filter]
    exact ⟨pChosenEdge_mem e τ' p, pChosenEdge_unsat e τ' hpmem'⟩
  have hle : img ≤ (pEdges e).filter (fun f => ¬ SatisfiesEdge τ' f) :=
    Multiset.le_iff_count.mpr (fun f => by
      by_cases hf : f ∈ img
      · rw [Multiset.count_eq_one_of_mem hnodup hf]
        exact Multiset.count_pos.mpr (hmem f hf)
      · rw [Multiset.count_eq_zero.mpr hf]; exact Nat.zero_le _)
  have hcard := Multiset.card_le_card hle
  have himgcard : Multiset.card img =
      (Finset.univ.filter (fun p : Fin (sE S) × LongCodeInput (sE S) =>
        parityCheck (sigmaE e τ') (Aedge e τ') p.1 p.2 = false)).card := by
    rw [himg, Multiset.card_map, ← Finset.card_def]
    rfl
  rw [← himgcard]; exact hcard

/-! ### Combining the two bounds: `unsatCount` of the gadget graph -/

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The gadget graph's unsat-count splits as the `T`-edge unsat-count plus the
parity-edge unsat-count plus the witness-edge unsat-count. -/
theorem gadgetGraph_unsatCount_split (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    (gadgetGraph e).unsatCount τ' =
      Multiset.card ((tEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) +
      Multiset.card ((pEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) +
      Multiset.card (({wEdge e} : Multiset _).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges gadgetGraph
  rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_add, Multiset.card_add]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The witness edge is satisfiable exactly when `e.rel` is nonempty. -/
theorem wEdge_sat_iff (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    SatisfiesEdge τ' (wEdge e) ↔ e.rel.Nonempty := by
  unfold SatisfiesEdge wEdge
  by_cases h : e.rel.Nonempty <;> simp [h]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- When `e.rel = ∅`, the witness edge is unsatisfied, so the gadget unsat-count is
at least `1`. -/
theorem one_le_gadgetGraph_unsatCount_of_rel_empty (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (hempty : e.rel = ∅) :
    1 ≤ (gadgetGraph e).unsatCount τ' := by
  rw [gadgetGraph_unsatCount_split]
  have hwfail : ¬ SatisfiesEdge τ' (wEdge e) := by
    rw [wEdge_sat_iff]; rw [hempty]; simp
  have : ({wEdge e} : Multiset _).filter (fun f => ¬ SatisfiesEdge τ' f) = {wEdge e} := by
    rw [Multiset.filter_eq_self]
    intro a ha
    rw [Multiset.mem_singleton] at ha; subst ha; exact hwfail
  rw [this, Multiset.card_singleton]
  omega

/-! ### The `σ`-far lemma: a decode failure forces distance `≥ 1/sE` from every dictator -/

omit [DecidableEq S] in
/-- `0 < sE S` whenever `S` is nonempty. -/
theorem sE_pos : 0 < sE S := by
  have := Fintype.card_pos (α := S)
  unfold sE nS; omega

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- If the decoded assignment fails the source edge `e`, then `sigmaE e τ'` is not a
`psiE e.rel`-satisfying assignment. -/
theorem psiE_sigmaE_false_of_decode_fail (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8))
    (hfail : ¬ SatisfiesEdge (decodeVal τ') e) :
    psiE e.rel (sigmaE e τ') = false := by
  apply psiE_eq_false_of_dec_not_mem
  rw [dec_leftBits_sigmaE, dec_rightBits_sigmaE]
  exact hfail

omit [DecidableEq V] in
/-- Two bit-vectors that differ somewhere are `≥ 1/s`-far in `rdistBits`. -/
theorem rdistBits_ge_of_ne {n : ℕ} (hn : 0 < n) (σ a : Fin n → Bool) (h : σ ≠ a) :
    (1 : ℝ) / n ≤ rdistBits σ a := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hmem : i ∈ Finset.univ.filter (fun i : Fin n => σ i ≠ a i) := by
    simp [hi]
  have hcard : 1 ≤ (Finset.univ.filter (fun i : Fin n => σ i ≠ a i)).card :=
    Finset.card_pos.mpr ⟨i, hmem⟩
  unfold rdistBits
  rw [Fintype.card_fin]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin n => σ i ≠ a i)).card : ℝ) := by
    exact_mod_cast hcard
  gcongr

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- **The `σ`-far lemma.**  If the decoded assignment fails the source edge `e`, then
`σ := sigmaE e τ'` is `(1/sE)`-far (in `rdistBits`) from every `psiE e.rel`-satisfying
assignment. -/
theorem sigmaE_far_of_decode_fail (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8))
    (hfail : ¬ SatisfiesEdge (decodeVal τ') e) :
    ∀ a : Fin (sE S) → Bool, psiE e.rel a = true →
      (1 : ℝ) / (Fintype.card (Fin (sE S))) ≤ rdistBits (sigmaE e τ') a := by
  intro a ha
  have hσ : psiE e.rel (sigmaE e τ') = false :=
    psiE_sigmaE_false_of_decode_fail e τ' hfail
  have hne : sigmaE e τ' ≠ a := by
    intro h; rw [h, ha] at hσ; exact absurd hσ (by decide)
  rw [Fintype.card_fin]
  exact rdistBits_ge_of_ne sE_pos _ _ hne

/-! ### The combined count → `modifiedRejectProb` lower bound -/

/-- A `min`-weighted convex bound: `min a b · (x + y) ≤ a·x + b·y` for `x,y ≥ 0`. -/
theorem min_mul_add_le (a b x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min a b * (x + y) ≤ a * x + b * y := by
  have h1 : min a b ≤ a := min_le_left a b
  have h2 : min a b ≤ b := min_le_right a b
  nlinarith [mul_le_mul_of_nonneg_right h1 hx, mul_le_mul_of_nonneg_right h2 hy]

omit [Fintype V] [DecidableEq V] in
/-- The gadget unsat-count is bounded below by
`2 · min(|BCoin|, |Fin sE|·|L|) · modifiedRejectProb` evaluated at `(sigmaE, Aedge)`. -/
theorem gadgetGraph_unsatCount_ge_modified (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    2 * min (Fintype.card (BCoin (sE S)) : ℝ)
        ((Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S)) : ℝ)) *
      modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ')
      ≤ ((gadgetGraph e).unsatCount τ' : ℝ) := by
  classical
  set D1 : ℝ := (Fintype.card (BCoin (sE S)) : ℝ) with hD1
  set D2 : ℝ := (Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S)) : ℝ) with hD2
  -- T-branch
  have hTbridge := tEdges_unsat_ge e τ'
  -- parity-branch
  have hPbridge := pEdges_unsat_ge e τ'
  -- rejectProb · D1 = rejectCount ≤ uT
  set uT : ℝ := (Multiset.card ((tEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) : ℝ) with huT
  set uP : ℝ := (Multiset.card ((pEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) : ℝ) with huP
  have hcardR : Fintype.card (ConcreteAppendixBTest (sE S)).R
      = Fintype.card (BCoin (sE S)) := rfl
  have hRP : (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') * D1 ≤ uT := by
    rw [LongCodeTest.rejectProb, hD1]
    rw [show (Fintype.card (ConcreteAppendixBTest (sE S)).R : ℝ)
        = (Fintype.card (BCoin (sE S)) : ℝ) from by rw [hcardR]]
    rcases Nat.eq_zero_or_pos (Fintype.card (BCoin (sE S))) with h0 | hpos
    · simp [h0]; positivity
    · rw [div_mul_cancel₀]
      · rw [huT]; exact_mod_cast hTbridge
      · have : (0:ℝ) < (Fintype.card (BCoin (sE S)) : ℕ) := by exact_mod_cast hpos
        positivity
  -- parityReject · D2 = parityCount ≤ uP
  have hPR : parityReject (sigmaE e τ') (Aedge e τ') * D2 ≤ uP := by
    rw [parityReject, hD2]
    rcases Nat.eq_zero_or_pos
        (Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))) with h0 | hpos
    · exfalso
      have := Fintype.card_pos (α := LongCodeInput (sE S))
      have := Fintype.card_pos (α := Fin (sE S))
      simp only [Fintype.card_fin] at *
      have : 0 < sE S := sE_pos
      nlinarith [Fintype.card_pos (α := LongCodeInput (sE S))]
    · rw [div_mul_cancel₀]
      · rw [huP]; exact_mod_cast hPbridge
      · have : (0:ℝ) < (Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S)) : ℕ) := by
          exact_mod_cast hpos
        push_cast at this ⊢; positivity
  -- unsatCount ≥ uT + uP
  have hsplit := gadgetGraph_unsatCount_split e τ'
  have hge : uT + uP ≤ ((gadgetGraph e).unsatCount τ' : ℝ) := by
    rw [hsplit]; push_cast; linarith [Nat.zero_le (Multiset.card
      (({wEdge e} : Multiset _).filter (fun f => ¬ SatisfiesEdge τ' f)))]
  -- combine with min-weighted convexity
  have hrpnn : 0 ≤ (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') :=
    LongCodeTest.rejectProb_nonneg _ _
  have hprnn : 0 ≤ parityReject (sigmaE e τ') (Aedge e τ') := parityReject_nonneg _ _
  have hmin := min_mul_add_le D1 D2
    ((ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ'))
    (parityReject (sigmaE e τ') (Aedge e τ')) hrpnn hprnn
  -- modifiedRejectProb = (1/2)(rejectProb + parityReject)
  have hmod : modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ')
      = (1/2) * ((ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ')
        + parityReject (sigmaE e τ') (Aedge e τ')) := by
    rw [modifiedRejectProb]; ring
  rw [hmod]
  -- 2 · min · (1/2)(rp+pr) = min·(rp+pr) ≤ rp·D1 + pr·D2 ≤ uT+uP ≤ unsatCount
  have : 2 * min D1 D2 * ((1/2) *
      ((ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ')
        + parityReject (sigmaE e τ') (Aedge e τ')))
      = min D1 D2 * ((ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ')
        + parityReject (sigmaE e τ') (Aedge e τ')) := by ring
  rw [this]
  calc min D1 D2 * ((ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ')
        + parityReject (sigmaE e τ') (Aedge e τ'))
      ≤ D1 * (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ')
        + D2 * parityReject (sigmaE e τ') (Aedge e τ') := hmin
    _ ≤ uT + uP := by
          rw [mul_comm D1, mul_comm D2]; linarith [hRP, hPR]
    _ ≤ ((gadgetGraph e).unsatCount τ' : ℝ) := hge

/-! ### The per-edge rejection bound -/

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- For a *satisfiable* local constraint (`e.rel.Nonempty`), the tested word
`Aedge e τ'` is folded over `psiE e.rel`. -/
theorem Aedge_folded (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8))
    (hne : e.rel.Nonempty) : Folded (psiE e.rel) (Aedge e τ') := by
  have hsat : ∃ x, psiE e.rel x = true := (psiE_sat_iff e.rel).mpr hne
  exact foldedOf_folded hsat (rawWord e τ')

/-- `δ = 1/|Fin (sE S)| = 1/(2|S|)`, the lower bound on the distance of a decoding failure
from every satisfying assignment of `psiE e.rel` (`sigmaE_far_of_decode_fail`). -/
noncomputable def deltaS : ℝ := 1 / (Fintype.card (Fin (sE S)) : ℝ)

omit [DecidableEq V] [DecidableEq S] in
theorem deltaS_pos : 0 < deltaS (S := S) := by
  unfold deltaS
  rw [Fintype.card_fin]
  have := sE_pos (S := S)
  positivity

omit [DecidableEq V] [DecidableEq S] in
theorem deltaS_le_one : deltaS (S := S) ≤ 1 := by
  unfold deltaS
  rw [Fintype.card_fin]
  have := sE_pos (S := S)
  rw [div_le_one (by exact_mod_cast this)]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)

/-- The minimum of the two branch denominators, as a positive real. -/
noncomputable def minDen : ℝ :=
  min (Fintype.card (BCoin (sE S)) : ℝ)
    ((Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S)) : ℝ))

omit [DecidableEq V] [DecidableEq S] in
theorem minDen_pos : 0 < minDen (S := S) := by
  unfold minDen
  have h1 : (0:ℝ) < (Fintype.card (BCoin (sE S)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2 : (0:ℝ) < (Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S)) : ℝ) := by
    have a1 : 0 < Fintype.card (Fin (sE S)) := Fintype.card_pos
    have a2 : 0 < Fintype.card (LongCodeInput (sE S)) := Fintype.card_pos
    have : 0 < Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S)) :=
      Nat.mul_pos a1 a2
    exact_mod_cast this
  exact lt_min h1 h2

/-- The soundness factor `β` of the tester (depends only on `|S|` and the Appendix-B constant
`c`): `β = min(1, 2·minDen·min(c/8, δ/4)) / gadgetEdgesCount`.  The outer `min(1, ·)` keeps
`β·gadgetEdgesCount ≤ 1`, which covers the case `e.rel = ∅`, where only the witness edge is
known to be unsatisfied. -/
noncomputable def betaS (c : ℝ) : ℝ :=
  min 1 (2 * minDen (S := S) * min (c / 8) (deltaS (S := S) / 4)) /
    (gadgetEdgesCount (S := S) : ℝ)

omit [DecidableEq V] [DecidableEq S] in
theorem betaS_pos {c : ℝ} (hc : 0 < c) : 0 < betaS (S := S) c := by
  unfold betaS
  have hden : (0:ℝ) < (gadgetEdgesCount (S := S) : ℝ) := by
    exact_mod_cast gadgetEdgesCount_pos
  apply div_pos _ hden
  apply lt_min one_pos
  have hm : 0 < minDen (S := S) := minDen_pos
  have hin : 0 < min (c / 8) (deltaS (S := S) / 4) := by
    apply lt_min (by positivity)
    have := deltaS_pos (S := S); positivity
  positivity

omit [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- `betaS c · gadgetEdgesCount = min(1, 2·minDen·min(c/8, δ/4))`. -/
theorem betaS_mul_gadgetEdges (c : ℝ) :
    betaS (S := S) c * (gadgetEdgesCount (S := S) : ℝ)
      = min 1 (2 * minDen (S := S) * min (c / 8) (deltaS (S := S) / 4)) := by
  unfold betaS
  have hden : (gadgetEdgesCount (S := S) : ℝ) ≠ 0 := by
    have := gadgetEdgesCount_pos (S := S); positivity
  field_simp

omit [Fintype V] [DecidableEq V] in
/-- **The per-edge rejection bound (Lemma 7.2).**  Given the Appendix-B soundness bound
`hsound` with constant `c`, if the decoded assignment violates the source edge `e`, then at
least `betaS c · gadgetEdgesCount` edges of `gadgetGraph e` are unsatisfied. The case
`e.rel = ∅` uses the witness edge; the case `e.rel.Nonempty` uses `hsound`. -/
theorem gadget_reject_lb {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sE S)) (σ : Fin (sE S) → Bool) (A : LongCodeWord (sE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sE S)) σ A)
    (τ' : Assignment (GVar V S) (Fin 8)) (e : ConstraintEdge V S)
    (hfail : ¬ SatisfiesEdge (decodeVal τ') e) :
    betaS (S := S) c * (gadgetEdgesCount (S := S) : ℝ) ≤
      ((gadgetGraph e).unsatCount τ' : ℝ) := by
  rw [betaS_mul_gadgetEdges]
  rcases Finset.eq_empty_or_nonempty e.rel with hempty | hne
  · -- unsatisfiable rel: the witness edge forces unsatCount ≥ 1
    have h1 : (1 : ℝ) ≤ ((gadgetGraph e).unsatCount τ' : ℝ) := by
      have := one_le_gadgetGraph_unsatCount_of_rel_empty e τ' hempty
      exact_mod_cast this
    calc min 1 (2 * minDen (S := S) * min (c / 8) (deltaS (S := S) / 4))
        ≤ 1 := min_le_left _ _
      _ ≤ ((gadgetGraph e).unsatCount τ' : ℝ) := h1
  · -- satisfiable rel: long-code soundness
    have hfold : Folded (psiE e.rel) (Aedge e τ') := Aedge_folded e τ' hne
    have hfar := sigmaE_far_of_decode_fail e τ' hfail
    have hδ0 : 0 ≤ deltaS (S := S) := le_of_lt deltaS_pos
    have hδ1 : deltaS (S := S) ≤ 1 := deltaS_le_one
    have hfar' : ∀ a : Fin (sE S) → Bool, psiE e.rel a = true →
        deltaS (S := S) ≤ rdistBits (sigmaE e τ') a := by
      intro a ha; unfold deltaS; exact hfar a ha
    have hmodlb := hsound (psiE e.rel) (sigmaE e τ') (Aedge e τ') hfold
      (deltaS (S := S)) hδ0 hδ1 hfar'
    have hcount := gadgetGraph_unsatCount_ge_modified e τ'
    -- 2·minDen·min(c/8, δ/4) ≤ 2·minDen·modifiedRejectProb ≤ unsatCount
    have hmd : 0 ≤ 2 * minDen (S := S) := by have := minDen_pos (S := S); linarith
    have hstep : 2 * minDen (S := S) * min (c / 8) (deltaS (S := S) / 4)
        ≤ 2 * minDen (S := S) *
          modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ') :=
      mul_le_mul_of_nonneg_left hmodlb hmd
    calc min 1 (2 * minDen (S := S) * min (c / 8) (deltaS (S := S) / 4))
        ≤ 2 * minDen (S := S) * min (c / 8) (deltaS (S := S) / 4) := min_le_right _ _
      _ ≤ 2 * minDen (S := S) *
          modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ') := hstep
      _ ≤ ((gadgetGraph e).unsatCount τ' : ℝ) := hcount

/-! ### The completeness lift -/

/-- The honest combined `X`-bit assignment of edge `e` for a source assignment `σ`:
the `enc`odings of `σ e.fst` (left) and `σ e.snd` (right). -/
noncomputable def sigmaHonest (e : ConstraintEdge V S) (σ : Assignment V S) :
    Fin (sE S) → Bool :=
  fun k => Sum.elim (fun i => enc (σ e.fst) i) (fun i => enc (σ e.snd) i)
    (finSumFinEquiv.symm k)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The left half of `sigmaHonest` is `enc (σ e.fst)`. -/
theorem leftBits_sigmaHonest (e : ConstraintEdge V S) (σ : Assignment V S) :
    leftBits (sigmaHonest e σ) = enc (σ e.fst) := by
  funext i; simp only [leftBits, sigmaHonest]
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The right half of `sigmaHonest` is `enc (σ e.snd)`. -/
theorem rightBits_sigmaHonest (e : ConstraintEdge V S) (σ : Assignment V S) :
    rightBits (sigmaHonest e σ) = enc (σ e.snd) := by
  funext i; simp only [rightBits, sigmaHonest]
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- When `σ` satisfies the edge `e`, the honest combined assignment satisfies
`psiE e.rel`. -/
theorem psiE_sigmaHonest (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) :
    psiE e.rel (sigmaHonest e σ) = true := by
  simp only [psiE, decide_eq_true_eq]
  exact ⟨(σ e.fst, σ e.snd), hsat, leftBits_sigmaHonest e σ, rightBits_sigmaHonest e σ⟩

/-- Pack three bits into `Fin 8` so that `triple (packTriple b) j = b j`. -/
def packTriple (b : Fin 3 → Bool) : Fin 8 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0), by
    split <;> split <;> split <;> omega⟩

/-- `triple` recovers the bits packed by `packTriple`. -/
theorem triple_packTriple (b : Fin 3 → Bool) (j : Fin 3) : triple (packTriple b) j = b j := by
  have hpack : ∀ b0 b1 b2 : Bool, ∀ j : Fin 3,
      triple (packTriple (fun k => if k = 0 then b0 else if k = 1 then b1 else b2)) j
        = (if j = 0 then b0 else if j = 1 then b1 else b2) := by
    intro b0 b1 b2 j
    fin_cases j <;> (cases b0 <;> cases b1 <;> cases b2 <;> decide)
  have hb : b = fun k => if k = 0 then b 0 else if k = 1 then b 1 else b 2 := by
    funext k; fin_cases k <;> rfl
  rw [hb]; exact hpack (b 0) (b 1) (b 2) j

/-- The **completeness lift**: encode `σ` into a gadget proof.

* `X w i` stores the `i`-th encoding bit of `σ w` (as `7`/`0`);
* `L e f` stores the value at `f` of the satisfying dictator `Acode (sigmaHonest e σ)`;
* `ZT e r` stores the honest answer triple `[A(f₁), A(f₂), A(f₃)]` for the `T`-coin;
* `ZP e p` stores the honest answer triple `[A(f), A(f+e_i), σ_i]` for the parity-coin.

The honest tested word is the satisfying dictator `Acode (sigmaHonest e σ)`. -/
noncomputable def liftAssign (σ : Assignment V S) :
    Assignment (GVar V S) (Fin 8)
  | GVar.X w i => if enc (σ w) i then 7 else 0
  | GVar.L e f => if Acode (sigmaHonest e σ) f then 7 else 0
  | GVar.ZT e r => packTriple (fun k => Acode (sigmaHonest e σ) (bLoc r k))
  | GVar.ZP e p =>
      packTriple (fun k =>
        if k = 0 then Acode (sigmaHonest e σ) p.2
        else if k = 1 then Acode (sigmaHonest e σ) (addBasis p.1 p.2)
        else sigmaHonest e σ p.1)

omit [DecidableEq V] in
/-- `bitOfVal (if b then 7 else 0) = b`. -/
theorem bitOfVal_ite (b : Bool) : bitOfVal (if b then 7 else 0) = b := by
  cases b <;> decide

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The raw word read off the lift is the honest dictator. -/
theorem rawWord_lift (e : ConstraintEdge V S) (σ : Assignment V S) :
    rawWord e (liftAssign σ) = Acode (sigmaHonest e σ) := by
  funext f
  simp only [rawWord, liftAssign, bitOfVal_ite]

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- When `σ` satisfies `e`, the tested word of the lift is the satisfying dictator
`Acode (sigmaHonest e σ)`. -/
theorem Aedge_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) :
    Aedge e (liftAssign σ) = Acode (sigmaHonest e σ) := by
  unfold Aedge
  rw [rawWord_lift]
  exact foldedOf_Acode_eq (psiE_sigmaHonest e σ hsat)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The `X`-bit read off the lift recovers the honest combined assignment. -/
theorem bitOfVal_lift_X (w : V) (σ : Assignment V S) (i : Fin (nS S)) :
    bitOfVal (liftAssign σ (GVar.X w i)) = enc (σ w) i := by
  simp only [liftAssign, bitOfVal_ite]

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The `X`-vertex read off the lift recovers `sigmaHonest`. -/
theorem bitOfVal_xVar_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (i : Fin (sE S)) :
    bitOfVal (liftAssign σ (xVar e i)) = sigmaHonest e σ i := by
  simp only [xVar, sigmaHonest]
  rcases h : finSumFinEquiv.symm i with k | k <;>
    simp [bitOfVal_lift_X]

/-! ### Completeness of the gadget edges under the lift -/

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- Every `L`-value of the lift is a valid bit (`0` or `7`). -/
theorem isBit_lift_L (e : ConstraintEdge V S) (σ : Assignment V S)
    (g : LongCodeInput (sE S)) :
    isBit (liftAssign σ (GVar.L e g)) = true := by
  simp only [liftAssign, isBit]
  split <;> decide

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- Each `T`-branch edge is satisfied by the lift (when `σ` satisfies `e`). -/
theorem tEdge_sat_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) (r : BCoin (sE S)) (j : Fin 3) :
    SatisfiesEdge (liftAssign σ) (tEdge e r j) := by
  simp only [SatisfiesEdge, tEdge, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_, ?_⟩
  · -- predicate: dictator is accepted (Prop B.1)
    have hacc := ConcreteAppendixBTest_acceptsOn_Acode (sigmaHonest e σ) r
    simp only [LongCodeTest.acceptsOn, ConcreteAppendixBTest_loc,
      ConcreteAppendixBTest_pred] at hacc
    -- triple (ZT) k = Acode sigmaHonest (bLoc r k)
    have hz : ∀ k, triple (liftAssign σ (GVar.ZT e r)) k
        = Acode (sigmaHonest e σ) (bLoc r k) := by
      intro k; simp only [liftAssign]; rw [triple_packTriple]
    rw [hz 0, hz 1, hz 2]; exact hacc
  · -- validity of the L-value
    show isBit (liftAssign σ (GVar.L e (rep (psiE e.rel) (bLoc r j)))) = true
    exact isBit_lift_L e σ _
  · -- consistency
    have hz : triple (liftAssign σ (GVar.ZT e r)) j
        = Acode (sigmaHonest e σ) (bLoc r j) := by
      simp only [liftAssign]; rw [triple_packTriple]
    rw [hz]
    have hap := Aedge_apply e (liftAssign σ) (bLoc r j)
    show Acode (sigmaHonest e σ) (bLoc r j)
      = xor (sgn (psiE e.rel) (bLoc r j)) (bitOfVal (liftAssign σ (locVar e (bLoc r j))))
    rw [← hap, Aedge_lift e σ hsat]

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- Each parity-branch edge is satisfied by the lift (when `σ` satisfies `e`). -/
theorem pEdge_sat_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) (i : Fin (sE S)) (f : LongCodeInput (sE S)) (j : Fin 3) :
    SatisfiesEdge (liftAssign σ) (pEdge e i f j) := by
  -- the honest stored triple
  have hz0 : triple (liftAssign σ (GVar.ZP e (i, f))) 0 = Acode (sigmaHonest e σ) f := by
    simp only [liftAssign]; rw [triple_packTriple]; rw [ite_eq_left rfl]
  have hz1 : triple (liftAssign σ (GVar.ZP e (i, f))) 1
      = Acode (sigmaHonest e σ) (addBasis i f) := by
    simp only [liftAssign]; rw [triple_packTriple]; rw [ite_eq_right (by decide), ite_eq_left rfl]
  have hz2 : triple (liftAssign σ (GVar.ZP e (i, f))) 2 = sigmaHonest e σ i := by
    simp only [liftAssign]; rw [triple_packTriple]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  simp only [SatisfiesEdge, pEdge, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · -- parity predicate holds: σ_i = A(f) ⊕ A(f+e_i) for the dictator
    rw [hz0, hz1, hz2, parityPred]
    have := dictator_parity (sigmaHonest e σ) i f
    rw [decide_eq_true_eq, this]
  · -- consistency, by cases on j
    by_cases h0 : j = 0
    · subst h0
      refine ⟨isBit_lift_L e σ _, ?_⟩
      rw [hz0]
      have hap := Aedge_apply e (liftAssign σ) f
      show Acode (sigmaHonest e σ) f
        = xor (sgn (psiE e.rel) f) (bitOfVal (liftAssign σ (locVar e f)))
      rw [← hap, Aedge_lift e σ hsat]
    · by_cases h1 : j = 1
      · subst h1
        simp only [ite_eq_right (by decide : (1 : Fin 3) ≠ 0)]
        refine ⟨isBit_lift_L e σ _, ?_⟩
        rw [hz1]
        have hap := Aedge_apply e (liftAssign σ) (addBasis i f)
        show Acode (sigmaHonest e σ) (addBasis i f)
          = xor (sgn (psiE e.rel) (addBasis i f))
            (bitOfVal (liftAssign σ (locVar e (addBasis i f))))
        rw [← hap, Aedge_lift e σ hsat]
      · have h2 : j = 2 := by omega
        subst h2
        simp only [ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
        rw [hz2, ← bitOfVal_xVar_lift e σ i]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The witness edge is satisfied by the lift (when `σ` satisfies `e`, so `e.rel` is
nonempty). -/
theorem wEdge_sat_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) :
    SatisfiesEdge (liftAssign σ) (wEdge e) := by
  rw [wEdge_sat_iff]
  exact ⟨(σ e.fst, σ e.snd), hsat⟩

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- **Completeness.**  When `σ` satisfies the source edge `e`, the lift satisfies the
whole gadget graph. -/
theorem gadgetGraph_sat_lift (σ : Assignment V S) (e : ConstraintEdge V S)
    (hsat : SatisfiesEdge σ e) :
    (gadgetGraph e).Satisfies (liftAssign σ) := by
  intro c hc
  simp only [gadgetGraph, Multiset.mem_add] at hc
  rcases hc with (hc | hc) | hc
  · -- T-edge
    rw [tEdges, Multiset.mem_map] at hc
    obtain ⟨⟨r, j⟩, _, rfl⟩ := hc
    exact tEdge_sat_lift e σ hsat r j
  · -- parity edge
    rw [pEdges, Multiset.mem_map] at hc
    obtain ⟨⟨⟨i, f⟩, j⟩, _, rfl⟩ := hc
    exact pEdge_sat_lift e σ hsat i f j
  · -- witness edge
    rw [Multiset.mem_singleton] at hc
    subst hc
    exact wEdge_sat_lift e σ hsat

/-! ### The final assembly: the fixed-alphabet §7 long-code `ListDecoderTester` -/

/-- **The Section 7 long-code list-decoder tester for a fixed source alphabet**, from the FKN
hypothesis `FKN_FirstTwoLevels`. It reduces the alphabet `S` to `Fin 8`; the gadget vertex
type is `GVar V S`. The instance with the FKN hypothesis discharged is
`concreteLongCodeListDecoderTester`.

* `test e := gadgetGraph e`, the Section 7 gadget;
* `gadgetEdges := gadgetEdgesCount` (uniform, positive);
* `lift := liftAssign` with `lift_satisfies := gadgetGraph_sat_lift` (completeness);
* `decode := decodeVal` (decoding of the `X`-bits by `dec`);
* `beta := betaS c` (positive for the fixed alphabet `S`, but not uniform in `|S|`);
* `reject_lb := gadget_reject_lb` (the per-edge rejection bound of Lemma 7.2).

This is not the uniform constant-rejection assignment tester of Theorem 5.1. -/
noncomputable def longCodeListDecoderTester (hFKN : FKN_FirstTwoLevels) :
    ConstraintGraph.ListDecoderTester V S (GVar V S) (Fin 8) :=
  let c := appendixBStrongSoundnessConstant hFKN
  let hc : 0 < c := appendixBStrongSoundnessConstant_pos hFKN
  let hsound := concrete_modifiedReject_lb_full_explicit (s := sE S) hFKN
  listDecoderTesterOfRejectionBound
    (V := V) (S := S) (V' := GVar V S) (S0 := Fin 8)
    (fun e => gadgetGraph e)
    (gadgetEdgesCount (S := S))
    gadgetEdgesCount_pos
    (fun e => gadgetGraph_numEdges e)
    liftAssign
    gadgetGraph_sat_lift
    decodeVal
    (betaS (S := S) c)
    (betaS_pos hc)
    (fun τ' e hfail => gadget_reject_lb hsound τ' e hfail)

/-- The fixed-alphabet §7 long-code tester as an `AssignmentTester`.  It can be used with
`compose`/`ComposeContract` for this `S`; it is not the uniform Theorem 5.1
assignment tester. -/
noncomputable def longCodeAssignmentTester (hFKN : FKN_FirstTwoLevels) :
    ConstraintGraph.AssignmentTester V S (GVar V S) (Fin 8) :=
  (longCodeListDecoderTester hFKN).toAssignmentTester

end LongCode
end
end PCP.Dinur
