import PCP.Dinur.LongCode.AssignmentTester
import PCP.Dinur.LongCode.Hadamard.Predicate

/-!
# Hadamard-source variables for Dinur's §7 long-code gadget

This file builds the unbalanced gadget of an assignment tester for §7 of Dinur,
*The PCP theorem by gap amplification*, whose rejection factor is uniform in the source
alphabet.  The fixed-alphabet gadget of `PCP.Dinur.LongCode.AssignmentTester` uses shared
source variables `X w i` for one-hot coordinates `i : Fin |S|`; consequently a decoded edge
failure gives only the alphabet-dependent distance floor `1 / (2|S|)`.

Here the shared source variables are Hadamard coordinates `q : S → Bool`.  For
an edge `e = (u,v)`, the source word read by the long-code test is the packed
paired-Hadamard block

* left coordinates read `X u q`;
* right coordinates read `X v q`.

The source-side facts are:

* `hadSigmaE_pack_unpack` identifies the packed `Fin (sHadE S)` word with its
  semantic paired-coordinate function;
* `hadPsiE_hadSigmaE_false_of_decode_fail`: if the nearest-Hadamard decoding violates the
  source edge, the packed source word does not satisfy the robustized predicate;
* `hadSigmaE_far_of_decode_fail` gives the `δ = 1/8` distance hypothesis of
  Proposition 7.3 for the gadget's source word;
* `hadAedge_folded`: the tested word is folded when the local relation is satisfiable.

The file then defines the `T`-branch (Appendix-B test), parity-branch and witness edges over
`sHadE S`, and proves the branch count bounds `hadTEdges_unsat_ge` and `hadPEdges_unsat_ge`:
each rejecting coin of the corresponding test yields a distinct violated edge.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators
open PCP.Dinur.ConstraintGraph

universe u v

variable {V : Type u} {S : Type v}
variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]

/-! ### Hadamard-source gadget variables -/

/-- The vertex type of the Hadamard-source §7 gadget graph for a source over
`(V,S)`. -/
inductive HadGVar (V : Type u) (S : Type v) [Fintype S] [DecidableEq S] where
  /-- Shared per-source-vertex Hadamard-coordinate bits. -/
  | X : V → HadCoord S → HadGVar V S
  /-- Per-edge long-code positions over the paired Hadamard source block. -/
  | L : ConstraintEdge V S → LongCodeInput (sHadE S) → HadGVar V S
  /-- Per-edge `T`-branch answer variables. -/
  | ZT : ConstraintEdge V S → BCoin (sHadE S) → HadGVar V S
  /-- Per-edge parity-branch answer variables. -/
  | ZP : ConstraintEdge V S → (Fin (sHadE S) × LongCodeInput (sHadE S)) → HadGVar V S

/-- A sum of products of finite types equivalent to `HadGVar V S` (via `hadGVarEquiv`),
from which the `Fintype` and `DecidableEq` instances of `HadGVar V S` are obtained. -/
abbrev HadGVarModel (V : Type u) (S : Type v) [Fintype S] [DecidableEq S] :=
  (V × HadCoord S) ⊕
  ((ConstraintEdge V S × LongCodeInput (sHadE S)) ⊕
  ((ConstraintEdge V S × BCoin (sHadE S)) ⊕
   (ConstraintEdge V S × (Fin (sHadE S) × LongCodeInput (sHadE S)))))

/-- The equivalence `HadGVar V S ≃ HadGVarModel V S`. -/
def hadGVarEquiv : HadGVar V S ≃ HadGVarModel V S where
  toFun
    | .X w q => Sum.inl (w, q)
    | .L e f => Sum.inr (Sum.inl (e, f))
    | .ZT e r => Sum.inr (Sum.inr (Sum.inl (e, r)))
    | .ZP e p => Sum.inr (Sum.inr (Sum.inr (e, p)))
  invFun
    | Sum.inl (w, q) => .X w q
    | Sum.inr (Sum.inl (e, f)) => .L e f
    | Sum.inr (Sum.inr (Sum.inl (e, r))) => .ZT e r
    | Sum.inr (Sum.inr (Sum.inr (e, p))) => .ZP e p
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

noncomputable instance : DecidableEq (HadGVarModel V S) :=
  Classical.decEq _

noncomputable instance : DecidableEq (HadGVar V S) :=
  hadGVarEquiv.decidableEq

instance : Fintype (HadGVar V S) :=
  Fintype.ofEquiv _ hadGVarEquiv.symm

instance [Nonempty V] : Nonempty (HadGVar V S) :=
  ⟨.X (Classical.arbitrary V) (Classical.arbitrary (HadCoord S))⟩

/-! ### Exact Hadamard decoding facts -/

omit [Fintype V] [DecidableEq V] [Nonempty S] in
theorem boolDist_self (σ : HadCoord S → Bool) :
    boolDist σ σ = 0 := by
  unfold boolDist
  simp

omit [Fintype V] [DecidableEq V] in
/-- Nearest-Hadamard decoding recovers an exact Hadamard codeword. -/
theorem nearestHad_hadEnc (s : S) :
    nearestHad (hadEnc s) = s := by
  by_contra hne
  have hfar := nearestHad_quarter_far_of_ne (hadEnc s) hne
  rw [boolDist_self] at hfar
  norm_num at hfar

omit [Fintype V] [DecidableEq V] in
/-- Nearest paired-Hadamard decoding recovers an exact paired codeword. -/
theorem nearestHadPair_hadPairEnc (p : S × S) :
    nearestHadPair (hadPairEnc p) = p := by
  have hleft : hadLeftBits (hadPairEnc p) = hadEnc p.1 := by
    funext q
    rfl
  have hright : hadRightBits (hadPairEnc p) = hadEnc p.2 := by
    funext q
    rfl
  rw [nearestHadPair, hleft, hright, nearestHad_hadEnc, nearestHad_hadEnc]

/-! ### Source word, decoder, and folded read -/

/-- The raw long-code word read off the `L`-positions of edge `e`. -/
def hadRawWord (e : ConstraintEdge V S) (τ' : Assignment (HadGVar V S) (Fin 8)) :
    LongCodeWord (sHadE S) := fun f => bitOfVal (τ' (HadGVar.L e f))

/-- The tested word for edge `e`: fold the raw word over the Hadamard-source
edge predicate. -/
noncomputable def hadAedge (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    LongCodeWord (sHadE S) :=
  foldedOf (hadPsiE e.rel) (hadRawWord e τ')

/-- The vertex storing the canonical representative of location `g` for edge
`e`, using the Hadamard-source predicate. -/
noncomputable def hadLocVar (e : ConstraintEdge V S) (g : LongCodeInput (sHadE S)) :
    HadGVar V S :=
  HadGVar.L e (rep (hadPsiE e.rel) g)

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The defining unfolding of `hadAedge` at a location `g`. -/
theorem hadAedge_apply (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (g : LongCodeInput (sHadE S)) :
    hadAedge e τ' g =
      xor (sgn (hadPsiE e.rel) g) (bitOfVal (τ' (hadLocVar e g))) := by
  simp only [hadAedge, foldedOf, hadRawWord, hadLocVar]

/-- The semantic paired-Hadamard source block read from the shared `X` variables
of edge `e`. -/
noncomputable def hadSigmaSem (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) : HadPairCoord S → Bool
  | Sum.inl q => bitOfVal (τ' (HadGVar.X e.fst q))
  | Sum.inr q => bitOfVal (τ' (HadGVar.X e.snd q))

/-- The packed `Fin (sHadE S)` source word supplied to the long-code predicate. -/
noncomputable def hadSigmaE (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) : Fin (sHadE S) → Bool :=
  hadPack (hadSigmaSem e τ')

/-- The shared `X`-vertex read by source coordinate `i : Fin (sHadE S)`. -/
noncomputable def hadXVar (e : ConstraintEdge V S) (i : Fin (sHadE S)) :
    HadGVar V S :=
  match (hadCoordEquiv S).symm i with
  | Sum.inl q => HadGVar.X e.fst q
  | Sum.inr q => HadGVar.X e.snd q

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Unpacking the packed source word recovers the semantic paired-Hadamard
coordinate function. -/
theorem hadSigmaE_pack_unpack (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    hadUnpack (hadSigmaE e τ') = hadSigmaSem e τ' := by
  simp [hadSigmaE, hadUnpack_hadPack]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Reading the `X` vertex `hadXVar e i` recovers coordinate `i` of the packed
Hadamard-source word. -/
theorem bitOfVal_hadXVar (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (i : Fin (sHadE S)) :
    bitOfVal (τ' (hadXVar e i)) = hadSigmaE e τ' i := by
  unfold hadXVar hadSigmaE hadPack
  rcases h : (hadCoordEquiv S).symm i with q | q <;> simp [hadSigmaSem]

/-- Nearest-Hadamard decoding of the shared source variables. -/
noncomputable def hadDecodeVal (τ' : Assignment (HadGVar V S) (Fin 8)) : Assignment V S :=
  fun w => nearestHad (fun q : HadCoord S => bitOfVal (τ' (HadGVar.X w q)))

omit [Fintype V] [DecidableEq V] in
/-- The paired nearest-Hadamard decoder of an edge source word is exactly the
pair of endpoint decoders. -/
theorem nearestHadPair_hadSigmaSem (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    nearestHadPair (hadSigmaSem e τ') = (hadDecodeVal τ' e.fst, hadDecodeVal τ' e.snd) := by
  rfl

omit [Fintype V] [DecidableEq V] in
/-- If nearest-Hadamard decoding fails the source edge, the packed
source word is not `hadPsiE`-satisfying. -/
theorem hadPsiE_hadSigmaE_false_of_decode_fail (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8))
    (hfail : ¬ SatisfiesEdge (hadDecodeVal τ') e) :
    hadPsiE e.rel (hadSigmaE e τ') = false := by
  classical
  simp only [hadPsiE, decide_eq_false_iff_not]
  rintro ⟨p, hp, hσ⟩
  apply hfail
  rw [SatisfiesEdge, ← nearestHadPair_hadSigmaSem e τ']
  have hsem : hadSigmaSem e τ' = hadPairEnc p := by
    rw [← hadSigmaE_pack_unpack e τ']
    exact hσ
  rw [hsem, nearestHadPair_hadPairEnc]
  exact hp

omit [Fintype V] [DecidableEq V] in
/-- If nearest-Hadamard decoding fails the source edge, the packed
source word is `1/8`-far from every satisfying `hadPsiE` point. -/
theorem hadSigmaE_far_of_decode_fail (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8))
    (hfail : ¬ SatisfiesEdge (hadDecodeVal τ') e) :
    ∀ a : Fin (sHadE S) → Bool, hadPsiE e.rel a = true →
      (1 / 8 : ℝ) ≤ rdistBits (hadSigmaE e τ') a := by
  have hdecode :
      nearestHadPair (hadUnpack (hadSigmaE e τ')) =
        (hadDecodeVal τ' e.fst, hadDecodeVal τ' e.snd) := by
    rw [hadSigmaE_pack_unpack, nearestHadPair_hadSigmaSem]
  have hfailRel : nearestHadPair (hadUnpack (hadSigmaE e τ')) ∉ e.rel := by
    rw [hdecode]
    simpa [SatisfiesEdge] using hfail
  exact hadPsiE_far_of_decode_fail e.rel (hadSigmaE e τ') hfailRel

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- For a satisfiable local constraint, the Hadamard-source tested word is folded
over the Hadamard-source edge predicate. -/
theorem hadAedge_folded (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (hne : e.rel.Nonempty) :
    Folded (hadPsiE e.rel) (hadAedge e τ') := by
  have hsat : ∃ x : Fin (sHadE S) → Bool, hadPsiE e.rel x = true :=
    (hadPsiE_sat_iff e.rel).mpr hne
  exact foldedOf_folded hsat (hadRawWord e τ')

/-! ### Hadamard-source `T` and parity branch edges -/

/-- The Hadamard-source `T`-branch gadget edge for coin `r` and queried index
`j`.  It is the fixed-alphabet §7 edge with `psiE` replaced by `hadPsiE` and
the source length replaced by `sHadE S`. -/
noncomputable def hadTEdge (e : ConstraintEdge V S) (r : BCoin (sHadE S))
    (j : Fin 3) : ConstraintEdge (HadGVar V S) (Fin 8) where
  fst := HadGVar.ZT e r
  snd := hadLocVar e (bLoc r j)
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    bPred r (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    isBit p.2 = true ∧
    triple p.1 j = xor (sgn (hadPsiE e.rel) (bLoc r j)) (bitOfVal p.2))

/-- The Hadamard-source parity-branch gadget edge for `(i,f)` and queried index
`j`.  The third queried position reads the shared Hadamard source coordinate
`hadXVar e i`. -/
noncomputable def hadPEdge (e : ConstraintEdge V S) (i : Fin (sHadE S))
    (f : LongCodeInput (sHadE S)) (j : Fin 3) :
    ConstraintEdge (HadGVar V S) (Fin 8) where
  fst := HadGVar.ZP e (i, f)
  snd :=
    if j = 0 then hadLocVar e f
    else if j = 1 then hadLocVar e (addBasis i f)
    else hadXVar e i
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    parityPred (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    (if j = 0 then
        isBit p.2 = true ∧ triple p.1 j = xor (sgn (hadPsiE e.rel) f) (bitOfVal p.2)
      else if j = 1 then
        isBit p.2 = true ∧
          triple p.1 j = xor (sgn (hadPsiE e.rel) (addBasis i f)) (bitOfVal p.2)
      else
        triple p.1 j = bitOfVal p.2))

/-- The Hadamard-source `T`-branch edge multiset. -/
noncomputable def hadTEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (HadGVar V S) (Fin 8)) :=
  (Finset.univ : Finset (BCoin (sHadE S) × Fin 3)).val.map
    (fun rj => hadTEdge e rj.1 rj.2)

/-- The Hadamard-source parity-branch edge multiset. -/
noncomputable def hadPEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (HadGVar V S) (Fin 8)) :=
  (Finset.univ : Finset ((Fin (sHadE S) × LongCodeInput (sHadE S)) × Fin 3)).val.map
    (fun pj => hadPEdge e pj.1.1 pj.1.2 pj.2)

/-- The Hadamard-source satisfiability witness edge: a self-loop on one `X` variable whose
relation is all of `Fin 8 × Fin 8` when the source relation is nonempty and empty
otherwise. -/
noncomputable def hadWEdge (e : ConstraintEdge V S) :
    ConstraintEdge (HadGVar V S) (Fin 8) where
  fst := HadGVar.X e.fst (Classical.arbitrary (HadCoord S))
  snd := HadGVar.X e.fst (Classical.arbitrary (HadCoord S))
  rel := if e.rel.Nonempty then Finset.univ else ∅

/-- The unbalanced Hadamard-source §7 gadget graph for one source edge. -/
noncomputable def hadGadgetGraph (e : ConstraintEdge V S) :
    ConstraintGraph (HadGVar V S) (Fin 8) where
  edges := hadTEdges e + hadPEdges e + {hadWEdge e}

/-- The edge count `3·|BCoin| + 3·(sHadE S·|LongCodeInput (sHadE S)|) + 1` of the
unbalanced Hadamard-source gadget. -/
def hadGadgetEdgesCount : ℕ :=
  3 * Fintype.card (BCoin (sHadE S)) +
    3 * (Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))) + 1

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- `hadTEdges` has exactly `3·|BCoin|` edges. -/
theorem hadTEdges_card (e : ConstraintEdge V S) :
    Multiset.card (hadTEdges e) = 3 * Fintype.card (BCoin (sHadE S)) := by
  rw [hadTEdges, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
  ring

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- `hadPEdges` has exactly `3·(|Fin (sHadE S)|·|LongCodeInput (sHadE S)|)`
edges. -/
theorem hadPEdges_card (e : ConstraintEdge V S) :
    Multiset.card (hadPEdges e) =
      3 * (Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))) := by
  rw [hadPEdges, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod,
    show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
  ring

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Edge count for the unbalanced Hadamard-source gadget. -/
theorem hadGadgetGraph_numEdges (e : ConstraintEdge V S) :
    (hadGadgetGraph e).numEdges = hadGadgetEdgesCount (S := S) := by
  unfold ConstraintGraph.numEdges hadGadgetGraph hadGadgetEdgesCount
  rw [Multiset.card_add, Multiset.card_add, hadTEdges_card, hadPEdges_card,
    Multiset.card_singleton]

omit [DecidableEq V] [Nonempty S] in
/-- The unbalanced Hadamard-source gadget has a positive number of edges. -/
theorem hadGadgetEdgesCount_pos : 0 < hadGadgetEdgesCount (S := S) := by
  unfold hadGadgetEdgesCount
  have hb : 0 < Fintype.card (BCoin (sHadE S)) := Fintype.card_pos
  omega

/-! ### Hadamard-source `T`-branch count bound -/

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Satisfying a Hadamard-source `T` edge gives the corresponding local gadget
check on the folded tested word. -/
theorem hadTEdge_sat_imp_gadgetCheck (e : ConstraintEdge V S) (r : BCoin (sHadE S))
    (j : Fin 3) (τ' : Assignment (HadGVar V S) (Fin 8))
    (hsat : SatisfiesEdge τ' (hadTEdge e r j)) :
    gadgetCheck (bPred r) (triple (τ' (HadGVar.ZT e r)))
      (fun k => hadAedge e τ' (bLoc r k)) j := by
  simp only [SatisfiesEdge, hadTEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hsat
  obtain ⟨hpred, _hvalid, hcons⟩ := hsat
  refine ⟨hpred, ?_⟩
  show triple (τ' (HadGVar.ZT e r)) j = hadAedge e τ' (bLoc r j)
  rw [hadAedge_apply, hadLocVar]
  exact hcons

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- A violated gadget check for coin `r` makes the `T` edge `hadTEdge e r j` unsatisfied. -/
theorem hadTEdge_unsat_of_gadgetCheck_violated (e : ConstraintEdge V S)
    (r : BCoin (sHadE S)) (j : Fin 3) (τ' : Assignment (HadGVar V S) (Fin 8))
    (hviol : ¬ gadgetCheck (bPred r) (triple (τ' (HadGVar.ZT e r)))
      (fun k => hadAedge e τ' (bLoc r k)) j) :
    ¬ SatisfiesEdge τ' (hadTEdge e r j) :=
  fun hsat => hviol (hadTEdge_sat_imp_gadgetCheck e r j τ' hsat)

/-- For a rejecting Hadamard-source `T` coin, an index `j` whose gadget check fails
(chosen via `exists_violated_of_reject`). -/
noncomputable def hadTViolIndex (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (r : BCoin (sHadE S)) : Fin 3 := by
  classical
  by_cases h : (ConcreteAppendixBTest (sHadE S)).acceptsOn (hadAedge e τ') r = false
  · exact (exists_violated_of_reject (bPred r)
      (fun k => hadAedge e τ' (bLoc r k)) (triple (τ' (HadGVar.ZT e r)))
      (by
        have := h
        simpa [LongCodeTest.acceptsOn, ConcreteAppendixBTest_loc,
          ConcreteAppendixBTest_pred] using this)).choose
  · exact 0

/-- The `T` edge `hadTEdge e r (hadTViolIndex e τ' r)` chosen for coin `r`. -/
noncomputable def hadTChosenEdge (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (r : BCoin (sHadE S)) :
    ConstraintEdge (HadGVar V S) (Fin 8) :=
  hadTEdge e r (hadTViolIndex e τ' r)

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The chosen Hadamard-source `T` edge is injective in the coin. -/
theorem hadTChosenEdge_injective (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    Function.Injective (hadTChosenEdge e τ') := by
  intro r₁ r₂ h
  have : (hadTChosenEdge e τ' r₁).fst = (hadTChosenEdge e τ' r₂).fst := by rw [h]
  simpa [hadTChosenEdge, hadTEdge] using this

/-- The coins on which the Appendix-B test rejects the folded word `hadAedge e τ'`. -/
noncomputable def hadTRejectFinset (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) : Finset (BCoin (sHadE S)) := by
  classical
  exact Finset.univ.filter
    (fun r => (ConcreteAppendixBTest (sHadE S)).acceptsOn (hadAedge e τ') r = false)

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- For a rejecting coin, the chosen Hadamard-source `T` edge is unsatisfied. -/
theorem hadTChosenEdge_unsat (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) {r : BCoin (sHadE S)}
    (hr : r ∈ hadTRejectFinset e τ') :
    ¬ SatisfiesEdge τ' (hadTChosenEdge e τ' r) := by
  classical
  have hrej : (ConcreteAppendixBTest (sHadE S)).acceptsOn (hadAedge e τ') r = false := by
    simpa [hadTRejectFinset, Finset.mem_filter] using hr
  have hviol : ¬ gadgetCheck (bPred r) (triple (τ' (HadGVar.ZT e r)))
      (fun k => hadAedge e τ' (bLoc r k)) (hadTViolIndex e τ' r) := by
    unfold hadTViolIndex
    rw [dite_eq_left hrej]
    exact (exists_violated_of_reject (bPred r)
      (fun k => hadAedge e τ' (bLoc r k)) (triple (τ' (HadGVar.ZT e r)))
      (by
        simpa [LongCodeTest.acceptsOn, ConcreteAppendixBTest_loc,
          ConcreteAppendixBTest_pred] using hrej)).choose_spec
  exact hadTEdge_unsat_of_gadgetCheck_violated e r (hadTViolIndex e τ' r) τ' hviol

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The chosen Hadamard-source `T` edge lies in `hadTEdges`. -/
theorem hadTChosenEdge_mem (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (r : BCoin (sHadE S)) :
    hadTChosenEdge e τ' r ∈ hadTEdges e := by
  rw [hadTEdges, Multiset.mem_map]
  exact ⟨(r, hadTViolIndex e τ' r), Finset.mem_univ _, rfl⟩

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- `T`-branch count bound: the number of coins rejecting `hadAedge e τ'` is at most the
number of unsatisfied edges among `hadTEdges e`. -/
theorem hadTEdges_unsat_ge (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    (ConcreteAppendixBTest (sHadE S)).rejectCount (hadAedge e τ') ≤
      Multiset.card ((hadTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  classical
  set img : Multiset (ConstraintEdge (HadGVar V S) (Fin 8)) :=
    (hadTRejectFinset e τ').val.map (hadTChosenEdge e τ') with himg
  have hnodup : img.Nodup := by
    rw [himg]
    exact (hadTRejectFinset e τ').nodup.map (hadTChosenEdge_injective e τ')
  have hmem : ∀ f ∈ img, f ∈ (hadTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f) := by
    intro f hf
    rw [himg, Multiset.mem_map] at hf
    obtain ⟨r, hrmem, hre⟩ := hf
    have hrmem' : r ∈ hadTRejectFinset e τ' := Finset.mem_val.mp hrmem
    subst hre
    rw [Multiset.mem_filter]
    exact ⟨hadTChosenEdge_mem e τ' r, hadTChosenEdge_unsat e τ' hrmem'⟩
  have hle : img ≤ (hadTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f) :=
    Multiset.le_iff_count.mpr (fun f => by
      by_cases hf : f ∈ img
      · rw [Multiset.count_eq_one_of_mem hnodup hf]
        exact Multiset.count_pos.mpr (hmem f hf)
      · rw [Multiset.count_eq_zero.mpr hf]
        exact Nat.zero_le _)
  have hcard := Multiset.card_le_card hle
  have himgcard : Multiset.card img =
      (ConcreteAppendixBTest (sHadE S)).rejectCount (hadAedge e τ') := by
    rw [himg, Multiset.card_map, ← Finset.card_def]
    exact congrArg Finset.card
      (Finset.filter_congr_decidable Finset.univ
        (fun r => (ConcreteAppendixBTest (sHadE S)).acceptsOn (hadAedge e τ') r = false) _)
  rw [← himgcard]
  exact hcard

/-! ### Hadamard-source parity-branch count bound -/

/-- The three queried values of the Hadamard-source parity check at `(i, f)`:
`A f`, `A (f + e_i)` and the source bit `σ i`, for `A = hadAedge e τ'` and
`σ = hadSigmaE e τ'`. -/
noncomputable def hadVParity (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (i : Fin (sHadE S))
    (f : LongCodeInput (sHadE S)) (k : Fin 3) : Bool :=
  if k = 0 then hadAedge e τ' f
  else if k = 1 then hadAedge e τ' (addBasis i f)
  else hadSigmaE e τ' i

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The parity predicate on `hadVParity` is the parity check `parityCheck`. -/
theorem parityPred_hadVParity (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (i : Fin (sHadE S))
    (f : LongCodeInput (sHadE S)) :
    parityPred (hadVParity e τ' i f 0) (hadVParity e τ' i f 1) (hadVParity e τ' i f 2)
      = parityCheck (hadSigmaE e τ') (hadAedge e τ') i f := by
  have e0 : hadVParity e τ' i f 0 = hadAedge e τ' f := by simp [hadVParity]
  have e1 : hadVParity e τ' i f 1 = hadAedge e τ' (addBasis i f) := by simp [hadVParity]
  have e2 : hadVParity e τ' i f 2 = hadSigmaE e τ' i := by
    simp only [hadVParity]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [e0, e1, e2, parityPred, parityCheck]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Satisfying a Hadamard-source parity edge gives the corresponding local
gadget check. -/
theorem hadPEdge_sat_imp_gadgetCheck (e : ConstraintEdge V S) (i : Fin (sHadE S))
    (f : LongCodeInput (sHadE S)) (j : Fin 3)
    (τ' : Assignment (HadGVar V S) (Fin 8))
    (hsat : SatisfiesEdge τ' (hadPEdge e i f j)) :
    gadgetCheck parityPred (triple (τ' (HadGVar.ZP e (i, f))))
      (hadVParity e τ' i f) j := by
  refine ⟨?_, ?_⟩
  · have := hsat
    simp only [SatisfiesEdge, hadPEdge, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  show triple (τ' (HadGVar.ZP e (i, f))) j = hadVParity e τ' i f j
  by_cases h0 : j = 0
  · subst h0
    have hc : triple (τ' (HadGVar.ZP e (i, f))) 0 =
        xor (sgn (hadPsiE e.rel) f) (bitOfVal (τ' (hadLocVar e f))) := by
      simp only [SatisfiesEdge, hadPEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hsat
      exact hsat.2.2
    rw [hc, hadVParity, ite_eq_left rfl, hadAedge_apply]
  · by_cases h1 : j = 1
    · subst h1
      have hc : triple (τ' (HadGVar.ZP e (i, f))) 1 =
          xor (sgn (hadPsiE e.rel) (addBasis i f))
            (bitOfVal (τ' (hadLocVar e (addBasis i f)))) := by
        simp only [SatisfiesEdge, hadPEdge, Finset.mem_filter, Finset.mem_univ, true_and,
          ite_eq_right (by decide : (1 : Fin 3) ≠ 0)] at hsat
        exact hsat.2.2
      rw [hc, hadVParity, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl,
        hadAedge_apply]
    · have h2 : j = 2 := by omega
      subst h2
      have hc : triple (τ' (HadGVar.ZP e (i, f))) 2 = bitOfVal (τ' (hadXVar e i)) := by
        simp only [SatisfiesEdge, hadPEdge, Finset.mem_filter, Finset.mem_univ, true_and,
          ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)] at hsat
        exact hsat.2
      rw [hc, hadVParity, ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
        ite_eq_right (by decide : (2 : Fin 3) ≠ 1), bitOfVal_hadXVar]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- A violated gadget check at `(i, f)` makes the parity edge `hadPEdge e i f j`
unsatisfied. -/
theorem hadPEdge_unsat_of_gadgetCheck_violated (e : ConstraintEdge V S) (i : Fin (sHadE S))
    (f : LongCodeInput (sHadE S)) (j : Fin 3)
    (τ' : Assignment (HadGVar V S) (Fin 8))
    (hviol : ¬ gadgetCheck parityPred (triple (τ' (HadGVar.ZP e (i, f))))
      (hadVParity e τ' i f) j) :
    ¬ SatisfiesEdge τ' (hadPEdge e i f j) :=
  fun hsat => hviol (hadPEdge_sat_imp_gadgetCheck e i f j τ' hsat)

/-- For a failing parity pair, an index `j` whose gadget check fails. -/
noncomputable def hadPViolIndex (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8))
    (p : Fin (sHadE S) × LongCodeInput (sHadE S)) : Fin 3 := by
  classical
  by_cases h : parityCheck (hadSigmaE e τ') (hadAedge e τ') p.1 p.2 = false
  · exact (exists_violated_of_reject parityPred
      (hadVParity e τ' p.1 p.2) (triple (τ' (HadGVar.ZP e (p.1, p.2))))
      (by
        rw [parityPred_hadVParity]
        exact h)).choose
  · exact 0

/-- The parity edge `hadPEdge e i f (hadPViolIndex e τ' (i, f))` chosen for the pair
`(i, f)`. -/
noncomputable def hadPChosenEdge (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8))
    (p : Fin (sHadE S) × LongCodeInput (sHadE S)) :
    ConstraintEdge (HadGVar V S) (Fin 8) :=
  hadPEdge e p.1 p.2 (hadPViolIndex e τ' p)

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The chosen Hadamard-source parity edge is injective in the pair `(i,f)`. -/
theorem hadPChosenEdge_injective (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    Function.Injective (hadPChosenEdge e τ') := by
  intro p₁ p₂ h
  have hfst : (hadPChosenEdge e τ' p₁).fst = (hadPChosenEdge e τ' p₂).fst := by rw [h]
  simp only [hadPChosenEdge, hadPEdge, HadGVar.ZP.injEq, Prod.mk.injEq, true_and] at hfst
  exact Prod.ext hfst.1 hfst.2

/-- The pairs `(i, f)` on which the parity check of `hadSigmaE e τ'` against
`hadAedge e τ'` fails. -/
noncomputable def hadPFailFinset (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    Finset (Fin (sHadE S) × LongCodeInput (sHadE S)) := by
  classical
  exact Finset.univ.filter
    (fun p => parityCheck (hadSigmaE e τ') (hadAedge e τ') p.1 p.2 = false)

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- For a failing pair, the chosen Hadamard-source parity edge is unsatisfied. -/
theorem hadPChosenEdge_unsat (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8))
    {p : Fin (sHadE S) × LongCodeInput (sHadE S)} (hp : p ∈ hadPFailFinset e τ') :
    ¬ SatisfiesEdge τ' (hadPChosenEdge e τ' p) := by
  classical
  have hfail : parityCheck (hadSigmaE e τ') (hadAedge e τ') p.1 p.2 = false := by
    simpa [hadPFailFinset, Finset.mem_filter] using hp
  have hviol : ¬ gadgetCheck parityPred (triple (τ' (HadGVar.ZP e (p.1, p.2))))
      (hadVParity e τ' p.1 p.2) (hadPViolIndex e τ' p) := by
    unfold hadPViolIndex
    rw [dite_eq_left hfail]
    exact (exists_violated_of_reject parityPred
      (hadVParity e τ' p.1 p.2) (triple (τ' (HadGVar.ZP e (p.1, p.2))))
      (by
        rw [parityPred_hadVParity]
        exact hfail)).choose_spec
  exact hadPEdge_unsat_of_gadgetCheck_violated e p.1 p.2 (hadPViolIndex e τ' p) τ' hviol

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The chosen Hadamard-source parity edge lies in `hadPEdges`. -/
theorem hadPChosenEdge_mem (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8))
    (p : Fin (sHadE S) × LongCodeInput (sHadE S)) :
    hadPChosenEdge e τ' p ∈ hadPEdges e := by
  rw [hadPEdges, Multiset.mem_map]
  exact ⟨(p, hadPViolIndex e τ' p), Finset.mem_univ _, rfl⟩

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Parity-branch count bound: the number of pairs `(i, f)` failing the parity check is at
most the number of unsatisfied edges among `hadPEdges e`. -/
theorem hadPEdges_unsat_ge (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    (Finset.univ.filter (fun p : Fin (sHadE S) × LongCodeInput (sHadE S) =>
        parityCheck (hadSigmaE e τ') (hadAedge e τ') p.1 p.2 = false)).card ≤
      Multiset.card ((hadPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  classical
  set img : Multiset (ConstraintEdge (HadGVar V S) (Fin 8)) :=
    (hadPFailFinset e τ').val.map (hadPChosenEdge e τ') with himg
  have hnodup : img.Nodup := by
    rw [himg]
    exact (hadPFailFinset e τ').nodup.map (hadPChosenEdge_injective e τ')
  have hmem : ∀ f ∈ img, f ∈ (hadPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f) := by
    intro f hf
    rw [himg, Multiset.mem_map] at hf
    obtain ⟨p, hpmem, hpe⟩ := hf
    have hpmem' : p ∈ hadPFailFinset e τ' := Finset.mem_val.mp hpmem
    subst hpe
    rw [Multiset.mem_filter]
    exact ⟨hadPChosenEdge_mem e τ' p, hadPChosenEdge_unsat e τ' hpmem'⟩
  have hle : img ≤ (hadPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f) :=
    Multiset.le_iff_count.mpr (fun f => by
      by_cases hf : f ∈ img
      · rw [Multiset.count_eq_one_of_mem hnodup hf]
        exact Multiset.count_pos.mpr (hmem f hf)
      · rw [Multiset.count_eq_zero.mpr hf]
        exact Nat.zero_le _)
  have hcard := Multiset.card_le_card hle
  have himgcard : Multiset.card img =
      (Finset.univ.filter (fun p : Fin (sHadE S) × LongCodeInput (sHadE S) =>
        parityCheck (hadSigmaE e τ') (hadAedge e τ') p.1 p.2 = false)).card := by
    rw [himg, Multiset.card_map, ← Finset.card_def]
    rfl
  rw [← himgcard]
  exact hcard

/-! ### Hadamard-source gadget unsat-count split and witness edge -/

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The Hadamard-source gadget's unsat-count splits by branch. -/
theorem hadGadgetGraph_unsatCount_split (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    (hadGadgetGraph e).unsatCount τ' =
      Multiset.card ((hadTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) +
      Multiset.card ((hadPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) +
      Multiset.card (({hadWEdge e} : Multiset _).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges hadGadgetGraph
  rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_add, Multiset.card_add]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The Hadamard-source witness edge is satisfiable exactly when the source
relation is nonempty. -/
theorem hadWEdge_sat_iff (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    SatisfiesEdge τ' (hadWEdge e) ↔ e.rel.Nonempty := by
  unfold SatisfiesEdge hadWEdge
  by_cases h : e.rel.Nonempty <;> simp [h]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Empty source relations force at least one violated Hadamard-source witness
edge. -/
theorem one_le_hadGadgetGraph_unsatCount_of_rel_empty (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (hempty : e.rel = ∅) :
    1 ≤ (hadGadgetGraph e).unsatCount τ' := by
  rw [hadGadgetGraph_unsatCount_split]
  have hwfail : ¬ SatisfiesEdge τ' (hadWEdge e) := by
    rw [hadWEdge_sat_iff]
    rw [hempty]
    simp
  have : ({hadWEdge e} : Multiset _).filter (fun f => ¬ SatisfiesEdge τ' f) = {hadWEdge e} := by
    rw [Multiset.filter_eq_self]
    intro a ha
    rw [Multiset.mem_singleton] at ha
    subst ha
    exact hwfail
  rw [this, Multiset.card_singleton]
  omega

end LongCode
end
end PCP.Dinur
