import PCP.Dinur.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A list-decoding assignment tester for alphabet reduction

This file develops the soundness reduction for the alphabet-reducing inner assignment tester of
Lemma 1.8 of Dinur, *The PCP theorem by gap amplification* (the long-code regime). An
`AssignmentTester` (`PCP.Dinur.Composition`) takes its soundness lower bound

  `β · UNSAT(G) ≤ UNSAT(G ∘ P)`                                          (LB)

as the field `unsat_lb`. For a long-code tester, (LB) follows from a per-gadget
list-decoding rejection bound: if the decoded value of the proof on a gadget's input fails the
source constraint, then the gadget rejects a `β`-fraction of its internal checks.

## Main definitions and results

* `ListDecoderTester`: a tester with a completeness lift (`lift`/`lift_satisfies`), a decoder
  `decode : Assignment V' S0 → Assignment V S`, a uniform gadget size `gadgetEdges`, and the
  per-gadget rejection bound `reject_lb`.
* `ListDecoderTester.listDecoder_unsat_lb`: (LB) for `composeWith test G`, derived from
  `reject_lb`; `listDecoder_unsat_ub` is the bound `UNSAT(G ∘ P) ≤ UNSAT(G)`.
* `ListDecoderTester.toAssignmentTester`: the corresponding `AssignmentTester`, which can be
  passed to `compose` and `ComposeContract`.
* `LongCodeRejectionBound`: the rejection bound `reject_lb` as a standalone predicate, and
  `listDecoderTesterOfRejectionBound`, the tester built from it.

`gadget_reject_lb` (in `PCP.Dinur.LongCode.AssignmentTester`) proves `LongCodeRejectionBound`
for Dinur's long-code gadget over a fixed source alphabet, using Appendix B and
Proposition 7.3; its rejection constant `betaS` is positive but not uniform in the long-code
dimension. The uniform constant-rejection form of Theorem 5.1 / Lemma 1.8 is not proved here.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

variable {V S V' S0 : Type*}

/-! ### Edge-count bookkeeping for a raw per-edge gadget

We first prove the two exact identities that turn the multiset-`bind`
construction `composeWith test G` into a weighted average:

* `unsatCount (composeWith test G) τ' = ∑_{e ∈ G.edges} unsatCount (test e) τ'`;
* `numEdges  (composeWith test G)     = ∑_{e ∈ G.edges} numEdges  (test e)`.

These are `Multiset.bind`/`filter_bind` facts. -/

variable [DecidableEq S0]

/-- The unsatisfied-edge multiset of `composeWith test G` is the `bind` of the
per-gadget unsatisfied-edge multisets. -/
theorem unsatEdges_composeWith
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) (τ' : Assignment V' S0) :
    (composeWith test G).unsatEdges τ' =
      G.edges.bind (fun e => (test e).unsatEdges τ') := by
  unfold unsatEdges composeWith
  simpa using Multiset.filter_bind G.edges (fun e => (test e).edges)
    (fun f => ¬ SatisfiesEdge τ' f)

/-- The composed unsat-count is the sum of per-gadget unsat-counts. -/
theorem unsatCount_composeWith
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) (τ' : Assignment V' S0) :
    ((composeWith test G).unsatCount τ' : ℝ) =
      (Multiset.map (fun e => ((test e).unsatCount τ' : ℝ)) G.edges).sum := by
  unfold unsatCount
  rw [unsatEdges_composeWith, Multiset.card_bind, Nat.cast_multiset_sum,
    Multiset.map_map]
  rfl

omit [DecidableEq S0] in
/-- The composed edge-count is the sum of per-gadget edge-counts. -/
theorem numEdges_composeWith
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) :
    ((composeWith test G).numEdges : ℝ) =
      (Multiset.map (fun e => ((test e).numEdges : ℝ)) G.edges).sum := by
  unfold numEdges composeWith
  rw [Multiset.card_bind, Nat.cast_multiset_sum, Multiset.map_map]
  rfl

/-! ### A real-valued indicator sum identity

`∑_{e ∈ s} (if ¬ Sat σ e then (1:ℝ) else 0) = (unsatCount restricted to s)`.
We phrase it over a raw multiset so it applies to `G.edges`. -/

variable [DecidableEq S]

/-- The sum over a multiset of edges of the `{0,1}` "is-unsatisfied" indicator
equals the cardinality of the filtered unsatisfied submultiset, cast to `ℝ`. -/
theorem sum_unsat_indicator (s : Multiset (ConstraintEdge V S)) (σ : Assignment V S) :
    (Multiset.map (fun e => if ¬ SatisfiesEdge σ e then (1 : ℝ) else 0) s).sum =
      ((s.filter (fun e => ¬ SatisfiesEdge σ e)).card : ℝ) := by
  classical
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      by_cases h : ¬ SatisfiesEdge σ a
      · rw [Multiset.filter_cons_of_pos s h, Multiset.card_cons, ite_eq_left h]
        push_cast
        ring
      · rw [Multiset.filter_cons_of_neg s h, ite_eq_right h, zero_add]

/-! ### The list-decoding assignment tester

The completeness fields are those of `AssignmentTester`. The soundness bound is
derived from a per-gadget rejection field `reject_lb` instead of being
the field `unsat_lb`. -/

variable [Fintype V] [DecidableEq V] [Fintype S] [Nonempty S]
  [Fintype V'] [DecidableEq V'] [Fintype S0] [Nonempty S0]

/--
**List-decoding assignment tester** (the probabilistic / long-code regime of
Dinur Lemma 1.8 / PCP-of-proximity, Definition 2.2).

It is a per-edge gadget for `composeWith` whose soundness is reduced to a
per-gadget rejection bound rather than assumed globally:

* `test`/`edgeBound`/`test_numEdges` — the gadget and the uniform output-size
  bound (as in `AssignmentTester`);
* `gadgetEdges`/`gadgetEdges_pos`/`test_numEdges_eq` — every gadget has the same
  positive number of internal checks (a fixed long-code tester has a constant
  gadget size, independent of the edge);
* `lift`/`lift_satisfies` — the completeness lift (Definition 2.2 completeness);
* `decode` — the **list-decoder**: from a small-alphabet proof it reads off a
  large-alphabet assignment (decode the nearest codeword on each block);
* `beta`/`beta_pos` — the soundness factor `β₃ > 0`;
* `reject_lb` — the soundness input: for every proof `τ'` and
  every source edge `e`, if the *decoded* assignment fails `e` then the gadget
  `test e` rejects at least a `β`-fraction of its `gadgetEdges` checks. This is
  the long-code/Hadamard list-decoding rejection bound.

From these fields the soundness lower bound (LB) is proved below
(`listDecoder_unsat_lb`), and the tester is turned into an
`AssignmentTester` (`toAssignmentTester`). -/
structure ListDecoderTester (V S V' S0 : Type*)
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0] [Nonempty S0] where
  /-- The per-edge gadget over the small alphabet `S0`. -/
  test : ConstraintEdge V S → ConstraintGraph V' S0
  /-- The uniform (positive, constant) number of internal checks per gadget. -/
  gadgetEdges : ℕ
  /-- A fixed long-code tester has positive constant gadget size. -/
  gadgetEdges_pos : 0 < gadgetEdges
  /-- Every gadget has exactly `gadgetEdges` internal checks. -/
  test_numEdges_eq : ∀ e : ConstraintEdge V S, (test e).numEdges = gadgetEdges
  /-- The completeness lift (Definition 2.2 completeness). -/
  lift : Assignment V S → Assignment V' S0
  /-- Completeness: a satisfying `σ` lifts to a proof satisfying the gadget. -/
  lift_satisfies : ∀ (σ : Assignment V S) (e : ConstraintEdge V S),
    SatisfiesEdge σ e → (test e).Satisfies (lift σ)
  /-- The list-decoder: read a large-alphabet assignment off a small proof. -/
  decode : Assignment V' S0 → Assignment V S
  /-- The soundness factor `β₃`. -/
  beta : ℝ
  /-- `β₃` is positive. -/
  beta_pos : 0 < beta
  /-- The long-code/Hadamard list-decoding rejection bound: if the decoded proof fails the
  source edge `e`, the gadget `test e` rejects at least a `β`-fraction of its `gadgetEdges`
  internal checks. -/
  reject_lb : ∀ (τ' : Assignment V' S0) (e : ConstraintEdge V S),
    ¬ SatisfiesEdge (decode τ') e →
      beta * (gadgetEdges : ℝ) ≤ ((test e).unsatCount τ' : ℝ)

namespace ListDecoderTester

variable (P : ListDecoderTester V S V' S0)

/-- The gadget edge count is uniformly bounded by `gadgetEdges`, so a
`ListDecoderTester` satisfies the size bound of `AssignmentTester`. -/
theorem test_numEdges_le (e : ConstraintEdge V S) :
    (P.test e).numEdges ≤ P.gadgetEdges :=
  le_of_eq (P.test_numEdges_eq e)

/-! #### The reduction: per-gadget rejection ⟹ global soundness lower bound

We compare `unsatFracOn (composeWith P.test G) τ'` against
`β · unsatFracOn G (P.decode τ')`. -/

/-- **Per-gadget pointwise lower bound.** For any proof `τ'` and source edge `e`,
the gadget's real unsat-count is bounded below by `β · gadgetEdges` weighted by
the `{0,1}` indicator of "decoded proof fails `e`". When the decoded proof fails
`e` this is the `reject_lb` field; otherwise the lower bound is `0`. -/
theorem gadget_unsatCount_lb (τ' : Assignment V' S0) (e : ConstraintEdge V S) :
    (beta P) * (gadgetEdges P : ℝ) *
        (if ¬ SatisfiesEdge (P.decode τ') e then (1 : ℝ) else 0) ≤
      ((P.test e).unsatCount τ' : ℝ) := by
  by_cases h : ¬ SatisfiesEdge (P.decode τ') e
  · rw [ite_eq_left h, mul_one]
    exact P.reject_lb τ' e h
  · rw [ite_eq_right h, mul_zero]
    exact_mod_cast Nat.zero_le _

/-- **Summed lower bound.** Summing `gadget_unsatCount_lb` over `G.edges` and
using the exact identities for `unsatCount`/`numEdges` of `composeWith`:
`β · gadgetEdges · (unsatCount G (decode τ')) ≤ unsatCount (composeWith) τ'`. -/
theorem composeWith_unsatCount_lb (G : ConstraintGraph V S) (τ' : Assignment V' S0) :
    (beta P) * (gadgetEdges P : ℝ) * ((G.unsatCount (P.decode τ') : ℝ)) ≤
      ((composeWith P.test G).unsatCount τ' : ℝ) := by
  classical
  rw [unsatCount_composeWith]
  -- rewrite the LHS as a sum of the per-edge lower bounds
  have hsum :
      (beta P) * (gadgetEdges P : ℝ) * ((G.unsatCount (P.decode τ') : ℝ)) =
        (Multiset.map (fun e =>
          (beta P) * (gadgetEdges P : ℝ) *
            (if ¬ SatisfiesEdge (P.decode τ') e then (1 : ℝ) else 0)) G.edges).sum := by
    rw [show (fun e =>
        (beta P) * (gadgetEdges P : ℝ) *
          (if ¬ SatisfiesEdge (P.decode τ') e then (1 : ℝ) else 0)) =
      (fun e => ((beta P) * (gadgetEdges P : ℝ)) *
          (if ¬ SatisfiesEdge (P.decode τ') e then (1 : ℝ) else 0)) from by
        funext e; ring]
    rw [Multiset.sum_map_mul_left]
    rw [sum_unsat_indicator G.edges (P.decode τ')]
    unfold unsatCount unsatEdges
    ring
  rw [hsum]
  exact Multiset.sum_map_le_sum_map _ _ (fun e _ => P.gadget_unsatCount_lb τ' e)

/-- **Soundness lower bound on the unsat *fraction*.** Dividing the count bound
by the (positive, uniform) total gadget edge count gives the clean
`β · unsatFracOn G (decode τ') ≤ unsatFracOn (composeWith) τ'`. -/
theorem composeWith_unsatFracOn_lb (G : ConstraintGraph V S) (τ' : Assignment V' S0)
    (hG : 0 < G.numEdges) :
    (beta P) * G.unsatFracOn (P.decode τ') ≤
      (composeWith P.test G).unsatFracOn τ' := by
  classical
  -- both sides have the same positive denominator gadgetEdges * numEdges G
  have hden : ((composeWith P.test G).numEdges : ℝ) =
      (gadgetEdges P : ℝ) * (G.numEdges : ℝ) := by
    rw [numEdges_composeWith]
    rw [show (fun e => ((P.test e).numEdges : ℝ)) =
        (fun _ : ConstraintEdge V S => (gadgetEdges P : ℝ)) from by
      funext e; rw [P.test_numEdges_eq e]]
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    simp [numEdges, mul_comm]
  have hgpos : (0 : ℝ) < (gadgetEdges P : ℝ) := by exact_mod_cast P.gadgetEdges_pos
  have hGpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hG
  have hdenpos : (0 : ℝ) < ((composeWith P.test G).numEdges : ℝ) := by
    rw [hden]; positivity
  unfold unsatFracOn
  rw [hden]
  -- β * (uc/ne) ≤ ((composeWith).uc) / (ge*ne)
  rw [← mul_div_assoc, div_le_div_iff₀ hGpos (by positivity)]
  have hcount := P.composeWith_unsatCount_lb G τ'
  -- β * uc * (ge*ne) ≤ (composeWith.uc) * ne, using β*ge*uc ≤ composeWith.uc
  have hne : (0 : ℝ) ≤ (G.numEdges : ℝ) := le_of_lt hGpos
  nlinarith [hcount, hne, hgpos.le,
    mul_nonneg (le_of_lt hgpos) hne]

/-- **(LB) — the soundness lower bound of Lemma 1.8**, derived from `reject_lb`:
`β · UNSAT(G) ≤ UNSAT(composeWith P.test G)`. -/
theorem listDecoder_unsat_lb (G : ConstraintGraph V S) :
    (beta P) * G.UNSAT ≤ (composeWith P.test G).UNSAT := by
  classical
  by_cases hG : 0 < G.numEdges
  · -- choose a minimiser τ' of the composed graph; decode it back to V → S
    obtain ⟨τ', hτ'⟩ := (composeWith P.test G).exists_unsatFracOn_eq_UNSAT
    have hstep := P.composeWith_unsatFracOn_lb G τ' hG
    rw [hτ'] at hstep
    -- UNSAT G ≤ unsatFracOn G (decode τ'), and β > 0
    have hUG : G.UNSAT ≤ G.unsatFracOn (P.decode τ') := G.UNSAT_le _
    have hβ : 0 < beta P := P.beta_pos
    calc (beta P) * G.UNSAT
        ≤ (beta P) * G.unsatFracOn (P.decode τ') := by
          exact mul_le_mul_of_nonneg_left hUG (le_of_lt hβ)
      _ ≤ (composeWith P.test G).UNSAT := hstep
  · -- no edges in G: UNSAT G = 0, so the LHS is ≤ 0 ≤ UNSAT (composeWith)
    replace hG := Nat.not_lt.mp hG
    have hG0 : G.numEdges = 0 := Nat.le_zero.mp hG
    have hUG0 : G.UNSAT = 0 := by
      rw [UNSAT_eq_zero_iff_satisfiable]
      refine ⟨Classical.arbitrary _, ?_⟩
      intro e he
      -- no edges, vacuous
      have : G.edges = 0 := by
        have : Multiset.card G.edges = 0 := hG0
        exact Multiset.card_eq_zero.mp this
      rw [this] at he
      exact absurd he (Multiset.notMem_zero e)
    rw [hUG0, mul_zero]
    exact (composeWith P.test G).UNSAT_nonneg

/-- **Soundness upper bound for a lifted assignment.** For every `σ` (and `G` with at least
one edge), `unsatFracOn (G ∘ P) (lift σ) ≤ unsatFracOn G σ`: the composed graph rejects
`lift σ` only inside gadgets of edges that `σ` fails, each contributing at most its
`gadgetEdges` checks. -/
theorem composeWith_unsatFracOn_ub_of_lift (G : ConstraintGraph V S)
    (σ : Assignment V S) (hG : 0 < G.numEdges) :
    (composeWith P.test G).unsatFracOn (P.lift σ) ≤ G.unsatFracOn σ := by
  classical
  -- per-gadget upper bound: gadget unsat count ≤ gadgetEdges, and = 0 when σ sat e
  have hden : ((composeWith P.test G).numEdges : ℝ) =
      (gadgetEdges P : ℝ) * (G.numEdges : ℝ) := by
    rw [numEdges_composeWith]
    rw [show (fun e => ((P.test e).numEdges : ℝ)) =
        (fun _ : ConstraintEdge V S => (gadgetEdges P : ℝ)) from by
      funext e; rw [P.test_numEdges_eq e]]
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    simp [numEdges, mul_comm]
  have hgpos : (0 : ℝ) < (gadgetEdges P : ℝ) := by exact_mod_cast P.gadgetEdges_pos
  have hGpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hG
  -- pointwise: gadget unsat count (lift σ) ≤ gadgetEdges * indicator(σ fails e)
  have hpt : ∀ e ∈ G.edges,
      ((P.test e).unsatCount (P.lift σ) : ℝ) ≤
        (gadgetEdges P : ℝ) * (if ¬ SatisfiesEdge σ e then (1 : ℝ) else 0) := by
    intro e _
    by_cases h : ¬ SatisfiesEdge σ e
    · rw [ite_eq_left h, mul_one]
      have : (P.test e).unsatCount (P.lift σ) ≤ (P.test e).numEdges := by
        unfold unsatCount unsatEdges numEdges
        exact Multiset.card_le_card (Multiset.filter_le _ _)
      calc ((P.test e).unsatCount (P.lift σ) : ℝ)
          ≤ ((P.test e).numEdges : ℝ) := by exact_mod_cast this
        _ = (gadgetEdges P : ℝ) := by rw [P.test_numEdges_eq e]
    · -- σ satisfies e, so lift σ satisfies the gadget, so unsat count = 0
      rw [ite_eq_right h, mul_zero]
      rw [not_not] at h
      have hsat : (P.test e).Satisfies (P.lift σ) := P.lift_satisfies σ e h
      have : (P.test e).unsatCount (P.lift σ) = 0 :=
        ((P.test e).satisfies_iff_unsatCount_eq_zero (P.lift σ)).mp hsat
      simp [this]
  -- sum the pointwise bound
  have hsum :
      ((composeWith P.test G).unsatCount (P.lift σ) : ℝ) ≤
        (gadgetEdges P : ℝ) * (G.unsatCount σ : ℝ) := by
    rw [unsatCount_composeWith]
    have hle := Multiset.sum_map_le_sum_map
      (fun e => ((P.test e).unsatCount (P.lift σ) : ℝ))
      (fun e => (gadgetEdges P : ℝ) * (if ¬ SatisfiesEdge σ e then (1 : ℝ) else 0))
      hpt
    refine hle.trans (le_of_eq ?_)
    rw [Multiset.sum_map_mul_left, sum_unsat_indicator G.edges σ]
    unfold unsatCount unsatEdges
    ring
  rw [unsatFracOn, unsatFracOn, hden, div_le_div_iff₀ (by positivity) hGpos]
  have hmul := mul_le_mul_of_nonneg_right hsum hGpos.le
  nlinarith [hmul, hsum, hGpos.le, hgpos.le]

/-- **(UB) `UNSAT(G ∘ P) ≤ UNSAT(G)`**, proved from the completeness lift. -/
theorem listDecoder_unsat_ub (G : ConstraintGraph V S) :
    (composeWith P.test G).UNSAT ≤ G.UNSAT := by
  classical
  by_cases hG : 0 < G.numEdges
  · obtain ⟨σ, hσ⟩ := G.exists_unsatFracOn_eq_UNSAT
    calc (composeWith P.test G).UNSAT
        ≤ (composeWith P.test G).unsatFracOn (P.lift σ) :=
          (composeWith P.test G).UNSAT_le _
      _ ≤ G.unsatFracOn σ := P.composeWith_unsatFracOn_ub_of_lift G σ hG
      _ = G.UNSAT := hσ
  · -- no edges: UNSAT G = 0 and composeWith also has no edges, so its UNSAT = 0
    replace hG := Nat.not_lt.mp hG
    have hG0 : G.numEdges = 0 := Nat.le_zero.mp hG
    have hUG0 : G.UNSAT = 0 := by
      rw [UNSAT_eq_zero_iff_satisfiable]
      refine ⟨Classical.arbitrary _, fun e he => ?_⟩
      have hz : G.edges = 0 := Multiset.card_eq_zero.mp hG0
      rw [hz] at he; exact absurd he (Multiset.notMem_zero e)
    have hUcomp0 : (composeWith P.test G).UNSAT = 0 := by
      rw [UNSAT_eq_zero_iff_satisfiable]
      refine ⟨Classical.arbitrary _, fun f hf => ?_⟩
      rw [show (composeWith P.test G).edges = G.edges.bind (fun e => (P.test e).edges)
        from rfl] at hf
      rw [Multiset.mem_bind] at hf
      obtain ⟨e, he, _⟩ := hf
      have hz : G.edges = 0 := Multiset.card_eq_zero.mp hG0
      rw [hz] at he; exact absurd he (Multiset.notMem_zero e)
    rw [hUcomp0, hUG0]

/-- A `ListDecoderTester` as an `AssignmentTester`. The soundness fields are
`listDecoder_unsat_lb`/`listDecoder_unsat_ub`, so the tester can be used with
`compose` and `ComposeContract`. -/
def toAssignmentTester : AssignmentTester V S V' S0 where
  test := P.test
  edgeBound := P.gadgetEdges
  test_numEdges := P.test_numEdges_le
  lift := P.lift
  lift_satisfies := P.lift_satisfies
  beta := P.beta
  beta_pos := P.beta_pos
  unsat_lb := P.listDecoder_unsat_lb
  unsat_ub := P.listDecoder_unsat_ub

@[simp] theorem toAssignmentTester_test :
    (P.toAssignmentTester).test = P.test := rfl

@[simp] theorem toAssignmentTester_beta :
    (P.toAssignmentTester).beta = P.beta := rfl

/-- The two-sided Lemma 1.8 bound for `compose G P.toAssignmentTester`:
`0 < β`, `β · UNSAT(G) ≤ UNSAT(G ∘ P)` and `UNSAT(G ∘ P) ≤ UNSAT(G)`, from the per-gadget
`reject_lb`. -/
theorem toAssignmentTester_unsat_bounds (G : ConstraintGraph V S) :
    0 < P.beta ∧
      P.beta * G.UNSAT ≤ (compose G P.toAssignmentTester).UNSAT ∧
      (compose G P.toAssignmentTester).UNSAT ≤ G.UNSAT :=
  ⟨P.beta_pos, P.listDecoder_unsat_lb G, P.listDecoder_unsat_ub G⟩

end ListDecoderTester

/-! ### The rejection bound as a predicate

`LongCodeRejectionBound` isolates the field `reject_lb` as a predicate on the gadget, decoder,
rejection constant and gadget size, and `listDecoderTesterOfRejectionBound` builds a
`ListDecoderTester` (hence an `AssignmentTester`) from it. -/

/--
**The per-gadget list-decoding soundness bound.**
`LongCodeRejectionBound test decode beta gadgetEdges` says: for every proof `τ'` and
source edge `e`, if the decoded assignment fails `e`, the gadget `test e` rejects at
least `β · gadgetEdges` of its checks.

This is the `reject_lb` field as a standalone predicate
(Dinur Definition 2.2 soundness for the base tester). `gadget_reject_lb` in
`PCP.Dinur.LongCode.AssignmentTester` proves it for a fixed source alphabet. -/
def LongCodeRejectionBound
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (decode : Assignment V' S0 → Assignment V S)
    (beta : ℝ) (gadgetEdges : ℕ) : Prop :=
  ∀ (τ' : Assignment V' S0) (e : ConstraintEdge V S),
    ¬ SatisfiesEdge (decode τ') e →
      beta * (gadgetEdges : ℝ) ≤ ((test e).unsatCount τ' : ℝ)

/-- The `ListDecoderTester` with the given gadget, size, lift, decoder and rejection constant,
whose `reject_lb` field is the supplied `LongCodeRejectionBound`. -/
def listDecoderTesterOfRejectionBound
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (gadgetEdges : ℕ) (hpos : 0 < gadgetEdges)
    (htne : ∀ e, (test e).numEdges = gadgetEdges)
    (lift : Assignment V S → Assignment V' S0)
    (hlift : ∀ (σ : Assignment V S) (e : ConstraintEdge V S),
      SatisfiesEdge σ e → (test e).Satisfies (lift σ))
    (decode : Assignment V' S0 → Assignment V S)
    (beta : ℝ) (hβ : 0 < beta)
    (hrej : LongCodeRejectionBound test decode beta gadgetEdges) :
    ListDecoderTester V S V' S0 where
  test := test
  gadgetEdges := gadgetEdges
  gadgetEdges_pos := hpos
  test_numEdges_eq := htne
  lift := lift
  lift_satisfies := hlift
  decode := decode
  beta := beta
  beta_pos := hβ
  reject_lb := hrej

/-- The assembled tester's per-gadget `reject_lb` field is the supplied
`LongCodeRejectionBound`. -/
theorem listDecoderTesterOfRejectionBound_reject_lb
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (gadgetEdges : ℕ) (hpos : 0 < gadgetEdges)
    (htne : ∀ e, (test e).numEdges = gadgetEdges)
    (lift : Assignment V S → Assignment V' S0)
    (hlift : ∀ (σ : Assignment V S) (e : ConstraintEdge V S),
      SatisfiesEdge σ e → (test e).Satisfies (lift σ))
    (decode : Assignment V' S0 → Assignment V S)
    (beta : ℝ) (hβ : 0 < beta)
    (hrej : LongCodeRejectionBound test decode beta gadgetEdges) :
    (listDecoderTesterOfRejectionBound test gadgetEdges hpos htne lift hlift decode beta hβ hrej).reject_lb
      = hrej := rfl

end ConstraintGraph
end
end PCP.Dinur
