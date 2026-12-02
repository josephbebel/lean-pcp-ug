import PCP.Dinur.Composition
import PCP.Dinur.Unsat
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# Concrete inhabitants of `AssignmentTester` (Dinur Lemma 1.8 inner verifier)

`PCP/Dinur/Composition.lean` defines the `AssignmentTester` contract used by
Dinur's composition theorem (Definition 2.2, Lemma 1.8).  This file supplies
two concrete regimes.

`identityTester : AssignmentTester V S V S` maps each edge to its singleton
gadget, so `composeWith identityTester.test G = G`; all contract fields follow
by finite equalities with `β = 1` and `edgeBound = 1`.  It is a degenerate
tester with no alphabet reduction because `S0 = S`.

`DecoderTester` gives a general zero-error regime.  A uniform gadget of size
`k ≥ 1`, a completeness lift, and a total decoder
`dec : Assignment V' S0 → Assignment V S` satisfying the per-edge decoding
condition yield `decoder_unsat_lb`, `decoder_unsat_ub`, and
`DecoderTester.toAssignmentTester` with `β = 1/k`; `identityDecoderTester`
recovers the identity case.  The proofs are finite counting arguments.

The full loop still needs a tester with fixed small output alphabet `S0`
(for example `Bool`), independent of `|S|`.  The corresponding probabilistic
or list-decoding soundness obligation is retained as `TesterSoundness` below;
it is not supplied by the total-decoder regime here.
-/

namespace PCP
namespace Dinur
namespace ConstraintGraph

variable {V S : Type*}
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]

/-! ## The identity tester

The simplest genuine inhabitant: the per-edge gadget is the single-edge constraint
graph carrying exactly the input edge, over the *same* alphabet.  We first prove the
structural identity `composeWith identityTest G = G`, which makes every analytic field
a literal equality. -/

/-- The identity per-edge gadget: send an edge to the one-edge constraint graph
containing exactly that edge. -/
def identityTest (e : ConstraintEdge V S) : ConstraintGraph V S :=
  ⟨{e}⟩

@[simp] theorem identityTest_edges (e : ConstraintEdge V S) :
    (identityTest e).edges = {e} := rfl

/-- **Key structural identity.** Composing with the identity per-edge gadget recovers
the original graph: the multiset union of all one-edge gadgets is the original edge
multiset (`Multiset.bind_singleton`, with `Multiset.map id = id`). -/
@[simp] theorem composeWith_identityTest (G : ConstraintGraph V S) :
    composeWith (identityTest (V := V) (S := S)) G = G := by
  cases G with
  | mk edges =>
    have : edges.bind (fun e => (identityTest e).edges) = edges := by
      simp only [identityTest_edges]
      rw [Multiset.bind_singleton]
      exact Multiset.map_id edges
    show ConstraintGraph.mk _ = ConstraintGraph.mk edges
    rw [this]

/-- The number of edges of the identity gadget is `1`, uniformly. -/
theorem identityTest_numEdges (e : ConstraintEdge V S) :
    (identityTest e).numEdges = 1 := by
  simp [numEdges, identityTest]

/-- If `σ` satisfies the edge `e`, then `σ` (lifted by the identity) satisfies the
whole gadget `identityTest e`, since the gadget's only edge is `e` itself. -/
theorem identityTest_lift_satisfies (σ : Assignment V S) (e : ConstraintEdge V S)
    (h : SatisfiesEdge σ e) : (identityTest e).Satisfies σ := by
  intro f hf
  rw [identityTest_edges, Multiset.mem_singleton] at hf
  subst hf
  exact h

/--
**The identity assignment tester** (`AssignmentTester V S V S`).

A fully honest, `axiom`-clean, `sorry`-free inhabitant of the `AssignmentTester`
contract.  It does *not* reduce the alphabet (`S0 = S`); it is Dinur's trivial
composition `G ∘ I = G`.  Every field holds by a genuine proof:

* `test = identityTest`, `edgeBound = 1` (each gadget has exactly one edge);
* `lift = id`, with completeness from `identityTest_lift_satisfies`;
* `beta = 1`; both `unsat_lb` (`1 · UNSAT G ≤ UNSAT (composeWith test G)`) and
  `unsat_ub` hold because `composeWith test G = G` (so both sides are literally
  equal to `UNSAT G`).

This demonstrates the `AssignmentTester` structure is genuinely inhabitable and that
`composeContractOfTester` is not vacuous. -/
noncomputable def identityTester : AssignmentTester V S V S where
  test := identityTest
  edgeBound := 1
  test_numEdges e := le_of_eq (identityTest_numEdges e)
  lift := id
  lift_satisfies σ e h := identityTest_lift_satisfies σ e h
  beta := 1
  beta_pos := one_pos
  unsat_lb G := by
    rw [composeWith_identityTest, one_mul]
  unsat_ub G := by
    rw [composeWith_identityTest]

/-- The identity tester's composition really is the identity on graphs. -/
@[simp] theorem composeWith_identityTester_test (G : ConstraintGraph V S) :
    composeWith (identityTester (V := V) (S := S)).test G = G :=
  composeWith_identityTest G

/-- The identity tester preserves the unsat-value exactly (Dinur `G ∘ I = G`). -/
theorem identityTester_unsat (G : ConstraintGraph V S) :
    (composeWith (identityTester (V := V) (S := S)).test G).UNSAT = G.UNSAT := by
  rw [composeWith_identityTester_test]

/-! ## A general decoder-based soundness engine (proven, `β = 1/edgeBound`)

The genuinely analytic field of an `AssignmentTester` is `unsat_lb`
(`β · UNSAT G ≤ UNSAT (composeWith test G)`).  There is a clean, *fully provable*
sufficient condition for it that captures every **perfectly sound** (zero-error)
gadget: a total **decoder** `dec : Assignment V' S0 → Assignment V S` with the
per-edge guarantee

> if `τ` satisfies the gadget `test e`, then `dec τ` satisfies the source edge `e`.

From this single property the soundness bound `unsat_lb` holds with the *explicit*
uniform factor `β = 1 / edgeBound`.  The argument is pure counting on the multiset
`bind` underlying `composeWith` (no analysis), and we prove it here once and for all.
Any concrete base PCP whose gadget admits a total decoder (the perfectly-sound case)
plugs straight into `decoderTester` below and gets a genuine `AssignmentTester` with a
named, positive `β` — no `axiom`, no `sorry`.

The chain of inequalities is, for the minimiser `τ` of the composed unsat-fraction:

```
UNSAT G ≤ unsatFracOn G (dec τ)
        = unsatCount G (dec τ) / numEdges G
        ≤ unsatCount (composeWith test G) τ / numEdges G          -- decoder counting
        ≤ edgeBound · (composeWith test G).UNSAT · numEdges G / numEdges G
```

made rigorous below; the key combinatorial step is `decoder_unsatCount_le`. -/

section DecoderSoundness

variable {V' S0 : Type*}
  [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0] [Nonempty S0]

/-- The cardinality of a filtered multiset equals the sum of `0/1` indicators
(`card (filter p s) = ∑_{a ∈ s} [p a]`).  A general counting identity used to turn
`unsatCount` into a map-sum so that per-edge bounds add up. -/
theorem card_filter_eq_sum_indicator {α : Type*} (p : α → Prop) [DecidablePred p]
    (s : Multiset α) :
    Multiset.card (s.filter p) = (s.map (fun a => if p a then 1 else 0)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases h : p a
    · rw [Multiset.filter_cons_of_pos _ h, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, ih, ite_eq_left h]
      omega
    · rw [Multiset.filter_cons_of_neg _ h, Multiset.map_cons, Multiset.sum_cons,
        ih, ite_eq_right h]
      omega

/-- **Per-edge decoder counting bound.**  If satisfying the gadget `test e` forces the
decoded assignment `dec τ` to satisfy `e`, then whenever `dec τ` *fails* `e` the gadget
`test e` has at least one `τ`-unsatisfied edge.  Phrased as a numeric inequality:
the indicator that `dec τ` fails `e` is at most the gadget's `τ`-unsat count. -/
theorem decoder_indicator_le_gadget_unsatCount
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (dec : Assignment V' S0 → Assignment V S)
    (hdec : ∀ (τ : Assignment V' S0) (e : ConstraintEdge V S),
      (test e).Satisfies τ → SatisfiesEdge (dec τ) e)
    (τ : Assignment V' S0) (e : ConstraintEdge V S) :
    (if ¬ SatisfiesEdge (dec τ) e then 1 else 0) ≤ (test e).unsatCount τ := by
  by_cases h : SatisfiesEdge (dec τ) e
  · simp [h]
  · -- `dec τ` fails `e`, so by contraposition `τ` fails the gadget `test e`,
    -- hence the gadget has a `τ`-unsatisfied edge and `unsatCount ≥ 1`.
    have hnotsat : ¬ (test e).Satisfies τ := fun hs => h (hdec τ e hs)
    have : ((test e).unsatEdges τ) ≠ 0 := by
      intro hz
      apply hnotsat
      intro f hf
      by_contra hfail
      have : f ∈ (test e).unsatEdges τ := by
        simp only [unsatEdges, Multiset.mem_filter]
        exact ⟨hf, hfail⟩
      rw [hz] at this
      exact (Multiset.notMem_zero f) this
    have hpos : 0 < (test e).unsatCount τ := by
      rw [unsatCount, Multiset.card_pos]
      exact this
    simp only [h, not_false_iff, ite_eq_left]
    omega

/-- **Decoder counting bound (summed).**  The number of edges of the original graph
`G` that `dec τ` fails is at most the number of edges of the composed graph that `τ`
fails.  Pure multiset counting via `filter`/`bind`. -/
theorem decoder_unsatCount_le
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (dec : Assignment V' S0 → Assignment V S)
    (hdec : ∀ (τ : Assignment V' S0) (e : ConstraintEdge V S),
      (test e).Satisfies τ → SatisfiesEdge (dec τ) e)
    (G : ConstraintGraph V S) (τ : Assignment V' S0) :
    G.unsatCount (dec τ) ≤ (composeWith test G).unsatCount τ := by
  classical
  -- LHS as a sum of indicators over `G.edges`.
  have hLHS : G.unsatCount (dec τ)
      = (G.edges.map (fun e => if ¬ SatisfiesEdge (dec τ) e then 1 else 0)).sum := by
    rw [unsatCount, unsatEdges, card_filter_eq_sum_indicator]
  -- RHS as a sum of per-gadget unsat counts over `G.edges`.
  have hRHS : (composeWith test G).unsatCount τ
      = (G.edges.map (fun e => (test e).unsatCount τ)).sum := by
    rw [unsatCount, unsatEdges, composeWith]
    rw [Multiset.filter_bind, Multiset.card_bind]
    rfl
  rw [hLHS, hRHS]
  -- per-edge: indicator ≤ gadget unsat count, then sum.
  apply Multiset.sum_map_le_sum_map
  intro e _
  exact decoder_indicator_le_gadget_unsatCount test dec hdec τ e

/-- `UNSAT G · |E(G)| ≤ unsatCount G σ` for every assignment `σ` (the unsat-value
lower-bounds the unsat *fraction*, cleared of the denominator).  Handles the edgeless
case (`UNSAT G = 0`) too. -/
theorem UNSAT_mul_numEdges_le_unsatCount (G : ConstraintGraph V S) (σ : Assignment V S) :
    G.UNSAT * (G.numEdges : ℝ) ≤ (G.unsatCount σ : ℝ) := by
  have h := G.UNSAT_le σ
  unfold unsatFracOn at h
  rcases Nat.eq_zero_or_pos G.numEdges with hE | hE
  · -- edgeless: both sides are `0`.
    have hcount : G.unsatCount σ = 0 := by
      have : Multiset.card G.edges = 0 := hE
      rw [Multiset.card_eq_zero] at this
      simp [unsatCount, unsatEdges, this]
    rw [hcount, hE]
    simp
  · have hEpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hE
    rw [le_div_iff₀ hEpos] at h
    exact h

/-- **Decoder soundness, real form.**  Given a total decoder respecting every gadget
(`hdec`), for the composed graph `composeWith test G`,

`UNSAT G · |E(G)| ≤ unsatCount (composeWith test G) τ`  for every `τ`.

Combines `decoder_unsatCount_le` with `UNSAT_mul_numEdges_le_unsatCount`. -/
theorem decoder_UNSAT_mul_le_composed_unsatCount
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (dec : Assignment V' S0 → Assignment V S)
    (hdec : ∀ (τ : Assignment V' S0) (e : ConstraintEdge V S),
      (test e).Satisfies τ → SatisfiesEdge (dec τ) e)
    (G : ConstraintGraph V S) (τ : Assignment V' S0) :
    G.UNSAT * (G.numEdges : ℝ) ≤ ((composeWith test G).unsatCount τ : ℝ) := by
  refine le_trans (UNSAT_mul_numEdges_le_unsatCount G (dec τ)) ?_
  have := decoder_unsatCount_le test dec hdec G τ
  exact_mod_cast this

/-- **Decoder soundness: the `unsat_lb` factor `β = 1/edgeBound`.**

If `test` admits a total decoder `dec` respecting every gadget, and each gadget has at
most `edgeBound ≥ 1` edges, then composition loses at most the factor `1/edgeBound`:

`(1 / edgeBound) · UNSAT G ≤ UNSAT (composeWith test G)`.

This is a fully proven, `axiom`-free, `sorry`-free instance of Dinur's assignment-tester
soundness (Definition 2.2) for the **perfectly-sound (zero-error) gadget** regime. -/
theorem decoder_unsat_lb
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (dec : Assignment V' S0 → Assignment V S)
    (hdec : ∀ (τ : Assignment V' S0) (e : ConstraintEdge V S),
      (test e).Satisfies τ → SatisfiesEdge (dec τ) e)
    (edgeBound : ℕ) (hb : 1 ≤ edgeBound)
    (hbound : ∀ e : ConstraintEdge V S, (test e).numEdges ≤ edgeBound)
    (G : ConstraintGraph V S) :
    (1 / (edgeBound : ℝ)) * G.UNSAT ≤ (composeWith test G).UNSAT := by
  classical
  set H := composeWith test G with hH
  -- Pick the minimiser `τ` of the composed unsat fraction.
  obtain ⟨τ, hτ⟩ := H.exists_unsatFracOn_eq_UNSAT
  have hbpos : (0 : ℝ) < (edgeBound : ℝ) := by exact_mod_cast hb
  -- Numerator bound: `UNSAT G · |E G| ≤ unsatCount H τ`.
  have hnum : G.UNSAT * (G.numEdges : ℝ) ≤ ((H.unsatCount τ : ℝ)) :=
    decoder_UNSAT_mul_le_composed_unsatCount test dec hdec G τ
  -- Denominator bound: `|E H| ≤ edgeBound · |E G|`.
  have hden : (H.numEdges : ℝ) ≤ (edgeBound : ℝ) * (G.numEdges : ℝ) := by
    have hnat : H.numEdges ≤ edgeBound * G.numEdges := by
      rw [hH]
      unfold numEdges composeWith
      rw [Multiset.card_bind]
      refine le_trans (Multiset.sum_le_card_nsmul _ edgeBound ?_) ?_
      · intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨e, _, rfl⟩ := hx
        exact hbound e
      · rw [Multiset.card_map, smul_eq_mul, Nat.mul_comm]
    exact_mod_cast hnat
  -- Assemble: H.UNSAT = unsatCount H τ / |E H| ≥ (UNSAT G · |E G|)/(edgeBound·|E G|).
  rcases Nat.eq_zero_or_pos G.numEdges with hEG | hEG
  · -- edgeless `G`: `UNSAT G = 0`, so LHS = 0 ≤ UNSAT H.
    have hUG : G.UNSAT = 0 := by
      rw [UNSAT_eq_zero_iff_satisfiable]
      refine ⟨fun _ => Classical.arbitrary S, ?_⟩
      intro e he
      have : Multiset.card G.edges = 0 := hEG
      rw [Multiset.card_eq_zero] at this
      rw [this] at he
      exact absurd he (Multiset.notMem_zero e)
    rw [hUG, mul_zero]
    exact H.UNSAT_nonneg
  · have hEGpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hEG
    have hUGnn : 0 ≤ G.UNSAT := G.UNSAT_nonneg
    rcases Nat.eq_zero_or_pos H.numEdges with hEH | hEH
    · -- every gadget is empty: then `unsatCount H τ = 0`, forcing `UNSAT G = 0`.
      have hHcount : H.unsatCount τ = 0 := by
        have : Multiset.card H.edges = 0 := hEH
        rw [Multiset.card_eq_zero] at this
        simp [unsatCount, unsatEdges, this]
      have : G.UNSAT * (G.numEdges : ℝ) ≤ 0 := by
        rw [hHcount] at hnum; exact_mod_cast hnum
      have hUG0 : G.UNSAT = 0 := by
        by_contra hne
        have hUGpos : 0 < G.UNSAT := lt_of_le_of_ne hUGnn (Ne.symm hne)
        have hprod : 0 < G.UNSAT * (G.numEdges : ℝ) := mul_pos hUGpos hEGpos
        exact absurd this (not_le.mpr hprod)
      rw [hUG0, mul_zero]
      exact H.UNSAT_nonneg
    · have hEHpos : (0 : ℝ) < (H.numEdges : ℝ) := by exact_mod_cast hEH
      rw [hτ.symm]  -- goal: (1/edgeBound)*UNSAT G ≤ unsatFracOn H τ
      unfold unsatFracOn
      rw [le_div_iff₀ hEHpos]
      have hcoeff : (0 : ℝ) ≤ (1 / (edgeBound : ℝ)) * G.UNSAT :=
        mul_nonneg (by positivity) hUGnn
      have hbne : (edgeBound : ℝ) ≠ 0 := ne_of_gt hbpos
      calc (1 / (edgeBound : ℝ)) * G.UNSAT * (H.numEdges : ℝ)
          ≤ (1 / (edgeBound : ℝ)) * G.UNSAT * ((edgeBound : ℝ) * (G.numEdges : ℝ)) :=
            mul_le_mul_of_nonneg_left hden hcoeff
        _ = G.UNSAT * (G.numEdges : ℝ) := by
            field_simp
        _ ≤ ((H.unsatCount τ : ℝ)) := hnum

/-! ### The completeness/upper direction (`unsat_ub`) for uniform-gadget testers

If every gadget `test e` has exactly `k` edges and the lift satisfies the completeness
field, then composition does **not** increase the unsat-value:
`(composeWith test G).UNSAT ≤ UNSAT G`.  The argument is again pure counting: for the
minimiser `σ` of `G`, the lift `lift σ` fails at most `k` gadget edges per failed
`G`-edge and `0` per satisfied `G`-edge, while the composed graph has exactly
`k · |E(G)|` edges — so the fractions match up. -/

/-- For a uniform-gadget tester (`(test e).numEdges = k` for all `e`) the composed
graph has exactly `k · |E(G)|` edges. -/
theorem composeWith_numEdges_uniform
    (test : ConstraintEdge V S → ConstraintGraph V' S0) (k : ℕ)
    (hk : ∀ e : ConstraintEdge V S, (test e).numEdges = k)
    (G : ConstraintGraph V S) :
    (composeWith test G).numEdges = k * G.numEdges := by
  unfold numEdges composeWith
  rw [Multiset.card_bind]
  have : (G.edges.map (Multiset.card ∘ fun e => (test e).edges))
      = G.edges.map (fun _ => k) := by
    apply Multiset.map_congr rfl
    intro e _
    show Multiset.card (test e).edges = k
    exact hk e
  rw [this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
  exact Nat.mul_comm _ _

/-- Per-gadget upper bound for the lift: if `σ` satisfies `e` then the lift fails no
gadget edge; otherwise it fails at most `k` of them. -/
theorem lift_gadget_unsatCount_le
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (lift : Assignment V S → Assignment V' S0)
    (hlift : ∀ (σ : Assignment V S) (e : ConstraintEdge V S),
      SatisfiesEdge σ e → (test e).Satisfies (lift σ))
    (k : ℕ) (hk : ∀ e : ConstraintEdge V S, (test e).numEdges = k)
    (σ : Assignment V S) (e : ConstraintEdge V S) :
    (test e).unsatCount (lift σ)
      ≤ k * (if ¬ SatisfiesEdge σ e then 1 else 0) := by
  by_cases h : SatisfiesEdge σ e
  · -- satisfied edge: lift satisfies the whole gadget, unsat count is 0.
    have : (test e).Satisfies (lift σ) := hlift σ e h
    have hz : (test e).unsatCount (lift σ) = 0 := by
      rw [unsatCount, Multiset.card_eq_zero, unsatEdges, Multiset.filter_eq_nil]
      intro f hf
      exact not_not.mpr (this f hf)
    simp [hz, h]
  · -- failed edge: at most all `k` gadget edges fail.
    have hle : (test e).unsatCount (lift σ) ≤ (test e).numEdges := by
      rw [unsatCount, numEdges, unsatEdges]
      exact Multiset.card_le_card (Multiset.filter_le _ _)
    rw [hk e] at hle
    simp [h]
    exact hle

/-- **Decoder tester upper bound (`unsat_ub`).**  For a uniform-gadget tester with a
completeness lift, `(composeWith test G).UNSAT ≤ G.UNSAT`. -/
theorem decoder_unsat_ub
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (lift : Assignment V S → Assignment V' S0)
    (hlift : ∀ (σ : Assignment V S) (e : ConstraintEdge V S),
      SatisfiesEdge σ e → (test e).Satisfies (lift σ))
    (k : ℕ) (hk : ∀ e : ConstraintEdge V S, (test e).numEdges = k)
    (G : ConstraintGraph V S) :
    (composeWith test G).UNSAT ≤ G.UNSAT := by
  classical
  -- pick the minimiser σ of G's unsat fraction
  obtain ⟨σ, hσ⟩ := G.exists_unsatFracOn_eq_UNSAT
  rw [← hσ]
  refine le_trans ((composeWith test G).UNSAT_le (lift σ)) ?_
  -- now: unsatFracOn (composeWith) (lift σ) ≤ unsatFracOn G σ
  -- count bound: unsatCount (composeWith) (lift σ) ≤ k · unsatCount G σ
  have hcount : (composeWith test G).unsatCount (lift σ) ≤ k * G.unsatCount σ := by
    rw [unsatCount, unsatEdges, composeWith, Multiset.filter_bind, Multiset.card_bind]
    have hbound :
        (G.edges.map (Multiset.card ∘ fun e => Multiset.filter (fun f => ¬ SatisfiesEdge (lift σ) f) (test e).edges)).sum
        ≤ (G.edges.map (fun e => k * (if ¬ SatisfiesEdge σ e then 1 else 0))).sum := by
      apply Multiset.sum_map_le_sum_map
      intro e _
      have := lift_gadget_unsatCount_le test lift hlift k hk σ e
      simpa [unsatCount, unsatEdges] using this
    refine le_trans hbound ?_
    rw [Multiset.sum_map_mul_left]
    apply le_of_eq
    congr 1
    rw [unsatCount, unsatEdges, card_filter_eq_sum_indicator]
  -- edge counts
  have hEcomp : (composeWith test G).numEdges = k * G.numEdges :=
    composeWith_numEdges_uniform test k hk G
  unfold unsatFracOn
  rw [hEcomp]
  rcases Nat.eq_zero_or_pos G.numEdges with hEG | hEG
  · have : Multiset.card G.edges = 0 := hEG
    rw [Multiset.card_eq_zero] at this
    have hc0 : G.unsatCount σ = 0 := by simp [unsatCount, unsatEdges, this]
    have hcc0 : (composeWith test G).unsatCount (lift σ) = 0 := by
      have := hcount; rw [hc0, mul_zero] at this; omega
    rw [hc0, hcc0]
    simp
  · have hEGpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hEG
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- k = 0: composed graph edgeless, fraction 0 ≤ nonneg
      subst hk0
      simp
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hkpos' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
      rw [div_le_div_iff₀ (by positivity) hEGpos]
      have hcountR : ((composeWith test G).unsatCount (lift σ) : ℝ)
          ≤ (k : ℝ) * (G.unsatCount σ : ℝ) := by exact_mod_cast hcount
      calc ((composeWith test G).unsatCount (lift σ) : ℝ) * (G.numEdges : ℝ)
          ≤ ((k : ℝ) * (G.unsatCount σ : ℝ)) * (G.numEdges : ℝ) :=
            mul_le_mul_of_nonneg_right hcountR (by positivity)
        _ = (G.unsatCount σ : ℝ) * ((k * G.numEdges : ℕ) : ℝ) := by push_cast; ring

end DecoderSoundness

/-! ## The `DecoderTester` structure: a fully-proven sound `AssignmentTester`

We package the perfectly-sound (zero-error) gadget regime into a structure
`DecoderTester` that bundles

* a per-edge gadget `test` over a (possibly *fixed, small*) alphabet `S0`;
* a uniform gadget edge-count `k ≥ 1` (so the size blowup is linear and the soundness
  factor `β = 1/k` is positive);
* a completeness `lift` with the per-edge completeness field;
* a total `decoder` with the per-edge decoder field (the zero-error soundness witness).

From these data, **both** Dinur soundness inequalities are *derived theorems*
(`decoder_unsat_lb`, `decoder_unsat_ub`), so `toAssignmentTester` produces a genuine,
`axiom`-free, `sorry`-free `AssignmentTester` with the explicit positive factor
`β = 1/k`.  Any concrete base PCP whose gadget admits a total decoder plugs straight in.

This is the honest general soundness engine: it does *not* fabricate the analytic
content of a long-code reduction (which is genuinely *probabilistic* / list-decoding and
hence does **not** admit a total zero-error decoder); it captures exactly the regime in
which soundness is a finite counting fact, and proves it completely. -/

section DecoderTester

variable (V S V' S0 : Type*)
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0] [Nonempty S0]

/-- A **decoder-equipped, uniform-gadget assignment tester**: a per-edge gadget with a
fixed gadget edge-count `k ≥ 1`, a completeness lift, and a total decoder witnessing
zero-error soundness.  Every analytic field of `AssignmentTester` is *derivable* from
these data (see `toAssignmentTester`). -/
structure DecoderTester where
  /-- The per-edge gadget over the (small) alphabet `S0`. -/
  test : ConstraintEdge V S → ConstraintGraph V' S0
  /-- The uniform gadget edge-count. -/
  k : ℕ
  /-- Each gadget has at least one edge (so `β = 1/k` is positive). -/
  k_pos : 1 ≤ k
  /-- Each gadget has *exactly* `k` edges (uniformity drives both soundness directions). -/
  test_numEdges_eq : ∀ e : ConstraintEdge V S, (test e).numEdges = k
  /-- The completeness lift. -/
  lift : Assignment V S → Assignment V' S0
  /-- Completeness: a satisfying `σ` lifts to a gadget-satisfying assignment. -/
  lift_satisfies : ∀ (σ : Assignment V S) (e : ConstraintEdge V S),
    SatisfiesEdge σ e → (test e).Satisfies (lift σ)
  /-- The total decoder. -/
  decoder : Assignment V' S0 → Assignment V S
  /-- Zero-error soundness: any gadget-satisfying `τ` decodes to an edge-satisfying
  assignment. -/
  decoder_sound : ∀ (τ : Assignment V' S0) (e : ConstraintEdge V S),
    (test e).Satisfies τ → SatisfiesEdge (decoder τ) e

variable {V S V' S0}

/-- **The genuine `AssignmentTester` produced by a `DecoderTester`.**

`β = 1/k > 0`, `edgeBound = k`, and *both* soundness fields are the derived theorems
`decoder_unsat_lb` / `decoder_unsat_ub` — no `axiom`, no `sorry`.  This is a fully
honest inhabitant of the assignment-tester contract whose output alphabet `S0` may be a
*fixed small* alphabet (the genuine alphabet-reduction setting), *provided* the gadget
admits a total decoder. -/
noncomputable def DecoderTester.toAssignmentTester (P : DecoderTester V S V' S0) :
    AssignmentTester V S V' S0 where
  test := P.test
  edgeBound := P.k
  test_numEdges e := le_of_eq (P.test_numEdges_eq e)
  lift := P.lift
  lift_satisfies := P.lift_satisfies
  beta := 1 / (P.k : ℝ)
  beta_pos := by
    have : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
    positivity
  unsat_lb G :=
    decoder_unsat_lb P.test P.decoder P.decoder_sound P.k P.k_pos
      (fun e => le_of_eq (P.test_numEdges_eq e)) G
  unsat_ub G :=
    decoder_unsat_ub P.test P.lift P.lift_satisfies P.k P.test_numEdges_eq G

@[simp] theorem DecoderTester.toAssignmentTester_beta (P : DecoderTester V S V' S0) :
    P.toAssignmentTester.beta = 1 / (P.k : ℝ) := rfl

/-! ### Example: the identity tester is a `DecoderTester` (with `k = 1`, `β = 1`)

A `sorry`-free sanity check that the framework subsumes the trivial inhabitant and that
the derived `β = 1/k` matches the hand-proved `β = 1` of `identityTester`. -/

/-- The identity gadget, lift and decoder package into a `DecoderTester` with `k = 1`. -/
noncomputable def identityDecoderTester : DecoderTester V S V S where
  test := identityTest
  k := 1
  k_pos := le_refl 1
  test_numEdges_eq := identityTest_numEdges
  lift := id
  lift_satisfies := identityTest_lift_satisfies
  decoder := id
  decoder_sound τ e h := by
    -- `id τ` satisfies `e` because the gadget's only edge is `e` and `τ` satisfies it.
    have : SatisfiesEdge τ e := by
      apply h
      rw [identityTest_edges]
      exact Multiset.mem_singleton.mpr rfl
    exact this

/-- The `DecoderTester`-derived identity tester has soundness factor `β = 1/1 = 1`. -/
theorem identityDecoderTester_beta :
    (identityDecoderTester (V := V) (S := S)).toAssignmentTester.beta = 1 := by
  simp [identityDecoderTester]

end DecoderTester

/-! ## Fixed-alphabet tester soundness

Alphabet reduction requires a fixed output alphabet `S0`, such as `Bool`,
independent of the input alphabet `S`. `TesterSoundness` below names the bound
`β * UNSAT G ≤ UNSAT (composeWith test G)` uniformly over input graphs.
It is a predicate on a candidate gadget, not a construction of that gadget.

A fixed-code construction on vertices `V × Fin k` must decode arbitrary,
possibly non-codeword bit assignments into near-satisfying source assignments.
Checking `rel ⊆ S × S` with binary constraints also requires auxiliary proof
vertices. This probabilistic decoding obligation is not supplied by the
zero-error total-decoder theorem above. The missing result is a concrete
fixed-alphabet `test`, with completeness, a uniform size bound, and
`TesterSoundness test β` for uniform `β > 0`.

Query/proof-position verifiers, such as those in `DHK/`, use a different model
from Dinur's `ConstraintGraph`; reusing their analysis would also require a
conversion preserving these gadget and soundness properties. -/

/-- The **soundness obligation** for a candidate fixed-alphabet tester
`test : ConstraintEdge V S → ConstraintGraph V' S0` with factor `β`: composition loses
at most the factor `β` in the unsat-value, uniformly over all input graphs.  This is
the genuine analytic content of Dinur Lemma 1.8 / Definition 2.2 soundness.  Building a
concrete `test` over a *fixed* `S0` together with a proof of `TesterSoundness` is the
remaining base-PCP work (see the module docstring). -/
def TesterSoundness {V' S0 : Type*} [Fintype V'] [DecidableEq V']
    [Fintype S0] [DecidableEq S0] [Nonempty S0]
    (test : ConstraintEdge V S → ConstraintGraph V' S0) (β : ℝ) : Prop :=
  0 < β ∧ ∀ G : ConstraintGraph V S, β * G.UNSAT ≤ (composeWith test G).UNSAT

/-- The identity tester satisfies its own soundness obligation with `β = 1`
(a `sorry`-free sanity check that `TesterSoundness` is the right shape and is
genuinely satisfiable). -/
theorem identityTest_testerSoundness :
    TesterSoundness (identityTest (V := V) (S := S)) 1 := by
  refine ⟨one_pos, fun G => ?_⟩
  rw [composeWith_identityTest, one_mul]

end ConstraintGraph
end Dinur
end PCP
