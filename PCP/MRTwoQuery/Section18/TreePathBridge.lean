import PCP.MRTwoQuery.TreePath
import PCP.LinearAlgebra.LinearFunctionalAgreement
import Probability.Events.Averaging

/-!
# Tree-path game for the Hadamard linear code (Lemma 18.1)

This module instantiates the Section 17 `TreePathGame` (`PCP.MRTwoQuery.TreePath`) with the
*Hadamard linear code* over a finite field `K`: positions are vectors `x ∈ V`, the range is the
dual `V →ₗ[K] K`, and the encoding is evaluation `g ↦ g x`.  Its relative distance is the
finite-field fact that two distinct linear functionals agree on a `1/|K|` fraction of `V`
(`PCP.HadLintest.linearMap_agreement_eventProb_le`), so the game has `epsilon = 1/|K|`.

Consequently the Tree-Path thresholds specialize to
`deltaMin = 2·(1/|K|)^{1/2^d}` and `listMax(δ) = 2/δ^{2^d}`, the quantities the
Lemma 18.1 / Lemma 8.9 composition of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error"
(§18), needs for its list-decoding step, where `K = L` is the Hadamard subfield and the tree is
the outer reader's satisfiability tree of depth `depth_out`.

`hadamardTreePath_listExtraction` applies Proposition 17.2
(`proposition172_treePath_list_extraction`) to this game; it is the list-decoding step of the
Section 18 composition, once the composed satisfiability tree and the induced tree/path
strategies are constructed from the outer reader.  `repeatedHadamardTreePathGame` is the
variant whose positions are the inner left vertices, with the same thresholds
(`repeatedHadamardTreePath_listExtraction`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open PCP.HadLintest

variable (shape : RegularTreeShape)
variable (K V : Type) [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype (V →ₗ[K] K)]

/--
The Tree-Path game whose code is the Hadamard linear code over `K`: positions
`x ∈ V`, range `V →ₗ[K] K`, encoding `g ↦ g x`, and `epsilon = 1/|K|`.

The `relativeDistance` field is the finite-field linear-code
distance `linearMap_agreement_eventProb_le`.
-/
def hadamardTreePathGame : TreePathGame where
  shape := shape
  Position := V
  Symbol := K
  Range := V →ₗ[K] K
  positionFintype := inferInstance
  positionNonempty := inferInstance
  rangeFintype := inferInstance
  encode := fun g x => g x
  epsilon := 1 / (Fintype.card K : ℝ)
  epsilon_pos := by
    have hpos : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  epsilon_lt_one := by
    have h1 : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
    rw [div_lt_one (by linarith)]
    linarith
  relativeDistance := by
    intro g s hgs
    simpa using linearMap_agreement_eventProb_le (K := K) (V := V) hgs

@[simp] theorem hadamardTreePathGame_depth :
    (hadamardTreePathGame shape K V).depth = shape.depth := rfl

@[simp] theorem hadamardTreePathGame_epsilon :
    (hadamardTreePathGame shape K V).epsilon = 1 / (Fintype.card K : ℝ) := rfl

/-- The Tree-Path `δ_min` for the Hadamard game is `2·(1/|K|)^{1/2^depth}`,
matching the `(1/|L|)^{Ω(1)}` term of `lemma181CompositionDeltaMin`. -/
theorem hadamardTreePathGame_deltaMin :
    (hadamardTreePathGame shape K V).deltaMin =
      2 * Real.rpow (1 / (Fintype.card K : ℝ))
            (1 / ((2 ^ shape.depth : ℕ) : ℝ)) := rfl

/-- The Tree-Path list bound for the Hadamard game is `2/δ^{2^depth}`. -/
theorem hadamardTreePathGame_listMax (δ : ℝ) :
    (hadamardTreePathGame shape K V).listMax δ = 2 / δ ^ (2 ^ shape.depth : ℕ) := rfl

/--
**The repeated-position Hadamard Tree-Path game** (the code item of the proof of
Proposition 18.4: the repeated Hadamard code `E : 𝔽 → 𝕃^{|A_in|}` whose coordinates are indexed
by the inner left vertices `a_in`, with position `a_in` reading the Hadamard codeword at the
collapsed coordinate `y(a_in)`).

The position type is an arbitrary nonempty finite `P` (the inner left vertices `A_in`),
equipped with a coordinate map `y : P → V` (the `a_in ↦ y(a_in)` collapse, here the
`L^τ` block of the inner random queried point).  The encoding reads the Hadamard
functional at the collapsed coordinate: `encode g a_in := g (y a_in)`.

The `relativeDistance` (the soundness fact Proposition 17.2 needs) holds
whenever `y` is **fiber-regular** (constant-card fibers): then
`eventProb_{a_in}(g (y a_in) = s (y a_in)) ≤ eventProb_V(g · = s ·) ≤ 1/|K|` via
`Probability.eventProb_comp_le_of_fiber_card_const` composed with the underlying linear-code
distance `linearMap_agreement_eventProb_le`.  A per-`a_in` tree strategy is a
`TreeStrategy` of this game (keyed by `a_in`, not by the collapsed `y`), so the
`C_A`-induced tree prover `𝒯_CA` is well defined here.
-/
def repeatedHadamardTreePathGame
    (P : Type) [Fintype P] [Nonempty P] [DecidableEq P]
    (y : P → V) (d : ℕ)
    (hreg : ∀ v : V, Nat.card {p : P // y p = v} = d) :
    TreePathGame where
  shape := shape
  Position := P
  Symbol := K
  Range := V →ₗ[K] K
  positionFintype := inferInstance
  positionNonempty := inferInstance
  rangeFintype := inferInstance
  encode := fun g a => g (y a)
  epsilon := 1 / (Fintype.card K : ℝ)
  epsilon_pos := by
    have hpos : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  epsilon_lt_one := by
    have h1 : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
    rw [div_lt_one (by linarith)]
    linarith
  relativeDistance := by
    classical
    intro g s hgs
    -- `eventProb_{a:P} (g (y a) = s (y a)) ≤ eventProb_{v:V} (g v = s v) ≤ 1/|K|`.
    refine le_trans ?_ (linearMap_agreement_eventProb_le (K := K) (V := V) hgs)
    refine Probability.eventProb_comp_le_of_fiber_card_const
      (f := y) (P := fun v : V => g v = s v)
      (d := d) ?_
    intro v
    rw [← Nat.card_eq_fintype_card (α := {p : P // y p = v})]
    exact hreg v

/--
**Lemma 18.1 list decoding.**  Proposition 17.2
(`proposition172_treePath_list_extraction`) applied to the Hadamard Tree-Path
game: for `δ ≥ 2·(1/|K|)^{1/2^depth}` with `δ < 1`, every tree/path strategy pair
admits a list of `≤ 2/δ^{2^depth}` node assignments leaving unexplained accept
mass strictly below `δ`.

In the satisfaction step of Lemma 18.1 (Proposition 18.4) the tree is the outer reader's
satisfiability tree and the strategies come from the composed-graph assignments; the lists
give the `l_in*` target-outer assignments.
-/
theorem hadamardTreePath_listExtraction
    {δ : ℝ}
    (hδ : (hadamardTreePathGame shape K V).deltaMin ≤ δ) (hδ1 : δ < 1)
    (T : (hadamardTreePathGame shape K V).TreeStrategy)
    (P : (hadamardTreePathGame shape K V).PathStrategy) :
    ∃ assignments : List (hadamardTreePathGame shape K V).NodeAssignment,
      (assignments.length : ℝ) ≤ (hadamardTreePathGame shape K V).listMax δ ∧
        (hadamardTreePathGame shape K V).unexplainedAcceptProbability T P assignments < δ :=
  proposition172_treePath_list_extraction (hadamardTreePathGame shape K V) hδ hδ1 T P

@[simp] theorem repeatedHadamardTreePathGame_depth
    (P : Type) [Fintype P] [Nonempty P] [DecidableEq P] (y : P → V)
    (d : ℕ) (hreg : ∀ v : V, Nat.card {p : P // y p = v} = d) :
    (repeatedHadamardTreePathGame shape K V P y d hreg).depth = shape.depth := rfl

@[simp] theorem repeatedHadamardTreePathGame_epsilon
    (P : Type) [Fintype P] [Nonempty P] [DecidableEq P] (y : P → V)
    (d : ℕ) (hreg : ∀ v : V, Nat.card {p : P // y p = v} = d) :
    (repeatedHadamardTreePathGame shape K V P y d hreg).epsilon = 1 / (Fintype.card K : ℝ) := rfl

/-- The repeated-position Hadamard game has the same `δ_min` as the plain Hadamard game
(both depend only on `epsilon = 1/|K|` and `depth`), so the satisfaction-step thresholds
are unchanged by switching the position from `V` to the inner left vertices `A_in`. -/
theorem repeatedHadamardTreePathGame_deltaMin
    (P : Type) [Fintype P] [Nonempty P] [DecidableEq P] (y : P → V)
    (d : ℕ) (hreg : ∀ v : V, Nat.card {p : P // y p = v} = d) :
    (repeatedHadamardTreePathGame shape K V P y d hreg).deltaMin =
      2 * Real.rpow (1 / (Fintype.card K : ℝ))
            (1 / ((2 ^ shape.depth : ℕ) : ℝ)) := rfl

/-- The repeated-position Hadamard game has the same list bound `2/δ^{2^depth}`. -/
theorem repeatedHadamardTreePathGame_listMax
    (P : Type) [Fintype P] [Nonempty P] [DecidableEq P] (y : P → V)
    (d : ℕ) (hreg : ∀ v : V, Nat.card {p : P // y p = v} = d)
    (δ : ℝ) :
    (repeatedHadamardTreePathGame shape K V P y d hreg).listMax δ
      = 2 / δ ^ (2 ^ shape.depth : ℕ) := rfl

/-- **Repeated-position list decoding.**  Proposition 17.2 applied to the
repeated-position Hadamard Tree-Path game, with the inner left vertices `A_in` as the
encoding positions.  The §18 satisfaction step uses it for the
`C_A`-induced tree strategy `𝒯_CA`, which is a `TreeStrategy` of this game
(keyed by `a_in`).  The bound is identical to `hadamardTreePath_listExtraction`. -/
theorem repeatedHadamardTreePath_listExtraction
    (P : Type) [Fintype P] [Nonempty P] [DecidableEq P] (y : P → V)
    (d : ℕ) (hreg : ∀ v : V, Nat.card {p : P // y p = v} = d)
    {δ : ℝ}
    (hδ : (repeatedHadamardTreePathGame shape K V P y d hreg).deltaMin ≤ δ) (hδ1 : δ < 1)
    (T : (repeatedHadamardTreePathGame shape K V P y d hreg).TreeStrategy)
    (Pstrat : (repeatedHadamardTreePathGame shape K V P y d hreg).PathStrategy) :
    ∃ assignments : List (repeatedHadamardTreePathGame shape K V P y d hreg).NodeAssignment,
      (assignments.length : ℝ)
          ≤ (repeatedHadamardTreePathGame shape K V P y d hreg).listMax δ ∧
        (repeatedHadamardTreePathGame shape K V P y d hreg).unexplainedAcceptProbability
          T Pstrat assignments < δ :=
  proposition172_treePath_list_extraction
    (repeatedHadamardTreePathGame shape K V P y d hreg) hδ hδ1 T Pstrat

end

end
end PCP.MRTwoQuery
