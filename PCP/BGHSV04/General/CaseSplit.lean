import PCP.BGHSV04.General.AllGoodInput
import PCP.BGHSV04.Common.AllGood.TableSelection
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# The Lemma 8.8 alternatives at general ambient dimension

Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan splits a proof of a far input into cases
according to which test rejects it.  `PCP.BGHSV04.Common.CaseSplit` states this five-way split at
ambient dimension one, for the flattened binary proof.  This file proves its field-level content
at general `m`: for field-valued assignment and constraint tables, one of

* some table is far from the low-degree code (the Low-Degree Test case),
* the terminal (Identity Test) alternative,
* the Zero-Propagation alternative,
* the Edge-Consistency alternative, or
* the input-farness alternative

holds (`blockedGeneral_tables_lowDegree_or_fourWay`), the all-good case being impossible by
`blockedGeneral_correctedTables_allGood_input_impossible`.

The corrected tables come from `lowDegreeAlternative_or_correctedTables`, which holds at every
ambient dimension.  In the all-good case the Lemma-6.15 ladder is run on the layer-conjugated
stage family of Equations (5)--(7), and the raw stage-zero Edge identity then gives the legal
assignment.

Everything here concerns field-valued tables.  The binary proof-oracle part of
`commonTwoIndex_binaryProof_invalid_or_fiveWay` (the case of malformed symbols, and the transfer of
the low-degree case to a lower bound on the weighted query distance) is not part of this file.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

variable {padCount : ℕ} [Fact (17 ≤ padCount)]

/-! ## The four alternatives at ambient dimension `m` -/

/-- The Identity-Test alternative at general `m`: some terminal constraint polynomial is close to
its table and yet not identically zero. -/
def generalTerminalAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m l : ℕ} (ε : ℝ)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F) : Prop :=
  ∃ i b,
    relativeDistance (constraint i (Fin.last m) b)
      (fun x => MvPolynomial.eval x (P i (Fin.last m) b)) ≤ 8 * ε ∧
    ∃ x, MvPolynomial.eval x (P i (Fin.last m) b) ≠ 0

/-- The Zero-Propagation alternative at general `m`: for some `i`, `j`, `b` the consecutive stages
`j` and `j + 1` are both `8ε`-close to their tables, and their layer conjugates
(`layerConjugatedPolynomial`) fail Equation (4) at the interpolation nodes `H`.  This is the
Equation-(7) form that the verifier's Zero-Propagation test checks. -/
def generalZeroAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f) (ε : ℝ)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F) : Prop :=
  ∃ i j b,
    relativeDistance (constraint i j.succ b)
      (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
    relativeDistance (constraint i j.castSucc b)
      (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
    ¬ zeroPropagationEquation (structuredHNodes basis hhf) j
      (fun x => MvPolynomial.eval x
        (layerConjugatedPolynomial h i (P i j.castSucc b)))
      (fun x => MvPolynomial.eval x
        (layerConjugatedPolynomial h i (P i j.succ b)))

/-- The Edge-Consistency alternative at general `m`: for some layer `i`, the two stage-zero
constraint polynomials and the assignment polynomials of `i` and of its successor layer are all
`8ε`-close to their tables, and yet Equation (3) (`(P i 0 0, P i 0 1) = edgeTarget i`) fails at
some point. -/
def generalEdgeAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m l : ℕ}
    (ε : ℝ) (hl : 0 < l)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (A : Fin l → MvPolynomial (Fin m) F)
    (P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F)
    (edgeTarget : Fin l → (Fin m → F) → F × F) : Prop :=
  ∃ i,
    relativeDistance (constraint i 0 0)
      (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
    relativeDistance (constraint i 0 1)
      (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
    relativeDistance (assignment i)
      (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
    relativeDistance (assignment (wrappedDeBruijnLayerSuccessor hl i))
      (fun x => MvPolynomial.eval x
        (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ 8 * ε ∧
    ¬ ∀ x,
      (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) = edgeTarget i x

/-- The general-`m` Edge target: the right-hand side of Equation (3), computed from the corrected
assignment polynomials `A` and the blocked canonical gate table of the padded circuit. -/
def blockedGeneralEdgeTarget
    {n f m h : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hh : 0 < h)
    (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F) :
    Fin (5 * RouteDimension (padTranslatedCircuitOf X padCount)) →
      (Fin m → F) → F × F :=
  fun i x =>
    structuredASConstraintValue basis hh4 hhf hm hh (padTranslatedCircuitOf_layerPos X padCount)
      (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
        (constantGateRule (F := F)))
      (structuredGateInterpolants basis hhf
        (canonicalConstantGateNodesOf hGateCard)
        (canonicalConstantGateTableBlocked
          (padTranslatedCircuitOf X padCount) hmh
          (padTranslatedCircuitOf_routeDimension_ge_five X padCount)))
      (fun j => A j) i x

/-- The input-farness alternative at general `m`: the bits read from basis coordinate `2` of the
layer-zero corrected assignment polynomial at the input nodes are `δ`-far from the implicit input
`W`. -/
def blockedGeneralInputFar
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {n f m h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f)
    (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (W : ImplicitInput n 1) (δ : ℝ)
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F) : Prop :=
  δ ≤ relativeDistance W (fun i : Fin n =>
    if zmodTwoToBool
        (basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hhf
              (twoIndexInputGridBlocked
                (padTranslatedCircuitOf X padCount) hmh
                (padTranslatedCircuitOf_oneInputNodePerVar X padCount) i q))
            (A ⟨0, by
              have hDpos := padTranslatedCircuitOf_routeDimension_pos X padCount
              omega⟩))
          ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
    then 1 else 0)

/-! ## The split -/

set_option maxHeartbeats 5000000 in
/-- **The general-`m` four-way alternative split.**

Let the input be `δ`-far from the Circuit Value language.  Given corrected polynomial tables `A`,
`P` that are `8ε`-close to the given tables, at least one of the terminal, Zero-Propagation, Edge
or input-farness alternatives holds.  The case where none holds is impossible by
`blockedGeneral_correctedTables_allGood_input_impossible`. -/
theorem blockedGeneral_correctedTables_fourWay
    {n f m h : ℕ} {ε : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hh : 0 < h)
    (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (assignment : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → (Fin m → F) → F)
    (constraint : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → Fin (m + 1) → Fin 2 →
      (Fin m → F) → F)
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F)
    (P : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → Fin (m + 1) → Fin 2 →
      MvPolynomial (Fin m) F)
    (hcloseA : ∀ i,
      relativeDistance (assignment i)
        (fun x => MvPolynomial.eval x (A i)) < 8 * ε)
    (hcloseP : ∀ i j b,
      relativeDistance (constraint i j b)
        (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) :
    generalTerminalAlternative ε constraint P ∨
      generalZeroAlternative basis hhf ε constraint P ∨
      generalEdgeAlternative ε (padTranslatedCircuitOf_layerPos X padCount) assignment constraint A P
        (blockedGeneralEdgeTarget basis hh4 hhf hm hh X hmh hGateCard A) ∨
      blockedGeneralInputFar basis hh4 hhf X hmh W δ A := by
  classical
  by_cases hidentity : generalTerminalAlternative ε constraint P
  · exact Or.inl hidentity
  by_cases hzero : generalZeroAlternative basis hhf ε constraint P
  · exact Or.inr (Or.inl hzero)
  by_cases hedge : generalEdgeAlternative ε (padTranslatedCircuitOf_layerPos X padCount) assignment constraint A P
      (blockedGeneralEdgeTarget basis hh4 hhf hm hh X hmh hGateCard A)
  · exact Or.inr (Or.inr (Or.inl hedge))
  refine Or.inr (Or.inr (Or.inr ?_))
  by_contra hnot
  exact blockedGeneral_correctedTables_allGood_input_impossible
    (ε := 8 * ε) basis hh4 hhf hm hh X hmh hGateCard W δ hn hfar
    assignment constraint A P hcloseA hcloseP
    (by simpa [generalTerminalAlternative] using hidentity)
    (by simpa [generalZeroAlternative] using hzero)
    (by
      simpa only [generalEdgeAlternative, blockedGeneralEdgeTarget] using hedge)
    (lt_of_not_ge (by simpa [blockedGeneralInputFar] using hnot))

set_option maxHeartbeats 5000000 in
/-- **The general-`m` low-degree/alternative split.**

The general-`m` analogue of the field-level content of
`commonTwoIndex_binaryProof_invalid_or_fiveWay`.  For an input `δ`-far from the Circuit Value
language, either some assignment or constraint table is at distance at least `8ε` from the
polynomials of the allowed degree, or there are corrected polynomial tables of those degrees,
`8ε`-close to the given ones, for which one of the four alternatives of
`blockedGeneral_correctedTables_fourWay` holds. -/
theorem blockedGeneral_tables_lowDegree_or_fourWay
    {n f m h assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hh : 0 < h)
    (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (assignment : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → (Fin m → F) → F)
    (constraint : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → Fin (m + 1) → Fin 2 →
      (Fin m → F) → F) :
    (∃ i,
      (8 * ε : ℝ) ≤
        distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ assignmentDegree ∧
                v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
    (∃ i j b,
      (8 * ε : ℝ) ≤
        distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ constraintDegree ∧
                v = fun x => MvPolynomial.eval x Q} (constraint i j b)) ∨
    ∃ A : Fin (5 * RouteDimension
        (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F,
      ∃ P : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) → Fin (m + 1) → Fin 2 →
          MvPolynomial (Fin m) F,
        (∀ i, (A i).totalDegree ≤ assignmentDegree) ∧
        (∀ i, relativeDistance (assignment i)
          (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
        (∀ i j b, (P i j b).totalDegree ≤ constraintDegree ∧
          relativeDistance (constraint i j b)
            (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
        (generalTerminalAlternative ε constraint P ∨
          generalZeroAlternative basis hhf ε constraint P ∨
          generalEdgeAlternative ε (padTranslatedCircuitOf_layerPos X padCount) assignment constraint A P
            (blockedGeneralEdgeTarget basis hh4 hhf hm hh X hmh hGateCard A) ∨
          blockedGeneralInputFar basis hh4 hhf X hmh W δ A) := by
  classical
  rcases lowDegreeAlternative_or_correctedTables
      (l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)) (m := m)
      (dA := assignmentDegree) (dP := constraintDegree)
      assignment constraint (ε := ε) with hA | hP | htables
  · exact Or.inl hA
  · exact Or.inr (Or.inl hP)
  · rcases htables with ⟨A, P, hdegreeA, hcloseA, hcloseP⟩
    refine Or.inr (Or.inr ⟨A, P, hdegreeA, hcloseA, hcloseP, ?_⟩)
    exact blockedGeneral_correctedTables_fourWay basis hh4 hhf hm hh X hmh hGateCard W δ hn hfar
      assignment constraint A P hcloseA (fun i j b => (hcloseP i j b).2)

end

end
end PCP.BGHSV04
