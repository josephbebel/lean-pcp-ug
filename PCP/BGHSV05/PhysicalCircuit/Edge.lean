import PCP.BGHSV05.FieldCircuit.Polynomial
import PCP.BGHSV05.PhysicalCircuit.ZeroPropagationFull

/-!
# Decision circuit for the edge-consistency test

The Robust Edge-Consistency Test of §8.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*, reads five field symbols
`w 0, …, w 4` at each point and checks two polynomial equations: `w 0 = p₀(w 2)` and
`w 1 = p₁(g, w 2, w 3, w 4)`, where `g` is the value of the gate polynomial at the point. This file
builds Boolean circuits for these equations on the `F₂`-basis encodings of the five symbols, by
evaluating the two polynomials with field-arithmetic circuits (no truth tables), and conjoins them
over all components `i` and fiber parameters `t` of the bundled verifier's tiled query slots.

## Main results
* `edgeConsistencyLocalSharedCircuit_eval_eq_true_iff`: the local circuit decides the two
  equations.
* `structuredPhysicalEdgeConsistencySharedCircuitTiled_eval_eq_true_iff`: the conjoined circuit
  decides `structuredPhysicalEdgeConsistencyAcceptsTiled`.
* `structuredPhysicalEdgeConsistencySharedCircuitTiled_size_le` and
  `structuredPhysicalEdgeUniformCircuitCost_le_degreeBound`: gate bounds depending only on the
  field width `f` and the total degree of `p₁`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04
open PCP.MRLowDegree

/-- Substitute a fixed field value for the first variable of a multivariate polynomial. -/
noncomputable def mvPolynomialSubstituteFirst
    {F : Type} [Field F] {arity : ℕ}
    (g : F) (p : MvPolynomial (Fin (arity + 1)) F) :
    MvPolynomial (Fin arity) F :=
  MvPolynomial.aeval
    (Fin.cases (MvPolynomial.C g) (fun i => MvPolynomial.X i)) p

/-- Substituting a constant for the first variable cannot increase total degree. -/
theorem mvPolynomialSubstituteFirst_totalDegree_le
    {F : Type} [Field F] {arity : ℕ}
    (g : F) (p : MvPolynomial (Fin (arity + 1)) F) :
    (mvPolynomialSubstituteFirst g p).totalDegree ≤ p.totalDegree := by
  unfold mvPolynomialSubstituteFirst
  apply totalDegree_aeval_le_of_totalDegree_le_one
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem mvPolynomialSubstituteFirst_aeval
    {F : Type} [Field F] {arity : ℕ}
    (g : F) (p : MvPolynomial (Fin (arity + 1)) F)
    (x : Fin arity → F) :
    MvPolynomial.aeval x (mvPolynomialSubstituteFirst g p) =
      MvPolynomial.aeval (Fin.cases g x) p := by
  let φ : MvPolynomial (Fin (arity + 1)) F →ₐ[F]
      MvPolynomial (Fin arity) F :=
    MvPolynomial.aeval
      (Fin.cases (MvPolynomial.C g) (fun i => MvPolynomial.X i))
  let ψ : MvPolynomial (Fin arity) F →ₐ[F] F := MvPolynomial.aeval x
  have hcomp : ψ.comp φ = MvPolynomial.aeval (Fin.cases g x) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [φ, ψ]
    · simp [φ, ψ]
  change ψ (φ p) = _
  exact DFunLike.congr_fun hcomp p

/-- Select the assignment symbol `w 2` as a one-field polynomial input. -/
def edgeAssignmentInputWireCircuit (f : ℕ) :
    SharedBinaryEncoderCircuit (5 * f) (1 * f) :=
  wireCircuit fun p =>
    let ik := finProdFinEquiv.symm p
    finProdFinEquiv ((⟨2, by omega⟩ : Fin 5), ik.2)

/-- Select the bits of the triple `(w 2, w 3, w 4)`, the arguments of the second edge rule after
its first variable is fixed. -/
def edgeLiveTripleInputWireCircuit (f : ℕ) :
    SharedBinaryEncoderCircuit (5 * f) (3 * f) :=
  wireCircuit fun p =>
    let ik := finProdFinEquiv.symm p
    finProdFinEquiv ((⟨ik.1.val + 2, by omega⟩ : Fin 5), ik.2)

theorem edgeAssignmentInputWireCircuit_eval
    {F : Type} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (v : Fin 5 → F) :
    (edgeAssignmentInputWireCircuit f).evalOutputs
        (fun p => fieldBasisBitsEquiv basis (v (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) =
      fun p => fieldBasisBitsEquiv basis (v 2) (finProdFinEquiv.symm p).2 := by
  rw [edgeAssignmentInputWireCircuit, wireCircuit_evalOutputs]
  funext p
  simp

theorem edgeLiveTripleInputWireCircuit_eval
    {F : Type} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (v : Fin 5 → F) :
    (edgeLiveTripleInputWireCircuit f).evalOutputs
        (fun p => fieldBasisBitsEquiv basis (v (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) =
      fun p => fieldBasisBitsEquiv basis
        ((fun j : Fin 3 => v ⟨j.val + 2, by omega⟩)
          (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2 := by
  rw [edgeLiveTripleInputWireCircuit, wireCircuit_evalOutputs]
  funext p
  simp

/-- The circuit computing the encoding of `p(w 2)`, the first edge rule. -/
noncomputable def edgeRuleZeroSharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (p : Polynomial F) :
    SharedBinaryEncoderCircuit (5 * f) f :=
  compose (edgeAssignmentInputWireCircuit f)
    (mvPolynomialSharedCircuit basis (p.toMvPolynomial (0 : Fin 1)))

theorem edgeRuleZeroSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (p : Polynomial F)
    (v : Fin 5 → F) :
    (edgeRuleZeroSharedCircuit basis p).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (v (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis (p.eval (v 2)) := by
  rw [edgeRuleZeroSharedCircuit, compose_evalOutputs,
    edgeAssignmentInputWireCircuit_eval]
  have h := mvPolynomialSharedCircuit_eval basis
    (p.toMvPolynomial (0 : Fin 1)) (fun _ : Fin 1 => v 2)
  simpa using h

theorem edgeRuleZeroSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (p : Polynomial F) :
    (edgeRuleZeroSharedCircuit basis p).size ≤
      fieldTermSumListCircuitCost f
        (mvPolynomialTermList (p.toMvPolynomial (0 : Fin 1))) := by
  rw [edgeRuleZeroSharedCircuit, compose_size,
    edgeAssignmentInputWireCircuit, wireCircuit_size, zero_add]
  exact mvPolynomialSharedCircuit_size_le basis
    (p.toMvPolynomial (0 : Fin 1))

/-- The circuit computing the encoding of `p(g, w 2, w 3, w 4)`, the second edge rule with its
first (gate-value) variable fixed to `g`. -/
noncomputable def edgeRuleOneSharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (g : F) (p : MvPolynomial (Fin 4) F) :
    SharedBinaryEncoderCircuit (5 * f) f :=
  compose (edgeLiveTripleInputWireCircuit f)
    (mvPolynomialSharedCircuit basis
      (mvPolynomialSubstituteFirst (arity := 3) g p))

theorem edgeRuleOneSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (g : F) (p : MvPolynomial (Fin 4) F) (v : Fin 5 → F) :
    (edgeRuleOneSharedCircuit basis g p).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (v (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis
        (MvPolynomial.aeval
          (Fin.cases g (fun j : Fin 3 => v ⟨j.val + 2, by omega⟩)) p) := by
  rw [edgeRuleOneSharedCircuit, compose_evalOutputs,
    edgeLiveTripleInputWireCircuit_eval]
  have h := mvPolynomialSharedCircuit_eval basis
    (mvPolynomialSubstituteFirst (arity := 3) g p)
    (fun j : Fin 3 => v ⟨j.val + 2, by omega⟩)
  rw [mvPolynomialSubstituteFirst_aeval] at h
  exact h

theorem edgeRuleOneSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (g : F) (p : MvPolynomial (Fin 4) F) :
    (edgeRuleOneSharedCircuit basis g p).size ≤
      fieldTermSumListCircuitCost f
        (mvPolynomialTermList
          (mvPolynomialSubstituteFirst (arity := 3) g p)) := by
  rw [edgeRuleOneSharedCircuit, compose_size,
    edgeLiveTripleInputWireCircuit, wireCircuit_size, zero_add]
  exact mvPolynomialSharedCircuit_size_le basis
    (mvPolynomialSubstituteFirst (arity := 3) g p)

/-- The circuit accepting iff two `f`-bit circuits produce the same output on the given input. -/
def fieldCircuitEqualityDecisionSharedCircuit
    {inputs f : ℕ}
    (left right : SharedBinaryEncoderCircuit inputs f) :
    SharedBinaryEncoderCircuit inputs 1 :=
  compose (parallel left right)
    (indexedEqualityDecisionSharedCircuit
      (fun k => Fin.castAdd f k)
      (fun k => Fin.natAdd f k))

theorem fieldCircuitEqualityDecisionSharedCircuit_eval_eq_true_iff
    {inputs f : ℕ}
    (left right : SharedBinaryEncoderCircuit inputs f)
    (x : Fin inputs → Bool) :
    (fieldCircuitEqualityDecisionSharedCircuit left right).evalOutputs x 0 = true ↔
      left.evalOutputs x = right.evalOutputs x := by
  rw [fieldCircuitEqualityDecisionSharedCircuit, compose_evalOutputs,
    indexedEqualityDecisionSharedCircuit_eval_eq_true_iff,
    parallel_evalOutputs]
  constructor
  · intro h
    funext k
    have hk := h k
    rw [Fin.append_left, Fin.append_right] at hk
    exact hk
  · intro h k
    rw [Fin.append_left, Fin.append_right]
    exact congrFun h k

theorem fieldCircuitEqualityDecisionSharedCircuit_size_le
    {inputs f : ℕ}
    (left right : SharedBinaryEncoderCircuit inputs f) :
    (fieldCircuitEqualityDecisionSharedCircuit left right).size ≤
      left.size + right.size + (3 * f + 1) := by
  rw [fieldCircuitEqualityDecisionSharedCircuit, compose_size, parallel_size]
  exact Nat.add_le_add_left
    (indexedEqualityDecisionSharedCircuit_size_le
      (fun k : Fin f => Fin.castAdd f k)
      (fun k : Fin f => Fin.natAdd f k))
    (left.size + right.size)

/-- Require `w 0` to equal the assignment-polynomial value at `w 2`. -/
noncomputable def edgeRuleZeroEqualitySharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (p : Polynomial F) :
    SharedBinaryEncoderCircuit (5 * f) 1 :=
  fieldCircuitEqualityDecisionSharedCircuit
    (fieldVariableWireCircuit 5 f (0 : Fin 5))
    (edgeRuleZeroSharedCircuit basis p)

/-- Require `w 1` to equal `p(g, w 2, w 3, w 4)`. -/
noncomputable def edgeRuleOneEqualitySharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (g : F) (p : MvPolynomial (Fin 4) F) :
    SharedBinaryEncoderCircuit (5 * f) 1 :=
  fieldCircuitEqualityDecisionSharedCircuit
    (fieldVariableWireCircuit 5 f (1 : Fin 5))
    (edgeRuleOneSharedCircuit basis g p)

/-- The local edge circuit on five encoded field symbols: it accepts iff `w 0 = p₀(w 2)` and
`w 1 = p₁(g, w 2, w 3, w 4)`. -/
noncomputable def edgeConsistencyLocalSharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (p₀ : Polynomial F) (g : F) (p₁ : MvPolynomial (Fin 4) F) :
    SharedBinaryEncoderCircuit (5 * f) 1 :=
  compose
    (parallel
      (edgeRuleZeroEqualitySharedCircuit basis p₀)
      (edgeRuleOneEqualitySharedCircuit basis g p₁))
    andGateSharedCircuit

theorem edgeConsistencyLocalSharedCircuit_eval_eq_true_iff
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (p₀ : Polynomial F) (g : F) (p₁ : MvPolynomial (Fin 4) F)
    (v : Fin 5 → F) :
    (edgeConsistencyLocalSharedCircuit basis p₀ g p₁).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (v (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) 0 = true ↔
      v 0 = p₀.eval (v 2) ∧
      v 1 =
        MvPolynomial.aeval
          (Fin.cases g (fun j : Fin 3 => v ⟨j.val + 2, by omega⟩)) p₁ := by
  rw [edgeConsistencyLocalSharedCircuit,
    parallelDecisionAnd_eval_eq_true_iff,
    edgeRuleZeroEqualitySharedCircuit,
    edgeRuleOneEqualitySharedCircuit,
    fieldCircuitEqualityDecisionSharedCircuit_eval_eq_true_iff,
    fieldCircuitEqualityDecisionSharedCircuit_eval_eq_true_iff,
    fieldVariableWireCircuit_eval,
    fieldVariableWireCircuit_eval,
    edgeRuleZeroSharedCircuit_eval,
    edgeRuleOneSharedCircuit_eval]
  simp

theorem edgeConsistencyLocalSharedCircuit_structured_eval_eq_true_iff
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l m : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (z : Fin l × (Fin m → F)) (v : Fin 5 → F) :
    (edgeConsistencyLocalSharedCircuit basis
        (structuredAssignmentPolynomial basis hh4)
        (MvPolynomial.aeval z.2 (gatePolynomial z.1)) psi1).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (v (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) 0 = true ↔
      edgeConsistencyAccepts
        (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁ psi1 gatePolynomial) v z := by
  rw [edgeConsistencyLocalSharedCircuit_eval_eq_true_iff]
  have hvec :
      Fin.cases (MvPolynomial.aeval z.2 (gatePolynomial z.1))
          (fun j : Fin 3 => v ⟨j.val + 2, by omega⟩) =
        ![MvPolynomial.aeval z.2 (gatePolynomial z.1), v 2, v 3, v 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  simp [edgeConsistencyAccepts, edgeConsistencyCode,
    structuredEdgeRule₀, structuredEdgeRule₁]

/-- Gate bound for `edgeConsistencyLocalSharedCircuit` at one gate value `g`, as the sum of the
polynomial-evaluator costs and the two equality checks. -/
def edgeConsistencyLocalCircuitCost
    {F : Type} [Field F] (f : ℕ) (p₀ : Polynomial F) (g : F)
    (p₁ : MvPolynomial (Fin 4) F) : ℕ :=
  fieldTermSumListCircuitCost f
      (mvPolynomialTermList (p₀.toMvPolynomial (0 : Fin 1))) +
    fieldTermSumListCircuitCost f
      (mvPolynomialTermList
        (mvPolynomialSubstituteFirst (arity := 3) g p₁)) +
    2 * (3 * f + 1) + 1

/-- An upper bound on the edge-predicate cost depending only on the field width `f` and a degree
bound `psiDegree` for `p₁` (the first rule has degree at most `16`). -/
def structuredPhysicalEdgeCircuitCostBound (f psiDegree : ℕ) : ℕ :=
  (f + 17 * fieldPolynomialTermCostBound f 16) +
    (f + (psiDegree + 1) ^ 3 *
      fieldPolynomialTermCostBound f psiDegree) +
    2 * (3 * f + 1) + 1

/-- If `deg p₁ ≤ psiDegree`, the local edge circuit cost at every gate value `g` is at most
`structuredPhysicalEdgeCircuitCostBound f psiDegree`. -/
theorem edgeConsistencyLocalCircuitCost_le_degreeBound
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f psiDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F) (hpsi : psi1.totalDegree ≤ psiDegree)
    (g : F) :
    edgeConsistencyLocalCircuitCost f
        (structuredAssignmentPolynomial basis hh4) g psi1 ≤
      structuredPhysicalEdgeCircuitCostBound f psiDegree := by
  have hp0 :
      ((structuredAssignmentPolynomial basis hh4).toMvPolynomial
        (0 : Fin 1)).totalDegree ≤ 16 := by
    calc
      _ ≤ (structuredAssignmentPolynomial basis hh4).natDegree :=
        totalDegree_polynomial_toMvPolynomial_le_natDegree _ _
      _ = Fintype.card (Fin 4 → ZMod 2) :=
        natDegree_structuredAssignmentPolynomial_eq_card basis hh4
      _ = 16 := by norm_num
  have hp1 :
      (mvPolynomialSubstituteFirst (arity := 3) g psi1).totalDegree ≤
        psiDegree :=
    (mvPolynomialSubstituteFirst_totalDegree_le g psi1).trans hpsi
  have hzero := fieldTermSumListCircuitCost_mvPolynomial_le
    (f := f) (D := 16)
    ((structuredAssignmentPolynomial basis hh4).toMvPolynomial
      (0 : Fin 1)) hp0
  have hone := fieldTermSumListCircuitCost_mvPolynomial_le
    (f := f) (D := psiDegree)
    (mvPolynomialSubstituteFirst (arity := 3) g psi1) hp1
  norm_num at hzero
  unfold edgeConsistencyLocalCircuitCost
    structuredPhysicalEdgeCircuitCostBound
  omega

theorem edgeConsistencyLocalSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (p₀ : Polynomial F) (g : F) (p₁ : MvPolynomial (Fin 4) F) :
    (edgeConsistencyLocalSharedCircuit basis p₀ g p₁).size ≤
      edgeConsistencyLocalCircuitCost f p₀ g p₁ := by
  rw [edgeConsistencyLocalSharedCircuit, compose_size, parallel_size,
    andGateSharedCircuit_size]
  have hpzero := edgeRuleZeroSharedCircuit_size_le basis p₀
  have hpone := edgeRuleOneSharedCircuit_size_le basis g p₁
  have hzero :
      (edgeRuleZeroEqualitySharedCircuit basis p₀).size ≤
        fieldTermSumListCircuitCost f
            (mvPolynomialTermList (p₀.toMvPolynomial (0 : Fin 1))) +
          (3 * f + 1) := by
    rw [edgeRuleZeroEqualitySharedCircuit]
    have heq := fieldCircuitEqualityDecisionSharedCircuit_size_le
      (fieldVariableWireCircuit 5 f (0 : Fin 5))
      (edgeRuleZeroSharedCircuit basis p₀)
    have hwire : (fieldVariableWireCircuit 5 f (0 : Fin 5)).size = 0 := by
      rw [fieldVariableWireCircuit, wireCircuit_size]
    omega
  have hone :
      (edgeRuleOneEqualitySharedCircuit basis g p₁).size ≤
        fieldTermSumListCircuitCost f
            (mvPolynomialTermList
              (mvPolynomialSubstituteFirst (arity := 3) g p₁)) +
          (3 * f + 1) := by
    rw [edgeRuleOneEqualitySharedCircuit]
    have heq := fieldCircuitEqualityDecisionSharedCircuit_size_le
      (fieldVariableWireCircuit 5 f (1 : Fin 5))
      (edgeRuleOneSharedCircuit basis g p₁)
    have hwire : (fieldVariableWireCircuit 5 f (1 : Fin 5)).size = 0 := by
      rw [fieldVariableWireCircuit, wireCircuit_size]
    omega
  unfold edgeConsistencyLocalCircuitCost
  omega

/-- Symbol `k` (of five) of the edge test for component `i` and fiber parameter `t`, decoded from
the bundle symbol at the corresponding query slot of the full answer word. -/
noncomputable def structuredPhysicalEdgeValueTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : Fin l) (t : F) (k : Fin 5) : F :=
  (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
    (view (Fintype.equivFin _
      (Sum.inl (Sum.inr (Sum.inl
        (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t k))))))
    (bundledPhysicalAlgebraicEdgeSlot nextLayer i k)

/-- The bit positions, in the full answer word, of the encodings of the five edge symbols for
`(i, t)`, in the input order of the local edge circuit. -/
noncomputable def structuredPhysicalEdgeBitIndex
    (w : ℕ) (F : Type) [Fintype F] [Add F] {f l n h : ℕ}
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (i : Fin l) (t : F) :
    Fin (5 * f) →
      Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) := fun p =>
  let kj := finProdFinEquiv.symm p
  finProdFinEquiv
    (Fintype.equivFin _
      (Sum.inl (Sum.inr (Sum.inl
        (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t kj.1)))),
    finProdFinEquiv
      (Fintype.equivFin _
        (bundledPhysicalAlgebraicEdgeSlot nextLayer i kj.1), kj.2))

theorem structuredPhysicalEdgeBitIndex_symbolWordBits
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : Fin l) (t : F) :
    (wireCircuit
        (structuredPhysicalEdgeBitIndex w F nextLayer edgeFlag edgeNudge i t)).evalOutputs
        (symbolWordBits view) =
      fun p => fieldBasisBitsEquiv basis
        (structuredPhysicalEdgeValueTiled w basis nextLayer edgeFlag edgeNudge
          view i t (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2 := by
  rw [wireCircuit_evalOutputs]
  funext p
  rw [structuredPhysicalEdgeValueTiled,
    bundleBasisSymbolEquiv_symm_coordinate]
  simp [symbolWordBits, structuredPhysicalEdgeBitIndex]

/-- The point at which component `i`'s edge rule is checked for fiber parameter `t`: the edge
fiber point at `t`, cyclically shifted right `i / shiftHeight + 1` times. -/
def structuredPhysicalEdgeRulePoint
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    {pivot : Y → Fin (n + 1)}
    (shiftHeight : ℕ) (r : AlgebraicTestRandom F Y l n h pivot)
    (i : Fin l) (t : F) : Fin l × (Fin (n + 1) → F) :=
  (i, rightCyclicShiftIterate (i.1 / shiftHeight + 1)
    (lastCoordinateFiberPoint r.edgeFiber t))

/-- The local edge circuit for `(i, t)`, wired to the full answer word, with the gate value
hardwired to the gate polynomial at the point `z`. -/
noncomputable def structuredPhysicalEdgePointSharedCircuit
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (i : Fin l) (t : F) (z : Fin l × (Fin (n + 1) → F)) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  compose
    (wireCircuit
      (structuredPhysicalEdgeBitIndex w F nextLayer edgeFlag edgeNudge i t))
    (edgeConsistencyLocalSharedCircuit basis
      (structuredAssignmentPolynomial basis hh4)
      (MvPolynomial.aeval z.2 (gatePolynomial z.1)) psi1)

theorem structuredPhysicalEdgePointSharedCircuit_eval_eq_true_iff
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : Fin l) (t : F) (z : Fin l × (Fin (n + 1) → F)) :
    (structuredPhysicalEdgePointSharedCircuit w basis hh4 psi1 gatePolynomial
        nextLayer edgeFlag edgeNudge i t z).evalOutputs
        (symbolWordBits view) 0 = true ↔
      edgeConsistencyAccepts
        (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁ psi1 gatePolynomial)
        (structuredPhysicalEdgeValueTiled w basis nextLayer edgeFlag edgeNudge
          view i t) z := by
  rw [structuredPhysicalEdgePointSharedCircuit, compose_evalOutputs,
    structuredPhysicalEdgeBitIndex_symbolWordBits,
    edgeConsistencyLocalSharedCircuit_structured_eval_eq_true_iff]

theorem structuredPhysicalEdgePointSharedCircuit_size_le
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (i : Fin l) (t : F) (z : Fin l × (Fin (n + 1) → F)) :
    (structuredPhysicalEdgePointSharedCircuit (h := h) w basis hh4 psi1 gatePolynomial
        nextLayer edgeFlag edgeNudge i t z).size ≤
      edgeConsistencyLocalCircuitCost f
        (structuredAssignmentPolynomial basis hh4)
        (MvPolynomial.aeval z.2 (gatePolynomial z.1)) psi1 := by
  rw [structuredPhysicalEdgePointSharedCircuit, compose_size,
    wireCircuit_size, zero_add]
  exact edgeConsistencyLocalSharedCircuit_size_le basis
    (structuredAssignmentPolynomial basis hh4)
    (MvPolynomial.aeval z.2 (gatePolynomial z.1)) psi1

/-- The edge-consistency clause of the full bundled predicate: for every component `i` and fiber
parameter `t`, the decoded edge symbols satisfy `edgeConsistencyAccepts` at the rule point. -/
def structuredPhysicalEdgeConsistencyAcceptsTiled
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (shiftHeight : ℕ)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    {pivot : Y → Fin (n + 1)}
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) : Prop :=
  ∀ (i : Fin l) (t : F),
    edgeConsistencyAccepts
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁ psi1 gatePolynomial)
      (structuredPhysicalEdgeValueTiled w basis nextLayer edgeFlag edgeNudge
        view i t)
      (structuredPhysicalEdgeRulePoint shiftHeight r i t)

/-- The conjunction of the local edge circuits over all pairs `(i, t)`. -/
noncomputable def structuredPhysicalEdgeConsistencySharedCircuitTiled
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (shiftHeight : ℕ)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    {pivot : Y → Fin (n + 1)}
    (r : AlgebraicTestRandom F Y l n h pivot) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  andDecisionFamilySharedCircuit fun p =>
    let it := (Fintype.equivFin (Fin l × F)).symm p
    structuredPhysicalEdgePointSharedCircuit w basis hh4 psi1 gatePolynomial
      nextLayer edgeFlag edgeNudge it.1 it.2
      (structuredPhysicalEdgeRulePoint shiftHeight r it.1 it.2)

/-- The conjoined edge circuit accepts the encoded answer word iff the word satisfies
`structuredPhysicalEdgeConsistencyAcceptsTiled`. -/
theorem structuredPhysicalEdgeConsistencySharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (shiftHeight : ℕ)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    {pivot : Y → Fin (n + 1)}
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalEdgeConsistencySharedCircuitTiled w basis hh4 shiftHeight
        psi1 gatePolynomial nextLayer edgeFlag edgeNudge r).evalOutputs
        (symbolWordBits view) 0 = true ↔
      structuredPhysicalEdgeConsistencyAcceptsTiled w basis hh4 shiftHeight
        psi1 gatePolynomial nextLayer edgeFlag edgeNudge r view := by
  rw [structuredPhysicalEdgeConsistencySharedCircuitTiled,
    andDecisionFamilySharedCircuit_eval_eq_true_iff]
  constructor
  · intro hall i t
    have hp := hall (Fintype.equivFin (Fin l × F) (i, t))
    have hp' :
        (structuredPhysicalEdgePointSharedCircuit w basis hh4 psi1 gatePolynomial
          nextLayer edgeFlag edgeNudge i t
          (structuredPhysicalEdgeRulePoint shiftHeight r i t)).evalOutputs
            (symbolWordBits view) 0 = true := by
      simpa only [Equiv.symm_apply_apply] using hp
    exact (structuredPhysicalEdgePointSharedCircuit_eval_eq_true_iff
      w basis hh4 psi1 gatePolynomial nextLayer edgeFlag edgeNudge view i t
      (structuredPhysicalEdgeRulePoint shiftHeight r i t)).mp hp'
  · intro haccept p
    let it := (Fintype.equivFin (Fin l × F)).symm p
    apply (structuredPhysicalEdgePointSharedCircuit_eval_eq_true_iff
      w basis hh4 psi1 gatePolynomial nextLayer edgeFlag edgeNudge view
      it.1 it.2 (structuredPhysicalEdgeRulePoint shiftHeight r it.1 it.2)).mpr
    exact haccept it.1 it.2

/-- The maximum over all gate values `g` of the local edge circuit cost. -/
noncomputable def structuredPhysicalEdgeUniformCircuitCost
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : ℕ) (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F) : ℕ :=
  Finset.univ.sup fun g : F =>
    edgeConsistencyLocalCircuitCost f
      (structuredAssignmentPolynomial basis hh4) g psi1

/-- If `deg ψ₁ ≤ psiDegree`, then `structuredPhysicalEdgeUniformCircuitCost` is at most
`structuredPhysicalEdgeCircuitCostBound f psiDegree`. -/
theorem structuredPhysicalEdgeUniformCircuitCost_le_degreeBound
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f psiDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F) (hpsi : psi1.totalDegree ≤ psiDegree) :
    structuredPhysicalEdgeUniformCircuitCost f basis hh4 psi1 ≤
      structuredPhysicalEdgeCircuitCostBound f psiDegree := by
  unfold structuredPhysicalEdgeUniformCircuitCost
  apply Finset.sup_le
  intro g _
  exact edgeConsistencyLocalCircuitCost_le_degreeBound
    basis hh4 psi1 hpsi g

theorem edgeConsistencyLocalCircuitCost_le_uniform
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F) (g : F) :
    edgeConsistencyLocalCircuitCost f
        (structuredAssignmentPolynomial basis hh4) g psi1 ≤
      structuredPhysicalEdgeUniformCircuitCost f basis hh4 psi1 := by
  exact Finset.le_sup (f := fun a : F =>
    edgeConsistencyLocalCircuitCost f
      (structuredAssignmentPolynomial basis hh4) a psi1) (Finset.mem_univ g)

/-- The conjoined edge circuit has at most `l·|F|·U + l·|F| + 1` gates, where
`U = structuredPhysicalEdgeUniformCircuitCost`. -/
theorem structuredPhysicalEdgeConsistencySharedCircuitTiled_size_le
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (shiftHeight : ℕ)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    {pivot : Y → Fin (n + 1)}
    (r : AlgebraicTestRandom F Y l n h pivot) :
    (structuredPhysicalEdgeConsistencySharedCircuitTiled (h := h) w basis hh4
        shiftHeight psi1 gatePolynomial nextLayer edgeFlag edgeNudge r).size ≤
      Fintype.card (Fin l × F) *
          structuredPhysicalEdgeUniformCircuitCost f basis hh4 psi1 +
        Fintype.card (Fin l × F) + 1 := by
  rw [structuredPhysicalEdgeConsistencySharedCircuitTiled]
  apply andDecisionFamilySharedCircuit_size_le
  intro p
  let it := (Fintype.equivFin (Fin l × F)).symm p
  have hpoint := structuredPhysicalEdgePointSharedCircuit_size_le
    (h := h) w basis hh4 psi1 gatePolynomial nextLayer edgeFlag edgeNudge
    it.1 it.2 (structuredPhysicalEdgeRulePoint shiftHeight r it.1 it.2)
  exact hpoint.trans (edgeConsistencyLocalCircuitCost_le_uniform
    basis hh4 psi1
    (MvPolynomial.aeval
      (structuredPhysicalEdgeRulePoint shiftHeight r it.1 it.2).2
      (gatePolynomial
        (structuredPhysicalEdgeRulePoint shiftHeight r it.1 it.2).1)))

/-- If the full answer word satisfies `structuredPhysicalEdgeConsistencyAcceptsTiled`, then the
field view `bundledPhysicalGeneralFieldView` decoded from it passes the edge-consistency conjunct
at every `(i, t)`. -/
theorem generalAlgebraicTestFieldAccepts_edge_of_structuredPhysical
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (shiftHeight : ℕ)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    {pivot : Y → Fin (n + 1)}
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (haccept : structuredPhysicalEdgeConsistencyAcceptsTiled w basis hh4 shiftHeight
      psi1 gatePolynomial nextLayer edgeFlag edgeNudge r view) :
    ∀ (i : Fin l) (t : F),
      edgeConsistencyAccepts
        (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁ psi1 gatePolynomial)
        (fun k : Fin 5 =>
          bundledPhysicalGeneralFieldView pivot nextLayer edgeFlag edgeNudge r
            (fun q =>
              (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
                (view (Fintype.equivFin _ (Sum.inl q))))
            (Sum.inr (Sum.inl (i, k, t))))
        (i, rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (lastCoordinateFiberPoint r.edgeFiber t)) := by
  intro i t
  change edgeConsistencyAccepts
    (structuredEdgeRule₀ basis hh4)
    (structuredEdgeRule₁ psi1 gatePolynomial)
    (structuredPhysicalEdgeValueTiled w basis nextLayer edgeFlag edgeNudge
      view i t)
    (structuredPhysicalEdgeRulePoint shiftHeight r i t)
  exact haccept i t

end

end
end PCP.BGHSV05
