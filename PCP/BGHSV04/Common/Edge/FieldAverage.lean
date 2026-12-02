import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Common.Edge.Polynomial
import PCP.BGHSV04.Common.Edge.Pointwise

/-!
# Lemma 8.8, edge alternative: averaging over the full randomness

The Claim 8.3 bound of `commonTwoIndex_edgeAlternative_fieldDistance_lower` is an average over
the verifier randomness on the `5h` layers of the circuit. This file restates it as an average
over the full randomness `AlgebraicTestRandom F Y (5B) 0 (2^B) pivot` of the common two-index
verifier, through its projection `projectAlgebraicTestRandom`
(`commonTwoIndex_edgeAlternative_edgeDistance_avg_lower`). Both averages reduce to the average
over the edge fibre (`algebraicTestRandom_edgeFiber_avg_eq`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 100000 in
/-- A function of the edge fibre of the randomness has the same average over
`AlgebraicTestRandom F Y L 0 H pivot` as over the edge fibre itself. -/
theorem algebraicTestRandom_edgeFiber_avg_eq
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {L H : ℕ} (pivot : Y → Fin 1) (hL : 0 < L)
    (g : partitionRandom F 0 → ℝ) :
    Probability.avg (fun r : AlgebraicTestRandom F Y L 0 H pivot => g r.edgeFiber) = Probability.avg g := by
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let : Nonempty (partitionRandom F 0) := ⟨fun x => Fin.elim0 x⟩
  let i₀ : Fin L := ⟨0, hL⟩
  let zeroSample : zeroPropagationRandom F L 1 :=
    ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let : Nonempty (zeroPropagationRandom F L 1) := ⟨zeroSample⟩
  let C := PCP.BGHSV04.canonicalLineCarrier (F := F) pivot
  let B₀ := partitionRandom F 0 × zeroPropagationRandom F L 1 × partitionRandom F 0
  let : Nonempty B₀ := ⟨⟨fun x => Fin.elim0 x, ⟨zeroSample, fun x => Fin.elim0 x⟩⟩⟩
  let f : C → B₀ → ℝ := fun _ b => g b.1
  have hequiv := Probability.avg_equiv
    (algebraicTestRandomEquivProduct
      (F := F) (Y := Y) (l := L) (n := 0) (h := H) (pivot := pivot))
    (fun r : AlgebraicTestRandom F Y L 0 H pivot => g r.edgeFiber)
  have hreindex :
      Probability.avg (fun r : AlgebraicTestRandom F Y L 0 H pivot => g r.edgeFiber) =
        Probability.avg (fun p : C × B₀ => f p.1 p.2) := by
    simpa [f, B₀, C, algebraicTestRandomEquivProduct] using hequiv.symm
  have hcollapse :
      Probability.avg (fun p : C × B₀ => f p.1 p.2) = Probability.avg g := by
    calc
      _ = Probability.avg (fun line : C => Probability.avg (fun b : B₀ => f line b)) :=
        Probability.avg_prod_eq_avg_avg f
      _ = Probability.avg (fun line : C =>
          Probability.avg (fun edge : partitionRandom F 0 =>
            Probability.avg (fun zi : zeroPropagationRandom F L 1 × partitionRandom F 0 =>
              f line (edge, zi)))) := by
        apply congrArg Probability.avg
        funext line
        exact Probability.avg_prod_eq_avg_avg (fun edge zi => f line (edge, zi))
      _ = Probability.avg (fun line : C => Probability.avg g) := by
        apply congrArg Probability.avg
        funext line
        apply congrArg Probability.avg
        funext edge
        rw [show Probability.avg (fun zi : zeroPropagationRandom F L 1 × partitionRandom F 0 =>
              f line (edge, zi)) = Probability.avg (fun _ => g edge) by
          congr 1, Probability.avg_const]
      _ = Probability.avg g := by rw [Probability.avg_const]
  exact hreindex.trans hcollapse

set_option maxHeartbeats 100000 in
/-- Edge alternative of Lemma 8.8, averaged over the full randomness: under the hypotheses of
`commonTwoIndex_edgeAlternative_fieldDistance_lower`, the expected distance of the edge test's
field view from acceptance, with the randomness of the full verifier projected to `5h` layers,
is at least `(1 / 5h) · (1 - 41ε) / 5`. -/
theorem commonTwoIndex_edgeAlternative_edgeDistance_avg_lower
    {n B f assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Y] [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
        (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (P : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin (1 + 1) → Fin 2 →
        MvPolynomial (Fin 1) F)
    (hdegreeA : ∀ i, (A i).totalDegree ≤ assignmentDegree)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hedge : commonTwoIndexEdgeAlternative ε
      (commonTwoIndexLayerPos X) assignment constraint A P
      (commonTwoIndexEdgeTarget basis hh4 X
        ((commonTwoIndexRouteDimension_le X hB).trans hBf)
        hGateCardCommon (commonTwoIndexLayerPos X) A))
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max
                (Fintype.card (Fin (RouteDimension
                    (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hroot : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot →
        AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot := fun R =>
      projectAlgebraicTestRandom pivot hlX R
    let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
      structuredHNodes basis hXf
    let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
      fun j => wrappedDeBruijnLayerSuccessor hlX j
    let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) := fun _ x => x
    let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
    let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    let edgeDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : edgeQuerySlot F (5 * hX) → F |
          algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ (rX R) view}
        (fun q : edgeQuerySlot F (5 * hX) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
    (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) ≤
      Probability.avg edgeDistance := by
  classical
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F := structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) := fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let rX : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot →
      AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot := fun R =>
    projectAlgebraicTestRandom pivot hlX R
  let edgeDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : edgeQuerySlot F (5 * hX) → F |
        algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ (rX R) view}
      (fun q : edgeQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inl q)))
  let fieldDistance : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot → ℝ := fun r =>
    distanceToCode
      {view : edgeQuerySlot F (5 * hX) → F |
        algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
      (fun q : edgeQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))
  let bigDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    fieldDistance (projectAlgebraicTestRandom pivot hlX R)
  let edgeDist : (Fin (5 * hX) × (Fin 1 → F)) → ℝ := fun z =>
    edgeConsistencyDistance edgeRule₀ edgeRule₁
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin (1 + 1)) 0))
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin (1 + 1)) 1))
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1))
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
          (assignmentSlot (nextLayer x.1)))
      (fun x : Fin (5 * hX) × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
          (assignmentSlot (nextLayer x.1))) z
  let g : partitionRandom F 0 → ℝ := fun edge =>
    Probability.avg (fun a : Fin (5 * hX) × F =>
      edgeDist (a.1, lastCoordinateFiberPoint edge a.2))
  let : Nonempty (edgeQuerySlot F (5 * hX)) := ⟨(⟨0, hlX⟩, 0, 0)⟩
  have hlocalFixed (r : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot) : fieldDistance r = g r.edgeFiber := by
    simpa [fieldDistance, g, edgeDist] using
      (algebraicTestFieldView_edgeDistance_eq_avg assignment constraint direction pivot nodes
        nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁ r)
  have hbigFixed (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
      bigDistance R = g R.edgeFiber := by
    simpa [bigDistance, fieldDistance, g, edgeDist, projectAlgebraicTestRandom] using
      (algebraicTestFieldView_edgeDistance_eq_avg assignment constraint direction pivot nodes
        nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁
        (projectAlgebraicTestRandom pivot hlX R))
  have hlocalAvg : Probability.avg fieldDistance = Probability.avg g := by
    calc
      _ = Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot => g r.edgeFiber) := by
        apply congrArg Probability.avg
        funext r
        exact hlocalFixed r
      _ = Probability.avg g :=
        algebraicTestRandom_edgeFiber_avg_eq pivot hlX g
  have hbigAvg : Probability.avg bigDistance = Probability.avg g := by
    calc
      _ = Probability.avg (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
          g R.edgeFiber) := by
        apply congrArg Probability.avg
        funext R
        exact hbigFixed R
      _ = Probability.avg g :=
        algebraicTestRandom_edgeFiber_avg_eq pivot (by omega) g
  have hfield := commonTwoIndex_edgeAlternative_fieldDistance_lower
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon direction pivot X
    assignment constraint A P hdegreeA hdegreeP hedge hresDegree₀ hresDegree₁ hroot
  have hfield' : (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) ≤
      Probability.avg fieldDistance := by
    simpa [fieldDistance, D, hX, hXf, hlX, edgeRule₀, edgeRule₁, nodes, nextLayer,
      gamma₀, gamma₁, commonTwoIndexEdgeRule₁] using hfield
  have htransport : Probability.avg fieldDistance = Probability.avg bigDistance := by
    exact hlocalAvg.trans hbigAvg.symm
  calc
    _ ≤ Probability.avg fieldDistance := hfield'
    _ = Probability.avg bigDistance := htransport
    _ = Probability.avg edgeDistance := by rfl

end

end
end PCP.BGHSV04
