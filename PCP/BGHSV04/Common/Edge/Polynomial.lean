import PCP.BGHSV04.Common.Edge.Closeness
import PCP.BGHSV04.Common.Edge.SelectedLayer

/-!
# Lemma 8.8, edge alternative: Claim 8.3 on the selected layer

This file applies Claim 8.3 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, to the edge alternative of Lemma 8.8 for the common two-index verifier, with the
canonical gate interpolants as edge rule. For a layer on which `(P i 0 0, P i 0 1)` differs from
the edge target, the restrictions of `A` and `P` to lines give a nonzero univariate residual, and
Claim 8.3 (`algebraicTestFieldView_edgeDistance_avg_ge_claim83_at_of_univariate_identity`)
bounds the expected field distance of the edge test's view from acceptance below by
`(1 / 5h) · (1 - 41ε) / 5`, where `5h` is the number of layers
(`commonTwoIndex_edgeAlternative_fieldDistance_lower`).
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

set_option maxHeartbeats 12000000 in
/-- Claim 8.3 for the edge alternative of the common two-index verifier: if the tables are close
to `A` and `P` of the given degrees, `commonTwoIndexEdgeAlternative` holds, and the residual
degrees are at most `degreeBound` with `degreeBound / |F| ≤ ε`, then the expected distance of the
edge test's field view from acceptance, over the verifier randomness on `5h` layers, is at least
`(1 / 5h) · (1 - 41ε) / 5`. -/
theorem commonTwoIndex_edgeAlternative_fieldDistance_lower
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
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max
                (Fintype.card (Fin (RouteDimension
                    (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        degreeBound)
    (hroot : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
        distanceToCode
          {view : edgeQuerySlot F (5 * hX) → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q : edgeQuerySlot F (5 * hX) =>
            algebraicTestFieldView assignment constraint direction pivot
              (structuredHNodes basis hXf)
              (fun j => wrappedDeBruijnLayerSuccessor hlX j)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf
                (Nat.succ_pos 0) (by omega) j.1 x)
              r (Sum.inr (Sum.inl q)))) := by
  classical
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCard
  let rule := constantGateRule (F := F)
  let gateTable := canonicalConstantGateTable D
    (commonTwoIndexRouteDimension_ge_five X)
  let gatePolynomial : Fin (5 * hX) → MvPolynomial (Fin 1) F :=
    structuredGateInterpolants basis hXf gateNodes gateTable
  let assignmentNodes : (Fin 4 → ZMod 2) → F := fun v =>
    structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0
  let psi1 : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate gateNodes assignmentNodes rule
  let edgeRule₀ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin 1 → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) := fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let neighborPolynomial : Fin (5 * hX) → Fin 1 → MvPolynomial (Fin 1) F :=
    fun j => structuredNeighborOneAtPolynomial basis hXf (Nat.succ_pos 0)
      (by omega) j.1
  let q₀ : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (P j 0 0)
  let q₁ : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (P j 0 1)
  let qa : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (A j)
  let qb₀ : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (A (nextLayer j))
  let qb₁ : Fin (5 * hX) → Polynomial F := fun j =>
    canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
      (MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j)))
  let p₀' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 0)
  let p₁' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 1)
  let a' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (A z.1)
  let b₀' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (A (nextLayer z.1))
  let b₁' : (Fin (5 * hX) × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.aeval (structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      (by omega) z.1.1 z.2) (A (nextLayer z.1))
  rcases hedge with ⟨i, hP₀, hP₁, hA, hAnext, hnot⟩
  obtain ⟨hclose₀, hclose₁, hclose₂, hclose₃, hclose₄⟩ :=
    commonTwoIndex_edge_closeness_events_le basis (by omega) (by omega) hlX
      assignment constraint A P i (8 * ε) hP₀ hP₁ hA hAnext
  have hgate : ∀ j, (gatePolynomial j).totalDegree ≤
      Fintype.card (Fin hX → ZMod 2) := by
    intro j
    simpa [gatePolynomial, structuredGateInterpolants, gateNodes, gateTable, D, hX] using
      (totalDegree_structuredInterpolation_le_card basis hXf (fun w =>
        gateNodes (gateTable j (structuredBlockFlatten w))))
  have hpsi : psi1.totalDegree ≤
      (Fintype.card ConstantGateType - 1) +
        3 * (Fintype.card (Fin 4 → ZMod 2) - 1) := by
    simpa [psi1, assignmentNodes] using
      (totalDegree_gateRuleInterpolate_le gateNodes assignmentNodes rule)
  have hneighbor : ∀ j q, (neighborPolynomial j q).totalDegree ≤ 1 := by
    intro j q
    by_cases hq : q = ⟨(j.1 / hX) % 1, Nat.mod_lt _ (by omega)⟩
    · subst q
      simp only [neighborPolynomial, structuredNeighborOneAtPolynomial, ↓reduceIte]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · simp [neighborPolynomial, structuredNeighborOneAtPolynomial, hq]
  have hneighborA : ∀ j,
      (MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))).totalDegree ≤
        assignmentDegree := by
    intro j
    have hcomp := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (neighborPolynomial j) (hneighbor j) (A (nextLayer j))
    calc
      _ ≤ (A (nextLayer j)).totalDegree * 1 := hcomp
      _ ≤ assignmentDegree * 1 := Nat.mul_le_mul_right 1 (hdegreeA (nextLayer j))
      _ = assignmentDegree := by simp
  have hqa : ∀ j, (qa j).natDegree ≤ assignmentDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hdegreeA j)
  have hqb₀ : ∀ j, (qb₀ j).natDegree ≤ assignmentDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hdegreeA (nextLayer j))
  have hqb₁ : ∀ j, (qb₁ j).natDegree ≤ assignmentDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hneighborA j)
  have hq₀ : ∀ j, (q₀ j).natDegree ≤ constraintDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hdegreeP j 0 0)
  have hq₁ : ∀ j, (q₁ j).natDegree ≤ constraintDegree := by
    intro j
    exact (canonicalLineRestriction_natDegree_le _ _ _).trans (hdegreeP j 0 1)
  have hp₀ : ∀ z, p₀' z = (q₀ z.1).eval (z.2 0) := by
    intro z
    simpa [p₀', q₀] using
      (canonicalLineRestriction_one_eval (P z.1 0 0) z.2).symm
  have hp₁ : ∀ z, p₁' z = (q₁ z.1).eval (z.2 0) := by
    intro z
    simpa [p₁', q₁] using
      (canonicalLineRestriction_one_eval (P z.1 0 1) z.2).symm
  have hpa : ∀ z, a' z = (qa z.1).eval (z.2 0) := by
    intro z
    simpa [a', qa] using
      (canonicalLineRestriction_one_eval (A z.1) z.2).symm
  have hpb₀ : ∀ z, b₀' z = (qb₀ z.1).eval (z.2 0) := by
    intro z
    simpa [b₀', qb₀, nextLayer] using
      (canonicalLineRestriction_one_eval (A (nextLayer z.1)) z.2).symm
  have hpb₁ : ∀ z, b₁' z = (qb₁ z.1).eval (z.2 0) := by
    intro z
    simpa [b₁', qb₁, neighborPolynomial, nextLayer] using
      (structuredNeighborOneAt_canonicalLineRestriction_eval basis hXf
        (by omega) z.1.1 (A (nextLayer z.1)) z.2).symm
  let : Nonempty (Fin (5 * hX)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r₀, r₁, hr₀, hr₁, hev₀, hev₁, hdeg₀all, hdeg₁all⟩ :=
    structuredEdge_residualPolynomial_natDegree_le basis hh4 psi1 gatePolynomial
      p₀' p₁' a' b₀' b₁' q₀ q₁ qa qb₀ qb₁
      (Fintype.card (Fin hX → ZMod 2)) assignmentDegree constraintDegree constraintDegree
      assignmentDegree assignmentDegree
      ((Fintype.card ConstantGateType - 1) +
        3 * (Fintype.card (Fin 4 → ZMod 2) - 1))
      hp₀ hp₁ hpa hpb₀ hpb₁ hgate hqa hq₀ hq₁ hqb₀ hqb₁ hpsi
  have hedgeRule₁ : structuredEdgeRule₁ psi1 gatePolynomial =
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon := by
    rfl
  have hpoly₀ : ∀ x : Fin 1 → F,
      (r₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa [edgeRule₀] using hev₀ (i, x)
  have hpoly₁ : ∀ x : Fin 1 → F,
      (r₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa [edgeRule₁, hedgeRule₁] using hev₁ (i, x)
  have hnotCode : ¬ ∀ x : Fin 1 → F,
      (p₀' (i, x), p₁' (i, x)) =
        (edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)),
         edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x))) := by
    intro hcode
    apply hnot
    intro x
    rw [commonTwoIndexEdgeTarget_eq_structuredRules basis hh4 X hXf
      hGateCardCommon hlX A i x]
    simpa only [p₀', p₁', a', b₀', b₁', edgeRule₀, edgeRule₁,
      nextLayer] using hcode x
  have hresNonzero : r₀ i ≠ 0 ∨ r₁ i ≠ 0 :=
    structuredEdge_nonzero_residual_of_not_edgeCode_at
      edgeRule₀ edgeRule₁ p₀' p₁' a' b₀' b₁' r₀ r₁ i hpoly₀ hpoly₁ hnotCode
  have hresDegree₀' :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        degreeBound := by
    simpa [D, hX] using hresDegree₀
  have hresDegree₁' :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card (Fin hX → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        degreeBound := by
    simpa [D, hX] using hresDegree₁
  have hdeg₀ : (r₀ i).natDegree ≤ degreeBound :=
    (hdeg₀all i).trans hresDegree₀'
  have hdeg₁ : (r₁ i).natDegree ≤ degreeBound :=
    (hdeg₁all i).trans hresDegree₁'
  have hfield := algebraicTestFieldView_edgeDistance_avg_ge_claim83_at_of_univariate_identity
    assignment constraint direction pivot (structuredHNodes basis hXf) nextLayer gamma₀ gamma₁
    edgeRule₀ edgeRule₁ i p₀' p₁' a' b₀' b₁' r₀ r₁
    hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hpoly₀ hpoly₁ hdeg₀ hdeg₁ hresNonzero hroot
  simpa [D, hX, hXf, hlX, edgeRule₀, edgeRule₁, nextLayer, gamma₀, gamma₁,
    commonTwoIndexEdgeRule₁] using hfield

end

end
end PCP.BGHSV04
