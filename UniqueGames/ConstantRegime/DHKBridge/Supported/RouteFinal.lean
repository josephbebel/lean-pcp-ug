import UniqueGames.ConstantRegime.DHKBridge.Supported.Semantics
import UniqueGames.ConstantRegime.DHKBridge.Supported.AdditiveScalar
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.AffineOuterListSoundness

/-!
# UniqueGames.ConstantRegime.DHKBridge.Supported.RouteFinal  (note 5, Part III + Final combined theorem)

End-to-end NO-case constant gap for the compressed verifier on the direct good-candidate
common-index route over `F₂`.  This module is an **assembly**: it wires the already-proven pieces

* §I.11 supported-sampler additive explained certificate
  (`ConcreteSupportedSampler.supportedAccept_le_explained_add_three_delta`), transported to the
  quotient-edge sampler and supplied here as the explicit edge-space accept bound `hAccept`;
* §II.6/§II.7 explained ⟹ list-compatible and the additive projection-mass theorem
  (`SupportedSemantics.additive_projectionValue_le_compatibleMass`);
* the §III/§4 list-projection compatible-mass decomposition
  (`projectionCompatibleMass_le_noncover_add_collision_add_outerListValue_list`);
* the exact endpoint cover `σ_L = σ_R = 0`
  (`SupportedSemantics.leftNoncoverMass_eq_zero`/`rightNoncoverMass_eq_zero`);
* the additive scalar route (`additive_projectionValue_le`,
  `mixedValue_le_constantGap_additive_chosenWeights`).

into the boxed Final conclusion

  `wL·V_L + wR·V_R + wP·V_P ≤ 1 - (3/4)·w_P`,    `w_P = 1/(4(1+K))`.

## Reconciliation of `rawExplained` (module 5) with §II.7's `explained`/`hAccept`

Module 5's certificate lives over the **supported sample space** `R` (a subspace-vs-point DHK
sample), whereas §II.7's `additive_projectionValue_le_compatibleMass` lives over the
**quotient-edge sample space** `AffineProjectionQuotientEdge G r`.  These are genuinely different
finite probability spaces, so the bridge between them is exactly the cross-subsystem sampler
correspondence: the supported inner-verifier sample `R` is pushed to the compressed projection edge
`e_R`, and the §I.11 `eventProb FullAccept ≤ eventProb (rawExplained …) + 3δ` is transported along
that push to the edge-space bound

  `eventProb fullAccept ≤ eventProb explained + 3δ`     (`hAccept`),

with `explained` the edge-space image of `rawExplained` under the push.  This transported bound and
the §II.6 `explained ⟹ listProjectionCompatible` inclusion (`hExplainedSubset`, carrying the `hobs`
observation seam) are the two legitimate instantiation interfaces; they are taken as explicit
hypotheses here exactly as `additive_projectionValue_le_compatibleMass` consumes them.  No `axiom`,
no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedRouteFinal

open scoped BigOperators
open PCP.DHK
open ConstantRegime.SupportedSemantics
open UniqueGames.ConstantRegime.AffineProjectionQuotientEdge Probability

noncomputable section

local instance instFactNatPrimeTwo_supportedRouteFinal : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedRouteFinal : NeZero 2 :=
  ⟨by decide⟩

variable {D r : ℕ}
variable (G : AffineProjectionOuter 2 D)
variable [DecidableEq G.U] [DecidableEq G.V]
variable {Candidate : Type*} [DecidableEq Candidate]
variable (Dec : CandidateDecoder (Candidate := Candidate) G)

/-! ## Step 4 reconciliation: the candidate-generated lists as `leftValue`/`rightValue` -/

omit [DecidableEq Candidate] in
/-- The compatible-mass decomposition specialized to the **candidate-generated** endpoint lists and
the per-vertex global lists `LUlist`/`LVlist`.  This is `*_list` instantiated at the exact lists
produced by the good-candidate semantics (§II.5). -/
theorem candidate_compatibleMass_le
    [Nonempty (QuotientPatch 2 G.b r)]
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    {χ sList : ℝ}
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r)
            (LUlist G Good (candLabU G Dec) lam0U)
            (LVlist G Good (candLabV G Dec) lam0V)) ≤ χ)
    (houter :
      G.listValue
          (LUlist G Good (candLabU G Dec) lam0U)
          (LVlist G Good (candLabV G Dec) lam0V) ≤ sList) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V))
      ≤
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listLeftNoncover
          (leftValueList G Good (candLabU G Dec) lam0U)
          (LUlist G Good (candLabU G Dec) lam0U))
      +
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listRightNoncover
          (rightValueList G Good (candLabV G Dec) lam0V)
          (LVlist G Good (candLabV G Dec) lam0V))
      +
    χ
      +
    sList :=
  projectionCompatibleMass_le_noncover_add_collision_add_outerListValue_list
    (G := G) (r := r)
    (leftValueList G Good (candLabU G Dec) lam0U)
    (rightValueList G Good (candLabV G Dec) lam0V)
    (LUlist G Good (candLabU G Dec) lam0U)
    (LVlist G Good (candLabV G Dec) lam0V)
    hcollision houter

omit [DecidableEq Candidate] in
/-- Step 4 + 5: with `σ_L = σ_R = 0` (exact candidate cover), the candidate compatible mass is
bounded purely by the collision and outer-list budgets:
`CompatibleMass ≤ χ + sList`. -/
theorem candidate_compatibleMass_le_chi_add_sList
    [Nonempty (QuotientPatch 2 G.b r)]
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    {χ sList : ℝ}
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r)
            (LUlist G Good (candLabU G Dec) lam0U)
            (LVlist G Good (candLabV G Dec) lam0V)) ≤ χ)
    (houter :
      G.listValue
          (LUlist G Good (candLabU G Dec) lam0U)
          (LVlist G Good (candLabV G Dec) lam0V) ≤ sList) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V))
      ≤ χ + sList := by
  have hdecomp := candidate_compatibleMass_le G Dec Good lam0U lam0V hcollision houter
  have hσL := leftNoncoverMass_eq_zero (G := G) (r := r) Good (candLabU G Dec) lam0U
  have hσR := rightNoncoverMass_eq_zero (G := G) (r := r) Good (candLabV G Dec) lam0V
  rw [hσL, hσR] at hdecomp
  linarith

/-! ## Step 6: additive projection-value bound `V_P ≤ K(1-V_L) + K(1-V_R) + B` -/

/-- Step 3 + 6: from the §II.7 additive projection-mass interface (`projectionValue ≤
CompatibleMass + 3δ`) and the compatible-mass bound `CompatibleMass ≤ χ + sList` (σ_L = σ_R = 0),
conclude `projectionValue ≤ K(1-V_L) + K(1-V_R) + B`, `B = χ + sList + 3δ`. -/
theorem supportedRoute_projectionValue_le
    {K VL VR projectionValue compatibleMass δ χ sList B : ℝ}
    (hK0 : 0 ≤ K) (hVL1 : VL ≤ 1) (hVR1 : VR ≤ 1)
    (hB : B = χ + sList + 3 * δ)
    (hprojection : projectionValue ≤ compatibleMass + 3 * δ)
    (hcompatible : compatibleMass ≤ χ + sList) :
    projectionValue ≤ K * (1 - VL) + K * (1 - VR) + B := by
  have hcompatible' : compatibleMass ≤ 0 + 0 + χ + sList := by linarith
  have hKL : (0 : ℝ) ≤ K * (1 - VL) := mul_nonneg hK0 (by linarith)
  have hKR : (0 : ℝ) ≤ K * (1 - VR) := mul_nonneg hK0 (by linarith)
  refine UniqueGames.ConstantRegime.additive_projectionValue_le
    (K := K) (σL := 0) (σR := 0) (χ := χ) (s := sList) (ε := 3 * δ)
    (projectionValue := projectionValue) (compatibleMass := compatibleMass)
    (missL := 0) (missR := 0) (leftValue := VL) (rightValue := VR) (B := B)
    (by rw [hB]; ring) hprojection hcompatible' ?_ ?_
  · linarith
  · linarith

/-! ## Final combined theorem (note Part III §III.4 + "Final combined theorem") -/

omit [DecidableEq Candidate] in
/--
**Final combined theorem (note 5, Part III §III.4): end-to-end NO-case constant gap.**

For the direct good-candidate common-index route over `F₂`, the compressed verifier's NO-case mixed
value (under the chosen balanced weights `wP = 1/(4(1+K))`, `wL = wR = (1-wP)/2`) is at most
`1 - (3/4)·wP`, a fixed constant gap.

All deep ingredients are either proven upstream or supplied as the legitimate instantiation
interfaces:

* `hProj`/`hAccept`/`hExplainedSubset` — the §II.7 additive projection-mass interface.  `hAccept` is
  the §I.11 supported-sampler certificate transported to the quotient-edge sampler (the
  supported-sample → quotient-edge correspondence + the §I.10 `3δ` bad-event budget); `hExplainedSubset`
  is §II.6 `explained ⟹ listProjectionCompatible` packaging the `hobs` observation seam.  Their
  cross-subsystem nature is exactly why they are carried as explicit hypotheses.
* `hcollision` — the quotient-patch collision budget `CollisionMass ≤ χ`.
* `houterSound` + `hLU`/`hLV` — the outer affine-projection NO-case list soundness `ListSound NU NV
  sList` applied to the candidate-generated per-vertex global lists.
* `hbudget : χ + sList + 3δ ≤ 1/4` — the constant error budget.

`NU, NV, sList, χ` are free parameters; their `δ`-dependence / parallel-repetition is external. -/
theorem supportedRoute_mixedValue_le_constantGap
    [Nonempty (QuotientPatch 2 G.b r)]
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (fullAccept explained : AffineProjectionQuotientEdge G r → Prop)
    {NU NV : ℕ} {δ projectionValue leftConsistencyValue rightConsistencyValue χ sList K : ℝ}
    -- chosen-weight nonnegativity and consistency-value normalization
    (hK0 : 0 ≤ K)
    (hVL1 : leftConsistencyValue ≤ 1)
    (hVR1 : rightConsistencyValue ≤ 1)
    -- §II.7 additive projection-mass interface (transported §I.11 certificate + §II.6 inclusion)
    (hProj : projectionValue = eventProb fullAccept)
    (hAccept : eventProb fullAccept ≤ eventProb explained + 3 * δ)
    (hExplainedSubset : ∀ e : AffineProjectionQuotientEdge G r, explained e →
      listProjectionCompatible
        (leftValueList G Good (candLabU G Dec) lam0U)
        (rightValueList G Good (candLabV G Dec) lam0V) e)
    -- quotient-patch collision budget `CollisionMass ≤ χ`
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r)
            (LUlist G Good (candLabU G Dec) lam0U)
            (LVlist G Good (candLabV G Dec) lam0V)) ≤ χ)
    -- outer NO-case list soundness on the candidate-generated per-vertex global lists
    (houterSound : G.ListSound NU NV sList)
    (hLU : ∀ u, (LUlist G Good (candLabU G Dec) lam0U u).card ≤ NU)
    (hLV : ∀ v, (LVlist G Good (candLabV G Dec) lam0V v).card ≤ NV)
    -- constant error budget
    (hbudget : χ + sList + 3 * δ ≤ 1 / 4) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * leftConsistencyValue + wR * rightConsistencyValue + wP * projectionValue
      ≤ 1 - 3 * wP / 4 := by
  -- Step 3: §II.7 additive projection-mass interface ⟹ projectionValue ≤ CompatibleMass + 3δ.
  have hprojmass :=
    additive_projectionValue_le_compatibleMass G Dec Good lam0U lam0V
      fullAccept explained (δ := δ) (projectionValue := projectionValue)
      hProj hAccept hExplainedSubset
  -- Step 4 + 5: CompatibleMass ≤ χ + sList (σ_L = σ_R = 0).
  have houter :
      G.listValue
          (LUlist G Good (candLabU G Dec) lam0U)
          (LVlist G Good (candLabV G Dec) lam0V) ≤ sList :=
    houterSound _ _ hLU hLV
  have hcompat :=
    candidate_compatibleMass_le_chi_add_sList G Dec Good lam0U lam0V hcollision houter
  -- Step 6: projectionValue ≤ K(1-V_L) + K(1-V_R) + B,  B = χ + sList + 3δ.
  have hVP_bound :
      projectionValue ≤
        K * (1 - leftConsistencyValue) + K * (1 - rightConsistencyValue) + (χ + sList + 3 * δ) :=
    supportedRoute_projectionValue_le
      (K := K) (VL := leftConsistencyValue) (VR := rightConsistencyValue)
      (projectionValue := projectionValue)
      (compatibleMass :=
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)))
      (δ := δ) (χ := χ) (sList := sList) (B := χ + sList + 3 * δ)
      hK0 hVL1 hVR1 rfl hprojmass hcompat
  -- Step 7: chosen-weight additive constant gap.
  exact UniqueGames.ConstantRegime.mixedValue_le_constantGap_additive_chosenWeights
    (K := K) (B := χ + sList + 3 * δ)
    (VL := leftConsistencyValue) (VR := rightConsistencyValue) (VP := projectionValue)
    hK0 hbudget hVL1 hVR1 hVP_bound

end

end SupportedRouteFinal
end UniqueGames.ConstantRegime
