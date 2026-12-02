import UniqueGames.ConstantRegime.DHKBridge.Supported.RouteFinal

/-!
# εDHK-parametric additive route (note `q2b.md` §1, §15)

The module-7 final route `SupportedRouteFinal.supportedRoute_mixedValue_le_constantGap` hardcodes the
analytic error to `3δ` (and its unconditional twin to `4δ`).  The good-candidate weak decoder
(`SupportedWeakDecoder`) instead produces an arbitrary additive error `εDHK`.  This module reproves the
final NO-case constant gap with `εDHK` a **free** parameter:

  `hAccept : eventProb fullAccept ≤ eventProb explained + εDHK`,
  `hbudget : χ + sList + εDHK ≤ 1/4`
  ⟹ `wL·V_L + wR·V_R + wP·V_P ≤ 1 − (3/4)·wP`,  `wP = 1/(4(1+K))`.

It is a verbatim ε-generalization of module 7 (only the constant `3*δ` becomes `εDHK`); the
compatible-mass decomposition (`candidate_compatibleMass_le_chi_add_sList`) and the chosen-weight
scalar closure (`mixedValue_le_constantGap_additive_chosenWeights`, `B`-free) are reused unchanged.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedRouteEpsilon

open scoped BigOperators
open PCP.DHK
open ConstantRegime.SupportedSemantics
open UniqueGames.ConstantRegime.AffineProjectionQuotientEdge Probability

noncomputable section

local instance instFactNatPrimeTwo_supportedRouteEpsilon : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedRouteEpsilon : NeZero 2 :=
  ⟨by decide⟩

variable {D r : ℕ}
variable (G : AffineProjectionOuter 2 D)
variable [DecidableEq G.U] [DecidableEq G.V]
variable {Candidate : Type*} [DecidableEq Candidate]
variable (Dec : CandidateDecoder (Candidate := Candidate) G)

omit [DecidableEq Candidate] in
/-- **εDHK-parametric §II.7 additive projection-mass interface** (ε-generalization of
`SupportedSemantics.additive_projectionValue_le_compatibleMass`). -/
theorem additive_projectionValue_le_compatibleMass_eps
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (fullAccept explained : AffineProjectionQuotientEdge G r → Prop)
    {εDHK projectionValue : ℝ}
    (hProj : projectionValue = eventProb fullAccept)
    (hAccept : eventProb fullAccept ≤ eventProb explained + εDHK)
    (hExplainedSubset : ∀ e : AffineProjectionQuotientEdge G r, explained e →
      listProjectionCompatible
        (leftValueList G Good (candLabU G Dec) lam0U)
        (rightValueList G Good (candLabV G Dec) lam0V) e) :
    projectionValue ≤
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) + εDHK := by
  classical
  have hmono :
      eventProb explained ≤
        eventProb (listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) :=
    eventProb_mono hExplainedSubset
  have hbridge :
      eventProb (listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) =
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)) :=
    eventProb_eq_weightedMass_uniform G _
  rw [hProj, ← hbridge]
  linarith

/-- **εDHK-parametric scalar projection-value bound** (ε-generalization of
`SupportedRouteFinal.supportedRoute_projectionValue_le`). -/
theorem supportedRoute_projectionValue_le_eps
    {K VL VR projectionValue compatibleMass εDHK χ sList B : ℝ}
    (hK0 : 0 ≤ K) (hVL1 : VL ≤ 1) (hVR1 : VR ≤ 1)
    (hB : B = χ + sList + εDHK)
    (hprojection : projectionValue ≤ compatibleMass + εDHK)
    (hcompatible : compatibleMass ≤ χ + sList) :
    projectionValue ≤ K * (1 - VL) + K * (1 - VR) + B := by
  have hcompatible' : compatibleMass ≤ 0 + 0 + χ + sList := by linarith
  have hKL : (0 : ℝ) ≤ K * (1 - VL) := mul_nonneg hK0 (by linarith)
  have hKR : (0 : ℝ) ≤ K * (1 - VR) := mul_nonneg hK0 (by linarith)
  refine UniqueGames.ConstantRegime.additive_projectionValue_le
    (K := K) (σL := 0) (σR := 0) (χ := χ) (s := sList) (ε := εDHK)
    (projectionValue := projectionValue) (compatibleMass := compatibleMass)
    (missL := 0) (missR := 0) (leftValue := VL) (rightValue := VR) (B := B)
    (by rw [hB]; ring) hprojection hcompatible' ?_ ?_
  · linarith
  · linarith

omit [DecidableEq Candidate] in
/-- **εDHK-parametric constant gap from the aggregate projection bound.**

This is the sampled-game-facing form of the additive route.  It consumes the mathematically stable
boundary `projectionValue ≤ compatibleMass + εDHK` directly, without representing a sampled
projection value as the probability of a predicate on the bare base-edge space. -/
theorem supportedRoute_mixedValue_le_constantGap_eps_of_projectionBound
    [Nonempty (QuotientPatch 2 G.b r)]
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    {NU NV : ℕ} {εDHK projectionValue leftConsistencyValue rightConsistencyValue χ sList K : ℝ}
    (hK0 : 0 ≤ K)
    (hVL1 : leftConsistencyValue ≤ 1)
    (hVR1 : rightConsistencyValue ≤ 1)
    (hprojection :
      projectionValue ≤
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)) + εDHK)
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r)
            (LUlist G Good (candLabU G Dec) lam0U)
            (LVlist G Good (candLabV G Dec) lam0V)) ≤ χ)
    (houterSound : G.ListSound NU NV sList)
    (hLU : ∀ u, (LUlist G Good (candLabU G Dec) lam0U u).card ≤ NU)
    (hLV : ∀ v, (LVlist G Good (candLabV G Dec) lam0V v).card ≤ NV)
    (hbudget : χ + sList + εDHK ≤ 1 / 4) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * leftConsistencyValue + wR * rightConsistencyValue + wP * projectionValue
      ≤ 1 - 3 * wP / 4 := by
  have houter :
      G.listValue
          (LUlist G Good (candLabU G Dec) lam0U)
          (LVlist G Good (candLabV G Dec) lam0V) ≤ sList :=
    houterSound _ _ hLU hLV
  have hcompatible :=
    SupportedRouteFinal.candidate_compatibleMass_le_chi_add_sList G Dec Good lam0U lam0V
      hcollision houter
  have hVP_bound :
      projectionValue ≤
        K * (1 - leftConsistencyValue) + K * (1 - rightConsistencyValue)
          + (χ + sList + εDHK) :=
    supportedRoute_projectionValue_le_eps
      (K := K) (VL := leftConsistencyValue) (VR := rightConsistencyValue)
      (projectionValue := projectionValue)
      (compatibleMass :=
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)))
      (εDHK := εDHK) (χ := χ) (sList := sList) (B := χ + sList + εDHK)
      hK0 hVL1 hVR1 rfl hprojection hcompatible
  exact UniqueGames.ConstantRegime.mixedValue_le_constantGap_additive_chosenWeights
    (K := K) (B := χ + sList + εDHK)
    (VL := leftConsistencyValue) (VR := rightConsistencyValue) (VP := projectionValue)
    hK0 hbudget hVL1 hVR1 hVP_bound

omit [DecidableEq Candidate] in
/--
**εDHK-parametric final NO-case constant gap** (ε-generalization of
`SupportedRouteFinal.supportedRoute_mixedValue_le_constantGap`).

`hAccept : eventProb fullAccept ≤ eventProb explained + εDHK` and `hbudget : χ + sList + εDHK ≤ 1/4`
yield the chosen-weight mixed value `≤ 1 − (3/4)·wP`. -/
theorem supportedRoute_mixedValue_le_constantGap_eps
    [Nonempty (QuotientPatch 2 G.b r)]
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (fullAccept explained : AffineProjectionQuotientEdge G r → Prop)
    {NU NV : ℕ} {εDHK projectionValue leftConsistencyValue rightConsistencyValue χ sList K : ℝ}
    (hK0 : 0 ≤ K)
    (hVL1 : leftConsistencyValue ≤ 1)
    (hVR1 : rightConsistencyValue ≤ 1)
    (hProj : projectionValue = eventProb fullAccept)
    (hAccept : eventProb fullAccept ≤ eventProb explained + εDHK)
    (hExplainedSubset : ∀ e : AffineProjectionQuotientEdge G r, explained e →
      listProjectionCompatible
        (leftValueList G Good (candLabU G Dec) lam0U)
        (rightValueList G Good (candLabV G Dec) lam0V) e)
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r)
            (LUlist G Good (candLabU G Dec) lam0U)
            (LVlist G Good (candLabV G Dec) lam0V)) ≤ χ)
    (houterSound : G.ListSound NU NV sList)
    (hLU : ∀ u, (LUlist G Good (candLabU G Dec) lam0U u).card ≤ NU)
    (hLV : ∀ v, (LVlist G Good (candLabV G Dec) lam0V v).card ≤ NV)
    (hbudget : χ + sList + εDHK ≤ 1 / 4) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * leftConsistencyValue + wR * rightConsistencyValue + wP * projectionValue
      ≤ 1 - 3 * wP / 4 := by
  have hprojmass :=
    additive_projectionValue_le_compatibleMass_eps G Dec Good lam0U lam0V
      fullAccept explained (εDHK := εDHK) (projectionValue := projectionValue)
      hProj hAccept hExplainedSubset
  have houter :
      G.listValue
          (LUlist G Good (candLabU G Dec) lam0U)
          (LVlist G Good (candLabV G Dec) lam0V) ≤ sList :=
    houterSound _ _ hLU hLV
  have hcompat :=
    SupportedRouteFinal.candidate_compatibleMass_le_chi_add_sList G Dec Good lam0U lam0V
      hcollision houter
  have hVP_bound :
      projectionValue ≤
        K * (1 - leftConsistencyValue) + K * (1 - rightConsistencyValue)
          + (χ + sList + εDHK) :=
    supportedRoute_projectionValue_le_eps
      (K := K) (VL := leftConsistencyValue) (VR := rightConsistencyValue)
      (projectionValue := projectionValue)
      (compatibleMass :=
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)))
      (εDHK := εDHK) (χ := χ) (sList := sList) (B := χ + sList + εDHK)
      hK0 hVL1 hVR1 rfl hprojmass hcompat
  exact UniqueGames.ConstantRegime.mixedValue_le_constantGap_additive_chosenWeights
    (K := K) (B := χ + sList + εDHK)
    (VL := leftConsistencyValue) (VR := rightConsistencyValue) (VP := projectionValue)
    hK0 hbudget hVL1 hVR1 hVP_bound

end

end SupportedRouteEpsilon
end UniqueGames.ConstantRegime
