import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.NativeFinalF2
import UniqueGames.ConstantRegime.DHKBridge.Supported.RouteUnconditional

/-!
# NO-case soundness of the concrete native game via the supported scalar engine (note §12)

This module grafts the supported-DHK scalar engine
`UniqueGames.ConstantRegime.SupportedRouteUnconditional.supportedRoute_mixedValue_le_constantGap_unconditional`
(`wL·V_L + wR·V_R + wP·V_P ≤ 1 − (3/4)·wP`, `wP = 1/(4(1+K))`) onto the **concrete** native
mixed-Grassmann game `concreteNativeMixedGrassmannChosenUG`, using the value decomposition
`nativeMixedGrassmannUG_value_eq_chosenWeights_concrete`.

`supported_concreteGame_val_le_constantGap` is the per-labeling NO-case bound; it forwards the
supported-DHK decoding seam (the candidate decoder, good set, edge predicates, and the §I.11/§II.6
seams `hProj`/`hAccept`/`hExplainedSubset`, collision and outer list soundness) to the engine,
exactly as the singleton route forwards its `hdecoded` seam.  Discharging these seams from the
actual DHK supported sampler is the job of the compiler layer (M2/M3); here they are carried.

`supported_s0_lt_one` is the base-soundness strict bound (note §9.3).

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedNoCaseConcreteGame

open PCP.DHK
open ConstantRegime.SupportedSemantics
open UniqueGames.ConstantRegime.AffineProjectionQuotientEdge Probability

noncomputable section

local instance instFactNatPrimeTwo_supportedNoCase : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedNoCase : NeZero 2 :=
  ⟨by decide⟩

variable {D r R : ℕ}
variable (G : AffineProjectionOuter 2 D)
variable [DecidableEq G.U] [DecidableEq G.V]
variable {Candidate : Type*} [DecidableEq Candidate]

/-- **Base soundness is strictly below one (note §9.3).** `s0 = 1 − (3/4)·wP < 1`. -/
theorem supported_s0_lt_one {K : ℝ} (hK0 : 0 ≤ K) :
    1 - 3 * mixedGrassmannChosenProjectionWeight K / 4 < 1 := by
  have hwP_pos := mixedGrassmannChosenProjectionWeight_pos (K := K) hK0
  linarith

omit [DecidableEq Candidate] in
/--
**Per-labeling NO-case constant gap for the concrete native game (note §12 soundness field).**

For the concrete native mixed-Grassmann game, supplying the supported-DHK decoding seam at the
labeling `ℓ` bounds the game value by `s0 = 1 − (3/4)·wP`.  The proof rewrites `game.val` as the
chosen-weight mixed value (`nativeMixedGrassmannUG_value_eq_chosenWeights_concrete`), whose
`.value` unfolds to `wL·V_L + wR·V_R + wP·V_P`, then closes with the supported scalar engine.

`V_L, V_R, V_P` are the three concrete component-game values at `ℓ`; the seam hypotheses are exactly
those consumed by `supportedRoute_mixedValue_le_constantGap_unconditional`. -/
theorem supported_concreteGame_val_le_constantGap
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    (Dec : CandidateDecoder (Candidate := Candidate) G)
    {K : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : RightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : LeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase : (∑ e : RightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel)
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (fullAccept explained : AffineProjectionQuotientEdge G r → Prop)
    {NU NV : ℕ} {δ χ sList : ℝ}
    (hVL1 : (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ≤ 1)
    (hVR1 : (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ≤ 1)
    (hProj :
      (projectionGame (G := G) (r := r) ιA hρ).val ℓ = eventProb fullAccept)
    (hAccept : eventProb fullAccept ≤ eventProb explained + 4 * δ)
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
    (hbudget : χ + sList + 4 * δ ≤ 1 / 4) :
    (concreteNativeMixedGrassmannChosenUG
        (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ
      ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 4 := by
  rw [nativeMixedGrassmannUG_value_eq_chosenWeights_concrete
      (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight hleftBase hrightBase ℓ]
  have hengine :=
    ConstantRegime.SupportedRouteUnconditional.supportedRoute_mixedValue_le_constantGap_unconditional
      (G := G) (r := r) Dec Good lam0U lam0V fullAccept explained
      (NU := NU) (NV := NV) (δ := δ)
      (projectionValue := (projectionGame (G := G) (r := r) ιA hρ).val ℓ)
      (leftConsistencyValue := (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ)
      (rightConsistencyValue := (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ)
      (χ := χ) (sList := sList) (K := K)
      hK0 hVL1 hVR1 hProj hAccept hExplainedSubset hcollision houterSound hLU hLV hbudget
  simpa [MixedGrassmannUG.value, mixedGrassmannUGChosenWeights,
    mixedGrassmannChosenProjectionWeight, mixedGrassmannChosenSideWeight] using hengine

end

end SupportedNoCaseConcreteGame
end UniqueGames.ConstantRegime
