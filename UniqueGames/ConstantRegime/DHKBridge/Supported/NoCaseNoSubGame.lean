import UniqueGames.ConstantRegime.DHKBridge.Supported.NoSubProjectionGame
import UniqueGames.ConstantRegime.DHKBridge.Supported.NoCaseConcreteGame

/-!
# NO-case soundness of the no-subsampling native game (note §12, path A)

This module assembles the no-subsampling projection component `projectionGameNoSub` into a native
mixed-Grassmann game and proves its NO-case constant gap `1 − (3/4)·wP` via the supported scalar
engine.  Because `projectionGameNoSub` has `val ℓ = eventProb (fullAcceptNoSub ℓ)`
(`projectionGameNoSub_val_eq_eventProb_fullAccept`), the engine's `hProj` is now **discharged
internally** — unlike the subsampled route, where it cannot hold.  Only the genuine DHK seams remain
as hypotheses:

* `hAccept` — `eventProb (fullAcceptNoSub ℓ) ≤ eventProb explained + 4δ` (the supported sampler
  bound, transported to the base quotient-edge sampler), and
* `hExplainedSubset` — `explained ⊆ listProjectionCompatible` (§II.6).

The native combiner `nativeMixedGrassmannChosenUG` and its value-decomposition are reused generically
(they need only `tot = 1` for each component, supplied by `projectionGameNoSub_tot_coe_eq_one`).

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedNoCaseNoSubGame

open PCP.DHK
open ConstantRegime.SupportedSemantics
open UniqueGames.ConstantRegime.AffineProjectionQuotientEdge Probability

noncomputable section

local instance instFactNatPrimeTwo_supportedNoSubNoCase : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedNoSubNoCase : NeZero 2 :=
  ⟨by decide⟩

variable {D r R : ℕ}
variable (G : AffineProjectionOuter 2 D)
variable [DecidableEq G.U] [DecidableEq G.V]
variable {Candidate : Type*} [DecidableEq Candidate]

/-- The no-subsampling native mixed-Grassmann game: the two subsampled consistency games plus the
no-subsampling projection component `projectionGameNoSub`. -/
def nativeMixedGrassmannChosenUGNoSub
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    (K : ℝ) (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : RightConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (MixedGrassmannEdge
        (LeftConsistencySampledEdge G r)
        (RightConsistencySampledEdge G r)
        (AffineProjectionQuotientEdge G r)) :=
  nativeMixedGrassmannChosenUG K hK0
    (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight)
    (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight)
    (projectionGameNoSub (G := G) (r := r))

omit [DecidableEq G.U] [DecidableEq G.V] [DecidableEq Candidate] in
/-- Value decomposition for the no-subsampling native game (reuses the generic combiner). -/
theorem nativeMixedGrassmannUGNoSub_value_eq_chosenWeights
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    {K : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : RightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : LeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase : (∑ e : RightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) :
    (nativeMixedGrassmannChosenUGNoSub
        (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ =
      (mixedGrassmannUGChosenWeights K
        (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
        (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
        (projectionGameNoSub (G := G) (r := r)).val).value ℓ :=
  nativeMixedGrassmannChosenUG_value_eq_chosenWeights
    (K := K)
    (leftGame := leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight)
    (rightGame := rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight)
    (projectionGame := projectionGameNoSub (G := G) (r := r))
    hK0
    (leftConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ leftBaseWeight hleftBase)
    (rightConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ rightBaseWeight hrightBase)
    (projectionGameNoSub_tot_coe_eq_one (G := G) (r := r))
    ℓ

omit [DecidableEq Candidate] in
/--
**NO-case constant gap for the no-subsampling native game (path A).** With `hProj` discharged by
`projectionGameNoSub_val_eq_eventProb_fullAccept`, only the DHK seams `hAccept`/`hExplainedSubset`
(plus collision and outer list soundness) are needed, yielding `game.val ℓ ≤ 1 − (3/4)·wP`. -/
theorem supported_noSubGame_val_le_constantGap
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
    (explained : AffineProjectionQuotientEdge G r → Prop)
    {NU NV : ℕ} {δ χ sList : ℝ}
    (hVL1 : (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ≤ 1)
    (hVR1 : (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ≤ 1)
    (hAccept :
      eventProb (fullAcceptNoSub (G := G) (r := r) ℓ) ≤ eventProb explained + 4 * δ)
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
    (nativeMixedGrassmannChosenUGNoSub
        (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ
      ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 4 := by
  rw [nativeMixedGrassmannUGNoSub_value_eq_chosenWeights
      (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight hleftBase hrightBase ℓ]
  have hengine :=
    ConstantRegime.SupportedRouteUnconditional.supportedRoute_mixedValue_le_constantGap_unconditional
      (G := G) (r := r) Dec Good lam0U lam0V
      (fullAcceptNoSub (G := G) (r := r) ℓ) explained
      (NU := NU) (NV := NV) (δ := δ)
      (projectionValue := (projectionGameNoSub (G := G) (r := r)).val ℓ)
      (leftConsistencyValue := (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ)
      (rightConsistencyValue := (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ)
      (χ := χ) (sList := sList) (K := K)
      hK0 hVL1 hVR1
      (projectionGameNoSub_val_eq_eventProb_fullAccept (G := G) (r := r) ℓ)
      hAccept hExplainedSubset hcollision houterSound hLU hLV hbudget
  simpa [MixedGrassmannUG.value, mixedGrassmannUGChosenWeights,
    mixedGrassmannChosenProjectionWeight, mixedGrassmannChosenSideWeight] using hengine

end

end SupportedNoCaseNoSubGame
end UniqueGames.ConstantRegime
