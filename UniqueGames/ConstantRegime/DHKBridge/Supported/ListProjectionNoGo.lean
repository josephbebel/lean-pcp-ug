import UniqueGames.ConstantRegime.DHKBridge.Supported.SampledAdditiveNoGo
import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.ListF2

/-!
# Zero-list obstruction for the normalized sampled projection route

The normalized list-projection endpoint cannot be produced with a zero endpoint-list budget when
the consistency coefficient is `K = 0` and the projection value exceeds the local threshold.

Indeed, a zero global-list budget makes the corresponding global list empty.  Every
list-compatible edge is then a noncover edge on that endpoint.  The zero noncover budget forces
the compatible mass to be at most zero, so the normalized projection inequality forces the
projection value to be at most its threshold.

At `rho = 1`, a labeling constant on every auxiliary vertex has projection value one.  Thus the
the retired `SupportedPerInstanceOutput` producer, which quantified over arbitrary `NU` and `NV`, is
uninhabited whenever either budget is zero and `tauP < 1`.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedListProjectionNoGo

open scoped BigOperators
open AffineProjectionQuotientEdge
open SupportedSampledAdditiveNoGo

noncomputable section

local instance instFactNatPrimeTwo_supportedListProjectionNoGo : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedListProjectionNoGo : NeZero 2 :=
  ⟨by decide⟩

universe u v

/--
Any exact-cover list-projection output above its local threshold has nonempty endpoint-list
budgets.  This is a necessary condition on the live `hdecoded` interface, independent of the
particular local decoder.
-/
theorem listProjectionDecodedOutput_endpointBudgets_pos_of_tau_lt_projection
    {Labeling : Type*} {D r NU NV : ℕ}
    {G : AffineProjectionOuter.{u, v} 2 D}
    {M : MixedGrassmannUG Labeling}
    {τP : ℝ} {ℓ : Labeling}
    (hτP1 : τP ≤ 1)
    (hhigh : τP < M.projectionValue ℓ)
    (out : MixedGrassmannUG.ListProjectionDecodedOutput
      (D := D) (r := r) G M NU NV τP 0 ℓ) :
    0 < NU ∧ 0 < NV := by
  classical
  constructor
  · by_contra hNUpos
    have hNU : NU = 0 := Nat.eq_zero_of_not_pos hNUpos
    have hLU : ∀ u, out.LU u = ∅ := by
      intro u
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp (hNU ▸ out.leftCard_le u))
    have hpoint :
        ∀ e : AffineProjectionQuotientEdge G r,
          listProjectionCompatible out.leftValue out.rightValue e →
            listLeftNoncover out.leftValue out.LU e := by
      intro e hcompatible hcover
      rcases hcompatible with ⟨a, haLeft, _haRight⟩
      rcases hcover a haLeft with ⟨lamU, hlamU, _heval⟩
      rw [hLU e.u] at hlamU
      simp at hlamU
    have hmass :
        CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible out.leftValue out.rightValue) ≤
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listLeftNoncover out.leftValue out.LU) :=
      CompatibleEdgeMass.weightedMass_mono
        (uniformEdgeWeight (G := G) (r := r)) hpoint
    have hnoncover :
        CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listLeftNoncover out.leftValue out.LU) ≤ 0 := by
      simpa using out.leftNoncover
    have hcompatible :
        CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible out.leftValue out.rightValue) ≤ 0 :=
      le_trans hmass hnoncover
    have hcoef : 0 ≤ 1 - τP := by
      linarith
    have hmul :
        (1 - τP) *
            CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (listProjectionCompatible out.leftValue out.rightValue) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef hcompatible
    linarith [out.projection]
  · by_contra hNVpos
    have hNV : NV = 0 := Nat.eq_zero_of_not_pos hNVpos
    have hLV : ∀ v, out.LV v = ∅ := by
      intro v
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp (hNV ▸ out.rightCard_le v))
    have hpoint :
        ∀ e : AffineProjectionQuotientEdge G r,
          listProjectionCompatible out.leftValue out.rightValue e →
            listRightNoncover out.rightValue out.LV e := by
      intro e hcompatible hcover
      rcases hcompatible with ⟨a, _haLeft, haRight⟩
      rcases hcover a haRight with ⟨lamV, hlamV, _heval⟩
      rw [hLV (G.edgeVertex e.u e.k)] at hlamV
      simp at hlamV
    have hmass :
        CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible out.leftValue out.rightValue) ≤
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listRightNoncover out.rightValue out.LV) :=
      CompatibleEdgeMass.weightedMass_mono
        (uniformEdgeWeight (G := G) (r := r)) hpoint
    have hnoncover :
        CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listRightNoncover out.rightValue out.LV) ≤ 0 := by
      simpa using out.rightNoncover
    have hcompatible :
        CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible out.leftValue out.rightValue) ≤ 0 :=
      le_trans hmass hnoncover
    have hcoef : 0 ≤ 1 - τP := by
      linarith
    have hmul :
        (1 - τP) *
            CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (listProjectionCompatible out.leftValue out.rightValue) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef hcompatible
    linarith [out.projection]

/--
The decisive specialization for the current normalized producer: a constant auxiliary labeling at
`rho = 1` has projection value one, so an exact-cover decoded output with `tauP < 1` cannot have a
zero endpoint-list budget.
-/
theorem not_nonempty_listProjectionDecodedOutput_const_of_zero_endpointBudget
    {D r R NU NV : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (c : AuxiliaryNativeMixedGrassmannLabel)
    (leftConsistencyValue rightConsistencyValue :
      (AuxiliaryNativeMixedGrassmannVertex G r →
        AuxiliaryNativeMixedGrassmannLabel) → ℝ)
    {τP : ℝ} (hτP : τP < 1)
    (hzero : NU = 0 ∨ NV = 0) :
    ¬ Nonempty
      (MixedGrassmannUG.ListProjectionDecodedOutput
        (D := D) (r := r) G
        (mixedGrassmannUGChosenWeights 0
          leftConsistencyValue rightConsistencyValue
          (auxiliaryProjectionGame (G := G) (r := r) ιA
            (show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num)).val)
        NU NV τP 0 (fun _ => c)) := by
  rintro ⟨out⟩
  have hprojection :
      (mixedGrassmannUGChosenWeights 0
          leftConsistencyValue rightConsistencyValue
          (auxiliaryProjectionGame (G := G) (r := r) ιA
            (show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num)).val).projectionValue
        (fun _ => c) = 1 := by
    change
      (auxiliaryProjectionGame (G := G) (r := r) ιA
        (show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num)).val (fun _ => c) = 1
    rw [auxiliaryProjectionGame_value_eq_sampledMass,
      auxiliaryProjectionSampledMass_const_one ιA c]
  have hpos :=
    listProjectionDecodedOutput_endpointBudgets_pos_of_tau_lt_projection
      (hτP1 := le_of_lt hτP)
      (hhigh := by rw [hprojection]; exact hτP)
      out
  rcases hzero with hNU | hNV
  · exact (Nat.ne_of_gt hpos.1) hNU
  · exact (Nat.ne_of_gt hpos.2) hNV

end

end SupportedListProjectionNoGo
end UniqueGames.ConstantRegime
