import Grassmann.Affine.Sampler.CarrierNonempty

/-!
# Point-marginal domination for the affine core-pair sampler

The core-pair sampler on affine flats has exact left and right single-view marginals
(`Grassmann.Affine.Sampler.CarrierNonempty`). This file proves the point-level consequence used in
subspace-versus-point stitching arguments in the style of Moshkovitz–Raz and
Dinur–Harsha–Kindler: for any event `A` on core-pair samples and any point event `E`, the
probability of `A` together with `E` at the sampled point is at most the probability of `E` under
the uniform distribution on points.
-/

namespace Grassmann.Affine

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The point sampled by the core-pair sampler on affine flats. -/
def corePairSamplePoint {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).PairSample) : V :=
  R.point

omit [FiniteDimensional K V] in
@[simp]
theorem corePairSamplePoint_eq_leftIncidentPoint {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).PairSample) :
    corePairSamplePoint (K := K) (V := V) R =
      (corePairGeometry (K := K) (V := V) t h).incidence.viewSamplePoint
        (CorePairGeometry.PairSample.leftIncident R) := by
  rfl

omit [FiniteDimensional K V] in
@[simp]
theorem corePairSamplePoint_eq_rightIncidentPoint {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).PairSample) :
    corePairSamplePoint (K := K) (V := V) R =
      (corePairGeometry (K := K) (V := V) t h).incidence.viewSamplePoint
        (CorePairGeometry.PairSample.rightIncident R) := by
  rfl

/--
Point-marginal domination for the core-pair sampler on affine flats: if `t ≤ h`, then for any
event `A` on core-pair samples and any point event `E`, the probability of `A` and `E` (at the
sampled point) is at most the uniform probability of `E`.
-/
theorem corePair_pointMarginalDomination_of_le
    {t h : ℕ}
    [Fintype V] [Nonempty V] [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (ht : t ≤ h)
    (basePoint : V)
    (C₀ : CarrierAffFlat K V t)
    (R₀ : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample)
    (A : (corePairGeometry (K := K) (V := V) t h).PairSample → Prop)
    (E : V → Prop) :
    Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          A R ∧ E (corePairSamplePoint (K := K) (V := V) R)) ≤
      Probability.eventProb E := by
  classical
  let I := (corePairGeometry (K := K) (V := V) t h).incidence
  have hdrop :
      Probability.eventProb
          (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
            A R ∧ E (corePairSamplePoint (K := K) (V := V) R)) ≤
        Probability.eventProb
          (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
            E (corePairSamplePoint (K := K) (V := V) R)) := by
    exact Probability.eventProb_mono fun _R hR => hR.2
  have hleft :
      Probability.eventProb
          (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
            E (corePairSamplePoint (K := K) (V := V) R)) =
        Probability.eventProb (fun R : I.ViewSample => E (I.viewSamplePoint R)) := by
    simpa [I] using
      corePair_leftMarginal_eq_viewFirst_of_le
        (K := K) (V := V) (t := t) (h := h) ht C₀ R₀
        (fun R : I.ViewSample => E (I.viewSamplePoint R))
  have hpoint :
      Probability.eventProb (fun R : I.ViewSample => E (I.viewSamplePoint R)) ≤
        Probability.eventProb E := by
    have hdom :=
      pointMarginalDomination
        (K := K) (V := V) (d := h) basePoint
        (fun _R : I.ViewSample => True) E
    change Probability.eventProb (fun R : (incidence (K := K) (V := V) h).ViewSample =>
      E ((incidence (K := K) (V := V) h).viewSamplePoint R)) ≤ Probability.eventProb E
    simpa using hdom
  exact hdrop.trans (hleft.trans_le hpoint)

end CarrierAffFlat

end

end Grassmann.Affine
