import Grassmann.Affine.Sampler.CarrierCorePair
import Grassmann.Affine.Flat.Quadrilateral

/-!
# Nonempty fibers for the affine core-pair sampler

`Grassmann.Affine.Sampler.CarrierCorePair` proves that the marginal fibers of the core-pair
sampler on affine flats have constant cardinality, and its marginal theorems take nonempty-fiber
instances. This file constructs elements of those fibers when `t ≤ h`: inside an incident `h`-flat
through a point, choose a `t`-direction below the `h`-direction, take the corresponding core
through the point, and use the `h`-flat itself as the second view containing the core. It then
states the marginal theorems with only the hypothesis `t ≤ h`.
-/

namespace Grassmann.Affine

noncomputable section

namespace LinFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If `t ≤ h`, every `h`-flat has at least one `t`-subflat. -/
theorem nonempty_below_of_le {h t : ℕ} (H : LinFlat K V h) (ht : t ≤ h) :
    Nonempty (Below H t) := by
  rcases exists_containing_submodule
      (K := K) (V := H.carrier) (⊥ : Submodule K H.carrier)
      (h := t) (by simp) (by simpa [H.finrank_eq] using ht) with ⟨T, _hT⟩
  exact ⟨(belowEquivSubspace H).symm T⟩

end LinFlat

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If `t ≤ h`, every incident (`h`-flat, point) pair has a `t`-core through the point inside the
flat. -/
theorem nonempty_coresInThrough_of_le {h t : ℕ} (ht : t ≤ h)
    (S : CarrierAffFlat K V h) {x : V} (hxS : x ∈ S.carrier) :
    Nonempty (CoresInThrough S x t) := by
  rcases LinFlat.nonempty_below_of_le (K := K) (V := V) S.dir ht with ⟨T⟩
  exact ⟨(coresInThroughEquivBelow S hxS).symm T⟩

/-- Left-lift data is nonempty for every incident pair when `t ≤ h`. -/
theorem nonempty_leftLiftData_of_le {t h : ℕ} (ht : t ≤ h)
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Nonempty (LeftLiftData (K := K) (V := V) R) := by
  rcases R with ⟨S, x, hxS⟩
  rcases nonempty_coresInThrough_of_le (K := K) (V := V) ht S hxS with ⟨C⟩
  exact ⟨⟨C, ⟨S, C.2.2⟩⟩⟩

/-- Right-lift data is nonempty for every incident pair when `t ≤ h`. -/
theorem nonempty_rightLiftData_of_le {t h : ℕ} (ht : t ≤ h)
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Nonempty (RightLiftData (K := K) (V := V) R) := by
  rcases R with ⟨S, x, hxS⟩
  rcases nonempty_coresInThrough_of_le (K := K) (V := V) ht S hxS with ⟨C⟩
  exact ⟨⟨C, ⟨S, C.2.2⟩⟩⟩

/-- Left incident fibers of the core-pair sampler are nonempty when `t ≤ h`. -/
theorem nonempty_leftIncidentFiber_of_le {t h : ℕ} (ht : t ≤ h)
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Nonempty
      (RegularMap.Fiber
        (CorePairGeometry.PairSample.leftIncident
          (G := corePairGeometry (K := K) (V := V) t h)) R) := by
  rcases nonempty_leftLiftData_of_le (K := K) (V := V) ht R with ⟨A⟩
  exact ⟨(leftIncidentFiberEquivLeftLiftData (K := K) (V := V) R).symm A⟩

/-- Right incident fibers of the core-pair sampler are nonempty when `t ≤ h`. -/
theorem nonempty_rightIncidentFiber_of_le {t h : ℕ} (ht : t ≤ h)
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Nonempty
      (RegularMap.Fiber
        (CorePairGeometry.PairSample.rightIncident
          (G := corePairGeometry (K := K) (V := V) t h)) R) := by
  rcases nonempty_rightLiftData_of_le (K := K) (V := V) ht R with ⟨A⟩
  exact ⟨(rightIncidentFiberEquivRightLiftData (K := K) (V := V) R).symm A⟩

/--
Left marginal of the core-pair sampler on affine flats, for `t ≤ h`: the incident pair
(left view, point) of a uniform core-pair sample is uniform.
-/
theorem corePair_leftMarginal_eq_viewFirst_of_le [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R₀ : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample)
    (E : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample → Prop) :
    Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          E (CorePairGeometry.PairSample.leftIncident R)) =
      Probability.eventProb E := by
  let :
      ∀ R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample,
        Nonempty
          (RegularMap.Fiber
            (CorePairGeometry.PairSample.leftIncident
              (G := corePairGeometry (K := K) (V := V) t h)) R) :=
    fun R => nonempty_leftIncidentFiber_of_le (K := K) (V := V) ht R
  exact corePair_leftMarginal_eq_viewFirst (K := K) (V := V) ht C₀ R₀ E

/--
Right marginal of the core-pair sampler on affine flats, for `t ≤ h`: the incident pair
(right view, point) of a uniform core-pair sample is uniform.
-/
theorem corePair_rightMarginal_eq_viewFirst_of_le [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R₀ : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample)
    (E : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample → Prop) :
    Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          E (CorePairGeometry.PairSample.rightIncident R)) =
      Probability.eventProb E := by
  let :
      ∀ R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample,
        Nonempty
          (RegularMap.Fiber
            (CorePairGeometry.PairSample.rightIncident
              (G := corePairGeometry (K := K) (V := V) t h)) R) :=
    fun R => nonempty_rightIncidentFiber_of_le (K := K) (V := V) ht R
  exact corePair_rightMarginal_eq_viewFirst (K := K) (V := V) ht C₀ R₀ E

end CarrierAffFlat

end

end Grassmann.Affine
