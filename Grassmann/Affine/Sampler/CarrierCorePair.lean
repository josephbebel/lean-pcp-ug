import Grassmann.Affine.Sampler.CorePair
import Grassmann.Affine.Flat.QuotientCounts

/-!
# Core-pair sampler marginals for affine flats

The core-pair sampler on affine flats (`CarrierAffFlat`) chooses a `t`-flat `C` (the core), two
`h`-flats containing it, and a point of `C`. This file proves the counting fact behind its
marginals: for a fixed incident pair (an `h`-flat and a point of it), the number of ways to choose
a `t`-core through the point inside the flat and a second `h`-flat containing the core does not
depend on the incident pair. Consequently the left and right marginals of the core-pair sampler
are the uniform incidence sampler on (flat, point) pairs (`corePair_leftMarginal_eq_viewFirst`,
`corePair_rightMarginal_eq_viewFirst`).
-/

namespace Grassmann.Affine

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The core-pair geometry on affine flats: cores are `t`-flats, views are `h`-flats, and
containment and point membership are inclusion of point sets. -/
def corePairGeometry (t h : ℕ) :
    CorePairGeometry (CarrierAffFlat K V t) (CarrierAffFlat K V h) V where
  coreInView C S := Contains C S
  pointInCore C x := x ∈ C.carrier
  viewContains S x := x ∈ S.carrier
  point_mem_of_core_mem := by
    intro C S x hxC hCS
    exact hCS hxC

/--
Left-lift data over an incident pair `(S, x)`: a `t`-core through `x` inside `S`, and a second
`h`-flat containing that core.
-/
def LeftLiftData {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) : Type _ :=
  Σ C : CoresInThrough R.1 R.2.1 t, Containing C.1 h

instance instFintypeLeftLiftData [Fintype V] {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype (LeftLiftData (K := K) (V := V) R) := by
  classical
  unfold LeftLiftData
  infer_instance

/--
Right-lift data over an incident pair `(T, x)`: a `t`-core through `x` inside `T`, and a second
`h`-flat containing that core. It is the same type as `LeftLiftData`.
-/
def RightLiftData {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) : Type _ :=
  Σ C : CoresInThrough R.1 R.2.1 t, Containing C.1 h

instance instFintypeRightLiftData [Fintype V] {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype (RightLiftData (K := K) (V := V) R) := by
  classical
  unfold RightLiftData
  infer_instance

/-- The fiber of the left incidence map of the core-pair sampler over `R` is equivalent to the
left-lift data over `R`. -/
def leftIncidentFiberEquivLeftLiftData {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    RegularMap.Fiber
        (CorePairGeometry.PairSample.leftIncident
          (G := corePairGeometry (K := K) (V := V) t h)) R ≃
      LeftLiftData (K := K) (V := V) R where
  toFun A :=
    let sample := A.1
    have hleft : sample.left = R.1 := by
      simpa [CorePairGeometry.PairSample.leftIncident] using congrArg Sigma.fst A.2
    have hpoint : sample.point = R.2.1 := by
      simpa [CorePairGeometry.PairSample.leftIncident,
        PCP.IncidenceSampler.Incidence.viewSamplePoint] using
        congrArg
          ((corePairGeometry (K := K) (V := V) t h).incidence.viewSamplePoint) A.2
    ⟨⟨sample.core, by
      constructor
      · rw [← hpoint]
        exact sample.point_mem
      · rw [← hleft]
        exact sample.left_mem⟩, ⟨sample.right, sample.right_mem⟩⟩
  invFun A :=
    ⟨{
      core := A.1.1
      left := R.1
      right := A.2.1
      point := R.2.1
      left_mem := A.1.2.2
      right_mem := A.2.2
      point_mem := A.1.2.1
    }, by
      apply Sigma.ext rfl
      rfl
    ⟩
  left_inv A := by
    apply Subtype.ext
    cases A with
    | mk sample hsample =>
      cases hsample
      rfl
  right_inv A := by
    cases A with
    | mk C T =>
      cases C
      cases T
      rfl

/-- The fiber of the right incidence map of the core-pair sampler over `R` is equivalent to the
right-lift data over `R`. -/
def rightIncidentFiberEquivRightLiftData {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    RegularMap.Fiber
        (CorePairGeometry.PairSample.rightIncident
          (G := corePairGeometry (K := K) (V := V) t h)) R ≃
      RightLiftData (K := K) (V := V) R where
  toFun A :=
    let sample := A.1
    have hright : sample.right = R.1 := by
      simpa [CorePairGeometry.PairSample.rightIncident] using congrArg Sigma.fst A.2
    have hpoint : sample.point = R.2.1 := by
      simpa [CorePairGeometry.PairSample.rightIncident,
        PCP.IncidenceSampler.Incidence.viewSamplePoint] using
        congrArg
          ((corePairGeometry (K := K) (V := V) t h).incidence.viewSamplePoint) A.2
    ⟨⟨sample.core, by
      constructor
      · rw [← hpoint]
        exact sample.point_mem
      · rw [← hright]
        exact sample.right_mem⟩, ⟨sample.left, sample.left_mem⟩⟩
  invFun A :=
    ⟨{
      core := A.1.1
      left := A.2.1
      right := R.1
      point := R.2.1
      left_mem := A.2.2
      right_mem := A.1.2.2
      point_mem := A.1.2.1
    }, by
      apply Sigma.ext rfl
      rfl
    ⟩
  left_inv A := by
    apply Subtype.ext
    cases A with
    | mk sample hsample =>
      cases hsample
      rfl
  right_inv A := by
    cases A with
    | mk C T =>
      cases C
      cases T
      rfl

instance instFintypeLeftIncidentFiber [Fintype V] {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype
      (RegularMap.Fiber
        (CorePairGeometry.PairSample.leftIncident
          (G := corePairGeometry (K := K) (V := V) t h)) R) :=
  Fintype.ofEquiv (LeftLiftData (K := K) (V := V) R)
    (leftIncidentFiberEquivLeftLiftData (K := K) (V := V) R).symm

instance instFintypeRightIncidentFiber [Fintype V] {t h : ℕ}
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype
      (RegularMap.Fiber
        (CorePairGeometry.PairSample.rightIncident
          (G := corePairGeometry (K := K) (V := V) t h)) R) :=
  Fintype.ofEquiv (RightLiftData (K := K) (V := V) R)
    (rightIncidentFiberEquivRightLiftData (K := K) (V := V) R).symm

/--
For a fixed incident pair, the number of left lifts is the number of `t`-cores through the point
inside the fixed view, times the number of `h`-flats containing a `t`-flat (which is the same
for every `t`-flat).
-/
theorem card_leftLiftData_eq_mul [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype.card (LeftLiftData (K := K) (V := V) R) =
      Fintype.card (CoresInThrough R.1 R.2.1 t) * Fintype.card (Containing C₀ h) := by
  classical
  unfold LeftLiftData
  change Fintype.card
      (Sigma (fun C : CoresInThrough R.1 R.2.1 t => Containing C.1 h)) =
    Fintype.card (CoresInThrough R.1 R.2.1 t) * Fintype.card (Containing C₀ h)
  rw [Fintype.card_sigma]
  calc
    (∑ C : CoresInThrough R.1 R.2.1 t, Fintype.card (Containing C.1 h)) =
        ∑ _C : CoresInThrough R.1 R.2.1 t, Fintype.card (Containing C₀ h) := by
          apply Finset.sum_congr rfl
          intro C _hC
          exact card_containing_eq_card_containing ht C.1 C₀
    _ = Fintype.card (CoresInThrough R.1 R.2.1 t) *
        Fintype.card (Containing C₀ h) := by
          simp [mul_comm]

/-- Left-lift cardinality is independent of the incident pair. -/
theorem card_leftLiftData_eq_card_leftLiftData [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R R' : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype.card (LeftLiftData (K := K) (V := V) R) =
      Fintype.card (LeftLiftData (K := K) (V := V) R') := by
  rw [card_leftLiftData_eq_mul ht C₀ R, card_leftLiftData_eq_mul ht C₀ R']
  rw [card_coresInThrough_eq_card_coresInThrough R.1 R'.1 R.2.2 R'.2.2]

/-- Right-lift cardinality is independent of the incident pair. -/
theorem card_rightLiftData_eq_card_rightLiftData [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R R' : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype.card (RightLiftData (K := K) (V := V) R) =
      Fintype.card (RightLiftData (K := K) (V := V) R') := by
  exact card_leftLiftData_eq_card_leftLiftData ht C₀ R R'

/-- Left incident fibers have the same cardinality for every incident pair. -/
theorem card_leftIncidentFiber_eq_card_leftIncidentFiber [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R R' : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype.card
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.leftIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R) =
      Fintype.card
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.leftIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R') := by
  calc
    Fintype.card
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.leftIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R) =
        Fintype.card (LeftLiftData (K := K) (V := V) R) :=
      Fintype.card_congr (leftIncidentFiberEquivLeftLiftData (K := K) (V := V) R)
    _ = Fintype.card (LeftLiftData (K := K) (V := V) R') :=
      card_leftLiftData_eq_card_leftLiftData ht C₀ R R'
    _ = Fintype.card
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.leftIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R') :=
      (Fintype.card_congr (leftIncidentFiberEquivLeftLiftData (K := K) (V := V) R')).symm

/-- Right incident fibers have the same cardinality for every incident pair. -/
theorem card_rightIncidentFiber_eq_card_rightIncidentFiber [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R R' : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample) :
    Fintype.card
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.rightIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R) =
      Fintype.card
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.rightIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R') := by
  calc
    Fintype.card
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.rightIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R) =
        Fintype.card (RightLiftData (K := K) (V := V) R) :=
      Fintype.card_congr (rightIncidentFiberEquivRightLiftData (K := K) (V := V) R)
    _ = Fintype.card (RightLiftData (K := K) (V := V) R') :=
      card_rightLiftData_eq_card_rightLiftData ht C₀ R R'
    _ = Fintype.card
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.rightIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R') :=
      (Fintype.card_congr (rightIncidentFiberEquivRightLiftData (K := K) (V := V) R')).symm

/--
Left marginal of the core-pair sampler on affine flats: the incident pair (left view, point) of a
uniform core-pair sample is uniform. The constant fiber count is proved above; the nonempty-fiber
hypothesis is discharged from `t ≤ h` in `Grassmann.Affine.Sampler.CarrierNonempty`.
-/
theorem corePair_leftMarginal_eq_viewFirst [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R₀ : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample)
    [∀ R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample,
      Nonempty
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.leftIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R)]
    (E : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample → Prop) :
    Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          E (CorePairGeometry.PairSample.leftIncident R)) =
      Probability.eventProb E := by
  classical
  have : Nonempty (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample := ⟨R₀⟩
  exact CorePairGeometry.leftMarginal_eq_singleView
    (G := corePairGeometry (K := K) (V := V) t h)
    (Fintype.card
      (RegularMap.Fiber
        (CorePairGeometry.PairSample.leftIncident
          (G := corePairGeometry (K := K) (V := V) t h)) R₀))
    (fun R => card_leftIncidentFiber_eq_card_leftIncidentFiber ht C₀ R R₀)
    E

/--
Right marginal of the core-pair sampler on affine flats: the incident pair (right view, point) of
a uniform core-pair sample is uniform.
-/
theorem corePair_rightMarginal_eq_viewFirst [Fintype V] {t h : ℕ} (ht : t ≤ h)
    (C₀ : CarrierAffFlat K V t)
    (R₀ : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample)
    [∀ R : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample,
      Nonempty
        (RegularMap.Fiber
          (CorePairGeometry.PairSample.rightIncident
            (G := corePairGeometry (K := K) (V := V) t h)) R)]
    (E : (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample → Prop) :
    Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          E (CorePairGeometry.PairSample.rightIncident R)) =
      Probability.eventProb E := by
  classical
  have : Nonempty (corePairGeometry (K := K) (V := V) t h).incidence.ViewSample := ⟨R₀⟩
  exact CorePairGeometry.rightMarginal_eq_singleView
    (G := corePairGeometry (K := K) (V := V) t h)
    (Fintype.card
      (RegularMap.Fiber
        (CorePairGeometry.PairSample.rightIncident
          (G := corePairGeometry (K := K) (V := V) t h)) R₀))
    (fun R => card_rightIncidentFiber_eq_card_rightIncidentFiber ht C₀ R R₀)
    E

end CarrierAffFlat

end

end Grassmann.Affine
