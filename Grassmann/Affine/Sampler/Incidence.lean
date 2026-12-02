import Grassmann.Affine.Flat.Carrier
import PCP.LDT.IncidenceSampler

/-!
# Incidence sampler for affine flats

The incidence between `d`-dimensional affine flats (`CarrierAffFlat`, a direction subspace together
with a coset) and points of `V`, as an instance of `PCP.IncidenceSampler.Incidence`. Every flat
contains `|K|^d` points and every point lies on the same number of flats (a Gaussian binomial), so
the incidence is biregular. This gives the equality of the view-first and point-first averages and
point-marginal domination: the point of a uniform incident (flat, point) pair is uniform.
-/

namespace Grassmann.Affine

open scoped BigOperators
open Probability

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

/-- Incidence between `d`-dimensional affine flats and points: a flat contains the points of its
point set. -/
def incidence (d : ℕ) : PCP.IncidenceSampler.Incidence (CarrierAffFlat K V d) V where
  contains F x := x ∈ F.carrier

instance incidenceViewFiberNonempty (F : CarrierAffFlat K V d) :
    Nonempty ((incidence (K := K) (V := V) d).ViewFiber F) :=
  ⟨⟨rep F, mk_rep F⟩⟩

/-- The view fiber of the incidence relation over a flat is the flat's point set. -/
def viewFiberEquivPointSet (F : CarrierAffFlat K V d) :
    (incidence (K := K) (V := V) d).ViewFiber F ≃ F.PointSet where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by
    cases x
    rfl
  right_inv x := by
    cases x
    rfl

/-- The point fiber of the incidence relation over `x` is the type of `d`-flats through `x`. -/
def pointFiberEquivThrough (x : V) :
    (incidence (K := K) (V := V) d).PointFiber x ≃ Through (K := K) (V := V) x d where
  toFun F := ⟨F.1, F.2⟩
  invFun F := ⟨F.1, F.2⟩
  left_inv F := by
    cases F
    rfl
  right_inv F := by
    cases F
    rfl

instance incidencePointFiberNonempty [∀ x : V, Nonempty (Through (K := K) (V := V) x d)]
    (x : V) : Nonempty ((incidence (K := K) (V := V) d).PointFiber x) := by
  rcases (inferInstance : Nonempty (Through (K := K) (V := V) x d)) with ⟨F⟩
  exact ⟨⟨F.1, F.2⟩⟩

/-- Every `d`-dimensional affine flat contains `|K|^d` points. -/
theorem incidence_viewFiber_card_eq_pow_card [Fintype K] [Fintype V]
    (F : CarrierAffFlat K V d) :
    Fintype.card ((incidence (K := K) (V := V) d).ViewFiber F) =
      Fintype.card K ^ d := by
  calc
    Fintype.card ((incidence (K := K) (V := V) d).ViewFiber F) =
        Fintype.card F.PointSet :=
      Fintype.card_congr (viewFiberEquivPointSet (K := K) (V := V) F)
    _ = Fintype.card K ^ d :=
      card_pointSet_eq_pow_card F

/-- Every point lies on `LinFlat.gaussianBinom K V d` affine `d`-flats. -/
theorem incidence_pointFiber_card_eq_gaussianBinom [Fintype V] (x : V) :
    Fintype.card ((incidence (K := K) (V := V) d).PointFiber x) =
      LinFlat.gaussianBinom K V d := by
  calc
    Fintype.card ((incidence (K := K) (V := V) d).PointFiber x) =
        Fintype.card (Through (K := K) (V := V) x d) :=
      Fintype.card_congr (pointFiberEquivThrough (K := K) (V := V) (d := d) x)
    _ = LinFlat.gaussianBinom K V d :=
      card_through_eq_gaussianBinom (K := K) (V := V) x

/--
For any event on incident `(flat, point)` samples, averaging first over flats and then points
equals averaging first over points and then containing flats.
-/
theorem viewFirst_avg_eq_pointFirst_avg
    [Fintype K] [Fintype V] [Nonempty V] [Nonempty (CarrierAffFlat K V d)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x d)]
    (E : (incidence (K := K) (V := V) d).ViewSample → Prop) :
    Probability.avg (fun F : CarrierAffFlat K V d =>
        eventProb
          (fun x : (incidence (K := K) (V := V) d).ViewFiber F => E ⟨F, x⟩)) =
      Probability.avg (fun x : V =>
        eventProb
          (fun F : (incidence (K := K) (V := V) d).PointFiber x =>
            E (((incidence (K := K) (V := V) d).viewPointEquiv).symm ⟨x, F⟩))) := by
  classical
  exact (incidence (K := K) (V := V) d).viewFiber_avg_eq_pointFiber_avg
    (Fintype.card K ^ d)
    (LinFlat.gaussianBinom K V d)
    (incidence_viewFiber_card_eq_pow_card (K := K) (V := V))
    (incidence_pointFiber_card_eq_gaussianBinom (K := K) (V := V))
    E

/-- The point-fiber cardinality is independent of the point. -/
theorem incidence_pointFiber_card_eq [Fintype V] (x y : V) :
    Fintype.card ((incidence (K := K) (V := V) d).PointFiber x) =
      Fintype.card ((incidence (K := K) (V := V) d).PointFiber y) := by
  rw [incidence_pointFiber_card_eq_gaussianBinom (K := K) (V := V) x,
    incidence_pointFiber_card_eq_gaussianBinom (K := K) (V := V) y]

/--
Point-marginal domination for the affine incidence sampler: for any event `A` on incident
(flat, point) pairs and any point event `E`, the probability of `A` and `E` at the sampled point is
at most the uniform probability of `E`.
-/
theorem pointMarginalDomination
    [Fintype V] [Nonempty V] [Nonempty (CarrierAffFlat K V d)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x d)]
    (basePoint : V)
    (A : (incidence (K := K) (V := V) d).ViewSample → Prop)
    (E : V → Prop) :
    eventProb (fun R : (incidence (K := K) (V := V) d).ViewSample =>
      A R ∧ E ((incidence (K := K) (V := V) d).viewSamplePoint R)) ≤ eventProb E := by
  classical
  exact (incidence (K := K) (V := V) d).viewSample_pointMarginalDomination
    (Fintype.card ((incidence (K := K) (V := V) d).PointFiber basePoint))
    (fun x => incidence_pointFiber_card_eq (K := K) (V := V) x basePoint)
    A E

end CarrierAffFlat

end

end Grassmann.Affine
