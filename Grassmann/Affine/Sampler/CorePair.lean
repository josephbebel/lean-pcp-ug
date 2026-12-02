import Mathlib.Data.Fintype.OfMap
import Grassmann.Affine.Flat.Basic

/-!
# Core-pair sampler marginals

Finite sampler bookkeeping for the core-pair sampler (choose a core, two views containing it, and
a point of the core). The affine-geometric count `#{C : x ∈ C ⊆ S}` enters as a constant-fiber
hypothesis; given that count, the left and right marginals of the core-pair sampler are the
ordinary single-view incidence sampler. The count is proved for carrier-level affine flats in
`Grassmann.Affine.Sampler.CarrierCorePair`.
-/

namespace Grassmann.Affine

open scoped BigOperators
open Probability Codes

noncomputable section

namespace RegularMap

variable {α β : Type*}

/-- The fiber `{a // f a = b}` of a map `f` over `b`. -/
def Fiber (f : α → β) (b : β) : Type _ :=
  {a : α // f a = b}

/-- A type is equivalent to the sigma type over the fibers of any map out of it. -/
def sigmaFiberEquiv (f : α → β) : α ≃ Σ b : β, Fiber f b where
  toFun a := ⟨f a, ⟨a, rfl⟩⟩
  invFun s := s.2.1
  left_inv _ := rfl
  right_inv s := by
    cases s with
    | mk b a =>
      cases a with
      | mk a ha =>
        dsimp [Fiber] at ha ⊢
        subst b
        rfl

/--
If every fiber of a finite map has the same nonzero cardinality, pulling an
event back along the map preserves uniform event probability.
-/
theorem eventProb_preimage_eq_of_fiber_card_const
    [Fintype α] [Fintype β] [Nonempty β]
    (f : α → β)
    [∀ b : β, Fintype (Fiber f b)]
    [∀ b : β, Nonempty (Fiber f b)]
    (fiberCard : ℕ)
    (hfiberCard : ∀ b : β, Fintype.card (Fiber f b) = fiberCard)
    (E : β → Prop) :
    eventProb (fun a : α => E (f a)) = eventProb E := by
  classical
  have hequiv :
      eventProb (fun a : α => E (f a)) =
        eventProb (fun s : Σ b : β, Fiber f b => E s.1) := by
    refine eventProb_equiv (sigmaFiberEquiv f)
      (fun a : α => E (f a))
      (fun s : Σ b : β, Fiber f b => E s.1) ?_
    intro a
    rfl
  have hsigma :
      eventProb (fun s : Σ b : β, Fiber f b => E s.1) =
        Probability.avg
          (fun b : β => eventProb (fun _a : Fiber f b => E b)) := by
    exact
      (PCP.IncidenceSampler.Incidence.eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
        (α := β) (β := fun b => Fiber f b)
        (n := fiberCard) hfiberCard
        (E := fun s : Σ b : β, Fiber f b => E s.1))
  have hfiber :
      (fun b : β => eventProb (fun _a : Fiber f b => E b)) =
        fun b : β => Agreement.propIndicator (E b) := by
    funext b
    by_cases hE : E b
    · unfold eventProb Probability.avg
      simp [Agreement.propIndicator, hE]
    · have heq :
          (fun _a : Fiber f b => E b) =
            fun _a : Fiber f b => False := by
        funext a
        simp [hE]
      rw [heq, eventProb_false]
      simp [Agreement.propIndicator, hE]
  rw [hequiv, hsigma, hfiber]
  rfl

end RegularMap

/-- Abstract data for a core/intersection pair sampler: incidence relations "core `C` lies in
view `S`", "point `x` lies in core `C`" and "view `S` contains point `x`", with the
compatibility that a point of a core lies in every view containing that core. -/
structure CorePairGeometry (Core View Point : Type*) where
  coreInView : Core → View → Prop
  pointInCore : Core → Point → Prop
  viewContains : View → Point → Prop
  point_mem_of_core_mem :
    ∀ {C : Core} {S : View} {x : Point},
      pointInCore C x → coreInView C S → viewContains S x

namespace CorePairGeometry

variable {Core View Point : Type*}
variable (G : CorePairGeometry Core View Point)

/-- Single-view incidence relation induced by a core-pair geometry. -/
def incidence : PCP.IncidenceSampler.Incidence View Point where
  contains S x := G.viewContains S x

/-- A sample from the core-pair sampler: choose a core, two containing views, and a point in it. -/
structure PairSample where
  core : Core
  left : View
  right : View
  point : Point
  left_mem : G.coreInView core left
  right_mem : G.coreInView core right
  point_mem : G.pointInCore core point

/-- Tuple presentation of a core-pair sample, used only for finite instances. -/
abbrev PairTuple : Type _ :=
  ((Core × View) × View) × Point

/-- The core component of a tuple-form pair sample. -/
def tupleCore (R : PairTuple (Core := Core) (View := View) (Point := Point)) : Core :=
  R.1.1.1

/-- The left view component of a tuple-form pair sample. -/
def tupleLeft (R : PairTuple (Core := Core) (View := View) (Point := Point)) : View :=
  R.1.1.2

/-- The right view component of a tuple-form pair sample. -/
def tupleRight (R : PairTuple (Core := Core) (View := View) (Point := Point)) : View :=
  R.1.2

/-- The point component of a tuple-form pair sample. -/
def tuplePoint (R : PairTuple (Core := Core) (View := View) (Point := Point)) : Point :=
  R.2

/-- A tuple `(C, S, T, x)` is a valid pair sample: `C` lies in both views `S` and `T`, and `x`
lies in `C`. -/
def pairTupleGood (R : PairTuple (Core := Core) (View := View) (Point := Point)) : Prop :=
  G.coreInView (tupleCore R) (tupleLeft R) ∧
    G.coreInView (tupleCore R) (tupleRight R) ∧
      G.pointInCore (tupleCore R) (tuplePoint R)

/-- The structure form of a pair sample is equivalent to its tuple subtype. -/
def pairSampleEquivSubtype :
    G.PairSample ≃ {R : PairTuple (Core := Core) (View := View) (Point := Point) //
      G.pairTupleGood R} where
  toFun R :=
    ⟨(((R.core, R.left), R.right), R.point), ⟨R.left_mem, R.right_mem, R.point_mem⟩⟩
  invFun R := {
    core := tupleCore R.1
    left := tupleLeft R.1
    right := tupleRight R.1
    point := tuplePoint R.1
    left_mem := R.2.1
    right_mem := R.2.2.1
    point_mem := R.2.2.2
  }
  left_inv R := by
    cases R
    rfl
  right_inv R := by
    cases R with
    | mk R hR =>
      cases R with
      | mk R point =>
        cases R with
        | mk R right =>
          cases R with
          | mk core left =>
            rfl

namespace PairSample

variable {G}

instance [Fintype Core] [Fintype View] [Fintype Point] : Fintype G.PairSample := by
  classical
  exact Fintype.ofEquiv
    {R : PairTuple (Core := Core) (View := View) (Point := Point) // G.pairTupleGood R}
    (pairSampleEquivSubtype (G := G)).symm

/-- Left incident pair `(S,x)` obtained from a core-pair sample. -/
def leftIncident (R : G.PairSample) : G.incidence.ViewSample :=
  ⟨R.left, ⟨R.point, G.point_mem_of_core_mem R.point_mem R.left_mem⟩⟩

/-- Right incident pair `(T,x)` obtained from a core-pair sample. -/
def rightIncident (R : G.PairSample) : G.incidence.ViewSample :=
  ⟨R.right, ⟨R.point, G.point_mem_of_core_mem R.point_mem R.right_mem⟩⟩

end PairSample

/--
Left marginal of the core-pair sampler.  It is the single-view incidence
sampler once every incident `(S,x)` has the same number of core-pair lifts.
-/
theorem leftMarginal_eq_singleView
    [Fintype Core] [Fintype View] [Fintype Point] [Nonempty (G.incidence.ViewSample)]
    [∀ R : G.incidence.ViewSample,
      Fintype (RegularMap.Fiber (PairSample.leftIncident (G := G)) R)]
    [∀ R : G.incidence.ViewSample,
      Nonempty (RegularMap.Fiber (PairSample.leftIncident (G := G)) R)]
    (fiberCard : ℕ)
    (hfiberCard :
      ∀ R : G.incidence.ViewSample,
        Fintype.card (RegularMap.Fiber (PairSample.leftIncident (G := G)) R) = fiberCard)
    (E : G.incidence.ViewSample → Prop) :
    eventProb (fun R : G.PairSample => E (PairSample.leftIncident R)) =
      eventProb E := by
  classical
  exact RegularMap.eventProb_preimage_eq_of_fiber_card_const
    (PairSample.leftIncident (G := G)) fiberCard hfiberCard E

/--
Right marginal of the core-pair sampler.  This is symmetric to
`leftMarginal_eq_singleView`.
-/
theorem rightMarginal_eq_singleView
    [Fintype Core] [Fintype View] [Fintype Point] [Nonempty (G.incidence.ViewSample)]
    [∀ R : G.incidence.ViewSample,
      Fintype (RegularMap.Fiber (PairSample.rightIncident (G := G)) R)]
    [∀ R : G.incidence.ViewSample,
      Nonempty (RegularMap.Fiber (PairSample.rightIncident (G := G)) R)]
    (fiberCard : ℕ)
    (hfiberCard :
      ∀ R : G.incidence.ViewSample,
        Fintype.card (RegularMap.Fiber (PairSample.rightIncident (G := G)) R) = fiberCard)
    (E : G.incidence.ViewSample → Prop) :
    eventProb (fun R : G.PairSample => E (PairSample.rightIncident R)) =
      eventProb E := by
  classical
  exact RegularMap.eventProb_preimage_eq_of_fiber_card_const
    (PairSample.rightIncident (G := G)) fiberCard hfiberCard E

end CorePairGeometry

end

end Grassmann.Affine
