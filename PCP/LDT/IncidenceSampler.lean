import Codes.ListDecoding.LocalDecoding
import Probability.Events.FiniteField

/-!
# Regular finite incidence samplers

This file proves the sampling facts behind regularity claims about affine flats in the analysis
of subspace low-degree tests, for an arbitrary finite incidence relation between views (e.g.
affine flats) and points. A uniformly random incident pair can be drawn view first or point first
(`viewPointEquiv`). When every view contains the same number of points and every point lies in the
same number of views, the view and point marginals are uniform, and averages over view fibers and
over point fibers agree (`viewFiber_avg_eq_pointFiber_avg`). With only constant point fibers, the
probability that the point of an incident pair lies in a set `E` and the pair satisfies some
further event is at most the density of `E` (`viewSample_pointMarginalDomination`).
-/

namespace PCP

open scoped BigOperators

noncomputable section

namespace IncidenceSampler

variable {View Point : Type*}

/-- A finite incidence relation between local views and ambient points: `contains view x` says
that the view contains the point `x`. -/
structure Incidence (View Point : Type*) where
  contains : View → Point → Prop

namespace Incidence
open Probability Codes

variable (I : Incidence View Point)

/-- Points contained in a fixed view. -/
def ViewFiber (view : View) : Type _ :=
  {x : Point // I.contains view x}

/-- Views containing a fixed point. -/
def PointFiber (point : Point) : Type _ :=
  {view : View // I.contains view point}

/-- Incident pairs indexed by the view first: a view together with a point it contains. -/
abbrev ViewSample : Type _ :=
  Σ view : View, I.ViewFiber view

/-- Incident pairs indexed by the point first: a point together with a view containing it. -/
abbrev PointSample : Type _ :=
  Σ point : Point, I.PointFiber point

instance [Fintype Point] (view : View) : Fintype (I.ViewFiber view) := by
  classical
  unfold ViewFiber
  infer_instance

instance [Fintype View] (point : Point) : Fintype (I.PointFiber point) := by
  classical
  unfold PointFiber
  infer_instance

instance [Fintype View] [Fintype Point] : Fintype I.ViewSample := by
  classical
  unfold ViewSample
  infer_instance

instance [Fintype View] [Fintype Point] : Fintype I.PointSample := by
  classical
  unfold PointSample
  infer_instance

/-- Swap the two presentations of the same finite incidence set. -/
def viewPointEquiv : I.ViewSample ≃ I.PointSample where
  toFun r := ⟨r.2.1, ⟨r.1, r.2.2⟩⟩
  invFun r := ⟨r.2.1, ⟨r.1, r.2.2⟩⟩
  left_inv r := by
    cases r with
    | mk view point =>
      cases point
      rfl
  right_inv r := by
    cases r with
    | mk point view =>
      cases view
      rfl

/-- The ambient point of a view-first incidence sample. -/
def viewSamplePoint (r : I.ViewSample) : Point :=
  r.2.1

/-- The local view of a point-first incidence sample. -/
def pointSampleView (r : I.PointSample) : View :=
  r.2.1

/-- Uniform incidence probability is invariant under swapping view-first and point-first indices. -/
theorem eventProb_viewSample_eq_pointSample
    [Fintype View] [Fintype Point]
    (E : I.ViewSample → Prop) :
    eventProb E =
      eventProb (fun r : I.PointSample => E ((I.viewPointEquiv).symm r)) := by
  classical
  exact eventProb_equiv (I.viewPointEquiv) E
    (fun r : I.PointSample => E ((I.viewPointEquiv).symm r))
    (by
      intro r
      simp)

/--
Uniform probability on a dependent sigma type is the average of uniform fiber
probabilities when all fibers have the same nonzero cardinality.
-/
theorem eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
    {α : Type*} {β : α → Type*}
    [Fintype α] [Nonempty α] [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (n : ℕ) (hcard : ∀ a, Fintype.card (β a) = n)
    (E : Sigma β → Prop) :
    eventProb E =
      Probability.avg (fun a : α => eventProb (fun b : β a => E ⟨a, b⟩)) := by
  classical
  change Probability.avg (fun x : Sigma β => Agreement.propIndicator (E x)) =
    Probability.avg
      (fun a : α =>
        Probability.avg (fun b : β a => Agreement.propIndicator (E ⟨a, b⟩)))
  have hn_pos_nat : 0 < n := by
    rcases (inferInstance : Nonempty α) with ⟨a⟩
    rw [← hcard a]
    exact Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn_pos_nat
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hcard_sigma :
      Fintype.card (Sigma β) = Fintype.card α * n := by
    rw [Fintype.card_sigma]
    calc
      (∑ a : α, Fintype.card (β a)) = ∑ _a : α, n := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact hcard a
      _ = Fintype.card α * n := by
        simp
  have hinner :
      (∑ a : α,
          (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) /
            (Fintype.card (β a) : ℝ)) =
        ∑ a : α,
          (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) / (n : ℝ) := by
    apply Finset.sum_congr rfl
    intro a _ha
    rw [hcard a]
  unfold Probability.avg
  rw [Fintype.sum_sigma, hcard_sigma, Nat.cast_mul, hinner]
  field_simp [hn_ne, hα_ne]
  have hsum_div :
      (∑ a : α,
          (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) / (n : ℝ)) =
        (∑ a : α, ∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) / (n : ℝ) := by
    calc
      (∑ a : α,
          (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) / (n : ℝ)) =
          ∑ a : α,
            (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) * (n : ℝ)⁻¹ := by
            apply Finset.sum_congr rfl
            intro a _ha
            rw [div_eq_mul_inv]
      _ =
          (∑ a : α, ∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) *
            (n : ℝ)⁻¹ := by
            rw [Finset.sum_mul]
      _ =
          (∑ a : α, ∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) /
            (n : ℝ) := by
            rw [div_eq_mul_inv]
  rw [hsum_div]
  rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn_ne]

/--
For a finite incidence relation with constant nonempty view fibers, the view
component of a uniform view-first incidence sample is uniform.
-/
theorem viewSample_viewMarginalUniform
    [Fintype View] [Nonempty View] [Fintype Point]
    (viewFiberNonempty : ∀ view : View, Nonempty (I.ViewFiber view))
    (viewFiberCard : ℕ)
    (hViewCard : ∀ view : View, Fintype.card (I.ViewFiber view) = viewFiberCard)
    (E : View → Prop) :
    eventProb (fun sample : I.ViewSample => E sample.1) = eventProb E := by
  classical
  have : ∀ view : View, Nonempty (I.ViewFiber view) := viewFiberNonempty
  have hsample :=
    eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
      (α := View) (β := I.ViewFiber)
      (n := viewFiberCard) hViewCard
      (fun sample : I.ViewSample => E sample.1)
  calc
    eventProb (fun sample : I.ViewSample => E sample.1)
        = Probability.avg
            (fun view : View =>
              eventProb (fun _point : I.ViewFiber view => E view)) := hsample
    _ = eventProb E := by
        unfold eventProb Probability.avg
        apply congrArg (fun x : ℝ => x / (Fintype.card View : ℝ))
        apply Finset.sum_congr rfl
        intro view _hview
        by_cases hE : E view
        · have hcard : (Fintype.card (I.ViewFiber view) : ℝ) ≠ 0 := by
            exact_mod_cast (Fintype.card_ne_zero (α := I.ViewFiber view))
          simp [hE, Finset.sum_const, nsmul_eq_mul, hcard]
        · simp [hE]

/--
For a finite incidence relation with constant nonempty point fibers, the point
component of a uniform point-first incidence sample is uniform.
-/
theorem pointSample_pointMarginalUniform
    [Fintype View] [Fintype Point] [Nonempty Point]
    (pointFiberNonempty : ∀ point : Point, Nonempty (I.PointFiber point))
    (pointFiberCard : ℕ)
    (hPointCard : ∀ point : Point, Fintype.card (I.PointFiber point) = pointFiberCard)
    (E : Point → Prop) :
    eventProb (fun sample : I.PointSample => E sample.1) = eventProb E := by
  classical
  have : ∀ point : Point, Nonempty (I.PointFiber point) := pointFiberNonempty
  have hsigma :
      eventProb (fun sample : I.PointSample => E sample.1) =
        Probability.avg (fun point : Point => eventProb (fun _view : I.PointFiber point => E point)) :=
    eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
      (α := Point) (β := I.PointFiber)
      (n := pointFiberCard) hPointCard
      (fun sample : I.PointSample => E sample.1)
  calc
    eventProb (fun sample : I.PointSample => E sample.1)
        = Probability.avg (fun point : Point => eventProb (fun _view : I.PointFiber point => E point)) :=
          hsigma
    _ = eventProb E := by
          unfold eventProb Probability.avg
          apply congrArg (fun x : ℝ => x / (Fintype.card Point : ℝ))
          apply Finset.sum_congr rfl
          intro point _hpoint
          by_cases hE : E point
          · have hcard : (Fintype.card (I.PointFiber point) : ℝ) ≠ 0 := by
              exact_mod_cast (Fintype.card_ne_zero (α := I.PointFiber point))
            simp [hE, Finset.sum_const, nsmul_eq_mul, hcard]
          · simp [hE]

/--
For a finite incidence relation with constant nonempty view fibers, the view
component of a uniform point-first incidence sample is uniform.
-/
theorem pointSample_viewMarginalUniform
    [Fintype View] [Nonempty View] [Fintype Point]
    (viewFiberNonempty : ∀ view : View, Nonempty (I.ViewFiber view))
    (viewFiberCard : ℕ)
    (hViewCard : ∀ view : View, Fintype.card (I.ViewFiber view) = viewFiberCard)
    (E : View → Prop) :
    eventProb (fun sample : I.PointSample => E (I.pointSampleView sample)) = eventProb E := by
  classical
  have hswap :
      eventProb (fun sample : I.ViewSample => E sample.1) =
        eventProb (fun sample : I.PointSample => E (I.pointSampleView sample)) := by
    rw [I.eventProb_viewSample_eq_pointSample (fun sample : I.ViewSample => E sample.1)]
    apply congrArg eventProb
    funext sample
    cases sample with
    | mk point view =>
      cases view
      rfl
  rw [← hswap]
  exact I.viewSample_viewMarginalUniform viewFiberNonempty viewFiberCard hViewCard E

/--
For a finite incidence relation with constant nonempty point fibers, the point
component of a uniform view-first incidence sample is uniform.
-/
theorem viewSamplePoint_marginalUniform
    [Fintype View] [Fintype Point] [Nonempty Point]
    (pointFiberNonempty : ∀ point : Point, Nonempty (I.PointFiber point))
    (pointFiberCard : ℕ)
    (hPointCard : ∀ point : Point, Fintype.card (I.PointFiber point) = pointFiberCard)
    (E : Point → Prop) :
    eventProb (fun sample : I.ViewSample => E (I.viewSamplePoint sample)) = eventProb E := by
  classical
  have : ∀ point : Point, Nonempty (I.PointFiber point) := pointFiberNonempty
  rw [I.eventProb_viewSample_eq_pointSample
    (fun sample : I.ViewSample => E (I.viewSamplePoint sample))]
  have hpointEvent :
      (fun sample : I.PointSample => E (I.viewSamplePoint ((I.viewPointEquiv).symm sample))) =
        fun sample : I.PointSample => E sample.1 := by
    funext sample
    cases sample with
    | mk point view =>
      cases view
      rfl
  rw [hpointEvent]
  exact I.pointSample_pointMarginalUniform pointFiberNonempty pointFiberCard hPointCard E

/--
For a biregular incidence relation (all view fibers of one size, all point fibers of one size,
all nonempty), averaging an event over a uniform view and a uniform point in it equals averaging
it over a uniform point and a uniform view containing it.
-/
theorem viewFiber_avg_eq_pointFiber_avg
    [Fintype View] [Nonempty View] [Fintype Point] [Nonempty Point]
    [∀ view : View, Nonempty (I.ViewFiber view)]
    [∀ point : Point, Nonempty (I.PointFiber point)]
    (viewFiberCard pointFiberCard : ℕ)
    (hViewCard : ∀ view : View, Fintype.card (I.ViewFiber view) = viewFiberCard)
    (hPointCard : ∀ point : Point, Fintype.card (I.PointFiber point) = pointFiberCard)
    (E : I.ViewSample → Prop) :
    Probability.avg (fun view : View =>
        eventProb (fun point : I.ViewFiber view => E ⟨view, point⟩)) =
      Probability.avg (fun point : Point =>
        eventProb
          (fun view : I.PointFiber point =>
            E ((I.viewPointEquiv).symm ⟨point, view⟩))) := by
  classical
  have hview :=
    eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
      (n := viewFiberCard) hViewCard E
  have hpoint :=
    eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
      (n := pointFiberCard) hPointCard
      (fun r : I.PointSample => E ((I.viewPointEquiv).symm r))
  have hequiv := I.eventProb_viewSample_eq_pointSample E
  rw [← hview, ← hpoint]
  exact hequiv

/--
Point marginal domination for point-first sampling: if all point fibers are nonempty of the same
size, then for every event `A` on incident pairs and `E` on points,
`P[A ∧ E(point)] ≤ P[E]` for a uniform point.
-/
theorem pointSample_pointMarginalDomination
    [Fintype Point] [Nonempty Point] [Fintype View]
    [∀ point : Point, Nonempty (I.PointFiber point)]
    (pointFiberCard : ℕ)
    (hPointCard : ∀ point : Point, Fintype.card (I.PointFiber point) = pointFiberCard)
    (A : I.PointSample → Prop) (E : Point → Prop) :
    eventProb (fun r : I.PointSample => A r ∧ E r.1) ≤ eventProb E := by
  classical
  have hsig :
      eventProb (fun r : I.PointSample => A r ∧ E r.1) =
        Probability.avg
          (fun point : Point =>
            eventProb (fun view : I.PointFiber point => A ⟨point, view⟩ ∧ E point)) :=
    eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
      (n := pointFiberCard) (hcard := hPointCard)
      (E := fun r : I.PointSample => A r ∧ E r.1)
  rw [hsig]
  change Probability.avg
      (fun point : Point =>
        eventProb (fun view : I.PointFiber point => A ⟨point, view⟩ ∧ E point)) ≤
    Probability.avg (fun point : Point => Agreement.propIndicator (E point))
  apply Probability.avg_le_avg'
  intro point
  by_cases hE : E point
  · calc
      eventProb (fun view : I.PointFiber point => A ⟨point, view⟩ ∧ E point) ≤
          1 := eventProb_le_one _
      _ = Agreement.propIndicator (E point) := by
          simp [Agreement.propIndicator, hE]
  · have heq :
        (fun view : I.PointFiber point => A ⟨point, view⟩ ∧ E point) =
          fun _view : I.PointFiber point => False := by
      funext view
      apply propext
      constructor
      · intro h
        exact hE h.2
      · intro hfalse
        exact False.elim hfalse
    rw [heq, eventProb_false]
    simp [Agreement.propIndicator, hE]

/--
Point marginal domination for view-first sampling: if all point fibers are nonempty of the same
size, then for every event `A` on incident pairs and `E` on points,
`P[A ∧ E(point)] ≤ P[E]`. This is the abstract form of the marginal domination field of
`StitchedSubspaceGeometryData` for affine flats.
-/
theorem viewSample_pointMarginalDomination
    [Fintype View] [Fintype Point] [Nonempty Point]
    [∀ point : Point, Nonempty (I.PointFiber point)]
    (pointFiberCard : ℕ)
    (hPointCard : ∀ point : Point, Fintype.card (I.PointFiber point) = pointFiberCard)
    (A : I.ViewSample → Prop) (E : Point → Prop) :
    eventProb (fun r : I.ViewSample => A r ∧ E (I.viewSamplePoint r)) ≤ eventProb E := by
  classical
  rw [I.eventProb_viewSample_eq_pointSample
    (fun r : I.ViewSample => A r ∧ E (I.viewSamplePoint r))]
  exact I.pointSample_pointMarginalDomination pointFiberCard hPointCard
    (fun r : I.PointSample => A ((I.viewPointEquiv).symm r)) E

end Incidence

end IncidenceSampler

end

end PCP
