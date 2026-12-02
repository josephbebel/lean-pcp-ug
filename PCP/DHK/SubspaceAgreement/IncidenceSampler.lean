import PCP.LDT.IncidenceSampler
import PCP.DHK.SubspaceAgreement.LocalAffine

/-!
# Point-marginal domination for affine subspace samplers

An `AffineSubspaceSampler` draws a view (an affine subspace `base view + direction view`) and a
point of it. This file identifies that randomness with the view-first sampler of
`PCP.LDT.IncidenceSampler` and deduces point-marginal domination: if every ambient point lies in
the same number of views, then `Pr[A ∧ E (point)] ≤ Pr_x[E x]` for all events `A` and `E`. The
equal-count hypothesis is the regularity of the affine Grassmann sampler used in the analysis of
the Hadamard linearity test (`PCP.DHK.HadLintest`) of Dinur–Harsha–Kindler.
-/

namespace PCP.DHK
namespace HadLintest

noncomputable section

variable {K V View : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype View]

namespace AffineSubspaceSampler
open Probability

/-- The incidence relation between sampled affine views and ambient points. -/
def incidence (S : AffineSubspaceSampler K V View) : IncidenceSampler.Incidence View V where
  contains view x := x - S.base view ∈ S.direction view

/-- The sampler randomness (a view and a point of its affine coset) is equivalent to the view-first
sample of the incidence relation `S.incidence`. -/
def randEquivIncidenceViewSample (S : AffineSubspaceSampler K V View) :
    S.Rand ≃ (S.incidence).ViewSample where
  toFun R := ⟨R.1, R.2⟩
  invFun R := ⟨R.1, R.2⟩
  left_inv R := by
    cases R with
    | mk view point =>
      cases point
      rfl
  right_inv R := by
    cases R with
    | mk view point =>
      cases point
      rfl

omit [Fintype K] [DecidableEq K] in
/--
Point-marginal domination for a regular affine subspace sampler: if every point `x` lies in
exactly `pointFiberCard` views, then for every event `A` on the randomness and `E` on points,
`Pr_R[A R ∧ E (S.point R)] ≤ Pr_x[E x]`, with `x` uniform on `V`.
-/
theorem pointMarginalDomination_of_pointFiberCard
    (S : AffineSubspaceSampler K V View)
    [∀ x : V, Nonempty ((S.incidence).PointFiber x)]
    (pointFiberCard : ℕ)
    (hPointCard : ∀ x : V, Fintype.card ((S.incidence).PointFiber x) = pointFiberCard)
    (A : S.Rand → Prop) (E : V → Prop) :
    eventProb (fun R : S.Rand => A R ∧ E (S.point R)) ≤ eventProb E := by
  classical
  let e := S.randEquivIncidenceViewSample
  have hinc :
      eventProb
          (fun R : (S.incidence).ViewSample =>
            A (e.symm R) ∧ E ((S.incidence).viewSamplePoint R)) ≤
        eventProb E :=
    (S.incidence).viewSample_pointMarginalDomination pointFiberCard hPointCard
      (fun R : (S.incidence).ViewSample => A (e.symm R)) E
  have heq :
      eventProb (fun R : S.Rand => A R ∧ E (S.point R)) =
        eventProb
          (fun R : (S.incidence).ViewSample =>
            A (e.symm R) ∧ E ((S.incidence).viewSamplePoint R)) := by
    refine eventProb_equiv e
      (fun R : S.Rand => A R ∧ E (S.point R))
      (fun R : (S.incidence).ViewSample =>
        A (e.symm R) ∧ E ((S.incidence).viewSamplePoint R)) ?_
    intro R
    simp [e, randEquivIncidenceViewSample, point, IncidenceSampler.Incidence.viewSamplePoint]
    tauto
  rw [heq]
  exact hinc

end AffineSubspaceSampler

end

end HadLintest
end PCP.DHK
