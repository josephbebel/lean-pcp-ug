import PCP.MRLowDegree.Section7.Hyperplane.Component
import PCP.MRLowDegree.Degree.LinearSubstitution

/-!
# Represented-hyperplane geometry for the large-clique candidates

This module records the concrete finite geometry used by the large-clique candidate
theorems of `PCP.MRLowDegree.Section7.Hyperplane.Component`: represented
hyperplanes decompose into an independent subfield direction frame and an
ambient base point, each frame spans a codimension-one large-field submodule,
and polynomials on a two-axis large-clique chart can be transported to ambient
`Fin (k+1)` variables by a coordinate equivalence without changing degree.
-/

namespace PCP.MRLowDegree
section
open DHK
open Section8.FixedCore.FlatIndexed

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F Direction Slice Rest : Type*}
variable [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {k d0 polyDeg : ℕ}

/--
The direction-frame component of a represented hyperplane in `F^(k+1)`.

The represented-flat API stores an ordered `K`-valued frame, not merely the
large-field span.  This type isolates that finite frame data from the affine
base point.
-/
abbrev PlowDimRepresentedHyperplaneFrame
    (K F : Type*) [Field K] [Field F] [Algebra K F] (k : ℕ) :=
  {direction : Fin k → Fin (k + 1) → K //
    LinearIndependent F (fun i : Fin k =>
      embeddedSubfieldVector (K := K) (F := F) (direction i))}

instance instFintypePlowDimRepresentedHyperplaneFrame :
    Fintype (PlowDimRepresentedHyperplaneFrame K F k) := by
  classical
  infer_instance

instance instDecidableEqPlowDimRepresentedHyperplaneFrame [DecidableEq K] :
    DecidableEq (PlowDimRepresentedHyperplaneFrame K F k) := by
  classical
  infer_instance

namespace PlowDimRepresentedHyperplaneFrame

/-- Reassemble a represented hyperplane from its direction frame and affine base point. -/
def toRepresentedHyperplane
    (frame : PlowDimRepresentedHyperplaneFrame K F k)
    (base : ManifoldAmbient F (k + 1)) :
    PlowDimRepresentedHyperplane K F k where
  base := base
  direction := frame.1
  independent := frame.2

/-- The large-field submodule spanned by a represented hyperplane direction frame. -/
def directionSubmodule
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    Submodule F (ManifoldAmbient F (k + 1)) :=
  Submodule.span F (Set.range fun i : Fin k =>
    embeddedSubfieldVector (K := K) (F := F) (frame.1 i))

omit [Fintype K] [Fintype F] in
/-- A represented direction frame has large-field span of dimension `k`. -/
theorem directionSubmodule_finrank
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    Module.finrank F frame.directionSubmodule = k := by
  classical
  unfold directionSubmodule
  have hspan :
      Module.finrank F
          ↥(Submodule.span F (Set.range fun i : Fin k =>
            embeddedSubfieldVector (K := K) (F := F) (frame.1 i))) =
        Fintype.card (Fin k) :=
    finrank_span_eq_card frame.2
  simpa [Fintype.card_fin] using hspan

omit [Fintype K] [Fintype F] in
/-- A represented direction frame spans a codimension-one submodule of `F^(k+1)`. -/
theorem directionSubmodule_codim_one
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    Module.finrank F (ManifoldAmbient F (k + 1) ⧸ frame.directionSubmodule) = 1 := by
  classical
  have hsum := Submodule.finrank_quotient_add_finrank frame.directionSubmodule
  have hamb : Module.finrank F (ManifoldAmbient F (k + 1)) = k + 1 := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  have hdir : Module.finrank F frame.directionSubmodule = k :=
    frame.directionSubmodule_finrank (K := K) (F := F)
  omega

end PlowDimRepresentedHyperplaneFrame

/--
Finite decomposition of represented hyperplanes into their ordered direction
frame and affine base point.
-/
def plowDimRepresentedHyperplaneEquivFrameBase :
    PlowDimRepresentedHyperplane K F k ≃
      PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) where
  toFun h := (⟨h.direction, h.independent⟩, h.base)
  invFun data := data.1.toRepresentedHyperplane (K := K) (F := F) data.2
  left_inv := by
    intro h
    cases h
    rfl
  right_inv := by
    intro data
    rcases data with ⟨frame, base⟩
    cases frame
    rfl

/--
The same finite decomposition, but starting from the small represented
hyperplane index used by the fixed-core Section 8 data.
-/
def plowDimRepresentedHyperplaneIndexEquivFrameBase :
    PlowDimRepresentedHyperplaneIndex K F k ≃
      PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) :=
  (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k)).symm.trans
    (plowDimRepresentedHyperplaneEquivFrameBase (K := K) (F := F) (k := k))

/-- The decoded flat of an index, read off through the frame/base decomposition. -/
theorem plowDimRepresentedHyperplaneOfIndex_eq_toRepresentedHyperplane
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i =
      (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).1.toRepresentedHyperplane
        (K := K) (F := F)
        (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2 := by
  classical
  have hsymm :
      (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).1.toRepresentedHyperplane
          (K := K) (F := F)
          (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2 =
        (plowDimRepresentedHyperplaneEquivFrameBase (K := K) (F := F) (k := k)).symm
          (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i) := by
    rfl
  rw [hsymm, plowDimRepresentedHyperplaneIndexEquivFrameBase, Equiv.trans_apply,
    Equiv.symm_apply_apply, plowDimRepresentedHyperplaneOfIndex]

/--
The `j`-th ambient coordinate of the point map attached to an indexed
represented hyperplane, as a polynomial in the hyperplane chart coordinates.
-/
def plowDimRepresentedHyperplanePointCoordinatePolynomial
    (h : PlowDimRepresentedHyperplaneIndex K F k) (j : Fin (k + 1)) :
    MvPolynomial (Fin k) F :=
  let H := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h
  MvPolynomial.C (H.base j) +
    ∑ i : Fin k, MvPolynomial.C (algebraMap K F (H.direction i j)) * MvPolynomial.X i

/-- Each ambient point-coordinate polynomial is affine-linear in chart coordinates. -/
theorem plowDimRepresentedHyperplanePointCoordinatePolynomial_totalDegree_le_one
    (h : PlowDimRepresentedHyperplaneIndex K F k) (j : Fin (k + 1)) :
    (plowDimRepresentedHyperplanePointCoordinatePolynomial
      (K := K) (F := F) (k := k) h j).totalDegree ≤ 1 := by
  classical
  let H := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h
  unfold plowDimRepresentedHyperplanePointCoordinatePolynomial
  dsimp only
  have hconst : (MvPolynomial.C (H.base j) : MvPolynomial (Fin k) F).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_C]
    omega
  have hsum :
      (∑ i : Fin k,
          MvPolynomial.C (algebraMap K F (H.direction i j)) * MvPolynomial.X i).totalDegree ≤
        1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _hi
    calc
      (MvPolynomial.C (algebraMap K F (H.direction i j)) * MvPolynomial.X i :
          MvPolynomial (Fin k) F).totalDegree
          ≤ (MvPolynomial.C (algebraMap K F (H.direction i j)) :
              MvPolynomial (Fin k) F).totalDegree +
              (MvPolynomial.X i : MvPolynomial (Fin k) F).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by
            rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := by omega
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hconst hsum)

/-- Evaluation of the coordinate polynomial is the corresponding represented point coordinate. -/
theorem eval_plowDimRepresentedHyperplanePointCoordinatePolynomial
    (h : PlowDimRepresentedHyperplaneIndex K F k) (j : Fin (k + 1)) (x : Fin k → F) :
    MvPolynomial.eval x
        (plowDimRepresentedHyperplanePointCoordinatePolynomial
          (K := K) (F := F) (k := k) h j) =
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x j := by
  classical
  simp [plowDimRepresentedHyperplanePointCoordinatePolynomial,
    SubfieldAffineFlat.point, SubfieldAffineFlat.directionVector,
    subfieldCoordinateCombination, mul_comm]

/-- Pull an ambient polynomial back to the chart of an indexed represented hyperplane. -/
def plowDimRepresentedHyperplanePullbackPolynomial
    (h : PlowDimRepresentedHyperplaneIndex K F k)
    (P : MvPolynomial (Fin (k + 1)) F) :
    MvPolynomial (Fin k) F :=
  MvPolynomial.aeval
    (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := k) h) P

/-- The represented-hyperplane pullback evaluates at the represented ambient point. -/
theorem eval_plowDimRepresentedHyperplanePullbackPolynomial
    (h : PlowDimRepresentedHyperplaneIndex K F k)
    (P : MvPolynomial (Fin (k + 1)) F) (x : Fin k → F) :
    MvPolynomial.eval x
        (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) h P) =
      MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x) P := by
  unfold plowDimRepresentedHyperplanePullbackPolynomial
  change MvPolynomial.aeval x
      (MvPolynomial.aeval
        (plowDimRepresentedHyperplanePointCoordinatePolynomial
          (K := K) (F := F) (k := k) h) P) =
    MvPolynomial.aeval
      ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun φ : Fin (k + 1) → F => MvPolynomial.aeval φ P)
  funext j
  exact eval_plowDimRepresentedHyperplanePointCoordinatePolynomial
    (K := K) (F := F) (k := k) h j x

/-- Pullback along a represented-hyperplane chart does not increase total degree. -/
theorem plowDimRepresentedHyperplanePullbackPolynomial_totalDegree_le
    (h : PlowDimRepresentedHyperplaneIndex K F k)
    (P : MvPolynomial (Fin (k + 1)) F) :
    (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) h P).totalDegree ≤
      P.totalDegree := by
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := k) h)
    (plowDimRepresentedHyperplanePointCoordinatePolynomial_totalDegree_le_one
      (K := K) (F := F) (k := k) h) P

/-- If locals are the represented pullbacks of `P`, then `P` explains every indexed hyperplane. -/
theorem plowDimFixedCoreSection8PairExplains_of_pullbackPolynomial
    (P : MvPolynomial (Fin (k + 1)) F)
    (h : PlowDimRepresentedHyperplaneIndex K F k) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := k)
      (fun h => plowDimRepresentedHyperplanePullbackPolynomial
        (K := K) (F := F) (k := k) h P) P h := by
  intro x
  exact eval_plowDimRepresentedHyperplanePullbackPolynomial
    (K := K) (F := F) (k := k) h P x

namespace ComponentLargeClique

/--
Transport a two-axis large-clique polynomial to ambient variables by a
coordinate equivalence.
-/
def representedHyperplaneLargeCliqueToAmbient
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F) :
    MvPolynomial (Fin (k + 1)) F :=
  (MvPolynomial.renameEquiv F coordEquiv) Q

omit [Fintype F] in
/-- Evaluation after coordinate transport is evaluation in the corresponding chart coordinates. -/
theorem eval_representedHyperplaneLargeCliqueToAmbient
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (x : Fin (k + 1) → F) :
    MvPolynomial.eval x
        (representedHyperplaneLargeCliqueToAmbient
          (F := F) (Rest := Rest) (k := k) coordEquiv Q) =
      MvPolynomial.eval (fun c => x (coordEquiv c)) Q := by
  unfold representedHyperplaneLargeCliqueToAmbient
  change MvPolynomial.eval₂ (algebraMap F F) x ((MvPolynomial.renameEquiv F coordEquiv) Q) =
    MvPolynomial.eval₂ (algebraMap F F) (fun c => x (coordEquiv c)) Q
  rw [MvPolynomial.renameEquiv_apply]
  rw [MvPolynomial.eval₂_rename]
  rfl

omit [Fintype F] in
/-- Coordinate transport by an equivalence preserves total degree exactly. -/
theorem representedHyperplaneLargeCliqueToAmbient_totalDegree
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F) :
    (representedHyperplaneLargeCliqueToAmbient
      (F := F) (Rest := Rest) (k := k) coordEquiv Q).totalDegree = Q.totalDegree := by
  exact MvPolynomial.totalDegree_renameEquiv coordEquiv Q

omit [Fintype F] in
/--
A degree-`≤ 2 polyDeg` two-axis clique polynomial, transported to ambient variables, satisfies
`CandidateDegreeBound k d0` when `2 polyDeg ≤ 2 k d0`. This is the degree hypothesis of
`representedHyperplane_largeCliqueCandidateProvider_with_degree`.
-/
theorem representedHyperplaneLargeCliqueToAmbient_candidateDegreeBound
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (hpolyDeg : 2 * polyDeg ≤ 2 * k * d0)
    (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (hQ : Q.totalDegree ≤ 2 * polyDeg) :
    CandidateDegreeBound
      (F := F) k d0
      (representedHyperplaneLargeCliqueToAmbient
        (F := F) (Rest := Rest) (k := k) coordEquiv Q) := by
  unfold CandidateDegreeBound
  rw [representedHyperplaneLargeCliqueToAmbient_totalDegree
    (F := F) (Rest := Rest) (k := k) coordEquiv Q]
  exact hQ.trans hpolyDeg

/--
Chart compatibility of large-clique target polynomials with represented-hyperplane local
polynomials: for every indexed hyperplane `h` and chart point `x`, the local polynomial of `h`
at `x` equals the target polynomial of the clique vertex of `h`, evaluated at the ambient point
`h.point x` read through `coordEquiv`.
-/
def RepresentedHyperplaneLargeCliqueTargetChart
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F) :
    Prop :=
  ∀ (h : PlowDimRepresentedHyperplaneIndex K F k) (x : Fin k → F),
    MvPolynomial.eval x (localPolynomial h) =
      MvPolynomial.eval
        (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x
            (coordEquiv c))
        (targetPoly (vertexEquiv h))

/--
The target-chart condition holds when each represented local polynomial is the pullback of the
transported target polynomial along the represented-hyperplane chart.
-/
theorem representedHyperplaneLargeCliqueTargetChart_of_pullbackPolynomial
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F) :
    RepresentedHyperplaneLargeCliqueTargetChart
      (K := K) (F := F) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      (k := k) vertexEquiv coordEquiv
      (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
        plowDimRepresentedHyperplanePullbackPolynomial
          (K := K) (F := F) (k := k) h
          (representedHyperplaneLargeCliqueToAmbient
            (F := F) (Rest := Rest) (k := k) coordEquiv (targetPoly (vertexEquiv h))))
      targetPoly := by
  intro h x
  calc
    MvPolynomial.eval x
        (plowDimRepresentedHyperplanePullbackPolynomial
          (K := K) (F := F) (k := k) h
          (representedHyperplaneLargeCliqueToAmbient
            (F := F) (Rest := Rest) (k := k) coordEquiv (targetPoly (vertexEquiv h)))) =
      MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x)
        (representedHyperplaneLargeCliqueToAmbient
          (F := F) (Rest := Rest) (k := k) coordEquiv (targetPoly (vertexEquiv h))) := by
        rw [eval_plowDimRepresentedHyperplanePullbackPolynomial]
    _ =
      MvPolynomial.eval
        (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x
            (coordEquiv c))
        (targetPoly (vertexEquiv h)) := by
        rw [eval_representedHyperplaneLargeCliqueToAmbient]

/--
Under the target-chart condition, a two-axis clique polynomial `Q` that explains the clique
vertex of `h` transports to an ambient polynomial explaining the represented hyperplane `h`
(the `explains_toPairExplains` hypothesis of
`representedHyperplane_largeCliqueCandidateProvider_with_degree`).
-/
theorem representedHyperplaneLargeCliqueExplains_toPairExplains_of_targetChart
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (hchart :
      RepresentedHyperplaneLargeCliqueTargetChart
        (K := K) (F := F) (Direction := Direction) (Slice := Slice) (Rest := Rest)
        (k := k) vertexEquiv coordEquiv localPolynomial targetPoly) :
    ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
      (h : PlowDimRepresentedHyperplaneIndex K F k),
      largeCliquePolynomialExplains (Rest := Rest) targetPoly Q (vertexEquiv h) →
        plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial
          (representedHyperplaneLargeCliqueToAmbient
            (F := F) (Rest := Rest) (k := k) coordEquiv Q) h := by
  intro Q h hQ x
  calc
    MvPolynomial.eval x (localPolynomial h) =
      MvPolynomial.eval
        (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x
            (coordEquiv c))
        (targetPoly (vertexEquiv h)) := hchart h x
    _ =
      MvPolynomial.eval
        (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x
            (coordEquiv c))
        Q := (hQ _).symm
    _ =
      MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x)
        (representedHyperplaneLargeCliqueToAmbient
          (F := F) (Rest := Rest) (k := k) coordEquiv Q) := by
        rw [eval_representedHyperplaneLargeCliqueToAmbient
          (F := F) (Rest := Rest) (k := k) coordEquiv Q]

end ComponentLargeClique

end

end
end PCP.MRLowDegree
