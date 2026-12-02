import PCP.MRLowDegree.Section8.Spotting.Geometry

/-!
# Section 8 common-neighbor discrepancy zeros

This file proves the deterministic algebraic step of Lemma 7.1 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*.
If a third represented hyperplane is a common neighbor of an inconsistent pair
in the Section 8 consistency graph, then every point of the pair intersection
that also lies in the third hyperplane is a zero of the pair discrepancy
polynomial.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j w : PlowDimRepresentedHyperplaneIndex K F k}

/--
Agreement at a point of the triple intersection (the analogue of Claim 3 of Raz–Safra, RS97).

For a common neighbor `w` of `i` and `j`, consistency of `(i,w)` and `(w,j)`
transports the third local view across the intersection point
`C.point a` (which lies in `i`, `j` and `w`, by `hmemw`).  Hence
the two endpoint local views agree at that chart coordinate:
`leftLocalValue a = rightLocalValue a`.  The statement uses only the common-neighbour
consistency of the local views (cf. RS97 `T(p₁)(x) = T(p₂)(x)` through the common point
`x ∈ p₁ ∩ p₂ ∩ p₃`).
-/
theorem leftLocalValue_eq_rightLocalValue_of_commonNeighbor_of_point_mem_third
    (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1))
    (hmemw :
      C.point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier)
    (hcommon :
      commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial)
        i j w) :
    C.leftLocalValue localPolynomial a = C.rightLocalValue localPolynomial a := by
  have hraw :
      plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i w ∧
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial w j :=
    commonNeighborEvent_offDiagonalRelation_mono_raw
      (Consistent :=
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial)
      hcommon
  have hiw :
      plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial i
          (C.point a) (C.point_mem_left a) =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial w
          (C.point a) hmemw :=
    hraw.1 (C.point a) (C.point_mem_left a) hmemw
  have hwj :
      plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial w
          (C.point a) hmemw =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial j
          (C.point a) (C.point_mem_right a) :=
    hraw.2 (C.point a) hmemw (C.point_mem_right a)
  calc
    C.leftLocalValue localPolynomial a =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial i
          (C.point a) (C.point_mem_left a) := rfl
    _ =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial w
          (C.point a) hmemw := hiw
    _ =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial j
          (C.point a) (C.point_mem_right a) := hwj
    _ = C.rightLocalValue localPolynomial a := rfl

/--
Lemma 7.1, deterministic zero step.

For a common neighbor `w` of `i` and `j`, consistency of `(i,w)` and `(w,j)`
transports the local value across any point in the triple intersection.  Hence
the discrepancy polynomial for `(i,j)` vanishes at that chart coordinate.
-/
theorem commonNeighbor_discrepancyPolynomial_eval_eq_zero_of_point_mem_third
    (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1))
    (hmemw :
      C.point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier)
    (hcommon :
      commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial)
        i j w) :
    MvPolynomial.eval a (C.discrepancyPolynomial localPolynomial) = 0 := by
  rw [C.eval_discrepancyPolynomial localPolynomial a,
    C.leftLocalValue_eq_rightLocalValue_of_commonNeighbor_of_point_mem_third
      localPolynomial a hmemw hcommon]
  simp

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
