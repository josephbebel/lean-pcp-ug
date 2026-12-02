import PCP.MRLowDegree.Section8.GoingUp.WitnessConstruction

/-!
# Incidence facts for intersection charts (Moshkovitz–Raz §8.1)

Affine incidence facts about the intersection chart of two represented hyperplanes, from §8.1 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, used in the §8.2
argument that a common neighbour exists. They depend only on the geometry, not on the oracle,
and rest on the fact that two flats with the same direction space that share a point are equal
(`SubfieldAffineFlat.carrier_eq_of_directionCarrier_eq_of_mem_inter`).

The results, for a third represented hyperplane `w` and a chart point `C.point a` of the
intersection of `i` and `j`:

* carrier uniqueness: if `w` has the same direction class (`RepresentedHyperplaneDirection.ofIndex`)
  as `i` (or `j`) and passes through `C.point a`, then its carrier is that of `i` (or `j`);
* the `K`-direction module of the chart has dimension `k - 1`, codimension two in `F^(k+1)`;
* incidence: if `w` has the direction class of `i` and meets `i`, then `w` passes through every
  chart point;
* the carrier uniqueness statement for the chart `Section8.DistinctNonedge.chart` of a distinct
  nonedge.

Consistency of two local views is agreement on the intersection of their carriers, so it is
vacuous for disjoint carriers and implies no incidence; the incidence `C.point a ∈ w.carrier`
is an extra hypothesis here. The probabilistic part of Lemma 8.2 is in
`PCP.MRLowDegree.Section8.Lemma82.Engine`.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {k : ℕ}
variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

omit [DecidableEq F] [Fintype Fˣ] in
/--
If a represented hyperplane `w` has the same direction class as `i` and passes through the chart
point `C.point a`, then the carrier of `w` equals the carrier of `i`.

The point `C.point a` lies on both carriers (`point_mem_left`), and two flats with equal
direction spaces that meet are equal
(`SubfieldAffineFlat.carrier_eq_of_directionCarrier_eq_of_mem_inter`).
-/
theorem carrier_eq_left_of_ofIndex_eq_of_point_mem
    {w : PlowDimRepresentedHyperplaneIndex K F k}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) w =
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i)
    (a : ManifoldAmbient F (k - 1))
    (hw_mem :
      C.point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier :=
  SubfieldAffineFlat.carrier_eq_of_directionCarrier_eq_of_mem_inter
    (K := K) (F := F)
    (Section8.DistinctNonedge.directionCarrier_eq_of_ofIndex_eq
      (K := K) (F := F) hdir)
    hw_mem (C.point_mem_left a)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The right-hand version of `carrier_eq_left_of_ofIndex_eq_of_point_mem`: if `w` has the same
direction class as `j` and passes through the chart point, its carrier equals that of `j`.
-/
theorem carrier_eq_right_of_ofIndex_eq_of_point_mem
    {w : PlowDimRepresentedHyperplaneIndex K F k}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) w =
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) j)
    (a : ManifoldAmbient F (k - 1))
    (hw_mem :
      C.point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier :=
  SubfieldAffineFlat.carrier_eq_of_directionCarrier_eq_of_mem_inter
    (K := K) (F := F)
    (Section8.DistinctNonedge.directionCarrier_eq_of_ofIndex_eq
      (K := K) (F := F) hdir)
    hw_mem (C.point_mem_right a)

omit [DecidableEq F] [Fintype Fˣ] in
/--
If `w` has the direction class of `i` or of `j` and passes through the chart point, then the
carrier of `w` equals the carrier of `i` or that of `j`.
-/
theorem carrier_eq_of_ofIndex_eq_left_or_right_of_point_mem
    {w : PlowDimRepresentedHyperplaneIndex K F k}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) w =
          RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i ∨
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) w =
          RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) j)
    (a : ManifoldAmbient F (k - 1))
    (hw_mem :
      C.point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier ∨
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier := by
  rcases hdir with hdir | hdir
  · exact Or.inl (C.carrier_eq_left_of_ofIndex_eq_of_point_mem hdir a hw_mem)
  · exact Or.inr (C.carrier_eq_right_of_ofIndex_eq_of_point_mem hdir a hw_mem)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The `K`-direction module of the intersection chart has dimension `k - 1`, codimension two in
`F^(k+1)` (a restatement of `directionSubmodule_finrank`).
-/
theorem intersection_directionSubmodule_finrank_eq :
    Module.finrank K C.chart.directionSubmodule = k - 1 :=
  C.directionSubmodule_finrank

omit [DecidableEq F] [Fintype Fˣ] in
/--
If `w` has the same direction class as `i` and the carriers of `w` and `i` meet, then every chart
point `C.point a` lies on the carrier of `w`: the two carriers are equal, and `C.point a` lies on
the carrier of `i`.
-/
theorem point_mem_carrier_of_ofIndex_eq_left
    {w : PlowDimRepresentedHyperplaneIndex K F k}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) w =
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i)
    (a : ManifoldAmbient F (k - 1))
    (hw_nonempty :
      ∃ x : ManifoldAmbient F (k + 1),
        x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier ∧
          x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier) :
    C.point a ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier := by
  obtain ⟨x, hxw, hxi⟩ := hw_nonempty
  have hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier :=
    SubfieldAffineFlat.carrier_eq_of_directionCarrier_eq_of_mem_inter
      (K := K) (F := F)
      (Section8.DistinctNonedge.directionCarrier_eq_of_ofIndex_eq
        (K := K) (F := F) hdir)
      hxw hxi
  rw [hcarrier]
  exact C.point_mem_left a

end PlowDimFixedCoreSection8IntersectionChart

/-! ## Carrier uniqueness for the distinct-nonedge chart

The statements above for the chart `Section8.DistinctNonedge.chart` of a distinct nonedge
`(i, j)`, whose directions are distinct by
`Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent`.
-/

namespace PlowDimFixedCoreSection8

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable {hcanon :
  Section8.DistinctNonedge.sameCarrierConsistent
    (K := K) (F := F) (k := n + 1) localPolynomial}

omit [DecidableEq F] [Fintype Fˣ] in
/--
Every point of the distinct-nonedge chart lies on the carrier of `i`.
-/
theorem distinctNonedgeChart_point_mem_left
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (a : ManifoldAmbient F n) :
    (Section8.DistinctNonedge.chart (K := K) (F := F)
        (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
          (K := K) (F := F) hcanon hne hnonedge)).point a ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier :=
  (Section8.DistinctNonedge.chart (K := K) (F := F)
      (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
        (K := K) (F := F) hcanon hne hnonedge)).point_mem_left a

omit [DecidableEq F] [Fintype Fˣ] in
/--
Every point of the distinct-nonedge chart lies on the carrier of `j`.
-/
theorem distinctNonedgeChart_point_mem_right
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (a : ManifoldAmbient F n) :
    (Section8.DistinctNonedge.chart (K := K) (F := F)
        (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
          (K := K) (F := F) hcanon hne hnonedge)).point a ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier :=
  (Section8.DistinctNonedge.chart (K := K) (F := F)
      (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
        (K := K) (F := F) hcanon hne hnonedge)).point_mem_right a

omit [DecidableEq F] [Fintype Fˣ] in
/--
For a distinct nonedge `(i, j)`: if `w` has the direction class of `i` or of `j` and passes
through a point of the distinct-nonedge chart, then the carrier of `w` equals the carrier of `i`
or that of `j`.
-/
theorem distinctNonedgeChart_carrier_eq_of_ofIndex_eq_left_or_right_of_point_mem
    {i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) w =
          RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ∨
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) w =
          RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j)
    (a : ManifoldAmbient F n)
    (hw_mem :
      (Section8.DistinctNonedge.chart (K := K) (F := F)
          (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
            (K := K) (F := F) hcanon hne hnonedge)).point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier ∨
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier :=
  (Section8.DistinctNonedge.chart (K := K) (F := F)
      (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
        (K := K) (F := F) hcanon hne hnonedge)).carrier_eq_of_ofIndex_eq_left_or_right_of_point_mem
    hdir a hw_mem

end PlowDimFixedCoreSection8

end

end
end PCP.MRLowDegree
