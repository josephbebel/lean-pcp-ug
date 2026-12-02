import PCP.MRLowDegree.Section4.AffineFlatAlgebra
import PCP.MRLowDegree.Section4.DirectionProbability

/-!
# Subfield line geometry inside represented flats

The dimension induction of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, samples directions from the subfield and then views
the corresponding lines inside an ambient represented affine flat over the
large field. This module records the affine geometry needed for
that step: subfield-coordinate lines stay in the flat, their displacements are
embedded `K`-directions, and any embedded subfield direction lying in the
large-field direction span produces such a coordinate-line translate.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {k m : ℕ} (s : SubfieldAffineFlat K F k m)

/--
The line in `s.carrier` obtained from coordinate point `a` and subfield
coordinate direction `v`.  The parameter is from `K`, then embedded into the
large-field coordinate chart of `s`.
-/
def subfieldLinePoint (a : Fin k → F) (v : Fin k → K) (t : K) : Fin m → F :=
  s.point (a + fun i => algebraMap K F (t * v i))

@[simp]
theorem subfieldLinePoint_mem_carrier
    (a : Fin k → F) (v : Fin k → K) (t : K) :
    s.subfieldLinePoint a v t ∈ s.carrier :=
  s.point_mem_carrier _

@[simp]
theorem subfieldLinePoint_zero
    (a : Fin k → F) (v : Fin k → K) :
    s.subfieldLinePoint a v 0 = s.point a := by
  unfold subfieldLinePoint
  congr 1
  ext i
  simp

/--
Pointwise form of a subfield-coordinate line: it is the base coordinate point
translated by the embedded `K`-direction `t • v`.
-/
theorem subfieldLinePoint_eq_point_add_embeddedSubfieldVector
    (a : Fin k → F) (v : Fin k → K) (t : K) :
    s.subfieldLinePoint a v t =
      s.point a +
        embeddedSubfieldVector (K := K) (F := F)
          (s.subfieldDirectionVector (fun i => t * v i)) := by
  rw [s.embeddedSubfieldVector_subfieldDirectionVector (fun i => t * v i),
    s.point_add_directionVector]
  rfl

/--
The displacement from the starting point of a subfield-coordinate line is
exactly the embedded subfield direction with coefficient vector `t • v`.
-/
theorem subfieldLinePoint_sub_start
    (a : Fin k → F) (v : Fin k → K) (t : K) :
    s.subfieldLinePoint a v t - s.point a =
      embeddedSubfieldVector (K := K) (F := F)
        (s.subfieldDirectionVector (fun i => t * v i)) := by
  rw [s.subfieldLinePoint_eq_point_add_embeddedSubfieldVector]
  ext j
  simp [sub_eq_add_neg, add_left_comm, add_comm]

/--
If an embedded subfield vector lies in the large-field direction span of `s`,
then translating any carrier point by that vector stays in `s.carrier`.
-/
theorem add_embeddedSubfieldVector_mem_carrier_of_mem_directionCarrier
    {x : Fin m → F} (hx : x ∈ s.carrier) {u : Fin m → K}
    (hu : embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier) :
    x + embeddedSubfieldVector (K := K) (F := F) u ∈ s.carrier :=
  s.add_directionCarrier_mem_carrier hx hu

/--
Coordinate form of `add_embeddedSubfieldVector_mem_carrier_of_mem_directionCarrier`. The
scalar-extension closure of represented subfield flats turns the ambient embedded direction into
an embedded `K`-coordinate displacement in the flat's chart.
-/
theorem exists_subfield_coordinate_translate
    {a : Fin k → F} {u : Fin m → K}
    (hu : embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier) :
    ∃ c : Fin k → K,
      s.point a + embeddedSubfieldVector (K := K) (F := F) u =
        s.point (a + fun i => algebraMap K F (c i)) := by
  rcases hu with ⟨b, hb⟩
  rcases s.subfieldDirectionCoordinatesClosed hb.symm with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [hc] at hb
  rw [← hb, s.point_add_directionVector]

/--
A carrier point translated by an embedded subfield direction in the span lies
on a concrete subfield-coordinate line through that point.
-/
theorem exists_subfieldLinePoint_eq_add_embeddedSubfieldVector
    {a : Fin k → F} {u : Fin m → K}
    (hu : embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier) :
    ∃ v : Fin k → K,
      s.subfieldLinePoint a v 1 =
        s.point a + embeddedSubfieldVector (K := K) (F := F) u := by
  rcases s.exists_subfield_coordinate_translate (a := a) hu with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [hc]
  simp [subfieldLinePoint]

/--
Two parameters on a nonzero subfield-coordinate line give the same ambient
point only when the parameters are equal.  This is the injectivity fact used
when a sampled `K`-line is treated as a line inside the represented
flat.
-/
theorem subfieldLinePoint_injective_of_ne_zero
    {a : Fin k → F} {v : Fin k → K} (hv : v ≠ 0) :
    Function.Injective (s.subfieldLinePoint a v) := by
  intro t u htu
  have hcoord :
      (fun i : Fin k => algebraMap K F (t * v i)) =
        fun i : Fin k => algebraMap K F (u * v i) := by
    have hpoint := (s.point_eq_iff
      (a + fun i : Fin k => algebraMap K F (t * v i))
      (a + fun i : Fin k => algebraMap K F (u * v i))).1 htu
    funext i
    exact add_left_cancel (congrFun hpoint i)
  by_contra hne
  have htune : t - u ≠ 0 := sub_ne_zero.mpr hne
  have hvzero : v = 0 := by
    funext i
    have hmul : (t - u) * v i = 0 := by
      apply RingHom.injective (algebraMap K F)
      calc
        algebraMap K F ((t - u) * v i)
            = algebraMap K F (t * v i) - algebraMap K F (u * v i) := by
              simp [sub_mul]
        _ = algebraMap K F (0 : K) := by
              rw [congrFun hcoord i]
              simp
    exact (mul_left_cancel₀ htune (by simpa using hmul) : v i = (0 : K))
  exact hv hvzero

end SubfieldAffineFlat

end

end
end PCP.MRLowDegree
