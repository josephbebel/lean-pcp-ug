import PCP.MRLowDegree.Section4.BaseChange

/-!
# Subfield affine flats for the dimension induction

This file defines represented affine flats `SubfieldAffineFlat K F k m`: affine `k`-flats in
`F^m` with a base point in `F^m` and direction vectors in `K^m`, built on the coordinate facts
of `PCP.MRLowDegree.Section4.Coordinates`. It proves the membership and coordinate-uniqueness
facts used in the self-similarity part of the dimension induction of Moshkovitz–Raz
(*Sub-constant error low degree test of almost-linear size*): every represented `k`-flat has
`|F|^k` points, the direction span meets `K^m` exactly in the `K`-span of the directions, and a
flat embedded in the chart of another (`relative`) has as carrier and direction spans the chart
images of its own.
-/

namespace PCP.MRLowDegree
section


open scoped BigOperators

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

section CoordinateAlgebra

variable {k m : ℕ}

@[simp]
theorem subfieldCoordinateCombination_zero_coeff (y : Fin k → Fin m → K) :
    subfieldCoordinateCombination (K := K) (F := F) y 0 = 0 := by
  ext j
  simp [subfieldCoordinateCombination]

theorem subfieldCoordinateCombination_add_coeff
    (y : Fin k → Fin m → K) (a b : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y (a + b) =
      subfieldCoordinateCombination (K := K) (F := F) y a +
        subfieldCoordinateCombination (K := K) (F := F) y b := by
  ext j
  simp [subfieldCoordinateCombination, add_mul, Finset.sum_add_distrib]

theorem subfieldCoordinateCombination_neg_coeff
    (y : Fin k → Fin m → K) (a : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y (-a) =
      -subfieldCoordinateCombination (K := K) (F := F) y a := by
  ext j
  simp [subfieldCoordinateCombination, Finset.sum_neg_distrib]

theorem subfieldCoordinateCombination_sub_coeff
    (y : Fin k → Fin m → K) (a b : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y (a - b) =
      subfieldCoordinateCombination (K := K) (F := F) y a -
        subfieldCoordinateCombination (K := K) (F := F) y b := by
  simp [sub_eq_add_neg, subfieldCoordinateCombination_add_coeff,
    subfieldCoordinateCombination_neg_coeff]

end CoordinateAlgebra

/--
A represented affine `k`-flat in `F^m` whose direction vectors have coordinates
in the subfield `K`, but whose affine base point may be any point of `F^m`.

The field `independent` asks for linear independence over `F` of the embedded directions, so
the spans of the flat are large-field spans even though the directions are subfield-valued.
`ofKIndependent` builds a flat from `K`-independent directions.
-/
structure SubfieldAffineFlat (K F : Type*) [Field K] [Field F] [Algebra K F]
    (k m : ℕ) where
  base : Fin m → F
  direction : Fin k → Fin m → K
  independent :
    LinearIndependent F (fun i : Fin k =>
      embeddedSubfieldVector (K := K) (F := F) (direction i))

namespace SubfieldAffineFlat

variable {k k' m : ℕ}

/--
Build a represented subfield affine flat from directions that are independent
over the subfield.  This is the form used in the paper, because sampled directions
come from `K^m`, while the induced span is taken over `F`.
-/
def ofKIndependent
    (base : Fin m → F) (direction : Fin k → Fin m → K)
    (hind : LinearIndependent K direction) :
    SubfieldAffineFlat K F k m where
  base := base
  direction := direction
  independent := linearIndependent_embeddedSubfieldVector_of_linearIndependent
    (K := K) (F := F) hind

/-- The direction-vector part of a coordinate point in a represented flat. -/
def directionVector (s : SubfieldAffineFlat K F k m) (a : Fin k → F) : Fin m → F :=
  subfieldCoordinateCombination (K := K) (F := F) s.direction a

/-- The point of the represented flat with coordinate vector `a`. -/
def point (s : SubfieldAffineFlat K F k m) (a : Fin k → F) : Fin m → F :=
  s.base + s.directionVector a

/-- The point set of a represented subfield affine flat. -/
def carrier (s : SubfieldAffineFlat K F k m) : Set (Fin m → F) :=
  Set.range s.point

/-- The large-field direction span associated with a represented flat. -/
def directionCarrier (s : SubfieldAffineFlat K F k m) : Set (Fin m → F) :=
  Set.range s.directionVector

/-- The subfield-coordinate part of the direction span. -/
def subfieldDirectionCarrier (s : SubfieldAffineFlat K F k m) : Set (Fin m → F) :=
  Set.range fun c : Fin k → K =>
    s.directionVector (fun i => algebraMap K F (c i))

@[simp]
theorem directionVector_zero (s : SubfieldAffineFlat K F k m) :
    s.directionVector 0 = 0 := by
  simp [directionVector]

theorem directionVector_add (s : SubfieldAffineFlat K F k m) (a b : Fin k → F) :
    s.directionVector (a + b) = s.directionVector a + s.directionVector b :=
  subfieldCoordinateCombination_add_coeff (K := K) (F := F) s.direction a b

theorem directionVector_neg (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    s.directionVector (-a) = -s.directionVector a :=
  subfieldCoordinateCombination_neg_coeff (K := K) (F := F) s.direction a

theorem directionVector_sub (s : SubfieldAffineFlat K F k m) (a b : Fin k → F) :
    s.directionVector (a - b) = s.directionVector a - s.directionVector b :=
  subfieldCoordinateCombination_sub_coeff (K := K) (F := F) s.direction a b

@[simp]
theorem point_zero (s : SubfieldAffineFlat K F k m) :
    s.point 0 = s.base := by
  simp [point]

@[simp]
theorem point_mem_carrier (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    s.point a ∈ s.carrier :=
  ⟨a, rfl⟩

@[simp]
theorem base_mem_carrier (s : SubfieldAffineFlat K F k m) :
    s.base ∈ s.carrier := by
  simpa using s.point_mem_carrier 0

@[simp]
theorem mem_carrier_iff (s : SubfieldAffineFlat K F k m) (x : Fin m → F) :
    x ∈ s.carrier ↔ ∃ a : Fin k → F, s.point a = x :=
  Iff.rfl

@[simp]
theorem mem_directionCarrier_iff (s : SubfieldAffineFlat K F k m) (v : Fin m → F) :
    v ∈ s.directionCarrier ↔ ∃ a : Fin k → F, s.directionVector a = v :=
  Iff.rfl

@[simp]
theorem mem_subfieldDirectionCarrier_iff
    (s : SubfieldAffineFlat K F k m) (v : Fin m → F) :
    v ∈ s.subfieldDirectionCarrier ↔
      ∃ c : Fin k → K, s.directionVector (fun i => algebraMap K F (c i)) = v :=
  Iff.rfl

theorem directionVector_eq_zero_iff (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    s.directionVector a = 0 ↔ ∀ i, a i = 0 :=
  subfieldCoordinateCombination_eq_zero_iff_of_linearIndependent
    (K := K) (F := F) (y := s.direction) s.independent a

theorem directionVector_eq_iff (s : SubfieldAffineFlat K F k m) (a b : Fin k → F) :
    s.directionVector a = s.directionVector b ↔ a = b :=
  subfieldCoordinateCombination_eq_iff_of_linearIndependent
    (K := K) (F := F) (y := s.direction) s.independent a b

/-- Coordinates in a represented subfield flat are unique. -/
theorem point_injective (s : SubfieldAffineFlat K F k m) :
    Function.Injective s.point := by
  intro a b h
  have hdir : s.directionVector a = s.directionVector b := by
    exact add_left_cancel h
  exact (s.directionVector_eq_iff a b).1 hdir

@[simp]
theorem point_eq_iff (s : SubfieldAffineFlat K F k m) (a b : Fin k → F) :
    s.point a = s.point b ↔ a = b :=
  s.point_injective.eq_iff

/-- A point in the carrier has a unique coordinate vector. -/
theorem existsUnique_coordinate_of_mem_carrier
    (s : SubfieldAffineFlat K F k m) {x : Fin m → F} (hx : x ∈ s.carrier) :
    ∃! a : Fin k → F, s.point a = x := by
  rcases hx with ⟨a, rfl⟩
  refine ⟨a, rfl, ?_⟩
  intro b hb
  exact s.point_injective hb

/-- Coordinate equivalence between `F^k` and the finite carrier of a flat. -/
def coordinateEquivCarrier (s : SubfieldAffineFlat K F k m) :
    (Fin k → F) ≃ {x : Fin m → F // x ∈ s.carrier} where
  toFun a := ⟨s.point a, s.point_mem_carrier a⟩
  invFun x := Classical.choose x.2
  left_inv a := by
    have hspec :
        s.point (Classical.choose (show s.point a ∈ s.carrier from s.point_mem_carrier a)) =
          s.point a :=
      Classical.choose_spec (show s.point a ∈ s.carrier from s.point_mem_carrier a)
    exact s.point_injective hspec
  right_inv x := by
    exact Subtype.ext (Classical.choose_spec x.2)

@[simp]
theorem coordinateEquivCarrier_apply
    (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    (s.coordinateEquivCarrier a : Fin m → F) = s.point a :=
  rfl

/-- The carrier inherits a finite type from its coordinate equivalence. -/
instance carrierFintype [Fintype F] (s : SubfieldAffineFlat K F k m) :
    Fintype {x : Fin m → F // x ∈ s.carrier} :=
  Fintype.ofEquiv (Fin k → F) s.coordinateEquivCarrier

/-- Every represented `k`-flat has exactly `|F|^k` points. -/
theorem card_carrier [Fintype F] (s : SubfieldAffineFlat K F k m) :
    Fintype.card {x : Fin m → F // x ∈ s.carrier} = Fintype.card F ^ k := by
  classical
  have hcard :
      Fintype.card (Fin k → F) =
        Fintype.card {x : Fin m → F // x ∈ s.carrier} :=
    Fintype.card_congr s.coordinateEquivCarrier
  rw [← hcard]
  simp [Fintype.card_fin]

/--
Inside a linearly independent subfield chart, a direction vector has subfield
coordinates exactly when its coordinate vector is the scalar extension of a
`K`-coordinate vector.
-/
theorem directionVector_mem_subfieldDirectionCarrier_iff
    (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    s.directionVector a ∈ s.subfieldDirectionCarrier ↔
      ∃ c : Fin k → K, a = fun i => algebraMap K F (c i) := by
  simpa [directionVector, subfieldDirectionCarrier] using
    subfieldCoordinateCombination_mem_subfieldCoordinateRange_iff
      (K := K) (F := F) (y := s.direction) s.independent a

theorem subfieldDirectionCarrier_subset_directionCarrier (s : SubfieldAffineFlat K F k m) :
    s.subfieldDirectionCarrier ⊆ s.directionCarrier := by
  rintro v ⟨c, hc⟩
  exact ⟨fun i => algebraMap K F (c i), hc⟩

/--
The flat's direction frame recovers subfield coordinates: whenever an embedded subfield vector
`embeddedSubfieldVector u` equals `s.directionVector a`, the coefficients `a` are the images of
some `c : Fin k → K`.

This is the scalar-extension intersection property: the `F`-span of `K`-independent
directions meets `K^m` in their `K`-span. It holds for every flat
(`subfieldDirectionCoordinatesClosed`).
-/
def SubfieldDirectionCoordinatesClosed (s : SubfieldAffineFlat K F k m) : Prop :=
  ∀ {u : Fin m → K} {a : Fin k → F},
    embeddedSubfieldVector (K := K) (F := F) u = s.directionVector a →
      ∃ c : Fin k → K, a = fun i => algebraMap K F (c i)

/--
The scalar-extension intersection property holds for every represented
subfield flat: an embedded subfield vector lying in the large-field direction
span has subfield coordinates in the flat's direction frame.
-/
theorem subfieldDirectionCoordinatesClosed (s : SubfieldAffineFlat K F k m) :
    s.SubfieldDirectionCoordinatesClosed := by
  intro u a h
  exact subfieldCoordinateCombination_coefficients_from_embedded_eq
    (K := K) (F := F) (y := s.direction) s.independent h

theorem subfield_coordinates_of_closed
    (s : SubfieldAffineFlat K F k m) (hclosed : s.SubfieldDirectionCoordinatesClosed)
    {u : Fin m → K} {a : Fin k → F}
    (h : embeddedSubfieldVector (K := K) (F := F) u = s.directionVector a) :
    ∃ c : Fin k → K, a = fun i => algebraMap K F (c i) :=
  hclosed h

/--
Conditional intersection form of the scalar-extension closure: under
`SubfieldDirectionCoordinatesClosed s`, the large-field direction span of `s` intersects the
embedded subfield vectors exactly in the subfield-coordinate direction span.
-/
theorem embeddedSubfieldVector_mem_directionCarrier_iff_of_closed
    (s : SubfieldAffineFlat K F k m) (hclosed : s.SubfieldDirectionCoordinatesClosed)
    (u : Fin m → K) :
    embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier ↔
      embeddedSubfieldVector (K := K) (F := F) u ∈ s.subfieldDirectionCarrier := by
  constructor
  · rintro ⟨a, ha⟩
    rcases hclosed ha.symm with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← ha, hc]
  · intro h
    exact s.subfieldDirectionCarrier_subset_directionCarrier h

/--
Unconditional intersection form of scalar-extension closure: the large-field
direction span of a represented subfield flat intersects the embedded subfield
vectors exactly in the subfield-coordinate direction span.
-/
theorem embeddedSubfieldVector_mem_directionCarrier_iff
    (s : SubfieldAffineFlat K F k m) (u : Fin m → K) :
    embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier ↔
      embeddedSubfieldVector (K := K) (F := F) u ∈ s.subfieldDirectionCarrier :=
  s.embeddedSubfieldVector_mem_directionCarrier_iff_of_closed
    s.subfieldDirectionCoordinatesClosed u

section Relative

variable (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' k)

/-- Direction vector of a coordinate flat after embedding it inside `s`. -/
def relativeDirection (i : Fin k') : Fin m → K :=
  fun j => ∑ t : Fin k, r.direction i t * s.direction t j

theorem embeddedSubfieldVector_relativeDirection (i : Fin k') :
    embeddedSubfieldVector (K := K) (F := F) (relativeDirection s r i) =
      s.directionVector (fun t => algebraMap K F (r.direction i t)) := by
  ext j
  simp [relativeDirection, directionVector, subfieldCoordinateCombination, embeddedSubfieldVector,
    map_sum, map_mul]

theorem directionVector_relativeDirection (a : Fin k' → F) :
    subfieldCoordinateCombination (K := K) (F := F) (relativeDirection s r) a =
      s.directionVector (r.directionVector a) := by
  ext j
  calc
    (∑ i : Fin k',
        a i * algebraMap K F ((relativeDirection s r i) j)) =
        ∑ i : Fin k',
          a i * ∑ t : Fin k,
            algebraMap K F (r.direction i t) * algebraMap K F (s.direction t j) := by
          apply Finset.sum_congr rfl
          intro i _hi
          simp [relativeDirection, Finset.mul_sum, map_sum, map_mul]
    _ = ∑ i : Fin k', ∑ t : Fin k,
          a i * (algebraMap K F (r.direction i t) *
            algebraMap K F (s.direction t j)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.mul_sum]
    _ = ∑ t : Fin k, ∑ i : Fin k',
          a i * (algebraMap K F (r.direction i t) *
            algebraMap K F (s.direction t j)) := by
      rw [Finset.sum_comm]
    _ = ∑ t : Fin k,
          (∑ i : Fin k', a i * algebraMap K F (r.direction i t)) *
            algebraMap K F (s.direction t j) := by
      apply Finset.sum_congr rfl
      intro t _ht
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [mul_assoc]

theorem linearIndependent_relativeDirection :
    LinearIndependent F (fun i : Fin k' =>
      embeddedSubfieldVector (K := K) (F := F) (relativeDirection s r i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum i
  have hrel_zero :
      subfieldCoordinateCombination (K := K) (F := F) (relativeDirection s r) a = 0 := by
    ext j
    simpa [subfieldCoordinateCombination, embeddedSubfieldVector, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using congrFun hsum j
  have hinner_zero : r.directionVector a = 0 := by
    have hall :
        ∀ t, r.directionVector a t = 0 :=
      (s.directionVector_eq_zero_iff (r.directionVector a)).1 (by
        simpa [directionVector_relativeDirection] using hrel_zero)
    exact funext hall
  exact (r.directionVector_eq_zero_iff a).1 hinner_zero i

/-- Embed a represented coordinate flat inside a represented ambient flat. -/
def relative : SubfieldAffineFlat K F k' m where
  base := s.point r.base
  direction := relativeDirection s r
  independent := linearIndependent_relativeDirection s r

theorem relative_point (a : Fin k' → F) :
    (relative s r).point a = s.point (r.point a) := by
  change s.point r.base +
      subfieldCoordinateCombination (K := K) (F := F) (relativeDirection s r) a =
    s.point (r.point a)
  rw [directionVector_relativeDirection]
  unfold point
  rw [directionVector_add]
  ext j
  simp [add_assoc]

theorem relative_carrier_subset :
    (relative s r).carrier ⊆ s.carrier := by
  intro x hx
  rcases hx with ⟨a, rfl⟩
  rw [relative_point]
  exact s.point_mem_carrier (r.point a)

/--
Self-similarity of represented carriers: embedding a coordinate flat `r` into
an ambient represented flat `s` gives exactly the image of `r.carrier` under
the coordinate chart of `s`.
-/
theorem relative_carrier_eq_image :
    (relative s r).carrier = s.point '' r.carrier := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨r.point a, r.point_mem_carrier a, ?_⟩
    rw [relative_point]
  · rintro ⟨a, ha, rfl⟩
    rcases ha with ⟨b, rfl⟩
    exact ⟨b, by rw [relative_point]⟩

/--
Self-similarity of large-field direction spans for represented relative flats.
The directions of `relative s r` are precisely the `s`-chart image of the
directions of `r`.
-/
theorem relative_directionCarrier_eq_image :
    (relative s r).directionCarrier = s.directionVector '' r.directionCarrier := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨r.directionVector a, ⟨a, rfl⟩, ?_⟩
    simpa [relative, directionVector] using (directionVector_relativeDirection s r a).symm
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    simpa [relative, directionVector] using directionVector_relativeDirection s r a

/--
Self-similarity of subfield directions for represented relative flats.  This
is the API form of the identity that directions from `K^m`
inside an ambient flat are seen as directions from `K^k` in its coordinate
chart.
-/
theorem relative_subfieldDirectionCarrier_eq_image :
    (relative s r).subfieldDirectionCarrier =
      s.directionVector '' r.subfieldDirectionCarrier := by
  ext v
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨r.directionVector (fun i => algebraMap K F (c i)), ⟨c, rfl⟩, ?_⟩
    rw [← hc]
    simpa [relative, directionVector] using
      (directionVector_relativeDirection s r (fun i => algebraMap K F (c i))).symm
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc]
    simpa [relative, directionVector] using
      directionVector_relativeDirection s r (fun i => algebraMap K F (c i))

theorem relative_point_mem_iff (a : Fin k → F) :
    s.point a ∈ (relative s r).carrier ↔ a ∈ r.carrier := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hb' : s.point (r.point b) = s.point a := by
      simpa [relative_point] using hb
    exact s.point_injective hb'
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [relative_point, hb]

theorem relative_mem_iff_of_mem_carrier {x : Fin m → F} (hx : x ∈ s.carrier) :
    x ∈ (relative s r).carrier ↔
      (Classical.choose hx : Fin k → F) ∈ r.carrier := by
  have hxspec : s.point (Classical.choose hx) = x := Classical.choose_spec hx
  constructor
  · intro h
    have h' : s.point (Classical.choose hx) ∈ (relative s r).carrier := by
      rw [hxspec]
      exact h
    exact (relative_point_mem_iff s r (Classical.choose hx)).1 h'
  · intro h
    have h' := (relative_point_mem_iff s r (Classical.choose hx)).2 h
    rw [hxspec] at h'
    exact h'

end Relative

section Standard

/-- The standard represented full flat `F^m`, with subfield coordinate axes. -/
def standard (m : ℕ) : SubfieldAffineFlat K F m m where
  base := 0
  direction := fun i : Fin m => Pi.single i (1 : K)
  independent := linearIndependent_embeddedSubfieldVector_single_one (K := K) (F := F) m

@[simp]
theorem standard_point (m : ℕ) (a : Fin m → F) :
    (standard (K := K) (F := F) m).point a = a := by
  simp [standard, point, directionVector]

@[simp]
theorem standard_carrier_eq_univ (m : ℕ) :
    (standard (K := K) (F := F) m).carrier = Set.univ := by
  ext x
  constructor
  · intro _hx
    simp
  · intro _hx
    exact ⟨x, by simp⟩

/-- The standard coordinate chart satisfies the subfield direction closure unconditionally. -/
theorem standard_subfieldDirectionCoordinatesClosed (m : ℕ) :
    (standard (K := K) (F := F) m).SubfieldDirectionCoordinatesClosed := by
  intro u a h
  refine ⟨u, ?_⟩
  change a = embeddedSubfieldVector (K := K) (F := F) u
  simpa [standard, directionVector] using h.symm

end Standard

end SubfieldAffineFlat

end

end
end PCP.MRLowDegree
