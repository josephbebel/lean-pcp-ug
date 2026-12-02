import PCP.MRLowDegree.Section4.Flats

/-!
# Algebra of represented affine flats

This module records the affine-space identities used implicitly in the
dimension induction of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear
size*. The carrier of a represented subfield flat
is a translate of its direction carrier, and differences of carrier points are
exactly represented direction vectors.
-/

namespace PCP.MRLowDegree
section


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {k m : ℕ} (s : SubfieldAffineFlat K F k m)

/-- Translating the base point by a represented direction gives the
corresponding coordinate point of the flat. -/
theorem base_add_directionVector (a : Fin k → F) :
    s.base + s.directionVector a = s.point a := by
  rfl

/-- A represented direction translates any coordinate point to another
coordinate point. -/
theorem point_add_directionVector (a b : Fin k → F) :
    s.point a + s.directionVector b = s.point (a + b) := by
  unfold point
  rw [directionVector_add]
  ext j
  simp [add_assoc, add_left_comm, add_comm]

/-- Coordinate subtraction in the flat is transported to subtraction in the
direction coordinate space. -/
theorem point_sub_point (a b : Fin k → F) :
    s.point a - s.point b = s.directionVector (a - b) := by
  unfold point
  rw [directionVector_sub]
  ext j
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Every carrier point differs from the base point by a represented
direction. -/
theorem point_sub_base (a : Fin k → F) :
    s.point a - s.base = s.directionVector a := by
  simpa using s.point_sub_point a 0

/-- The carrier is exactly the translate of the direction carrier by the base
point. -/
theorem carrier_eq_base_add_directionCarrier :
    s.carrier = (fun v : Fin m → F => s.base + v) '' s.directionCarrier := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨s.directionVector a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases hv with ⟨a, rfl⟩
    exact ⟨a, rfl⟩

/-- Translating a carrier point by a represented direction stays inside the
carrier. -/
theorem add_directionCarrier_mem_carrier {x v : Fin m → F}
    (hx : x ∈ s.carrier) (hv : v ∈ s.directionCarrier) :
    x + v ∈ s.carrier := by
  rcases hx with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  exact ⟨a + b, by rw [point_add_directionVector]⟩

/-- Differences of two carrier points lie in the direction carrier. -/
theorem sub_mem_directionCarrier_of_mem_carrier {x y : Fin m → F}
    (hx : x ∈ s.carrier) (hy : y ∈ s.carrier) :
    x - y ∈ s.directionCarrier := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a - b, by rw [point_sub_point]⟩

/-- A point lies in the carrier iff its displacement from the base lies in the
direction carrier. -/
theorem mem_carrier_iff_sub_base_mem_directionCarrier (x : Fin m → F) :
    x ∈ s.carrier ↔ x - s.base ∈ s.directionCarrier := by
  constructor
  · intro hx
    exact s.sub_mem_directionCarrier_of_mem_carrier hx s.base_mem_carrier
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hx : x = s.base + s.directionVector a := by
      calc
        x = s.base + (x - s.base) := by
          ext j
          simp [sub_eq_add_neg, add_left_comm]
        _ = s.base + s.directionVector a := by rw [ha]
    exact (hx.trans (s.base_add_directionVector a)).symm

/-- The direction carrier is closed under addition. -/
theorem directionCarrier_add_mem {u v : Fin m → F}
    (hu : u ∈ s.directionCarrier) (hv : v ∈ s.directionCarrier) :
    u + v ∈ s.directionCarrier := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  exact ⟨a + b, s.directionVector_add a b⟩

/-- The direction carrier is closed under negation. -/
theorem directionCarrier_neg_mem {u : Fin m → F}
    (hu : u ∈ s.directionCarrier) :
    -u ∈ s.directionCarrier := by
  rcases hu with ⟨a, rfl⟩
  exact ⟨-a, s.directionVector_neg a⟩

/-- The direction carrier is closed under subtraction. -/
theorem directionCarrier_sub_mem {u v : Fin m → F}
    (hu : u ∈ s.directionCarrier) (hv : v ∈ s.directionCarrier) :
    u - v ∈ s.directionCarrier := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  exact ⟨a - b, s.directionVector_sub a b⟩

end SubfieldAffineFlat

end

end
end PCP.MRLowDegree
