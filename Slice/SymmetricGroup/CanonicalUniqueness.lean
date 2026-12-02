import Slice.SymmetricGroup.NormalizedRepresentation

/-!
# Canonical uniqueness modulo lower degree

`normalizedArrays k n` is the orthogonal complement, for the coefficient pairing, of the arrays
whose represented function on `S_n` has degree at most `k`. On this subspace the coefficient
representation is injective modulo lower degree: two canonical arrays of degree `k + 1` whose
represented functions differ by a function of degree at most `k` are equal. So a function of
degree `k + 1` has at most one canonical top-layer coefficient array (in the sense of
Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*, §6).
-/

namespace Slice.SymmetricGroup

noncomputable section

/-- A canonical coefficient array representing a lower-degree function is zero. -/
theorem canonicalArray_eq_zero_of_representation_mem_lower
    {k n : ℕ} {a : CoefficientArray (k + 1) n}
    (ha : a ∈ normalizedArrays k n)
    (hrep : coefficientRepresentation a ∈ permDegreeLE n k) :
    a = 0 := by
  have haLower : a ∈ lowerCorrectionArrays k n := hrep
  have hself : coefficientPairing (k + 1) n a a = 0 :=
    (mem_normalizedArrays_iff a).mp ha a haLower
  exact coefficientPairing_self_eq_zero a hself

/-- Canonical top-layer arrays are unique modulo a lower-degree represented function. -/
theorem canonicalArray_eq_of_sub_representation_mem_lower
    {k n : ℕ} {a b : CoefficientArray (k + 1) n}
    (ha : a ∈ normalizedArrays k n)
    (hb : b ∈ normalizedArrays k n)
    (hrep : coefficientRepresentation (a - b) ∈ permDegreeLE n k) :
    a = b := by
  apply sub_eq_zero.mp
  exact canonicalArray_eq_zero_of_representation_mem_lower
    ((normalizedArrays k n).sub_mem ha hb) hrep

/-- In particular, the representation map is injective on the canonical subspace. -/
theorem canonicalArray_eq_of_representation_eq
    {k n : ℕ} {a b : CoefficientArray (k + 1) n}
    (ha : a ∈ normalizedArrays k n)
    (hb : b ∈ normalizedArrays k n)
    (hrep : coefficientRepresentation a = coefficientRepresentation b) :
    a = b := by
  apply canonicalArray_eq_of_sub_representation_mem_lower ha hb
  have hzero : coefficientRepresentation (a - b) = 0 := by
    change (coefficientRepresentationLinear (k + 1) n) (a - b) = 0
    rw [map_sub]
    change coefficientRepresentation a - coefficientRepresentation b = 0
    rw [hrep, sub_self]
  rw [hzero]
  exact (permDegreeLE n k).zero_mem

end
end Slice.SymmetricGroup
