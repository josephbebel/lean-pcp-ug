import Mathlib.LinearAlgebra.StdBasis
import Mathlib.FieldTheory.Finiteness

/-!
# Subfield coordinates for the dimension induction

The dimension induction of Moshkovitz–Raz (*Sub-constant error low degree test of
almost-linear size*) samples directions from a subfield `K` and views their spans inside
`F^m` for the large field `F`. This file proves the coordinate facts used throughout:
embedding `K^m` into `F^m` (`embeddedSubfieldVector`), forming large-field combinations of
subfield directions (`subfieldCoordinateCombination`), uniqueness of coordinates for
independent directions, and recognizing the combinations whose coordinates come from `K`.
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Coordinatewise embedding of a subfield vector into the large-field ambient space. -/
def embeddedSubfieldVector {m : ℕ} (x : Fin m → K) : Fin m → F :=
  fun j => algebraMap K F (x j)

/-- Large-field coordinate combination of subfield-valued direction vectors:
`∑ i, a i • y i` with `a : Fin k → F` and `y i ∈ K^m` embedded in `F^m`. -/
def subfieldCoordinateCombination {k m : ℕ} (y : Fin k → Fin m → K) (a : Fin k → F) :
    Fin m → F :=
  fun j => ∑ i : Fin k, a i * algebraMap K F (y i j)

@[simp]
theorem embeddedSubfieldVector_zero {m : ℕ} :
    embeddedSubfieldVector (K := K) (F := F) (m := m) 0 = 0 := by
  ext j
  simp [embeddedSubfieldVector]

@[simp]
theorem embeddedSubfieldVector_add {m : ℕ} (x y : Fin m → K) :
    embeddedSubfieldVector (F := F) (x + y) =
      embeddedSubfieldVector (F := F) x + embeddedSubfieldVector (F := F) y := by
  ext j
  simp [embeddedSubfieldVector]

@[simp]
theorem embeddedSubfieldVector_smul {m : ℕ} (c : K) (x : Fin m → K) :
    embeddedSubfieldVector (F := F) (c • x) =
      algebraMap K F c • embeddedSubfieldVector (F := F) x := by
  ext j
  simp [embeddedSubfieldVector]

/-- The coordinatewise embedding is injective because the field embedding is injective. -/
theorem embeddedSubfieldVector_injective {m : ℕ} :
    Function.Injective (embeddedSubfieldVector (K := K) (F := F) (m := m)) := by
  intro x y hxy
  funext j
  exact RingHom.injective (algebraMap K F) (congrFun hxy j)

@[simp]
theorem embeddedSubfieldVector_eq_iff {m : ℕ} (x y : Fin m → K) :
    embeddedSubfieldVector (F := F) x = embeddedSubfieldVector (F := F) y ↔ x = y :=
  embeddedSubfieldVector_injective.eq_iff

@[simp]
theorem embeddedSubfieldVector_single_one {m : ℕ} (i : Fin m) :
    embeddedSubfieldVector (K := K) (F := F) (Pi.single i (1 : K)) =
      Pi.single i (1 : F) := by
  classical
  ext j
  by_cases h : j = i
  · subst h
    simp [embeddedSubfieldVector]
  · simp [embeddedSubfieldVector, Pi.single_eq_of_ne h]

/--
The standard subfield coordinate directions remain linearly independent after
embedding in `F^m`.
-/
theorem linearIndependent_embeddedSubfieldVector_single_one (m : ℕ) :
    LinearIndependent F
      (fun i : Fin m => embeddedSubfieldVector (K := K) (F := F) (Pi.single i (1 : K))) := by
  classical
  convert (Pi.basisFun F (Fin m)).linearIndependent using 1
  ext i j
  rw [Pi.basisFun_apply]
  exact congrFun (embeddedSubfieldVector_single_one (K := K) (F := F) i) j

/--
Any injectively selected subfamily of the embedded standard subfield coordinate
directions is linearly independent.
-/
theorem linearIndependent_embeddedSubfieldVector_single_one_comp {k m : ℕ}
    (f : Fin k → Fin m) (hf : Function.Injective f) :
    LinearIndependent F
      (fun i : Fin k => embeddedSubfieldVector (K := K) (F := F) (Pi.single (f i) (1 : K))) := by
  classical
  have hli :=
    (linearIndependent_embeddedSubfieldVector_single_one (K := K) (F := F) m).comp f hf
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  exact hli g (by simpa [Function.comp_apply] using hg)

/--
Combining embedded subfield directions with subfield coefficients is the same
as embedding the corresponding `K`-linear combination.
-/
theorem subfieldCoordinateCombination_algebraMap_coeff {k m : ℕ}
    (y : Fin k → Fin m → K) (c : Fin k → K) :
    subfieldCoordinateCombination (K := K) (F := F) y (fun i => algebraMap K F (c i)) =
      embeddedSubfieldVector (F := F) (∑ i : Fin k, c i • y i) := by
  ext j
  simp [subfieldCoordinateCombination, embeddedSubfieldVector, Finset.sum_apply, map_sum,
    map_mul]

/--
For the standard coordinate directions, the coordinate combination is the large-field
coordinate vector itself.
-/
@[simp]
theorem subfieldCoordinateCombination_single_one {m : ℕ} (a : Fin m → F) :
    subfieldCoordinateCombination (K := K) (F := F)
        (fun i : Fin m => Pi.single i (1 : K)) a = a := by
  classical
  ext j
  change
    (∑ i : Fin m, a i *
      algebraMap K F ((Pi.single i (1 : K) : Fin m → K) j)) = a j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _hi hij
    have hji : j ≠ i := by exact fun h => hij h.symm
    simp [Pi.single_eq_of_ne hji]
  · intro hj
    simp at hj

/--
With subfield coefficients, a coordinate combination of `K`-linearly
independent directions vanishes only for the zero coefficient vector.
-/
theorem subfieldCoordinateCombination_algebraMap_coeff_eq_zero_iff {k m : ℕ}
    {y : Fin k → Fin m → K} (hlin : LinearIndependent K y) (c : Fin k → K) :
    subfieldCoordinateCombination (K := K) (F := F) y (fun i => algebraMap K F (c i)) = 0 ↔
      ∀ i, c i = 0 := by
  classical
  rw [subfieldCoordinateCombination_algebraMap_coeff]
  constructor
  · intro h i
    have hsum : ∑ j : Fin k, c j • y j = 0 := by
      apply embeddedSubfieldVector_injective (F := F)
      simpa using h
    exact (Fintype.linearIndependent_iff.mp hlin c hsum) i
  · intro hc
    ext j
    simp [hc]

/--
A coordinate combination is zero exactly when all coordinates are zero,
assuming the embedded directions are already known to be `F`-linearly
independent.
-/
theorem subfieldCoordinateCombination_eq_zero_iff_of_linearIndependent {k m : ℕ}
    {y : Fin k → Fin m → K}
    (hlin : LinearIndependent F (fun i : Fin k =>
      embeddedSubfieldVector (K := K) (F := F) (y i)))
    (a : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y a = 0 ↔ ∀ i, a i = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hlin
  constructor
  · intro h i
    exact hlin a (by
      ext j
      simpa [subfieldCoordinateCombination, embeddedSubfieldVector, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using congrFun h j) i
  · intro h
    ext j
    simp [subfieldCoordinateCombination, h]

/-- Embedded independent directions have unique large-field coordinates. -/
theorem subfieldCoordinateCombination_eq_iff_of_linearIndependent {k m : ℕ}
    {y : Fin k → Fin m → K}
    (hlin : LinearIndependent F (fun i : Fin k =>
      embeddedSubfieldVector (K := K) (F := F) (y i)))
    (a b : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y a =
        subfieldCoordinateCombination (K := K) (F := F) y b ↔
      a = b := by
  constructor
  · intro h
    funext i
    have hzero := (subfieldCoordinateCombination_eq_zero_iff_of_linearIndependent
      (K := K) (F := F) (y := y) hlin (a - b)).1 ?_
    · exact sub_eq_zero.1 (hzero i)
    · have hdiff :
          subfieldCoordinateCombination (K := K) (F := F) y (a - b) =
            subfieldCoordinateCombination (K := K) (F := F) y a -
              subfieldCoordinateCombination (K := K) (F := F) y b := by
        ext j
        simp [subfieldCoordinateCombination, sub_mul, Finset.sum_sub_distrib]
      rw [hdiff, h, sub_self]
  · intro h
    rw [h]

/--
Inside an `F`-linearly independent coordinate chart, a combination lies in the
subfield-coordinate image exactly when its coordinate vector is obtained by
embedding `K`-coordinates.
-/
theorem subfieldCoordinateCombination_mem_subfieldCoordinateRange_iff {k m : ℕ}
    {y : Fin k → Fin m → K}
    (hlin : LinearIndependent F (fun i : Fin k =>
      embeddedSubfieldVector (K := K) (F := F) (y i)))
    (a : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y a ∈
        Set.range (fun c : Fin k → K =>
          subfieldCoordinateCombination (K := K) (F := F) y (fun i => algebraMap K F (c i))) ↔
      ∃ c : Fin k → K, a = fun i => algebraMap K F (c i) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    exact (subfieldCoordinateCombination_eq_iff_of_linearIndependent
      (K := K) (F := F) (y := y) hlin a (fun i => algebraMap K F (c i))).1 hc.symm
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

end

end
end PCP.MRLowDegree
