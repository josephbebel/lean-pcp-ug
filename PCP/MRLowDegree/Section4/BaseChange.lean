import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import PCP.MRLowDegree.Section4.Coordinates

/-!
# Base change for subfield directions

The argument of Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*)
repeatedly uses that vectors in `K^m` are linearly independent over the subfield `K` iff their
coordinatewise images in `F^m` are linearly independent over `F`. Mathlib proves the general
finite base-change theorem (`linearIndependent_algebraMap_comp_iff`); this file specializes it
to `embeddedSubfieldVector` and `subfieldCoordinateCombination`, and proves that a large-field
combination of independent subfield directions that is itself a subfield vector has subfield
coefficients (`span_F(y_i) ∩ K^m = span_K(y_i)`).
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/--
Subfield directions that are independent over `K` remain independent after
embedding into the large-field ambient space.
-/
theorem linearIndependent_embeddedSubfieldVector_of_linearIndependent {k m : ℕ}
    {y : Fin k → Fin m → K} (hlin : LinearIndependent K y) :
    LinearIndependent F
      (fun i : Fin k => embeddedSubfieldVector (K := K) (F := F) (y i)) := by
  have hbase :
      LinearIndependent F (fun i : Fin k => algebraMap K F ∘ y i) := by
    exact (linearIndependent_algebraMap_comp_iff
      (R := K) (S := F) (ι := Fin k) (ι' := Fin m) (v := y)).2 hlin
  exact hbase

/--
Embedded subfield directions that are independent over the large field were
already independent over the subfield.
-/
theorem linearIndependent_of_linearIndependent_embeddedSubfieldVector {k m : ℕ}
    {y : Fin k → Fin m → K}
    (hlin : LinearIndependent F (fun i : Fin k =>
      embeddedSubfieldVector (K := K) (F := F) (y i))) :
    LinearIndependent K y := by
  have hbase : LinearIndependent F (fun i : Fin k => algebraMap K F ∘ y i) := by
    exact hlin
  exact (linearIndependent_algebraMap_comp_iff
    (R := K) (S := F) (ι := Fin k) (ι' := Fin m) (v := y)).1 hbase

/--
The coordinate combination of `K`-independent subfield directions is
zero exactly when all large-field coefficients are zero.
-/
theorem subfieldCoordinateCombination_eq_zero_iff {k m : ℕ}
    {y : Fin k → Fin m → K} (hlin : LinearIndependent K y) (a : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y a = 0 ↔ ∀ i, a i = 0 := by
  exact subfieldCoordinateCombination_eq_zero_iff_of_linearIndependent
    (K := K) (F := F) (y := y)
    (linearIndependent_embeddedSubfieldVector_of_linearIndependent
      (K := K) (F := F) hlin)
    a

/--
Large-field coordinates in a `K`-independent subfield direction frame are
unique.
-/
theorem subfieldCoordinateCombination_eq_iff {k m : ℕ}
    {y : Fin k → Fin m → K} (hlin : LinearIndependent K y) (a b : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y a =
        subfieldCoordinateCombination (K := K) (F := F) y b ↔
      a = b := by
  exact subfieldCoordinateCombination_eq_iff_of_linearIndependent
    (K := K) (F := F) (y := y)
    (linearIndependent_embeddedSubfieldVector_of_linearIndependent
      (K := K) (F := F) hlin)
    a b

/--
In a `K`-independent subfield direction frame, a large-field combination lands
in the subfield-coordinate span exactly when all its frame coordinates are in
the embedded subfield.
-/
theorem subfieldCoordinateCombination_mem_subfieldCoordinateRange_iff_of_linearIndependent
    {k m : ℕ} {y : Fin k → Fin m → K}
    (hlin : LinearIndependent K y) (a : Fin k → F) :
    subfieldCoordinateCombination (K := K) (F := F) y a ∈
        Set.range (fun c : Fin k → K =>
          subfieldCoordinateCombination (K := K) (F := F) y
            (fun i => algebraMap K F (c i))) ↔
      ∃ c : Fin k → K, a = fun i => algebraMap K F (c i) := by
  exact subfieldCoordinateCombination_mem_subfieldCoordinateRange_iff
    (K := K) (F := F) (y := y)
    (linearIndependent_embeddedSubfieldVector_of_linearIndependent
      (K := K) (F := F) hlin)
    a

/--
Scalar-extension intersection for represented subfield coordinate frames.

If a large-field linear combination of subfield-valued independent directions is
itself an embedded subfield vector, then every large-field coefficient comes
from the subfield.  This is the base-change fact behind the
self-similarity identity
`span_F(y_i) ∩ K^m = span_K(y_i)`.
-/
theorem subfieldCoordinateCombination_coefficients_from_embedded_eq {k m : ℕ}
    {y : Fin k → Fin m → K}
    (hlin : LinearIndependent F (fun i : Fin k =>
      embeddedSubfieldVector (K := K) (F := F) (y i)))
    {u : Fin m → K} {a : Fin k → F}
    (h : embeddedSubfieldVector (K := K) (F := F) u =
      subfieldCoordinateCombination (K := K) (F := F) y a) :
    ∃ c : Fin k → K, a = fun i => algebraMap K F (c i) := by
  classical
  have hlinK := linearIndependent_of_linearIndependent_embeddedSubfieldVector
    (K := K) (F := F) (y := y) hlin
  let I : Set (Fin m → K) := hlinK.linearIndepOn_id.extend (Set.subset_univ _)
  let b : Module.Basis I K (Fin m → K) := Module.Basis.extend hlinK.linearIndepOn_id
  let e := TensorProduct.piScalarRight K F F (Fin m)
  let bF : Module.Basis I F (Fin m → F) := (b.baseChange F).map e
  let idx : Fin k → I := fun i =>
    ⟨y i, hlinK.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩
  have hb_idx : ∀ i, b (idx i) = y i := by
    intro i
    change Module.Basis.extend hlinK.linearIndepOn_id (idx i) = (idx i : Fin m → K)
    exact Module.Basis.extend_apply_self hlinK.linearIndepOn_id (idx i)
  have hbF_idx : ∀ i, bF (idx i) = embeddedSubfieldVector (K := K) (F := F) (y i) := by
    intro i
    ext j
    simp [bF, e, hb_idx, embeddedSubfieldVector, Algebra.algebraMap_eq_smul_one]
  have hidx_inj : Function.Injective idx := by
    intro p q hpq
    apply hlinK.injective
    exact Subtype.ext_iff.mp hpq
  refine ⟨fun i => b.repr u (idx i), ?_⟩
  funext i
  have hrepr_left :
      bF.repr (embeddedSubfieldVector (K := K) (F := F) u) (idx i) =
        algebraMap K F (b.repr u (idx i)) := by
    change (b.baseChange F).repr
        (e.symm (embeddedSubfieldVector (K := K) (F := F) u)) (idx i) =
      algebraMap K F (b.repr u (idx i))
    have hpi : e.symm (embeddedSubfieldVector (K := K) (F := F) u) = (1 : F) ⊗ₜ[K] u := by
      apply e.injective
      ext j
      simp [e, embeddedSubfieldVector, Algebra.algebraMap_eq_smul_one]
    rw [hpi]
    rw [Module.Basis.baseChange_repr_tmul]
    simp [Algebra.algebraMap_eq_smul_one]
  have hsum :
      subfieldCoordinateCombination (K := K) (F := F) y a =
        ∑ j : Fin k, a j • bF (idx j) := by
    ext t
    simp [subfieldCoordinateCombination, hbF_idx, embeddedSubfieldVector, smul_eq_mul]
  have hrepr_right :
      bF.repr (subfieldCoordinateCombination (K := K) (F := F) y a) (idx i) = a i := by
    rw [hsum]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, bF.repr_self]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _hj hji
      have hne : idx i ≠ idx j := fun hij => hji (hidx_inj hij.symm)
      rw [Finsupp.single_eq_of_ne hne, smul_zero]
    · intro hi
      simp at hi
  calc
    a i = bF.repr (subfieldCoordinateCombination (K := K) (F := F) y a) (idx i) :=
      hrepr_right.symm
    _ = bF.repr (embeddedSubfieldVector (K := K) (F := F) u) (idx i) := by rw [← h]
    _ = algebraMap K F (b.repr u (idx i)) := hrepr_left

end

end
end PCP.MRLowDegree
