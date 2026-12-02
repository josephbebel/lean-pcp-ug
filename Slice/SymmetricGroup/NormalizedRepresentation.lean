import Slice.SymmetricGroup.Hypercontractivity
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Existence of a normalized representation (§6.1 of Filmus–Kindler–Lifshitz–Minzer)

Source: Filmus–Kindler–Lifshitz–Minzer (FKLM), *Hypercontractivity on the symmetric group*,
§6.1, Definition 6.1 and Lemma 6.2.

A function `f : S_n → ℝ` of degree at most `t` is a linear combination of the monomials
`1_{I → J}` with `|I| = |J| ≤ t`.  That spanning set is *not* a basis, so the coefficient list
is not unique; FKLM single out the *normalized* (Dunkl's *harmonic*, O'Donnell's *zero-flux*)
lists, in which averaging the coefficients over any single source coordinate, or any single
target coordinate, gives `0`.  Lemma 6.2 says every `f` of degree `≤ t` is
a normalized degree-`t` list plus a function of degree `≤ t-1`; iterating gives the layered
decomposition `f = f_0 + ⋯ + f_d` (`exists_layered_normalized_representation`).

## A gap in Claim 6.3

Item 2 of Claim 6.3 of the paper asserts that subtracting a coordinate
average preserves the other source-coordinate normalization relations. Its interchange
of sums overlooks the changing distinctness constraint: replacing coordinate `r` by `i`
changes the admissible values at `r'` to exclude `i`, rather than the original value.
`Slice.SymmetricGroup.sum_eraseFiber_eq_neg_boundary` identifies the resulting boundary term;
the normalization assumptions do not justify setting it to zero.
The construction below obtains all normalization relations simultaneously by an
orthogonal-complement decomposition.

## The proof of Lemma 6.2 used here

The statement is nevertheless true, and admits a short non-inductive proof.  Write
`Φ : CoefficientArray t n →ₗ[ℝ] (S_n → ℝ)` for the representation map and put

```text
R = Φ⁻¹(V_{t-1})  ⊆ CoefficientArray t n.
```

`R` is a submodule (`lowerCorrectionArrays`), and (this is the only place where any
combinatorics is needed) it contains every *fibre array* `∑_i 1_{(I[r ← i], J)}`, because summing
the monomial `1_{I[r←i] → J}` over the admissible `i` collapses it to the degree-`(t-1)` monomial
`1_{I∖r → J∖r}` (`permMonomial_sum_orderedTupleInsertAt_eq`).  Splitting `a = c + b` along
`R ⊕ Rᗮ` for the standard positive definite pairing on coefficient arrays, orthogonality of `b`
to those fibre arrays is exactly the family of normalizing relations, and `Φ c ∈ V_{t-1}`
holds by definition of `R`.  Coordinate symmetry then comes for free: `R` is invariant under
the simultaneous coordinate action (that action does not change `Φ`), hence so is `Rᗮ`, so
`b` may be replaced by its symmetrization without leaving `Rᗮ`.

This proof does not use Claim 6.3 and is not an induction over the coordinates.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- Ordered tuples have decidable equality: they are functions between finite types. -/
instance orderedTupleDecidableEq (k n : ℕ) : DecidableEq (OrderedTuple k n) := by
  intro S T
  exact decidable_of_iff (S.1 = T.1) ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩

/-- The paper's coefficient list `a(I,J)`, indexed by pairs of ordered `t`-tuples. -/
abbrev CoefficientArray (t n : ℕ) : Type :=
  OrderedTuple t n → OrderedTuple t n → ℝ

/-! ## Definition 6.1 -/

/-- The first family of normalizing relations of Definition 6.1: for every source coordinate
`r`, every completion `S` of the remaining source coordinates and every target tuple `T`, the
coefficients average to `0` over the admissible values of coordinate `r`. -/
def IsSourceNormalized {k n : ℕ} (a : CoefficientArray (k + 1) n) : Prop :=
  ∀ (r : Fin (k + 1)) (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n),
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      a (orderedTupleInsertAt r S i) T) = 0

/-- The second family of normalizing relations of Definition 6.1, on the target side. -/
def IsTargetNormalized {k n : ℕ} (a : CoefficientArray (k + 1) n) : Prop :=
  ∀ (r : Fin (k + 1)) (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n),
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      a S (orderedTupleInsertAt r T j)) = 0

/-- **Definition 6.1**: the three normalizing conditions on a coefficient list of positive
degree: the source-side relations, the target-side relations, and coordinate symmetry. -/
structure IsNormalizedRepresentation {k n : ℕ} (a : CoefficientArray (k + 1) n) : Prop where
  source : IsSourceNormalized a
  target : IsTargetNormalized a
  coordinateSymmetric : IsCoordinateSymmetric a

/-- Definition 6.1 for a list of any degree; at degree `0` there is no relation to state. -/
def IsNormalizedArray {n : ℕ} : (t : ℕ) → CoefficientArray t n → Prop
  | 0, _ => True
  | (_ + 1), a => IsNormalizedRepresentation a

theorem isNormalizedArray_succ {k n : ℕ} (a : CoefficientArray (k + 1) n) :
    IsNormalizedArray (k + 1) a ↔ IsNormalizedRepresentation a := Iff.rfl

theorem isNormalizedArray_zero {n : ℕ} (a : CoefficientArray 0 n) :
    IsNormalizedArray 0 a := trivial

/-! ## The representation map as a linear map -/

/-- `coefficientRepresentation` as a linear map. -/
def coefficientRepresentationLinear (t n : ℕ) :
    CoefficientArray t n →ₗ[ℝ] (Equiv.Perm (Fin n) → ℝ) where
  toFun := coefficientRepresentation
  map_add' a b := by
    funext π
    simp only [coefficientRepresentation, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext π
    simp only [coefficientRepresentation, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

@[simp] theorem coefficientRepresentationLinear_apply {t n : ℕ} (a : CoefficientArray t n) :
    coefficientRepresentationLinear t n a = coefficientRepresentation a := rfl

@[simp] theorem coefficientRepresentation_zero {t n : ℕ} :
    coefficientRepresentation (0 : CoefficientArray t n) = 0 := by
  funext π
  simp [coefficientRepresentation]

@[simp] theorem orderedTupleReindexEquiv_apply {t n : ℕ} (σ : Equiv.Perm (Fin t))
    (P : OrderedTuple t n) : orderedTupleReindexEquiv σ P = orderedTupleReindex σ P := rfl

@[simp] theorem orderedTupleReindex_symm_reindex {t n : ℕ} (σ : Equiv.Perm (Fin t))
    (P : OrderedTuple t n) :
    orderedTupleReindex σ.symm (orderedTupleReindex σ P) = P := by
  apply Subtype.ext
  funext a
  simp [orderedTupleReindex, Function.comp_apply]

/-- The coefficient list of the single monomial `1_{P → Q}`. -/
def unitCoefficientArray {t n : ℕ} (P Q : OrderedTuple t n) : CoefficientArray t n :=
  fun S T => if S = P ∧ T = Q then 1 else 0

theorem coefficientRepresentation_unitCoefficientArray {t n : ℕ} (P Q : OrderedTuple t n) :
    coefficientRepresentation (unitCoefficientArray P Q) = permMonomial P Q := by
  funext π
  simp only [coefficientRepresentation, unitCoefficientArray]
  rw [Finset.sum_eq_single P]
  · rw [Finset.sum_eq_single Q]
    · simp
    · intro T _ hT
      simp [hT]
    · intro h
      exact absurd (Finset.mem_univ Q) h
  · intro S _ hS
    refine Finset.sum_eq_zero ?_
    intro T _
    simp [hS]
  · intro h
    exact absurd (Finset.mem_univ P) h

/-! ## The pairing on coefficient arrays -/

/-- The standard positive definite pairing on coefficient lists. -/
def coefficientPairing (t n : ℕ) :
    LinearMap.BilinForm ℝ (CoefficientArray t n) :=
  LinearMap.mk₂ ℝ
    (fun a b => ∑ P : OrderedTuple t n, ∑ Q : OrderedTuple t n, a P Q * b P Q)
    (by
      intro a₁ a₂ b
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c a b
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (by
      intro a b₁ b₂
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c a b
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro P _
      refine Finset.sum_congr rfl ?_
      intro Q _
      ring)

theorem coefficientPairing_apply {t n : ℕ} (a b : CoefficientArray t n) :
    coefficientPairing t n a b =
      ∑ P : OrderedTuple t n, ∑ Q : OrderedTuple t n, a P Q * b P Q := rfl

theorem coefficientPairing_comm {t n : ℕ} (a b : CoefficientArray t n) :
    coefficientPairing t n a b = coefficientPairing t n b a := by
  simp only [coefficientPairing_apply]
  refine Finset.sum_congr rfl ?_
  intro P _
  refine Finset.sum_congr rfl ?_
  intro Q _
  ring

theorem coefficientPairing_isRefl (t n : ℕ) :
    (coefficientPairing t n).IsRefl := by
  intro a b h
  rw [coefficientPairing_comm]
  exact h

theorem coefficientPairing_self_eq_zero {t n : ℕ} (a : CoefficientArray t n)
    (h : coefficientPairing t n a a = 0) : a = 0 := by
  have hnonneg : ∀ P : OrderedTuple t n, P ∈ (Finset.univ : Finset (OrderedTuple t n)) →
      (0 : ℝ) ≤ ∑ Q : OrderedTuple t n, a P Q * a P Q := by
    intro P _
    refine Finset.sum_nonneg ?_
    intro Q _
    exact mul_self_nonneg _
  rw [coefficientPairing_apply] at h
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
  funext P Q
  have hP := hrow P (Finset.mem_univ P)
  have hnonneg' : ∀ Q : OrderedTuple t n, Q ∈ (Finset.univ : Finset (OrderedTuple t n)) →
      (0 : ℝ) ≤ a P Q * a P Q := by
    intro Q _
    exact mul_self_nonneg _
  have hQ := (Finset.sum_eq_zero_iff_of_nonneg hnonneg').mp hP Q (Finset.mem_univ Q)
  have : a P Q = 0 := by
    nlinarith [hQ, mul_self_nonneg (a P Q)]
  simpa using this

theorem coefficientPairing_restrict_nondegenerate {t n : ℕ}
    (W : Submodule ℝ (CoefficientArray t n)) :
    ((coefficientPairing t n).restrict W).Nondegenerate := by
  constructor
  · intro x hx
    have hxx := hx x
    rw [LinearMap.BilinForm.restrict_apply] at hxx
    exact Subtype.ext (coefficientPairing_self_eq_zero (x : CoefficientArray t n) hxx)
  · intro y hy
    have hyy := hy y
    rw [LinearMap.BilinForm.restrict_apply] at hyy
    exact Subtype.ext (coefficientPairing_self_eq_zero (y : CoefficientArray t n) hyy)

theorem coefficientPairing_unitCoefficientArray_left {t n : ℕ} (P Q : OrderedTuple t n)
    (b : CoefficientArray t n) :
    coefficientPairing t n (unitCoefficientArray P Q) b = b P Q := by
  simp only [coefficientPairing_apply, unitCoefficientArray]
  rw [Finset.sum_eq_single P]
  · rw [Finset.sum_eq_single Q]
    · simp
    · intro T _ hT
      simp [hT]
    · intro h
      exact absurd (Finset.mem_univ Q) h
  · intro S _ hS
    refine Finset.sum_eq_zero ?_
    intro T _
    simp [hS]
  · intro h
    exact absurd (Finset.mem_univ P) h

/-! ## The correction space `R = Φ⁻¹(V_{t-1})` -/

/-- The coefficient lists whose represented function already has degree `≤ k`.  Modifying a
coefficient list by an element of this submodule changes the represented function only by
something of lower degree, which is what Lemma 6.2 is allowed to do. -/
def lowerCorrectionArrays (k n : ℕ) : Submodule ℝ (CoefficientArray (k + 1) n) :=
  Submodule.comap (coefficientRepresentationLinear (k + 1) n) (permDegreeLE n k)

theorem coefficientRepresentation_mem_permDegreeLE_of_mem_lowerCorrectionArrays
    {k n : ℕ} {c : CoefficientArray (k + 1) n} (hc : c ∈ lowerCorrectionArrays k n) :
    coefficientRepresentation c ∈ permDegreeLE n k := hc

/-- The source-side fibre array: the coefficient list of `∑_i 1_{I[r ← i] → J}`. -/
def sourceFiberArray {k n : ℕ} (r : Fin (k + 1)) (S : OrderedTuple k n)
    (T : OrderedTuple (k + 1) n) : CoefficientArray (k + 1) n :=
  ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
    unitCoefficientArray (orderedTupleInsertAt r S i) T

/-- The target-side fibre array. -/
def targetFiberArray {k n : ℕ} (r : Fin (k + 1)) (S : OrderedTuple (k + 1) n)
    (T : OrderedTuple k n) : CoefficientArray (k + 1) n :=
  ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
    unitCoefficientArray S (orderedTupleInsertAt r T j)

theorem sourceFiberArray_mem_lowerCorrectionArrays {k n : ℕ} (r : Fin (k + 1))
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n) :
    sourceFiberArray r S T ∈ lowerCorrectionArrays k n := by
  have hrep : coefficientRepresentation (sourceFiberArray r S T) =
      permMonomial S (orderedTupleRemoveAt r T) := by
    have := map_sum (coefficientRepresentationLinear (k + 1) n)
      (fun i : {i : Fin n // i ∉ Finset.univ.image S.1} =>
        unitCoefficientArray (orderedTupleInsertAt r S i) T) Finset.univ
    simp only [coefficientRepresentationLinear_apply,
      coefficientRepresentation_unitCoefficientArray] at this
    rw [sourceFiberArray, this, permMonomial_sum_orderedTupleInsertAt_eq]
  show coefficientRepresentation (sourceFiberArray r S T) ∈ permDegreeLE n k
  rw [hrep]
  exact Submodule.subset_span ⟨k, le_rfl, S, orderedTupleRemoveAt r T, rfl⟩

theorem targetFiberArray_mem_lowerCorrectionArrays {k n : ℕ} (r : Fin (k + 1))
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n) :
    targetFiberArray r S T ∈ lowerCorrectionArrays k n := by
  have hrep : coefficientRepresentation (targetFiberArray r S T) =
      permMonomial (orderedTupleRemoveAt r S) T := by
    have := map_sum (coefficientRepresentationLinear (k + 1) n)
      (fun j : {j : Fin n // j ∉ Finset.univ.image T.1} =>
        unitCoefficientArray S (orderedTupleInsertAt r T j)) Finset.univ
    simp only [coefficientRepresentationLinear_apply,
      coefficientRepresentation_unitCoefficientArray] at this
    rw [targetFiberArray, this, permMonomial_sum_orderedTupleInsertAt_target_eq]
  show coefficientRepresentation (targetFiberArray r S T) ∈ permDegreeLE n k
  rw [hrep]
  exact Submodule.subset_span ⟨k, le_rfl, orderedTupleRemoveAt r S, T, rfl⟩

theorem coefficientPairing_sourceFiberArray_left {k n : ℕ} (r : Fin (k + 1))
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n) (b : CoefficientArray (k + 1) n) :
    coefficientPairing (k + 1) n (sourceFiberArray r S T) b =
      ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1}, b (orderedTupleInsertAt r S i) T := by
  rw [sourceFiberArray, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact coefficientPairing_unitCoefficientArray_left _ _ b

theorem coefficientPairing_targetFiberArray_left {k n : ℕ} (r : Fin (k + 1))
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n) (b : CoefficientArray (k + 1) n) :
    coefficientPairing (k + 1) n (targetFiberArray r S T) b =
      ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1}, b S (orderedTupleInsertAt r T j) := by
  rw [targetFiberArray, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact coefficientPairing_unitCoefficientArray_left _ _ b

/-! ## Orthogonality to `R` *is* the family of normalizing relations -/

/-- The orthogonal complement of the correction space. -/
def normalizedArrays (k n : ℕ) : Submodule ℝ (CoefficientArray (k + 1) n) :=
  LinearMap.BilinForm.orthogonal (coefficientPairing (k + 1) n) (lowerCorrectionArrays k n)

theorem mem_normalizedArrays_iff {k n : ℕ} (b : CoefficientArray (k + 1) n) :
    b ∈ normalizedArrays k n ↔
      ∀ c ∈ lowerCorrectionArrays k n, coefficientPairing (k + 1) n c b = 0 := Iff.rfl

/-- An array in `normalizedArrays k n` whose represented function has degree at most `k` is zero.

This is the uniqueness statement used for the canonical layered representation; it is stated
for the orthogonal complement `normalizedArrays`, not for arbitrary arrays satisfying the
normalizing relations. -/
theorem normalizedArrays_eq_zero_of_rep_mem_lower
    {k n : ℕ} {a : CoefficientArray (k + 1) n}
    (ha : a ∈ normalizedArrays k n)
    (hrep : coefficientRepresentation a ∈ permDegreeLE n k) :
    a = 0 := by
  have haLower : a ∈ lowerCorrectionArrays k n := hrep
  have hself : coefficientPairing (k + 1) n a a = 0 :=
    (mem_normalizedArrays_iff a).mp ha a haLower
  exact coefficientPairing_self_eq_zero a hself

/-- Two arrays in `normalizedArrays k n` whose represented functions differ by a function of
degree at most `k` are equal. -/
theorem normalizedArrays_eq_of_rep_sub_mem_lower
    {k n : ℕ} {a b : CoefficientArray (k + 1) n}
    (ha : a ∈ normalizedArrays k n) (hb : b ∈ normalizedArrays k n)
    (hrep : coefficientRepresentation (a - b) ∈ permDegreeLE n k) :
    a = b := by
  have hab : a - b ∈ normalizedArrays k n := Submodule.sub_mem _ ha hb
  have hzero : a - b = 0 :=
    normalizedArrays_eq_zero_of_rep_mem_lower hab hrep
  exact sub_eq_zero.mp hzero

theorem isSourceNormalized_of_mem_normalizedArrays {k n : ℕ} {b : CoefficientArray (k + 1) n}
    (hb : b ∈ normalizedArrays k n) : IsSourceNormalized b := by
  intro r S T
  have h := (mem_normalizedArrays_iff b).mp hb _
    (sourceFiberArray_mem_lowerCorrectionArrays r S T)
  rwa [coefficientPairing_sourceFiberArray_left] at h

theorem isTargetNormalized_of_mem_normalizedArrays {k n : ℕ} {b : CoefficientArray (k + 1) n}
    (hb : b ∈ normalizedArrays k n) : IsTargetNormalized b := by
  intro r S T
  have h := (mem_normalizedArrays_iff b).mp hb _
    (targetFiberArray_mem_lowerCorrectionArrays r S T)
  rwa [coefficientPairing_targetFiberArray_left] at h

/-! ## The simultaneous coordinate action preserves `R` and its complement -/

theorem coordinateReindexCoefficient_mem_lowerCorrectionArrays {k n : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) {c : CoefficientArray (k + 1) n}
    (hc : c ∈ lowerCorrectionArrays k n) :
    coordinateReindexCoefficient σ c ∈ lowerCorrectionArrays k n := by
  show coefficientRepresentation (coordinateReindexCoefficient σ c) ∈ permDegreeLE n k
  rw [coefficientRepresentation_coordinateReindex_eq σ c]
  exact hc

theorem coefficientPairing_coordinateReindexCoefficient_right {t n : ℕ}
    (σ : Equiv.Perm (Fin t)) (c b : CoefficientArray t n) :
    coefficientPairing t n c (coordinateReindexCoefficient σ b) =
      coefficientPairing t n (coordinateReindexCoefficient σ.symm c) b := by
  simp only [coefficientPairing_apply, coordinateReindexCoefficient]
  refine Fintype.sum_equiv (orderedTupleReindexEquiv σ) _ _ ?_
  intro P
  refine Fintype.sum_equiv (orderedTupleReindexEquiv σ) _ _ ?_
  intro Q
  simp only [orderedTupleReindexEquiv_apply, orderedTupleReindex_symm_reindex]

theorem coordinateSymmetrize_eq_sum {t n : ℕ} (b : CoefficientArray t n) :
    coordinateSymmetrize b = ∑ σ : Equiv.Perm (Fin t), coordinateReindexCoefficient σ b := by
  funext P Q
  simp [coordinateSymmetrize, coordinateReindexCoefficient, Finset.sum_apply]

theorem coordinateSymmetrize_mem_normalizedArrays {k n : ℕ} {b : CoefficientArray (k + 1) n}
    (hb : b ∈ normalizedArrays k n) : coordinateSymmetrize b ∈ normalizedArrays k n := by
  rw [mem_normalizedArrays_iff]
  intro c hc
  rw [coordinateSymmetrize_eq_sum, map_sum]
  refine Finset.sum_eq_zero ?_
  intro σ _
  rw [coefficientPairing_coordinateReindexCoefficient_right]
  exact (mem_normalizedArrays_iff b).mp hb _
    (coordinateReindexCoefficient_mem_lowerCorrectionArrays σ.symm hc)

theorem isCoordinateSymmetric_smul {t n : ℕ} (r : ℝ) {a : CoefficientArray t n}
    (ha : IsCoordinateSymmetric a) : IsCoordinateSymmetric (r • a) := by
  intro σ S T
  show r * a (orderedTupleReindex σ S) (orderedTupleReindex σ T) = r * a S T
  rw [ha σ S T]

/-! ## Lemma 6.2 -/

/-- Every function of degree at most `k+1` is *some* degree-`(k+1)` coefficient list plus a
function of degree at most `k`.  (No normalization yet: this is only the statement that the
monomials of degree exactly `k+1` together with `V_k` span `V_{k+1}`.) -/
theorem exists_coefficientRepresentation_add_lower {k n : ℕ}
    (f : Equiv.Perm (Fin n) → ℝ) (hf : f ∈ permDegreeLE n (k + 1)) :
    ∃ (a : CoefficientArray (k + 1) n) (h : Equiv.Perm (Fin n) → ℝ),
      h ∈ permDegreeLE n k ∧ f = coefficientRepresentation a + h := by
  have hsub : permDegreeLE n (k + 1) ≤
      LinearMap.range (coefficientRepresentationLinear (k + 1) n) ⊔ permDegreeLE n k := by
    rw [permDegreeLE]
    refine Submodule.span_le.mpr ?_
    rintro F ⟨m, hm, S, T, rfl⟩
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · refine Submodule.mem_sup_right ?_
      exact Submodule.subset_span ⟨m, Nat.lt_succ_iff.mp hlt, S, T, rfl⟩
    · have hmk : m = k + 1 := le_antisymm hm hge
      subst hmk
      refine Submodule.mem_sup_left ?_
      exact ⟨unitCoefficientArray S T, coefficientRepresentation_unitCoefficientArray S T⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsub hf)
  obtain ⟨a, ha⟩ := hy
  exact ⟨a, z, hz, by rw [← hyz, ← ha]; rfl⟩

/-- The degree-`0` case: a function of degree `0` is exactly a degree-`0` coefficient list. -/
theorem exists_coefficientRepresentation_of_mem_permDegreeLE_zero {n : ℕ}
    (f : Equiv.Perm (Fin n) → ℝ) (hf : f ∈ permDegreeLE n 0) :
    ∃ a : CoefficientArray 0 n, f = coefficientRepresentation a := by
  have hsub : permDegreeLE n 0 ≤ LinearMap.range (coefficientRepresentationLinear 0 n) := by
    rw [permDegreeLE]
    refine Submodule.span_le.mpr ?_
    rintro F ⟨m, hm, S, T, rfl⟩
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    exact ⟨unitCoefficientArray S T, coefficientRepresentation_unitCoefficientArray S T⟩
  obtain ⟨a, ha⟩ := hsub hf
  exact ⟨a, ha.symm⟩

/-- **Lemma 6.2**, with all three conditions of Definition 6.1.

Every `f` of degree at most `t = k+1` is `h + g` with `h` of degree at most `t-1` and `g` the
function represented by a coefficient list satisfying the source-side normalizing relations, the
target-side normalizing relations, and coordinate symmetry.

The proof is not the paper's: see the module docstring for the gap in Claim 6.3 item 2 and for
the orthogonal-complement argument used here. -/
theorem normalized_rep_exists {k n : ℕ}
    (f : Equiv.Perm (Fin n) → ℝ) (hf : f ∈ permDegreeLE n (k + 1)) :
    ∃ (a : CoefficientArray (k + 1) n) (h : Equiv.Perm (Fin n) → ℝ),
      IsNormalizedRepresentation a ∧ a ∈ normalizedArrays k n ∧
        h ∈ permDegreeLE n k ∧
        f = coefficientRepresentation a + h := by
  obtain ⟨a₀, h₀, hh₀, hf₀⟩ := exists_coefficientRepresentation_add_lower f hf
  have hcompl := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (B := coefficientPairing (k + 1) n) (W := lowerCorrectionArrays k n)
    (coefficientPairing_isRefl (k + 1) n)
    (coefficientPairing_restrict_nondegenerate (lowerCorrectionArrays k n))
  have hmem : a₀ ∈ lowerCorrectionArrays k n ⊔ normalizedArrays k n := by
    rw [normalizedArrays, hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, hc, b₀, hb₀, hcb⟩ := Submodule.mem_sup.mp hmem
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin (k + 1))) : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  refine ⟨N⁻¹ • coordinateSymmetrize b₀, h₀ + coefficientRepresentation c, ?_, ?_, ?_, ?_⟩
  · have hb : N⁻¹ • coordinateSymmetrize b₀ ∈ normalizedArrays k n :=
      Submodule.smul_mem _ _ (coordinateSymmetrize_mem_normalizedArrays hb₀)
    exact
      { source := isSourceNormalized_of_mem_normalizedArrays hb
        target := isTargetNormalized_of_mem_normalizedArrays hb
        coordinateSymmetric :=
          isCoordinateSymmetric_smul _ (coordinateSymmetrize_isCoordinateSymmetric b₀) }
  · exact Submodule.smul_mem _ _ (coordinateSymmetrize_mem_normalizedArrays hb₀)
  · exact Submodule.add_mem _ hh₀
      (coefficientRepresentation_mem_permDegreeLE_of_mem_lowerCorrectionArrays hc)
  · have hsym : coefficientRepresentation (N⁻¹ • coordinateSymmetrize b₀) =
        coefficientRepresentation b₀ := by
      have h1 : coefficientRepresentation (N⁻¹ • coordinateSymmetrize b₀) =
          N⁻¹ • coefficientRepresentation (coordinateSymmetrize b₀) :=
        (coefficientRepresentationLinear (k + 1) n).map_smul N⁻¹ (coordinateSymmetrize b₀)
      rw [h1, coefficientRepresentation_coordinateSymmetrize_eq b₀, ← hN, smul_smul,
        inv_mul_cancel₀ hNne, one_smul]
    have hsplit : coefficientRepresentation a₀ =
        coefficientRepresentation c + coefficientRepresentation b₀ := by
      rw [← hcb]
      exact (coefficientRepresentationLinear (k + 1) n).map_add c b₀
    rw [hf₀, hsplit, hsym]
    abel

/-! ## The normalizing relations in `orderedTupleCons` form

The relations produced above are restated in the `orderedTupleCons` form used by the Claim 6.4
lemmas of `Slice.SymmetricGroup.Hypercontractivity`. -/

theorem orderedTupleInsertAt_zero {k n : ℕ} (S : OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) :
    orderedTupleInsertAt 0 S i = orderedTupleCons S i := by
  apply Subtype.ext
  funext x
  simp [orderedTupleInsertAt, orderedTupleReindex]

/-- The source relations of a normalized list, in the `orderedTupleCons` form used by
`sourceNormalizedCoefficient` and friends. -/
theorem sum_cons_eq_zero_of_isSourceNormalized {k n : ℕ} {a : CoefficientArray (k + 1) n}
    (ha : IsSourceNormalized a) (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n) :
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1}, a (orderedTupleCons S i) T) = 0 := by
  have h := ha 0 S T
  simpa only [orderedTupleInsertAt_zero] using h

/-- The target relations of a normalized list, in the `orderedTupleCons` form. -/
theorem sum_cons_target_eq_zero_of_isTargetNormalized {k n : ℕ}
    {a : CoefficientArray (k + 1) n} (ha : IsTargetNormalized a)
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n) :
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1}, a S (orderedTupleCons T j)) = 0 := by
  have h := ha 0 S T
  simpa only [orderedTupleInsertAt_zero] using h

/-- The `t = 1` case of Claim 6.4 for a normalized coefficient list: the source fibre outside
a set `I` containing the values of `R` is the negative of the fibre inside it. -/
theorem sum_outside_eq_neg_inside_of_isSourceNormalized {m n : ℕ}
    {a : CoefficientArray (m + 1) n} (ha : IsSourceNormalized a)
    (R : OrderedTuple m n) (T : OrderedTuple (m + 1) n) (I : Finset (Fin n))
    (hRI : Finset.univ.image R.1 ⊆ I) :
    (∑ i : {i : Fin n // i ∉ I},
      a (orderedTupleInsertAt (Fin.last m) R
        ⟨i.1, by
          intro hiR
          exact i.2 (hRI hiR)⟩) T) =
      -(∑ i : {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1},
        a (orderedTupleInsertAt (Fin.last m) R ⟨i.1, i.2.2⟩) T) :=
  sum_sourceNormalization_outside_eq_neg_inside a R T I hRI (ha (Fin.last m) R T)

/-! ## The layered decomposition -/

/-- **The layered decomposition** (the remark after Lemma 6.2): iterating Lemma 6.2, every `f`
of degree at most `d` is `f_0 + ⋯ + f_d`, where each `f_m` is represented by a normalized
degree-`m` coefficient list. -/
theorem exists_layered_normalized_representation {n : ℕ} :
    ∀ (d : ℕ) (f : Equiv.Perm (Fin n) → ℝ), f ∈ permDegreeLE n d →
      ∃ g : ℕ → (Equiv.Perm (Fin n) → ℝ),
        (∀ m : ℕ, ∃ a : CoefficientArray m n,
          IsNormalizedArray m a ∧ g m = coefficientRepresentation a) ∧
        f = ∑ m ∈ Finset.range (d + 1), g m := by
  intro d
  induction d with
  | zero =>
    intro f hf
    obtain ⟨a, ha⟩ := exists_coefficientRepresentation_of_mem_permDegreeLE_zero f hf
    refine ⟨fun m => if m = 0 then f else 0, ?_, by simp⟩
    intro m
    by_cases hm : m = 0
    · subst hm
      exact ⟨a, isNormalizedArray_zero a, by simpa using ha⟩
    · refine ⟨0, ?_, by simp [hm]⟩
      cases m with
      | zero => exact absurd rfl hm
      | succ j =>
        exact
          { source := by intro r S T; simp
            target := by intro r S T; simp
            coordinateSymmetric := by intro σ S T; rfl }
  | succ d ih =>
    intro f hf
    obtain ⟨a, h, hnorm, _, hh, hfa⟩ := normalized_rep_exists f hf
    obtain ⟨g, hg, hsum⟩ := ih h hh
    refine ⟨fun m => if m = d + 1 then coefficientRepresentation a else g m, ?_, ?_⟩
    · intro m
      by_cases hm : m = d + 1
      · subst hm
        exact ⟨a, hnorm, by simp⟩
      · obtain ⟨b, hb, hgb⟩ := hg m
        exact ⟨b, hb, by simp [hm, hgb]⟩
    · rw [Finset.sum_range_succ]
      have hrest : (∑ m ∈ Finset.range (d + 1),
          (if m = d + 1 then coefficientRepresentation a else g m)) =
          ∑ m ∈ Finset.range (d + 1), g m := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        have : m ≠ d + 1 := by
          have := Finset.mem_range.mp hm
          omega
        simp [this]
      rw [hrest, ← hsum]
      simp [hfa, add_comm]

end

end Slice.SymmetricGroup
