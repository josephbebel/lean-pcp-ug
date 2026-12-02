import Slice.YoungBasis.TopSet
import Boolean.Polynomial.Permute
import Slice.PermAction
import Slice.YoungBasis.TopSetBallot
import Slice.Harmonic.Polynomial.Dimension
import Slice.Lp.L2Inner
import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
import Slice.Harmonic.Polynomial.Uniqueness
open Finset

/-!
# Young orthogonal basis for harmonic polynomials

This file defines the Young orthogonal basis elements `χ_B` for harmonic multilinear polynomials
and proves their fundamental properties.

We follow Definitions 2.2, 2.3 and 3.2 of Filmus, *Orthogonal basis for functions over a slice of
the Boolean hypercube*. The same basis is recalled in Section 3 of Filmus, Kindler, Mossel, Wimmer,
*Invariance principle on the slice* (CCC 2016).

## Main definitions

- `chiAB A B`: The multilinear polynomial `∏_i (x_{a_i} - x_{b_i})` where A and B are paired
  by sorted order
- `belowSets B`: The set of all finsets A such that A < B componentwise
- `chiB B`: Young's orthogonal basis element `χ_B = ∑_{A < B} χ_{A,B}`

## Main results

- `chiAB_harmonic`: Each `χ_{A,B}` is harmonic
- `chiB_harmonic`: Each `χ_B` is harmonic
- `chiAB_hasPureDegree`: Each `χ_{A,B}` has pure degree |A|
- `chiB_hasPureDegree`: Each `χ_B` has pure degree d
- Coefficient computation lemmas for evaluating these basis functions

## References

- Filmus: "Orthogonal basis for functions over a slice of the Boolean hypercube",
  Definitions 2.2, 2.3, 3.2
- Filmus, Kindler, Mossel, Wimmer: "Invariance Principle on the Slice" (CCC 2016), Section 3
-/

namespace Slice
open Boolean

open BigOperators Real

variable {n r : ℕ}

/-! ### `toMultilinearPoly` linearity and slice restriction -/

/-- `toMultilinearPoly` is linear in the input function. -/
noncomputable def toMultilinearPolyLinearMap (n : ℕ) :
    ((Fin n → ℝ) → ℝ) →ₗ[ℝ] MultilinearPoly n where
  toFun := toMultilinearPoly (n := n)
  map_add' F G := by
    ext U
    simp [toMultilinearPoly, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    ext U
    -- Pull the scalar out of the Möbius inversion sum.
    simp [toMultilinearPoly, Finset.mul_sum, mul_left_comm]

lemma restrictSlice_toMultilinearPoly_harmonicExtension {n r : ℕ} (f : Slice n r → ℝ) :
    restrictSlice (n := n) (r := r) (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)) = f := by
  classical
  ext S
  have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
    (harmonicExtension_spec (n := n) (r := r) f).multilinear
  -- Evaluate the multilinear interpolation on the slice indicator vector.
  have hinterp :
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval (indicatorVec S.1) =
        harmonicExtension (n := n) (r := r) f (indicatorVec S.1) := by
    simpa using
      (toMultilinearPoly_eval_eq_of_multilinear (n := n) (F := harmonicExtension (n := n) (r := r) f)
        hf_multi (indicatorVec S.1))
  -- `harmonicExtension` agrees with `f` on the slice.
  have hagree :
      harmonicExtension (n := n) (r := r) f (indicatorVec S.1) = f S := by
    -- `indicatorVec S.1` is definitionally `fun i => if i ∈ S.1 then 1 else 0`.
    change harmonicExtension (n := n) (r := r) f (fun i => if i ∈ S.1 then 1 else 0) = f S
    exact harmonicExtension_agree_on_slice (n := n) (r := r) f S
  simp [restrictSlice, hinterp, hagree]

lemma MultilinearPoly.hasDegreeAtMost_mono {n : ℕ} {p : MultilinearPoly n} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hp : p.hasDegreeAtMost d₁) :
    p.hasDegreeAtMost d₂ := by
  intro S hS
  apply hp S
  exact lt_of_le_of_lt hd hS

lemma harmonicExtension_restrictSlice_eq_eval {n r : ℕ} (hrn : r ≤ n) (p : MultilinearPoly n)
    (hp_harm : MultilinearPoly.harmonicOp (n := n) p = 0)
    (hp_deg : MultilinearPoly.hasDegreeAtMost (n := n) p (min r (n - r))) :
    harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p) = p.eval := by
  classical
  have hext : IsHarmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p) p.eval := by
    refine
      { agree_on_slice := ?_
        multilinear := ?_
        harmonic := ?_
        degree_le := ?_ }
    · intro S
      rfl
    · intro i x t
      simpa using (MultilinearPoly.eval_update (p := p) (x := x) (i := i) (t := t))
    · intro x
      have h0' : (MultilinearPoly.harmonicOp (n := n) p).eval x = 0 := by
        have h0 := congrArg (fun q : MultilinearPoly n => q.eval x) hp_harm
        have hzero : (0 : MultilinearPoly n).eval x = 0 := by
          simp [MultilinearPoly.eval]
        simpa [hzero] using h0
      simpa [MultilinearPoly.harmonicOp_eval (p := p) (x := x)] using h0'
    · exact ⟨p, hp_deg, fun _ => rfl⟩
  exact harmonicExtension_unique (n := n) (r := r) hrn (restrictSlice (n := n) (r := r) p)
    (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p)) p.eval
    (harmonicExtension_spec (n := n) (r := r) (restrictSlice (n := n) (r := r) p)) hext

namespace YoungBasis
open Probability

open scoped BigOperators


/-! #### Definitions

Following Definition 2.3 of Filmus, *Orthogonal basis for functions over a slice of the Boolean
hypercube*:

- A top set is an increasing sequence `B = (b1 < ... < b_d)` such that there exists
  a disjoint sequence `A = (a1,...,a_d)` with `a_i < b_i` for all i (notation `A < B`).

The relation `A < B` (componentwise) means:
- `A` and `B` have the same cardinality
- `A` and `B` are disjoint
- When sorted in increasing order, `a_i < b_i` for all `i`
-/

/-- The pair formed by the `i`-th smallest elements of `A` and of `B`, or `none` when the
cardinalities differ or `i` is out of range. -/
def getPairedElements {n : ℕ} (A B : Finset (Fin n)) (i : ℕ) : Option (Fin n × Fin n) :=
  if h : i < A.card ∧ A.card = B.card then
    some ((A.sort (· ≤ ·)).get ⟨i, by simp [Finset.length_sort]; exact h.1⟩,
          (B.sort (· ≤ ·)).get ⟨i, by simp [Finset.length_sort]; omega⟩)
  else none

-- Top sets (`TopSet`) are defined in `Slice.YoungBasis.TopSet`.

/-! #### Young basis elements

`chiAB A B` is the multilinear polynomial `∏_{i} (x_{a_i} - x_{b_i})` where
`A = {a_1, ..., a_d}` and `B = {b_1, ..., b_d}` are sorted in increasing order.

The coefficient of `chiAB A B` at a set `S` is:
- If `S` can be written as `A_T ∪ B_{[d]\T}` for some `T ⊆ [d]` (i.e., S is the union
  of some elements from A and the complementary elements from B), then the coefficient
  is `(-1)^{d - |T|}` where `|T|` is the number of A-elements in S.
- Otherwise 0.

`chiB B` is `∑_{A : A < B} chiAB A B`, the Young orthogonal basis element.
-/

/-- Whether `S` contains exactly one of `a_i`, `b_i`, the `i`-th smallest elements of `A` and of
`B`. -/
def picksOneOfPair {n : ℕ} (A B S : Finset (Fin n)) (hcard : A.card = B.card) (i : Fin A.card) : Bool :=
  let a : Fin n := A.orderEmbOfFin rfl i
  let b : Fin n := B.orderEmbOfFin hcard.symm i
  decide (Xor (a ∈ S) (b ∈ S))

lemma picksOneOfPair_eq_true_iff {n : ℕ} (A B S : Finset (Fin n)) (hcard : A.card = B.card)
    (i : Fin A.card) :
    picksOneOfPair (n := n) A B S hcard i = true ↔
      Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
  simp [picksOneOfPair]

lemma picksOneOfPair_eq_false_iff {n : ℕ} (A B S : Finset (Fin n)) (hcard : A.card = B.card)
    (i : Fin A.card) :
    picksOneOfPair (n := n) A B S hcard i = false ↔
      ¬ Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
  simp [picksOneOfPair]

/-- The coefficient of the product `∏_i (x_{a_i} - x_{b_i})` at the set `S`: it is
`(-1)^(|B| - |S ∩ A|)` when `A` and `B` are disjoint of equal size, `S ⊆ A ∪ B` has `|A|`
elements and contains exactly one element of each pair `(a_i, b_i)`, and `0` otherwise. -/
noncomputable def chiAB_coeff {n : ℕ} (A B S : Finset (Fin n)) : ℝ :=
  if h : A.card = B.card then
    if Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = A.card ∧
       (∀ i : Fin A.card, picksOneOfPair A B S h i = true)
    then (-1 : ℝ) ^ (B.card - (S ∩ A).card)
    else 0
  else 0

/-- The polynomial `∏_i (x_{a_i} - x_{b_i})` where A and B are paired by sorted order.
    Defined through its coefficients. -/
noncomputable def chiAB {n : ℕ} (A B : Finset (Fin n)) : MultilinearPoly n :=
  ⟨fun S => chiAB_coeff A B S⟩

/-- Squared coefficients of `chiAB_coeff` are indicator-valued: they are `1` exactly when the
pairing predicate holds, and `0` otherwise. -/
lemma chiAB_coeff_sq {n : ℕ} (A B S : Finset (Fin n)) :
    (chiAB_coeff A B S) ^ 2 =
      if h : A.card = B.card then
        if Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
            (∀ i : Fin A.card, picksOneOfPair (n := n) A B S h i = true)
        then 1 else 0
      else 0 := by
  classical
  by_cases hcard : A.card = B.card
  · simp [chiAB_coeff, hcard]
    -- After rewriting by `hcard`, `simp` normalizes `S.card = A.card` to `S.card = B.card`.
    by_cases hcond :
        Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
          (∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true)
    · -- In the satisfying case the coefficient is a sign, so the square is `1`.
      have hsq :
          ((-1 : ℝ) ^ (B.card - (S ∩ A).card)) ^ 2 = (1 : ℝ) := by
        rcases neg_one_pow_eq_or ℝ (B.card - (S ∩ A).card) with h | h <;> simp [h]
      simp [hcond, hsq]
    · simp (config := { failIfUnchanged := false }) [hcond]
  · -- The `A.card ≠ B.card` branch.
    simp [chiAB_coeff, hcard]

@[simp] lemma chiAB_coeff_sq_eq_one_iff {n : ℕ} (A B S : Finset (Fin n)) :
    (chiAB_coeff A B S) ^ 2 = 1 ↔
      ∃ h : A.card = B.card,
        Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
          (∀ i : Fin A.card, picksOneOfPair (n := n) A B S h i = true) := by
  classical
  rw [chiAB_coeff_sq (n := n) (A := A) (B := B) (S := S)]
  by_cases hcard : A.card = B.card
  · simp [hcard]
  · simp [hcard]

/-! ### Counting / coefficient-sum for `chiAB` -/

section ChiABCount

variable {n : ℕ} [DecidableEq (Fin n)]

namespace ChiABCount

/-- The canonical “choose one element from each paired position” set. -/
noncomputable def selectSet (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (c : Fin A.card → Bool) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin A.card)).image (fun i =>
    if c i then A.orderEmbOfFin rfl i else B.orderEmbOfFin hcard.symm i)

@[simp] lemma mem_selectSet_iff {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (c : Fin A.card → Bool) (x : Fin n) :
    x ∈ selectSet (n := n) A B hcard c ↔
      ∃ i : Fin A.card, (if c i then A.orderEmbOfFin rfl i else B.orderEmbOfFin hcard.symm i) = x := by
  classical
  unfold selectSet
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    refine ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

omit [DecidableEq (Fin n)] in
lemma injective_selectFun {A B : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (c : Fin A.card → Bool) :
    Function.Injective (fun i : Fin A.card =>
      if c i then A.orderEmbOfFin rfl i else B.orderEmbOfFin hcard.symm i) := by
  classical
  intro i j hij
  by_cases hi : c i = true <;> by_cases hj : c j = true
  · -- both choose from `A`
    have : A.orderEmbOfFin rfl i = A.orderEmbOfFin rfl j := by simpa [hi, hj] using hij
    exact (A.orderEmbOfFin rfl).injective this
  · -- i chooses `A`, j chooses `B` (impossible by disjointness)
    have : A.orderEmbOfFin rfl i = B.orderEmbOfFin hcard.symm j := by simpa [hi, hj] using hij
    have ha : A.orderEmbOfFin rfl i ∈ A := by simp
    have hb : B.orderEmbOfFin hcard.symm j ∈ B := by simp
    have : A.orderEmbOfFin rfl i ∈ B := by simp [this]
    exact (False.elim <| (Finset.disjoint_left.mp hdisj) ha this)
  · -- i chooses `B`, j chooses `A` (impossible by disjointness)
    have : B.orderEmbOfFin hcard.symm i = A.orderEmbOfFin rfl j := by simpa [hi, hj] using hij
    have hb : B.orderEmbOfFin hcard.symm i ∈ B := by simp
    have ha : A.orderEmbOfFin rfl j ∈ A := by simp
    have : A.orderEmbOfFin rfl j ∈ B := by simpa [this] using hb
    exact (False.elim <| (Finset.disjoint_left.mp hdisj) ha this)
  · -- both choose from `B`
    have : B.orderEmbOfFin hcard.symm i = B.orderEmbOfFin hcard.symm j := by simpa [hi, hj] using hij
    exact (B.orderEmbOfFin hcard.symm).injective this

@[simp] lemma card_selectSet {A B : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (c : Fin A.card → Bool) :
    (selectSet (n := n) A B hcard c).card = A.card := by
  classical
  unfold selectSet
  simpa using
    (Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin A.card)))
      (f := fun i : Fin A.card =>
        if c i then A.orderEmbOfFin rfl i else B.orderEmbOfFin hcard.symm i)
      (injective_selectFun (n := n) (A := A) (B := B) hcard hdisj c))

lemma mem_selectSet_left_iff {A B : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (c : Fin A.card → Bool) (i : Fin A.card) :
    A.orderEmbOfFin rfl i ∈ selectSet (n := n) A B hcard c ↔ c i = true := by
  classical
  constructor
  · intro hmem
    by_contra hi
    have hi' : c i = false := by
      cases hci : c i <;> simp [hci] at hi ⊢
    rcases (mem_selectSet_iff (n := n) (A := A) (B := B) hcard c (A.orderEmbOfFin rfl i)).1 hmem with
      ⟨j, hj⟩
    by_cases hj' : c j = true
    · have : A.orderEmbOfFin rfl j = A.orderEmbOfFin rfl i := by simpa [hj'] using hj
      have : j = i := (A.orderEmbOfFin rfl).injective this
      subst this
      exact hi (by simpa using hj')
    · have : B.orderEmbOfFin hcard.symm j = A.orderEmbOfFin rfl i := by simpa [hj'] using hj
      have hb : B.orderEmbOfFin hcard.symm j ∈ B := by simp
      have ha : A.orderEmbOfFin rfl i ∈ A := by simp
      have : A.orderEmbOfFin rfl i ∈ B := by simpa [this] using hb
      exact (Finset.disjoint_left.mp hdisj) ha this
  · intro hi
    refine (mem_selectSet_iff (n := n) (A := A) (B := B) hcard c _).2 ?_
    refine ⟨i, ?_⟩
    simp [hi]

lemma mem_selectSet_right_iff {A B : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (c : Fin A.card → Bool) (i : Fin A.card) :
    B.orderEmbOfFin hcard.symm i ∈ selectSet (n := n) A B hcard c ↔ c i = false := by
  classical
  constructor
  · intro hmem
    by_contra hi
    have hi' : c i = true := by
      cases hci : c i <;> simp [hci] at hi ⊢
    rcases (mem_selectSet_iff (n := n) (A := A) (B := B) hcard c (B.orderEmbOfFin hcard.symm i)).1 hmem with
      ⟨j, hj⟩
    by_cases hj' : c j = true
    · have : A.orderEmbOfFin rfl j = B.orderEmbOfFin hcard.symm i := by simpa [hj'] using hj
      have ha : A.orderEmbOfFin rfl j ∈ A := by simp
      have hb : B.orderEmbOfFin hcard.symm i ∈ B := by simp
      have : A.orderEmbOfFin rfl j ∈ B := by simp [this]
      exact (Finset.disjoint_left.mp hdisj) ha this
    · have : B.orderEmbOfFin hcard.symm j = B.orderEmbOfFin hcard.symm i := by simpa [hj'] using hj
      have : j = i := (B.orderEmbOfFin hcard.symm).injective this
      subst this
      exact hi (by simpa using hj')
  · intro hi
    refine (mem_selectSet_iff (n := n) (A := A) (B := B) hcard c _).2 ?_
    refine ⟨i, ?_⟩
    simp [hi]

end ChiABCount

open ChiABCount

/-- The predicate defining the support of `chiAB_coeff` (in the equal-cardinality case). -/
def chiABCond {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card) (S : Finset (Fin n)) : Prop :=
  Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
    ∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true

lemma chiABCond_selectSet {n : ℕ} [DecidableEq (Fin n)]
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (c : Fin A.card → Bool) :
    chiABCond (n := n) A B hcard (ChiABCount.selectSet (n := n) A B hcard c) := by
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  refine ⟨hdisj, ?_, ?_, ?_⟩
  · intro x hx
    rcases (ChiABCount.mem_selectSet_iff (n := n) (A := A) (B := B) hcard c x).1 hx with ⟨i, rfl⟩
    by_cases hci : c i = true
    · refine Finset.mem_union.mpr (Or.inl ?_)
      simp [hci]
    · refine Finset.mem_union.mpr (Or.inr ?_)
      simp [hci]
  · have hcardSel :
        (ChiABCount.selectSet (n := n) A B hcard c).card = A.card :=
      ChiABCount.card_selectSet (n := n) (A := A) (B := B) hcard hdisj c
    simpa [hcard] using hcardSel
  · intro i
    have ha :
        A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c ↔ c i = true :=
      ChiABCount.mem_selectSet_left_iff (n := n) (A := A) (B := B) hcard hdisj c i
    have hb :
        B.orderEmbOfFin hcard.symm i ∈ ChiABCount.selectSet (n := n) A B hcard c ↔ c i = false :=
      ChiABCount.mem_selectSet_right_iff (n := n) (A := A) (B := B) hcard hdisj c i
    by_cases hci : c i = true
    · have hL : A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c := ha.2 hci
      have hR : ¬ B.orderEmbOfFin hcard.symm i ∈ ChiABCount.selectSet (n := n) A B hcard c := by
        intro hR
        have : c i = false := hb.1 hR
        simp only [hci, Bool.true_eq_false] at this
      have hx :
          Xor (A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c)
            (B.orderEmbOfFin hcard.symm i ∈ ChiABCount.selectSet (n := n) A B hcard c) := by
        exact Or.inl ⟨hL, hR⟩
      exact (picksOneOfPair_eq_true_iff (n := n) A B _ hcard i).2 hx
    · have hci' : c i = false := by
        cases h : c i <;> simp [h] at hci ⊢
      have hR : B.orderEmbOfFin hcard.symm i ∈ ChiABCount.selectSet (n := n) A B hcard c := hb.2 hci'
      have hL : ¬ A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c := by
        intro hL
        have : c i = true := ha.1 hL
        exact hci this
      have hx :
          Xor (A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c)
            (B.orderEmbOfFin hcard.symm i ∈ ChiABCount.selectSet (n := n) A B hcard c) := by
        exact Or.inr ⟨hR, hL⟩
      exact (picksOneOfPair_eq_true_iff (n := n) A B _ hcard i).2 hx

/-- For disjoint `A`, `B` of equal size, the sets satisfying `chiABCond A B` are in bijection with
the choice functions `Fin A.card → Bool`: `c` corresponds to `selectSet A B c`, which takes `a_i`
when `c i` is true and `b_i` otherwise. -/
noncomputable def chiABCondEquiv {n : ℕ} [DecidableEq (Fin n)]
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B) :
    (Fin A.card → Bool) ≃ {S : Finset (Fin n) // chiABCond (n := n) A B hcard S} where
  toFun c := ⟨ChiABCount.selectSet (n := n) A B hcard c, chiABCond_selectSet (n := n) A B hcard hdisj c⟩
  invFun S i := decide (A.orderEmbOfFin rfl i ∈ S.1)
  left_inv c := by
    classical
    have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
    subst hinst
    funext i
    have hmem :
        A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c ↔ c i = true :=
      ChiABCount.mem_selectSet_left_iff (n := n) (A := A) (B := B) hcard hdisj c i
    by_cases hci : c i = true
    · have hm : A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c :=
        hmem.2 hci
      have : decide (A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c) = true :=
        (decide_eq_true_iff).2 hm
      simpa [hci] using this
    · have hci' : c i = false := by
        cases h : c i <;> simp [h] at hci ⊢
      have hm : ¬ A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c := by
        intro hm
        exact hci (hmem.1 hm)
      have : decide (A.orderEmbOfFin rfl i ∈ ChiABCount.selectSet (n := n) A B hcard c) = false :=
        (decide_eq_false_iff_not).2 hm
      simpa [hci'] using this
  right_inv S := by
    classical
    have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
    subst hinst
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases (ChiABCount.mem_selectSet_iff (n := n) (A := A) (B := B) hcard (fun i =>
        decide (A.orderEmbOfFin rfl i ∈ S.1)) x).1 hx with ⟨i, hi⟩
      by_cases hA : A.orderEmbOfFin rfl i ∈ S.1
      · have hdec : decide (A.orderEmbOfFin rfl i ∈ S.1) = true := by
          simpa [decide_eq_true_eq] using hA
        have : x = A.orderEmbOfFin rfl i := by simpa [hdec] using hi.symm
        simpa [this] using hA
      · have hall := S.2.2.2.2
        have hpick : picksOneOfPair (n := n) A B S.1 hcard i = true := hall i
        have hxpick :
            Xor (A.orderEmbOfFin rfl i ∈ S.1) (B.orderEmbOfFin hcard.symm i ∈ S.1) :=
          (picksOneOfPair_eq_true_iff (n := n) A B S.1 hcard i).1 hpick
        have hB : B.orderEmbOfFin hcard.symm i ∈ S.1 := by
          rcases hxpick with ⟨hA', hB'⟩ | ⟨hB', hA'⟩
          · exact (False.elim (hA hA'))
          · exact hB'
        have hdec : decide (A.orderEmbOfFin rfl i ∈ S.1) = false := by
          simp [hA]
        have : x = B.orderEmbOfFin hcard.symm i := by simpa [hdec] using hi.symm
        simpa [this] using hB
    · have hsel :
          (ChiABCount.selectSet (n := n) A B hcard (fun i =>
            decide (A.orderEmbOfFin rfl i ∈ S.1))).card = A.card :=
        ChiABCount.card_selectSet (n := n) (A := A) (B := B) hcard hdisj (fun i =>
          decide (A.orderEmbOfFin rfl i ∈ S.1))
      have hS : S.1.card = A.card := by
        have : S.1.card = B.card := S.2.2.2.1
        simpa [hcard] using this
      -- both sides equal `A.card`
      simp [hS, hsel]

lemma card_chiABCond_subtype {n : ℕ} [DecidableEq (Fin n)]
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B)
    [DecidablePred (chiABCond (n := n) A B hcard)] :
    @Fintype.card {S : Finset (Fin n) // chiABCond (n := n) A B hcard S}
        (Subtype.fintype (chiABCond (n := n) A B hcard)) = 2 ^ A.card := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  -- Count by an explicit equivalence with `Fin A.card → Bool`.
  have :
      @Fintype.card {S : Finset (Fin n) // chiABCond (n := n) A B hcard S}
          (Subtype.fintype (chiABCond (n := n) A B hcard)) =
        Fintype.card (Fin A.card → Bool) :=
    (Fintype.card_congr (chiABCondEquiv (n := n) A B hcard hdisj)).symm
  have hbool : Fintype.card (Fin A.card → Bool) = 2 ^ A.card := by simp
  simpa [hbool] using this

/-- In the disjoint, equal-cardinality case, the weighted coefficient-square sum for `chiAB`
is exactly `2^d` times the degree-`d` weight. -/
lemma sum_weight_mul_chiAB_coeff_sq {n : ℕ} [DecidableEq (Fin n)]
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (w : ℕ → ℝ) :
    (∑ S : Finset (Fin n), w S.card * (chiAB_coeff (n := n) A B S) ^ 2) =
      (2 ^ A.card : ℝ) * w B.card := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  let Cond : Finset (Fin n) → Prop := chiABCond (n := n) A B hcard
  -- Rewrite the sum using `chiAB_coeff_sq` and filter to the support.
  have hterm :
      ∀ S : Finset (Fin n), w S.card * (chiAB_coeff (n := n) A B S) ^ 2 = if Cond S then w B.card else 0 := by
    intro S
    by_cases hS : Cond S
    · have hS' :
          Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
            (∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true) := by
          simpa [Cond, chiABCond] using hS
      have hcardS : S.card = B.card := hS'.2.2.1
      have hsq : (chiAB_coeff (n := n) A B S) ^ 2 = 1 := by
        simp [chiAB_coeff_sq, hcard, hS']
      simp [hS, hcardS, hsq]
    · have hS' :
          ¬ (Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
            (∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true)) := by
          simpa [Cond, chiABCond] using hS
      have hsq : (chiAB_coeff (n := n) A B S) ^ 2 = 0 := by
        simp [chiAB_coeff_sq, hcard, hS']
      simp [hS, hsq]
  change (Finset.univ.sum (fun S : Finset (Fin n) => w S.card * (chiAB_coeff (n := n) A B S) ^ 2)) = _
  have hrewrite :
      Finset.univ.sum (fun S : Finset (Fin n) => w S.card * (chiAB_coeff (n := n) A B S) ^ 2) =
        Finset.univ.sum (fun S : Finset (Fin n) => if Cond S then w B.card else 0) := by
    refine Finset.sum_congr rfl ?_
    intro S _
    simp [hterm S]
  rw [hrewrite]
  have hfilter :
      (Finset.univ.filter Cond).sum (fun _ : Finset (Fin n) => w B.card) =
        Finset.univ.sum (fun S : Finset (Fin n) => if Cond S then w B.card else 0) := by
    simpa using (Finset.sum_filter (s := (Finset.univ : Finset (Finset (Fin n)))) (p := Cond)
      (f := fun _ : Finset (Fin n) => w B.card))
  rw [← hfilter]
  have hsumConst :
      (Finset.univ.filter Cond).sum (fun _ : Finset (Fin n) => w B.card) =
        ((Finset.univ.filter Cond).card : ℝ) * w B.card := by
    simp [Finset.sum_const]
  rw [hsumConst]
  -- `#{S : Cond S} = 2 ^ A.card`
  have hcard_filter :
      (Finset.univ.filter Cond).card = 2 ^ A.card := by
    have hsub :
        Fintype.card {S : Finset (Fin n) // Cond S} = (Finset.univ.filter Cond).card := by
      simpa using (Fintype.card_subtype (p := Cond))
    have hcard' :
        Fintype.card {S : Finset (Fin n) // Cond S} = 2 ^ A.card :=
      by
        -- Align the `Fintype` instance on the subtype.
        simpa [Cond] using (card_chiABCond_subtype (n := n) A B hcard hdisj)
    exact hsub ▸ hcard'
  simp [hcard_filter, mul_comm]

end ChiABCount

/-! ### Slice L2 norm of `chiAB`

An explicit formula for the slice L² norm of the restricted basis element
`restrictSlice (chiAB A B)`, used to compare slice and cube L² norms of harmonic polynomials as in
Filmus, Kindler, Mossel, Wimmer, *Invariance principle on the slice*.

On indicator vectors, `chiAB A B` evaluates to the product `∏_i (x_{a_i} - x_{b_i})`, hence takes
values in `{0, ±1}` on the slice; its square is the indicator that the slice set picks exactly one
element from each paired position `(a_i,b_i)`. Counting these slice points yields the exact norm.
-/

section ChiABSliceNorm

variable {n r : ℕ} [DecidableEq (Fin n)]

open ChiABCount
open Classical

-- In this section we freely use classical decidability to talk about filtered finsets
-- (`Finset.filter`) and `if`-expressions on propositions.
--
-- This attribute is global: it registers the noncomputable instance `Classical.propDecidable` at
-- the default priority (1000) for every proposition in every module that transitively imports
-- `Slice.YoungBasis.Basic`. It outranks instances such as `LinearOrder.toDecidableLE`
-- (priority 900), which makes downstream definitions such as `Finset.sort` noncomputable;
-- `UniqueGames.KhotODonnell.Computable.Enum` neutralises it locally. Downstream modules rely
-- on the instance, so it cannot be made `local` without changing them.
attribute [instance] Classical.propDecidable

/-- Slice predicate: a set `S` picks exactly one element from each paired position `(a_i,b_i)`. -/
def chiABSliceCond (A B : Finset (Fin n)) (hcard : A.card = B.card) (S : Finset (Fin n)) : Prop :=
  ∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true

omit [DecidableEq (Fin n)] in
lemma chiABSliceCond_iff_xor {A B S : Finset (Fin n)} (hcard : A.card = B.card) :
    chiABSliceCond (n := n) A B hcard S ↔
      ∀ i : Fin A.card,
        Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
  classical
  constructor
  · intro h i
    exact (picksOneOfPair_eq_true_iff (n := n) A B S hcard i).1 (h i)
  · intro h i
    exact (picksOneOfPair_eq_true_iff (n := n) A B S hcard i).2 (h i)

lemma chiAB_coeff_eq_zero_of_not_chiABCond {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    (hnot : ¬ chiABCond (n := n) A B hcard S) :
    chiAB_coeff (n := n) A B S = 0 := by
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues with `A ∪ B`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  -- Reduce to a contradiction: if the inner condition holds, then `chiABCond` holds.
  have hnot_inner :
      ¬ (Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = A.card ∧
            ∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true) := by
    intro h
    refine hnot ?_
    refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
    simpa [hcard] using h.2.2.1
  unfold chiAB_coeff
  -- Reduce the outer `dite` without rewriting the inner condition (to keep `hinter` usable).
  rw [dite_eq_left hcard]
  by_cases hinter :
      Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = A.card ∧
        (∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true)
  · exact (hnot_inner hinter).elim
  · simp [hinter]

lemma sum_powerset_chiAB_coeff_eq_sum_filter_chiABCond (A B S : Finset (Fin n))
    (hcard : A.card = B.card) :
    (∑ U ∈ S.powerset, chiAB_coeff (n := n) A B U) =
      ∑ U ∈ S.powerset.filter (chiABCond (n := n) A B hcard), chiAB_coeff (n := n) A B U := by
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues with `A ∪ B`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  -- `sum_filter`, then `chiAB_coeff = 0` outside the `chiABCond` support
  have hfilter :=
    (Finset.sum_filter (s := S.powerset) (p := chiABCond (n := n) A B hcard)
        (f := fun U : Finset (Fin n) => chiAB_coeff (n := n) A B U)).symm
  have hrewrite :
      (∑ U ∈ S.powerset,
            (if chiABCond (n := n) A B hcard U then chiAB_coeff (n := n) A B U else 0)) =
        ∑ U ∈ S.powerset, chiAB_coeff (n := n) A B U := by
    refine Finset.sum_congr rfl ?_
    intro U hU
    by_cases hcond : chiABCond (n := n) A B hcard U
    · simp [hcond]
    · have hzero :
          chiAB_coeff (n := n) A B U = 0 :=
        chiAB_coeff_eq_zero_of_not_chiABCond (n := n) (A := A) (B := B) (S := U) hcard hcond
      simp [hcond, hzero]
  simpa [hrewrite] using hfilter

/-- `chiAB` evaluates to `0` on indicator vectors unless every paired position contributes exactly
one element; in the good case it evaluates to a sign, so the square is `1`. -/
lemma restrictSlice_chiAB_sq_eq_indicator (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (S : Slice n r) :
    (restrictSlice (n := n) (r := r) (chiAB (n := n) A B) S) ^ 2 =
      if chiABSliceCond (n := n) A B hcard S.1 then 1 else 0 := by
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues with `A ∪ B`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  -- Expand the restriction as a powerset sum of coefficients and restrict to the support.
  have heval :
      restrictSlice (n := n) (r := r) (chiAB (n := n) A B) S =
        ∑ U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard),
          chiAB_coeff (n := n) A B U := by
    have h₁ :
        restrictSlice (n := n) (r := r) (chiAB (n := n) A B) S =
          ∑ U ∈ S.1.powerset, chiAB_coeff (n := n) A B U := by
      simp [restrictSlice, chiAB, MultilinearPoly.eval_indicatorVec]
    have h₂ :
        (∑ U ∈ S.1.powerset, chiAB_coeff (n := n) A B U) =
          ∑ U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard),
            chiAB_coeff (n := n) A B U := by
      simpa using
        (sum_powerset_chiAB_coeff_eq_sum_filter_chiABCond (n := n) (A := A) (B := B) (S := S.1)
          hcard)
    simpa [h₂] using h₁
  rw [heval]
  -- Split on whether the slice set picks exactly one element from each pair.
  by_cases hgood : chiABSliceCond (n := n) A B hcard S.1
  · -- Good case: the support in the powerset is a singleton.
    have hxor :=
      (chiABSliceCond_iff_xor (n := n) (A := A) (B := B) (S := S.1) hcard).1 hgood
    let c : Fin A.card → Bool := fun i => decide (A.orderEmbOfFin rfl i ∈ S.1)
    let U0 : Finset (Fin n) := ChiABCount.selectSet (n := n) A B hcard c
    have hU0_cond : chiABCond (n := n) A B hcard U0 :=
      chiABCond_selectSet (n := n) (A := A) (B := B) hcard hdisj c
    have hU0_subS : U0 ⊆ S.1 := by
      intro x hx
      rcases (ChiABCount.mem_selectSet_iff (n := n) (A := A) (B := B) hcard c x).1 hx with ⟨i, rfl⟩
      by_cases hci : c i = true
      · -- chosen is in `A`
        have ha : A.orderEmbOfFin rfl i ∈ S.1 := by
          have : decide (A.orderEmbOfFin rfl i ∈ S.1) = true := by simpa [c] using hci
          simpa [decide_eq_true_eq] using this
        simp [hci, ha]
      · -- chosen is in `B`, hence in `S.1` by XOR
        have ha : A.orderEmbOfFin rfl i ∉ S.1 := by
          have : decide (A.orderEmbOfFin rfl i ∈ S.1) = false := by
            cases h : decide (A.orderEmbOfFin rfl i ∈ S.1) <;> simp [c, h] at hci ⊢
          simpa [decide_eq_false_iff_not] using this
        have hb : B.orderEmbOfFin hcard.symm i ∈ S.1 := by
          rcases hxor i with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
          · exact False.elim (ha ha')
          · exact hb'
        simp [hci, hb]
    have hD_single :
        S.1.powerset.filter (chiABCond (n := n) A B hcard) = {U0} := by
      ext U
      constructor
      · intro hU
        have hU_subS : U ⊆ S.1 := by
          have : U ∈ S.1.powerset := (Finset.mem_filter.mp hU).1
          exact Finset.mem_powerset.mp this
        have hU_cond : chiABCond (n := n) A B hcard U := (Finset.mem_filter.mp hU).2
        -- `U ⊆ U0`: split on `x ∈ A` or `x ∈ B`
        have hsub : U ⊆ U0 := by
          intro x hxU
          have hxS : x ∈ S.1 := hU_subS hxU
          have hxAB : x ∈ A ∪ B := hU_cond.2.1 hxU
          rcases Finset.mem_union.mp hxAB with hxA | hxB
          · -- x ∈ A: x = a_i and c i = true
            have hRangeA : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin n)) := by
              simp
            have hxRange : x ∈ Set.range (A.orderEmbOfFin rfl) := by simpa [hRangeA] using hxA
            rcases hxRange with ⟨i, rfl⟩
            have hci : c i = true := by
              have : decide (A.orderEmbOfFin rfl i ∈ S.1) = true := by
                simpa [decide_eq_true_eq] using hxS
              simpa [c] using this
            exact (ChiABCount.mem_selectSet_left_iff (n := n) (A := A) (B := B) hcard hdisj c i).2 hci
          · -- x ∈ B: x = b_i and c i = false
            have hRangeB : Set.range (B.orderEmbOfFin hcard.symm) = (B : Set (Fin n)) := by
              simp
            have hxRange : x ∈ Set.range (B.orderEmbOfFin hcard.symm) := by simpa [hRangeB] using hxB
            rcases hxRange with ⟨i, rfl⟩
            have ha_not : A.orderEmbOfFin rfl i ∉ S.1 := by
              have hx : Xor (A.orderEmbOfFin rfl i ∈ S.1) (B.orderEmbOfFin hcard.symm i ∈ S.1) := hxor i
              have hb' : B.orderEmbOfFin hcard.symm i ∈ S.1 := hxS
              rcases hx with ⟨ha', hbnot⟩ | ⟨hb'', hanot⟩
              · exact False.elim (hbnot hb')
              · exact hanot
            have hci : c i = false := by
              have : decide (A.orderEmbOfFin rfl i ∈ S.1) = false := by
                simpa [decide_eq_false_iff_not] using ha_not
              simpa [c] using this
            exact (ChiABCount.mem_selectSet_right_iff (n := n) (A := A) (B := B) hcard hdisj c i).2 hci
        have hcardU : U.card = B.card := hU_cond.2.2.1
        have hcardU0 : U0.card = A.card :=
          ChiABCount.card_selectSet (n := n) (A := A) (B := B) hcard hdisj c
        have hcardEq : U0.card ≤ U.card := by
          simp [hcardU, hcardU0, hcard]
        have hEq : U = U0 := Finset.eq_of_subset_of_card_le hsub hcardEq
        simp [hEq]
      · intro hU
        have hUeq : U = U0 := Finset.mem_singleton.mp hU
        subst hUeq
        refine Finset.mem_filter.mpr ?_
        constructor
        · exact Finset.mem_powerset.mpr hU0_subS
        · exact hU0_cond
    have hsq : (chiAB_coeff (n := n) A B U0) ^ 2 = 1 := by
      -- `U0` satisfies the coefficient-support predicate, so the square is 1.
      have hcond' :
          Disjoint A B ∧ U0 ⊆ A ∪ B ∧ U0.card = B.card ∧
              (∀ i : Fin A.card, picksOneOfPair (n := n) A B U0 hcard i = true) := by
        simpa [chiABCond] using hU0_cond
      simp [chiAB_coeff_sq, hcard, hcond']
    simp [hgood, hD_single, hsq]
  · -- Bad case: pick an index where the pair condition fails, and show the sum is 0.
    have hbad :
        ∃ i0 : Fin A.card, picksOneOfPair (n := n) A B S.1 hcard i0 = false := by
      simpa [chiABSliceCond] using hgood
    rcases hbad with ⟨i0, hi0⟩
    let a : Fin n := A.orderEmbOfFin rfl i0
    let b : Fin n := B.orderEmbOfFin hcard.symm i0
    have hx0 :
        ¬ Xor (a ∈ S.1) (b ∈ S.1) := by
      simpa [a, b] using
        (picksOneOfPair_eq_false_iff (n := n) A B S.1 hcard i0).1 hi0
    by_cases haS : a ∈ S.1
    · -- Then also `b ∈ S.1`; use an involution to cancel the sum.
      have hbS : b ∈ S.1 := by
        by_contra hbS
        exact hx0 (Or.inl ⟨haS, hbS⟩)
      have hab : a ≠ b := by
        intro hab
        have haA : a ∈ A := by simp [a]
        have hbB : b ∈ B := by simp [b]
        have : a ∈ B := by simpa [hab] using hbB
        exact (Finset.disjoint_left.mp hdisj) haA this
      let swapPair : Finset (Fin n) → Finset (Fin n) := fun U =>
        if a ∈ U then insert b (U.erase a) else insert a (U.erase b)
      have hswap_mem :
          ∀ U, U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard) →
            swapPair U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard) := by
        intro U hU
        have hU_subS : U ⊆ S.1 := by
          have : U ∈ S.1.powerset := (Finset.mem_filter.mp hU).1
          exact Finset.mem_powerset.mp this
        have hU_cond : chiABCond (n := n) A B hcard U := (Finset.mem_filter.mp hU).2
        have hpickU : picksOneOfPair (n := n) A B U hcard i0 = true := hU_cond.2.2.2 i0
        have hxorU : Xor (a ∈ U) (b ∈ U) := by
          simpa [a, b] using (picksOneOfPair_eq_true_iff (n := n) A B U hcard i0).1 hpickU
        -- subset of S.1
        have hswap_subS : swapPair U ⊆ S.1 := by
          intro x hx
          by_cases hxa : x = a
          · subst hxa; simpa [a] using haS
          by_cases hxb : x = b
          · subst hxb; simpa [b] using hbS
          have hxU : x ∈ U := by
            by_cases haU : a ∈ U
            · have hx' : x ∈ U.erase a := by
                have : x ∈ insert b (U.erase a) := by simpa [swapPair, haU] using hx
                rcases Finset.mem_insert.mp this with hx'' | hx''; · exact False.elim (hxb hx'')
                exact hx''
              exact (Finset.mem_erase.mp hx').2
            · have hx' : x ∈ U.erase b := by
                have : x ∈ insert a (U.erase b) := by simpa [swapPair, haU] using hx
                rcases Finset.mem_insert.mp this with hx'' | hx''; · exact False.elim (hxa hx'')
                exact hx''
              exact (Finset.mem_erase.mp hx').2
          exact hU_subS hxU
        -- chiABCond preserved
        have hswap_cond : chiABCond (n := n) A B hcard (swapPair U) := by
          refine ⟨hU_cond.1, ?_, ?_, ?_⟩
          · intro x hx
            -- stays in `A ∪ B`
            by_cases hxa : x = a
            · subst hxa
              exact Finset.mem_union.mpr (Or.inl (by simp [a]))
            by_cases hxb : x = b
            · subst hxb
              exact Finset.mem_union.mpr (Or.inr (by simp [b]))
            have hxU : x ∈ U := by
              by_cases haU : a ∈ U
              · have hx' : x ∈ U.erase a := by
                  have : x ∈ insert b (U.erase a) := by simpa [swapPair, haU] using hx
                  rcases Finset.mem_insert.mp this with hx'' | hx''; · exact False.elim (hxb hx'')
                  exact hx''
                exact (Finset.mem_erase.mp hx').2
              · have hx' : x ∈ U.erase b := by
                  have : x ∈ insert a (U.erase b) := by simpa [swapPair, haU] using hx
                  rcases Finset.mem_insert.mp this with hx'' | hx''; · exact False.elim (hxa hx'')
                  exact hx''
                exact (Finset.mem_erase.mp hx').2
            exact hU_cond.2.1 hxU
          · -- card preserved (swap removes one, inserts the other)
            rcases hxorU with ⟨haU, hbU⟩ | ⟨hbU, haU⟩
            · have hb_not : b ∉ U.erase a := by
                intro hb
                have : b ∈ U := (Finset.mem_erase.mp hb).2
                exact hbU this
              have hcard :
                  (swapPair U).card = U.card := by
                calc
                  (swapPair U).card = (insert b (U.erase a)).card := by simp [swapPair, haU]
                  _ = (U.erase a).card + 1 := Finset.card_insert_of_notMem hb_not
                  _ = U.card := Finset.card_erase_add_one haU
              simpa [hU_cond.2.2.1] using hcard
            · have haU' : a ∉ U := haU
              have ha_not : a ∉ U.erase b := by
                intro ha
                have : a ∈ U := (Finset.mem_erase.mp ha).2
                exact haU' this
              have hcard :
                  (swapPair U).card = U.card := by
                calc
                  (swapPair U).card = (insert a (U.erase b)).card := by simp [swapPair, haU']
                  _ = (U.erase b).card + 1 := Finset.card_insert_of_notMem ha_not
                  _ = U.card := Finset.card_erase_add_one hbU
              simpa [hU_cond.2.2.1] using hcard
          · intro j
            by_cases hj : j = i0
            · subst hj
              -- pair i0 swaps but still picks exactly one
              rcases hxorU with ⟨haU, hbU⟩ | ⟨hbU, haU⟩
              · have hb_in : b ∈ swapPair U := by simp [swapPair, haU]
                have hab : a ≠ b := by
                  intro hab
                  have haA : a ∈ A := by simp [a]
                  have hbB : b ∈ B := by simp [b]
                  have : a ∈ B := by simpa [hab] using hbB
                  exact (Finset.disjoint_left.mp hdisj) haA this
                have ha_not : a ∉ swapPair U := by
                  have hEq : swapPair U = insert b (U.erase a) := by simp [swapPair, haU]
                  intro haMem
                  have haMem' : a ∈ insert b (U.erase a) := by simpa [hEq] using haMem
                  rcases Finset.mem_insert.mp haMem' with hab' | haMem''
                  · exact hab hab'
                  · exact (Finset.notMem_erase a U) haMem''
                rw [picksOneOfPair_eq_true_iff]
                exact Or.inr ⟨hb_in, ha_not⟩
              · have haU' : a ∉ U := haU
                have ha_in : a ∈ swapPair U := by simp [swapPair, haU']
                have hab : a ≠ b := by
                  intro hab
                  have haA : a ∈ A := by simp [a]
                  have hbB : b ∈ B := by simp [b]
                  have : a ∈ B := by simpa [hab] using hbB
                  exact (Finset.disjoint_left.mp hdisj) haA this
                have hb_not : b ∉ swapPair U := by
                  have hEq : swapPair U = insert a (U.erase b) := by simp [swapPair, haU']
                  intro hbMem
                  have hbMem' : b ∈ insert a (U.erase b) := by simpa [hEq] using hbMem
                  rcases Finset.mem_insert.mp hbMem' with hba | hbMem''
                  · exact hab (Eq.symm hba)
                  · exact (Finset.notMem_erase b U) hbMem''
                rw [picksOneOfPair_eq_true_iff]
                exact Or.inl ⟨ha_in, hb_not⟩
            · -- other pairs unchanged
              have ha_ne : A.orderEmbOfFin rfl j ≠ a := by
                intro hEq
                have : j = i0 := (A.orderEmbOfFin rfl).injective (by simpa [a] using hEq)
                exact hj this
              have hb_ne : B.orderEmbOfFin hcard.symm j ≠ b := by
                intro hEq
                have : j = i0 := (B.orderEmbOfFin hcard.symm).injective (by simpa [b] using hEq)
                exact hj this
              have ha_ne_b : A.orderEmbOfFin rfl j ≠ b := by
                intro hEq
                have haA : A.orderEmbOfFin rfl j ∈ A := by simp
                have hbB : b ∈ B := by simp [b]
                have : b ∈ A := by simpa [hEq] using haA
                exact (Finset.disjoint_left.mp hdisj) this hbB
              have hb_ne_a : B.orderEmbOfFin hcard.symm j ≠ a := by
                intro hEq
                have hbB : B.orderEmbOfFin hcard.symm j ∈ B := by simp
                have haA : a ∈ A := by simp [a]
                have : a ∈ B := by simpa [hEq] using hbB
                exact (Finset.disjoint_left.mp hdisj) haA this
              have hmemA :
                  (A.orderEmbOfFin rfl j ∈ swapPair U) ↔ (A.orderEmbOfFin rfl j ∈ U) := by
                by_cases haU : a ∈ U <;> simp [swapPair, haU, ha_ne, ha_ne_b]
              have hmemB :
                  (B.orderEmbOfFin hcard.symm j ∈ swapPair U) ↔ (B.orderEmbOfFin hcard.symm j ∈ U) := by
                by_cases haU : a ∈ U <;> simp [swapPair, haU, hb_ne, hb_ne_a]
              have hpickj : picksOneOfPair (n := n) A B U hcard j = true := hU_cond.2.2.2 j
              have hxj :
                  Xor (A.orderEmbOfFin rfl j ∈ U) (B.orderEmbOfFin hcard.symm j ∈ U) :=
                (picksOneOfPair_eq_true_iff (n := n) A B U hcard j).1 hpickj
              have hxj' :
                  Xor (A.orderEmbOfFin rfl j ∈ swapPair U) (B.orderEmbOfFin hcard.symm j ∈ swapPair U) := by
                simpa [hmemA, hmemB] using hxj
              exact (picksOneOfPair_eq_true_iff (n := n) A B (swapPair U) hcard j).2 hxj'
        refine Finset.mem_filter.mpr ?_
        refine ⟨Finset.mem_powerset.mpr hswap_subS, hswap_cond⟩
      have hswap_invol :
          ∀ U, U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard) →
            swapPair (swapPair U) = U := by
        intro U hU
        have hU_cond : chiABCond (n := n) A B hcard U := (Finset.mem_filter.mp hU).2
        have hpickU : picksOneOfPair (n := n) A B U hcard i0 = true := hU_cond.2.2.2 i0
        have hxorU : Xor (a ∈ U) (b ∈ U) := by
          simpa [a, b] using (picksOneOfPair_eq_true_iff (n := n) A B U hcard i0).1 hpickU
        rcases hxorU with ⟨haU, hbU⟩ | ⟨hbU, haU⟩
        · simp [swapPair, haU, hbU, hab]
        · have haU' : a ∉ U := haU
          simp [swapPair, haU', hbU, hab]
      -- Coefficient cancellation (show `coeff(swapPair U) = - coeff(U)`).
      have hswap_coeff :
          ∀ U, U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard) →
            chiAB_coeff (n := n) A B (swapPair U) = - chiAB_coeff (n := n) A B U := by
        -- First prove the sign flip in the `a ∈ U` case, uniformly in `U`.
        have hswap_coeff_of_mem_a :
            ∀ U, U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard) → a ∈ U →
              chiAB_coeff (n := n) A B (swapPair U) = - chiAB_coeff (n := n) A B U := by
          intro U hU haU
          have hU_cond : chiABCond (n := n) A B hcard U := (Finset.mem_filter.mp hU).2
          have hswapU_cond : chiABCond (n := n) A B hcard (swapPair U) :=
            (Finset.mem_filter.mp (hswap_mem U hU)).2
          have hbU : b ∉ U := by
            have hpickU : picksOneOfPair (n := n) A B U hcard i0 = true := hU_cond.2.2.2 i0
            have hxorU : Xor (a ∈ U) (b ∈ U) := by
              simpa [a, b] using (picksOneOfPair_eq_true_iff (n := n) A B U hcard i0).1 hpickU
            rcases hxorU with ⟨_, hbU'⟩ | ⟨_, haU'⟩
            · exact hbU'
            · exact False.elim (haU' haU)
          have hbA : b ∉ A := (Finset.disjoint_right.mp hdisj) (by simp [b])
          have haA : a ∈ A := by simp [a]
          have ha_inter : a ∈ U ∩ A := Finset.mem_inter.mpr ⟨haU, haA⟩
          have hcard_inter :
              ((swapPair U) ∩ A).card = (U ∩ A).card - 1 := by
            have : swapPair U = insert b (U.erase a) := by simp [swapPair, haU]
            -- intersection with A ignores `b` (since `b ∉ A`) and erases `a`.
            simp [this, hbA, Finset.erase_inter, Finset.card_erase_of_mem ha_inter]
          have hcoeffU :
              chiAB_coeff (n := n) A B U =
                (-1 : ℝ) ^ (B.card - (U ∩ A).card) := by
            have hcond' :
                Disjoint A B ∧ U ⊆ A ∪ B ∧ U.card = A.card ∧
                    (∀ i : Fin A.card, picksOneOfPair (n := n) A B U hcard i = true) := by
              refine ⟨hU_cond.1, hU_cond.2.1, ?_, hU_cond.2.2.2⟩
              simpa [hcard] using hU_cond.2.2.1
            simp [chiAB_coeff, hcard, hcond']
          have hcoeffSwap :
              chiAB_coeff (n := n) A B (swapPair U) =
                (-1 : ℝ) ^ (B.card - ((swapPair U) ∩ A).card) := by
            have hcond' :
                Disjoint A B ∧ swapPair U ⊆ A ∪ B ∧ (swapPair U).card = A.card ∧
                    (∀ i : Fin A.card, picksOneOfPair (n := n) A B (swapPair U) hcard i = true) := by
              refine ⟨hswapU_cond.1, hswapU_cond.2.1, ?_, hswapU_cond.2.2.2⟩
              simpa [hcard] using hswapU_cond.2.2.1
            simp [chiAB_coeff, hcard, hcond']
          rw [hcoeffSwap, hcoeffU, hcard_inter]
          -- the exponents differ by 1; `a ∈ U ∩ A`, so the card is positive
          have hnpos : 0 < (U ∩ A).card := Finset.card_pos.mpr ⟨a, ha_inter⟩
          have h1le : 1 ≤ (U ∩ A).card := by
            simpa using (Nat.succ_le_iff.mpr hnpos)
          have hsubset : U ∩ A ⊆ U := by
            intro x hx
            exact (Finset.mem_inter.mp hx).1
          have hnle : (U ∩ A).card ≤ B.card := by
            have hle : (U ∩ A).card ≤ U.card := Finset.card_le_card hsubset
            simpa [hU_cond.2.2.1] using hle
          have hnat :
              B.card - ((U ∩ A).card - 1) = (B.card - (U ∩ A).card) + 1 := by
            have hle : (U ∩ A).card - 1 ≤ B.card := le_trans (Nat.sub_le _ _) hnle
            apply (Nat.sub_eq_iff_eq_add hle).2
            symm
            -- `B - (n - 1) = (B - n) + 1` when `n ≤ B` and `n > 0`.
            calc
              (B.card - (U ∩ A).card + 1) + ((U ∩ A).card - 1)
                  = (B.card - (U ∩ A).card) + (1 + ((U ∩ A).card - 1)) := by
                      simp [Nat.add_assoc]
              _ = (B.card - (U ∩ A).card) + (U ∩ A).card := by
                      have hOne : 1 + ((U ∩ A).card - 1) = (U ∩ A).card := by
                        have : (U ∩ A).card - 1 + 1 = (U ∩ A).card := Nat.sub_add_cancel h1le
                        simpa [Nat.add_comm] using this
                      simp [hOne]
              _ = B.card := Nat.sub_add_cancel hnle
          simp [hnat, pow_succ]
        intro U hU
        by_cases haU : a ∈ U
        · exact hswap_coeff_of_mem_a U hU haU
        · have hU' : swapPair U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard) :=
            hswap_mem U hU
          have haSwap : a ∈ swapPair U := by simp [swapPair, haU]
          have hflip :
              chiAB_coeff (n := n) A B (swapPair (swapPair U)) =
                - chiAB_coeff (n := n) A B (swapPair U) :=
            hswap_coeff_of_mem_a (swapPair U) hU' haSwap
          have hinv := hswap_invol U hU
          have : chiAB_coeff (n := n) A B U = - chiAB_coeff (n := n) A B (swapPair U) := by
            simp [hinv] at hflip
            exact hflip
          have hneg := congrArg (fun x : ℝ => -x) this
          simp at hneg
          exact hneg.symm
      have hsum0 :
          (∑ U ∈ S.1.powerset.filter (chiABCond (n := n) A B hcard),
              chiAB_coeff (n := n) A B U) = 0 := by
        classical
        refine
          Finset.sum_involution (s := S.1.powerset.filter (chiABCond (n := n) A B hcard))
            (f := fun U => chiAB_coeff (n := n) A B U) (g := fun U _ => swapPair U) ?_ ?_ ?_ ?_
        · intro U hU
          have hcoeff := hswap_coeff U hU
          simp [hcoeff]
        · intro U hU hne0
          -- `swapPair` changes membership of `a`, so it has no fixed points.
          by_cases haU : a ∈ U
          · have haNot : a ∉ swapPair U := by simp [swapPair, haU, hab]
            intro hEq
            have haIn : a ∈ swapPair U := by simpa [hEq] using haU
            exact haNot haIn
          · have haSwap : a ∈ swapPair U := by simp [swapPair, haU]
            intro hEq
            have : a ∈ U := by simpa [hEq] using haSwap
            exact haU this
        · intro U hU
          exact hswap_mem U hU
        · intro U hU
          exact hswap_invol U hU
      simp [hgood, hsum0]
    · -- Both-out case: the filtered powerset is empty, hence the sum is 0.
      have hbS : b ∉ S.1 := by
        by_contra hbS
        exact hx0 (Or.inr ⟨hbS, haS⟩)
      have hempty :
          S.1.powerset.filter (chiABCond (n := n) A B hcard) = ∅ := by
        ext U
        constructor
        · intro hU
          have hU_subS : U ⊆ S.1 := by
            have : U ∈ S.1.powerset := (Finset.mem_filter.mp hU).1
            exact Finset.mem_powerset.mp this
          have hU_cond : chiABCond (n := n) A B hcard U := (Finset.mem_filter.mp hU).2
          have hpickU : picksOneOfPair (n := n) A B U hcard i0 = true := hU_cond.2.2.2 i0
          have hxorU : Xor (a ∈ U) (b ∈ U) := by
            simpa [a, b] using (picksOneOfPair_eq_true_iff (n := n) A B U hcard i0).1 hpickU
          rcases hxorU with ⟨haU, hbU⟩ | ⟨hbU, haU⟩
          · exact haS (hU_subS haU) |> False.elim
          · exact hbS (hU_subS hbU) |> False.elim
        · intro hU
          simp only [Finset.notMem_empty] at hU
      simp [hgood, hempty]

/-- Under `chiABSliceCond`, the slice set's intersection with `A ∪ B` is exactly the canonical
`selectSet` determined by which `A`-elements are present. -/
lemma inter_union_eq_selectSet_of_chiABSliceCond (A B S : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (hS : chiABSliceCond (n := n) A B hcard S) :
    let c : Fin A.card → Bool := fun i => decide (A.orderEmbOfFin rfl i ∈ S)
    S ∩ (A ∪ B) = ChiABCount.selectSet (n := n) A B hcard c := by
  classical
  intro c
  have hxor :
      ∀ i : Fin A.card,
        Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) :=
    (chiABSliceCond_iff_xor (n := n) (A := A) (B := B) (S := S) hcard).1 hS
  ext x
  constructor
  · intro hx
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxAB : x ∈ A ∪ B := (Finset.mem_inter.mp hx).2
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · -- `x ∈ A`: write `x = a_i` and use `c i = true`.
      have hRangeA : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin n)) := by
        simp only [Finset.range_orderEmbOfFin]
      have hxRange : x ∈ Set.range (A.orderEmbOfFin rfl) := by simpa [hRangeA] using hxA
      rcases hxRange with ⟨i, rfl⟩
      have hci : c i = true := by
        have : decide (A.orderEmbOfFin rfl i ∈ S) = true := decide_eq_true hxS
        simp [c, this]
      exact (ChiABCount.mem_selectSet_left_iff (n := n) (A := A) (B := B) hcard hdisj c i).2 hci
    · -- `x ∈ B`: write `x = b_i` and use `c i = false`.
      have hRangeB : Set.range (B.orderEmbOfFin hcard.symm) = (B : Set (Fin n)) := by
        simp only [Finset.range_orderEmbOfFin]
      have hxRange : x ∈ Set.range (B.orderEmbOfFin hcard.symm) := by simpa [hRangeB] using hxB
      rcases hxRange with ⟨i, rfl⟩
      have ha_not : A.orderEmbOfFin rfl i ∉ S := by
        rcases hxor i with ⟨ha, hbnot⟩ | ⟨hb, hanot⟩
        · exact False.elim (hbnot hxS)
        · exact hanot
      have hci : c i = false := by
        have : decide (A.orderEmbOfFin rfl i ∈ S) = false := decide_eq_false ha_not
        simp [c, this]
      exact (ChiABCount.mem_selectSet_right_iff (n := n) (A := A) (B := B) hcard hdisj c i).2 hci
  · intro hxSel
    rcases (ChiABCount.mem_selectSet_iff (n := n) (A := A) (B := B) hcard c x).1 hxSel with ⟨i, rfl⟩
    by_cases hci : c i = true
    · -- picked `a_i`
      have haS : A.orderEmbOfFin rfl i ∈ S := by
        have : decide (A.orderEmbOfFin rfl i ∈ S) = true := by
          simp [c, hci]
        simpa [decide_eq_true_eq] using this
      refine Finset.mem_inter.mpr ?_
      refine ⟨?_, ?_⟩
      · simpa [hci] using haS
      · simp [hci]
    · -- picked `b_i`
      have ha_not : A.orderEmbOfFin rfl i ∉ S := by
        have : decide (A.orderEmbOfFin rfl i ∈ S) = false := by
          cases h : decide (A.orderEmbOfFin rfl i ∈ S) <;> simp [c, h] at hci ⊢
        simpa [decide_eq_false_iff_not] using this
      have hbS : B.orderEmbOfFin hcard.symm i ∈ S := by
        rcases hxor i with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
        · exact False.elim (ha_not ha')
        · exact hb'
      refine Finset.mem_inter.mpr ?_
      refine ⟨?_, ?_⟩
      · simpa [hci] using hbS
      · simp [hci]

/-- For a slice set satisfying `chiABSliceCond`, exactly `A.card` elements lie in `A ∪ B`. -/
lemma card_inter_union_of_chiABSliceCond (A B S : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (hS : chiABSliceCond (n := n) A B hcard S) :
    (S ∩ (A ∪ B)).card = A.card := by
  classical
  let c : Fin A.card → Bool := fun i => decide (A.orderEmbOfFin rfl i ∈ S)
  have hEq :
      S ∩ (A ∪ B) = ChiABCount.selectSet (n := n) A B hcard c := by
    simpa [c] using
      (inter_union_eq_selectSet_of_chiABSliceCond (n := n) (A := A) (B := B) (S := S) hcard hdisj hS)
  have hcardSel :
      (ChiABCount.selectSet (n := n) A B hcard c).card = A.card :=
    ChiABCount.card_selectSet (n := n) (A := A) (B := B) hcard hdisj c
  simpa [hEq] using hcardSel

/-- For a slice `S` satisfying `chiABSliceCond`, removing `A ∪ B` leaves exactly `r - A.card`
elements. -/
lemma card_sdiff_union_of_chiABSliceCond (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (S : Slice n r) (hS : chiABSliceCond (n := n) A B hcard S.1) :
    (S.1 \ (A ∪ B)).card = r - A.card := by
  classical
  have hcardInt : ((S.1 ∩ (A ∪ B)).card) = A.card :=
    card_inter_union_of_chiABSliceCond (n := n) (A := A) (B := B) (S := S.1) hcard hdisj hS
  have hcardS : S.1.card = r := by simp only [Slice.card_coe]
  calc
    (S.1 \ (A ∪ B)).card
        = S.1.card - ((A ∪ B) ∩ S.1).card := by
            simpa using (Finset.card_sdiff (s := A ∪ B) (t := S.1))
    _ = r - A.card := by
          simp [hcardS, hcardInt, Finset.inter_comm]

/-- Count slice points satisfying `chiABSliceCond`: choose one element from each of the `A.card`
pairs, then choose the remaining `r - A.card` elements from the complement. -/
lemma card_filter_chiABSliceCond (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (hr : A.card ≤ r) :
    ((Finset.univ : Finset (Slice n r)).filter (fun S => chiABSliceCond (n := n) A B hcard S.1)).card =
      (2 ^ A.card) * Nat.choose (n - 2 * A.card) (r - A.card) := by
  classical
  -- Normalize the `DecidableEq` instance to match the `selectSet` lemmas.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  let D : Finset (Fin n) := A ∪ B
  let C : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ D
  have hcardD : D.card = 2 * A.card := by
    calc
      D.card = A.card + B.card := by
                simpa [D] using (Finset.card_union_of_disjoint hdisj)
      _ = A.card + A.card := by simp [hcard]
      _ = 2 * A.card := by simp [Nat.two_mul]
  have hcardC : C.card = n - 2 * A.card := by
    have : C.card + D.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_sdiff_add_card_eq_card (s := D) (t := (Finset.univ : Finset (Fin n)))
        (Finset.subset_univ D)
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
    have : C.card = n - D.card := by
      omega
    simpa [hcardD, C, D] using this

  let Source :=
    ((Finset.univ : Finset (Slice n r)).filter (fun S => chiABSliceCond (n := n) A B hcard S.1))
  let Target :
      Finset ((Fin A.card → Bool) × Finset (Fin n)) :=
    (Finset.univ : Finset (Fin A.card → Bool)) ×ˢ (C.powersetCard (r - A.card))

  -- bijection `S ↦ (c, S \ D)`
  have hcard_bij : Source.card = Target.card := by
    classical
    apply Finset.card_bij (i := fun S _ => (fun i => decide (A.orderEmbOfFin rfl i ∈ S.1), S.1 \ D))
    · intro S hS
      -- the map lands in the target
      have hS' : chiABSliceCond (n := n) A B hcard S.1 := by
        simpa [Source] using (Finset.mem_filter.mp hS).2
      have hsub : S.1 \ D ⊆ C := by
        intro x hx
        have hx' : x ∈ S.1 ∧ x ∉ D := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx'.2⟩
      have hcardT : (S.1 \ D).card = r - A.card :=
        card_sdiff_union_of_chiABSliceCond (n := n) (A := A) (B := B) hcard hdisj S hS'
      refine Finset.mem_product.mpr ?_
      refine ⟨Finset.mem_univ _, ?_⟩
      refine Finset.mem_powersetCard.mpr ?_
      refine ⟨hsub, ?_⟩
      simp [hcardT]
    · -- injective
      intro S₁ hS₁ S₂ hS₂ hEq
      apply Subtype.ext
      -- both sides decompose as `S \ D ∪ S ∩ D = S`
      have hS₁' : chiABSliceCond (n := n) A B hcard S₁.1 := by
        simpa [Source] using (Finset.mem_filter.mp hS₁).2
      have hS₂' : chiABSliceCond (n := n) A B hcard S₂.1 := by
        simpa [Source] using (Finset.mem_filter.mp hS₂).2
      have hDecomp (S : Slice n r) :
          S.1 = (S.1 \ D) ∪ (S.1 ∩ D) := by
        simpa [Finset.union_comm, Finset.inter_comm, D] using (Finset.sdiff_union_inter S.1 D).symm
      -- Identify the `S ∩ D` part with `selectSet` computed from `c`.
      have hInterEq (S : Slice n r) (hS : chiABSliceCond (n := n) A B hcard S.1) :
          S.1 ∩ D =
            ChiABCount.selectSet (n := n) A B hcard (fun i => decide (A.orderEmbOfFin rfl i ∈ S.1)) := by
        simpa [D] using
          (inter_union_eq_selectSet_of_chiABSliceCond (n := n) (A := A) (B := B) (S := S.1) hcard hdisj hS)
      have hc : (fun i => decide (A.orderEmbOfFin rfl i ∈ S₁.1)) =
          (fun i => decide (A.orderEmbOfFin rfl i ∈ S₂.1)) := by
        simpa using congrArg Prod.fst hEq
      have hsdiff : S₁.1 \ D = S₂.1 \ D := by
        simpa using congrArg Prod.snd hEq
      calc
        S₁.1 = (S₁.1 \ D) ∪ (S₁.1 ∩ D) := hDecomp S₁
        _ = (S₂.1 \ D) ∪ (S₂.1 ∩ D) := by
              simp [hsdiff, hInterEq S₁ hS₁', hInterEq S₂ hS₂', hc]
        _ = S₂.1 := (hDecomp S₂).symm
    · -- surjective
      intro y hy
      rcases Finset.mem_product.mp hy with ⟨hc, hT⟩
      have hc' : y.1 ∈ (Finset.univ : Finset (Fin A.card → Bool)) := hc
      have hT' : y.2 ∈ C.powersetCard (r - A.card) := hT
      -- Build the slice set `U0 ∪ T`.
      let U0 : Finset (Fin n) := ChiABCount.selectSet (n := n) A B hcard y.1
      have hU0_card : U0.card = A.card :=
        ChiABCount.card_selectSet (n := n) (A := A) (B := B) hcard hdisj y.1
      have hTsub : y.2 ⊆ C := (Finset.mem_powersetCard.mp hT').1
      have hTcard : y.2.card = r - A.card := (Finset.mem_powersetCard.mp hT').2
      have hdisjU0T : Disjoint U0 y.2 := by
        refine Finset.disjoint_left.mpr ?_
        intro x hxU0 hxT
        have hxD : x ∈ D := by
          -- `U0 ⊆ A ∪ B`.
          have hU0_sub : U0 ⊆ D := by
            simpa [U0, D] using
              (chiABCond_selectSet (n := n) (A := A) (B := B) hcard hdisj y.1).2.1
          exact hU0_sub hxU0
        have hxC : x ∈ C := hTsub hxT
        have : x ∉ D := (Finset.mem_sdiff.mp hxC).2
        exact this hxD
      have hcard_union : (U0 ∪ y.2).card = r := by
        rw [Finset.card_union_of_disjoint hdisjU0T, hU0_card, hTcard]
        omega
      let S : Slice n r := ⟨U0 ∪ y.2, hcard_union⟩
      refine ⟨S, ?_⟩
      have hS_mem : S ∈ Source := by
        refine Finset.mem_filter.mpr ?_
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i
        -- `U0` satisfies the condition, and `y.2` avoids `A ∪ B`, so it doesn't affect it.
        have hU0_cond : chiABSliceCond (n := n) A B hcard U0 := by
          intro j
          exact (chiABCond_selectSet (n := n) (A := A) (B := B) hcard hdisj y.1).2.2.2 j
        have hxD_a : A.orderEmbOfFin rfl i ∈ D := by simp [D]
        have hxD_b : B.orderEmbOfFin hcard.symm i ∈ D := by simp [D]
        have haT : A.orderEmbOfFin rfl i ∉ y.2 := by
          intro haT
          have : A.orderEmbOfFin rfl i ∈ C := hTsub haT
          exact (Finset.mem_sdiff.mp this).2 hxD_a
        have hbT : B.orderEmbOfFin hcard.symm i ∉ y.2 := by
          intro hbT
          have : B.orderEmbOfFin hcard.symm i ∈ C := hTsub hbT
          exact (Finset.mem_sdiff.mp this).2 hxD_b
        have haU : A.orderEmbOfFin rfl i ∈ U0 ∪ y.2 ↔ A.orderEmbOfFin rfl i ∈ U0 := by
          simp [haT]
        have hbU : B.orderEmbOfFin hcard.symm i ∈ U0 ∪ y.2 ↔ B.orderEmbOfFin hcard.symm i ∈ U0 := by
          simp [hbT]
        have hx : Xor (A.orderEmbOfFin rfl i ∈ U0) (B.orderEmbOfFin hcard.symm i ∈ U0) :=
          (chiABSliceCond_iff_xor (n := n) (A := A) (B := B) (S := U0) hcard).1 hU0_cond i
        have hx' :
            Xor (A.orderEmbOfFin rfl i ∈ U0 ∪ y.2) (B.orderEmbOfFin hcard.symm i ∈ U0 ∪ y.2) := by
          simpa [haU, hbU] using hx
        exact (picksOneOfPair_eq_true_iff (n := n) A B (U0 ∪ y.2) hcard i).2 hx'
      -- the map sends `S` to `y`
      refine ⟨hS_mem, ?_⟩
      have hfst : (fun i => decide (A.orderEmbOfFin rfl i ∈ S.1)) = y.1 := by
        funext i
        have haT : A.orderEmbOfFin rfl i ∉ y.2 := by
          intro haT
          have : A.orderEmbOfFin rfl i ∈ C := hTsub haT
          have : A.orderEmbOfFin rfl i ∉ D := (Finset.mem_sdiff.mp this).2
          exact this (by simp [D])
        have haU0 :
            A.orderEmbOfFin rfl i ∈ U0 ↔ y.1 i = true :=
          ChiABCount.mem_selectSet_left_iff (n := n) (A := A) (B := B) hcard hdisj y.1 i
        have haS_iff : A.orderEmbOfFin rfl i ∈ S.1 ↔ y.1 i = true := by
          have : A.orderEmbOfFin rfl i ∈ S.1 ↔ A.orderEmbOfFin rfl i ∈ U0 := by
            simp [S, U0, haT]
          exact this.trans haU0
        by_cases hyi : y.1 i = true
        · have haS : A.orderEmbOfFin rfl i ∈ S.1 := (haS_iff).2 hyi
          have : decide (A.orderEmbOfFin rfl i ∈ S.1) = true := decide_eq_true haS
          simpa [hyi] using this
        · have hyi' : y.1 i = false := by
            cases h : y.1 i <;> simp [h] at hyi ⊢
          have haSnot : A.orderEmbOfFin rfl i ∉ S.1 := by
            intro haS
            have : y.1 i = true := (haS_iff).1 haS
            exact hyi this
          have : decide (A.orderEmbOfFin rfl i ∈ S.1) = false := decide_eq_false haSnot
          simpa [hyi'] using this
      have hsnd : S.1 \ D = y.2 := by
        ext x
        constructor
        · intro hx
          have hxS : x ∈ S.1 := (Finset.mem_sdiff.mp hx).1
          have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
          have hxU : x ∈ U0 ∪ y.2 := by simpa [S] using hxS
          rcases Finset.mem_union.mp hxU with hxU0 | hxT
          · have hU0_sub : U0 ⊆ D := by
              simpa [U0, D] using
                (chiABCond_selectSet (n := n) (A := A) (B := B) hcard hdisj y.1).2.1
            exact False.elim (hxD (hU0_sub hxU0))
          · exact hxT
        · intro hxT
          have hxC : x ∈ C := hTsub hxT
          have hxD : x ∉ D := (Finset.mem_sdiff.mp hxC).2
          refine Finset.mem_sdiff.mpr ?_
          refine ⟨?_, hxD⟩
          simp [S, hxT]
      exact Prod.ext hfst hsnd

  -- Compute the target cardinality.
  have hTarget :
      Target.card = (2 ^ A.card) * Nat.choose (n - 2 * A.card) (r - A.card) := by
    have h1 :
        Target.card =
          (Finset.univ : Finset (Fin A.card → Bool)).card * (C.powersetCard (r - A.card)).card :=
      Finset.card_product _ _
    have hfun : (Finset.univ : Finset (Fin A.card → Bool)).card = 2 ^ A.card := by
      simp
    have hpw : (C.powersetCard (r - A.card)).card = Nat.choose C.card (r - A.card) := by
      simp
    simp [h1, hfun, hpw, hcardC]

  simpa [Source, Target] using hcard_bij.trans hTarget

/-- Exact slice `L²` value for `restrictSlice (chiAB A B)` as a counting probability. -/
lemma avg_restrictSlice_chiAB_sq (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (hr : A.card ≤ r) :
    avg (fun S : Slice n r => (restrictSlice (n := n) (r := r) (chiAB (n := n) A B) S) ^ 2) =
      ((2 ^ A.card : ℝ) * (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ)) / (Nat.choose n r : ℝ) := by
  classical
  -- Normalize the `DecidableEq` instance to match the `selectSet`/`orderEmbOfFin` infrastructure.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  -- Rewrite the square as an indicator and sum it.
  simp [Probability.avg]
  have hsum :
      (Finset.univ.sum fun S : Slice n r =>
          (restrictSlice (n := n) (r := r) (chiAB (n := n) A B) S) ^ 2) =
        Finset.univ.sum fun S : Slice n r =>
          (if chiABSliceCond (n := n) A B hcard S.1 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro S _
    simpa using (restrictSlice_chiAB_sq_eq_indicator (n := n) (r := r) (A := A) (B := B) hcard hdisj S)
  rw [hsum]
  have hboole :
      (Finset.univ.sum fun S : Slice n r =>
          (if chiABSliceCond (n := n) A B hcard S.1 then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun S : Slice n r => chiABSliceCond (n := n) A B hcard S.1).card : ℝ) := by
    simp
  rw [hboole]
  have hcard' :=
    card_filter_chiABSliceCond (n := n) (r := r) (A := A) (B := B) hcard hdisj hr
  simp only [Slice, hcard', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end ChiABSliceNorm

/-- The set of all finsets A such that A < B componentwise. -/
noncomputable def belowSets {n : ℕ} (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun A => ComponentwiseLT A B)

/-- Young's orthogonal basis element: `χ_B = ∑_{A < B} χ_{A,B}`. -/
noncomputable def chiB {n d : ℕ} (B : TopSet n d) : MultilinearPoly n :=
  ∑ A ∈ belowSets B.val, chiAB A B.val

/-! #### Vanishing and harmonicity of `chiAB`

These facts about Young basis elements support the Dunkl uniqueness lemma.
-/

/-- If `i ∉ A ∪ B`, the coefficient of `chiAB A B` at `insert i T` is zero. -/
lemma chiAB_coeff_insert_eq_zero_of_not_mem {n : ℕ} (A B T : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ A ∪ B) : chiAB_coeff A B (insert i T) = 0 := by
  unfold chiAB_coeff
  split_ifs with h h2
  · -- A.card = B.card and conditions hold
    exfalso
    obtain ⟨_, hS, _, _⟩ := h2
    have : i ∈ A ∪ B := hS (Finset.mem_insert_self i T)
    exact hi this
  · rfl
  · rfl

/-- When A.card ≠ B.card, chiAB is zero. -/
lemma chiAB_eq_zero_of_card_ne {n : ℕ} (A B : Finset (Fin n)) (h : A.card ≠ B.card) :
    chiAB A B = 0 := by
  ext S
  simp only [chiAB, coeff_zero]
  unfold chiAB_coeff
  simp [h]

/-- When A and B are not disjoint, chiAB is zero. -/
lemma chiAB_eq_zero_of_not_disjoint {n : ℕ} (A B : Finset (Fin n)) (h : ¬Disjoint A B) :
    chiAB A B = 0 := by
  ext S
  simp only [chiAB, coeff_zero]
  unfold chiAB_coeff
  split_ifs with hcard hcond
  · exfalso; exact h hcond.1
  · rfl
  · rfl

lemma card_sub_card_inter_left_eq_card_inter_right {n : ℕ} {A B S : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsub : S ⊆ A ∪ B) (hcard : S.card = B.card) :
    B.card - (S ∩ A).card = (S ∩ B).card := by
  classical
  have hS : S = (S ∩ A) ∪ (S ∩ B) := by
    ext x
    constructor
    · intro hx
      have hxAB : x ∈ A ∪ B := hsub hx
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact Finset.mem_union.mpr (Or.inl <| Finset.mem_inter.mpr ⟨hx, hxA⟩)
      · exact Finset.mem_union.mpr (Or.inr <| Finset.mem_inter.mpr ⟨hx, hxB⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · exact (Finset.mem_inter.mp hxA).1
      · exact (Finset.mem_inter.mp hxB).1
  have hdisj' : Disjoint (S ∩ A) (S ∩ B) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxSA hxSB
    have hxA : x ∈ A := (Finset.mem_inter.mp hxSA).2
    have hxB : x ∈ B := (Finset.mem_inter.mp hxSB).2
    exact (Finset.disjoint_left.mp hdisj) hxA hxB
  have hcardSum : B.card = (S ∩ A).card + (S ∩ B).card := by
    have : S.card = (S ∩ A).card + (S ∩ B).card := by
      calc
        S.card = ((S ∩ A) ∪ (S ∩ B)).card := by
          simpa using congrArg Finset.card hS
        _ = (S ∩ A).card + (S ∩ B).card := Finset.card_union_of_disjoint hdisj'
    exact hcard.symm.trans this
  calc
    B.card - (S ∩ A).card
        = ((S ∩ A).card + (S ∩ B).card) - (S ∩ A).card := by simp [hcardSum]
    _ = (S ∩ B).card := Nat.add_sub_cancel_left _ _

/-- Pairwise cancellation on a single `(a_j,b_j)` pair in `chiAB`.

This is the basic ingredient in the proof of `chiAB_harmonic`: the sum defining
`harmonicOp_coeff` pairs up contributions from `a_j` and `b_j`, and these cancel. -/
lemma chiAB_pair_cancel {n : ℕ} (A B T : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (j : Fin A.card) :
    (if A.orderEmbOfFin rfl j ∈ T then (0 : ℝ) else chiAB_coeff A B (insert (A.orderEmbOfFin rfl j) T)) +
    (if B.orderEmbOfFin hcard.symm j ∈ T then (0 : ℝ) else chiAB_coeff A B (insert (B.orderEmbOfFin hcard.symm j) T)) = 0 := by
  classical
  set a : Fin n := A.orderEmbOfFin rfl j
  set b : Fin n := B.orderEmbOfFin hcard.symm j
  have haA : a ∈ A := by simp [a]
  have hbB : b ∈ B := by simp [b]
  have hab_ne : a ≠ b := by
    intro hEq
    have : a ∈ B := by simpa [hEq] using hbB
    exact (Finset.disjoint_left.mp hdisj) haA this
  by_cases haT : a ∈ T
  · by_cases hbT : b ∈ T
    · simp [a, b, haT, hbT]
    · -- `insert b T` contains both `a` and `b`, so the per-pair predicate fails at index `j`.
      have ha_mem : a ∈ insert b T := Finset.mem_insert_of_mem haT
      have hb_mem : b ∈ insert b T := Finset.mem_insert_self _ _
      have hpair_false : picksOneOfPair (n := n) A B (insert b T) hcard j = false := by
        have : ¬ Xor (A.orderEmbOfFin rfl j ∈ insert b T) (B.orderEmbOfFin hcard.symm j ∈ insert b T) := by
          intro hx
          rcases hx with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
          · exact hb' hb_mem
          · exact ha' ha_mem
        simpa [picksOneOfPair, a, b, this]
      have hnot :
          ¬ (Disjoint A B ∧ insert b T ⊆ A ∪ B ∧ (insert b T).card = A.card ∧
              (∀ i : Fin A.card, picksOneOfPair (n := n) A B (insert b T) hcard i = true)) := by
        intro hcond
        have hall := hcond.2.2.2
        have : picksOneOfPair (n := n) A B (insert b T) hcard j ≠ true := by
          simpa [Bool.false_ne_true] using congrArg (fun x => x = true) hpair_false
        exact this (hall j)
      simp only [ite_eq_left haT, ite_eq_right hbT, zero_add]
      unfold chiAB_coeff
      rw [dite_eq_left hcard, ite_eq_right hnot]
  · by_cases hbT : b ∈ T
    · -- Symmetric to the previous case.
      have hb_mem : b ∈ insert a T := Finset.mem_insert_of_mem hbT
      have ha_mem : a ∈ insert a T := Finset.mem_insert_self _ _
      have hpair_false : picksOneOfPair (n := n) A B (insert a T) hcard j = false := by
        have : ¬ Xor (A.orderEmbOfFin rfl j ∈ insert a T) (B.orderEmbOfFin hcard.symm j ∈ insert a T) := by
          intro hx
          rcases hx with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
          · exact hb' hb_mem
          · exact ha' ha_mem
        simpa [picksOneOfPair, a, b, this]
      have hnot :
          ¬ (Disjoint A B ∧ insert a T ⊆ A ∪ B ∧ (insert a T).card = A.card ∧
              (∀ i : Fin A.card, picksOneOfPair (n := n) A B (insert a T) hcard i = true)) := by
        intro hcond
        have hall := hcond.2.2.2
        have : picksOneOfPair (n := n) A B (insert a T) hcard j ≠ true := by
          simpa [Bool.false_ne_true] using congrArg (fun x => x = true) hpair_false
        exact this (hall j)
      simp only [ite_eq_right haT, ite_eq_left hbT, add_zero]
      unfold chiAB_coeff
      rw [dite_eq_left hcard, ite_eq_right hnot]
    · -- Main case: neither `a` nor `b` is in `T`; the coefficients cancel by a sign flip.
      let S₁ : Finset (Fin n) := insert a T
      let S₂ : Finset (Fin n) := insert b T
      let Cond : Finset (Fin n) → Prop := fun S =>
        Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = A.card ∧
          (∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true)
      have hcond_equiv : Cond S₁ ↔ Cond S₂ := by
        constructor
        · intro h1
          rcases h1 with ⟨hAB, hsub, hS_card, hall⟩
          refine ⟨hAB, ?_, ?_, ?_⟩
          · -- From `S₁ ⊆ A ∪ B` we get `T ⊆ A ∪ B`, hence `S₂ ⊆ A ∪ B`.
            have hTsub : T ⊆ A ∪ B := by
              intro x hxT
              exact hsub (Finset.mem_insert_of_mem hxT)
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact Finset.mem_union.mpr (Or.inr hbB)
            · exact hTsub hxT
          · -- Same cardinality since both insertions add a new element.
            have h1' : S₁.card = T.card + 1 := Finset.card_insert_of_notMem haT
            have h2' : S₂.card = T.card + 1 := Finset.card_insert_of_notMem hbT
            simp only [h1', h2'] at hS_card ⊢; exact hS_card
          · intro i
            by_cases hij : i = j
            · subst i
              -- `S₂` contains `b` but not `a`.
              have haS₂ : A.orderEmbOfFin rfl j ∉ S₂ := by
                simp [S₂, a, b, haT, hab_ne]
              have hbS₂ : B.orderEmbOfFin hcard.symm j ∈ S₂ := by
                simp [S₂, b]
              rw [picksOneOfPair_eq_true_iff]
              exact Or.inr ⟨hbS₂, haS₂⟩
            · -- for `i ≠ j`, membership of the paired elements is the same in `S₁` and `S₂`
              have hAi_ne_a : A.orderEmbOfFin rfl i ≠ a := by
                intro hEq
                have hinj : Function.Injective (A.orderEmbOfFin rfl) := (A.orderEmbOfFin rfl).injective
                have : i = j := hinj (by simpa [a] using hEq)
                exact hij this
              have hAi_ne_b : A.orderEmbOfFin rfl i ≠ b := by
                intro hEq
                have hiA : A.orderEmbOfFin rfl i ∈ A := Finset.orderEmbOfFin_mem A rfl i
                have : b ∈ A := hEq ▸ hiA
                exact (Finset.disjoint_left.mp hdisj) this hbB
              have hBi_ne_a : B.orderEmbOfFin hcard.symm i ≠ a := by
                intro hEq
                have hiB : B.orderEmbOfFin hcard.symm i ∈ B := Finset.orderEmbOfFin_mem B hcard.symm i
                have : a ∈ B := hEq ▸ hiB
                exact (Finset.disjoint_left.mp hdisj) haA this
              have hBi_ne_b : B.orderEmbOfFin hcard.symm i ≠ b := by
                intro hEq
                have hinj : Function.Injective (B.orderEmbOfFin hcard.symm) :=
                  (B.orderEmbOfFin hcard.symm).injective
                have : i = j := hinj (by simpa [b] using hEq)
                exact hij this
              have hmemA :
                  (A.orderEmbOfFin rfl i ∈ S₁) ↔ (A.orderEmbOfFin rfl i ∈ S₂) := by
                simp [S₁, S₂, hAi_ne_a, hAi_ne_b]
              have hmemB :
                  (B.orderEmbOfFin hcard.symm i ∈ S₁) ↔ (B.orderEmbOfFin hcard.symm i ∈ S₂) := by
                simp [S₁, S₂, hBi_ne_a, hBi_ne_b]
              have : picksOneOfPair (n := n) A B S₁ hcard i = picksOneOfPair (n := n) A B S₂ hcard i := by
                simp [picksOneOfPair, hmemA, hmemB]
              simpa [this] using hall i
        · intro h2
          rcases h2 with ⟨hAB, hsub, hS_card, hall⟩
          refine ⟨hAB, ?_, ?_, ?_⟩
          · -- From `S₂ ⊆ A ∪ B` we get `T ⊆ A ∪ B`, hence `S₁ ⊆ A ∪ B`.
            have hTsub : T ⊆ A ∪ B := by
              intro x hxT
              exact hsub (Finset.mem_insert_of_mem hxT)
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact Finset.mem_union.mpr (Or.inl haA)
            · exact hTsub hxT
          · -- Same cardinality since both insertions add a new element.
            have h1' : S₁.card = T.card + 1 := Finset.card_insert_of_notMem haT
            have h2' : S₂.card = T.card + 1 := Finset.card_insert_of_notMem hbT
            have : T.card + 1 = A.card := by simp only [h2'] at hS_card; exact hS_card
            simp only [h1', this]
          · intro i
            by_cases hij : i = j
            · subst i
              -- `S₁` contains `a` but not `b`.
              have haS₁ : A.orderEmbOfFin rfl j ∈ S₁ := by simp [S₁, a]
              have hbS₁ : B.orderEmbOfFin hcard.symm j ∉ S₁ := by
                simp only [S₁, Finset.mem_insert, not_or]
                exact ⟨hab_ne.symm, hbT⟩
              rw [picksOneOfPair_eq_true_iff]
              exact Or.inl ⟨haS₁, hbS₁⟩
            · -- for `i ≠ j`, membership of the paired elements is the same in `S₁` and `S₂`
              have hAi_ne_a : A.orderEmbOfFin rfl i ≠ a := by
                intro hEq
                have hinj : Function.Injective (A.orderEmbOfFin rfl) := (A.orderEmbOfFin rfl).injective
                have : i = j := hinj (by simpa [a] using hEq)
                exact hij this
              have hAi_ne_b : A.orderEmbOfFin rfl i ≠ b := by
                intro hEq
                have hiA : A.orderEmbOfFin rfl i ∈ A := Finset.orderEmbOfFin_mem A rfl i
                have : b ∈ A := hEq ▸ hiA
                exact (Finset.disjoint_left.mp hdisj) this hbB
              have hBi_ne_a : B.orderEmbOfFin hcard.symm i ≠ a := by
                intro hEq
                have hiB : B.orderEmbOfFin hcard.symm i ∈ B := Finset.orderEmbOfFin_mem B hcard.symm i
                have : a ∈ B := hEq ▸ hiB
                exact (Finset.disjoint_left.mp hdisj) haA this
              have hBi_ne_b : B.orderEmbOfFin hcard.symm i ≠ b := by
                intro hEq
                have hinj : Function.Injective (B.orderEmbOfFin hcard.symm) :=
                  (B.orderEmbOfFin hcard.symm).injective
                have : i = j := hinj (by simpa [b] using hEq)
                exact hij this
              have hmemA :
                  (A.orderEmbOfFin rfl i ∈ S₂) ↔ (A.orderEmbOfFin rfl i ∈ S₁) := by
                simp [S₁, S₂, hAi_ne_a, hAi_ne_b]
              have hmemB :
                  (B.orderEmbOfFin hcard.symm i ∈ S₂) ↔ (B.orderEmbOfFin hcard.symm i ∈ S₁) := by
                simp [S₁, S₂, hBi_ne_a, hBi_ne_b]
              have : picksOneOfPair (n := n) A B S₂ hcard i = picksOneOfPair (n := n) A B S₁ hcard i := by
                simp [picksOneOfPair, hmemA, hmemB]
              simpa [this] using hall i
      by_cases h₁ : Cond S₁
      · have h₂ : Cond S₂ := (hcond_equiv).1 h₁
        have hcoeff₁ : chiAB_coeff A B S₁ = (-1 : ℝ) ^ (B.card - (S₁ ∩ A).card) := by
          simp [chiAB_coeff, hcard, h₁, Cond, S₁]
        have hcoeff₂ : chiAB_coeff A B S₂ = (-1 : ℝ) ^ (B.card - (S₂ ∩ A).card) := by
          simp [chiAB_coeff, hcard, h₂, Cond, S₂]
        have hexp₁ : B.card - (S₁ ∩ A).card = (S₁ ∩ B).card := by
          apply card_sub_card_inter_left_eq_card_inter_right (A := A) (B := B) (S := S₁) hdisj
          · exact h₁.2.1
          · simpa [hcard] using h₁.2.2.1
        have hexp₂ : B.card - (S₂ ∩ A).card = (S₂ ∩ B).card := by
          apply card_sub_card_inter_left_eq_card_inter_right (A := A) (B := B) (S := S₂) hdisj
          · exact h₂.2.1
          · simpa [hcard] using h₂.2.2.1
        have ha_notB : a ∉ B := (Finset.disjoint_left.mp hdisj) haA
        have hSB₁ : S₁ ∩ B = T ∩ B := by
          ext x
          by_cases hx : x = a
          · subst hx
            simp [S₁, ha_notB, haT]
          · simp [S₁, hx]
        have hSB₂ : S₂ ∩ B = insert b (T ∩ B) := by
          -- `insert b (T ∩ B) = insert b T ∩ B`, since `b ∈ B`
          have h_dist := Finset.insert_inter_distrib T B b
          have hbB' : insert b B = B := Finset.insert_eq_self.mpr hbB
          calc S₂ ∩ B = insert b T ∩ B := rfl
            _ = insert b T ∩ insert b B := by rw [hbB']
            _ = insert b (T ∩ B) := h_dist.symm
        have hb_not_in_TB : b ∉ T ∩ B := by
          intro hb
          exact hbT (Finset.mem_inter.mp hb).1
        have hcardB : (S₂ ∩ B).card = (S₁ ∩ B).card + 1 := by
          simp [hSB₁, hSB₂, hb_not_in_TB, Finset.card_insert_of_notMem]
        have : chiAB_coeff A B S₂ = - chiAB_coeff A B S₁ := by
          rw [hcoeff₁, hcoeff₂, hexp₁, hexp₂, hcardB]
          simp [pow_succ]
        simp [a, b, S₁, S₂, haT, hbT, this]
      · have h₂ : ¬ Cond S₂ := by
          intro h2
          exact h₁ ((hcond_equiv).2 h2)
        -- Both conditions are false, so both coefficients are 0.
        simp only [ite_eq_right haT, ite_eq_right hbT]
        unfold chiAB_coeff
        rw [dite_eq_left hcard, dite_eq_left hcard]
        have h₁' : ¬(Disjoint A B ∧ S₁ ⊆ A ∪ B ∧ S₁.card = A.card ∧
            ∀ (i : Fin A.card), picksOneOfPair A B S₁ hcard i = true) := h₁
        have h₂' : ¬(Disjoint A B ∧ S₂ ⊆ A ∪ B ∧ S₂.card = A.card ∧
            ∀ (i : Fin A.card), picksOneOfPair A B S₂ hcard i = true) := h₂
        simp only [S₁, S₂, a, b] at h₁' h₂'
        rw [ite_eq_right h₁', ite_eq_right h₂']
        ring

/-- Each `χ_{A,B} = ∏_i (x_{a_i} - x_{b_i})` is harmonic: in the sum of the partial derivatives,
the contributions of `a_j` and `b_j` cancel for every `j` (`chiAB_pair_cancel`). -/
lemma chiAB_harmonic {n : ℕ} (A B : Finset (Fin n)) :
    MultilinearPoly.harmonicOp (n := n) (chiAB A B) = 0 := by
  classical
  by_cases hcard : A.card = B.card
  swap
  · -- A.card ≠ B.card: chiAB is zero
    simp [chiAB_eq_zero_of_card_ne A B hcard, map_zero]
  by_cases hdisj : Disjoint A B
  swap
  · -- Not disjoint: chiAB is zero
    simp [chiAB_eq_zero_of_not_disjoint A B hdisj, map_zero]
  -- Main case: A.card = B.card and Disjoint A B.
  ext T
  simp only [MultilinearPoly.harmonicOp_coeff, coeff_zero]
  -- We prove the sum is zero by restricting to `A ∪ B` (all other terms vanish),
  -- and then pairing each `a_j ∈ A` with its corresponding `b_j ∈ B`.
  let f : Fin n → ℝ := fun i => if i ∈ T then 0 else chiAB_coeff A B (insert i T)
  have hsum_univ : (∑ i : Fin n, f i) = (∑ i ∈ A ∪ B, f i) := by
    classical
    have hsub : A ∪ B ⊆ (Finset.univ : Finset (Fin n)) := by
      intro i _
      simp
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ A ∪ B → f i = 0 := by
      intro i _ hi'
      by_cases hiT : i ∈ T
      · simp [f, hiT]
      · have : chiAB_coeff A B (insert i T) = 0 :=
          chiAB_coeff_insert_eq_zero_of_not_mem (n := n) A B T i hi'
        simp [f, hiT, this]
    have hsum : (∑ i ∈ A ∪ B, f i) = ∑ i ∈ (Finset.univ : Finset (Fin n)), f i :=
      Finset.sum_subset hsub hzero
    simpa using hsum.symm
  -- Now show the sum over `A ∪ B` is zero via `Finset.sum_involution`.
  have hsum_AB : (∑ i ∈ A ∪ B, f i) = 0 := by
    classical
    let s : Finset (Fin n) := A ∪ B
    -- Pair each element of `A` with its corresponding element of `B` (same index in sorted order).
    let g : ∀ x ∈ s, Fin n :=
      fun x hx =>
        if hxA : x ∈ A then
          B.orderEmbOfFin hcard.symm ((A.orderIsoOfFin rfl).symm ⟨x, hxA⟩)
        else
          A.orderEmbOfFin rfl ((B.orderIsoOfFin hcard.symm).symm ⟨x, by
            have hxB : x ∈ B := by
              rcases Finset.mem_union.mp (by simpa [s] using hx) with hxA' | hxB'
              · exfalso; exact hxA hxA'
              · exact hxB'
            exact hxB⟩)
    have g_mem : ∀ x hx, g x hx ∈ s := by
      intro x hx
      by_cases hxA : x ∈ A
      · have hb : g x hx ∈ B := by
          simp [g, hxA]
        exact Finset.mem_union.mpr (Or.inr hb)
      · have hxB : x ∈ B := by
          rcases Finset.mem_union.mp (by simpa [s] using hx) with hxA' | hxB'
          · exfalso; exact hxA hxA'
          · exact hxB'
        have ha : g x hx ∈ A := by
          simp [g, s, hxA]
        exact Finset.mem_union.mpr (Or.inl ha)
    have g_invol : ∀ x hx, g (g x hx) (g_mem x hx) = x := by
      intro x hx
      by_cases hxA : x ∈ A
      · -- x ∈ A: recover the index in `A`, go to `B`, then back to `A`.
        set j : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hxA⟩
        have hxj : A.orderEmbOfFin rfl j = x := by
          have : (A.orderIsoOfFin rfl) j = ⟨x, hxA⟩ := by
            simp [j]
          simpa using congrArg Subtype.val this
        have hgx : g x hx = B.orderEmbOfFin hcard.symm j := by simp [g, hxA, j]
        have hbB : (B.orderEmbOfFin hcard.symm j) ∈ B := by
          simp
        have hsymmB : (B.orderIsoOfFin hcard.symm).symm ⟨B.orderEmbOfFin hcard.symm j, hbB⟩ = j := by
          have : (B.orderIsoOfFin hcard.symm) j = ⟨B.orderEmbOfFin hcard.symm j, hbB⟩ := by
            ext
            simp
          simpa using (congrArg (fun y => (B.orderIsoOfFin hcard.symm).symm y) this).symm
        have hx_in_s : B.orderEmbOfFin hcard.symm j ∈ s := Finset.mem_union.mpr (Or.inr hbB)
        have hgg : g (B.orderEmbOfFin hcard.symm j) hx_in_s = A.orderEmbOfFin rfl j := by
          have hnotA : B.orderEmbOfFin hcard.symm j ∉ A := (Finset.disjoint_left.mp hdisj.symm) hbB
          simp [g, s, hnotA, hsymmB]
        calc
          g (g x hx) (g_mem x hx) = g (B.orderEmbOfFin hcard.symm j) hx_in_s := by
            simp [hgx]
          _ = A.orderEmbOfFin rfl j := hgg
          _ = x := hxj
      · -- x ∈ B: symmetric.
        have hxB : x ∈ B := by
          rcases Finset.mem_union.mp (by simpa [s] using hx) with hxA' | hxB'
          · exfalso; exact hxA hxA'
          · exact hxB'
        set j : Fin A.card := (B.orderIsoOfFin hcard.symm).symm ⟨x, hxB⟩
        have hxj : B.orderEmbOfFin hcard.symm j = x := by
          have : (B.orderIsoOfFin hcard.symm) j = ⟨x, hxB⟩ := by
            simp [j]
          simpa using congrArg Subtype.val this
        have hgx : g x hx = A.orderEmbOfFin rfl j := by
          simp [g, s, hxA, j]
        have haA : (A.orderEmbOfFin rfl j) ∈ A := by
          simp
        have hsymmA : (A.orderIsoOfFin rfl).symm ⟨A.orderEmbOfFin rfl j, haA⟩ = j := by
          have : (A.orderIsoOfFin rfl) j = ⟨A.orderEmbOfFin rfl j, haA⟩ := by
            ext
            simp
          simpa using (congrArg (fun y => (A.orderIsoOfFin rfl).symm y) this).symm
        have hx_in_s : A.orderEmbOfFin rfl j ∈ s := Finset.mem_union.mpr (Or.inl haA)
        have hgg : g (A.orderEmbOfFin rfl j) hx_in_s = B.orderEmbOfFin hcard.symm j := by
          have hnotB : A.orderEmbOfFin rfl j ∈ A := haA
          simp [g, s, hnotB, hsymmA]
        calc
          g (g x hx) (g_mem x hx) = g (A.orderEmbOfFin rfl j) hx_in_s := by
            simp [hgx]
          _ = B.orderEmbOfFin hcard.symm j := hgg
          _ = x := hxj
    have g_ne_self : ∀ x hx, f x ≠ 0 → g x hx ≠ x := by
      intro x hx _hne
      by_cases hxA : x ∈ A
      · have hxB : g x hx ∈ B := by
          simp [g, hxA]
        intro hEq
        have : x ∈ B := by simpa [hEq] using hxB
        exact (Finset.disjoint_left.mp hdisj) hxA this
      · have hxB : x ∈ B := by
          rcases Finset.mem_union.mp (by simpa [s] using hx) with hxA' | hxB'
          · exfalso; exact hxA hxA'
          · exact hxB'
        have hxA' : g x hx ∈ A := by
          simp [g, s, hxA]
        intro hEq
        have : x ∈ A := by simpa [hEq] using hxA'
        exact (Finset.disjoint_left.mp hdisj) this hxB
    have pair_sum : ∀ x hx, f x + f (g x hx) = 0 := by
      intro x hx
      by_cases hxA : x ∈ A
      · set j : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hxA⟩
        have hxj : A.orderEmbOfFin rfl j = x := by
          have : (A.orderIsoOfFin rfl) j = ⟨x, hxA⟩ := by
            simp [j]
          simpa using congrArg Subtype.val this
        have hgx : g x hx = B.orderEmbOfFin hcard.symm j := by simp [g, hxA, j]
        simpa [f, hxj, hgx] using
          chiAB_pair_cancel (n := n) (A := A) (B := B) (T := T) hcard hdisj j
      · have hxB : x ∈ B := by
          rcases Finset.mem_union.mp (by simpa [s] using hx) with hxA' | hxB'
          · exfalso; exact hxA hxA'
          · exact hxB'
        set j : Fin A.card := (B.orderIsoOfFin hcard.symm).symm ⟨x, hxB⟩
        have hxj : B.orderEmbOfFin hcard.symm j = x := by
          have : (B.orderIsoOfFin hcard.symm) j = ⟨x, hxB⟩ := by
            simp [j]
          simpa using congrArg Subtype.val this
        have hgx : g x hx = A.orderEmbOfFin rfl j := by simp [g, s, hxA, j]
        -- `chiAB_pair_cancel` cancels `A.orderEmbOfFin j` with `B.orderEmbOfFin j`; swap the order.
        have hcancel :=
          chiAB_pair_cancel (n := n) (A := A) (B := B) (T := T) hcard hdisj j
        simpa [f, hxj, hgx, add_comm, add_left_comm, add_assoc] using hcancel
    refine Finset.sum_involution g pair_sum g_ne_self g_mem g_invol
  have : (∑ i : Fin n, f i) = 0 := by simpa [hsum_AB] using congrArg (fun x => x) (hsum_univ.trans hsum_AB)
  simpa [f, chiAB] using this
/-- `chiB B` is harmonic.

This is part of the proof of Lemma 2.3 of Filmus, *Orthogonal basis for functions over a slice of
the Boolean hypercube*. For any `A < B`, the product `χ_{A,B} = ∏ (x_{a_i} - x_{b_i})` is harmonic
(`chiAB_harmonic`): in the sum of all partial derivatives, the contributions of `a_j` and `b_j`
cancel for each `j` (`chiAB_pair_cancel`). Hence the sum `chiB B = ∑_{A < B} χ_{A,B}` is harmonic.
-/
lemma chiB_harmonic {n d : ℕ} (B : TopSet n d) :
    MultilinearPoly.harmonicOp (n := n) (chiB B) = 0 := by
  -- chiB is a sum of chiAB terms, and harmonicOp is linear
  unfold chiB
  rw [map_sum]
  -- Each summand is harmonic
  apply Finset.sum_eq_zero
  intro A _
  exact chiAB_harmonic A B.val

/-- `chiAB A B` has degree at most `A.card`: its coefficient at any `S` with `S.card > A.card` is
`0` by definition. -/
lemma chiAB_hasDegreeAtMost {n : ℕ} (A B : Finset (Fin n)) :
    (chiAB A B).hasDegreeAtMost A.card := by
  intro S hS
  simp only [chiAB]
  unfold chiAB_coeff
  split_ifs with h h2
  · -- Conditions hold, but condition says S.card = A.card, contradicting S.card > A.card
    exfalso
    obtain ⟨_, _, hcard, _⟩ := h2
    omega
  · rfl
  · rfl

/-- `chiAB A B` has pure degree `A.card` (coefficients vanish for S.card ≠ A.card).
    This holds when A.card = B.card and A, B are disjoint; otherwise chiAB is 0. -/
lemma chiAB_hasPureDegree {n : ℕ} (A B : Finset (Fin n)) :
    MultilinearPoly.hasPureDegree (chiAB A B) A.card := by
  intro S hS
  simp only [chiAB]
  unfold chiAB_coeff
  split_ifs with h h2
  · -- A.card = B.card and conditions hold, but S.card ≠ A.card contradicts S.card = A.card
    exfalso
    obtain ⟨_, _, hcard, _⟩ := h2
    exact hS hcard
  · rfl
  · rfl

/-- `chiB` has degree at most `d`.

Proof sketch:
Each term `chi_AB` is a product of exactly `d` linear factors, so it is a multilinear
polynomial of (pure) degree `d`. Summing over `A < B` cannot increase degree, so
`deg chiB ≤ d`. See Definition 3.2 of Filmus's orthogonal-basis paper.
-/
lemma chiB_hasDegreeAtMost {n d : ℕ} (B : TopSet n d) :
    (chiB B).hasDegreeAtMost d := by
  intro S hS
  -- chiB = ∑_{A < B} chiAB A B
  unfold chiB
  simp only [MultilinearPoly.coeff_sum]
  apply Finset.sum_eq_zero
  intro A hA
  -- A ∈ belowSets B.val means ComponentwiseLT A B.val, so A.card = B.card = d
  have hAB : ComponentwiseLT A B.val := by
    simp only [belowSets, Finset.mem_filter] at hA
    exact hA.2
  obtain ⟨hcard, _, _⟩ := hAB
  -- So chiAB A B.val has degree at most A.card = d, and S.card > d
  have hdeg : (chiAB A B.val).hasDegreeAtMost A.card := chiAB_hasDegreeAtMost A B.val
  -- A.card = B.val.card = d, so A.card < S.card
  have hS' : A.card < S.card := by
    rw [hcard, B.card_eq]
    exact hS
  exact hdeg S hS'

/-! #### Young basis elements indexed by top sets of every size

`TopSetSigma n` bundles top sets of all sizes, and `chiBFamily` / `restrictChiBFamily` are the
corresponding families of polynomials and of slice functions. For `B.1 ≤ min r (n - r)` the
harmonic extension of the restriction of `chiB` recovers `chiB`. The section ends with the
membership of each `chiB B` in the harmonic pure-degree subspace.
-/

/-- Top sets of all sizes, as a sigma type over the size. -/
abbrev TopSetSigma (n : ℕ) : Type :=
  Σ e, TopSet n e

/-- The Young basis element `chiB B` of a top set `B` of any size. -/
noncomputable def chiBFamily {n : ℕ} : TopSetSigma n → MultilinearPoly n :=
  fun B => chiB B.2

/-- The restriction of `chiB B` to the slice `Slice n r`. -/
noncomputable def restrictChiBFamily {n r : ℕ} : TopSetSigma n → (Slice n r → ℝ) :=
  fun B => restrictSlice (n := n) (r := r) (chiBFamily (n := n) B)

lemma harmonicExtension_restrictChiBFamily_eq {n r : ℕ} (hrn : r ≤ n) (B : TopSetSigma n)
    (hB : B.1 ≤ min r (n - r)) :
    harmonicExtension (n := n) (r := r) (restrictChiBFamily (n := n) (r := r) B) =
      (chiBFamily (n := n) B).eval := by
  classical
  -- Apply the general lemma `harmonicExtension_restrictSlice_eq_eval` to `p = chiBFamily B`.
  have hp_harm : MultilinearPoly.harmonicOp (n := n) (chiBFamily (n := n) B) = 0 := by
    simpa [chiBFamily] using chiB_harmonic (n := n) (d := B.1) B.2
  have hp_deg0 : (chiBFamily (n := n) B).hasDegreeAtMost B.1 := by
    simpa [chiBFamily] using chiB_hasDegreeAtMost (n := n) (d := B.1) B.2
  have hp_deg : (chiBFamily (n := n) B).hasDegreeAtMost (min r (n - r)) :=
    MultilinearPoly.hasDegreeAtMost_mono (n := n) (p := chiBFamily (n := n) B) hB hp_deg0
  simpa [restrictChiBFamily] using
    (harmonicExtension_restrictSlice_eq_eval (n := n) (r := r) hrn (chiBFamily (n := n) B) hp_harm hp_deg)

lemma toMultilinearPoly_harmonicExtension_restrictChiBFamily_eq {n r : ℕ} (hrn : r ≤ n) (B : TopSetSigma n)
    (hB : B.1 ≤ min r (n - r)) :
    toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) (restrictChiBFamily (n := n) (r := r) B)) =
      chiBFamily (n := n) B := by
  classical
  have heq := harmonicExtension_restrictChiBFamily_eq (n := n) (r := r) hrn B hB
  calc
    toMultilinearPoly (n := n)
          (harmonicExtension (n := n) (r := r) (restrictChiBFamily (n := n) (r := r) B))
        = toMultilinearPoly (n := n) ((chiBFamily (n := n) B).eval) := by
            simp [heq]
    _ = chiBFamily (n := n) B := by
          simpa using (toMultilinearPoly_eval_eq (n := n) (p := chiBFamily (n := n) B))

/-- Pure-degree membership of `chiB`.

Proof sketch:
Every term `chiAB A B` is a product of exactly `d` linear factors, hence has pure degree `d`.
Therefore the sum `chiB B := ∑_{A < B} chiAB A B` also has pure degree `d`, i.e. all coefficients
outside sets of size `d` vanish.

This is implicit in Filmus' construction and used repeatedly (e.g. in the proof of Lemma 2.3).
-/
lemma chiB_hasPureDegree {n d : ℕ} (B : TopSet n d) :
    MultilinearPoly.hasPureDegree (chiB B) d := by
  intro S hS
  -- chiB = ∑_{A < B} chiAB A B
  unfold chiB
  simp only [MultilinearPoly.coeff_sum]
  apply Finset.sum_eq_zero
  intro A hA
  -- A ∈ belowSets B.val means ComponentwiseLT A B.val, so A.card = B.val.card = d
  have hAB : ComponentwiseLT A B.val := by
    simp only [belowSets, Finset.mem_filter] at hA
    exact hA.2
  obtain ⟨hcard, _, _⟩ := hAB
  -- chiAB A B.val has pure degree A.card
  have hpure : MultilinearPoly.hasPureDegree (chiAB A B.val) A.card := chiAB_hasPureDegree A B.val
  -- A.card = B.val.card = d, so S.card ≠ d means S.card ≠ A.card
  have hS' : S.card ≠ A.card := by
    rw [hcard, B.card_eq]
    exact hS
  exact hpure S hS'

/-- Each `chiB B` with `B` a top set of size `d` lies in the harmonic pure-degree-`d` subspace
`harmonicSubmodule n ⊓ pureDegreeSubmodule n d`, by `chiB_harmonic` and `chiB_hasPureDegree`.
Filmus shows these elements form a basis of that subspace (Theorem 3.1). -/
lemma chiB_mem_harmonic_inf_pureDegree {n d : ℕ} (B : TopSet n d) :
    chiB B ∈
      (MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.pureDegreeSubmodule n d) := by
  refine (Submodule.mem_inf).2 ?_
  constructor
  · change MultilinearPoly.harmonicOp (n := n) (chiB B) = 0
    exact chiB_harmonic (n := n) (d := d) B
  · change MultilinearPoly.hasPureDegree (chiB B) d
    exact chiB_hasPureDegree (n := n) (d := d) B

lemma span_chiB_le_harmonic_inf_pureDegree {n d : ℕ} :
    Submodule.span ℝ (Set.range fun B : TopSet n d => chiB B) ≤
      (MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.pureDegreeSubmodule n d) := by
  refine (Submodule.span_le).2 ?_
  intro x hx
  rcases hx with ⟨B, rfl⟩
  exact chiB_mem_harmonic_inf_pureDegree (n := n) (d := d) B

/-- Unnormalized `L2` inner product on the slice (sum over the finite domain).

The normalized inner product (expectation under the uniform measure) is this divided by
`Fintype.card (Slice n r)`.
-/
noncomputable def sliceInner {n r : ℕ} (f g : Slice n r → ℝ) : ℝ :=
  ∑ S : Slice n r, f S * g S

lemma sliceInner_eq_stdInner {n r : ℕ} (f g : Slice n r → ℝ) :
    sliceInner (n := n) (r := r) f g = _root_.Slice.Fourier.stdInner (n := n) (m := r) f g := by
  rfl

/-! ### Swap/involution helpers on `Slice n r`

These are small combinatorial tools useful for “pairing/cancellation” arguments on the slice,
e.g. when proving orthogonality statements by a sign-reversing involution.
-/

/-- Swap two coordinates in a slice set (as a `Finset`) by applying `Equiv.swap`. -/
noncomputable def swapFinset {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.image (Equiv.swap a b)

@[simp] lemma swapFinset_card {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) :
    (swapFinset (n := n) a b S).card = S.card := by
  classical
  unfold swapFinset
  simpa using Finset.card_image_of_injective S (Equiv.swap a b).injective

@[simp] lemma mem_swapFinset_iff {n : ℕ} (a b x : Fin n) (S : Finset (Fin n)) :
    x ∈ swapFinset (n := n) a b S ↔ (Equiv.swap a b x) ∈ S := by
  classical
  unfold swapFinset
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hyS, rfl⟩
    -- `swap` is an involution.
    simpa using hyS
  · intro hx
    refine Finset.mem_image.mpr ?_
    refine ⟨Equiv.swap a b x, ?_, ?_⟩
    · simpa using hx
    · simp

lemma mem_swapFinset_iff_of_ne {n : ℕ} (a b x : Fin n) (S : Finset (Fin n))
    (hxa : x ≠ a) (hxb : x ≠ b) :
    x ∈ swapFinset (n := n) a b S ↔ x ∈ S := by
  classical
  -- Swap fixes points not equal to `a` or `b`.
  have hswap : Equiv.swap a b x = x := by
    simp [Equiv.swap_apply_def, hxa, hxb]
  simp [mem_swapFinset_iff (n := n) (a := a) (b := b) (x := x), hswap]

lemma mem_swapFinset_left_iff {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) :
    a ∈ swapFinset (n := n) a b S ↔ b ∈ S := by
  classical
  simp [mem_swapFinset_iff (n := n) (a := a) (b := b) (x := a)]

lemma mem_swapFinset_right_iff {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) :
    b ∈ swapFinset (n := n) a b S ↔ a ∈ S := by
  classical
  simp [mem_swapFinset_iff (n := n) (a := a) (b := b) (x := b)]

/-- Swap two coordinates of an element of `Slice n r`. -/
noncomputable def swapSlice {n r : ℕ} (a b : Fin n) : Slice n r → Slice n r := fun S =>
  ⟨swapFinset (n := n) a b S.1, by
    -- Card preserved by a permutation.
    simp [swapFinset_card (n := n) a b S.1]⟩

@[simp] lemma swapSlice_val {n r : ℕ} (a b : Fin n) (S : Slice n r) :
    (swapSlice (n := n) (r := r) a b S).1 = swapFinset (n := n) a b S.1 := rfl

lemma swapSlice_involutive {n r : ℕ} (a b : Fin n) :
    Function.Involutive (swapSlice (n := n) (r := r) a b) := by
  classical
  intro S
  ext x
  simp [swapSlice, swapFinset, Finset.mem_image]

lemma swapSlice_bijective {n r : ℕ} (a b : Fin n) :
    Function.Bijective (swapSlice (n := n) (r := r) a b) :=
  (swapSlice_involutive (n := n) (r := r) a b).bijective

/-- `swapSlice` is the same as `permOnSlice` for the transposition `Equiv.swap`. -/
lemma swapSlice_eq_permOnSlice {n r : ℕ} [DecidableEq (Fin n)] (a b : Fin n) :
    swapSlice (n := n) (r := r) a b = fun S => permOnSlice (n := n) (r := r) (Equiv.swap a b) S := by
  classical
  -- Align `DecidableEq` instances so that `Equiv.swap` terms match after rewriting.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  cases hinst
  funext S
  ext x
  constructor <;> intro hx <;> simpa [swapSlice, swapFinset, permOnSlice] using hx

/-- `sliceInner` is invariant under permuting slice points by `permOnSlice`. -/
lemma sliceInner_permOnSlice_invariant {n r : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (f g : Slice n r → ℝ) :
    sliceInner (n := n) (r := r)
        (fun S => f (permOnSlice (n := n) (r := r) σ S))
        (fun S => g (permOnSlice (n := n) (r := r) σ S)) =
      sliceInner (n := n) (r := r) f g := by
  classical
  -- Change variables in the finite sum using the bijection `permOnSlice σ`.
  let e : Equiv.Perm (Slice n r) :=
    { toFun := permOnSlice (n := n) (r := r) σ
      invFun := permOnSlice (n := n) (r := r) σ⁻¹
      left_inv := by
        intro S
        simpa using (permOnSlice_inv (m := n) (k := r) σ S)
      right_inv := by
        intro S
        simpa using (permOnSlice_inv' (m := n) (k := r) σ S) }
  unfold sliceInner
  simpa [e] using
    (Fintype.sum_equiv e
      (f := fun S : Slice n r =>
        f (permOnSlice (n := n) (r := r) σ S) * g (permOnSlice (n := n) (r := r) σ S))
      (g := fun T : Slice n r => f T * g T)
      (by intro S; rfl))

/-- Distinct Johnson eigenspaces are orthogonal with respect to `sliceInner`. -/
lemma sliceInner_Edeg_orthogonal {n r i j : ℕ} [DecidableEq (Fin n)]
    (hrn : r < n)
    (hi : i ≤ min r (n - r)) (hj : j ≤ min r (n - r)) (hij : i ≠ j)
    {f g : Slice n r → ℝ} (hf : f ∈ _root_.Slice.Fourier.Edeg n r i)
    (hg : g ∈ _root_.Slice.Fourier.Edeg n r j) :
    sliceInner (n := n) (r := r) f g = 0 := by
  classical
  have hsymm :
      sliceInner (n := n) (r := r) ((@markovOpLinear n r _) f) g =
        sliceInner (n := n) (r := r) f ((@markovOpLinear n r _) g) := by
    -- Use symmetry of `markovOpLinear` for `stdInner`, then unfold `sliceInner`.
    have hm : r ≤ n := Nat.le_of_lt hrn
    simpa [sliceInner_eq_stdInner] using
      (_root_.Slice.Fourier.markovOpLinear_isSymmetric_stdInner (n := n) (m := r) hm f g)
  -- `f` and `g` are eigenvectors
  have hf' : (@markovOpLinear n r _) f = (lambdaDeg n r i) • f := by
    unfold _root_.Slice.Fourier.Edeg at hf
    rw [Module.End.mem_eigenspace_iff] at hf
    exact hf
  have hg' : (@markovOpLinear n r _) g = (lambdaDeg n r j) • g := by
    unfold _root_.Slice.Fourier.Edeg at hg
    rw [Module.End.mem_eigenspace_iff] at hg
    exact hg
  -- ⟨λ_i f, g⟩ = ⟨f, λ_j g⟩ ⇒ (λ_i - λ_j) * ⟨f,g⟩ = 0 ⇒ ⟨f,g⟩ = 0.
  have hleft :
      sliceInner (n := n) (r := r) ((@markovOpLinear n r _) f) g =
        (lambdaDeg n r i) * sliceInner (n := n) (r := r) f g := by
    rw [hf']
    unfold sliceInner
    simp [Finset.mul_sum, mul_assoc, Pi.smul_apply, smul_eq_mul]
  have hright :
      sliceInner (n := n) (r := r) f ((@markovOpLinear n r _) g) =
        (lambdaDeg n r j) * sliceInner (n := n) (r := r) f g := by
    rw [hg']
    unfold sliceInner
    simp [Finset.mul_sum, mul_left_comm, Pi.smul_apply, smul_eq_mul]
  have hlin :
      (lambdaDeg n r i) * sliceInner (n := n) (r := r) f g =
        (lambdaDeg n r j) * sliceInner (n := n) (r := r) f g := by
    simpa [hleft, hright] using hsymm
  have hne : lambdaDeg n r i ≠ lambdaDeg n r j := by
    intro heq
    have : i = j := _root_.Slice.Fourier.lambdaDeg_injective n r hrn i j hi hj (by simpa using heq)
    exact hij this
  have hne' : (lambdaDeg n r i - lambdaDeg n r j) ≠ 0 :=
    sub_ne_zero.mpr hne
  have : (lambdaDeg n r i - lambdaDeg n r j) *
      sliceInner (n := n) (r := r) f g = 0 := by
    linarith [hlin]
  exact (mul_eq_zero.mp this).resolve_left hne'

/-- If `a,b ∉ I`, then swapping `a` and `b` preserves the predicate `I ⊆ S`. -/
lemma subset_swapFinset_iff_of_not_mem {n : ℕ} {a b : Fin n} {I S : Finset (Fin n)}
    (ha : a ∉ I) (hb : b ∉ I) :
    I ⊆ swapFinset (n := n) a b S ↔ I ⊆ S := by
  classical
  constructor
  · intro h x hxI
    have hxneq_a : x ≠ a := by
      intro hxa; subst hxa; exact ha hxI
    have hxneq_b : x ≠ b := by
      intro hxb; subst hxb; exact hb hxI
    have hmem : x ∈ swapFinset (n := n) a b S := h hxI
    -- Since `x ≠ a,b`, `swap a b x = x`, so `x ∈ swapFinset a b S ↔ x ∈ S`.
    have : (Equiv.swap a b x) ∈ S := (mem_swapFinset_iff (n := n) a b x S).1 hmem
    simpa [Equiv.swap_apply_of_ne_of_ne hxneq_a hxneq_b] using this
  · intro h x hxI
    have hxneq_a : x ≠ a := by
      intro hxa; subst hxa; exact ha hxI
    have hxneq_b : x ≠ b := by
      intro hxb; subst hxb; exact hb hxI
    have hxS : x ∈ S := h hxI
    -- Again, `swap a b x = x`.
    have : (Equiv.swap a b x) ∈ S := by
      simpa [Equiv.swap_apply_of_ne_of_ne hxneq_a hxneq_b] using hxS
    exact (mem_swapFinset_iff (n := n) a b x S).2 this

lemma sliceInner_eq_card_mul_l2Inner {n r : ℕ} (hr : r ≤ n) (f g : Slice n r → ℝ) :
    sliceInner (n := n) (r := r) f g =
      Fintype.card (Slice n r) * l2Inner (n := n) (m := r) f g := by
  rw [sliceInner_eq_stdInner (n := n) (r := r) f g]
  simpa using (_root_.Slice.Fourier.stdInner_eq_card_mul_l2Inner (n := n) (m := r) hr f g)

lemma sliceInner_degreeProj_orthog {n r : ℕ} (hr : 0 < r) (hrn : r < n) (s t : ℕ)
    (hst : s ≠ t) (hs : s ≤ maxDeg n r) (ht : t ≤ maxDeg n r)
    (f g : Slice n r → ℝ) :
    sliceInner (n := n) (r := r)
        (degreeProj (m := n) (k := r) s f)
        (degreeProj (m := n) (k := r) t g) = 0 := by
  have hl2 :
      l2Inner (n := n) (m := r)
          (degreeProj (m := n) (k := r) s f)
          (degreeProj (m := n) (k := r) t g) = 0 :=
    _root_.Slice.Fourier.l2Inner_degreeProj_orthog (n := n) (r := r) hr hrn s t hst hs ht f g
  have hslice :
      sliceInner (n := n) (r := r)
          (degreeProj (m := n) (k := r) s f)
          (degreeProj (m := n) (k := r) t g) =
        Fintype.card (Slice n r) *
          l2Inner (n := n) (m := r)
            (degreeProj (m := n) (k := r) s f)
            (degreeProj (m := n) (k := r) t g) :=
    sliceInner_eq_card_mul_l2Inner (n := n) (r := r) (le_of_lt hrn) _ _
  rw [hslice, hl2]
  simp

lemma degreeProj_eq_ite_of_mem_Edeg {n r : ℕ} (hr : 0 < r) (hrn : r < n) (s e : ℕ)
    (hs : s ≤ maxDeg n r) (he : e ≤ maxDeg n r)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r e) :
    degreeProj (m := n) (k := r) s f = (if s = e then f else 0) := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    by_cases hse : s = e <;> simp [hse, degreeProj]
  · -- Apply functional calculus to an eigenvector.
    have hf_mem :
        f ∈ Module.End.eigenspace (@markovOpLinear n r _) (lambdaDeg n r e) := by
      simpa [_root_.Slice.Fourier.Edeg] using hf
    have hHas :
        Module.End.HasEigenvector (@markovOpLinear n r _) (lambdaDeg n r e) f := ⟨hf_mem, hf0⟩
    have h :=
      Module.End.aeval_apply_of_hasEigenvector (f := @markovOpLinear n r _)
        (p := lagrangeProj n r s) hHas
    -- Evaluate the Lagrange polynomial at λ_e.
    have h_eval :
        Polynomial.eval (lambdaDeg n r e) (lagrangeProj n r s) = if s = e then 1 else 0 :=
      lagrangeProj_eval n r s e hr hrn hs he
    by_cases hse : s = e
    · subst hse
      -- eval = 1
      simp [degreeProj, h, h_eval]
    · -- eval = 0
      simp [degreeProj, h, h_eval, hse]

lemma degreeProj_eq_self_of_mem_Edeg {n r : ℕ} (hr : 0 < r) (hrn : r < n) (e : ℕ)
    (he : e ≤ maxDeg n r) (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r e) :
    degreeProj (m := n) (k := r) e f = f := by
  simpa using (degreeProj_eq_ite_of_mem_Edeg (n := n) (r := r) hr hrn e e he he f hf)

lemma degreeProj_eq_zero_of_mem_Edeg_of_ne {n r : ℕ} (hr : 0 < r) (hrn : r < n) (s e : ℕ)
    (hs : s ≤ maxDeg n r) (he : e ≤ maxDeg n r) (hse : s ≠ e)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r e) :
    degreeProj (m := n) (k := r) s f = 0 := by
  simpa [hse] using (degreeProj_eq_ite_of_mem_Edeg (n := n) (r := r) hr hrn s e hs he f hf)

lemma sliceInner_eq_zero_of_mem_Edeg_of_ne {n r : ℕ} (hr : 0 < r) (hrn : r < n) (s t : ℕ)
    (hst : s ≠ t) (hs : s ≤ maxDeg n r) (ht : t ≤ maxDeg n r)
    (f g : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r s) (hg : g ∈ _root_.Slice.Fourier.Edeg n r t) :
    sliceInner (n := n) (r := r) f g = 0 := by
  have hf' : degreeProj (m := n) (k := r) s f = f :=
    degreeProj_eq_self_of_mem_Edeg (n := n) (r := r) hr hrn s hs f hf
  have hg' : degreeProj (m := n) (k := r) t g = g :=
    degreeProj_eq_self_of_mem_Edeg (n := n) (r := r) hr hrn t ht g hg
  have horth :=
    sliceInner_degreeProj_orthog (n := n) (r := r) hr hrn s t hst hs ht f g
  simpa [hf', hg'] using horth

/-! ### From pure-degree harmonic polynomials to slice eigenspaces

A harmonic polynomial of pure degree `d ≤ min r (n - r)` restricts into the slice eigenspace
`Edeg d`. Degree 1 is proved directly; the general case uses the indicator-monomial expansion of
the restriction and harmonicity.
-/

lemma restrictSlice_mem_Edeg_one_of_harmonic_pureDegree_one {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (p : MultilinearPoly n)
    (hp_harm : MultilinearPoly.harmonicOp (n := n) p = 0)
    (hp_pure : MultilinearPoly.hasPureDegree p 1) :
    restrictSlice (n := n) (r := r) p ∈ _root_.Slice.Fourier.Edeg n r 1 := by
  classical
  -- Let `a i := coeff({i})`. Pure degree 1 means these are the only possibly-nonzero coefficients.
  let a : Fin n → ℝ := fun i => p.coeff ({i} : Finset (Fin n))
  -- Harmonicity at `T = ∅` gives `∑ i, a i = 0`.
  have ha_sum : (∑ i : Fin n, a i) = 0 := by
    have h0 : (MultilinearPoly.harmonicOp (n := n) p).coeff (∅ : Finset (Fin n)) = 0 := by
      simp [hp_harm]
    simpa [a, MultilinearPoly.harmonicOp_coeff] using h0
  -- only singleton coefficients survive in the slice evaluation
  have hsum_powerset :
      ∀ S : Finset (Fin n),
        (∑ U ∈ S.powerset, p.coeff U) = ∑ i ∈ S, a i := by
    intro S
    classical
    -- Split the powerset sum by the predicate `U.card = 1`.
    have hsplit :
        (∑ U ∈ S.powerset.filter (fun U : Finset (Fin n) => U.card = 1), p.coeff U) +
            (∑ U ∈ S.powerset.filter (fun U : Finset (Fin n) => U.card ≠ 1), p.coeff U) =
          ∑ U ∈ S.powerset, p.coeff U := by
      simpa [Finset.filter_filter, and_comm, and_left_comm, and_assoc] using
        (Finset.sum_filter_add_sum_filter_not (s := S.powerset)
          (p := fun U : Finset (Fin n) => U.card = 1) (f := fun U => p.coeff U))
    have hzero :
        (∑ U ∈ S.powerset.filter (fun U : Finset (Fin n) => U.card ≠ 1), p.coeff U) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro U hU
      have hU' : U.card ≠ 1 := by
        simpa [Finset.mem_filter] using (Finset.mem_filter.mp hU).2
      exact hp_pure U hU'
    have hkeep :
        (∑ U ∈ S.powerset.filter (fun U : Finset (Fin n) => U.card = 1), p.coeff U) =
          ∑ i ∈ S, a i := by
      have hcard :
          S.powerset.filter (fun U : Finset (Fin n) => U.card = 1) = S.powersetCard 1 := by
        simp [Finset.powersetCard_eq_filter]
      have hcard' : S.powersetCard 1 = S.powerset.filter (fun U : Finset (Fin n) => U.card = 1) := by
        simpa using (Finset.powersetCard_eq_filter (n := 1) (s := S))
      calc
        (∑ U ∈ S.powerset.filter (fun U : Finset (Fin n) => U.card = 1), p.coeff U)
            = ∑ U ∈ S.powersetCard 1, p.coeff U := by simp [hcard'.symm]
        _ = ∑ i ∈ S, p.coeff ({i} : Finset (Fin n)) := by
              -- `powersetCard_one`: subsets of size 1 are singletons.
              simp [Finset.powersetCard_one]
        _ = ∑ i ∈ S, a i := by simp [a]
    have hone :
        (∑ U ∈ S.powerset.filter (fun U : Finset (Fin n) => U.card = 1), p.coeff U) =
          ∑ U ∈ S.powerset, p.coeff U := by
      simpa [hzero] using hsplit
    exact hone.symm.trans hkeep
  -- Restriction is the singleton sum on each slice point.
  have hrestrict :
      restrictSlice (n := n) (r := r) p =
        fun S : Slice n r => ∑ i ∈ S.1, a i := by
    ext S
    simp [restrictSlice, MultilinearPoly.eval_indicatorVec, hsum_powerset (S := S.1)]
  -- Rewrite in terms of centered coordinate indicators using `∑ a_i = 0`.
  have hrestrict_centered :
      restrictSlice (n := n) (r := r) p =
        fun S : Slice n r => ∑ i : Fin n, a i * _root_.Slice.centeredCoordIndicator (n := n) (m := r) i S := by
    ext S
    -- Convert the restricted form `∑ i∈S, a i` into a full sum with `coordIndicator`.
    have hfull :
        (∑ i ∈ S.1, a i) = ∑ i : Fin n, a i * _root_.Slice.coordIndicator (n := n) (m := r) i S := by
      classical
      simp [_root_.Slice.coordIndicator]
    -- Use centered = coord - r/n and the cancellation `∑ a_i = 0`.
    have hSval := congrArg (fun f : Slice n r → ℝ => f S) hrestrict
    have hcoord :
        p.eval (indicatorVec S.1) = ∑ i : Fin n, a i * _root_.Slice.coordIndicator (n := n) (m := r) i S := by
      simpa [restrictSlice, hfull] using hSval
    have hcenter :
        (∑ i : Fin n, a i * _root_.Slice.coordIndicator (n := n) (m := r) i S) =
          ∑ i : Fin n, a i * _root_.Slice.centeredCoordIndicator (n := n) (m := r) i S := by
      -- `∑ i, a i * (r/n) = (r/n) * ∑ i, a i = 0`.
      have hconst :
          (∑ i : Fin n, a i * ((r : ℝ) / (n : ℝ))) = 0 := by
        have : (∑ i : Fin n, ((r : ℝ) / (n : ℝ)) * a i) = ((r : ℝ) / (n : ℝ)) * (∑ i : Fin n, a i) := by
          simp [Finset.mul_sum]
        have : (∑ i : Fin n, a i * ((r : ℝ) / (n : ℝ))) =
            ((r : ℝ) / (n : ℝ)) * (∑ i : Fin n, a i) := by
          simp [mul_comm, this]
        rw [this, ha_sum]
        simp
      -- Decompose `a i * coord = a i * c + a i * (coord - c)` and use `hconst`.
      have hsplit :
          (∑ i : Fin n, a i * _root_.Slice.coordIndicator (n := n) (m := r) i S) =
            (∑ i : Fin n, a i * ((r : ℝ) / (n : ℝ))) +
              (∑ i : Fin n, a i *
                (_root_.Slice.coordIndicator (n := n) (m := r) i S - ((r : ℝ) / (n : ℝ)))) := by
        classical
        have hterm :
            ∀ i : Fin n,
              a i * _root_.Slice.coordIndicator (n := n) (m := r) i S =
                a i * ((r : ℝ) / (n : ℝ)) +
                  a i * (_root_.Slice.coordIndicator (n := n) (m := r) i S - ((r : ℝ) / (n : ℝ))) := by
          intro i
          ring
        calc
          Finset.univ.sum (fun i : Fin n => a i * _root_.Slice.coordIndicator (n := n) (m := r) i S)
              = Finset.univ.sum (fun i : Fin n =>
                  a i * ((r : ℝ) / (n : ℝ)) +
                    a i *
                      (_root_.Slice.coordIndicator (n := n) (m := r) i S - ((r : ℝ) / (n : ℝ)))) := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  simpa using hterm i
          _ = (Finset.univ.sum fun i : Fin n => a i * ((r : ℝ) / (n : ℝ))) +
                (Finset.univ.sum fun i : Fin n =>
                  a i * (_root_.Slice.coordIndicator (n := n) (m := r) i S - ((r : ℝ) / (n : ℝ)))) := by
                simp [Finset.sum_add_distrib]
      calc
        (∑ i : Fin n, a i * _root_.Slice.coordIndicator (n := n) (m := r) i S)
            = (∑ i : Fin n, a i * ((r : ℝ) / (n : ℝ))) +
                (∑ i : Fin n, a i * _root_.Slice.centeredCoordIndicator (n := n) (m := r) i S) := by
              simp [_root_.Slice.centeredCoordIndicator, hsplit]
        _ = ∑ i : Fin n, a i * _root_.Slice.centeredCoordIndicator (n := n) (m := r) i S := by
              rw [hconst]
              simp
    simpa [restrictSlice] using (hcoord.trans hcenter)
  -- Now show membership in `degreeSubspace 1` (span of singleton monomials = centered indicators).
  have hdeg1 :
      restrictSlice (n := n) (r := r) p ∈ _root_.Slice.Fourier.degreeSubspace n r 1 := by
    -- Each centered coordinate indicator lies in degreeSubspace 1 via `monomial_singleton`.
    have hmem :
        ∀ i : Fin n,
          (_root_.Slice.centeredCoordIndicator (n := n) (m := r) i : Slice n r → ℝ) ∈
            _root_.Slice.Fourier.degreeSubspace n r 1 := by
      intro i
      refine Submodule.subset_span ?_
      refine ⟨({i} : Finset (Fin n)), by simp, ?_⟩
      simp [_root_.Slice.Fourier.monomial_singleton]
    -- Close under finite sums/scalar multiplication.
    have :
        (∑ i : Fin n, a i • (_root_.Slice.centeredCoordIndicator (n := n) (m := r) i : Slice n r → ℝ)) ∈
          _root_.Slice.Fourier.degreeSubspace n r 1 := by
      classical
      refine (_root_.Slice.Fourier.degreeSubspace n r 1).sum_mem ?_
      intro i _
      exact (_root_.Slice.Fourier.degreeSubspace n r 1).smul_mem _ (hmem i)
    have hsimp :
        (∑ i : Fin n, a i • (_root_.Slice.centeredCoordIndicator (n := n) (m := r) i : Slice n r → ℝ)) =
          fun S : Slice n r => ∑ i : Fin n, a i * _root_.Slice.centeredCoordIndicator (n := n) (m := r) i S := by
      funext S
      simp [Pi.smul_apply, smul_eq_mul]
    simpa [hrestrict_centered, hsimp] using this
  -- `degreeSubspace 1 ⊆ Edeg 1`
  exact (_root_.Slice.Fourier.degreeSubspace_le_Edeg n r 1 hr hrn (by omega : (1 : ℕ) ≤ 1)) hdeg1

/-- Expand the slice restriction of a multilinear polynomial into indicator monomials. -/
lemma restrictSlice_eq_sum_coeff_indicatorMonomial {n r : ℕ} (p : MultilinearPoly n) :
    restrictSlice (n := n) (r := r) p =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
        p.coeff I • indicatorMonomial (m := n) (k := r) I := by
  classical
  ext S
  -- Evaluate the RHS: only `I ⊆ S.1` contribute, each with weight 1.
  have hfilter :
      (Finset.univ.filter (fun I : Finset (Fin n) => I ⊆ S.1)) = S.1.powerset := by
    ext I
    simp [Finset.mem_powerset]
  have hsum_if :
      (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
          (if I ⊆ S.1 then p.coeff I else 0)) =
        ∑ I ∈ S.1.powerset, p.coeff I := by
    have :
        (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
            (if I ⊆ S.1 then p.coeff I else 0)) =
          ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin n) => I ⊆ S.1)), p.coeff I := by
      simp [Finset.sum_filter]
    simpa [hfilter] using this
  -- Now `restrictSlice` is `p.eval (indicatorVec S.1)` and `eval_indicatorVec` is the powerset sum.
  simp [restrictSlice, MultilinearPoly.eval_indicatorVec, indicatorMonomial, hsum_if, Pi.smul_apply,
    smul_eq_mul]

/-- `restrictSlice` commutes with permuting coordinates of a multilinear polynomial. -/
lemma restrictSlice_permute {n r : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) :
    restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ p) =
      fun S : Slice n r =>
        restrictSlice (n := n) (r := r) p (permOnSlice (n := n) (r := r) σ⁻¹ S) := by
  classical
  ext S
  -- Unfold restriction as evaluation on the indicator vector, then use `eval_permute`.
  have hind :
      (fun i : Fin n => indicatorVec S.1 (σ i)) =
        indicatorVec ( (permOnSlice (n := n) (r := r) σ⁻¹ S).1 ) := by
    funext i
    have hmem_iff : (σ i ∈ S.1) ↔ i ∈ (permOnSlice (n := n) (r := r) σ⁻¹ S).1 := by
      constructor
      · intro hi
        -- (We write the image map explicitly to avoid coercion issues with `σ⁻¹`.)
        have : i ∈ S.1.image (σ⁻¹ : Equiv.Perm (Fin n)) := by
          refine Finset.mem_image.mpr ?_
          refine ⟨σ i, hi, by simp⟩
        simpa [permOnSlice] using this
      · intro hi
        have hi' : i ∈ S.1.image (σ⁻¹ : Equiv.Perm (Fin n)) := by
          simpa [permOnSlice] using hi
        rcases Finset.mem_image.mp hi' with ⟨j, hjS, hj⟩
        have : j = σ i := by
          simpa using congrArg σ hj
        simpa [this] using hjS
    by_cases hi : σ i ∈ S.1
    · have hi' : i ∈ (permOnSlice (n := n) (r := r) σ⁻¹ S).1 := (hmem_iff).1 hi
      simp [indicatorVec, hi, hi']
    · have hi' : i ∉ (permOnSlice (n := n) (r := r) σ⁻¹ S).1 := by
        intro h
        exact hi ((hmem_iff).2 h)
      simp [indicatorVec, hi, hi']
  simp [restrictSlice, MultilinearPoly.eval_permute, hind]

/-- Reindexing identity: `restrictSlice (harmonicOp p)` equals the “degree-drop” combination of
indicator monomials coming from erasing one element of each monomial of `p`. -/
lemma restrictSlice_harmonicOp_eq_sum_coeff_sum_erase_indicatorMonomial {n r : ℕ}
    (p : MultilinearPoly n) :
    restrictSlice (n := n) (r := r) (MultilinearPoly.harmonicOp (n := n) p) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
        p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)) := by
  classical
  -- reindex the pairs `(I, i ∈ I)` of the RHS as `(T, i ∉ T)` with `T = I.erase i`
  let sB : Finset (Σ I : Finset (Fin n), Fin n) :=
    (Finset.univ : Finset (Finset (Fin n))).sigma fun I => I
  let sA : Finset (Σ T : Finset (Fin n), Fin n) :=
    (Finset.univ : Finset (Finset (Fin n))).sigma fun T =>
      (Finset.univ.filter fun i : Fin n => i ∉ T)
  have hRHS_sigma :
      (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
          p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) =
        ∑ x ∈ sB, p.coeff x.1 • indicatorMonomial (m := n) (k := r) (x.1.erase x.2) := by
    simp [sB, Finset.sum_sigma, Finset.smul_sum]
  have hbij :
      (∑ x ∈ sB, p.coeff x.1 • indicatorMonomial (m := n) (k := r) (x.1.erase x.2)) =
        ∑ y ∈ sA, p.coeff (insert y.2 y.1) • indicatorMonomial (m := n) (k := r) y.1 := by
    refine Finset.sum_bij'
      (s := sB) (t := sA)
      (i := fun x _ => (⟨x.1.erase x.2, x.2⟩ : Σ T : Finset (Fin n), Fin n))
      (j := fun y _ => (⟨insert y.2 y.1, y.2⟩ : Σ I : Finset (Fin n), Fin n))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx_mem : x.2 ∈ x.1 := by
        simpa [sB, Finset.mem_sigma] using (Finset.mem_sigma.mp hx).2
      simp [sA, Finset.mem_sigma, Finset.mem_filter, hx_mem]
    · intro y hy
      simp [sB, Finset.mem_sigma]
    · intro x hx
      have hx_mem : x.2 ∈ x.1 := by
        simpa [sB, Finset.mem_sigma] using (Finset.mem_sigma.mp hx).2
      ext
      · simp [hx_mem]
      · rfl
    · intro y hy
      have hy_mem : y.2 ∉ y.1 := by
        have : y.2 ∈ (Finset.univ.filter fun i : Fin n => i ∉ y.1) := by
          simpa [sA, Finset.mem_sigma] using (Finset.mem_sigma.mp hy).2
        simpa [Finset.mem_filter] using (Finset.mem_filter.mp this).2
      ext
      · simp [hy_mem]
      · rfl
    · intro x hx
      have hx_mem : x.2 ∈ x.1 := by
        simpa [sB, Finset.mem_sigma] using (Finset.mem_sigma.mp hx).2
      simp [hx_mem]
  have hA_sigma :
      (∑ y ∈ sA, p.coeff (insert y.2 y.1) • indicatorMonomial (m := n) (k := r) y.1) =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))),
          (∑ i ∈ (Finset.univ.filter fun i : Fin n => i ∉ T), p.coeff (insert i T)) •
            indicatorMonomial (m := n) (k := r) T := by
    -- back to a dependent double sum; pull out the common `indicatorMonomial T`
    simp [sA, Finset.sum_sigma, Finset.sum_smul]
  have hcoeff :
      (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))),
          (∑ i ∈ (Finset.univ.filter fun i : Fin n => i ∉ T), p.coeff (insert i T)) •
            indicatorMonomial (m := n) (k := r) T) =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))),
          (MultilinearPoly.harmonicOp (n := n) p).coeff T • indicatorMonomial (m := n) (k := r) T := by
    refine Finset.sum_congr rfl ?_
    intro T hT
    have :
        (∑ i ∈ (Finset.univ.filter fun i : Fin n => i ∉ T), p.coeff (insert i T)) =
          ∑ i : Fin n, if i ∈ T then 0 else p.coeff (insert i T) := by
      simp [Finset.sum_filter]
    simp [MultilinearPoly.harmonicOp_coeff, this]
  -- end with the indicator-monomial expansion of `restrictSlice (harmonicOp p)`
  calc
    restrictSlice (n := n) (r := r) (MultilinearPoly.harmonicOp (n := n) p)
        = ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))),
            (MultilinearPoly.harmonicOp (n := n) p).coeff T • indicatorMonomial (m := n) (k := r) T := by
              simpa using (restrictSlice_eq_sum_coeff_indicatorMonomial (n := n) (r := r)
                (p := MultilinearPoly.harmonicOp (n := n) p))
    _ = ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))),
          (∑ i ∈ (Finset.univ.filter fun i : Fin n => i ∉ T), p.coeff (insert i T)) •
            indicatorMonomial (m := n) (k := r) T := by
              symm
              exact hcoeff
    _ = ∑ y ∈ sA, p.coeff (insert y.2 y.1) • indicatorMonomial (m := n) (k := r) y.1 := by
              symm
              exact hA_sigma
    _ = ∑ x ∈ sB, p.coeff x.1 • indicatorMonomial (m := n) (k := r) (x.1.erase x.2) := by
              symm
              exact hbij
    _ = ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
          p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)) := by
              symm
              exact hRHS_sigma

/-- **Harmonic pure-degree polynomials restrict to Johnson eigenvectors (stable range).**

If `p` is harmonic and has pure degree `d` (in the stable range), then its restriction to the
slice lies in the `d`-th Johnson eigenspace `Edeg n r d`.

The proof uses the indicator-monomial expansion and harmonicity to obtain
the Johnson eigenvalue relation; the low-degree cases are handled directly.
-/
lemma restrictSlice_mem_Edeg_of_harmonic_pureDegree {n r d : ℕ} (hr : 0 < r) (hrn : r < n)
    (p : MultilinearPoly n)
    (hp_harm : MultilinearPoly.harmonicOp (n := n) p = 0)
    (hp_pure : MultilinearPoly.hasPureDegree p d)
    (hdeg : d ≤ min r (n - r)) :
    restrictSlice (n := n) (r := r) p ∈ _root_.Slice.Fourier.Edeg n r d := by
  classical
  by_cases h0 : d = 0
  · subst h0
    -- Degree 0: `p` is constant, hence its restriction lies in `Edeg 0`.
    have hfun :
        restrictSlice (n := n) (r := r) p =
          fun _ : Slice n r => p.coeff (∅ : Finset (Fin n)) := by
      funext S
      -- Only the ∅ coefficient survives in `eval_indicatorVec`.
      have hsum : (∑ U ∈ S.1.powerset, p.coeff U) = p.coeff (∅ : Finset (Fin n)) := by
        classical
        -- every nonempty `U` has coefficient `0`
        refine Finset.sum_eq_single (∅ : Finset (Fin n)) ?_ ?_
        · intro U _hU hUne
          have hU_ne : U ≠ ∅ := hUne
          have hcard : U.card ≠ 0 := by
            have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU_ne
            exact Finset.card_ne_zero.2 hne
          exact hp_pure U hcard
        · intro hnot
          exfalso
          exact hnot (by simp)
      simp [restrictSlice, MultilinearPoly.eval_indicatorVec, hsum]
    have hdeg0 :
        restrictSlice (n := n) (r := r) p ∈ _root_.Slice.Fourier.degreeSubspace n r 0 := by
      rw [hfun]
      rw [_root_.Slice.Fourier.degreeSubspace_zero_eq]
      -- Any constant `c` is `c • 1`.
      rw [Submodule.mem_span_singleton]
      refine ⟨p.coeff (∅ : Finset (Fin n)), ?_⟩
      funext S
      simp [Pi.smul_apply, smul_eq_mul]
    exact
      _root_.Slice.Fourier.degreeSubspace_le_Edeg n r 0 hr hrn (by omega : (0 : ℕ) ≤ 1) hdeg0
  by_cases h1 : d = 1
  · subst h1
    -- Degree 1: proved above.
    simpa using
      (restrictSlice_mem_Edeg_one_of_harmonic_pureDegree_one (n := n) (r := r) hr hrn p hp_harm hp_pure)
  have hd2 : 2 ≤ d := by omega
  -- For `d ≥ 2`, we prove the eigenvector identity `P f = λ_d f` by expanding `f` in the
  -- indicator-monomial basis and using harmonicity to cancel the “degree-drop” term.
  have hdr : d ≤ r := le_trans hdeg (Nat.min_le_left _ _)
  -- Expand the restriction as a linear combination of indicator monomials.
  have hrestrict :
      restrictSlice (n := n) (r := r) p =
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
          p.coeff I • (indicatorMonomial (m := n) (k := r) I) := by
    simpa using
      (restrictSlice_eq_sum_coeff_indicatorMonomial (n := n) (r := r) (p := p))
  -- Use `hasPureDegree` to restrict the expansion to card = d.
  let s : Finset (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card = d)
  have hrestrict' :
      restrictSlice (n := n) (r := r) p =
        ∑ I ∈ s, p.coeff I • (indicatorMonomial (m := n) (k := r) I) := by
    classical
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
        (p := fun I : Finset (Fin n) => I.card = d)
        (f := fun I : Finset (Fin n) => p.coeff I • (indicatorMonomial (m := n) (k := r) I)))
    have hzero :
        (∑ I ∈ (Finset.univ.filter fun I : Finset (Fin n) => I.card ≠ d),
            p.coeff I • (indicatorMonomial (m := n) (k := r) I)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro I hI
      have hcard_ne : I.card ≠ d := by
        simpa [Finset.mem_filter] using (Finset.mem_filter.mp hI).2
      have hcoeff0 : p.coeff I = 0 := hp_pure I hcard_ne
      simp [hcoeff0]
    -- the terms with `I.card ≠ d` vanish
    have hnot :
        (Finset.univ.filter fun I : Finset (Fin n) => ¬I.card = d) =
          (Finset.univ.filter fun I : Finset (Fin n) => I.card ≠ d) := by
      ext I; simp
    have hfilter_eq :
        (∑ I ∈ s, p.coeff I • indicatorMonomial (m := n) (k := r) I) =
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
            p.coeff I • indicatorMonomial (m := n) (k := r) I := by
      have hsplit' := hsplit
      have hsplit'' :
          (∑ I ∈ s, p.coeff I • indicatorMonomial (m := n) (k := r) I) +
              (∑ I ∈ (Finset.univ.filter fun I : Finset (Fin n) => I.card ≠ d),
                p.coeff I • indicatorMonomial (m := n) (k := r) I) =
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
              p.coeff I • indicatorMonomial (m := n) (k := r) I := by
        simpa [s, hnot] using hsplit'
      simpa [hzero] using hsplit''
    have hrestrict_full :
        restrictSlice (n := n) (r := r) p =
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
            p.coeff I • indicatorMonomial (m := n) (k := r) I := hrestrict
    simpa [hfilter_eq] using hrestrict_full
  -- Now show `restrictSlice p` is an eigenfunction with eigenvalue `λ_d`.
  unfold _root_.Slice.Fourier.Edeg
  rw [Module.End.mem_eigenspace_iff]
  have hmarkov :
      (@markovOpLinear n r _) (restrictSlice (n := n) (r := r) p) =
        ∑ I ∈ s, p.coeff I • (@markovOpLinear n r _) (indicatorMonomial (m := n) (k := r) I) := by
    rw [hrestrict']
    simp only [Slice, map_sum, map_smul]
  -- Rewrite each `markovOpLinear (indicatorMonomial I)` using the explicit formula.
  have hform :
      ∀ I ∈ s,
        (@markovOpLinear n r _) (indicatorMonomial (m := n) (k := r) I) =
          (lambdaDeg n r d) • indicatorMonomial (m := n) (k := r) I +
            betaDeg n r d • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)) := by
    intro I hI
    have hcard : I.card = d := by
      simpa [s, Finset.mem_filter] using (Finset.mem_filter.mp hI).2
    have hIm : I.card ≤ r := by
      simpa [hcard] using hdr
    have h :=
      markovOpLinear_indicatorMonomial_formula (n := n) (m := r) (I := I) hr hrn hIm
    simpa [hcard] using h
  -- The degree-drop term vanishes because `harmonicOp p = 0`.
  have hdrop_zero :
      (∑ I ∈ s, p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) = 0 := by
    classical
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
        (p := fun I : Finset (Fin n) => I.card = d)
        (f := fun I : Finset (Fin n) =>
          p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))))
    have hzero :
        (∑ I ∈ (Finset.univ.filter fun I : Finset (Fin n) => I.card ≠ d),
            p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro I hI
      have hcard_ne : I.card ≠ d := by
        simpa [Finset.mem_filter] using (Finset.mem_filter.mp hI).2
      have hcoeff0 : p.coeff I = 0 := hp_pure I hcard_ne
      simp [hcoeff0]
    have hnot :
        (Finset.univ.filter fun I : Finset (Fin n) => ¬I.card = d) =
          (Finset.univ.filter fun I : Finset (Fin n) => I.card ≠ d) := by
      ext I
      simp
    have hfilter_eq :
        (∑ I ∈ s, p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) =
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
            p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)) := by
      have hsplit'' :
          (∑ I ∈ s, p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) +
              (∑ I ∈ (Finset.univ.filter fun I : Finset (Fin n) => I.card ≠ d),
                  p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) =
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
              p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)) := by
        simpa [s, hnot] using hsplit
      simpa [hzero] using hsplit''
    -- the reindexing identity and harmonicity
    have hfull :
        (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
            p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) =
          restrictSlice (n := n) (r := r) (MultilinearPoly.harmonicOp (n := n) p) := by
      simpa using
        (restrictSlice_harmonicOp_eq_sum_coeff_sum_erase_indicatorMonomial (n := n) (r := r)
          (p := p)).symm
    have hharm0 :
        restrictSlice (n := n) (r := r) (MultilinearPoly.harmonicOp (n := n) p) = 0 := by
      simp [hp_harm]
    calc
      (∑ I ∈ s, p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)))
          = ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
              p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)) := hfilter_eq
      _ = restrictSlice (n := n) (r := r) (MultilinearPoly.harmonicOp (n := n) p) := hfull
      _ = 0 := hharm0
  calc
    (@markovOpLinear n r _) (restrictSlice (n := n) (r := r) p)
        = ∑ I ∈ s, p.coeff I • (@markovOpLinear n r _) (indicatorMonomial (m := n) (k := r) I) := hmarkov
    _ = ∑ I ∈ s, p.coeff I •
          ((lambdaDeg n r d) • indicatorMonomial (m := n) (k := r) I +
            betaDeg n r d • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) := by
          refine Finset.sum_congr rfl ?_
          intro I hI
          simp [hform I hI]
    _ = (lambdaDeg n r d) • (∑ I ∈ s, p.coeff I • indicatorMonomial (m := n) (k := r) I) +
          (betaDeg n r d) • (∑ I ∈ s, p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) := by
          have hsplit :
              (∑ I ∈ s,
                  p.coeff I •
                    ((lambdaDeg n r d) • indicatorMonomial (m := n) (k := r) I +
                      betaDeg n r d •
                        (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)))) =
                (∑ I ∈ s,
                    p.coeff I • ((lambdaDeg n r d) • indicatorMonomial (m := n) (k := r) I)) +
                  ∑ I ∈ s,
                    p.coeff I •
                      (betaDeg n r d •
                        (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) := by
            simp [smul_add, Finset.sum_add_distrib]
          have hlambda :
              (∑ I ∈ s,
                  p.coeff I • ((lambdaDeg n r d) • indicatorMonomial (m := n) (k := r) I)) =
                (lambdaDeg n r d) • (∑ I ∈ s, p.coeff I • indicatorMonomial (m := n) (k := r) I) := by
            calc
              (∑ I ∈ s,
                  p.coeff I • ((lambdaDeg n r d) • indicatorMonomial (m := n) (k := r) I)) =
                  ∑ I ∈ s,
                    (lambdaDeg n r d) • (p.coeff I • indicatorMonomial (m := n) (k := r) I) := by
                      refine Finset.sum_congr rfl ?_
                      intro I hI
                      simp [smul_smul, mul_comm]
              _ = (lambdaDeg n r d) • (∑ I ∈ s, p.coeff I • indicatorMonomial (m := n) (k := r) I) := by
                    simpa using
                      (Finset.smul_sum (r := (lambdaDeg n r d))
                        (f := fun I => p.coeff I • indicatorMonomial (m := n) (k := r) I) (s := s)).symm
          have hbeta :
              (∑ I ∈ s,
                  p.coeff I •
                    (betaDeg n r d •
                      (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)))) =
                (betaDeg n r d) •
                  (∑ I ∈ s,
                    p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) := by
            calc
              (∑ I ∈ s,
                  p.coeff I •
                    (betaDeg n r d •
                      (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)))) =
                  ∑ I ∈ s,
                    (betaDeg n r d) •
                      (p.coeff I •
                        (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) := by
                      refine Finset.sum_congr rfl ?_
                      intro I hI
                      simp [smul_smul, mul_comm]
              _ =
                  (betaDeg n r d) •
                    (∑ I ∈ s,
                      p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i))) := by
                    simpa using
                      (Finset.smul_sum (r := (betaDeg n r d))
                        (f := fun I =>
                          p.coeff I • (∑ i ∈ I, indicatorMonomial (m := n) (k := r) (I.erase i)))
                        (s := s)).symm
          -- the two summands may appear in either order; `sum_add_distrib` and commutativity
          -- reduce to `hlambda`/`hbeta`
          simp [Finset.sum_add_distrib, hlambda, hbeta, add_comm]
    _ = (lambdaDeg n r d) • restrictSlice (n := n) (r := r) p := by
          -- The second term vanishes; the first term is `λ_d • restrictSlice p`.
          simp [hdrop_zero, hrestrict']

/-- For a top set of size `1`, the restriction of `chiB` lies in the Johnson eigenspace
`Edeg n r 1`. -/
lemma restrictChiBFamily_mem_Edeg_one {n r : ℕ} (hr : 0 < r) (hrn : r < n) (B : TopSetSigma n)
    (hB : B.1 = 1) :
    restrictChiBFamily (n := n) (r := r) B ∈ Slice.Fourier.Edeg n r 1 := by
  classical
  cases B with
  | mk e Be =>
    subst hB
    -- `chiBFamily` at degree 1 is harmonic and pure degree 1.
    simpa [restrictChiBFamily, chiBFamily] using
      (restrictSlice_mem_Edeg_one_of_harmonic_pureDegree_one (n := n) (r := r) hr hrn
        (p := chiB Be)
        (hp_harm := by simpa using chiB_harmonic (n := n) (d := 1) Be)
        (hp_pure := by simpa using chiB_hasPureDegree (n := n) (d := 1) Be))

/-! ### The case `d = 0`: the empty top set -/

lemma componentwiseLT_empty_iff {n : ℕ} (A : Finset (Fin n)) :
    ComponentwiseLT A (∅ : Finset (Fin n)) ↔ A = ∅ := by
  classical
  constructor
  · intro h
    rcases h with ⟨hcard, -, -⟩
    have hcard' : A.card = 0 := by simpa using hcard
    exact Finset.card_eq_zero.mp hcard'
  · intro hA
    subst hA
    refine ⟨by simp, ?_, ?_⟩
    · simp
    · intro i
      exact (Fin.elim0 i)

@[simp] lemma belowSets_empty {n : ℕ} :
    belowSets (n := n) (∅ : Finset (Fin n)) = {∅} := by
  classical
  ext A
  simp [belowSets, componentwiseLT_empty_iff]

@[simp] lemma chiAB_empty_empty {n : ℕ} :
    chiAB (n := n) (∅ : Finset (Fin n)) (∅ : Finset (Fin n)) = MultilinearPoly.const n 1 := by
  classical
  ext S
  by_cases hS : S = ∅ <;> simp [chiAB, chiAB_coeff, MultilinearPoly.const, hS]

@[simp] lemma chiB_eq_one_of_card_zero {n : ℕ} (B : TopSet n 0) :
    chiB (n := n) (d := 0) B = MultilinearPoly.const n 1 := by
  classical
  have hBval : B.val = (∅ : Finset (Fin n)) := by
    apply Finset.card_eq_zero.mp
    simpa using B.card_eq
  unfold chiB
  simp [hBval]

/-- Unfold `polyLayer` membership into a degree condition plus an orthogonality condition.

This is just the definition of `polyLayer` as
`polyFilt d ⊓ (polyFilt (d-1))ᗮ` (transported to `SliceEuclidean` via `sliceEuclideanEquiv`). -/
lemma mem_polyLayer_iff_mem_polyFilt_and_orthogonal {n r d : ℕ} [DecidableEq (Fin n)]
    (hd : d ≠ 0) (f : Slice n r → ℝ) :
    f ∈ polyLayer n r d ↔
      f ∈ _root_.Slice.Fourier.polyFilt n r d ∧
        (sliceEuclideanEquiv n r f) ∈ (polyFiltEuclidean n r (d - 1))ᗮ := by
  classical
  -- First, relate the Euclidean transport of `polyFilt` back to `polyFilt`.
  have hpolyFiltE :
      (sliceEuclideanEquiv n r f) ∈ polyFiltEuclidean n r d ↔ f ∈ _root_.Slice.Fourier.polyFilt n r d := by
    constructor
    · intro hfE
      rcases (Submodule.mem_map.mp hfE) with ⟨g, hg, hgf⟩
      have : g = f := by
        exact (sliceEuclideanEquiv n r).injective hgf
      simpa [this] using hg
    · intro hf
      exact Submodule.mem_map_of_mem hf
  constructor
  · intro hf
    -- Move to Euclidean space and use the definition of `polyLayerEuclidean`.
    have hfE : (sliceEuclideanEquiv n r f) ∈ polyLayerEuclidean n r d := by
      simpa [polyLayer] using hf
    have hfE' :
        (sliceEuclideanEquiv n r f) ∈
          polyFiltEuclidean n r d ⊓ (polyFiltEuclidean n r (d - 1))ᗮ := by
      simpa [polyLayerEuclidean_eq_inf n r d hd] using hfE
    rcases (Submodule.mem_inf.mp hfE') with ⟨hfE_poly, hfE_orth⟩
    refine ⟨(hpolyFiltE.mp hfE_poly), ?_⟩
    exact hfE_orth
  · rintro ⟨hf_poly, hf_orth⟩
    -- Build membership in `polyLayerEuclidean` and transport back.
    have hfE_poly : (sliceEuclideanEquiv n r f) ∈ polyFiltEuclidean n r d := by
      exact (hpolyFiltE.mpr hf_poly)
    have hfE' :
        (sliceEuclideanEquiv n r f) ∈
          polyFiltEuclidean n r d ⊓ (polyFiltEuclidean n r (d - 1))ᗮ :=
      Submodule.mem_inf.mpr ⟨hfE_poly, hf_orth⟩
    have hfE : (sliceEuclideanEquiv n r f) ∈ polyLayerEuclidean n r d := by
      simpa [polyLayerEuclidean_eq_inf n r d hd] using hfE'
    simpa [polyLayer] using hfE

/-- `sliceInner` is symmetric. -/
lemma sliceInner_comm {n r : ℕ} (f g : Slice n r → ℝ) :
    sliceInner (n := n) (r := r) f g = sliceInner (n := n) (r := r) g f := by
  classical
  simp [sliceInner, mul_comm]

/-- Linearity of `sliceInner` in the left argument. -/
lemma sliceInner_add_left {n r : ℕ} (f₁ f₂ g : Slice n r → ℝ) :
    sliceInner (n := n) (r := r) (f₁ + f₂) g =
      sliceInner (n := n) (r := r) f₁ g + sliceInner (n := n) (r := r) f₂ g := by
  classical
  simp [sliceInner, add_mul, Finset.sum_add_distrib]

lemma sliceInner_smul_left {n r : ℕ} (a : ℝ) (f g : Slice n r → ℝ) :
    sliceInner (n := n) (r := r) (a • f) g = a * sliceInner (n := n) (r := r) f g := by
  classical
  simp [sliceInner, Finset.mul_sum, mul_assoc]

/-- Linearity of `sliceInner` in the right argument. -/
lemma sliceInner_add_right {n r : ℕ} (f g₁ g₂ : Slice n r → ℝ) :
    sliceInner (n := n) (r := r) f (g₁ + g₂) =
      sliceInner (n := n) (r := r) f g₁ + sliceInner (n := n) (r := r) f g₂ := by
  classical
  simp [sliceInner, mul_add, Finset.sum_add_distrib]

lemma sliceInner_smul_right {n r : ℕ} (a : ℝ) (f g : Slice n r → ℝ) :
    sliceInner (n := n) (r := r) f (a • g) = a * sliceInner (n := n) (r := r) f g := by
  classical
  simp [sliceInner, Finset.mul_sum, mul_left_comm]

/-- Linearity of `dotPure` in the left argument (finite linear combination). -/
lemma dotPure_sum_left {n d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → Slice.MultilinearPoly.pureDegreeSubmodule n d)
    (q : Slice.MultilinearPoly.pureDegreeSubmodule n d) :
    Slice.MultilinearPoly.dotPure n d (∑ i ∈ s, c i • v i) q =
      ∑ i ∈ s, c i * Slice.MultilinearPoly.dotPure n d (v i) q := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [Slice.MultilinearPoly.dotPure]
  · intro i s hi hrec
    simp [Finset.sum_insert, hi, Slice.MultilinearPoly.dotPure_add_left,
      Slice.MultilinearPoly.dotPure_smul_left, hrec]

/-- Orthogonality implies linear independence for `dotPure` on pure-degree submodules. -/
lemma linearIndependent_of_dotPure_orthogonal {n d : ℕ}
    (v : ι → Slice.MultilinearPoly.pureDegreeSubmodule n d)
    (h_ortho : ∀ i j, i ≠ j → Slice.MultilinearPoly.dotPure n d (v i) (v j) = 0)
    (h_self : ∀ i, Slice.MultilinearPoly.dotPure n d (v i) (v i) ≠ 0) :
    LinearIndependent ℝ v := by
  classical
  -- Avoid brittle typeclass search by passing the algebraic structure on the carrier explicitly.
  let instAdd : AddCommGroup ↥(Slice.MultilinearPoly.pureDegreeSubmodule n d) :=
    (Slice.MultilinearPoly.pureDegreeSubmodule n d).addCommGroup
  let instMod : Module ℝ ↥(Slice.MultilinearPoly.pureDegreeSubmodule n d) :=
    (Slice.MultilinearPoly.pureDegreeSubmodule n d).module
  refine (@linearIndependent_iff' (ι := ι) (R := ℝ)
      (M := ↥(Slice.MultilinearPoly.pureDegreeSubmodule n d)) (v := v)
      (by infer_instance) instAdd instMod).2 ?_
  intro s c hc i hi
  have hinner : (∑ j ∈ s, c j * Slice.MultilinearPoly.dotPure n d (v j) (v i)) = 0 := by
    have h' := congrArg (fun f => Slice.MultilinearPoly.dotPure n d f (v i)) hc
    have hexpand :
        Slice.MultilinearPoly.dotPure n d (∑ j ∈ s, c j • v j) (v i) =
          ∑ j ∈ s, c j * Slice.MultilinearPoly.dotPure n d (v j) (v i) :=
      dotPure_sum_left (n := n) (d := d) s c v (v i)
    have hzero :
        Slice.MultilinearPoly.dotPure n d (0 : Slice.MultilinearPoly.pureDegreeSubmodule n d) (v i) = 0 := by
      classical
      simp [Slice.MultilinearPoly.dotPure]
    have h'' :
        Slice.MultilinearPoly.dotPure n d (∑ j ∈ s, c j • v j) (v i) = 0 := by
      simpa [hzero] using h'
    simpa [hexpand] using h''
  have horth : ∀ j ∈ s, j ≠ i → Slice.MultilinearPoly.dotPure n d (v j) (v i) = 0 := by
    intro j _ hji
    exact h_ortho j i hji
  have hsimpl :
      (∑ j ∈ s, c j * Slice.MultilinearPoly.dotPure n d (v j) (v i)) =
        c i * Slice.MultilinearPoly.dotPure n d (v i) (v i) := by
    rw [← Finset.add_sum_erase s _ hi]
    have hzero :
        (∑ j ∈ s.erase i, c j * Slice.MultilinearPoly.dotPure n d (v j) (v i)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
      rw [horth j hjs hji, mul_zero]
    rw [hzero, add_zero]
  have hinner' : c i * Slice.MultilinearPoly.dotPure n d (v i) (v i) = 0 := by
    simpa [hsimpl] using hinner
  exact (mul_eq_zero.mp hinner').resolve_right (h_self i)

/-- Orthogonality implies linear independence for `sliceInner`.

Proof sketch:
This is the standard “orthogonal family with nonzero self-inner-products is linearly independent”
argument, specialized to the bilinear form `sliceInner`.

Given a finite linear relation `∑ a_i • v_i = 0`, fix an index `j` and take `sliceInner` with `v_j`.
By bilinearity and pairwise orthogonality, all terms vanish except the `j`-term, giving
`a_j * sliceInner(v_j,v_j) = 0`. Since `sliceInner(v_j,v_j) ≠ 0`, conclude `a_j = 0`. Repeating
for all `j` shows all coefficients are zero.

`restrictChiBFamily_linearIndependent_of_degree_injective` applies it with the orthogonality
`chiB_restrict_orthogonal_of_degree_ne` and the nonvanishing
`sliceInner_restrictChiB_self_ne_zero`.
-/
lemma linearIndependent_of_sliceInner_orthogonal {n r : ℕ} (v : ι → Slice n r → ℝ)
    (h_ortho : ∀ i j, i ≠ j →
      sliceInner (n := n) (r := r) (v i) (v j) = 0)
    (h_self : ∀ i, sliceInner (n := n) (r := r) (v i) (v i) ≠ 0) :
    LinearIndependent ℝ v := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  -- Take `sliceInner` with `v i` and expand using linearity.
  have hinner :
      sliceInner (n := n) (r := r) (∑ j ∈ s, c j • v j) (v i) = 0 := by
    have := congrArg (fun f => sliceInner (n := n) (r := r) f (v i)) hc
    simpa [sliceInner] using this
  have hexpand :
      sliceInner (n := n) (r := r) (∑ j ∈ s, c j • v j) (v i) =
        ∑ j ∈ s, c j * sliceInner (n := n) (r := r) (v j) (v i) := by
    -- `sliceInner_sum_left` is proved later in this file, so its proof is inlined here.
    unfold sliceInner
    conv_lhs =>
      arg 2
      ext S
      rw [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    ext j
    rw [Finset.mul_sum]
    congr 1
    ext S
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexpand] at hinner
  -- Orthogonality kills all terms except `j = i`.
  have horth : ∀ j ∈ s, j ≠ i →
      sliceInner (n := n) (r := r) (v j) (v i) = 0 := by
    intro j _ hji
    exact h_ortho j i hji
  have hsimpl :
      (∑ j ∈ s, c j * sliceInner (n := n) (r := r) (v j) (v i)) =
        c i * sliceInner (n := n) (r := r) (v i) (v i) := by
    rw [← Finset.add_sum_erase s _ hi]
    have hzero :
        (∑ j ∈ s.erase i, c j * sliceInner (n := n) (r := r) (v j) (v i)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
      rw [horth j hjs hji, mul_zero]
    rw [hzero, add_zero]
  rw [hsimpl] at hinner
  -- Since the self inner product is nonzero, the coefficient must be zero.
  exact (mul_eq_zero.mp hinner).resolve_right (h_self i)

/-! #### Top-set counting and dimension lemmas

These lemmas relate the ballot count of top sets to harmonic-space dimensions.
-/

/-- (Top-set count) The number of top sets of size `d` equals `choose n d - choose n (d-1)`.

This is Filmus Lemma 2.2 (“top set count”), proved via Bertrand's ballot problem in
`Slice.TopSetBallot.card_topSet_eq_choose_sub_choose`.
-/
lemma card_topSet_eq_choose_sub_choose {n d : ℕ} (hdpos : 0 < d) (hd : 2 * d ≤ n) :
    Nat.card (TopSet n d) = Nat.choose n d - Nat.choose n (d - 1) := by
  simpa using Slice.TopSetBallot.card_topSet_eq_choose_sub_choose (n := n) (d := d) hdpos hd

/-- (Dimension match) `finrank(harmonic ∩ pureDegree d)` equals the number of top sets of size `d`.

Proof sketch:
Combine Filmus' dimension formula for `harmonic ∩ pureDegree d` (formalized as
`MultilinearPoly.finrank_harmonic_pureDegree` / `finrank_harmonic_pureDegree`) with the top-set count
`card_topSet_eq_choose_sub_choose`.
-/
lemma finrank_harmonic_inf_pureDegree_eq_card_topSet {n d : ℕ} (hd : 2 * d ≤ n) :
    Module.finrank ℝ ↥(MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.pureDegreeSubmodule n d) =
      Nat.card (TopSet n d) := by
  classical
  cases d with
  | zero =>
    -- LHS: harmonic ∩ pureDegree 0 = pureDegree 0, dimension 1.
    have hH0 :
        (MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.pureDegreeSubmodule n 0) =
          MultilinearPoly.pureDegreeSubmodule n 0 :=
      MultilinearPoly.harmonic_pureDegree_zero n
    have hfin0 : Module.finrank ℝ ↥(MultilinearPoly.pureDegreeSubmodule n 0) = 1 := by
      -- `choose n 0 = 1`
      simpa using (MultilinearPoly.finrank_pureDegreeSubmodule (n := n) (d := 0))
    -- RHS: `TopSet n 0` is a singleton (the empty set).
    have hcard0 : Nat.card (TopSet n 0) = 1 := by
      apply (Nat.card_eq_one_iff_unique).2
      refine ⟨?_, ?_⟩
      · -- Subsingleton: any `TopSet n 0` has `val = ∅`.
        refine ⟨?_⟩
        intro B₁ B₂
        cases B₁ with
        | mk s₁ hs₁ ht₁ =>
          cases B₂ with
          | mk s₂ hs₂ ht₂ =>
            have hs₁' : s₁ = ∅ := Finset.card_eq_zero.mp (by simpa using hs₁)
            have hs₂' : s₂ = ∅ := Finset.card_eq_zero.mp (by simpa using hs₂)
            subst hs₁'
            subst hs₂'
            -- The remaining fields live in `Prop`, so they are proof-irrelevant.
            have hcard : (hs₁ : (∅ : Finset (Fin n)).card = 0) = hs₂ := Subsingleton.elim _ _
            have htop : (ht₁ : IsTopSet n (∅ : Finset (Fin n))) = ht₂ := Subsingleton.elim _ _
            subst hcard
            subst htop
            rfl
      · -- Nonempty: witness `∅`.
        refine ⟨⟨∅, by simp, ?_⟩⟩
        -- `IsTopSet n ∅` is the ballot condition, which holds trivially.
        intro k hk
        simp [prefixCount]
    have hfinrankEq :
        Module.finrank ℝ ↥(MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.pureDegreeSubmodule n 0) =
          Module.finrank ℝ ↥(MultilinearPoly.pureDegreeSubmodule n 0) := by
      simpa using
        (LinearEquiv.finrank_eq
          (LinearEquiv.ofEq
            (MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.pureDegreeSubmodule n 0)
            (MultilinearPoly.pureDegreeSubmodule n 0) hH0))
    calc
      Module.finrank ℝ ↥(MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.pureDegreeSubmodule n 0)
          = Module.finrank ℝ ↥(MultilinearPoly.pureDegreeSubmodule n 0) := hfinrankEq
      _ = 1 := hfin0
      _ = Nat.card (TopSet n 0) := by simp [hcard0]
  | succ d =>
    -- the finrank formula and the top-set count
    have hdn : 2 * (d + 1) ≤ n := by simpa [Nat.succ_eq_add_one] using hd
    have hpos : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    have hfin :
        Module.finrank ℝ ↥(MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.pureDegreeSubmodule n (d + 1)) =
          Nat.choose n (d + 1) - Nat.choose n d := by
      simpa using (MultilinearPoly.finrank_harmonic_pureDegree (n := n) (d := d + 1) hpos hdn)
    have hcard :
        Nat.card (TopSet n (d + 1)) = Nat.choose n (d + 1) - Nat.choose n d := by
      have hdpos' : 0 < d + 1 := Nat.succ_pos _
      simpa [Nat.succ_eq_add_one] using
        card_topSet_eq_choose_sub_choose (n := n) (d := d + 1) hdpos' hdn
    simpa [hcard] using hfin

/-! #### Combinatorial lemmas on `ComponentwiseLT` and `belowSets`

These lemmas establish combinatorial facts about `ComponentwiseLT`, membership
in `belowSets`, and coefficient support for `chiAB` and `chiB`.
-/

lemma componentwiseLT_card_eq {n : ℕ} {A B : Finset (Fin n)} (h : ComponentwiseLT A B) :
    A.card = B.card :=
  h.choose

lemma componentwiseLT_disjoint {n : ℕ} {A B : Finset (Fin n)} (h : ComponentwiseLT A B) :
    Disjoint A B :=
  h.choose_spec.1

lemma componentwiseLT_sortedEltLT {n : ℕ} {A B : Finset (Fin n)} (h : ComponentwiseLT A B) :
    ∀ i : Fin A.card, sortedEltLT A B (componentwiseLT_card_eq h) i = true :=
  h.choose_spec.2

lemma mem_belowSets_iff {n : ℕ} (A B : Finset (Fin n)) :
    A ∈ belowSets (n := n) B ↔ ComponentwiseLT A B := by
  classical
  simp [belowSets]

lemma mem_belowSets_card_eq {n : ℕ} {A B : Finset (Fin n)} (h : A ∈ belowSets (n := n) B) :
    A.card = B.card :=
  componentwiseLT_card_eq ((mem_belowSets_iff (n := n) A B).1 h)

lemma mem_belowSets_disjoint {n : ℕ} {A B : Finset (Fin n)} (h : A ∈ belowSets (n := n) B) :
    Disjoint A B :=
  componentwiseLT_disjoint ((mem_belowSets_iff (n := n) A B).1 h)

/-! #### Prefix-count helper lemmas

These are small combinatorial facts about `prefixCount` that are convenient when translating
ballot/top-set conditions into inequalities about the sorted elements.
-/

lemma two_mul_card_le_of_ballotCondition {n : ℕ} (B : Finset (Fin n))
    (hB : ballotCondition (n := n) B) :
    2 * B.card ≤ n := by
  have h := hB n (le_rfl)
  simpa [Slice.TopSetBallot.prefixCount_eq_card (n := n) (B := B)] using h

lemma exists_disjoint_finsets_card_eq_of_two_mul_le {n s : ℕ} (hs : 2 * s ≤ n) :
    ∃ A B : Finset (Fin n), A.card = s ∧ B.card = s ∧ Disjoint A B := by
  classical
  have hs_le_n : s ≤ n := by
    have : s ≤ 2 * s := Nat.le_mul_of_pos_left s (by decide : 0 < 2)
    exact le_trans this hs
  have hs2 : s + s ≤ n := by
    simpa [Nat.two_mul] using hs
  let A : Finset (Fin n) :=
    Finset.image (Fin.castLE hs_le_n) (Finset.univ : Finset (Fin s))
  let shift : Fin s → Fin n :=
    fun i =>
      ⟨i.1 + s, Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.2 s) hs2⟩
  let B : Finset (Fin n) := Finset.image shift (Finset.univ : Finset (Fin s))
  refine ⟨A, B, ?_, ?_, ?_⟩
  · -- `A.card = s`.
    have hinj : Function.Injective (Fin.castLE hs_le_n) := Fin.castLE_injective hs_le_n
    simpa [A] using
      (Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin s)))
        (f := Fin.castLE hs_le_n) hinj)
  · -- `B.card = s`.
    have hinj : Function.Injective shift := by
      intro i j hij
      apply Fin.ext
      have hval : i.1 + s = j.1 + s := congrArg Fin.val hij
      exact Nat.add_right_cancel hval
    simpa [B] using
      (Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin s))) (f := shift) hinj)
  · -- `Disjoint A B`.
    refine Finset.disjoint_left.2 ?_
    intro x hxA hxB
    rcases Finset.mem_image.1 hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hxB with ⟨j, _, hj⟩
    have hjv : (Fin.castLE hs_le_n i).1 = (shift j).1 := by
      simpa using congrArg Fin.val hj.symm
    have hlt : (Fin.castLE hs_le_n i).1 < s := i.2
    have hge : s ≤ (shift j).1 := Nat.le_add_left s j.1
    exact (Nat.not_lt_of_ge (hjv ▸ hge)) hlt

lemma card_univ_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => i.val < k)).card = k := by
  classical
  -- The elements of `Fin n` with value `< k` are exactly the image of `Fin.castLE hk`.
  have hset :
      (Finset.univ.filter (fun i : Fin n => i.val < k)) =
        Finset.image (Fin.castLE hk) (Finset.univ : Finset (Fin k)) := by
    ext i
    constructor
    · intro hi
      have hi' : i.val < k := by
        simpa [Finset.mem_filter] using hi
      refine Finset.mem_image.2 ?_
      refine ⟨⟨i.val, hi'⟩, by simp, ?_⟩
      apply Fin.ext
      simp
    · intro hi
      rcases Finset.mem_image.1 hi with ⟨j, _, rfl⟩
      simp [Finset.mem_filter, j.isLt]
  rw [hset]
  have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  have hcard :
      (Finset.image (Fin.castLE hk) (Finset.univ : Finset (Fin k))).card =
        (Finset.univ : Finset (Fin k)).card :=
    Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin k))) (f := Fin.castLE hk) hinj
  simpa using hcard

lemma prefixCount_le {n : ℕ} (B : Finset (Fin n)) (k : ℕ) (hk : k ≤ n) :
    prefixCount B k ≤ k := by
  classical
  -- `B.filter (·.val < k)` is a subset of the full set of values `< k`.
  have hsubset :
      B.filter (fun i : Fin n => i.val < k) ⊆
        (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => i.val < k) := by
    intro i hi
    have hiB : i ∈ B := (Finset.mem_filter.1 hi).1
    have hik : i.val < k := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨by simp, hik⟩
  have hcard := Finset.card_le_card hsubset
  simpa [prefixCount, card_univ_filter_val_lt (n := n) (k := k) hk] using hcard

lemma prefixCount_compl_eq {n : ℕ} (B : Finset (Fin n)) (k : ℕ) (hk : k ≤ n) :
    prefixCount (Bᶜ) k = k - prefixCount B k := by
  classical
  let s : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => i.val < k)
  have hs_card : s.card = k := by
    simpa [s] using card_univ_filter_val_lt (n := n) (k := k) hk
  have hsum :
      (B.filter (fun i : Fin n => i.val < k)).card +
        ((Bᶜ).filter (fun i : Fin n => i.val < k)).card = k := by
    -- Partition `s` into elements in `B` and not in `B`.
    have hcard :=
      Finset.card_filter_add_card_filter_not (s := s) (p := fun i : Fin n => i ∈ B)
    have hB :
        s.filter (fun i : Fin n => i ∈ B) = B.filter (fun i : Fin n => i.val < k) := by
      ext i
      simp [s, and_comm]
    have hBc :
        s.filter (fun i : Fin n => ¬ i ∈ B) = (Bᶜ).filter (fun i : Fin n => i.val < k) := by
      ext i
      simp [s, and_comm]
    simpa [hs_card, hB, hBc, s] using hcard
  have hle : prefixCount B k ≤ k := prefixCount_le (n := n) (B := B) k hk
  have hsum' : prefixCount B k + prefixCount (Bᶜ) k = k := by
    simpa [prefixCount] using hsum
  have hcancel :
      prefixCount B k + prefixCount (Bᶜ) k =
        prefixCount B k + (k - prefixCount B k) := by
    -- Both sides equal `k`.
    calc
      prefixCount B k + prefixCount (Bᶜ) k = k := hsum'
      _ = prefixCount B k + (k - prefixCount B k) := (Nat.add_sub_of_le hle).symm
  exact Nat.add_left_cancel hcancel

lemma TopSet.two_mul_card_le {n d : ℕ} (B : TopSet n d) : 2 * d ≤ n := by
  have hB : ballotCondition (n := n) B.val := by
    simpa [IsTopSet] using B.isTop
  have h := two_mul_card_le_of_ballotCondition (n := n) (B := B.val) hB
  simpa [B.card_eq] using h

@[simp]
lemma TopSet.card_compl {n d : ℕ} (B : TopSet n d) : B.valᶜ.card = n - d := by
  classical
  simpa [B.card_eq] using (Finset.card_compl (s := B.val))

lemma TopSet.le_card_compl {n d : ℕ} (B : TopSet n d) : d ≤ B.valᶜ.card := by
  have hd : d ≤ n - d := by
    have : d + d ≤ n := by
      simpa [Nat.two_mul] using (TopSet.two_mul_card_le (B := B))
    exact Nat.le_sub_of_add_le this
  simpa [TopSet.card_compl (B := B)] using hd

/-! #### A canonical “below” witness

If `2*d ≤ n`, there are at least `d` elements outside a `d`-subset `B`. A canonical choice
of a `d`-subset disjoint from `B` is: take the first `d` elements of `Bᶜ` in increasing order.
For a top set `B`, `exists_mem_belowSets_of_ballotCondition` below shows that this witness
satisfies `ComponentwiseLT`.
-/

/-- The set of the `d` smallest elements of `Bᶜ`. -/
noncomputable def belowWitness {n : ℕ} (B : Finset (Fin n)) (d : ℕ) (hd : d ≤ (Bᶜ).card) :
    Finset (Fin n) :=
  Finset.image ((Bᶜ).orderEmbOfCardLe hd) (Finset.univ : Finset (Fin d))

lemma belowWitness_card {n : ℕ} (B : Finset (Fin n)) (d : ℕ) (hd : d ≤ (Bᶜ).card) :
    (belowWitness (n := n) B d hd).card = d := by
  classical
  have hinj : Function.Injective ((Bᶜ).orderEmbOfCardLe hd) :=
    ((Bᶜ).orderEmbOfCardLe hd).injective
  unfold belowWitness
  simp [Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin d)))
    (f := (Bᶜ).orderEmbOfCardLe hd) hinj]

lemma belowWitness_subset_compl {n : ℕ} (B : Finset (Fin n)) (d : ℕ) (hd : d ≤ (Bᶜ).card) :
    belowWitness (n := n) B d hd ⊆ Bᶜ := by
  classical
  intro x hx
  unfold belowWitness at hx
  rcases Finset.mem_image.1 hx with ⟨i, _hi, rfl⟩
  simpa using Finset.orderEmbOfCardLe_mem (s := (Bᶜ)) (h := hd) i

lemma belowWitness_disjoint {n : ℕ} (B : Finset (Fin n)) (d : ℕ) (hd : d ≤ (Bᶜ).card) :
    Disjoint (belowWitness (n := n) B d hd) B := by
  classical
  refine Finset.disjoint_left.2 ?_
  intro x hxA hxB
  have hxC : x ∈ Bᶜ := belowWitness_subset_compl (n := n) (B := B) (d := d) hd hxA
  exact (Finset.mem_compl.1 hxC) hxB

/-! #### Order-statistic lemmas for `Finset.orderEmbOfFin` (specialized to `Fin n`)

These are convenience lemmas for reasoning about the `i`-th smallest element of a finset.
-/

lemma filter_lt_orderEmbOfFin_eq_image_Iio {n k : ℕ} (s : Finset (Fin n)) (h : s.card = k)
    (i : Fin k) :
    s.filter (fun x => x < s.orderEmbOfFin h i) =
      Finset.image (s.orderEmbOfFin h) (Finset.Iio i) := by
  classical
  ext x
  constructor
  · intro hx
    have hxS : x ∈ s := (Finset.mem_filter.1 hx).1
    have hxlt : x < s.orderEmbOfFin h i := (Finset.mem_filter.1 hx).2
    -- Pick the unique index `j` with `orderEmbOfFin j = x`.
    have hxRange : x ∈ Set.range (s.orderEmbOfFin h) := by
      simpa [Finset.range_orderEmbOfFin] using hxS
    rcases hxRange with ⟨j, rfl⟩
    -- Since `orderEmbOfFin` is strict monotone, `j < i`.
    have hj : j < i := by
      exact (s.orderEmbOfFin h).lt_iff_lt.1 hxlt
    refine Finset.mem_image.2 ?_
    refine ⟨j, ?_, rfl⟩
    simpa using (Finset.mem_Iio.2 hj)
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
    have hj' : j < i := by
      simpa using (Finset.mem_Iio.1 hj)
    refine Finset.mem_filter.2 ?_
    constructor
    · -- Image lies in `s`.
      simp only [Finset.orderEmbOfFin_mem]
    · -- Strict monotonicity gives `f j < f i`.
      exact (s.orderEmbOfFin h).strictMono hj'

lemma card_filter_lt_orderEmbOfFin {n k : ℕ} (s : Finset (Fin n)) (h : s.card = k) (i : Fin k) :
    (s.filter (fun x => x < s.orderEmbOfFin h i)).card = (i : ℕ) := by
  classical
  rw [filter_lt_orderEmbOfFin_eq_image_Iio (n := n) (s := s) (k := k) h i]
  have hinj : Function.Injective (s.orderEmbOfFin h) := (s.orderEmbOfFin h).injective
  rw [Finset.card_image_of_injective (s := Finset.Iio i) (f := s.orderEmbOfFin h) hinj]
  simp

/-! #### Existence of `A < B` from the ballot condition

This connects the ballot/top-set definition to the `ComponentwiseLT` relation used in
the Young-basis construction.

The main lemma is `exists_mem_belowSets_of_ballotCondition`, which constructs a witness `A` using
the first `|B|` elements of `Bᶜ` and proves `A < B` from the ballot condition.
-/

lemma card_le_card_compl_of_ballotCondition {n : ℕ} (B : Finset (Fin n))
    (hB : ballotCondition (n := n) B) :
    B.card ≤ Bᶜ.card := by
  have h2 : 2 * B.card ≤ n := two_mul_card_le_of_ballotCondition (n := n) (B := B) hB
  have hcardC : Bᶜ.card = n - B.card := by
    simpa using (Finset.card_compl (s := B))
  have hle : B.card ≤ n - B.card := by
    have : B.card + B.card ≤ n := by
      simpa [Nat.two_mul] using h2
    exact Nat.le_sub_of_add_le this
  simpa [hcardC] using hle

lemma compl_orderEmbOfCardLe_lt_orderEmbOfFin_of_ballotCondition {n : ℕ} (B : Finset (Fin n))
    (hB : ballotCondition (n := n) B) :
    let d := B.card
    let hd : d ≤ (Bᶜ).card := card_le_card_compl_of_ballotCondition (n := n) B hB
    ∀ i : Fin d,
      (Bᶜ).orderEmbOfCardLe hd i < B.orderEmbOfFin (by simp [d]) i := by
  classical
  intro d hd i
  let b : Fin n := B.orderEmbOfFin (by simp [d]) i
  let k : ℕ := b.1 + 1
  have hk : k ≤ n := Nat.succ_le_of_lt b.2

  -- Lower bound: `prefixCount B k ≥ i+1` by exhibiting `i+1` elements of `B` below `k`.
  have hpcB_ge : (i : ℕ) + 1 ≤ prefixCount B k := by
    -- Use the image of `Iic i` under the increasing enumeration of `B`.
    let f : Fin d ↪o Fin n := B.orderEmbOfFin (by simp [d])
    let t : Finset (Fin n) := Finset.image f (Finset.Iic i)
    have ht_subset : t ⊆ B.filter (fun x : Fin n => x.1 < k) := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
      have hjle : j ≤ i := by
        simpa using (Finset.mem_Iic.1 hj)
      have hf_le : f j ≤ f i := f.monotone hjle
      have hf_le' : (f j : ℕ) ≤ (f i : ℕ) := (Fin.le_def).1 hf_le
      refine Finset.mem_filter.2 ?_
      constructor
      · -- image lies in `B`
        simp [f]
      · -- and is below `k = b+1`
        have : (f j : ℕ) < (f i : ℕ) + 1 := Nat.lt_succ_of_le hf_le'
        simpa [b, k, f] using this
    have ht_card : t.card = (i : ℕ) + 1 := by
      have hinj : Function.Injective f := f.injective
      rw [Finset.card_image_of_injective (s := Finset.Iic i) (f := f) hinj]
      simp
    have ht_le : t.card ≤ (B.filter (fun x : Fin n => x.1 < k)).card := Finset.card_le_card ht_subset
    have : (i : ℕ) + 1 ≤ (B.filter (fun x : Fin n => x.1 < k)).card := by
      simpa [ht_card] using ht_le
    simpa [prefixCount] using this

  -- Ballot condition gives `prefixCount B k ≤ prefixCount (Bᶜ) k`.
  have hpcB_le : prefixCount B k ≤ prefixCount (Bᶜ) k := by
    have hbal := hB k hk
    have : prefixCount B k + prefixCount B k ≤ k := by
      simpa [Nat.two_mul] using hbal
    have hle : prefixCount B k ≤ k - prefixCount B k := Nat.le_sub_of_add_le this
    have hcompl : prefixCount (Bᶜ) k = k - prefixCount B k := prefixCount_compl_eq (n := n) (B := B) k hk
    simpa [hcompl] using hle

  have hpcC_ge : (i : ℕ) + 1 ≤ prefixCount (Bᶜ) k := le_trans hpcB_ge hpcB_le

  -- Convert the complement prefix-count bound into a bound on `{x ∈ Bᶜ | x < b}`.
  have hfilterC_ge : (i : ℕ) + 1 ≤ ((Bᶜ).filter (fun x : Fin n => x < b)).card := by
    have hb_mem : b ∈ B := Finset.orderEmbOfFin_mem B (by simp [d]) i
    have hEq :
        (Bᶜ).filter (fun x : Fin n => x < b) =
          (Bᶜ).filter (fun x : Fin n => x.1 < k) := by
      ext x
      constructor
      · intro hx
        have hxmemC : x ∈ Bᶜ := (Finset.mem_filter.1 hx).1
        have hxlt : x < b := (Finset.mem_filter.1 hx).2
        refine Finset.mem_filter.2 ?_
        constructor
        · exact hxmemC
        · have : (x : ℕ) < (b : ℕ) + 1 := Nat.lt_succ_of_lt ((Fin.lt_def).1 hxlt)
          simpa [k] using this
      · intro hx
        have hxmemC : x ∈ Bᶜ := (Finset.mem_filter.1 hx).1
        have hxlt : (x : ℕ) < (b : ℕ) + 1 := (Finset.mem_filter.1 hx).2
        have hxle : (x : ℕ) ≤ (b : ℕ) := Nat.le_of_lt_succ hxlt
        have hxle' : x ≤ b := (Fin.le_def).2 hxle
        have hxne : x ≠ b := by
          intro hxb
          have : b ∈ Bᶜ := by simpa [hxb] using hxmemC
          exact (Finset.mem_compl.1 this) hb_mem
        have hxlt' : x < b := lt_of_le_of_ne hxle' hxne
        refine Finset.mem_filter.2 ?_
        constructor
        · exact hxmemC
        · exact hxlt'
    simpa [prefixCount, hEq] using hpcC_ge

  -- The `i`-th element of `Bᶜ` (in the global order) cannot be ≥ `b`, or else there would be
  -- at most `i` elements of `Bᶜ` below `b`, contradicting `hfilterC_ge`.
  let iC : Fin (Bᶜ).card := Fin.castLE hd i
  have hiC : ((Bᶜ).orderEmbOfCardLe hd i) = (Bᶜ).orderEmbOfFin rfl iC := by
    -- `orderEmbOfCardLe` is `Fin.castLEOrderEmb` composed with `orderEmbOfFin`.
    simp [Finset.orderEmbOfCardLe, iC]
  have hcard_lt_a :
      ((Bᶜ).filter (fun x : Fin n => x < (Bᶜ).orderEmbOfFin rfl iC)).card = (i : ℕ) := by
    simpa [iC] using card_filter_lt_orderEmbOfFin (n := n) (s := Bᶜ) (k := (Bᶜ).card) rfl iC

  have : (Bᶜ).orderEmbOfFin rfl iC < b := by
    by_contra hnot
    have hle : b ≤ (Bᶜ).orderEmbOfFin rfl iC := le_of_not_gt hnot
    have hsubset :
        (Bᶜ).filter (fun x : Fin n => x < b) ⊆
          (Bᶜ).filter (fun x : Fin n => x < (Bᶜ).orderEmbOfFin rfl iC) := by
      intro x hx
      have hxlt : x < b := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ?_
      constructor
      · exact (Finset.mem_filter.1 hx).1
      · exact lt_of_lt_of_le hxlt hle
    have hcard_le :
        ((Bᶜ).filter (fun x : Fin n => x < b)).card ≤
          ((Bᶜ).filter (fun x : Fin n => x < (Bᶜ).orderEmbOfFin rfl iC)).card :=
      Finset.card_le_card hsubset
    have : (i : ℕ) + 1 ≤ (i : ℕ) := by
      have := le_trans hfilterC_ge hcard_le
      simp only [hcard_lt_a, add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero] at this
    exact Nat.not_succ_le_self (i : ℕ) this
  simpa [hiC, b] using this

/-- Every set `B` satisfying the ballot condition has some `A < B`; the witness is
`belowWitness B |B|`, the `|B|` smallest elements of `Bᶜ`. -/
lemma exists_mem_belowSets_of_ballotCondition {n : ℕ} (B : Finset (Fin n))
    (hB : ballotCondition (n := n) B) :
    ∃ A : Finset (Fin n), A ∈ belowSets (n := n) B := by
  classical
  let d := B.card
  let hd : d ≤ (Bᶜ).card := card_le_card_compl_of_ballotCondition (n := n) B hB
  let A : Finset (Fin n) := belowWitness (n := n) B d hd
  have hAcard : A.card = d := belowWitness_card (n := n) (B := B) (d := d) hd
  have hdisj : Disjoint A B := belowWitness_disjoint (n := n) (B := B) (d := d) hd
  have hcardAB : A.card = B.card := by simp [A, d, hAcard]
  have hsorted : ∀ i : Fin A.card, sortedEltLT A B hcardAB i = true := by
    intro i
    let i' : Fin d := ⟨(i : ℕ), by simpa [hAcard, d] using i.2⟩
    have hA_i :
        A.orderEmbOfFin rfl i = (Bᶜ).orderEmbOfCardLe hd i' := by
      -- `A` is the image of the first `d` elements of `Bᶜ`, so its increasing enumeration agrees.
      have hmem : ∀ j : Fin d, (Bᶜ).orderEmbOfCardLe hd j ∈ A := by
        intro j
        unfold A belowWitness
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have huniq := (Finset.orderEmbOfFin_unique' (s := A) (k := d) hAcard (f := (Bᶜ).orderEmbOfCardLe hd) hmem)
      have hEqIdx :
          A.orderEmbOfFin rfl i = A.orderEmbOfFin hAcard i' := by
        have : (i : ℕ) = (i' : ℕ) := rfl
        exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := A) (i := i) (j := i') (h := rfl) (h' := hAcard)).2 this
      have : A.orderEmbOfFin hAcard i' = (Bᶜ).orderEmbOfCardLe hd i' := by
        simpa using congrArg (fun g => g i') huniq.symm
      simpa [hEqIdx] using this
    have hB_i :
        B.orderEmbOfFin hcardAB.symm i = B.orderEmbOfFin (by simp [d]) i' := by
      have : (i : ℕ) = (i' : ℕ) := rfl
      exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := B) (i := i) (j := i') (h := hcardAB.symm) (h' := by simp [d])).2 this
    have hlt :
        A.orderEmbOfFin rfl i < B.orderEmbOfFin hcardAB.symm i := by
      have hlt' :
          (Bᶜ).orderEmbOfCardLe hd i' < B.orderEmbOfFin (by simp [d]) i' :=
        compl_orderEmbOfCardLe_lt_orderEmbOfFin_of_ballotCondition (n := n) (B := B) hB i'
      simpa [hA_i, hB_i]
    simpa [sortedEltLT, Finset.orderEmbOfFin_apply, Fin.getElem_fin] using hlt
  have hComp : ComponentwiseLT A B := ⟨hcardAB, hdisj, hsorted⟩
  refine ⟨A, ?_⟩
  simpa [mem_belowSets_iff (n := n) A B] using hComp

lemma chiAB_coeff_eq_zero_of_card_ne {n : ℕ} {A B S : Finset (Fin n)} (hcard : A.card ≠ B.card) :
    chiAB_coeff (n := n) A B S = 0 := by
  classical
  simp [chiAB_coeff, hcard]

lemma chiAB_coeff_eq_zero_of_not_disjoint {n : ℕ} {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    (hnd : ¬ Disjoint A B) :
    chiAB_coeff (n := n) A B S = 0 := by
  classical
  simp [chiAB_coeff, hcard, hnd]

lemma chiAB_coeff_eq_zero_of_not_subset {n : ℕ} {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    (hdis : Disjoint A B) (hsub : ¬ S ⊆ A ∪ B) :
    chiAB_coeff (n := n) A B S = 0 := by
  classical
  simp [chiAB_coeff, hcard, hdis, hsub]

/-- Explicit coefficient formula for `chiAB`: either `|A| = |B|`, `A` and `B` are disjoint,
`S ⊆ A ∪ B` has `|A|` elements and picks exactly one element of each pair `(a_i, b_i)`
(`picksOneOfPair`), and the coefficient is the sign `(-1)^(|B| - |S ∩ A|)`; or the coefficient
is `0`. -/
lemma chiAB_coeff_eq_sign_iff {n : ℕ} (A B S : Finset (Fin n)) :
    (∃ h : A.card = B.card,
        (Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = A.card ∧
          (∀ i : Fin A.card, picksOneOfPair (n := n) A B S h i = true)) ∧
        chiAB_coeff (n := n) A B S = (-1 : ℝ) ^ (B.card - (S ∩ A).card)) ∨
      chiAB_coeff (n := n) A B S = 0 := by
  classical
  by_cases hcard : A.card = B.card
  · by_cases hcond :
        Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = A.card ∧
          (∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true)
    · left
      refine ⟨hcard, hcond, ?_⟩
      simp [chiAB_coeff, hcard, hcond]
    · right
      -- `simp` will often rewrite `S.card = A.card` into `S.card = B.card` using `hcard`,
      -- so we provide a negated condition in that rewritten form.
      have hcond' :
          ¬ (Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
              (∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true)) := by
        intro h
        refine hcond ?_
        rcases h with ⟨hdis, hsub, hScard, hall⟩
        refine ⟨hdis, hsub, ?_, hall⟩
        simpa [hcard] using hScard
      simp [chiAB_coeff, hcard, hcond']
  · right
    simp [chiAB_coeff, hcard]

lemma chiAB_coeff_eq_sign_of_chiABCond {n : ℕ} (A B S : Finset (Fin n)) (hcard : A.card = B.card)
    (hcond : chiABCond (n := n) A B hcard S) :
    chiAB_coeff (n := n) A B S = (-1 : ℝ) ^ (B.card - (S ∩ A).card) := by
  classical
  -- Unpack `chiAB_coeff_eq_sign_iff`; the `chiABCond` hypothesis rules out the zero case.
  rcases chiAB_coeff_eq_sign_iff (n := n) (A := A) (B := B) (S := S) with h | h
  · rcases h with ⟨hcard', hcond', hcoeff⟩
    -- `chiABCond` fixes the same condition as `hcond'`, so coefficients match.
    have hcard'' : hcard' = hcard := by
      exact Subsingleton.elim _ _
    simpa [hcard''] using hcoeff
  · -- zero case: impossible, since under `chiABCond` the coefficient `chiAB_coeff` is a sign
    exfalso
    have hdisj : Disjoint A B := hcond.1
    have hsub : S ⊆ A ∪ B := hcond.2.1
    have hcardS : S.card = B.card := hcond.2.2.1
    have hcardS' : S.card = A.card := by
      simpa [hcard] using hcardS
    have hpick : ∀ i : Fin A.card, picksOneOfPair (n := n) A B S hcard i = true := hcond.2.2.2
    have : chiAB_coeff (n := n) A B S =
        (-1 : ℝ) ^ (B.card - (S ∩ A).card) := by
      simp [chiAB_coeff, hcard, hdisj, hsub, hcardS', hpick]
    have hzero : (-1 : ℝ) ^ (B.card - (S ∩ A).card) = 0 := by
      calc
        (-1 : ℝ) ^ (B.card - (S ∩ A).card) = chiAB_coeff (n := n) A B S := by
          simpa using this.symm
        _ = 0 := h
    have hne : (-1 : ℝ) ^ (B.card - (S ∩ A).card) ≠ 0 := by
      rcases neg_one_pow_eq_or ℝ (B.card - (S ∩ A).card) with h1 | h1 <;> simp [h1]
    exact hne hzero

/-!
### Coefficient computations for `chiAB` and `chiB`

These are the basic “triangularity” facts used downstream:

* For `A < B`, the coefficient of `chiAB A B` on the monomial `x_A` is `1`.
* Consequently, for `A < B`, the coefficient of `chiB B` on `x_A` is `1` as well
  (all other summands are forced to be `0` by disjointness + cardinality).

They are also useful for proving non-vanishing of restrictions by evaluating on slice points
disjoint from `B`.
-/

lemma chiAB_coeff_self_of_disjoint {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdis : Disjoint A B) :
    chiAB_coeff (n := n) A B A = 1 := by
  classical
  have hall : ∀ i : Fin A.card, picksOneOfPair (n := n) A B A hcard i = true := by
    intro i
    have ha : A.orderEmbOfFin rfl i ∈ A := by
      simp
    have hb : B.orderEmbOfFin hcard.symm i ∈ B := by
      simp
    have hbnot : B.orderEmbOfFin hcard.symm i ∉ A := by
      exact (Finset.disjoint_right.mp hdis) hb
    -- The paired `a` is in `A` and the paired `b` is not, so `Xor` holds.
    have hx :
        Xor (A.orderEmbOfFin rfl i ∈ A) (B.orderEmbOfFin hcard.symm i ∈ A) := by
      left
      exact ⟨ha, hbnot⟩
    exact (picksOneOfPair_eq_true_iff (n := n) A B A hcard i).2 hx
  have hcond :
      Disjoint A B ∧ A ⊆ A ∪ B ∧ A.card = A.card ∧
        (∀ i : Fin A.card, picksOneOfPair (n := n) A B A hcard i = true) := by
    refine ⟨hdis, Finset.subset_union_left, rfl, hall⟩
  simp [chiAB_coeff, hcard, hcond]

/-- For `A < B`, the coefficient of `chiB B` at the monomial `x_A` is `1`. -/
lemma chiB_coeff_eq_one_of_mem_belowSets {n d : ℕ} (B : TopSet n d) {A : Finset (Fin n)}
    (hA : A ∈ belowSets (n := n) B.val) :
    (chiB B).coeff A = 1 := by
  classical
  -- `chiB B = ∑_{A' < B} chiAB A' B`, and the coefficient at `A` comes only from the `A`-summand.
  unfold chiB
  simp only [MultilinearPoly.coeff_sum]
  have hcardA : A.card = B.val.card := mem_belowSets_card_eq (n := n) (A := A) (B := B.val) hA
  have hdisA : Disjoint A B.val := mem_belowSets_disjoint (n := n) (A := A) (B := B.val) hA
  have hsum :
      (∑ A' ∈ belowSets (n := n) B.val, (chiAB A' B.val).coeff A) =
        (chiAB A B.val).coeff A := by
    classical
    refine Finset.sum_eq_single A ?_ ?_
    · intro A' hA' hne
      have hcardA' :
          A'.card = B.val.card :=
        mem_belowSets_card_eq (n := n) (A := A') (B := B.val) hA'
      have hdisA' : Disjoint A' B.val :=
        mem_belowSets_disjoint (n := n) (A := A') (B := B.val) hA'
      have hsub : ¬ A ⊆ A' ∪ B.val := by
        intro hsub
        have hAA' : A ⊆ A' := by
          intro x hx
          have hx' : x ∈ A' ∪ B.val := hsub hx
          rcases Finset.mem_union.mp hx' with hxA' | hxB
          · exact hxA'
          · exact False.elim ((Finset.disjoint_left.mp hdisA) hx hxB)
        have hEq : A = A' := by
          apply Finset.eq_of_subset_of_card_le hAA'
          have : A'.card ≤ A.card := by
            simp [hcardA, hcardA']
          exact this
        exact hne hEq.symm
      exact chiAB_coeff_eq_zero_of_not_subset (n := n) (A := A') (B := B.val) (S := A)
        (hcard := hcardA') (hdis := hdisA') hsub
    · intro hnot
      exfalso
      exact hnot hA
  -- Reduce to the diagonal term.
  rw [hsum]
  -- And compute it as `1`.
  have hdiag :
      chiAB_coeff (n := n) A B.val A = (1 : ℝ) :=
    chiAB_coeff_self_of_disjoint (n := n) A B.val hcardA hdisA
  simp [chiAB, hdiag]

/-- On the slice of size `r`, a pure-degree-`r` polynomial restricts to its coefficient function.

Concretely: if `p` has pure degree `r`, then for any `S : Slice n r`,
`restrictSlice p S = p.coeff S.1`.
-/
lemma restrictSlice_eq_coeff_of_hasPureDegree {n r : ℕ} (p : MultilinearPoly n)
    (hpure : MultilinearPoly.hasPureDegree (n := n) p r) (S : Slice n r) :
    restrictSlice (n := n) (r := r) p S = p.coeff S.1 := by
  classical
  -- Expand evaluation on an indicator vector as a subset-sum of coefficients.
  simp [restrictSlice, MultilinearPoly.eval_indicatorVec]
  -- In a pure-degree-`r` polynomial, only the subset `S.1` itself can contribute.
  have hsingle : (∑ U ∈ S.1.powerset, p.coeff U) = p.coeff S.1 := by
    refine Finset.sum_eq_single S.1 ?_ ?_
    · intro U hU hUne
      have hsub : U ⊆ S.1 := (Finset.mem_powerset.mp hU)
      have hssub : U ⊂ S.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hUne⟩
      have hcard_lt : U.card < r := by
        -- strict subset implies strict inequality of cardinalities
        have : U.card < S.1.card := Finset.card_lt_card hssub
        simpa [S.2] using this
      have hcard_ne : U.card ≠ r := ne_of_lt hcard_lt
      exact hpure U hcard_ne
    · intro hnot
      have : S.1 ∈ S.1.powerset := by
        simp [Finset.mem_powerset]
      exact (hnot this).elim
  simp [hsingle]

/-- If `p` has pure degree `d` and `r < d`, then `p` restricts to `0` on `Slice n r`. -/
lemma restrictSlice_eq_zero_of_hasPureDegree_of_lt {n r d : ℕ} (p : MultilinearPoly n)
    (hpure : MultilinearPoly.hasPureDegree (n := n) p d) (hrd : r < d) :
    restrictSlice (n := n) (r := r) p = 0 := by
  classical
  ext S
  simp [restrictSlice, MultilinearPoly.eval_indicatorVec]
  refine Finset.sum_eq_zero ?_
  intro U hU
  have hsub : U ⊆ S.1 := (Finset.mem_powerset.mp hU)
  have hcard_le : U.card ≤ r := by
    have : U.card ≤ S.1.card := Finset.card_le_card hsub
    simpa [S.2] using this
  have hcard_ne : U.card ≠ d := by
    exact ne_of_lt (lt_of_le_of_lt hcard_le hrd)
  simp [hpure U hcard_ne]

/-! #### Concrete nonvanishing consequences (assuming `A < B`)

These lemmas are useful for turning an explicit `A ∈ belowSets B` witness into a nonvanishing
statement about `χ_B` or its restriction to a slice.
-/

/-- A top set with some `A < B` has `chiB B ≠ 0`. -/
lemma chiB_ne_zero_of_mem_belowSets {n d : ℕ} (B : TopSet n d) {A : Finset (Fin n)}
    (hA : A ∈ belowSets (n := n) B.val) :
    chiB B ≠ 0 := by
  classical
  intro h0
  have hcoeff : (chiB B).coeff A = 0 := by
    simp [h0]
  have hcoeff' : (chiB B).coeff A = 1 := chiB_coeff_eq_one_of_mem_belowSets (n := n) (d := d) B hA
  have h' := hcoeff
  rw [hcoeff'] at h'
  exact one_ne_zero h'

lemma restrictSlice_chiB_apply_eq_one_of_mem_belowSets {n d : ℕ} (B : TopSet n d) {A : Finset (Fin n)}
    (hA : A ∈ belowSets (n := n) B.val) :
    let S : Slice n d := ⟨A, by
      have hcardA : A.card = B.val.card := mem_belowSets_card_eq (n := n) (A := A) (B := B.val) hA
      simpa [B.card_eq] using hcardA⟩
    restrictSlice (n := n) (r := d) (chiB B) S = 1 := by
  classical
  intro S
  have hpure : MultilinearPoly.hasPureDegree (chiB B) d := chiB_hasPureDegree (n := n) (d := d) B
  have hcoeff : (chiB B).coeff A = 1 :=
    chiB_coeff_eq_one_of_mem_belowSets (n := n) (d := d) B hA
  -- `S.1 = A` by construction.
  have hrestr :
      restrictSlice (n := n) (r := d) (chiB B) S = (chiB B).coeff A := by
    -- `restrictSlice` of a pure-degree polynomial equals the coefficient at the slice set.
    simpa [S] using
      (restrictSlice_eq_coeff_of_hasPureDegree (n := n) (r := d) (p := chiB B) hpure S)
  simp [hrestr, hcoeff]

/-- If `A < B`, the restriction of `chiB B` to the slice of size `|B|` is nonzero (it takes the
value `1` at `A`). -/
lemma restrictSlice_chiB_ne_zero_of_mem_belowSets {n d : ℕ} (B : TopSet n d) {A : Finset (Fin n)}
    (hA : A ∈ belowSets (n := n) B.val) :
    restrictSlice (n := n) (r := d) (chiB B) ≠ 0 := by
  classical
  let S : Slice n d := ⟨A, by
    have hcardA : A.card = B.val.card := mem_belowSets_card_eq (n := n) (A := A) (B := B.val) hA
    simpa [B.card_eq] using hcardA⟩
  have hval : restrictSlice (n := n) (r := d) (chiB B) S = 1 :=
    (restrictSlice_chiB_apply_eq_one_of_mem_belowSets (n := n) (d := d) B hA)
  intro h0
  have : (restrictSlice (n := n) (r := d) (chiB B) S) = 0 := by
    simp [S, h0]
  have h' := this
  rw [hval] at h'
  exact one_ne_zero h'

/-- Decomposition into pure degrees: a polynomial of degree at most `d` is a sum `∑_{e ≤ d} q e`
with `q e` of pure degree `e`.

Here `q e` keeps the coefficients of `p` on sets of size `e` and zeroes the rest. This reduces
"degree ≤ d" statements to statements about each pure degree.
-/
lemma exists_sum_pureDegree_of_hasDegreeAtMost {n d : ℕ} (p : MultilinearPoly n)
    (hp : p.hasDegreeAtMost d) :
    ∃ (q : Fin (d + 1) → MultilinearPoly n),
      (∀ e, q e ∈ MultilinearPoly.pureDegreeSubmodule n e.1) ∧
      p = ∑ e, q e := by
  -- Define q e as the degree-e projection of p
  let q : Fin (d + 1) → MultilinearPoly n := fun e =>
    ⟨fun S => if S.card = e.val then p.coeff S else 0⟩
  use q
  constructor
  · -- Each q e has pure degree e.val
    intro e S hS
    simp only [q]
    simp [hS]
  · -- p = ∑ e, q e (coefficientwise)
    ext S
    simp only [q]
    rw [MultilinearPoly.coeff_sum]
    by_cases hSd : d < S.card
    · -- S.card > d: p.coeff S = 0 by hp, and all terms vanish
      have hp_zero : p.coeff S = 0 := hp S hSd
      simp only [hp_zero]
      symm
      apply Finset.sum_eq_zero
      intro e _
      simp
    · -- S.card ≤ d: exactly one term survives
      push Not at hSd
      have hS_fin : S.card < d + 1 := Nat.lt_succ_of_le hSd
      let e₀ : Fin (d + 1) := ⟨S.card, hS_fin⟩
      have hsum : ∑ e : Fin (d + 1), (if S.card = e.val then p.coeff S else 0) = p.coeff S := by
        rw [Finset.sum_eq_single e₀]
        · simp [e₀]
        · intro e _ hne
          have hne' : S.card ≠ e.val := by
            intro heq
            apply hne
            apply Fin.ext
            simp [e₀, heq]
          simp [hne']
        · intro habs
          exfalso
          exact habs (Finset.mem_univ e₀)
      simpa using hsum.symm

/-- `sliceInner f f` is nonnegative. -/
lemma sliceInner_self_nonneg {n r : ℕ} (f : Slice n r → ℝ) :
    0 ≤ sliceInner f f := by
  unfold sliceInner
  apply Finset.sum_nonneg
  intro S _
  exact mul_self_nonneg (f S)

/-- `sliceInner f f = 0` exactly when `f = 0`. -/
lemma sliceInner_self_eq_zero_iff {n r : ℕ} (f : Slice n r → ℝ) :
    sliceInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    unfold sliceInner at h
    ext S
    by_contra hne
    have hpos : 0 < f S * f S := mul_self_pos.mpr hne
    have hsum_pos : 0 < ∑ T : Slice n r, f T * f T := by
      calc ∑ T : Slice n r, f T * f T ≥ f S * f S :=
          Finset.single_le_sum (fun T _ => mul_self_nonneg (f T)) (Finset.mem_univ S)
        _ > 0 := hpos
    linarith
  · intro h
    simp [h, sliceInner]

lemma sliceInner_self_ne_zero_of_ne_zero {n r : ℕ} (f : Slice n r → ℝ) (hf : f ≠ 0) :
    sliceInner f f ≠ 0 := by
  intro h
  rw [sliceInner_self_eq_zero_iff] at h
  exact hf h

/-- `sliceInner` is linear in the first argument:
`sliceInner (∑ cᵢ • fᵢ) g = ∑ cᵢ * sliceInner fᵢ g`. -/
lemma sliceInner_sum_left {n r : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → Slice n r → ℝ) (g : Slice n r → ℝ) :
    sliceInner (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * sliceInner (f i) g := by
  unfold sliceInner
  conv_lhs =>
    arg 2
    ext S
    rw [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  rw [Finset.mul_sum]
  congr 1
  ext S
  simp only [Pi.smul_apply, smul_eq_mul]
  ring


-- `chiB_restrict_orthogonal_of_degree_ne` is stated later, after the eigenspace lemma
-- `restrictChiBFamily_mem_Edeg` (which it depends on).

/-- **Nondegeneracy of the restricted Young basis.**

In the stable range `|B| ≤ min(r, n-r)`, the restricted basis vector `χ_B|_{Slice n r}` is not
identically zero.

This is used to turn orthogonality into linear independence.
-/
lemma restrictChiBFamily_ne_zero {n r : ℕ} (hrn : r ≤ n) (B : TopSetSigma n)
    (hB : B.1 ≤ min r (n - r)) :
    restrictChiBFamily (n := n) (r := r) B ≠ 0 := by
  classical
  -- Obtain `A < B` from the top-set (ballot) condition.
  have hballot : ballotCondition (n := n) B.2.val := by
    simpa [IsTopSet] using B.2.isTop
  obtain ⟨A, hA⟩ := exists_mem_belowSets_of_ballotCondition (n := n) B.2.val hballot
  have hchiB_ne : chiB B.2 ≠ 0 :=
    chiB_ne_zero_of_mem_belowSets (n := n) (d := B.1) (B := B.2) (A := A) hA
  intro hzero
  have hpoly0 : chiBFamily (n := n) B = 0 := by
    apply FilmusUniqueness.restrictSlice_eq_zero_of_harmonic_degreeLe (n := n) (r := r) (d := B.1)
        hrn hB (p := chiBFamily (n := n) B)
    · simpa [chiBFamily] using chiB_harmonic (n := n) (d := B.1) B.2
    · simpa [chiBFamily] using chiB_hasDegreeAtMost (n := n) (d := B.1) B.2
    · simpa [restrictChiBFamily] using hzero
  have : chiB B.2 = 0 := by simpa [chiBFamily] using hpoly0
  exact hchiB_ne this

/-- **Johnson eigenspace membership**: `χ_B|_{Slice}` lies in the `B.1`-th Johnson eigenspace.

This is the representation-theoretic link between pure-degree harmonic polynomials and the
Johnson-scheme eigenspaces `Edeg n r d` on the slice. The degree-1 case is proved above as
`restrictChiBFamily_mem_Edeg_one`.
-/
lemma restrictChiBFamily_mem_Edeg {n r : ℕ} (hr : 0 < r) (hrn : r < n) (B : TopSetSigma n)
    (hB : B.1 ≤ min r (n - r)) :
    restrictChiBFamily (n := n) (r := r) B ∈ Slice.Fourier.Edeg n r B.1 := by
  classical
  -- Reduce to `restrictSlice_mem_Edeg_of_harmonic_pureDegree`.
  cases B with
  | mk e Be =>
    simpa [restrictChiBFamily, chiBFamily] using
      (restrictSlice_mem_Edeg_of_harmonic_pureDegree (n := n) (r := r) (d := e) hr hrn
        (p := chiB Be)
        (hp_harm := by simpa using chiB_harmonic (n := n) (d := e) Be)
        (hp_pure := by simpa using chiB_hasPureDegree (n := n) (d := e) Be)
        hB)

/-- **Orthogonality on the slice across distinct degrees**.

If `B₁.1 ≠ B₂.1` are in the stable range `≤ min(r,n-r)` and `0 < r < n`, then their restrictions
lie in distinct Johnson eigenspaces (`Edeg`) and hence are orthogonal.

Filmus' Theorem 3.1 is much stronger (orthogonality for all `B₁ ≠ B₂` under any
exchangeable measure); this lemma covers only distinct degrees.
-/
lemma chiB_restrict_orthogonal_of_degree_ne {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (B₁ B₂ : TopSetSigma n)
    (hB₁ : B₁.1 ≤ min r (n - r)) (hB₂ : B₂.1 ≤ min r (n - r))
    (hdeg : B₁.1 ≠ B₂.1) :
    sliceInner (n := n) (r := r)
        (restrictChiBFamily (n := n) (r := r) B₁)
        (restrictChiBFamily (n := n) (r := r) B₂) = 0 := by
  classical
  have hf :
      restrictChiBFamily (n := n) (r := r) B₁ ∈ Slice.Fourier.Edeg n r B₁.1 :=
    restrictChiBFamily_mem_Edeg (n := n) (r := r) hr hrn B₁ hB₁
  have hg :
      restrictChiBFamily (n := n) (r := r) B₂ ∈ Slice.Fourier.Edeg n r B₂.1 :=
    restrictChiBFamily_mem_Edeg (n := n) (r := r) hr hrn B₂ hB₂
  exact sliceInner_Edeg_orthogonal (n := n) (r := r) (i := B₁.1) (j := B₂.1)
    hrn hB₁ hB₂ hdeg hf hg

/-- Self-inner-product of a restricted Young basis vector is nonzero in the stable range. -/
lemma sliceInner_restrictChiB_self_ne_zero {n r : ℕ} (hrn : r ≤ n) (B : TopSetSigma n)
    (hB : B.1 ≤ min r (n - r)) :
    sliceInner (n := n) (r := r)
        (restrictChiBFamily (n := n) (r := r) B)
        (restrictChiBFamily (n := n) (r := r) B) ≠ 0 := by
  apply sliceInner_self_ne_zero_of_ne_zero
  exact restrictChiBFamily_ne_zero (n := n) (r := r) hrn B hB

/-- Linear independence for a subfamily of restricted `χ_B` with distinct degrees.

When the degrees are injective, different indices land in different Johnson eigenspaces `Edeg`
and are therefore orthogonal; orthogonality of the eigenspaces alone gives no more than this.
-/
lemma restrictChiBFamily_linearIndependent_of_degree_injective {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    {ι : Type*} (B : ι → TopSetSigma n)
    (hB : ∀ i, (B i).1 ≤ min r (n - r))
    (hdeg : Function.Injective fun i => (B i).1) :
    LinearIndependent ℝ (fun i : ι => restrictChiBFamily (n := n) (r := r) (B i)) := by
  classical
  refine linearIndependent_of_sliceInner_orthogonal (n := n) (r := r)
      (v := fun i : ι => restrictChiBFamily (n := n) (r := r) (B i)) ?_ ?_
  · intro i j hij
    have hij' : (B i).1 ≠ (B j).1 := by
      intro h
      exact hij (hdeg h)
    exact chiB_restrict_orthogonal_of_degree_ne (n := n) (r := r) hr hrn (B i) (B j) (hB i) (hB j) hij'
  · intro i
    apply sliceInner_restrictChiB_self_ne_zero (n := n) (r := r) (hrn := Nat.le_of_lt hrn) (B := B i)
    exact hB i

end YoungBasis

end Slice
