import PCP.BenSassonSudan.AlgebraicCSP
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange

/-!
# Nodal arithmetization of the full-version coloring reduction

The full version of Ben-Sasson--Sudan, Proposition 5.11 and the proof of
Theorem 3.7, bundles one local polynomial for each embedded graph vertex with
Lagrange selectors on a finite carrier.  A disjoint translate carries the
color-alphabet test.  This file formalizes that algebraic bundling step: the bundled constraint
`bundledColoringConstraintOfAllowed`, completeness (`exists_vertexColoringPolynomial`: a legal
coloring gives an assignment polynomial satisfying it on the carrier) and soundness
(`exists_coloring_of_vertexColoringPolynomial`: any such polynomial gives a legal coloring).

The de Bruijn graph and its characteristic-two embedding are not part of this file.
The theorems below take a finite vertex set with an injective embedding, eight affine maps, and
the local color predicates as explicit inputs.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem charTwo_reflection [CharP F 2] (ζ x : F) : ζ - (ζ + x) = x := by
  rw [CharTwo.sub_eq_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Embed a univariate polynomial into a selected variable of a multivariate
polynomial. -/
def liftPolynomial {n : ℕ} (i : Fin n) (p : Polynomial F) :
    MvPolynomial (Fin n) F :=
  Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    (MvPolynomial.X i) p

omit [DecidableEq F] in
theorem liftPolynomial_eval {n : ℕ} (i : Fin n) (p : Polynomial F)
    (v : Fin n → F) :
    MvPolynomial.eval v (liftPolynomial i p) = p.eval (v i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      change MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
            (MvPolynomial.X i) (p + q)) = _
      rw [Polynomial.eval₂_add, map_add]
      have hp' : MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
            (MvPolynomial.X i) p) = Polynomial.eval (v i) p := by
        simpa [liftPolynomial] using hp
      have hq' : MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
            (MvPolynomial.X i) q) = Polynomial.eval (v i) q := by
        simpa [liftPolynomial] using hq
      rw [hp', hq', Polynomial.eval_add]
  | monomial d a =>
      change MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
            (MvPolynomial.X i) (Polynomial.monomial d a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      simp [Polynomial.eval]

/-- The Lagrange selector attached to a carrier point. -/
def nodalPolynomial (H : Finset F) (h : F) : Polynomial F :=
  Lagrange.basis H id h

theorem nodalPolynomial_eval_of_mem (H : Finset F) {h x : F}
    (hh : h ∈ H) (hx : x ∈ H) :
    (nodalPolynomial H h).eval x = if h = x then 1 else 0 := by
  have hinj : Set.InjOn (id : F → F) (H : Set F) := by
    intro a ha b hb hab
    exact hab
  by_cases hne : h = x
  · subst x
    have hs : (Lagrange.basis H id h).eval h = 1 := by
      simpa only [id_eq] using Lagrange.eval_basis_self hinj hh
    rw [nodalPolynomial, hs]
    simp
  · have hz : (Lagrange.basis H id h).eval x = 0 := by
      simpa only [id_eq] using
        (Lagrange.eval_basis_of_ne (s := H) (v := id) hne hx)
    rw [nodalPolynomial, hz]
    simp [hne]

theorem nodalPolynomial_natDegree_le_of_mem (H : Finset F) {h : F}
    (hh : h ∈ H) :
    (nodalPolynomial H h).natDegree ≤ H.card - 1 := by
  have hinj : Set.InjOn (id : F → F) (H : Set F) := by
    intro a ha b hb hab
    exact hab
  simpa [nodalPolynomial] using (Lagrange.natDegree_basis hinj hh).le

/-- In the eleven-variable constraint polynomial of the full-version construction, coordinate `0`
is the point, coordinate `1` (this one) is the identity query `A(x)`, and coordinate `2` is the
reflected query. -/
def centralQuery : Fin 11 := ⟨1, by decide⟩

/-- The reflected query coordinate `2`, which carries `A(ζ - x)`. -/
def reflectedQuery : Fin 11 := ⟨2, by decide⟩

/-- The eight affine-neighbor queries occupy coordinates `3` through `10`. -/
def affineQueryIndex (j : Fin 8) : Fin 11 := Fin.natAdd 3 j

/-- Select the two affine-neighbor coordinates used by a vertex-local rule. -/
def localQueryMap {V : Type*} (selectorZero selectorOne : V → Fin 8) (v : V) :
    Fin 3 → Fin 11 :=
  Fin.cases centralQuery (fun i =>
    Fin.cases (affineQueryIndex (selectorZero v))
      (fun _ => affineQueryIndex (selectorOne v)) i)

/-- The three assignment values supplied to a local coloring rule. -/
def localAssignmentArgs {V : Type*}
    (embed : V → F) (affine : Fin 8 → AffineMap F)
    (selectorZero selectorOne : V → Fin 8) (A : Polynomial F) (v : V) :
    Fin 3 → F :=
  Fin.cases (A.eval (embed v)) (fun i =>
    Fin.cases
      (A.eval ((affine (selectorZero v)).eval (embed v)))
      (fun _ => A.eval ((affine (selectorOne v)).eval (embed v))) i)

theorem localQueryMap_zero {V : Type*}
    (selectorZero selectorOne : V → Fin 8) (v : V) :
    localQueryMap selectorZero selectorOne v 0 = centralQuery := by
  rfl

theorem localQueryMap_one {V : Type*}
    (selectorZero selectorOne : V → Fin 8) (v : V) :
    localQueryMap selectorZero selectorOne v 1 = affineQueryIndex (selectorZero v) := by
  rfl

theorem localQueryMap_two {V : Type*}
    (selectorZero selectorOne : V → Fin 8) (v : V) :
    localQueryMap selectorZero selectorOne v 2 = affineQueryIndex (selectorOne v) := by
  rfl

omit [DecidableEq F] in
theorem localAssignmentArgs_zero {V : Type*}
    (embed : V → F) (affine : Fin 8 → AffineMap F)
    (selectorZero selectorOne : V → Fin 8) (A : Polynomial F) (v : V) :
    localAssignmentArgs embed affine selectorZero selectorOne A v 0 =
      A.eval (embed v) := by
  rfl

omit [DecidableEq F] in
theorem localAssignmentArgs_one {V : Type*}
    (embed : V → F) (affine : Fin 8 → AffineMap F)
    (selectorZero selectorOne : V → Fin 8) (A : Polynomial F) (v : V) :
    localAssignmentArgs embed affine selectorZero selectorOne A v 1 =
      A.eval ((affine (selectorZero v)).eval (embed v)) := by
  rfl

omit [DecidableEq F] in
theorem localAssignmentArgs_two {V : Type*}
    (embed : V → F) (affine : Fin 8 → AffineMap F)
    (selectorZero selectorOne : V → Fin 8) (A : Polynomial F) (v : V) :
    localAssignmentArgs embed affine selectorZero selectorOne A v 2 =
      A.eval ((affine (selectorOne v)).eval (embed v)) := by
  rfl

omit [DecidableEq F] in
theorem eval_rename_local {V : Type*}
    (selectorZero selectorOne : V → Fin 8) (v : V)
    (Q : MvPolynomial (Fin 3) F) (z : Fin 11 → F) :
    MvPolynomial.eval z
        (MvPolynomial.rename (localQueryMap selectorZero selectorOne v) Q) =
      MvPolynomial.eval
        (fun i => z (localQueryMap selectorZero selectorOne v i)) Q := by
  rw [MvPolynomial.eval_rename]
  rfl

omit [DecidableEq F] in
theorem liftPolynomial_as_sum {n : ℕ} (i : Fin n) (p : Polynomial F) :
    liftPolynomial i p = ∑ d ∈ p.support,
      MvPolynomial.C (p.coeff d) * MvPolynomial.X i ^ d := by
  conv_lhs =>
    rw [liftPolynomial, p.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow]

omit [DecidableEq F] in
theorem liftPolynomial_degreeOf_le {n : ℕ} (i j : Fin n) (p : Polynomial F) :
    MvPolynomial.degreeOf i (liftPolynomial j p) ≤
      if i = j then p.natDegree else 0 := by
  rw [liftPolynomial_as_sum]
  apply (MvPolynomial.degreeOf_sum_le i (p.support) (fun d =>
    MvPolynomial.C (p.coeff d) * MvPolynomial.X j ^ d)).trans
  apply Finset.sup_le
  intro d hd
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    subst j
    calc
      MvPolynomial.degreeOf i
          (MvPolynomial.C (p.coeff d) * MvPolynomial.X i ^ d) ≤
          MvPolynomial.degreeOf i (MvPolynomial.X i ^ d) :=
        MvPolynomial.degreeOf_C_mul_le _ _ _
      _ = d := MvPolynomial.degreeOf_X_self_pow _ _
      _ ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp d hd
  · simp only [ite_eq_right hij]
    calc
      MvPolynomial.degreeOf i
          (MvPolynomial.C (p.coeff d) * MvPolynomial.X j ^ d) ≤
          MvPolynomial.degreeOf i (MvPolynomial.X j ^ d) :=
        MvPolynomial.degreeOf_C_mul_le _ _ _
      _ = 0 := MvPolynomial.degreeOf_X_pow_of_ne d hij
      _ ≤ 0 := le_rfl

omit [DecidableEq F] in
theorem degreeOf_rename_le_zero_of_ne {n m : ℕ}
    (f : Fin n → Fin (m + 1)) (p : MvPolynomial (Fin n) F)
    (hf : ∀ i, f i ≠ 0) :
    MvPolynomial.degreeOf (0 : Fin (m + 1)) (MvPolynomial.rename f p) ≤ 0 := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  obtain ⟨u, hmap, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero f p d (MvPolynomial.mem_support_iff.mp hd)
  have hzero : (u.mapDomain f) 0 = 0 := by
    classical
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp [hf i]
  have hdzero : d 0 = 0 := by
    rw [← hmap]
    exact hzero
  rw [hdzero]

omit [DecidableEq F] in
theorem degreeOf_rename_le_zero_of_not_mem {n m : ℕ}
    (f : Fin n → Fin (m + 1)) (p : MvPolynomial (Fin n) F)
    (q : Fin (m + 1)) (hf : ∀ i, f i ≠ q) :
    MvPolynomial.degreeOf q (MvPolynomial.rename f p) ≤ 0 := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  obtain ⟨u, hmap, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero f p d (MvPolynomial.mem_support_iff.mp hd)
  have hzero : (u.mapDomain f) q = 0 := by
    classical
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp [hf i]
  have hdzero : d q = 0 := by
    rw [← hmap]
    exact hzero
  rw [hdzero]

/-- One tensor-Lagrange summand for a three-coordinate color tuple. -/
def localInterpolantTerm (colorSet : Finset F)
    (values : (Fin 3 → F) → F) (a : Fin 3 → colorSet) :
    MvPolynomial (Fin 3) F :=
  MvPolynomial.C (values (fun i => a i)) *
    ∏ i : Fin 3, liftPolynomial i (nodalPolynomial colorSet (a i))

/-- Tensor-Lagrange interpolation of a function on the three-coordinate color
grid.  The sum runs over the tuples of elements of the finite color set, so every
summand is a finite interpolation node. -/
def localInterpolant (colorSet : Finset F)
    (values : (Fin 3 → F) → F) : MvPolynomial (Fin 3) F :=
  ∑ a : Fin 3 → colorSet, localInterpolantTerm colorSet values a

theorem localInterpolant_basis_product_eval (colorSet : Finset F)
    (a : Fin 3 → colorSet) (b : Fin 3 → F)
  (hb : ∀ i, b i ∈ colorSet) :
    (∏ i : Fin 3,
        (nodalPolynomial colorSet (a i)).eval (b i)) =
      if (fun i => (a i : F)) = b then 1 else 0 := by
  classical
  by_cases hab : (fun i => (a i : F)) = b
  · subst b
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i hi
    have hnode := nodalPolynomial_eval_of_mem colorSet
      (a i).property (a i).property
    simpa using hnode
  · obtain ⟨i, hi⟩ : ∃ i : Fin 3, (a i : F) ≠ b i := by
      by_contra h
      apply hab
      funext i
      by_contra hne
      exact h ⟨i, hne⟩
    rw [ite_eq_right hab]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hnode := nodalPolynomial_eval_of_mem colorSet
      (a i).property (hb i)
    simpa [hi] using hnode

theorem localInterpolant_eval (colorSet : Finset F)
    (values : (Fin 3 → F) → F) (b : Fin 3 → F)
    (hb : ∀ i, b i ∈ colorSet) :
    MvPolynomial.eval b (localInterpolant colorSet values) = values b := by
  classical
  let b' : Fin 3 → colorSet := fun i => ⟨b i, hb i⟩
  rw [localInterpolant, MvPolynomial.eval_sum]
  rw [Finset.sum_eq_single b']
  · rw [localInterpolantTerm]
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
    simp only [liftPolynomial_eval]
    have hprod := localInterpolant_basis_product_eval colorSet b' b hb
    rw [hprod]
    simp [b']
  · intro a ha hne
    rw [localInterpolantTerm]
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
    simp only [liftPolynomial_eval]
    have hprod := localInterpolant_basis_product_eval colorSet a b hb
    have hab : (fun i => (a i : F)) ≠ b := by
      intro hab
      apply hne
      funext i
      apply Subtype.ext
      exact congrFun hab i
    simp [hprod, hab]
  · simp

omit [DecidableEq F] in
theorem vanishingPolynomial_eval_eq_zero_iff_mem (colorSet : Finset F) {x : F} :
    (vanishingPolynomial colorSet).eval x = 0 ↔ x ∈ colorSet := by
  classical
  rw [vanishingPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨h, hh⟩
    have hsub : x - h = 0 := by simpa using hh.2
    have hxh : x = h := sub_eq_zero.mp hsub
    simpa [hxh] using hh.1
  · intro hx
    refine ⟨x, hx, ?_⟩
    simp

/-- The local polynomial that is zero exactly on the allowed color triples.
The interpolation values are `0` on allowed triples and `1` on forbidden
triples, as in the full-version arithmetization. -/
def localConstraintPolynomial {V : Type*}
    (colorSet : Finset F) (allowed : V → (Fin 3 → F) → Prop) [Fintype V] :
    V → MvPolynomial (Fin 3) F :=
  by
    classical
    exact fun v => localInterpolant colorSet (fun a => if allowed v a then 0 else 1)

theorem localConstraintPolynomial_eval_iff
    {V : Type*} (colorSet : Finset F) (allowed : V → (Fin 3 → F) → Prop)
    [Fintype V] (v : V) (b : Fin 3 → F)
    (hb : ∀ i, b i ∈ colorSet) :
    MvPolynomial.eval b (localConstraintPolynomial colorSet allowed v) = 0 ↔
      allowed v b := by
  classical
  rw [localConstraintPolynomial, localInterpolant_eval colorSet _ b hb]
  by_cases hallowed : allowed v b
  · simp [hallowed]
  · simp [hallowed]

set_option maxHeartbeats 800000 in
theorem localInterpolant_degreeOf_le (colorSet : Finset F)
    (values : (Fin 3 → F) → F) (i : Fin 3) :
    MvPolynomial.degreeOf i (localInterpolant colorSet values) ≤
      colorSet.card - 1 := by
  classical
  rw [localInterpolant]
  apply (MvPolynomial.degreeOf_sum_le i Finset.univ (fun a =>
    localInterpolantTerm colorSet values a)).trans
  apply Finset.sup_le
  intro a ha
  rw [localInterpolantTerm]
  have hprod := MvPolynomial.degreeOf_prod_le i Finset.univ (fun j : Fin 3 =>
    liftPolynomial j (nodalPolynomial colorSet (a j)))
  have hsum :
      (∑ j : Fin 3,
        MvPolynomial.degreeOf i
          (liftPolynomial j (nodalPolynomial colorSet (a j)))) ≤
        colorSet.card - 1 := by
    rw [Finset.sum_eq_single i]
    · have hdeg := liftPolynomial_degreeOf_le i i
        (nodalPolynomial colorSet (a i))
      have hnode := nodalPolynomial_natDegree_le_of_mem colorSet
        (a i).property
      have hdeg' : MvPolynomial.degreeOf i
          (liftPolynomial i (nodalPolynomial colorSet (a i))) ≤
          (nodalPolynomial colorSet (a i)).natDegree := by
        simpa using hdeg
      exact hdeg'.trans hnode
    · intro j hj hji
      have hdeg := liftPolynomial_degreeOf_le i j
        (nodalPolynomial colorSet (a j))
      have hji' : i ≠ j := by simpa [eq_comm] using hji
      exact le_antisymm (by simpa [hji'] using hdeg) (Nat.zero_le _)
    · simp
  have hmul := MvPolynomial.degreeOf_mul_le i
    (MvPolynomial.C (values (fun j => a j)))
    (∏ j : Fin 3, liftPolynomial j (nodalPolynomial colorSet (a j)))
  calc
    MvPolynomial.degreeOf i
        (MvPolynomial.C (values (fun j => a j)) *
          ∏ j : Fin 3, liftPolynomial j (nodalPolynomial colorSet (a j))) ≤
        MvPolynomial.degreeOf i (MvPolynomial.C (values (fun j => a j))) +
          MvPolynomial.degreeOf i
            (∏ j : Fin 3, liftPolynomial j (nodalPolynomial colorSet (a j))) := hmul
    _ ≤ 0 + (∑ j : Fin 3,
        MvPolynomial.degreeOf i
          (liftPolynomial j (nodalPolynomial colorSet (a j)))) := by
      exact Nat.add_le_add (by simp) hprod
    _ ≤ colorSet.card - 1 := by simpa using hsum

/-- On the two-point color set `{0, 1}` (the Boolean local colors of the conference version),
the tensor interpolant is multilinear in its three assignment coordinates, rather than merely
having degree bounded by the size of a general color set. -/
theorem booleanLocalInterpolant_degreeOf_le
    (values : (Fin 3 → F) → F) (i : Fin 3) :
    MvPolynomial.degreeOf i
        (localInterpolant ({0, 1} : Finset F) values) ≤ 1 := by
  have h := localInterpolant_degreeOf_le ({0, 1} : Finset F) values i
  simpa using h

theorem booleanLocalInterpolant_support_totalDegree_le_three
    (values : (Fin 3 → F) → F) {m : Fin 3 →₀ ℕ}
    (hm : m ∈ (localInterpolant ({0, 1} : Finset F) values).support) :
    ∑ i : Fin 3, m i ≤ 3 := by
  have hdeg (i : Fin 3) :
      MvPolynomial.degreeOf i
          (localInterpolant ({0, 1} : Finset F) values) ≤ 1 :=
    booleanLocalInterpolant_degreeOf_le values i
  have hcoeff (i : Fin 3) : m i ≤ 1 := by
    exact (MvPolynomial.degreeOf_le_iff.mp (hdeg i)) m hm
  calc
    ∑ i : Fin 3, m i ≤ ∑ i : Fin 3, 1 := by
      exact Finset.sum_le_sum (fun i hi => hcoeff i)
    _ = 3 := by simp

/-- The vertex carrier: the image of the embedding of the graph's vertices. -/
def vertexCarrier {V : Type*} [Fintype V] (embed : V → F) : Finset F :=
  Finset.univ.image embed

/-- The translated carrier `ζ + embed(V)`, which carries the color-alphabet check. -/
def translatedCarrier {V : Type*} [Fintype V] (embed : V → F) (ζ : F) : Finset F :=
  (vertexCarrier embed).image (fun x => ζ + x)

/-- The full carrier: the union of the vertex carrier and its translate by `ζ`. -/
def coloringCarrier {V : Type*} [Fintype V] (embed : V → F) (ζ : F) : Finset F :=
  vertexCarrier embed ∪ translatedCarrier embed ζ

omit [Field F] in
theorem mem_vertexCarrier {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (v : V) : embed v ∈ vertexCarrier embed := by
  simp [vertexCarrier]

theorem mem_translatedCarrier {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (v : V) : ζ + embed v ∈ translatedCarrier embed ζ := by
  simp [translatedCarrier, vertexCarrier]

theorem mem_coloringCarrier_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (v : V) : embed v ∈ coloringCarrier embed ζ := by
  exact Finset.mem_union_left _ (mem_vertexCarrier embed v)

theorem mem_coloringCarrier_translate {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (v : V) : ζ + embed v ∈ coloringCarrier embed ζ := by
  exact Finset.mem_union_right _ (mem_translatedCarrier embed ζ v)

theorem localQueryMap_ne_zero {V : Type*}
    (selectorZero selectorOne : V → Fin 8) (v : V) (i : Fin 3) :
    localQueryMap selectorZero selectorOne v i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change centralQuery ≠ 0
    decide
  · refine Fin.cases ?_ (fun j => ?_) j
    · change affineQueryIndex (selectorZero v) ≠ 0
      intro h
      have hv : 3 + (selectorZero v).val = 0 := by
        simpa [affineQueryIndex] using congrArg Fin.val h
      omega
    · change affineQueryIndex (selectorOne v) ≠ 0
      intro h
      have hv : 3 + (selectorOne v).val = 0 := by
        simpa [affineQueryIndex] using congrArg Fin.val h
      omega

set_option maxHeartbeats 10000 in
theorem localQueryMap_injective {V : Type*}
    (selectorZero selectorOne : V → Fin 8) (v : V)
    (hselector : selectorZero v ≠ selectorOne v) :
    Function.Injective (localQueryMap selectorZero selectorOne v) := by
  have hcentral_affine (j : Fin 8) : centralQuery ≠ affineQueryIndex j := by
    have hlt : centralQuery < affineQueryIndex j := by
      change 1 < 3 + j.val
      omega
    exact ne_of_lt hlt
  have haffine : Function.Injective affineQueryIndex := by
    intro a b hab
    apply (Fin.natAdd_injective 8 3)
    exact hab
  intro i j hij
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · rfl
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exfalso
        apply hcentral_affine (selectorZero v)
        change centralQuery = affineQueryIndex (selectorZero v) at hij
        exact hij
      · have hj : j = 0 := Fin.eq_zero j
        subst j
        exfalso
        apply hcentral_affine (selectorOne v)
        change centralQuery = affineQueryIndex (selectorOne v) at hij
        exact hij
  · obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exfalso
        apply (hcentral_affine (selectorZero v)).symm
        change affineQueryIndex (selectorZero v) = centralQuery at hij
        exact hij
      · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
        · rfl
        · exfalso
          apply hselector
          have hj : j = 0 := Fin.eq_zero j
          subst j
          apply haffine
          change affineQueryIndex (selectorZero v) =
            affineQueryIndex (selectorOne v) at hij
          exact hij
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exfalso
        apply (hcentral_affine (selectorOne v)).symm
        have hi : i = 0 := Fin.eq_zero i
        subst i
        change affineQueryIndex (selectorOne v) = centralQuery at hij
        exact hij
      · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
        · exfalso
          apply hselector.symm
          have hi : i = 0 := Fin.eq_zero i
          subst i
          change affineQueryIndex (selectorOne v) =
            affineQueryIndex (selectorZero v) at hij
          exact haffine hij
        · have hi : i = 0 := Fin.eq_zero i
          have hj : j = 0 := Fin.eq_zero j
          subst i
          subst j
          rfl

/-- The bundled polynomial from Proposition 5.11/Theorem 3.7.  The first sum
selects one local graph constraint on the vertex carrier.  The second sum
places the color-alphabet vanishing test on the disjoint translate. -/
def bundledColoringConstraint {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F) :
    MvPolynomial (Fin 11) F :=
  (∑ v : V,
        liftPolynomial 0 (nodalPolynomial (coloringCarrier embed ζ) (embed v)) *
        MvPolynomial.rename (localQueryMap selectorZero selectorOne v) (localRule v)) +
    (∑ v : V,
      liftPolynomial 0
          (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) *
        liftPolynomial reflectedQuery (vanishingPolynomial colorSet))

/-- The full-version bundled constraint with each local rule the interpolant of its finite color
predicate (`localConstraintPolynomial`). -/
def bundledColoringConstraintOfAllowed {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F) :
    MvPolynomial (Fin 11) F :=
  bundledColoringConstraint embed ζ selectorZero selectorOne
    (localConstraintPolynomial colorSet allowed) colorSet

theorem bundledColoringConstraint_degreeOf_zero_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F) :
    MvPolynomial.degreeOf (0 : Fin 11)
        (bundledColoringConstraint embed ζ selectorZero selectorOne localRule colorSet) ≤
      (coloringCarrier embed ζ).card - 1 := by
  rw [bundledColoringConstraint]
  have hlocal :
      MvPolynomial.degreeOf (0 : Fin 11)
          (∑ v : V,
            liftPolynomial 0
                (nodalPolynomial (coloringCarrier embed ζ) (embed v)) *
              MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
                (localRule v)) ≤
        (coloringCarrier embed ζ).card - 1 := by
    apply (MvPolynomial.degreeOf_sum_le (0 : Fin 11) Finset.univ (fun v =>
      liftPolynomial 0
          (nodalPolynomial (coloringCarrier embed ζ) (embed v)) *
        MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
          (localRule v))).trans
    apply Finset.sup_le
    intro v hv
    have hmul := MvPolynomial.degreeOf_mul_le (0 : Fin 11)
      (liftPolynomial 0
        (nodalPolynomial (coloringCarrier embed ζ) (embed v)))
      (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
        (localRule v))
    have hleft := liftPolynomial_degreeOf_le (0 : Fin 11) (0 : Fin 11)
      (nodalPolynomial (coloringCarrier embed ζ) (embed v))
    have hright := degreeOf_rename_le_zero_of_ne
      (localQueryMap selectorZero selectorOne v) (localRule v)
      (localQueryMap_ne_zero selectorZero selectorOne v)
    calc
      MvPolynomial.degreeOf (0 : Fin 11)
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (embed v)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
              (localRule v)) ≤
          MvPolynomial.degreeOf (0 : Fin 11)
              (liftPolynomial 0
                (nodalPolynomial (coloringCarrier embed ζ) (embed v))) +
            MvPolynomial.degreeOf (0 : Fin 11)
              (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
                (localRule v)) := hmul
      _ ≤ (nodalPolynomial (coloringCarrier embed ζ) (embed v)).natDegree + 0 :=
        Nat.add_le_add (by simpa using hleft) hright
      _ ≤ (coloringCarrier embed ζ).card - 1 := by
        exact nodalPolynomial_natDegree_le_of_mem
          (coloringCarrier embed ζ) (mem_coloringCarrier_vertex embed ζ v)
  have hcolor :
      MvPolynomial.degreeOf (0 : Fin 11)
          (∑ v : V,
            liftPolynomial 0
                (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) *
              liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
        (coloringCarrier embed ζ).card - 1 := by
    apply (MvPolynomial.degreeOf_sum_le (0 : Fin 11) Finset.univ (fun v =>
      liftPolynomial 0
          (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) *
        liftPolynomial reflectedQuery (vanishingPolynomial colorSet))).trans
    apply Finset.sup_le
    intro v hv
    have hmul := MvPolynomial.degreeOf_mul_le (0 : Fin 11)
      (liftPolynomial 0
        (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)))
      (liftPolynomial reflectedQuery (vanishingPolynomial colorSet))
    have hleft := liftPolynomial_degreeOf_le (0 : Fin 11) (0 : Fin 11)
      (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v))
    have hright := liftPolynomial_degreeOf_le (0 : Fin 11) reflectedQuery
      (vanishingPolynomial colorSet)
    have hne : (0 : Fin 11) ≠ reflectedQuery := by decide
    calc
      MvPolynomial.degreeOf (0 : Fin 11)
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
          MvPolynomial.degreeOf (0 : Fin 11)
              (liftPolynomial 0
                (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v))) +
            MvPolynomial.degreeOf (0 : Fin 11)
              (liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) := hmul
      _ ≤ (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)).natDegree + 0 :=
        Nat.add_le_add (by simpa using hleft) (by simpa [hne] using hright)
      _ ≤ (coloringCarrier embed ζ).card - 1 := by
        exact nodalPolynomial_natDegree_le_of_mem
          (coloringCarrier embed ζ) (mem_coloringCarrier_translate embed ζ v)
  exact (MvPolynomial.degreeOf_add_le (0 : Fin 11) _ _).trans
    (max_le hlocal hcolor)

theorem bundledColoringConstraintOfAllowed_degreeOf_succ_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (hselector : ∀ v, selectorZero v ≠ selectorOne v)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F)
    (i : Fin 10) :
    MvPolynomial.degreeOf i.succ
        (bundledColoringConstraintOfAllowed embed ζ selectorZero selectorOne
          allowed colorSet) ≤ colorSet.card := by
  classical
  change MvPolynomial.degreeOf i.succ
      (bundledColoringConstraint embed ζ selectorZero selectorOne
        (localConstraintPolynomial colorSet allowed) colorSet) ≤ colorSet.card
  rw [bundledColoringConstraint]
  have hlocalTerm (v : V) :
      MvPolynomial.degreeOf i.succ
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (embed v)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
              (localConstraintPolynomial colorSet allowed v)) ≤
        colorSet.card - 1 := by
    have hmul := MvPolynomial.degreeOf_mul_le i.succ
      (liftPolynomial 0
        (nodalPolynomial (coloringCarrier embed ζ) (embed v)))
      (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
        (localConstraintPolynomial colorSet allowed v))
    have hleft := liftPolynomial_degreeOf_le i.succ (0 : Fin 11)
      (nodalPolynomial (coloringCarrier embed ζ) (embed v))
    have hleft' : MvPolynomial.degreeOf i.succ
        (liftPolynomial 0
          (nodalPolynomial (coloringCarrier embed ζ) (embed v))) ≤ 0 := by
      simpa [Fin.succ_ne_zero] using hleft
    have hright : MvPolynomial.degreeOf i.succ
        (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
          (localConstraintPolynomial colorSet allowed v)) ≤
        colorSet.card - 1 := by
      by_cases hq : ∃ j : Fin 3,
          localQueryMap selectorZero selectorOne v j = i.succ
      · obtain ⟨j, hj⟩ := hq
        rw [← hj]
        rw [MvPolynomial.degreeOf_rename_of_injective
          (localQueryMap_injective selectorZero selectorOne v (hselector v)) j]
        change MvPolynomial.degreeOf j
            (localInterpolant colorSet (fun a => if allowed v a then 0 else 1)) ≤
          colorSet.card - 1
        exact localInterpolant_degreeOf_le colorSet
          (fun a => if allowed v a then 0 else 1) j
      · have hzero : MvPolynomial.degreeOf i.succ
            (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
              (localConstraintPolynomial colorSet allowed v)) ≤ 0 :=
          degreeOf_rename_le_zero_of_not_mem
            (localQueryMap selectorZero selectorOne v)
            (localConstraintPolynomial colorSet allowed v) i.succ
            (by
              intro j hj
              exact hq ⟨j, hj⟩)
        exact hzero.trans (Nat.zero_le _)
    calc
      MvPolynomial.degreeOf i.succ
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (embed v)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
              (localConstraintPolynomial colorSet allowed v)) ≤
          MvPolynomial.degreeOf i.succ
              (liftPolynomial 0
                (nodalPolynomial (coloringCarrier embed ζ) (embed v))) +
            MvPolynomial.degreeOf i.succ
              (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
                (localConstraintPolynomial colorSet allowed v)) := hmul
      _ ≤ 0 + (colorSet.card - 1) := Nat.add_le_add hleft' hright
      _ ≤ colorSet.card - 1 := by simp
  have hlocal :
      MvPolynomial.degreeOf i.succ
          (∑ v : V,
            liftPolynomial 0
                (nodalPolynomial (coloringCarrier embed ζ) (embed v)) *
              MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
                (localConstraintPolynomial colorSet allowed v)) ≤
        colorSet.card := by
    apply (MvPolynomial.degreeOf_sum_le (i.succ) Finset.univ (fun v =>
      liftPolynomial 0
          (nodalPolynomial (coloringCarrier embed ζ) (embed v)) *
        MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
          (localConstraintPolynomial colorSet allowed v))).trans
    apply Finset.sup_le
    intro v hv
    exact (hlocalTerm v).trans (by omega)
  have hcolorTerm (v : V) :
      MvPolynomial.degreeOf i.succ
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
        colorSet.card := by
    have hmul := MvPolynomial.degreeOf_mul_le i.succ
      (liftPolynomial 0
        (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)))
      (liftPolynomial reflectedQuery (vanishingPolynomial colorSet))
    have hleft := liftPolynomial_degreeOf_le i.succ (0 : Fin 11)
      (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v))
    have hleft' : MvPolynomial.degreeOf i.succ
        (liftPolynomial 0
          (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v))) ≤ 0 := by
      simpa [Fin.succ_ne_zero] using hleft
    have hright := liftPolynomial_degreeOf_le i.succ reflectedQuery
      (vanishingPolynomial colorSet)
    have hright' : MvPolynomial.degreeOf i.succ
        (liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
        colorSet.card := by
      by_cases hq : i.succ = reflectedQuery
      · simpa [hq, vanishingPolynomial_natDegree] using hright
      · have hzero : MvPolynomial.degreeOf i.succ
            (liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤ 0 := by
          simpa [hq] using hright
        exact hzero.trans (Nat.zero_le _)
    calc
      MvPolynomial.degreeOf i.succ
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
          MvPolynomial.degreeOf i.succ
              (liftPolynomial 0
                (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v))) +
            MvPolynomial.degreeOf i.succ
              (liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) := hmul
      _ ≤ 0 + colorSet.card := Nat.add_le_add hleft' hright'
      _ ≤ colorSet.card := by omega
  have hcolor :
      MvPolynomial.degreeOf i.succ
          (∑ v : V,
            liftPolynomial 0
                (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) *
              liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
        colorSet.card := by
    apply (MvPolynomial.degreeOf_sum_le (i.succ) Finset.univ (fun v =>
      liftPolynomial 0
          (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) *
        liftPolynomial reflectedQuery (vanishingPolynomial colorSet))).trans
    apply Finset.sup_le
    intro v hv
    exact hcolorTerm v
  exact (MvPolynomial.degreeOf_add_le i.succ _ _).trans
    (max_le hlocal hcolor)

theorem bundledColoringConstraint_eval_at_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (affine : Fin 8 → AffineMap F)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (w : V) (A : Polynomial F)
    (z : Fin 11 → F) (hz0 : z 0 = embed w)
    (hzcentral : z centralQuery = A.eval (embed w))
    (hzaff : ∀ j : Fin 8,
      z (affineQueryIndex j) = A.eval ((affine j).eval (embed w))) :
    MvPolynomial.eval z (bundledColoringConstraint embed ζ selectorZero selectorOne
        localRule colorSet) =
      MvPolynomial.eval (localAssignmentArgs embed
        affine selectorZero selectorOne A w) (localRule w) := by
  classical
  rw [bundledColoringConstraint, MvPolynomial.eval_add,
    MvPolynomial.eval_sum, MvPolynomial.eval_sum]
  have hlocal_term (u : V) :
      MvPolynomial.eval z
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (embed u)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
              (localRule u)) =
        if u = w then
          MvPolynomial.eval
            (localAssignmentArgs embed affine selectorZero selectorOne A w)
            (localRule w)
        else 0 := by
    by_cases huw : u = w
    · subst u
      have hargs :
          (fun i : Fin 3 => z (localQueryMap selectorZero selectorOne w i)) =
            localAssignmentArgs embed affine selectorZero selectorOne A w := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [localQueryMap_zero, hzcentral, localAssignmentArgs_zero]
        · refine Fin.cases ?_ (fun j => ?_) j
          · change z (affineQueryIndex (selectorZero w)) =
              A.eval ((affine (selectorZero w)).eval (embed w))
            exact hzaff (selectorZero w)
          · change z (affineQueryIndex (selectorOne w)) =
              A.eval ((affine (selectorOne w)).eval (embed w))
            exact hzaff (selectorOne w)
      rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
        nodalPolynomial_eval_of_mem (coloringCarrier embed ζ)
          (mem_coloringCarrier_vertex embed ζ w)
          (mem_coloringCarrier_vertex embed ζ w)]
      simp
      rw [eval_rename_local, hargs]
    · have hne : embed u ≠ embed w := by
        intro heq
        apply huw
        exact hEmbed heq
      rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
        nodalPolynomial_eval_of_mem (coloringCarrier embed ζ)
          (mem_coloringCarrier_vertex embed ζ u)
          (mem_coloringCarrier_vertex embed ζ w)]
      simp [hne, huw]
  have hlocal_sum :
      (∑ u : V, MvPolynomial.eval z
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (embed u)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
              (localRule u))) =
        MvPolynomial.eval
          (localAssignmentArgs embed affine selectorZero selectorOne A w)
            (localRule w) := by
    rw [Finset.sum_eq_single w]
    · rw [hlocal_term w]
      simp
    · intro u hu huw
      rw [hlocal_term u]
      simp [huw]
    · simp
  have hcolor_term (u : V) :
      MvPolynomial.eval z
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed u)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) = 0 := by
    have hne : ζ + embed u ≠ embed w := by
      intro heq
      exact hDisjoint w u heq.symm
    rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
      nodalPolynomial_eval_of_mem (coloringCarrier embed ζ)
        (mem_coloringCarrier_translate embed ζ u)
        (mem_coloringCarrier_vertex embed ζ w)]
    simp [hne]
  have hcolor_sum :
      (∑ u : V, MvPolynomial.eval z
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed u)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact hcolor_term u
  rw [hlocal_sum, hcolor_sum, add_zero]

theorem bundledColoringConstraint_eval_at_translate
    {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (w : V) (z : Fin 11 → F) (hz0 : z 0 = ζ + embed w) :
    MvPolynomial.eval z (bundledColoringConstraint embed ζ selectorZero selectorOne
        localRule colorSet) =
      (vanishingPolynomial colorSet).eval (z reflectedQuery) := by
  classical
  rw [bundledColoringConstraint, MvPolynomial.eval_add,
    MvPolynomial.eval_sum, MvPolynomial.eval_sum]
  have hlocal_term (u : V) :
      MvPolynomial.eval z
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (embed u)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
              (localRule u)) = 0 := by
    have hne : embed u ≠ ζ + embed w := hDisjoint u w
    rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
      nodalPolynomial_eval_of_mem (coloringCarrier embed ζ)
        (mem_coloringCarrier_vertex embed ζ u)
        (mem_coloringCarrier_translate embed ζ w)]
    simp [hne]
  have hlocal_sum :
      (∑ u : V, MvPolynomial.eval z
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (embed u)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
              (localRule u))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact hlocal_term u
  have hcolor_term (u : V) :
      MvPolynomial.eval z
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed u)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) =
        if u = w then (vanishingPolynomial colorSet).eval (z reflectedQuery)
        else 0 := by
    by_cases huw : u = w
    · subst u
      rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
        nodalPolynomial_eval_of_mem (coloringCarrier embed ζ)
          (mem_coloringCarrier_translate embed ζ w)
          (mem_coloringCarrier_translate embed ζ w)]
      simp only
      rw [liftPolynomial_eval]
      simp
    · have hne : ζ + embed u ≠ ζ + embed w := by
        intro heq
        apply huw
        apply hEmbed
        exact add_left_cancel heq
      rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
        nodalPolynomial_eval_of_mem (coloringCarrier embed ζ)
          (mem_coloringCarrier_translate embed ζ u)
          (mem_coloringCarrier_translate embed ζ w)]
      simp [hne, huw]
  have hcolor_sum :
      (∑ u : V, MvPolynomial.eval z
          (liftPolynomial 0
              (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed u)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet))) =
        (vanishingPolynomial colorSet).eval (z reflectedQuery) := by
    rw [Finset.sum_eq_single w]
    · rw [hcolor_term w]
      simp
    · intro u hu huw
      rw [hcolor_term u]
      simp [huw]
    · simp
  rw [hlocal_sum, hcolor_sum, zero_add]

theorem bundledColoringConstraint_vanishes_on_carrier_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (affine : Fin 8 → AffineMap F)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (hReflect : ∀ v : V, ζ - (ζ + embed v) = embed v)
    (A : Polynomial F) (query : F → Fin 11 → F)
    (hquery0 : ∀ x : F, query x 0 = x)
    (hqueryCentral : ∀ x : F, query x centralQuery = A.eval x)
    (hqueryReflect : ∀ x : F, query x reflectedQuery = A.eval (ζ - x))
    (hqueryAffine : ∀ x : F, ∀ j : Fin 8,
      query x (affineQueryIndex j) = A.eval ((affine j).eval x)) :
    (∀ x : F, x ∈ coloringCarrier embed ζ →
      MvPolynomial.eval (query x)
        (bundledColoringConstraint embed ζ selectorZero selectorOne localRule colorSet) = 0) ↔
      (∀ v : V,
        MvPolynomial.eval (localAssignmentArgs embed affine selectorZero selectorOne A v)
            (localRule v) = 0 ∧
          (vanishingPolynomial colorSet).eval (A.eval (embed v)) = 0) := by
  constructor
  · intro h v
    have hvertex := h (embed v) (mem_coloringCarrier_vertex embed ζ v)
    have heval := bundledColoringConstraint_eval_at_vertex
      embed ζ selectorZero selectorOne affine localRule colorSet hEmbed hDisjoint v A
      (query (embed v)) (hquery0 (embed v)) (hqueryCentral (embed v))
      (hqueryAffine (embed v))
    rw [heval] at hvertex
    have htranslate := h (ζ + embed v) (mem_coloringCarrier_translate embed ζ v)
    have hteval := bundledColoringConstraint_eval_at_translate
      embed ζ selectorZero selectorOne localRule colorSet hEmbed hDisjoint v
      (query (ζ + embed v)) (hquery0 (ζ + embed v))
    rw [hteval, hqueryReflect, hReflect v] at htranslate
    exact ⟨hvertex, htranslate⟩
  · intro h x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rw [bundledColoringConstraint_eval_at_vertex
        embed ζ selectorZero selectorOne affine localRule colorSet hEmbed hDisjoint v A
        (query (embed v)) (hquery0 (embed v)) (hqueryCentral (embed v))
        (hqueryAffine (embed v))]
      exact h v |>.1
    · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      rw [bundledColoringConstraint_eval_at_translate
        embed ζ selectorZero selectorOne localRule colorSet hEmbed hDisjoint v
        (query (ζ + embed v)) (hquery0 (ζ + embed v))]
      rw [hqueryReflect, hReflect v]
      exact h v |>.2

theorem bundledColoringConstraintOfAllowed_vanishes_on_carrier_iff
    {V : Type*} [Fintype V] [DecidableEq V] [CharP F 2]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (affine : Fin 8 → AffineMap F)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (A : Polynomial F) (query : F → Fin 11 → F)
    (hquery0 : ∀ x : F, query x 0 = x)
    (hqueryCentral : ∀ x : F, query x centralQuery = A.eval x)
    (hqueryReflect : ∀ x : F, query x reflectedQuery = A.eval (ζ - x))
    (hqueryAffine : ∀ x : F, ∀ j : Fin 8,
      query x (affineQueryIndex j) = A.eval ((affine j).eval x))
    (hColor : ∀ v : V, ∀ i : Fin 3,
      localAssignmentArgs embed affine selectorZero selectorOne A v i ∈ colorSet) :
    (∀ x : F, x ∈ coloringCarrier embed ζ →
      MvPolynomial.eval (query x)
        (bundledColoringConstraintOfAllowed embed ζ selectorZero selectorOne
          allowed colorSet) = 0) ↔
      (∀ v : V,
        allowed v (localAssignmentArgs embed affine selectorZero selectorOne A v) ∧
          A.eval (embed v) ∈ colorSet) := by
  unfold bundledColoringConstraintOfAllowed
  rw [bundledColoringConstraint_vanishes_on_carrier_iff
    embed ζ selectorZero selectorOne affine
    (localConstraintPolynomial colorSet allowed) colorSet hEmbed hDisjoint
    (fun v => charTwo_reflection ζ (embed v)) A query
    hquery0 hqueryCentral hqueryReflect hqueryAffine]
  constructor
  · intro h v
    have hlocal := (localConstraintPolynomial_eval_iff colorSet allowed v
      (localAssignmentArgs embed affine selectorZero selectorOne A v)
      (hColor v)).mp (h v).1
    have hcolor := (vanishingPolynomial_eval_eq_zero_iff_mem colorSet).mp (h v).2
    exact ⟨hlocal, hcolor⟩
  · intro h v
    have hlocal := (localConstraintPolynomial_eval_iff colorSet allowed v
      (localAssignmentArgs embed affine selectorZero selectorOne A v)
      (hColor v)).mpr (h v).1
    have hcolor := (vanishingPolynomial_eval_eq_zero_iff_mem colorSet).mpr (h v).2
    exact ⟨hlocal, hcolor⟩

/-! ## The full-version coloring-to-polynomial completeness step -/

/-- The Lagrange extension used in the proof of the full-version reduction.

The summands are indexed only by the embedded graph vertices.  The nodal basis
is taken over the larger carrier because the translated carrier is reserved
for the color-alphabet check; its extra nodes therefore receive coefficient
zero in this extension. -/
def vertexColorExtension
    {F V : Type*} [Field F] [DecidableEq F]
    [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (color : V → F) : Polynomial F :=
  ∑ v : V,
    Polynomial.C (color v) *
      nodalPolynomial (coloringCarrier embed ζ) (embed v)

theorem vertexColorExtension_natDegree_le
    {F V : Type*} [Field F] [DecidableEq F]
    [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (color : V → F) :
    (vertexColorExtension embed ζ color).natDegree ≤
      (coloringCarrier embed ζ).card - 1 := by
  rw [vertexColorExtension]
  have hsum := Polynomial.natDegree_sum_le
    (Finset.univ : Finset V)
    (fun v : V =>
      Polynomial.C (color v) *
        nodalPolynomial (coloringCarrier embed ζ) (embed v))
  calc
    (∑ v : V,
        (Polynomial.C (color v) *
          nodalPolynomial (coloringCarrier embed ζ) (embed v))).natDegree ≤
        Finset.fold max 0
          (fun v : V =>
            (Polynomial.C (color v) *
              nodalPolynomial (coloringCarrier embed ζ) (embed v)).natDegree)
          (Finset.univ : Finset V) := hsum
    _ = (Finset.univ.sup (fun v : V =>
          (Polynomial.C (color v) *
            nodalPolynomial (coloringCarrier embed ζ) (embed v)).natDegree)) := rfl
    _ ≤ (coloringCarrier embed ζ).card - 1 := by
      apply Finset.sup_le
      intro v hv
      calc
        (Polynomial.C (color v) *
            nodalPolynomial (coloringCarrier embed ζ) (embed v)).natDegree ≤
            (Polynomial.C (color v)).natDegree +
              (nodalPolynomial (coloringCarrier embed ζ) (embed v)).natDegree :=
          Polynomial.natDegree_mul_le
        _ = (nodalPolynomial (coloringCarrier embed ζ) (embed v)).natDegree := by
          simp
        _ ≤ (coloringCarrier embed ζ).card - 1 :=
          nodalPolynomial_natDegree_le_of_mem
            (coloringCarrier embed ζ)
            (mem_coloringCarrier_vertex embed ζ v)

theorem vertexColorExtension_eval_at
    {F V : Type*} [Field F] [DecidableEq F]
    [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (color : V → F)
    (hEmbed : Function.Injective embed) (w : V) :
    (vertexColorExtension embed ζ color).eval (embed w) = color w := by
  rw [vertexColorExtension, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single w]
  · rw [Polynomial.eval_mul, Polynomial.eval_C,
      nodalPolynomial_eval_of_mem (coloringCarrier embed ζ)
        (mem_coloringCarrier_vertex embed ζ w)
        (mem_coloringCarrier_vertex embed ζ w)]
    simp
  · intro v hv hne
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      nodalPolynomial_eval_of_mem (coloringCarrier embed ζ)
        (mem_coloringCarrier_vertex embed ζ v)
        (mem_coloringCarrier_vertex embed ζ w)]
    have hne' : embed v ≠ embed w := by
      intro h
      apply hne
      exact hEmbed h
    simp [hne']
  · simp

/-- The three colors seen by the local rule at `v`: the colors of `v` and of its two
neighbors. -/
def vertexColoringArgs
    {F V : Type*} (color : V → F)
    (neighborZero neighborOne : V → V) (v : V) : Fin 3 → F :=
  Fin.cases (color v) (fun i =>
    Fin.cases (color (neighborZero v))
      (fun _ => color (neighborOne v)) i)

/-- The eleven query values at a point `x`: `x` itself, `A(x)`, `A(ζ - x)`, and `A` at the eight
affine images of `x`. -/
def vertexColoringQuery
    {F : Type*} [Field F]
    (ζ : F) (affine : Fin 8 → AffineMap F)
    (A : Polynomial F) (x : F) : Fin 11 → F :=
  Fin.cons x (fun i =>
    Fin.cases (A.eval x) (fun i =>
      Fin.cases (A.eval (ζ - x))
        (fun j => A.eval ((affine j).eval x)) i) i)

@[simp] theorem vertexColoringQuery_zero
    {F : Type*} [Field F]
    (ζ : F) (affine : Fin 8 → AffineMap F)
    (A : Polynomial F) (x : F) :
    vertexColoringQuery ζ affine A x 0 = x := by
  rfl

@[simp] theorem vertexColoringQuery_central
    {F : Type*} [Field F]
    (ζ : F) (affine : Fin 8 → AffineMap F)
    (A : Polynomial F) (x : F) :
    vertexColoringQuery ζ affine A x centralQuery = A.eval x := by
  rfl

@[simp] theorem vertexColoringQuery_reflected
    {F : Type*} [Field F]
    (ζ : F) (affine : Fin 8 → AffineMap F)
    (A : Polynomial F) (x : F) :
    vertexColoringQuery ζ affine A x reflectedQuery = A.eval (ζ - x) := by
  rfl

theorem vertexColoringQuery_affine
    {F : Type*} [Field F]
    (ζ : F) (affine : Fin 8 → AffineMap F)
    (A : Polynomial F) (x : F) (j : Fin 8) :
    vertexColoringQuery ζ affine A x (affineQueryIndex j) =
      A.eval ((affine j).eval x) := by
  have hidx : affineQueryIndex j =
      Fin.succ (Fin.succ (Fin.succ j)) := by
    apply Fin.ext
    simp [affineQueryIndex]
    omega
  rw [hidx]
  rfl

/-! ## Completeness for a finite coloring -/

/-- Completeness of the arithmetization: if `color` is a legal coloring (every local triple is
allowed and lies in `colorSet`), the embedding is injective and disjoint from its `ζ`-translate,
and the selected affine maps send each embedded vertex to its embedded neighbors (characteristic
two), then some assignment polynomial of degree at most `|carrier| - 1` makes the bundled
constraint vanish on the whole carrier. -/
theorem exists_vertexColoringPolynomial
    {F V : Type*} [Field F] [DecidableEq F] [CharP F 2]
    [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 8)
    (affine : Fin 8 → AffineMap F)
    (neighborZero neighborOne : V → V)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F)
    (color : V → F)
    (hEmbed : Function.Injective embed)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (hAffineZero : ∀ v : V,
      (affine (selectorZero v)).eval (embed v) = embed (neighborZero v))
    (hAffineOne : ∀ v : V,
      (affine (selectorOne v)).eval (embed v) = embed (neighborOne v))
    (hAllowed : ∀ v : V,
      allowed v (vertexColoringArgs color neighborZero neighborOne v))
    (hColor : ∀ v : V, ∀ i : Fin 3,
      vertexColoringArgs color neighborZero neighborOne v i ∈ colorSet) :
    ∃ A : Polynomial F,
      A.natDegree ≤ (coloringCarrier embed ζ).card - 1 ∧
      (∀ x : F, x ∈ coloringCarrier embed ζ →
        MvPolynomial.eval (vertexColoringQuery ζ affine A x)
          (bundledColoringConstraintOfAllowed embed ζ selectorZero selectorOne
            allowed colorSet) = 0) := by
  let A : Polynomial F := vertexColorExtension embed ζ color
  have hArgs : ∀ v : V,
      localAssignmentArgs embed affine selectorZero selectorOne A v =
        vertexColoringArgs color neighborZero neighborOne v := by
    intro v
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [localAssignmentArgs_zero, vertexColorExtension_eval_at
        embed ζ color hEmbed v]
      rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · change A.eval ((affine (selectorZero v)).eval (embed v)) =
          color (neighborZero v)
        rw [hAffineZero v, vertexColorExtension_eval_at
          embed ζ color hEmbed (neighborZero v)]
      · change A.eval ((affine (selectorOne v)).eval (embed v)) =
          color (neighborOne v)
        rw [hAffineOne v, vertexColorExtension_eval_at
          embed ζ color hEmbed (neighborOne v)]
  have hColorA : ∀ v : V, ∀ i : Fin 3,
      localAssignmentArgs embed affine selectorZero selectorOne A v i ∈ colorSet := by
    intro v i
    rw [hArgs v]
    exact hColor v i
  have hAllowedA : ∀ v : V,
      allowed v (localAssignmentArgs embed affine selectorZero selectorOne A v) := by
    intro v
    rw [hArgs v]
    exact hAllowed v
  refine ⟨A, ?_, ?_⟩
  · exact vertexColorExtension_natDegree_le embed ζ color
  · apply
      (bundledColoringConstraintOfAllowed_vanishes_on_carrier_iff
        embed ζ selectorZero selectorOne affine allowed colorSet
        hEmbed hDisjoint A (vertexColoringQuery ζ affine A)
        (fun x => vertexColoringQuery_zero ζ affine A x)
        (fun x => vertexColoringQuery_central ζ affine A x)
        (fun x => vertexColoringQuery_reflected ζ affine A x)
        (fun x j => vertexColoringQuery_affine ζ affine A x j)
        hColorA).mpr
    intro v
    refine ⟨hAllowedA v, ?_⟩
    rw [vertexColorExtension_eval_at embed ζ color hEmbed v]
    simpa [vertexColoringArgs] using hColor v 0

/-- Soundness of the arithmetization: any assignment polynomial whose bundled
constraint vanishes on the whole carrier restricts to a legal coloring
of the embedded graph.  No degree bound on `A` is used, so this applies to
assignment polynomials that only satisfy Definition 3's weaker `deg ≤ |H|`
bound. -/
theorem exists_coloring_of_vertexColoringPolynomial
    {F V : Type*} [Field F] [DecidableEq F] [CharP F 2]
    [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 8)
    (affine : Fin 8 → AffineMap F)
    (neighborZero neighborOne : V → V)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (hAffineZero : ∀ v : V,
      (affine (selectorZero v)).eval (embed v) = embed (neighborZero v))
    (hAffineOne : ∀ v : V,
      (affine (selectorOne v)).eval (embed v) = embed (neighborOne v))
    (A : Polynomial F)
    (hvanish : ∀ x : F, x ∈ coloringCarrier embed ζ →
      MvPolynomial.eval (vertexColoringQuery ζ affine A x)
        (bundledColoringConstraintOfAllowed embed ζ selectorZero selectorOne
          allowed colorSet) = 0) :
    ∃ color : V → F,
      (∀ v, allowed v (vertexColoringArgs color neighborZero neighborOne v)) ∧
      (∀ v i, vertexColoringArgs color neighborZero neighborOne v i ∈ colorSet) := by
    let color : V → F := fun v => A.eval (embed v)
    have hArgs : ∀ v : V,
        localAssignmentArgs embed affine selectorZero selectorOne A v =
          vertexColoringArgs color neighborZero neighborOne v := by
      intro v
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j
        · change A.eval ((affine (selectorZero v)).eval (embed v)) =
            A.eval (embed (neighborZero v))
          rw [hAffineZero v]
        · change A.eval ((affine (selectorOne v)).eval (embed v)) =
            A.eval (embed (neighborOne v))
          rw [hAffineOne v]
    have hVertexColor : ∀ v : V, A.eval (embed v) ∈ colorSet := by
      intro v
      have hv := hvanish (ζ + embed v)
        (mem_coloringCarrier_translate embed ζ v)
      have hv' :
          MvPolynomial.eval
              (vertexColoringQuery ζ affine A (ζ + embed v))
            (bundledColoringConstraint embed ζ selectorZero selectorOne
              (localConstraintPolynomial colorSet allowed) colorSet) = 0 := by
        simpa [bundledColoringConstraintOfAllowed] using hv
      have heval := bundledColoringConstraint_eval_at_translate
        embed ζ selectorZero selectorOne
        (localConstraintPolynomial colorSet allowed) colorSet
        hEmbed hDisjoint v
        (vertexColoringQuery ζ affine A (ζ + embed v))
        (vertexColoringQuery_zero ζ affine A (ζ + embed v))
      rw [heval, vertexColoringQuery_reflected, charTwo_reflection] at hv'
      exact (vanishingPolynomial_eval_eq_zero_iff_mem colorSet).mp hv'
    have hColorA : ∀ v : V, ∀ i : Fin 3,
        localAssignmentArgs embed affine selectorZero selectorOne A v i ∈
          colorSet := by
      intro v i
      rw [hArgs v]
      refine Fin.cases (hVertexColor v) (fun j => ?_) i
      refine Fin.cases (hVertexColor (neighborZero v))
        (fun _ => hVertexColor (neighborOne v)) j
    have hlocal :=
      (bundledColoringConstraintOfAllowed_vanishes_on_carrier_iff
        embed ζ selectorZero selectorOne affine allowed colorSet
        hEmbed hDisjoint A (vertexColoringQuery ζ affine A)
        (fun x => vertexColoringQuery_zero ζ affine A x)
        (fun x => vertexColoringQuery_central ζ affine A x)
        (fun x => vertexColoringQuery_reflected ζ affine A x)
        (fun x j => vertexColoringQuery_affine ζ affine A x j)
        hColorA).mp hvanish
    refine ⟨color, ?_, ?_⟩
    · intro v
      rw [← hArgs v]
      exact hlocal v |>.1
    · intro v i
      rw [← hArgs v]
      exact hColorA v i

theorem vertexColoringPolynomial_iff
    {F V : Type*} [Field F] [DecidableEq F] [CharP F 2]
    [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 8)
    (affine : Fin 8 → AffineMap F)
    (neighborZero neighborOne : V → V)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (hAffineZero : ∀ v : V,
      (affine (selectorZero v)).eval (embed v) = embed (neighborZero v))
    (hAffineOne : ∀ v : V,
      (affine (selectorOne v)).eval (embed v) = embed (neighborOne v)) :
    (∃ color : V → F,
      (∀ v, allowed v (vertexColoringArgs color neighborZero neighborOne v)) ∧
      (∀ v i, vertexColoringArgs color neighborZero neighborOne v i ∈ colorSet)) ↔
    (∃ A : Polynomial F,
      A.natDegree ≤ (coloringCarrier embed ζ).card - 1 ∧
      (∀ x : F, x ∈ coloringCarrier embed ζ →
        MvPolynomial.eval (vertexColoringQuery ζ affine A x)
          (bundledColoringConstraintOfAllowed embed ζ selectorZero selectorOne
            allowed colorSet) = 0)) := by
  constructor
  · rintro ⟨color, hAllowed, hColor⟩
    exact exists_vertexColoringPolynomial embed ζ selectorZero selectorOne
      affine neighborZero neighborOne allowed colorSet color hEmbed hDisjoint
      hAffineZero hAffineOne hAllowed hColor
  · rintro ⟨A, _, hvanish⟩
    exact exists_coloring_of_vertexColoringPolynomial embed ζ selectorZero
      selectorOne affine neighborZero neighborOne allowed colorSet hEmbed
      hDisjoint hAffineZero hAffineOne A hvanish

end
end
end PCP.BenSassonSudan
