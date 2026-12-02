import Slice.LowDegreeTest.BooleanCube.Affine

/-!
# TR26-152 Claim 6.9, matching case: a global polynomial from pairwise consistency

Claim 6.9 of TR26-152 (Claim 3.8 of [ASS23]) glues local polynomials `R_i`, one for each
selected edge of a star or a matching, into one global polynomial, given that they are pairwise
consistent (Claim 6.7). This file proves the matching case
(`claim65_matching_globalPolynomial_of_pairwiseSubstitution`), following Appendix C.2 of
TR26-152: change variables so that the coordinate of the second endpoint of each selected edge
vanishes under its restriction, expand in the modified matching basis, and choose common
coefficients.

## References

* Amireddy, Behera, Srinivasan, Sudan, Willumsgaard, *Low-Degree Testing Over Boolean Slices*,
  ECCC TR26-152.
* [ASS23]: Amireddy, Srinivasan, Sudan, *Low-Degree Testing over Grids*.
-/

namespace Slice.LowDegreeTest

open scoped BigOperators

noncomputable section

/-! ### Appendix C.2 substitution maps for matching gluing

The matching case of Claim 6.9 restricts a polynomial to a selected edge `{a, b}` by the
substitution `x_b := 1 - x_a`. These maps act on polynomials over the full coordinate set
`Fin N`; they are the restrictions in the hypothesis and conclusion of the gluing theorem at the
end of the file.
-/

/-- The map `Fin N → Fin N` sending `b` to `a` and fixing every other coordinate. -/
def claim65_edgeCollapse {N : ℕ} (a b : Fin N) : Fin N → Fin N :=
  fun k => if k = b then a else k

/-- Restriction of `p` to the edge `{a, b}`: the polynomial obtained by substituting
`x_b := 1 - x_a` (via `affinePairSubstitutePolynomial`). -/
def claim65_edgeSubstitute
    {N : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin N) (p : GroupPolynomial (Fin N) G) :
    GroupPolynomial (Fin N) G :=
  affinePairSubstitutePolynomial (claim65_edgeCollapse a b) b a p

/-- Restriction of `p` to two edges: first `x_b := 1 - x_a`, then `x_d := 1 - x_c`. -/
def claim65_twoEdgeSubstitute
    {N : ℕ} {G : Type*} [AddCommGroup G]
    (a b c d : Fin N) (p : GroupPolynomial (Fin N) G) :
    GroupPolynomial (Fin N) G :=
    affinePairSubstitutePolynomial (claim65_edgeCollapse c d) d c
    (claim65_edgeSubstitute a b p)

/-! ### Matching modified basis

The matching-case proof of Claim 6.9 uses the integer-valued coordinates
`y_k = x_k` away from right endpoints and
`y_{b_i} = x_{b_i} + x_{a_i} - 1` on a selected edge.  The following
declarations keep the coefficient group additive: the integer-valued basis
monomial acts on a coefficient by repeated addition.
-/

/-- A Boolean value as the integer `0` or `1`. -/
def claim65_bitInt (v : Bool) : ℤ :=
  if v then 1 else 0

/-- The modified matching coordinate `y_k` at `x`, for the edges `{a i, b i}`:
`y_k = x_k + ∑_{i : b i = k} (x_{a i} - 1)`, which is `x_{b_i} + x_{a_i} - 1` at a right
endpoint `k = b i` and `x_k` elsewhere. -/
def claim65_matchingBasisCoordinate
    {N t : ℕ} (a b : Fin t → Fin N) (x : BooleanCube N) (k : Fin N) : ℤ :=
  claim65_bitInt (x k) +
    ∑ i : Fin t, if b i = k then claim65_bitInt (x (a i)) - 1 else 0

/-- The modified matching basis monomial `(∏_{k ∈ S} y_k) • c` at `x`. -/
def claim65_matchingBasisMonomialValue
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (c : G) (S : Finset (Fin N))
    (x : BooleanCube N) : G :=
  (∏ k ∈ S, claim65_matchingBasisCoordinate a b x k) • c

/-- Evaluation of `p` in the modified matching basis: each term `(c, S)` of `p` is read as
`c • ∏_{k ∈ S} y_k` rather than `c • ∏_{k ∈ S} x_k`. -/
def claim65_matchingBasisEval
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (p : GroupPolynomial (Fin N) G)
    (x : BooleanCube N) : G :=
  (p.terms.map fun t => claim65_matchingBasisMonomialValue a b t.1 t.2 x).sum

/-- The standard monomial `c x_k` written in the modified matching basis: `c (y_k - y_{a_i} + 1)`
if `k = b i` is a right endpoint, and `c y_k` otherwise (see `claim65_standardBasisFactor_eval`). -/
noncomputable def claim65_standardBasisFactor
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (k : Fin N) (c : G) :
    GroupPolynomial (Fin N) G := by
  classical
  exact if h : ∃ i, b i = k then
    let i := Classical.choose h
    ⟨[(c, {k}), (-c, {a i}), (c, ∅)]⟩
  else
    ⟨[(c, {k})]⟩

/-- The modified coordinate `c y_k` written as a standard polynomial: `c (x_k + x_{a_i} - 1)` if
`k = b i` is a right endpoint, and `c x_k` otherwise. -/
noncomputable def claim65_matchingBasisFactor
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (k : Fin N) (c : G) :
    GroupPolynomial (Fin N) G := by
  classical
  exact if h : ∃ i, b i = k then
    let i := Classical.choose h
    ⟨[(c, {k}), (c, {a i}), (-c, ∅)]⟩
  else
    ⟨[(c, {k})]⟩

lemma claim65_matchingBasisFactor_support_cases
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (k : Fin N) (c : G)
    (w : G × Finset (Fin N))
    (hw : w ∈ (claim65_matchingBasisFactor a b k c).terms) :
    w.2 = {k} ∨
      (∃ i, b i = k ∧ w.2 = {a i}) ∨
        w.2 = ∅ := by
  classical
  by_cases hk : ∃ i, b i = k
  · let i := Classical.choose hk
    have hfactor :
        claim65_matchingBasisFactor a b k c =
          ⟨[(c, {k}), (c, {a i}), (-c, ∅)]⟩ := by
      rw [claim65_matchingBasisFactor]
      split
      · next h =>
          have hchoose : Classical.choose h = i := by
            apply congrArg Classical.choose
            exact Subsingleton.elim h hk
          simp [hchoose, i]
      · next h => exact (h hk).elim
    rw [hfactor] at hw
    have hw_cases :
        w = (c, {k}) ∨ w = (c, {a i}) ∨ w = (-c, ∅) := by
      simpa using hw
    rcases hw_cases with h | h | h
    · exact Or.inl (congrArg Prod.snd h)
    · exact Or.inr (Or.inl ⟨i, Classical.choose_spec hk,
        congrArg Prod.snd h⟩)
    · exact Or.inr (Or.inr (congrArg Prod.snd h))
  · have hfactor :
        claim65_matchingBasisFactor a b k c = ⟨[(c, {k})]⟩ := by
      rw [claim65_matchingBasisFactor]
      split
      · next h => exact (hk h).elim
      · next h => rfl
    rw [hfactor] at hw
    have hw_case : w = (c, {k}) := by
      simpa using hw
    exact Or.inl (congrArg Prod.snd hw_case)

lemma claim65_matchingRight_injective
    {N t : ℕ} (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j})) :
    Function.Injective b := by
  intro i j hij
  by_contra hne
  have hd := hdisjoint i j hne
  have hmemi : b i ∈ ({a i, b i} : Finset (Fin N)) := by simp
  have hmemj : b i ∈ ({a j, b j} : Finset (Fin N)) := by
    rw [← hij]
    simp
  exact (Finset.disjoint_left.mp hd) hmemi hmemj

lemma claim65_matchingBasisCoordinate_rightEndpoint
    {N t : ℕ} (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j})) :
    ∀ (x : BooleanCube N) (i : Fin t),
      claim65_matchingBasisCoordinate a b x (b i) =
        claim65_bitInt (x (b i)) + claim65_bitInt (x (a i)) - 1 := by
  have hb : Function.Injective b :=
    claim65_matchingRight_injective a b hdisjoint
  intro x i
  unfold claim65_matchingBasisCoordinate
  rw [Finset.sum_eq_single i]
  · abel_nf
  · intro j _ hji
    have hbj : b j ≠ b i := by
      intro h
      exact hji (hb h)
    simp [hbj]
  · intro hnot
    exact (hnot (Finset.mem_univ i)).elim

lemma claim65_matchingBasisCoordinate_leftEndpoint
    {N t : ℕ} (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j})) :
    ∀ (x : BooleanCube N) (i : Fin t),
      claim65_matchingBasisCoordinate a b x (a i) =
        claim65_bitInt (x (a i)) := by
  intro x i
  unfold claim65_matchingBasisCoordinate
  have hzero :
      ∀ j : Fin t, (if b j = a i then claim65_bitInt (x (a j)) - 1 else 0) = 0 := by
    intro j
    by_cases hji : j = i
    · subst j
      by_cases hba : b i = a i
      · exact (hedge i hba.symm).elim
      · simp [hba]
    · have hbj : b j ≠ a i := by
        intro h
        have hmemj : b j ∈ ({a j, b j} : Finset (Fin N)) := by simp
        have hmembi : b j ∈ ({a i, b i} : Finset (Fin N)) := by
          rw [h]
          simp
        exact (Finset.disjoint_left.mp (hdisjoint j i hji)) hmemj hmembi
      simp [hbj]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j hj
    exact hzero j

lemma claim65_standardBasisFactor_eval
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (k : Fin N) (c : G) (x : BooleanCube N) :
    claim65_matchingBasisEval a b (claim65_standardBasisFactor a b k c) x =
      GroupPolynomial.monomialEval (fun b k => b k) c {k} x := by
  classical
  by_cases hk : ∃ i, b i = k
  · let i := Classical.choose hk
    have hbi : b i = k := Classical.choose_spec hk
    have hright :=
      claim65_matchingBasisCoordinate_rightEndpoint a b hdisjoint x i
    have hleft := claim65_matchingBasisCoordinate_leftEndpoint
      a b hedge hdisjoint x i
    have hcoord :
        claim65_matchingBasisCoordinate a b x k =
          claim65_bitInt (x k) + claim65_bitInt (x (a i)) - 1 := by
      simpa [hbi] using hright
    rw [show claim65_standardBasisFactor a b k c =
      ⟨[(c, {k}), (-c, {a i}), (c, ∅)]⟩ by
        simp [claim65_standardBasisFactor, hk, i]]
    unfold claim65_matchingBasisEval
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      claim65_matchingBasisMonomialValue, Finset.prod_singleton,
      Finset.prod_empty, one_smul]
    rw [hcoord, hleft]
    simp only [GroupPolynomial.monomialEval]
    by_cases hkb : x k = true <;> by_cases hab : x (a i) = true <;>
      simp [claim65_bitInt, hkb, hab, sub_eq_add_neg]
  · have hsum :
        (∑ i : Fin t, if b i = k then claim65_bitInt (x (a i)) - 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hbi : b i ≠ k := by
        intro h
        exact hk ⟨i, h⟩
      simp [hbi]
    have hcoord :
        claim65_matchingBasisCoordinate a b x k = claim65_bitInt (x k) := by
      unfold claim65_matchingBasisCoordinate
      rw [hsum]
      simp
    rw [show claim65_standardBasisFactor a b k c =
      ⟨[(c, {k})]⟩ by
        simp [claim65_standardBasisFactor, hk]]
    unfold claim65_matchingBasisEval
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      claim65_matchingBasisMonomialValue, Finset.prod_singleton]
    rw [hcoord]
    simp [GroupPolynomial.monomialEval, claim65_bitInt]

lemma claim65_prod_union_singleton
    {N : ℕ} (f : Fin N → ℤ) (T : Finset (Fin N)) (k : Fin N)
    (hk : f k = 0 ∨ f k = 1) :
    (∏ j ∈ T ∪ {k}, f j) = f k * (∏ j ∈ T, f j) := by
  by_cases hmem : k ∈ T
  · rw [Finset.union_singleton, Finset.insert_eq_of_mem hmem]
    rcases hk with hk | hk
    · have hz : (∏ j ∈ T, f j) = 0 := Finset.prod_eq_zero hmem hk
      rw [hz]
      simp
    · simp [hk]
  · rw [Finset.prod_union (Finset.disjoint_singleton_right.mpr hmem)]
    simp [mul_comm]

lemma claim65_standardBasisScalar
    {G : Type*} [AddCommGroup G] (p q r : ℤ) (c : G) :
    ((p + r - 1) * q) • c + ((r * q) • (-c) + q • c) = p • q • c := by
  calc
    ((p + r - 1) * q) • c + ((r * q) • (-c) + q • c) =
        ((p + r - 1) * q) • c - (r * q) • c + q • c := by
          rw [smul_neg]
          abel
    _ = (((p + r - 1) * q) - r * q) • c + q • c := by
          rw [sub_zsmul]
          abel
    _ = (((p + r - 1) * q) - r * q + q) • c := by
          rw [add_zsmul]
    _ = (p * q) • c := by
          congr 1
          ring
    _ = p • q • c := by
          rw [mul_zsmul]

/-- Multiplication of a polynomial in the modified basis by the standard coordinate `x_k`, using
`claim65_standardBasisFactor` (variables are multilinear, so supports are united). -/
noncomputable def claim65_standardBasisFactorMultiply
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (k : Fin N)
    (p : GroupPolynomial (Fin N) G) : GroupPolynomial (Fin N) G :=
  ⟨p.terms.flatMap (fun t =>
    (claim65_standardBasisFactor a b k t.1).terms.map
      (fun u => (u.1, t.2 ∪ u.2)))⟩

lemma claim65_standardBasisFactorMultiply_monomial
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (k : Fin N) (c : G) (T : Finset (Fin N)) (x : BooleanCube N)
    (hnot : ∀ i, b i = k → k ∉ T) :
    claim65_matchingBasisEval a b
        (claim65_standardBasisFactorMultiply a b k ⟨[(c, T)]⟩) x =
      claim65_bitInt (x k) •
        claim65_matchingBasisMonomialValue a b c T x := by
  classical
  let f := claim65_matchingBasisCoordinate a b x
  unfold claim65_standardBasisFactorMultiply claim65_matchingBasisEval
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.map_nil, List.sum_append]
  by_cases hk : ∃ i, b i = k
  · let i := Classical.choose hk
    have hbi : b i = k := Classical.choose_spec hk
    have hright := claim65_matchingBasisCoordinate_rightEndpoint a b hdisjoint x i
    have hcoord : f k = claim65_bitInt (x k) + claim65_bitInt (x (a i)) - 1 := by
      simpa [f, hbi] using hright
    have hcoord' :
        claim65_matchingBasisCoordinate a b x k =
          claim65_bitInt (x k) + claim65_bitInt (x (a i)) - 1 := by
      simpa [f] using hcoord
    have hleft := claim65_matchingBasisCoordinate_leftEndpoint
      a b hedge hdisjoint x i
    have hfa : f (a i) = claim65_bitInt (x (a i)) := by
      simpa [f] using hleft
    have hprod_k :
        (∏ j ∈ T ∪ {k}, f j) = f k * (∏ j ∈ T, f j) := by
      rw [Finset.prod_union (Finset.disjoint_singleton_right.mpr (hnot i hbi))]
      simp [mul_comm]
    have hprod_a :
        (∏ j ∈ T ∪ {a i}, f j) = f (a i) * (∏ j ∈ T, f j) := by
      apply claim65_prod_union_singleton
      rw [hfa]
      by_cases hax : x (a i) <;> simp [claim65_bitInt, hax]
    have hprod_k' :
        (∏ j ∈ T ∪ {k}, claim65_matchingBasisCoordinate a b x j) =
          claim65_matchingBasisCoordinate a b x k *
            (∏ j ∈ T, claim65_matchingBasisCoordinate a b x j) := by
      simpa [f] using hprod_k
    have hprod_a' :
        (∏ j ∈ T ∪ {a i}, claim65_matchingBasisCoordinate a b x j) =
          claim65_matchingBasisCoordinate a b x (a i) *
            (∏ j ∈ T, claim65_matchingBasisCoordinate a b x j) := by
      simpa [f] using hprod_a
    rw [show claim65_standardBasisFactor a b k c =
      ⟨[(c, {k}), (-c, {a i}), (c, ∅)]⟩ by
        simp [claim65_standardBasisFactor, hk, i]]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      claim65_matchingBasisMonomialValue, Finset.union_empty]
    rw [hprod_k', hprod_a', hcoord', hleft]
    simp only [add_zero]
    change
      ((claim65_bitInt (x k) + claim65_bitInt (x (a i)) - 1) *
          (∏ j ∈ T, claim65_matchingBasisCoordinate a b x j)) • c +
        ((claim65_bitInt (x (a i)) *
            (∏ j ∈ T, claim65_matchingBasisCoordinate a b x j)) • (-c) +
          (∏ j ∈ T, claim65_matchingBasisCoordinate a b x j) • c) =
        claim65_bitInt (x k) •
          ((∏ j ∈ T, claim65_matchingBasisCoordinate a b x j) • c)
    exact claim65_standardBasisScalar
      (claim65_bitInt (x k))
      (∏ j ∈ T, claim65_matchingBasisCoordinate a b x j)
      (claim65_bitInt (x (a i))) c
  · have hsum :
        (∑ i : Fin t, if b i = k then claim65_bitInt (x (a i)) - 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hbi : b i ≠ k := by
        intro h
        exact hk ⟨i, h⟩
      simp [hbi]
    have hcoord : f k = claim65_bitInt (x k) := by
      unfold f claim65_matchingBasisCoordinate
      rw [hsum]
      simp
    have hcoord' :
        claim65_matchingBasisCoordinate a b x k = claim65_bitInt (x k) := by
      simpa [f] using hcoord
    have hprod :
        (∏ j ∈ T ∪ {k}, f j) = f k * (∏ j ∈ T, f j) := by
      apply claim65_prod_union_singleton
      rw [hcoord]
      by_cases hkx : x k <;> simp [claim65_bitInt, hkx]
    have hprod' :
        (∏ j ∈ T ∪ {k}, claim65_matchingBasisCoordinate a b x j) =
          claim65_matchingBasisCoordinate a b x k *
            (∏ j ∈ T, claim65_matchingBasisCoordinate a b x j) := by
      simpa [f] using hprod
    rw [show claim65_standardBasisFactor a b k c =
      ⟨[(c, {k})]⟩ by
        simp [claim65_standardBasisFactor, hk]]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      claim65_matchingBasisMonomialValue]
    rw [hprod', hcoord']
    simp only [smul_smul, add_zero]

/-- `U` arises from `T` by expanding the standard monomial `x_T` in the modified basis: for
disjoint index sets `R` and `D` of edges whose right endpoints lie in `T`, the right endpoints of
`R ∪ D` are removed and the left endpoints of `R` are added. -/
def claim65_standardExpansionRelation
    {N t : ℕ} (a b : Fin t → Fin N)
    (T U : Finset (Fin N)) : Prop :=
  ∃ R D : Finset (Fin t),
    Disjoint R D ∧
    (∀ i ∈ R ∪ D, b i ∈ T) ∧
    U = (T \ (R.image b ∪ D.image b)) ∪ R.image a

lemma claim65_standardFactorMultiply_relation
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (T : Finset (Fin N))
    (p : GroupPolynomial (Fin N) G)
    (hp : ∀ u ∈ p.terms, claim65_standardExpansionRelation a b T u.2)
    (k : Fin N) (hkT : k ∉ T)
    (u : G × Finset (Fin N))
    (hu : u ∈ (claim65_standardBasisFactorMultiply a b k p).terms) :
    claim65_standardExpansionRelation a b (insert k T) u.2 := by
  classical
  simp only [claim65_standardBasisFactorMultiply] at hu
  rcases List.mem_flatMap.mp hu with ⟨v, hv, hu⟩
  rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
  rcases hp v hv with ⟨R, D, hRD, hmem, hform⟩
  let B := R.image b ∪ D.image b
  let A := R.image a
  have hB : k ∉ B := by
    intro hkB
    rcases Finset.mem_union.mp hkB with hkB | hkB
    · rcases Finset.mem_image.mp hkB with ⟨j, hj, hbj⟩
      have hbT := hmem j (Finset.mem_union_left D hj)
      exact hkT (by rw [← hbj]; exact hbT)
    · rcases Finset.mem_image.mp hkB with ⟨j, hj, hbj⟩
      have hbT := hmem j (Finset.mem_union_right R hj)
      exact hkT (by rw [← hbj]; exact hbT)
  by_cases hk : ∃ i, b i = k
  · let i := Classical.choose hk
    have hbi : b i = k := Classical.choose_spec hk
    have hiRD : i ∉ R ∪ D := by
      intro hi
      have hbkT := hmem i hi
      exact hkT (by simpa [hbi] using hbkT)
    have hreplace :
        (insert k T \ insert k B) ∪ insert (a i) A =
          (T \ B) ∪ A ∪ {a i} := by
      ext z
      by_cases hz : z = k <;> by_cases hza : z = a i <;>
        simp [hz, hza, hkT, hB]
    have hdelete :
        (insert k T \ insert k B) ∪ A =
          (T \ B) ∪ A := by
      ext z
      by_cases hz : z = k <;>
        simp [hz, hkT, hB]
    have hw_cases :
        w = (v.1, {k}) ∨ w = (-v.1, {a i}) ∨ w = (v.1, ∅) := by
      simpa [claim65_standardBasisFactor, hk, i] using hw
    rcases hw_cases with rfl | rfl | rfl
    · refine ⟨R, D, hRD, ?_, ?_⟩
      · intro j hj
        exact Finset.mem_insert.mpr (Or.inr (hmem j hj))
      · rw [hform]
        rw [show (insert k T \ B) ∪ A = (T \ B) ∪ A ∪ {k} by
          ext z
          by_cases hz : z = k <;> simp [hz, hkT, hB]]
    · refine ⟨insert i R, D, ?_, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro j hjR hjD
        rcases Finset.mem_insert.mp hjR with rfl | hjR
        · exact hiRD (Finset.mem_union_right R hjD)
        · exact (Finset.disjoint_left.mp hRD) hjR hjD
      · intro j hj
        rcases Finset.mem_union.mp hj with hjR | hjD
        · rcases Finset.mem_insert.mp hjR with rfl | hjR
          · exact Finset.mem_insert.mpr (Or.inl hbi)
          · exact Finset.mem_insert.mpr
              (Or.inr (hmem j (Finset.mem_union_left D hjR)))
        · exact Finset.mem_insert.mpr
            (Or.inr (hmem j (Finset.mem_union_right R hjD)))
      · rw [Finset.image_insert, Finset.image_insert, hbi]
        rw [hform]
        simp_all [B, A]
    · refine ⟨R, insert i D, ?_, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro j hjR hjD
        rcases Finset.mem_insert.mp hjD with rfl | hjD
        · exact hiRD (Finset.mem_union_left D hjR)
        · exact (Finset.disjoint_left.mp hRD) hjR hjD
      · intro j hj
        rcases Finset.mem_union.mp hj with hjR | hjD
        · exact Finset.mem_insert.mpr
            (Or.inr (hmem j (Finset.mem_union_left D hjR)))
        · rcases Finset.mem_insert.mp hjD with rfl | hjD
          · exact Finset.mem_insert.mpr (Or.inl hbi)
          · exact Finset.mem_insert.mpr
              (Or.inr (hmem j (Finset.mem_union_right R hjD)))
      · rw [Finset.image_insert, hbi]
        rw [hform]
        simp_all [B, A]
  · have hw_cases : w = (v.1, {k}) := by
      simpa [claim65_standardBasisFactor, hk] using hw
    rcases hw_cases with rfl
    refine ⟨R, D, hRD, ?_, ?_⟩
    · intro j hj
      exact Finset.mem_insert.mpr (Or.inr (hmem j hj))
    · rw [hform]
      rw [show (insert k T \ B) ∪ A = (T \ B) ∪ A ∪ {k} by
        ext z
        by_cases hz : z = k <;> simp [hz, hkT, hB]]

/-- The set `T` together with the left endpoints `a i` of every edge whose right endpoint `b i`
lies in `T`. -/
def claim65_standardSupportClosure
    {N t : ℕ} (a b : Fin t → Fin N) (T : Finset (Fin N)) :
    Finset (Fin N) :=
  T ∪ (Finset.univ.filter (fun i => b i ∈ T)).image a

/-- A list of coordinates is valid for the expansion starting from `T` if, processing the list in
order and inserting each coordinate into `T` after it is processed, every coordinate that is a
right endpoint lies outside the support closure of the current `T`. -/
def claim65_standardListValid
    {N t : ℕ} (a b : Fin t → Fin N) (T : Finset (Fin N)) :
    List (Fin N) → Prop
  | [] => True
  | k :: ks =>
      (∀ i, b i = k → k ∉ claim65_standardSupportClosure a b T) ∧
        claim65_standardListValid a b (insert k T) ks

lemma claim65_standardSupportClosure_mono
    {N t : ℕ} (a b : Fin t → Fin N) {T U : Finset (Fin N)}
    (hTU : T ⊆ U) :
    claim65_standardSupportClosure a b T ⊆
      claim65_standardSupportClosure a b U := by
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · exact Finset.mem_union.mpr (Or.inl (hTU hj))
  · rcases Finset.mem_image.mp hj with ⟨i, hi, hji⟩
    refine Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨i, ?_, hji⟩))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hTU (Finset.mem_filter.mp hi).2⟩

lemma claim65_rightEndpoint_not_mem_standardSupportClosure
    {N t : ℕ} (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (T : Finset (Fin N)) (i : Fin t) (k : Fin N)
    (hbi : b i = k) (hkT : k ∉ T) :
    k ∉ claim65_standardSupportClosure a b T := by
  intro hk
  rcases Finset.mem_union.mp hk with hk | hk
  · exact hkT hk
  · rcases Finset.mem_image.mp hk with ⟨j, hj, hja⟩
    by_cases hji : j = i
    · subst j
      exact hedge i (hja.trans hbi.symm)
    · have hd := hdisjoint i j (Ne.symm hji)
      have hmemi : k ∈ ({a i, b i} : Finset (Fin N)) := by
        simp [hbi]
      have hmemj : k ∈ ({a j, b j} : Finset (Fin N)) := by
        simp [hja]
      exact (Finset.disjoint_left.mp hd) hmemi hmemj

lemma claim65_standardBasisFactorMultiply_support
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (T : Finset (Fin N))
    (p : GroupPolynomial (Fin N) G)
    (hp : ∀ u ∈ p.terms, u.2 ⊆ claim65_standardSupportClosure a b T)
    (k : Fin N) (u : G × Finset (Fin N))
    (hu : u ∈ (claim65_standardBasisFactorMultiply a b k p).terms) :
    u.2 ⊆ claim65_standardSupportClosure a b (insert k T) := by
  classical
  simp only [claim65_standardBasisFactorMultiply] at hu
  rcases List.mem_flatMap.mp hu with ⟨v, hv, hu⟩
  rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
  have hvsub := hp v hv
  have hmono : claim65_standardSupportClosure a b T ⊆
      claim65_standardSupportClosure a b (insert k T) :=
    claim65_standardSupportClosure_mono a b (by simp)
  have hvsub' : v.2 ⊆ claim65_standardSupportClosure a b (insert k T) :=
    fun j hj => hmono (hvsub hj)
  intro j hj
  have hjv : j ∈ v.2 ∨ j ∈ w.2 := by
    simpa using (Finset.mem_union.mp hj)
  rcases hjv with hjv | hjw
  · exact hvsub' hjv
  · by_cases hk : ∃ i, b i = k
    · let i := Classical.choose hk
      have hbi : b i = k := Classical.choose_spec hk
      have hw_cases :
          w = (v.1, {k}) ∨ w = (-v.1, {a i}) ∨ w = (v.1, ∅) := by
        simpa [claim65_standardBasisFactor, hk, i] using hw
      rcases hw_cases with rfl | rfl | rfl
      · have hjk : j = k := Finset.mem_singleton.mp hjw
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_insert.mpr (Or.inl hjk)))
      · have hjai : j = a i := Finset.mem_singleton.mp hjw
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              exact Finset.mem_insert.mpr (Or.inl hbi)⟩,
            hjai.symm⟩))
      · simp at hjw
    · have hw_cases : w = (v.1, {k}) := by
        simpa [claim65_standardBasisFactor, hk] using hw
      rcases hw_cases with rfl
      have hjk : j = k := Finset.mem_singleton.mp hjw
      exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_insert.mpr (Or.inl hjk)))

lemma claim65_standardListValid_of_nodup
    {N t : ℕ} (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (T : Finset (Fin N)) (ks : List (Fin N))
    (hnodup : ks.Nodup)
    (hT : Disjoint T ks.toFinset) :
    claim65_standardListValid a b T ks := by
  induction ks generalizing T with
  | nil => simp [claim65_standardListValid]
  | cons k ks ih =>
      have hkT : k ∉ T := by
        intro hk
        have hnot := (Finset.disjoint_left.mp hT) hk
        exact hnot (by simp)
      have hhead : ∀ i, b i = k →
          k ∉ claim65_standardSupportClosure a b T := by
        intro i hbi
        exact claim65_rightEndpoint_not_mem_standardSupportClosure
          a b hedge hdisjoint T i k hbi hkT
      refine ⟨hhead, ih (T := insert k T) ?_ ?_⟩
      · exact hnodup.tail
      · have hkn : k ∉ ks := by
          simpa using (List.nodup_cons.mp hnodup).1
        apply Finset.disjoint_left.mpr
        intro j hjT hjks
        rcases Finset.mem_insert.mp hjT with rfl | hjT
        · exact hkn (by simpa using hjks)
        · have hjall : j ∈ (k :: ks).toFinset := by
            simp [hjks]
          exact (Finset.disjoint_left.mp hT) hjT hjall

lemma claim65_standardFactorMultiply_eval
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (T : Finset (Fin N)) (p : GroupPolynomial (Fin N) G)
    (hp : ∀ u ∈ p.terms, u.2 ⊆ claim65_standardSupportClosure a b T)
    (k : Fin N) (x : BooleanCube N)
    (hgood : ∀ i, b i = k →
      k ∉ claim65_standardSupportClosure a b T) :
    claim65_matchingBasisEval a b
        (claim65_standardBasisFactorMultiply a b k p) x =
      claim65_bitInt (x k) • claim65_matchingBasisEval a b p x := by
  classical
  cases p with
  | mk terms =>
    induction terms with
    | nil =>
      simp [claim65_standardBasisFactorMultiply, claim65_matchingBasisEval]
    | cons u us ih =>
      simp only [claim65_standardBasisFactorMultiply, claim65_matchingBasisEval,
        List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
      have hnot : ∀ i, b i = k → k ∉ u.2 := by
        intro i hbi hku
        exact (hgood i hbi) (hp u (by simp) hku)
      have hmono := claim65_standardBasisFactorMultiply_monomial
        a b hedge hdisjoint k u.1 u.2 x hnot
      have hmono' :
          (List.map
            ((fun v : G × Finset (Fin N) =>
              claim65_matchingBasisMonomialValue a b v.1 v.2 x) ∘
              (fun v => (v.1, u.2 ∪ v.2)))
            (claim65_standardBasisFactor a b k u.1).terms).sum =
            claim65_bitInt (x k) •
              claim65_matchingBasisMonomialValue a b u.1 u.2 x := by
        simpa only [claim65_standardBasisFactorMultiply, claim65_matchingBasisEval,
          List.flatMap_cons, List.flatMap_nil, List.map_append,
          List.map_map, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, Function.comp_apply] using hmono
      have hp_tail : ∀ z ∈ ({ terms := us } : GroupPolynomial (Fin N) G).terms,
          z.2 ⊆ claim65_standardSupportClosure a b T := by
        intro z hz
        exact hp z (by simp [hz])
      have htail := ih hp_tail
      have htail' :
          (List.map (fun t =>
            claim65_matchingBasisMonomialValue a b t.1 t.2 x)
            (List.flatMap
              (fun t =>
                List.map (fun v => (v.1, t.2 ∪ v.2))
                  (claim65_standardBasisFactor a b k t.1).terms) us)).sum =
            claim65_bitInt (x k) •
              (List.map (fun t =>
                claim65_matchingBasisMonomialValue a b t.1 t.2 x) us).sum := by
        simpa only [claim65_standardBasisFactorMultiply, claim65_matchingBasisEval,
          List.map_append, List.sum_append, List.map_map] using htail
      rw [hmono', htail', ← smul_add]
      simp only [List.map_cons, List.sum_cons]

/-- The standard monomial `c x_S` written in the modified matching basis, built by multiplying in
the coordinates of `S` one at a time with `claim65_standardBasisFactorMultiply`. -/
noncomputable def claim65_standardBasisMonomialPolynomial
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (S : Finset (Fin N)) (c : G) :
    GroupPolynomial (Fin N) G :=
  S.toList.foldl
    (fun p k => claim65_standardBasisFactorMultiply a b k p)
    ⟨[(c, ∅)]⟩

lemma claim65_standardBasisFold_eval
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (T : Finset (Fin N)) (ks : List (Fin N))
    (p : GroupPolynomial (Fin N) G)
    (hp : ∀ u ∈ p.terms, u.2 ⊆ claim65_standardSupportClosure a b T)
    (hvalid : claim65_standardListValid a b T ks) (x : BooleanCube N) :
    claim65_matchingBasisEval a b
        (ks.foldl
          (fun p k => claim65_standardBasisFactorMultiply a b k p) p) x =
      (ks.map (fun k => claim65_bitInt (x k))).prod •
        claim65_matchingBasisEval a b p x := by
  induction ks generalizing T p with
  | nil => simp
  | cons k ks ih =>
      rw [List.foldl_cons]
      have hstep := claim65_standardFactorMultiply_eval
        a b hedge hdisjoint T p hp k x hvalid.1
      have hpnext :
          ∀ u ∈ (claim65_standardBasisFactorMultiply a b k p).terms,
            u.2 ⊆ claim65_standardSupportClosure a b (insert k T) := by
        intro u hu
        exact claim65_standardBasisFactorMultiply_support a b T p hp k u hu
      have htail := ih (T := insert k T)
        (p := claim65_standardBasisFactorMultiply a b k p) hpnext hvalid.2
      rw [htail, hstep]
      simp only [List.map_cons, List.prod_cons, smul_smul]
      rw [mul_comm]

lemma claim65_standardBasisMonomialPolynomial_eval
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (c : G) (x : BooleanCube N) :
    claim65_matchingBasisEval a b
        (claim65_standardBasisMonomialPolynomial a b S c) x =
      GroupPolynomial.monomialEval (fun b k => b k) c S x := by
  unfold claim65_standardBasisMonomialPolynomial
  have hfold := claim65_standardBasisFold_eval a b hedge hdisjoint
    (∅ : Finset (Fin N)) S.toList (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G)
    (by
      intro u hu
      simp at hu
      subst u
      simp [claim65_standardSupportClosure])
    (claim65_standardListValid_of_nodup a b hedge hdisjoint
      (∅ : Finset (Fin N)) S.toList (Finset.nodup_toList S) (by simp)) x
  rw [hfold]
  have hbase :
      claim65_matchingBasisEval a b (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G) x = c := by
    simp [claim65_matchingBasisEval, claim65_matchingBasisMonomialValue]
  rw [hbase, Finset.prod_map_toList]
  simp only [GroupPolynomial.monomialEval]
  have hprod :
      (∏ k ∈ S, claim65_bitInt (x k)) =
        ∏ k ∈ S, if x k = true then 1 else 0 := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [claim65_bitInt]
  rw [hprod, Finset.prod_boole]
  simp

lemma claim65_standardBasisFold_relation
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (T : Finset (Fin N)) (ks : List (Fin N))
    (p : GroupPolynomial (Fin N) G)
    (hp : ∀ u ∈ p.terms,
      claim65_standardExpansionRelation a b T u.2)
    (hnodup : ks.Nodup)
    (hT : Disjoint T ks.toFinset)
    (hvalid : claim65_standardListValid a b T ks) :
    ∀ u ∈ (ks.foldl
        (fun p k => claim65_standardBasisFactorMultiply a b k p) p).terms,
      claim65_standardExpansionRelation a b (T ∪ ks.toFinset) u.2 := by
  induction ks generalizing T p with
  | nil =>
      intro u hu
      simpa using hp u hu
  | cons k ks ih =>
      have hkT : k ∉ T := by
        intro hk
        have hnot := (Finset.disjoint_left.mp hT) hk
        exact hnot (by simp)
      have hpnext : ∀ u ∈
          (claim65_standardBasisFactorMultiply a b k p).terms,
          claim65_standardExpansionRelation a b (insert k T) u.2 := by
        intro u hu
        exact claim65_standardFactorMultiply_relation
          a b T p hp k hkT u hu
      have hkn : k ∉ ks := by
        simpa using (List.nodup_cons.mp hnodup).1
      have hTnext : Disjoint (insert k T) ks.toFinset := by
        apply Finset.disjoint_left.mpr
        intro j hjT hjks
        rcases Finset.mem_insert.mp hjT with rfl | hjT
        · exact hkn (by simpa using hjks)
        · have hjall : j ∈ (k :: ks).toFinset := by
            simp [hjks]
          exact (Finset.disjoint_left.mp hT) hjT hjall
      have htail := ih (T := insert k T)
        (p := claim65_standardBasisFactorMultiply a b k p)
        hpnext hnodup.tail hTnext hvalid.2
      intro u hu
      have htail' := htail u hu
      simpa [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
        using htail'

lemma claim65_standardBasisMonomialPolynomial_relation
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (c : G)
    (u : G × Finset (Fin N))
    (hu : u ∈ (claim65_standardBasisMonomialPolynomial a b S c).terms) :
    claim65_standardExpansionRelation a b S u.2 := by
  unfold claim65_standardBasisMonomialPolynomial at hu
  have hrel := claim65_standardBasisFold_relation a b
    (T := (∅ : Finset (Fin N)))
    (ks := S.toList)
    (p := (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G))
    (by
      intro v hv
      simp at hv
      subst v
      refine ⟨∅, ∅, by simp, ?_, ?_⟩
      · simp
      · simp)
    (Finset.nodup_toList S)
    (by simp)
    (claim65_standardListValid_of_nodup a b
      hedge hdisjoint (∅ : Finset (Fin N)) S.toList
      (Finset.nodup_toList S) (by simp))
    u hu
  simpa using hrel

lemma claim65_standardExpansionRelation_eq_or_paperGradedLexLt
    {N t : ℕ}
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (S U : Finset (Fin N))
    (hrel : claim65_standardExpansionRelation a b S U) :
    U = S ∨ paperGradedLexLt U S := by
  classical
  rcases hrel with ⟨R, D, hRD, hmem, hform⟩
  have hbinj : Function.Injective b :=
    claim65_matchingRight_injective a b hdisjoint
  have hainj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hd := hdisjoint i j hne
    have hmi : a i ∈ ({a i, b i} : Finset (Fin N)) := by simp
    have hmj : a i ∈ ({a j, b j} : Finset (Fin N)) := by
      rw [← hij]
      simp
    exact (Finset.disjoint_left.mp hd) hmi hmj
  have hcross : ∀ i j, a i ≠ b j := by
    intro i j hij
    by_cases hij' : i = j
    · exact hedge i (hij' ▸ hij)
    · have hd := hdisjoint i j hij'
      have hmi : a i ∈ ({a i, b i} : Finset (Fin N)) := by simp
      have hmj : a i ∈ ({a j, b j} : Finset (Fin N)) := by
        rw [← hij]
        simp
      exact (Finset.disjoint_left.mp hd) hmi hmj
  let B : Finset (Fin N) := R.image b ∪ D.image b
  let A : Finset (Fin N) := R.image a
  let C : Finset (Fin N) := S \ B
  have hBsub : B ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzR | hzD
    · rcases Finset.mem_image.mp hzR with ⟨i, hi, rfl⟩
      exact hmem i (Finset.mem_union_left D hi)
    · rcases Finset.mem_image.mp hzD with ⟨i, hi, rfl⟩
      exact hmem i (Finset.mem_union_right R hi)
  have hBD : Disjoint (R.image b) (D.image b) := by
    apply Finset.disjoint_left.mpr
    intro z hzR hzD
    rcases Finset.mem_image.mp hzR with ⟨i, hi, hzi⟩
    rcases Finset.mem_image.mp hzD with ⟨j, hj, hzj⟩
    have hij : i = j := hbinj (hzi.trans hzj.symm)
    exact (Finset.disjoint_left.mp hRD) hi (hij ▸ hj)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    rcases Finset.mem_image.mp hzA with ⟨i, hi, hzi⟩
    rcases Finset.mem_union.mp hzB with hzR | hzD
    · rcases Finset.mem_image.mp hzR with ⟨j, hj, hzj⟩
      exact hcross i j (hzi.trans hzj.symm)
    · rcases Finset.mem_image.mp hzD with ⟨j, hj, hzj⟩
      exact hcross i j (hzi.trans hzj.symm)
  have hform' : U = C ∪ A := by
    simpa [C, B, A] using hform
  have hBcard : B.card = R.card + D.card := by
    change (R.image b ∪ D.image b).card = R.card + D.card
    rw [Finset.card_union_of_disjoint hBD,
      Finset.card_image_of_injective R hbinj,
      Finset.card_image_of_injective D hbinj]
  have hAcard : A.card = R.card := by
    exact Finset.card_image_of_injective R hainj
  have hCcard : C.card + B.card = S.card := by
    simpa [C, Finset.inter_eq_right.mpr hBsub] using
      (Finset.card_sdiff_add_card_inter S B)
  have hUcard : U.card ≤ C.card + A.card := by
    rw [hform']
    exact Finset.card_union_le C A
  have hUle : U.card ≤ S.card := by
    omega
  by_cases hcard : U.card = S.card
  · have hIcard : (C ∩ A).card = 0 := by
      have hUcard' := Finset.card_union_add_card_inter C A
      rw [hform'] at hcard
      omega
    have hDcard : D.card = 0 := by
      omega
    have hDempty : D = ∅ := Finset.card_eq_zero.mp hDcard
    have hCAdisj : Disjoint C A := by
      apply Finset.disjoint_left.mpr
      intro z hzC hzA
      have hzI : z ∈ C ∩ A := Finset.mem_inter.mpr ⟨hzC, hzA⟩
      rw [Finset.card_eq_zero.mp hIcard] at hzI
      simp at hzI
    have hS_partition : S = C ∪ B := by
      ext z
      constructor
      · intro hzS
        by_cases hzB : z ∈ B
        · exact Finset.mem_union_right C hzB
        · exact Finset.mem_union_left B (Finset.mem_sdiff.mpr ⟨hzS, hzB⟩)
      · intro hz
        rcases Finset.mem_union.mp hz with hzC | hzB
        · exact (Finset.mem_sdiff.mp hzC).1
        · exact hBsub hzB
    have hAS : Disjoint A S := by
      rw [hS_partition]
      apply Finset.disjoint_left.mpr
      intro z hzA hzS
      rcases Finset.mem_union.mp hzS with hzC | hzB
      · exact (Finset.disjoint_left.mp hCAdisj.symm hzA) hzC
      · exact (Finset.disjoint_left.mp hAB hzA) hzB
    have hSdiff : S \ U = B := by
      ext z
      constructor
      · intro hz
        have hzS := (Finset.mem_sdiff.mp hz).1
        have hznotU := (Finset.mem_sdiff.mp hz).2
        by_contra hznotB
        apply hznotU
        rw [hform']
        exact Finset.mem_union_left A (Finset.mem_sdiff.mpr ⟨hzS, hznotB⟩)
      · intro hzB
        apply Finset.mem_sdiff.mpr
        refine ⟨hBsub hzB, ?_⟩
        intro hzU
        rw [hform'] at hzU
        rcases Finset.mem_union.mp hzU with hzC | hzA
        · exact (Finset.mem_sdiff.mp hzC).2 hzB
        · exact (Finset.disjoint_left.mp hAB) hzA hzB
    have hUdiff : U \ S = A := by
      ext z
      constructor
      · intro hz
        have hzU := (Finset.mem_sdiff.mp hz).1
        have hznotS := (Finset.mem_sdiff.mp hz).2
        rw [hform'] at hzU
        rcases Finset.mem_union.mp hzU with hzC | hzA
        · exact (hznotS ((Finset.mem_sdiff.mp hzC).1)).elim
        · exact hzA
      · intro hzA
        apply Finset.mem_sdiff.mpr
        refine ⟨?_, ?_⟩
        rw [hform']
        exact Finset.mem_union_right C hzA
        exact (Finset.disjoint_left.mp hAS hzA)
    by_cases hUS : U = S
    · exact Or.inl hUS
    · apply Or.inr
      unfold paperGradedLexLt
      apply Or.inr
      refine ⟨hcard, ?_⟩
      have hR : R.Nonempty := by
        by_contra hR'
        have hRempty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR'
        apply hUS
        rw [hform']
        simp [C, B, A, hRempty, hDempty]
      let E : Finset (Fin N) := (U \ S) ∪ (S \ U)
      have hEnonempty : E.Nonempty := by
        rcases hR with ⟨i, hi⟩
        refine ⟨b i, ?_⟩
        exact Finset.mem_union_right (U \ S) (by
          rw [hSdiff]
          change b i ∈ R.image b ∪ D.image b
          have hbiR : b i ∈ R.image b :=
            Finset.mem_image.mpr ⟨i, hi, rfl⟩
          exact Finset.mem_union_left (D.image b) hbiR)
      let m := E.max' hEnonempty
      have hmE : m ∈ E := E.max'_mem hEnonempty
      have hmmax : ∀ z ∈ E, z ≤ m := by
        intro z hz
        exact E.le_max' z hz
      have hmB : m ∈ S \ U := by
        rcases Finset.mem_union.mp hmE with hmA | hmB
        · rcases Finset.mem_image.mp (hUdiff ▸ hmA) with ⟨i, hi, hmi⟩
          have hbi : b i ∈ S \ U := by
            rw [hSdiff]
            change b i ∈ R.image b ∪ D.image b
            have hbiR : b i ∈ R.image b :=
              Finset.mem_image.mpr ⟨i, hi, rfl⟩
            exact Finset.mem_union_left (D.image b) hbiR
          have hlt : m < b i := by
            rw [← hmi]
            exact horder i
          exact (Nat.not_lt_of_ge (hmmax (b i)
            (Finset.mem_union_right (U \ S) hbi)) hlt).elim
        · exact hmB
      refine ⟨m, ?_, ?_, hmB⟩
      · exact hmE
      · intro z hz
        exact hmmax z hz
  · exact Or.inr (Or.inl (by omega))

lemma claim65_standardFactorMultiply_top_support
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (T : Finset (Fin N)) (k : Fin N) (c : G)
    (V : Finset (Fin N)) (u : G × Finset (Fin N))
    (hkT : k ∉ T)
    (hrel : claim65_standardExpansionRelation a b T V)
    (hu : u ∈ (claim65_standardBasisFactor a b k c).terms)
    (hunion : V ∪ u.2 = insert k T) :
    V = T ∧ u.2 = {k} := by
  classical
  have hVcard : V.card ≤ T.card := by
    rcases claim65_standardExpansionRelation_eq_or_paperGradedLexLt
        a b hedge hdisjoint horder T V hrel with hEq | hLex
    · simp [hEq]
    · unfold paperGradedLexLt at hLex
      rcases hLex with hlt | ⟨heq, _⟩
      · omega
      · omega
  have htargetcard : (insert k T).card = T.card + 1 := by
    simp [hkT]
  by_cases hk : ∃ i, b i = k
  · let i := Classical.choose hk
    have hbi : b i = k := Classical.choose_spec hk
    have hu_cases :
        u = (c, {k}) ∨ u = (-c, {a i}) ∨ u = (c, ∅) := by
      simpa [claim65_standardBasisFactor, hk, i] using hu
    rcases hu_cases with rfl | rfl | rfl
    · have hkV : k ∉ V := by
        intro hkV
        have hVU : V ∪ {k} = V := by
          ext z
          simp [hkV]
        have hEq : V = insert k T := hVU.symm.trans hunion
        have hcard := congrArg Finset.card hEq
        simp [hkT] at hcard
        omega
      have hVsub : V ⊆ T := by
        intro z hz
        have hzU : z ∈ insert k T := by
          rw [← hunion]
          exact Finset.mem_union_left {k} hz
        rcases Finset.mem_insert.mp hzU with rfl | hzT
        · exact (hkV hz).elim
        · exact hzT
      have hTsub : T ⊆ V := by
        intro z hzT
        have hzU : z ∈ insert k T := Finset.mem_insert.mpr (Or.inr hzT)
        have hzUnion : z ∈ V ∪ {k} := by
          rw [hunion]
          exact hzU
        rcases Finset.mem_union.mp hzUnion with hzV | hzk
        · exact hzV
        · have hzT' : k ∈ T := by
            simpa [Finset.mem_singleton.mp hzk] using hzT
          exact (hkT hzT').elim
      exact ⟨Finset.Subset.antisymm hVsub hTsub, rfl⟩
    · have hai : a i ≠ k := by
        intro hai
        exact hedge i (hai.trans hbi.symm)
      have hkV : k ∈ V := by
        have hkU : k ∈ insert k T := by simp
        have hkUnion : k ∈ V ∪ {a i} := by
          rw [hunion]
          exact hkU
        rcases Finset.mem_union.mp hkUnion with hkV | hka
        · exact hkV
        · exact (hai (Finset.mem_singleton.mp hka).symm).elim
      have haiV : a i ∉ V := by
        intro haiV
        have hVU : V ∪ {a i} = V := by
          ext z
          simp [haiV]
        have hEq : V = insert k T := hVU.symm.trans hunion
        have hcard := congrArg Finset.card hEq
        simp [hkT] at hcard
        omega
      have haiT : a i ∈ T := by
        have haiU : a i ∈ insert k T := by
          rw [← hunion]
          exact Finset.mem_union_right V (Finset.mem_singleton.mpr rfl)
        rcases Finset.mem_insert.mp haiU with haik | haiT
        · exact (hai haik).elim
        · exact haiT
      have hVeq : V = T.erase (a i) ∪ {k} := by
        apply Finset.Subset.antisymm
        · intro z hzV
          have hzU : z ∈ insert k T := by
            rw [← hunion]
            exact Finset.mem_union_left {a i} hzV
          rcases Finset.mem_insert.mp hzU with rfl | hzT
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
          · by_cases hza : z = a i
            · exact (haiV (hza ▸ hzV)).elim
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hza, hzT⟩)
        · intro z hz
          rcases Finset.mem_union.mp hz with hzE | hzk
          · have hzT := (Finset.mem_erase.mp hzE).2
            have hzU : z ∈ insert k T := Finset.mem_insert.mpr (Or.inr hzT)
            have hzUnion : z ∈ V ∪ {a i} := by
              rw [hunion]
              exact hzU
            rcases Finset.mem_union.mp hzUnion with hzV | hza
            · exact hzV
            · have hza' : z = a i := Finset.mem_singleton.mp hza
              exact ((Finset.mem_erase.mp hzE).1 hza').elim
          · exact (Finset.mem_singleton.mp hzk).symm ▸ hkV
      have hVcardEq : V.card = T.card := by
        have hdisj : Disjoint (T.erase (a i)) ({k} : Finset (Fin N)) := by
          apply Finset.disjoint_singleton_right.mpr
          intro hke
          exact hkT ((Finset.mem_erase.mp hke).2)
        have hcard := Finset.card_union_of_disjoint hdisj
        have herase := Finset.card_erase_add_one haiT
        rw [hVeq, hcard, Finset.card_singleton]
        omega
      rcases claim65_standardExpansionRelation_eq_or_paperGradedLexLt
          a b hedge hdisjoint horder T V hrel with hEq | hLex
      · exact (hkT (hEq ▸ hkV)).elim
      · unfold paperGradedLexLt at hLex
        rcases hLex with hlt | ⟨_, hcolex⟩
        · omega
        · rcases hcolex with ⟨m, hmDiff, hmMax, hmT⟩
          have hkDiff : k ∈ (V \ T) ∪ (T \ V) :=
            Finset.mem_union_left (T \ V)
              (Finset.mem_sdiff.mpr ⟨hkV, hkT⟩)
          have hkle : k ≤ m := hmMax k hkDiff
          have hma : m = a i := by
            have hmTmem := (Finset.mem_sdiff.mp hmT).1
            have hmnotV := (Finset.mem_sdiff.mp hmT).2
            by_contra hma
            have hmE : m ∈ T.erase (a i) :=
              Finset.mem_erase.mpr ⟨hma, hmTmem⟩
            have hmV : m ∈ V := by
              rw [hVeq]
              exact Finset.mem_union_left {k} hmE
            exact hmnotV hmV
          have hkle' : b i ≤ a i := by
            simpa [hbi, hma] using hkle
          exact ((Nat.not_lt_of_ge hkle') (horder i)).elim
    · have hcard := congrArg Finset.card hunion
      have hcard' : V.card = T.card + 1 := by
        simpa [htargetcard] using hcard
      omega
  · have hu_case : u = (c, {k}) := by
      simpa [claim65_standardBasisFactor, hk] using hu
    rcases hu_case with rfl
    have hkV : k ∉ V := by
      intro hkV
      have hVU : V ∪ {k} = V := by
        ext z
        simp [hkV]
      have hEq : V = insert k T := hVU.symm.trans hunion
      have hcard := congrArg Finset.card hEq
      simp [hkT] at hcard
      omega
    have hVsub : V ⊆ T := by
      intro z hz
      have hzU : z ∈ insert k T := by
        rw [← hunion]
        exact Finset.mem_union_left {k} hz
      rcases Finset.mem_insert.mp hzU with rfl | hzT
      · exact (hkV hz).elim
      · exact hzT
    have hTsub : T ⊆ V := by
      intro z hzT
      have hzU : z ∈ insert k T := Finset.mem_insert.mpr (Or.inr hzT)
      have hzUnion : z ∈ V ∪ {k} := by
        rw [hunion]
        exact hzU
      rcases Finset.mem_union.mp hzUnion with hzV | hzk
      · exact hzV
      · have hzT' : k ∈ T := by
          simpa [Finset.mem_singleton.mp hzk] using hzT
        exact (hkT hzT').elim
    exact ⟨Finset.Subset.antisymm hVsub hTsub, rfl⟩

lemma claim65_standardFactorMultiply_coeff_insert
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (T : Finset (Fin N)) (k : Fin N)
    (p : GroupPolynomial (Fin N) G)
    (hkT : k ∉ T)
    (hp : ∀ u ∈ p.terms,
      claim65_standardExpansionRelation a b T u.2) :
    GroupPolynomial.coeff
        (claim65_standardBasisFactorMultiply a b k p) (insert k T) =
      GroupPolynomial.coeff p T := by
  classical
  cases p with
  | mk terms =>
    induction terms with
    | nil => simp [GroupPolynomial.coeff, claim65_standardBasisFactorMultiply]
    | cons v vs ih =>
      have hhead :
          ((claim65_standardBasisFactor a b k v.1).terms.map
            (fun w => if v.2 ∪ w.2 = insert k T then w.1 else 0)).sum =
            if v.2 = T then v.1 else 0 := by
        by_cases hvT : v.2 = T
        · rw [hvT]
          by_cases hk : ∃ i, b i = k
          · let i := Classical.choose hk
            have hbi : b i = k := Classical.choose_spec hk
            have hai : a i ≠ k := by
              intro hai
              exact hedge i (hai.trans hbi.symm)
            have htop : T ∪ {k} = insert k T := by
              simp
            have halt : T ∪ {a i} ≠ insert k T := by
              intro halt
              have hkleft : k ∈ T ∪ {a i} := by
                rw [halt]
                simp
              rcases Finset.mem_union.mp hkleft with hkT' | hka
              · exact hkT hkT'
              · exact hai (Finset.mem_singleton.mp hka).symm
            have halt' : insert (a i) T ≠ insert k T := by
              intro halt'
              apply halt
              exact (Finset.union_singleton (a i) T).trans halt'
            have hempty' : T ≠ insert k T := by
              intro hempty'
              apply hkT
              rw [hempty']
              simp
            rw [show claim65_standardBasisFactor a b k v.1 =
                ⟨[(v.1, {k}), (-v.1, {a i}), (v.1, ∅)]⟩ by
              simp [claim65_standardBasisFactor, hk, i]]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            simp [htop, halt', hempty']
          · have htop : T ∪ {k} = insert k T := by
              simp
            simp only [claim65_standardBasisFactor, hk]
            simp [htop]
        · simp only [ite_eq_right hvT]
          apply List.sum_eq_zero
          intro z hz
          rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
          have hnot : v.2 ∪ w.2 ≠ insert k T := by
            intro heq
            have htop := claim65_standardFactorMultiply_top_support
              a b hedge hdisjoint horder T k v.1 v.2 w hkT
              (hp v (by simp)) hw heq
            exact hvT htop.1
          simp [hnot]
      have htail :
          GroupPolynomial.coeff
              (claim65_standardBasisFactorMultiply a b k
                (⟨vs⟩ : GroupPolynomial (Fin N) G)) (insert k T) =
            GroupPolynomial.coeff (⟨vs⟩ : GroupPolynomial (Fin N) G) T := by
        apply ih
        intro u hu
        exact hp u (by simp [hu])
      have hdecomp :
          GroupPolynomial.coeff
              (claim65_standardBasisFactorMultiply a b k
                (⟨v :: vs⟩ : GroupPolynomial (Fin N) G)) (insert k T) =
            ((claim65_standardBasisFactor a b k v.1).terms.map
              (fun w => if v.2 ∪ w.2 = insert k T then w.1 else 0)).sum +
              GroupPolynomial.coeff
                (claim65_standardBasisFactorMultiply a b k
                  (⟨vs⟩ : GroupPolynomial (Fin N) G)) (insert k T) := by
        simp only [GroupPolynomial.coeff, claim65_standardBasisFactorMultiply,
          List.flatMap_cons, List.map_append, List.map_map, List.sum_append,
          Function.comp_def]
      have hdecomp_orig :
          GroupPolynomial.coeff (⟨v :: vs⟩ : GroupPolynomial (Fin N) G) T =
            (if v.2 = T then v.1 else 0) +
              GroupPolynomial.coeff (⟨vs⟩ : GroupPolynomial (Fin N) G) T := by
        simp [GroupPolynomial.coeff]
      rw [hdecomp, hdecomp_orig, hhead, htail]

lemma claim65_standardBasisFold_coeff_insert
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (T : Finset (Fin N)) (ks : List (Fin N))
    (p : GroupPolynomial (Fin N) G)
    (hp : ∀ u ∈ p.terms,
      claim65_standardExpansionRelation a b T u.2)
    (hnodup : ks.Nodup)
    (hT : Disjoint T ks.toFinset)
    (hvalid : claim65_standardListValid a b T ks) :
    GroupPolynomial.coeff
        (ks.foldl
          (fun p k => claim65_standardBasisFactorMultiply a b k p) p)
        (T ∪ ks.toFinset) =
      GroupPolynomial.coeff p T := by
  classical
  induction ks generalizing T p with
  | nil => simp
  | cons k ks ih =>
      have hkT : k ∉ T := by
        intro hk
        have hnot := (Finset.disjoint_left.mp hT) hk
        exact hnot (by simp)
      have hpnext : ∀ u ∈
          (claim65_standardBasisFactorMultiply a b k p).terms,
          claim65_standardExpansionRelation a b (insert k T) u.2 := by
        intro u hu
        exact claim65_standardFactorMultiply_relation
          a b T p hp k hkT u hu
      have hkn : k ∉ ks := by
        simpa using (List.nodup_cons.mp hnodup).1
      have hTnext : Disjoint (insert k T) ks.toFinset := by
        apply Finset.disjoint_left.mpr
        intro j hjT hjks
        rcases Finset.mem_insert.mp hjT with rfl | hjT
        · exact hkn (by simpa using hjks)
        · have hjall : j ∈ (k :: ks).toFinset := by
            simp [hjks]
          exact (Finset.disjoint_left.mp hT) hjT hjall
      have htail := ih (T := insert k T)
        (p := claim65_standardBasisFactorMultiply a b k p)
        hpnext hnodup.tail hTnext hvalid.2
      have hstep := claim65_standardFactorMultiply_coeff_insert
        a b hedge hdisjoint horder T k p hkT hp
      have hcarrier : T ∪ (k :: ks).toFinset =
          (insert k T) ∪ ks.toFinset := by
        ext z
        simp
      rw [List.foldl_cons, hcarrier, htail, hstep]

lemma claim65_standardBasisMonomialPolynomial_coeff_self
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (S : Finset (Fin N)) (c : G) :
    GroupPolynomial.coeff
        (claim65_standardBasisMonomialPolynomial a b S c) S = c := by
  unfold claim65_standardBasisMonomialPolynomial
  have hfold := claim65_standardBasisFold_coeff_insert
    a b hedge hdisjoint horder
    (T := (∅ : Finset (Fin N)))
    (ks := S.toList)
    (p := (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G))
    (by
      intro u hu
      simp at hu
      subst u
      unfold claim65_standardExpansionRelation
      exact ⟨∅, ∅, by simp, by simp, by simp⟩)
    (Finset.nodup_toList S)
    (by simp)
    (claim65_standardListValid_of_nodup a b hedge hdisjoint
      (∅ : Finset (Fin N)) S.toList
      (Finset.nodup_toList S) (by simp))
  have hcarrier :
      (∅ : Finset (Fin N)) ∪ S.toList.toFinset = S := by
    simp
  calc
    GroupPolynomial.coeff
        (S.toList.foldl
          (fun p k => claim65_standardBasisFactorMultiply a b k p)
          (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G)) S =
        GroupPolynomial.coeff
          (S.toList.foldl
            (fun p k => claim65_standardBasisFactorMultiply a b k p)
            (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G))
          ((∅ : Finset (Fin N)) ∪ S.toList.toFinset) := by
            rw [hcarrier]
    _ = GroupPolynomial.coeff
          (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G) ∅ := hfold
    _ = c := by simp [GroupPolynomial.coeff]

/-- The change of basis from standard to modified matching coordinates: each term `c x_S` of `p`
is replaced by its expansion `claim65_standardBasisMonomialPolynomial a b S c`. -/
noncomputable def claim65_standardBasisExpansion
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (p : GroupPolynomial (Fin N) G) :
    GroupPolynomial (Fin N) G :=
  ⟨p.terms.flatMap (fun u =>
    (claim65_standardBasisMonomialPolynomial a b u.2 u.1).terms)⟩

/-- The modified-basis expansion of `p` evaluates to `p`: for disjoint edges `{a i, b i}`,
`claim65_matchingBasisEval a b (claim65_standardBasisExpansion a b p) = eval p`. -/
lemma claim65_matchingBasisEval_standardBasisExpansion
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (p : GroupPolynomial (Fin N) G) (x : BooleanCube N) :
    claim65_matchingBasisEval a b
        (claim65_standardBasisExpansion a b p) x =
      GroupPolynomial.eval p (fun b k => b k) x := by
  cases p with
  | mk terms =>
      induction terms with
      | nil =>
          simp [claim65_standardBasisExpansion, claim65_matchingBasisEval,
            GroupPolynomial.eval]
      | cons u us ih =>
          rcases u with ⟨c, S⟩
          have hmono :
              (List.map
                  (fun t => claim65_matchingBasisMonomialValue
                    a b t.1 t.2 x)
                  (claim65_standardBasisMonomialPolynomial a b S c).terms).sum =
                GroupPolynomial.monomialEval (fun b k => b k) c S x := by
            simpa only [claim65_matchingBasisEval] using
              (claim65_standardBasisMonomialPolynomial_eval
                a b hedge hdisjoint S c x)
          have htail :
              (List.map
                  (fun t => claim65_matchingBasisMonomialValue
                    a b t.1 t.2 x)
                  (List.flatMap
                    (fun u =>
                      (claim65_standardBasisMonomialPolynomial
                        a b u.2 u.1).terms) us)).sum =
                GroupPolynomial.eval { terms := us } (fun b k => b k) x := by
            simpa only [claim65_standardBasisExpansion,
              claim65_matchingBasisEval] using ih
          simp only [claim65_standardBasisExpansion, claim65_matchingBasisEval,
            GroupPolynomial.eval, List.flatMap_cons, List.map_append,
            List.sum_append]
          rw [hmono, htail]
          simp only [List.map_cons, List.sum_cons]
          simp only [GroupPolynomial.eval]

/-- The change to the modified matching basis does not increase degree, when each edge is ordered
`a i < b i`. -/
lemma claim65_standardBasisExpansion_hasDegreeAtMost
    {N t d : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (p : GroupPolynomial (Fin N) G)
    (hp : p.HasDegreeAtMost d) :
    (claim65_standardBasisExpansion a b p).HasDegreeAtMost d := by
  cases p with
  | mk terms =>
      intro u hu
      change u ∈ terms.flatMap (fun v =>
        (claim65_standardBasisMonomialPolynomial a b v.2 v.1).terms) at hu
      rcases List.mem_flatMap.mp hu with ⟨v, hv, hu⟩
      rcases v with ⟨c, S⟩
      have hdeg : S.card ≤ d := hp (c, S) hv
      have hrel := claim65_standardBasisMonomialPolynomial_relation
        a b hedge hdisjoint S c u hu
      rcases claim65_standardExpansionRelation_eq_or_paperGradedLexLt
          a b hedge hdisjoint horder S u.2 hrel with hEq | hLex
      · simpa [hEq] using hdeg
      · unfold paperGradedLexLt at hLex
        rcases hLex with hlt | ⟨heq, _⟩
        · omega
        · omega

lemma claim65_matchingBasisCoordinate_on_edge_rightEndpoint_zero
    {N t : ℕ} (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j})) :
    ∀ (x : BooleanCube N) (i : Fin t),
      claim65_matchingBasisCoordinate a b
          (affinePairSubstituteCoordinate (fun b k => b k)
            (claim65_edgeCollapse (a i) (b i)) (b i) x) (b i) = 0 := by
  intro x i
  have hright := claim65_matchingBasisCoordinate_rightEndpoint a b hdisjoint
    (affinePairSubstituteCoordinate (fun b k => b k)
      (claim65_edgeCollapse (a i) (b i)) (b i) x) i
  have hleft :
      (affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse (a i) (b i)) (b i) x) (a i) = x (a i) := by
    simp [affinePairSubstituteCoordinate, claim65_edgeCollapse, hedge i]
  have hright' :
      (affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse (a i) (b i)) (b i) x) (b i) = !(x (a i)) := by
    simp [affinePairSubstituteCoordinate, claim65_edgeCollapse]
  rw [hright, hleft, hright']
  cases h : x (a i) <;> simp [claim65_bitInt]

lemma claim65_matchingBasisMonomialValue_on_edge_eq_zero
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (c : G) (S : Finset (Fin N)) (x : BooleanCube N) (i : Fin t)
    (hS : b i ∈ S) :
    claim65_matchingBasisMonomialValue a b c S
        (affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse (a i) (b i)) (b i) x) = 0 := by
  unfold claim65_matchingBasisMonomialValue
  have hzero := claim65_matchingBasisCoordinate_on_edge_rightEndpoint_zero
    a b hedge hdisjoint x i
  have hprod :
      (∏ k ∈ S, claim65_matchingBasisCoordinate a b
        (affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse (a i) (b i)) (b i) x) k) = 0 := by
    rw [Finset.prod_eq_zero hS]
    exact hzero
  rw [hprod]
  simp

lemma eval_claim65_matchingBasisFactor
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (k : Fin N) (c : G) (x : BooleanCube N) :
    GroupPolynomial.eval (claim65_matchingBasisFactor a b k c)
        (fun b k => b k) x =
      claim65_matchingBasisCoordinate a b x k • c := by
  classical
  by_cases hk : ∃ i, b i = k
  · let i := Classical.choose hk
    have hbi : b i = k := Classical.choose_spec hk
    have hb : Function.Injective b :=
      claim65_matchingRight_injective a b hdisjoint
    have hsum :
        (∑ j : Fin t, if b j = k then claim65_bitInt (x (a j)) - 1 else 0) =
          claim65_bitInt (x (a i)) - 1 := by
      rw [Finset.sum_eq_single i]
      · simp [hbi]
      · intro j _ hji
        have hbj : b j ≠ k := by
          intro h
          exact hji (hb (h.trans hbi.symm))
        simp [hbj]
      · intro hnot
        exact (hnot (Finset.mem_univ i)).elim
    rw [show claim65_matchingBasisFactor a b k c =
      ⟨[(c, {k}), (c, {a i}), (-c, ∅)]⟩ by
        simp [claim65_matchingBasisFactor, hk, i]]
    unfold claim65_matchingBasisCoordinate
    rw [hsum]
    simp only [GroupPolynomial.eval, List.map_cons, List.sum_cons,
      GroupPolynomial.monomialEval]
    cases h₁ : x k <;> cases h₂ : x (a i) <;>
      simp [claim65_bitInt, h₁, h₂]
  · have hsum :
        (∑ i : Fin t, if b i = k then claim65_bitInt (x (a i)) - 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hbi : b i ≠ k := by
        intro h
        exact hk ⟨i, h⟩
      simp [hbi]
    rw [show claim65_matchingBasisFactor a b k c = ⟨[(c, {k})]⟩ by
      simp [claim65_matchingBasisFactor, hk]]
    unfold claim65_matchingBasisCoordinate
    rw [hsum]
    simp [GroupPolynomial.eval, GroupPolynomial.monomialEval, claim65_bitInt]

/-- Multiplication of a standard polynomial by the modified coordinate `y_k`, using
`claim65_matchingBasisFactor`. -/
noncomputable def claim65_matchingBasisFactorMultiply
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (k : Fin N) (p : GroupPolynomial (Fin N) G) :
    GroupPolynomial (Fin N) G :=
  ⟨p.terms.flatMap (fun t =>
    (claim65_matchingBasisFactor a b k t.1).terms.map
      (fun u => (u.1, t.2 ∪ u.2)))⟩

lemma claim65_matchingBasisFactorMultiply_support_standard
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (k : Fin N) (p : GroupPolynomial (Fin N) G)
    (u : G × Finset (Fin N))
    (hu : u ∈ (claim65_matchingBasisFactorMultiply a b k p).terms) :
    ∃ u' : G × Finset (Fin N),
      u'.2 = u.2 ∧
        u' ∈ (claim65_standardBasisFactorMultiply a b k p).terms := by
  classical
  have hbinj : Function.Injective b :=
    claim65_matchingRight_injective a b hdisjoint
  simp only [claim65_matchingBasisFactorMultiply] at hu
  rcases List.mem_flatMap.mp hu with ⟨v, hv, hu⟩
  rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
  rcases claim65_matchingBasisFactor_support_cases a b k v.1 w hw with
    htop | ⟨i, hbi, hais⟩ | hemp
  · have hstd :
        (v.1, {k}) ∈
          (claim65_standardBasisFactor a b k v.1).terms := by
      by_cases hk : ∃ j, b j = k
      · let j := Classical.choose hk
        have hfactor :
            claim65_standardBasisFactor a b k v.1 =
              ⟨[(v.1, {k}), (-v.1, {a j}), (v.1, ∅)]⟩ := by
          rw [claim65_standardBasisFactor]
          split
          · next h =>
              have hchoose : Classical.choose h = j := by
                apply congrArg Classical.choose
                exact Subsingleton.elim h hk
              simp [hchoose, j]
          · next h => exact (h hk).elim
        rw [hfactor]
        simp
      · have hfactor :
            claim65_standardBasisFactor a b k v.1 = ⟨[(v.1, {k})]⟩ := by
          rw [claim65_standardBasisFactor]
          split
          · next h => exact (hk h).elim
          · next h => rfl
        rw [hfactor]
        simp
    refine ⟨(v.1, v.2 ∪ {k}), ?_, ?_⟩
    · simp [htop]
    · simp only [claim65_standardBasisFactorMultiply]
      refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
      exact List.mem_map.mpr ⟨(v.1, {k}), hstd, rfl⟩
  · have hstd :
        claim65_standardBasisFactor a b k v.1 =
          ⟨[(v.1, {k}), (-v.1, {a i}), (v.1, ∅)]⟩ := by
      rw [claim65_standardBasisFactor]
      split
      · next h =>
          have hchoose : Classical.choose h = i := by
            apply hbinj
            exact (Classical.choose_spec h).trans hbi.symm
          simp [hchoose]
      · next h => exact (h ⟨i, hbi⟩).elim
    refine ⟨(-v.1, v.2 ∪ {a i}), ?_, ?_⟩
    · simp [hais]
    · simp only [claim65_standardBasisFactorMultiply]
      refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
      refine List.mem_map.mpr ⟨(-v.1, {a i}), ?_, rfl⟩
      rw [hstd]
      simp
  · have hki : ∃ j, b j = k := by
      by_contra hki
      have hfactor :
          claim65_matchingBasisFactor a b k v.1 = ⟨[(v.1, {k})]⟩ := by
        rw [claim65_matchingBasisFactor]
        split
        · next h => exact (hki h).elim
        · next h => rfl
      rw [hfactor] at hw
      have hw_case : w = (v.1, {k}) := by
        simpa using hw
      have hbad : ({k} : Finset (Fin N)) = ∅ :=
        (congrArg Prod.snd hw_case).symm.trans hemp
      simp at hbad
    let j := Classical.choose hki
    have hfactor :
        claim65_standardBasisFactor a b k v.1 =
          ⟨[(v.1, {k}), (-v.1, {a j}), (v.1, ∅)]⟩ := by
      rw [claim65_standardBasisFactor]
      split
      · next h =>
          have hchoose : Classical.choose h = j := by
            apply congrArg Classical.choose
            exact Subsingleton.elim h hki
          simp [hchoose, j]
      · next h => exact (h hki).elim
    have hstd :
        (v.1, ∅) ∈
          (claim65_standardBasisFactor a b k v.1).terms := by
      rw [hfactor]
      simp
    refine ⟨(v.1, v.2), ?_, ?_⟩
    · simp [hemp]
    · simp only [claim65_standardBasisFactorMultiply]
      refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
      refine List.mem_map.mpr ⟨(v.1, ∅), hstd, ?_⟩
      simp

lemma claim65_matchingBasisFactorMultiply_top_support
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (T : Finset (Fin N)) (k : Fin N) (c : G)
    (V : Finset (Fin N)) (u : G × Finset (Fin N))
    (hkT : k ∉ T)
    (hrel : claim65_standardExpansionRelation a b T V)
    (hu : u ∈ (claim65_matchingBasisFactor a b k c).terms)
    (hunion : V ∪ u.2 = insert k T) :
    V = T ∧ u.2 = {k} := by
  classical
  have hbinj : Function.Injective b :=
    claim65_matchingRight_injective a b hdisjoint
  rcases claim65_matchingBasisFactor_support_cases a b k c u hu with
    htop | ⟨i, hbi, hais⟩ | hemp
  · have hstd :
        (c, {k}) ∈ (claim65_standardBasisFactor a b k c).terms := by
      by_cases hk : ∃ j, b j = k
      · let j := Classical.choose hk
        have hfactor :
            claim65_standardBasisFactor a b k c =
              ⟨[(c, {k}), (-c, {a j}), (c, ∅)]⟩ := by
          rw [claim65_standardBasisFactor]
          split
          · next h =>
              have hchoose : Classical.choose h = j := by
                apply congrArg Classical.choose
                exact Subsingleton.elim h hk
              simp [hchoose, j]
          · next h => exact (h hk).elim
        rw [hfactor]
        simp
      · have hfactor :
            claim65_standardBasisFactor a b k c = ⟨[(c, {k})]⟩ := by
          rw [claim65_standardBasisFactor]
          split
          · next h => exact (hk h).elim
          · next h => rfl
        rw [hfactor]
        simp
    have htop' := claim65_standardFactorMultiply_top_support
      a b hedge hdisjoint horder T k c V (c, {k}) hkT hrel hstd
      (by simpa [htop] using hunion)
    exact ⟨htop'.1, htop⟩
  · have hstd :
        (-c, {a i}) ∈ (claim65_standardBasisFactor a b k c).terms := by
      have hfactor :
          claim65_standardBasisFactor a b k c =
            ⟨[(c, {k}), (-c, {a i}), (c, ∅)]⟩ := by
        rw [claim65_standardBasisFactor]
        split
        · next h =>
            have hchoose : Classical.choose h = i := by
              apply hbinj
              exact (Classical.choose_spec h).trans hbi.symm
            simp [hchoose]
        · next h => exact (h ⟨i, hbi⟩).elim
      rw [hfactor]
      simp
    have htop' := claim65_standardFactorMultiply_top_support
      a b hedge hdisjoint horder T k c V (-c, {a i}) hkT hrel hstd
      (by simpa [hais] using hunion)
    exact ⟨htop'.1, hais.trans htop'.2⟩
  · have hstd :
        (c, ∅) ∈ (claim65_standardBasisFactor a b k c).terms := by
      have hki : ∃ j, b j = k := by
        by_contra hki
        have hfactor :
            claim65_matchingBasisFactor a b k c = ⟨[(c, {k})]⟩ := by
          rw [claim65_matchingBasisFactor]
          split
          · next h => exact (hki h).elim
          · next h => rfl
        rw [hfactor] at hu
        have hu_case : u = (c, {k}) := by
          simpa using hu
        have hbad : ({k} : Finset (Fin N)) = ∅ :=
          (congrArg Prod.snd hu_case).symm.trans hemp
        simp at hbad
      let j := Classical.choose hki
      have hfactor :
          claim65_standardBasisFactor a b k c =
            ⟨[(c, {k}), (-c, {a j}), (c, ∅)]⟩ := by
        rw [claim65_standardBasisFactor]
        split
        · next h =>
            have hchoose : Classical.choose h = j := by
              apply congrArg Classical.choose
              exact Subsingleton.elim h hki
            simp [hchoose, j]
        · next h => exact (h hki).elim
      rw [hfactor]
      simp
    have htop' := claim65_standardFactorMultiply_top_support
      a b hedge hdisjoint horder T k c V (c, ∅) hkT hrel hstd
      (by simpa [hemp] using hunion)
    exact ⟨htop'.1, hemp.trans htop'.2⟩

lemma claim65_matchingBasisFactorMultiply_coeff_insert
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (T : Finset (Fin N)) (k : Fin N)
    (p : GroupPolynomial (Fin N) G)
    (hkT : k ∉ T)
    (hp : ∀ u ∈ p.terms,
      claim65_standardExpansionRelation a b T u.2) :
    GroupPolynomial.coeff
        (claim65_matchingBasisFactorMultiply a b k p) (insert k T) =
      GroupPolynomial.coeff p T := by
  classical
  cases p with
  | mk terms =>
    induction terms with
    | nil => simp [GroupPolynomial.coeff, claim65_matchingBasisFactorMultiply]
    | cons v vs ih =>
      have hhead :
          ((claim65_matchingBasisFactor a b k v.1).terms.map
            (fun w => if v.2 ∪ w.2 = insert k T then w.1 else 0)).sum =
            if v.2 = T then v.1 else 0 := by
        by_cases hvT : v.2 = T
        · rw [hvT]
          by_cases hk : ∃ i, b i = k
          · let i := Classical.choose hk
            have hbi : b i = k := Classical.choose_spec hk
            have hai : a i ≠ k := by
              intro hai
              exact hedge i (hai.trans hbi.symm)
            have htop : T ∪ {k} = insert k T := by
              simp
            have halt : T ∪ {a i} ≠ insert k T := by
              intro halt
              have hkleft : k ∈ T ∪ {a i} := by
                rw [halt]
                simp
              rcases Finset.mem_union.mp hkleft with hkT' | hka
              · exact hkT hkT'
              · exact hai (Finset.mem_singleton.mp hka).symm
            have halt' : insert (a i) T ≠ insert k T := by
              intro halt'
              apply halt
              exact (Finset.union_singleton (a i) T).trans halt'
            have hempty' : T ≠ insert k T := by
              intro hempty'
              apply hkT
              rw [hempty']
              simp
            rw [show claim65_matchingBasisFactor a b k v.1 =
                ⟨[(v.1, {k}), (v.1, {a i}), (-v.1, ∅)]⟩ by
              simp [claim65_matchingBasisFactor, hk, i]]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            simp [htop, halt', hempty']
          · have htop : T ∪ {k} = insert k T := by
              simp
            simp only [claim65_matchingBasisFactor, hk]
            simp [htop]
        · simp only [ite_eq_right hvT]
          apply List.sum_eq_zero
          intro z hz
          rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
          have hnot : v.2 ∪ w.2 ≠ insert k T := by
            intro heq
            have htop := claim65_matchingBasisFactorMultiply_top_support
              a b hedge hdisjoint horder T k v.1 v.2 w hkT
              (hp v (by simp)) hw heq
            exact hvT htop.1
          simp [hnot]
      have htail :
          GroupPolynomial.coeff
              (claim65_matchingBasisFactorMultiply a b k
                (⟨vs⟩ : GroupPolynomial (Fin N) G)) (insert k T) =
            GroupPolynomial.coeff (⟨vs⟩ : GroupPolynomial (Fin N) G) T := by
        apply ih
        intro u hu
        exact hp u (by simp [hu])
      have hdecomp :
          GroupPolynomial.coeff
              (claim65_matchingBasisFactorMultiply a b k
                (⟨v :: vs⟩ : GroupPolynomial (Fin N) G)) (insert k T) =
            ((claim65_matchingBasisFactor a b k v.1).terms.map
              (fun w => if v.2 ∪ w.2 = insert k T then w.1 else 0)).sum +
              GroupPolynomial.coeff
                (claim65_matchingBasisFactorMultiply a b k
                  (⟨vs⟩ : GroupPolynomial (Fin N) G)) (insert k T) := by
        simp only [GroupPolynomial.coeff, claim65_matchingBasisFactorMultiply,
          List.flatMap_cons, List.map_append, List.map_map, List.sum_append,
          Function.comp_def]
      have hdecomp_orig :
          GroupPolynomial.coeff (⟨v :: vs⟩ : GroupPolynomial (Fin N) G) T =
            (if v.2 = T then v.1 else 0) +
              GroupPolynomial.coeff (⟨vs⟩ : GroupPolynomial (Fin N) G) T := by
        simp [GroupPolynomial.coeff]
      rw [hdecomp, hdecomp_orig, hhead, htail]

lemma claim65_matchingBasisFold_coeff_insert
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (T : Finset (Fin N)) (ks : List (Fin N))
    (p : GroupPolynomial (Fin N) G)
    (hp : ∀ u ∈ p.terms,
      claim65_standardExpansionRelation a b T u.2)
    (hnodup : ks.Nodup)
    (hT : Disjoint T ks.toFinset)
    (hvalid : claim65_standardListValid a b T ks) :
    GroupPolynomial.coeff
        (ks.foldl
          (fun p k => claim65_matchingBasisFactorMultiply a b k p) p)
        (T ∪ ks.toFinset) =
      GroupPolynomial.coeff p T := by
  classical
  induction ks generalizing T p with
  | nil => simp
  | cons k ks ih =>
      have hkT : k ∉ T := by
        intro hk
        have hnot := (Finset.disjoint_left.mp hT) hk
        exact hnot (by simp)
      have hpnext : ∀ u ∈
          (claim65_matchingBasisFactorMultiply a b k p).terms,
          claim65_standardExpansionRelation a b (insert k T) u.2 := by
        intro u hu
        obtain ⟨u', hsupport, hu'⟩ :=
          claim65_matchingBasisFactorMultiply_support_standard
            a b hdisjoint k p u hu
        have hrel := claim65_standardFactorMultiply_relation
          a b T p hp k hkT u' hu'
        simpa [hsupport] using hrel
      have hkn : k ∉ ks := by
        simpa using (List.nodup_cons.mp hnodup).1
      have hTnext : Disjoint (insert k T) ks.toFinset := by
        apply Finset.disjoint_left.mpr
        intro j hjT hjks
        rcases Finset.mem_insert.mp hjT with rfl | hjT
        · exact hkn (by simpa using hjks)
        · have hjall : j ∈ (k :: ks).toFinset := by
            simp [hjks]
          exact (Finset.disjoint_left.mp hT) hjT hjall
      have htail := ih (T := insert k T)
        (p := claim65_matchingBasisFactorMultiply a b k p)
        hpnext hnodup.tail hTnext hvalid.2
      have hstep := claim65_matchingBasisFactorMultiply_coeff_insert
        a b hedge hdisjoint horder T k p hkT hp
      have hcarrier : T ∪ (k :: ks).toFinset =
          (insert k T) ∪ ks.toFinset := by
        ext z
        simp
      rw [List.foldl_cons, hcarrier, htail, hstep]

lemma claim65_matchingBasisFold_relation
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (T : Finset (Fin N)) (ks : List (Fin N))
    (p : GroupPolynomial (Fin N) G)
    (hp : ∀ u ∈ p.terms,
      claim65_standardExpansionRelation a b T u.2)
    (hnodup : ks.Nodup)
    (hT : Disjoint T ks.toFinset)
    (hvalid : claim65_standardListValid a b T ks) :
    ∀ u ∈ (ks.foldl
        (fun p k => claim65_matchingBasisFactorMultiply a b k p) p).terms,
      claim65_standardExpansionRelation a b (T ∪ ks.toFinset) u.2 := by
  induction ks generalizing T p with
  | nil =>
      intro u hu
      simpa using hp u hu
  | cons k ks ih =>
      have hkT : k ∉ T := by
        intro hk
        have hnot := (Finset.disjoint_left.mp hT) hk
        exact hnot (by simp)
      have hpnext : ∀ u ∈
          (claim65_matchingBasisFactorMultiply a b k p).terms,
          claim65_standardExpansionRelation a b (insert k T) u.2 := by
        intro u hu
        obtain ⟨u', hsupport, hu'⟩ :=
          claim65_matchingBasisFactorMultiply_support_standard
            a b hdisjoint k p u hu
        have hrel := claim65_standardFactorMultiply_relation
          a b T p hp k hkT u' hu'
        simpa [hsupport] using hrel
      have hkn : k ∉ ks := by
        simpa using (List.nodup_cons.mp hnodup).1
      have hTnext : Disjoint (insert k T) ks.toFinset := by
        apply Finset.disjoint_left.mpr
        intro j hjT hjks
        rcases Finset.mem_insert.mp hjT with rfl | hjT
        · exact hkn (by simpa using hjks)
        · have hjall : j ∈ (k :: ks).toFinset := by
            simp [hjks]
          exact (Finset.disjoint_left.mp hT) hjT hjall
      have htail := ih (T := insert k T)
        (p := claim65_matchingBasisFactorMultiply a b k p)
        hpnext hnodup.tail hTnext hvalid.2
      intro u hu
      have htail' := htail u hu
      simpa [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
        using htail'

lemma eval_claim65_matchingBasisFactorMultiply_monomial
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (k : Fin N) (c : G) (T : Finset (Fin N)) (x : BooleanCube N) :
    GroupPolynomial.eval
        (claim65_matchingBasisFactorMultiply a b k ⟨[(c, T)]⟩)
        (fun b k => b k) x =
      claim65_matchingBasisCoordinate a b x k •
        GroupPolynomial.monomialEval (fun b k => b k) c T x := by
  classical
  unfold claim65_matchingBasisFactorMultiply
  simp only [GroupPolynomial.eval, List.flatMap_cons, List.flatMap_nil,
    List.map_append, List.map_nil]
  by_cases hk : ∃ i, b i = k
  · let i := Classical.choose hk
    have hbi : b i = k := Classical.choose_spec hk
    have hcoord :=
      claim65_matchingBasisCoordinate_rightEndpoint a b hdisjoint x i
    have hcoord' :
        claim65_matchingBasisCoordinate a b x k =
          claim65_bitInt (x k) + claim65_bitInt (x (a i)) - 1 := by
      simpa [hbi] using hcoord
    rw [show claim65_matchingBasisFactor a b k c =
      ⟨[(c, {k}), (c, {a i}), (-c, ∅)]⟩ by
        simp [claim65_matchingBasisFactor, hk, i]]
    simp only [GroupPolynomial.monomialEval, List.map_cons,
      List.map_nil, Finset.union_empty]
    by_cases hT : ∀ j ∈ T, x j = true
    · by_cases hkx : x k = true
      · by_cases hax : x (a i) = true
        · have hTk : ∀ j ∈ T ∪ {k}, x j = true := by
            intro j hj
            rcases Finset.mem_union.mp hj with hj | hj
            · exact hT j hj
            · rw [Finset.mem_singleton.mp hj]
              exact hkx
          have hTai : ∀ j ∈ T ∪ {a i}, x j = true := by
            intro j hj
            rcases Finset.mem_union.mp hj with hj | hj
            · exact hT j hj
            · rw [Finset.mem_singleton.mp hj]
              exact hax
          rw [ite_eq_left hTk, ite_eq_left hTai, ite_eq_left hT, ite_eq_left hT]
          simp [hkx, hax, claim65_bitInt, hcoord']
        · have hTk : ∀ j ∈ T ∪ {k}, x j = true := by
            intro j hj
            rcases Finset.mem_union.mp hj with hj | hj
            · exact hT j hj
            · rw [Finset.mem_singleton.mp hj]
              exact hkx
          have hTai : ¬(∀ j ∈ T ∪ {a i}, x j = true) := by
            intro h
            exact hax (h (a i) (Finset.mem_union_right _ (by simp)))
          rw [ite_eq_left hTk, ite_eq_right hTai, ite_eq_left hT, ite_eq_left hT]
          simp [hkx, hax, claim65_bitInt, hcoord']
      · by_cases hax : x (a i) = true
        · have hTk : ¬(∀ j ∈ T ∪ {k}, x j = true) := by
            intro h
            exact hkx (h k (Finset.mem_union_right _ (by simp)))
          have hTai : ∀ j ∈ T ∪ {a i}, x j = true := by
            intro j hj
            rcases Finset.mem_union.mp hj with hj | hj
            · exact hT j hj
            · rw [Finset.mem_singleton.mp hj]
              exact hax
          rw [ite_eq_right hTk, ite_eq_left hTai, ite_eq_left hT, ite_eq_left hT]
          simp [hkx, hax, claim65_bitInt, hcoord']
        · have hTk : ¬(∀ j ∈ T ∪ {k}, x j = true) := by
            intro h
            exact hkx (h k (Finset.mem_union_right _ (by simp)))
          have hTai : ¬(∀ j ∈ T ∪ {a i}, x j = true) := by
            intro h
            exact hax (h (a i) (Finset.mem_union_right _ (by simp)))
          rw [ite_eq_right hTk, ite_eq_right hTai, ite_eq_left hT, ite_eq_left hT]
          simp [hkx, hax, claim65_bitInt, hcoord']
    · have hTk : ¬(∀ j ∈ T ∪ {k}, x j = true) := by
        intro h
        apply hT
        intro j hj
        exact h j (Finset.mem_union_left _ hj)
      have hTai : ¬(∀ j ∈ T ∪ {a i}, x j = true) := by
        intro h
        apply hT
        intro j hj
        exact h j (Finset.mem_union_left _ hj)
      rw [ite_eq_right hTk, ite_eq_right hTai, ite_eq_right hT, ite_eq_right hT]
      simp [claim65_bitInt, hcoord']
  · have hsum :
        (∑ i : Fin t, if b i = k then claim65_bitInt (x (a i)) - 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hbi : b i ≠ k := by
        intro h
        exact hk ⟨i, h⟩
      simp [hbi]
    have hcoord :
        claim65_matchingBasisCoordinate a b x k = claim65_bitInt (x k) := by
      unfold claim65_matchingBasisCoordinate
      rw [hsum]
      simp
    rw [show claim65_matchingBasisFactor a b k c = ⟨[(c, {k})]⟩ by
      simp [claim65_matchingBasisFactor, hk]]
    simp only [GroupPolynomial.monomialEval, List.map_cons,
      List.map_nil]
    by_cases hT : ∀ j ∈ T, x j = true
    · by_cases hkx : x k = true
      · have hTk : ∀ j ∈ T ∪ {k}, x j = true := by
          intro j hj
          rcases Finset.mem_union.mp hj with hj | hj
          · exact hT j hj
          · rw [Finset.mem_singleton.mp hj]
            exact hkx
        rw [ite_eq_left hTk, ite_eq_left hT]
        simp [hkx, claim65_bitInt, hcoord]
      · have hTk : ¬(∀ j ∈ T ∪ {k}, x j = true) := by
          intro h
          exact hkx (h k (Finset.mem_union_right _ (by simp)))
        rw [ite_eq_right hTk, ite_eq_left hT]
        simp [hkx, claim65_bitInt, hcoord]
    · have hTk : ¬(∀ j ∈ T ∪ {k}, x j = true) := by
        intro h
        apply hT
        intro j hj
        exact h j (Finset.mem_union_left _ hj)
      rw [ite_eq_right hTk, ite_eq_right hT]
      simp [claim65_bitInt, hcoord]

lemma eval_claim65_matchingBasisFactorMultiply
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (k : Fin N) (p : GroupPolynomial (Fin N) G) (x : BooleanCube N) :
    GroupPolynomial.eval
        (claim65_matchingBasisFactorMultiply a b k p)
        (fun b k => b k) x =
      claim65_matchingBasisCoordinate a b x k •
        GroupPolynomial.eval p (fun b k => b k) x := by
  classical
  cases p with
  | mk terms =>
    induction terms with
    | nil =>
      simp [claim65_matchingBasisFactorMultiply, GroupPolynomial.eval]
    | cons t ts ih =>
      simp only [claim65_matchingBasisFactorMultiply, GroupPolynomial.eval,
        List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
      have hmono :=
        eval_claim65_matchingBasisFactorMultiply_monomial
          a b hdisjoint k t.1 t.2 x
      have hmono' :
          (List.map ((fun t => GroupPolynomial.monomialEval
            (fun b k => b k) t.1 t.2 x) ∘
              fun u => (u.1, t.2 ∪ u.2))
            (claim65_matchingBasisFactor a b k t.1).terms).sum =
            claim65_matchingBasisCoordinate a b x k •
              GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 x := by
        simpa only [claim65_matchingBasisFactorMultiply, GroupPolynomial.eval,
          List.flatMap_cons, List.flatMap_nil, List.map_append,
          List.map_map, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero] using hmono
      have htail' :
          (List.map (fun t => GroupPolynomial.monomialEval
            (fun b k => b k) t.1 t.2 x)
            (List.flatMap (fun t =>
              List.map (fun u => (u.1, t.2 ∪ u.2))
                (claim65_matchingBasisFactor a b k t.1).terms) ts)).sum =
            claim65_matchingBasisCoordinate a b x k •
              (List.map (fun t => GroupPolynomial.monomialEval
                (fun b k => b k) t.1 t.2 x) ts).sum := by
        simpa only [claim65_matchingBasisFactorMultiply, GroupPolynomial.eval,
          List.map_append, List.sum_append, List.map_map] using ih
      rw [hmono', htail', ← smul_add]
      simp only [List.map_cons, List.sum_cons]

/-- The modified basis monomial `c ∏_{k ∈ S} y_k` written as a standard polynomial, built by
multiplying in the coordinates of `S` one at a time. -/
noncomputable def claim65_matchingBasisMonomialPolynomial
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (S : Finset (Fin N)) (c : G) :
    GroupPolynomial (Fin N) G :=
  S.toList.foldl (fun p k => claim65_matchingBasisFactorMultiply a b k p)
    ⟨[(c, ∅)]⟩

lemma claim65_matchingBasisMonomialPolynomial_relation
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (c : G)
    (u : G × Finset (Fin N))
    (hu : u ∈ (claim65_matchingBasisMonomialPolynomial a b S c).terms) :
    claim65_standardExpansionRelation a b S u.2 := by
  unfold claim65_matchingBasisMonomialPolynomial at hu
  have hrel := claim65_matchingBasisFold_relation a b hdisjoint
    (T := (∅ : Finset (Fin N)))
    (ks := S.toList)
    (p := (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G))
    (by
      intro v hv
      simp at hv
      subst v
      refine ⟨∅, ∅, by simp, ?_, ?_⟩
      · simp
      · simp)
    (Finset.nodup_toList S)
    (by simp)
    (claim65_standardListValid_of_nodup a b
      hedge hdisjoint (∅ : Finset (Fin N)) S.toList
      (Finset.nodup_toList S) (by simp))
    u hu
  simpa using hrel

lemma claim65_matchingBasisMonomialPolynomial_coeff_self
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (S : Finset (Fin N)) (c : G) :
    GroupPolynomial.coeff
        (claim65_matchingBasisMonomialPolynomial a b S c) S = c := by
  unfold claim65_matchingBasisMonomialPolynomial
  have hfold := claim65_matchingBasisFold_coeff_insert
    a b hedge hdisjoint horder
    (T := (∅ : Finset (Fin N)))
    (ks := S.toList)
    (p := (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G))
    (by
      intro u hu
      simp at hu
      subst u
      unfold claim65_standardExpansionRelation
      exact ⟨∅, ∅, by simp, by simp, by simp⟩)
    (Finset.nodup_toList S)
    (by simp)
    (claim65_standardListValid_of_nodup a b hedge hdisjoint
      (∅ : Finset (Fin N)) S.toList
      (Finset.nodup_toList S) (by simp))
  have hcarrier :
      (∅ : Finset (Fin N)) ∪ S.toList.toFinset = S := by
    simp
  calc
    GroupPolynomial.coeff
        (S.toList.foldl
          (fun p k => claim65_matchingBasisFactorMultiply a b k p)
          (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G)) S =
        GroupPolynomial.coeff
          (S.toList.foldl
            (fun p k => claim65_matchingBasisFactorMultiply a b k p)
            (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G))
          ((∅ : Finset (Fin N)) ∪ S.toList.toFinset) := by
            rw [hcarrier]
    _ = GroupPolynomial.coeff
          (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G) ∅ := hfold
    _ = c := by simp [GroupPolynomial.coeff]

lemma eval_claim65_matchingBasisFactorMultiply_fold
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (ks : List (Fin N)) (p : GroupPolynomial (Fin N) G) (x : BooleanCube N) :
    GroupPolynomial.eval
        (ks.foldl (fun p k => claim65_matchingBasisFactorMultiply a b k p) p)
        (fun b k => b k) x =
      (ks.map (fun k => claim65_matchingBasisCoordinate a b x k)).prod •
        GroupPolynomial.eval p (fun b k => b k) x := by
  induction ks generalizing p with
  | nil => simp
  | cons k ks ih =>
      rw [List.foldl_cons, ih]
      rw [eval_claim65_matchingBasisFactorMultiply a b hdisjoint k p x]
      simp only [List.map_cons, List.prod_cons, smul_smul]
      rw [mul_comm]

lemma prod_map_toList_claim65
    {α M : Type*} [DecidableEq α] [CommMonoid M]
    (S : Finset α) (f : α → M) :
    (S.toList.map f).prod = ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hp := Finset.toList_insert ha
      calc
        ((insert a s).toList.map f).prod =
            ((a :: s.toList).map f).prod := by
              simpa [List.prod] using (List.Perm.foldr_eq (hp.map f) 1)
        _ = f a * (s.toList.map f).prod := by simp
        _ = ∏ x ∈ insert a s, f x := by simp [ih, ha]

lemma eval_claim65_matchingBasisMonomialPolynomial
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (c : G) (x : BooleanCube N) :
    GroupPolynomial.eval
        (claim65_matchingBasisMonomialPolynomial a b S c)
        (fun b k => b k) x =
      claim65_matchingBasisMonomialValue a b c S x := by
  unfold claim65_matchingBasisMonomialPolynomial claim65_matchingBasisMonomialValue
  have hfold := eval_claim65_matchingBasisFactorMultiply_fold a b hdisjoint
    S.toList (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G) x
  rw [hfold]
  rw [prod_map_toList_claim65 S (fun k =>
    claim65_matchingBasisCoordinate a b x k)]
  simp [GroupPolynomial.eval, GroupPolynomial.monomialEval]

lemma card_support_claim65_matchingBasisFactor_term
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (k : Fin N) (c : G)
    (u : G × Finset (Fin N))
    (hu : u ∈ (claim65_matchingBasisFactor a b k c).terms) :
    u.2.card ≤ 1 := by
  classical
  by_cases hk : ∃ i, b i = k
  · let i := Classical.choose hk
    simp [claim65_matchingBasisFactor, hk] at hu
    rcases hu with rfl | rfl | rfl <;> simp
  · simp [claim65_matchingBasisFactor, hk] at hu
    rcases hu with rfl
    simp

lemma hasDegreeAtMost_claim65_matchingBasisFactorMultiply
    {N t d : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (k : Fin N) (p : GroupPolynomial (Fin N) G)
    (hp : p.HasDegreeAtMost d) :
    (claim65_matchingBasisFactorMultiply a b k p).HasDegreeAtMost (d + 1) := by
  classical
  intro u hu
  change u ∈ (claim65_matchingBasisFactorMultiply a b k p).terms at hu
  simp only [claim65_matchingBasisFactorMultiply] at hu
  rcases List.mem_flatMap.mp hu with ⟨t, ht, hu⟩
  rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
  calc
    (t.2 ∪ v.2).card ≤ t.2.card + v.2.card := Finset.card_union_le _ _
    _ ≤ d + 1 := by
      have htdeg := hp t ht
      have hvcard := card_support_claim65_matchingBasisFactor_term a b k t.1 v hv
      omega

lemma hasDegreeAtMost_claim65_matchingBasisFactorMultiply_fold
    {N t d : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (ks : List (Fin N))
    (p : GroupPolynomial (Fin N) G)
    (hp : p.HasDegreeAtMost d) :
    (ks.foldl (fun p k => claim65_matchingBasisFactorMultiply a b k p) p).HasDegreeAtMost
      (d + ks.length) := by
  induction ks generalizing p d with
  | nil =>
      simpa using hp
  | cons k ks ih =>
      rw [List.foldl_cons]
      have hstep :
          (claim65_matchingBasisFactorMultiply a b k p).HasDegreeAtMost (d + 1) :=
        hasDegreeAtMost_claim65_matchingBasisFactorMultiply a b k p hp
      have htail := ih (p := claim65_matchingBasisFactorMultiply a b k p) (d := d + 1) hstep
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail

lemma hasDegreeAtMost_claim65_matchingBasisMonomialPolynomial
    {N t d : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (S : Finset (Fin N)) (c : G)
    (hS : S.card ≤ d) :
    (claim65_matchingBasisMonomialPolynomial a b S c).HasDegreeAtMost d := by
  unfold claim65_matchingBasisMonomialPolynomial
  have hbase : (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G).HasDegreeAtMost 0 := by
    intro u hu
    simp at hu
    subst u
    simp
  have hfold := hasDegreeAtMost_claim65_matchingBasisFactorMultiply_fold
    a b S.toList (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G) hbase
  have hfold' :
      (S.toList.foldl (fun p k => claim65_matchingBasisFactorMultiply a b k p)
        (⟨[(c, ∅)]⟩ : GroupPolynomial (Fin N) G)).HasDegreeAtMost S.card := by
    simpa [Nat.zero_add] using hfold
  intro u hu
  exact le_trans (hfold' u hu) hS

/-- The standard polynomial realizing `q` read in the modified matching basis: each term `(c, S)`
is replaced by `claim65_matchingBasisMonomialPolynomial a b S c`. -/
noncomputable def claim65_matchingBasisRealization
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (q : GroupPolynomial (Fin N) G) :
    GroupPolynomial (Fin N) G :=
  ⟨q.terms.flatMap (fun u =>
    (claim65_matchingBasisMonomialPolynomial a b u.2 u.1).terms)⟩

/-- `claim65_matchingBasisRealization a b q` evaluates, as a standard polynomial, to the
modified-basis evaluation of `q`. -/
lemma eval_claim65_matchingBasisRealization
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (q : GroupPolynomial (Fin N) G) (x : BooleanCube N) :
    GroupPolynomial.eval (claim65_matchingBasisRealization a b q)
        (fun b k => b k) x =
      claim65_matchingBasisEval a b q x := by
  cases q with
  | mk terms =>
      induction terms with
      | nil =>
          simp [claim65_matchingBasisRealization, GroupPolynomial.eval,
            claim65_matchingBasisEval]
      | cons u us ih =>
          rcases u with ⟨c, S⟩
          simp only [claim65_matchingBasisRealization, GroupPolynomial.eval,
            claim65_matchingBasisEval, List.flatMap_cons, List.map_append,
            List.sum_append, List.map_cons, List.sum_cons]
          have hmono := eval_claim65_matchingBasisMonomialPolynomial
            a b hdisjoint S c x
          have htail := ih
          simpa only [claim65_matchingBasisRealization, GroupPolynomial.eval,
            claim65_matchingBasisEval] using congrArg₂ (· + ·) hmono htail

lemma hasDegreeAtMost_claim65_matchingBasisRealization
    {N t d : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (q : GroupPolynomial (Fin N) G)
    (hq : q.HasDegreeAtMost d) :
    (claim65_matchingBasisRealization a b q).HasDegreeAtMost d := by
  cases q with
  | mk terms =>
      intro u hu
      change u ∈ terms.flatMap (fun v =>
        (claim65_matchingBasisMonomialPolynomial a b v.2 v.1).terms) at hu
      rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
      rcases v with ⟨c, S⟩
      have hS := hq (c, S) hv
      have hmono :=
        hasDegreeAtMost_claim65_matchingBasisMonomialPolynomial a b S c hS
      exact hmono u huv

lemma claim65_matchingBasisEval_eq_sum_coeff
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (q : GroupPolynomial (Fin N) G)
    (x : BooleanCube N) :
    claim65_matchingBasisEval a b q x =
      ∑ S : Finset (Fin N),
        claim65_matchingBasisMonomialValue a b
          (GroupPolynomial.coeff q S) S x := by
  classical
  cases q with
  | mk terms =>
      induction terms with
      | nil =>
          simp [claim65_matchingBasisEval, GroupPolynomial.coeff,
            claim65_matchingBasisMonomialValue]
      | cons u us ih =>
          rcases u with ⟨c, T⟩
          have hsplit : ∀ S : Finset (Fin N),
              claim65_matchingBasisMonomialValue a b
                  ((if T = S then c else 0) +
                    GroupPolynomial.coeff ({terms := us} : GroupPolynomial (Fin N) G) S)
                  S x =
                claim65_matchingBasisMonomialValue a b
                  (if T = S then c else 0) S x +
                claim65_matchingBasisMonomialValue a b
                  (GroupPolynomial.coeff ({terms := us} : GroupPolynomial (Fin N) G) S)
                  S x := by
            intro S
            unfold claim65_matchingBasisMonomialValue
            rw [smul_add]
          have hcoeff_cons : ∀ S : Finset (Fin N),
              GroupPolynomial.coeff
                  ({terms := (c, T) :: us} : GroupPolynomial (Fin N) G) S =
                (if T = S then c else 0) +
                  GroupPolynomial.coeff ({terms := us} :
                    GroupPolynomial (Fin N) G) S := by
            intro S
            simp [GroupPolynomial.coeff]
          have hright :
              (∑ S : Finset (Fin N),
                claim65_matchingBasisMonomialValue a b
                  (GroupPolynomial.coeff ({terms := (c, T) :: us} :
                    GroupPolynomial (Fin N) G) S) S x) =
                ∑ S : Finset (Fin N),
                  (claim65_matchingBasisMonomialValue a b
                    ((if T = S then c else 0) +
                      GroupPolynomial.coeff ({terms := us} :
                        GroupPolynomial (Fin N) G) S) S x) := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [hcoeff_cons S]
          have hsplitSum :
              (∑ S : Finset (Fin N),
                claim65_matchingBasisMonomialValue a b
                  ((if T = S then c else 0) +
                    GroupPolynomial.coeff ({terms := us} :
                      GroupPolynomial (Fin N) G) S) S x) =
                ∑ S : Finset (Fin N),
                  (claim65_matchingBasisMonomialValue a b
                    (if T = S then c else 0) S x +
                    claim65_matchingBasisMonomialValue a b
                      (GroupPolynomial.coeff ({terms := us} :
                        GroupPolynomial (Fin N) G) S) S x) := by
            apply Finset.sum_congr rfl
            intro S hS
            exact hsplit S
          have hhead :
              (∑ S : Finset (Fin N),
                claim65_matchingBasisMonomialValue a b
                  (if T = S then c else 0) S x) =
                claim65_matchingBasisMonomialValue a b c T x := by
            have hhead' := Finset.sum_eq_single T
              (f := fun S : Finset (Fin N) =>
                claim65_matchingBasisMonomialValue a b
                  (if T = S then c else 0) S x)
              (s := (Finset.univ : Finset (Finset (Fin N))))
              (by
                intro S hS hne
                simp [claim65_matchingBasisMonomialValue, Ne.symm hne])
              (by
                intro hnot
                exact (hnot (Finset.mem_univ T)).elim)
            simpa using hhead'
          have hleft :
              claim65_matchingBasisEval a b
                  ({terms := (c, T) :: us} : GroupPolynomial (Fin N) G) x =
                claim65_matchingBasisMonomialValue a b c T x +
                  claim65_matchingBasisEval a b
                    ({terms := us} : GroupPolynomial (Fin N) G) x := by
            simp [claim65_matchingBasisEval]
          have hsumadd :
              (∑ S : Finset (Fin N),
                (claim65_matchingBasisMonomialValue a b
                  (if T = S then c else 0) S x +
                 claim65_matchingBasisMonomialValue a b
                  (GroupPolynomial.coeff ({terms := us} :
                    GroupPolynomial (Fin N) G) S) S x)) =
              (∑ S : Finset (Fin N),
                claim65_matchingBasisMonomialValue a b
                  (if T = S then c else 0) S x) +
              (∑ S : Finset (Fin N),
                claim65_matchingBasisMonomialValue a b
                  (GroupPolynomial.coeff ({terms := us} :
                    GroupPolynomial (Fin N) G) S) S x) := by
            rw [Finset.sum_add_distrib]
          rw [hleft, hright, hsplitSum, hsumadd, hhead, ih]

lemma claim65_matchingBasisMonomialPolynomial_coeff_zero
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S T : Finset (Fin N)) :
    GroupPolynomial.coeff
        (claim65_matchingBasisMonomialPolynomial a b S (0 : G)) T = 0 := by
  have heval : ∀ x : BooleanCube N,
      GroupPolynomial.eval
          (claim65_matchingBasisMonomialPolynomial a b S (0 : G))
          (fun b k => b k) x =
        GroupPolynomial.eval
          (⟨[]⟩ : GroupPolynomial (Fin N) G)
          (fun b k => b k) x := by
    intro x
    rw [eval_claim65_matchingBasisMonomialPolynomial
      a b hdisjoint S 0 x]
    simp [claim65_matchingBasisMonomialValue, GroupPolynomial.eval]
  have hcoeff := coeff_booleanCube_eq_of_eval_eq
    (claim65_matchingBasisMonomialPolynomial a b S (0 : G))
    (⟨[]⟩ : GroupPolynomial (Fin N) G) heval T
  simpa [GroupPolynomial.coeff] using hcoeff

lemma claim65_matchingBasisMonomialPolynomial_coeff_zero_of_not_eq_or_lt
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (U T : Finset (Fin N)) (c : G)
    (hne : T ≠ U) (hnotlt : ¬paperGradedLexLt T U) :
    GroupPolynomial.coeff
        (claim65_matchingBasisMonomialPolynomial a b U c) T = 0 := by
  have hlist : ∀ (terms : List (G × Finset (Fin N))),
      (∀ v ∈ terms, claim65_standardExpansionRelation a b U v.2) →
      GroupPolynomial.coeff ({terms := terms} : GroupPolynomial (Fin N) G) T = 0 := by
    intro terms hterms
    induction terms with
    | nil => simp [GroupPolynomial.coeff]
    | cons v vs ih =>
        simp only [GroupPolynomial.coeff, List.map_cons, List.sum_cons]
        by_cases hvT : v.2 = T
        · have hshape := claim65_standardExpansionRelation_eq_or_paperGradedLexLt
            a b hedge hdisjoint horder U T (hvT ▸ hterms v (by simp))
          rcases hshape with hEq | hLex
          · exact False.elim (hne hEq)
          · exact False.elim (hnotlt hLex)
        · have htail : ∀ w ∈ vs,
              claim65_standardExpansionRelation a b U w.2 := by
            intro w hw
            exact hterms w (by simp [hw])
          rw [ite_eq_right hvT]
          simpa [GroupPolynomial.coeff] using ih htail
  apply hlist (claim65_matchingBasisMonomialPolynomial a b U c).terms
  intro v hv
  exact claim65_matchingBasisMonomialPolynomial_relation
    a b hedge hdisjoint U c v hv

lemma claim65_matchingBasisMonomialPolynomial_coeff_add
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (c d : G) (T : Finset (Fin N)) :
    GroupPolynomial.coeff
        (claim65_matchingBasisMonomialPolynomial a b S (c + d)) T =
      GroupPolynomial.coeff
          (claim65_matchingBasisMonomialPolynomial a b S c) T +
        GroupPolynomial.coeff
          (claim65_matchingBasisMonomialPolynomial a b S d) T := by
  have heval : ∀ x : BooleanCube N,
      GroupPolynomial.eval
          (claim65_matchingBasisMonomialPolynomial a b S (c + d))
          (fun b k => b k) x =
        GroupPolynomial.eval
            ({terms :=
              (claim65_matchingBasisMonomialPolynomial a b S c).terms ++
                (claim65_matchingBasisMonomialPolynomial a b S d).terms} :
              GroupPolynomial (Fin N) G)
            (fun b k => b k) x := by
    intro x
    calc
      GroupPolynomial.eval
          (claim65_matchingBasisMonomialPolynomial a b S (c + d))
          (fun b k => b k) x =
          claim65_matchingBasisMonomialValue a b (c + d) S x :=
        eval_claim65_matchingBasisMonomialPolynomial
          a b hdisjoint S (c + d) x
      _ = claim65_matchingBasisMonomialValue a b c S x +
          claim65_matchingBasisMonomialValue a b d S x := by
        unfold claim65_matchingBasisMonomialValue
        rw [smul_add]
      _ = GroupPolynomial.eval
            (claim65_matchingBasisMonomialPolynomial a b S c)
            (fun b k => b k) x +
          GroupPolynomial.eval
            (claim65_matchingBasisMonomialPolynomial a b S d)
            (fun b k => b k) x := by
        rw [eval_claim65_matchingBasisMonomialPolynomial
          a b hdisjoint S c x,
          eval_claim65_matchingBasisMonomialPolynomial
            a b hdisjoint S d x]
      _ = GroupPolynomial.eval
            ({terms :=
              (claim65_matchingBasisMonomialPolynomial a b S c).terms ++
                (claim65_matchingBasisMonomialPolynomial a b S d).terms} :
              GroupPolynomial (Fin N) G)
            (fun b k => b k) x := by
        simp [GroupPolynomial.eval]
  have hcoeff := coeff_booleanCube_eq_of_eval_eq
    (claim65_matchingBasisMonomialPolynomial a b S (c + d))
    ({terms :=
      (claim65_matchingBasisMonomialPolynomial a b S c).terms ++
        (claim65_matchingBasisMonomialPolynomial a b S d).terms} :
      GroupPolynomial (Fin N) G) heval T
  simpa [GroupPolynomial.coeff, List.map_append, List.sum_append] using hcoeff

lemma claim65_matchingBasisRealization_coeff_eq_sum_coeff
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (q : GroupPolynomial (Fin N) G) (T : Finset (Fin N)) :
    GroupPolynomial.coeff
        (claim65_matchingBasisRealization a b q) T =
      ∑ S : Finset (Fin N),
        GroupPolynomial.coeff
          (claim65_matchingBasisMonomialPolynomial a b S
            (GroupPolynomial.coeff q S)) T := by
  classical
  cases q with
  | mk terms =>
      induction terms with
      | nil =>
          symm
          apply Finset.sum_eq_zero
          intro S hS
          exact claim65_matchingBasisMonomialPolynomial_coeff_zero
            a b hdisjoint S T
      | cons u us ih =>
          rcases u with ⟨c, S⟩
          have hsplit : ∀ U : Finset (Fin N),
              GroupPolynomial.coeff
                  (claim65_matchingBasisMonomialPolynomial a b U
                    ((if S = U then c else 0) +
                      GroupPolynomial.coeff
                        ({terms := us} : GroupPolynomial (Fin N) G) U)) T =
                GroupPolynomial.coeff
                    (claim65_matchingBasisMonomialPolynomial a b U
                      (if S = U then c else 0)) T +
                  GroupPolynomial.coeff
                    (claim65_matchingBasisMonomialPolynomial a b U
                      (GroupPolynomial.coeff
                        ({terms := us} : GroupPolynomial (Fin N) G) U)) T := by
            intro U
            exact claim65_matchingBasisMonomialPolynomial_coeff_add
              a b hdisjoint U _ _ T
          have hcoeff_cons : ∀ U : Finset (Fin N),
              GroupPolynomial.coeff
                  ({terms := (c, S) :: us} : GroupPolynomial (Fin N) G) U =
                (if S = U then c else 0) +
                  GroupPolynomial.coeff ({terms := us} :
                    GroupPolynomial (Fin N) G) U := by
            intro U
            simp [GroupPolynomial.coeff]
          have hright :
              (∑ U : Finset (Fin N),
                GroupPolynomial.coeff
                  (claim65_matchingBasisMonomialPolynomial a b U
                    (GroupPolynomial.coeff
                      ({terms := (c, S) :: us} : GroupPolynomial (Fin N) G) U)) T) =
                ∑ U : Finset (Fin N),
                  (GroupPolynomial.coeff
                    (claim65_matchingBasisMonomialPolynomial a b U
                      ((if S = U then c else 0) +
                        GroupPolynomial.coeff ({terms := us} :
                          GroupPolynomial (Fin N) G) U)) T) := by
            apply Finset.sum_congr rfl
            intro U hU
            rw [hcoeff_cons U]
          have hsplitSum :
              (∑ U : Finset (Fin N),
                GroupPolynomial.coeff
                  (claim65_matchingBasisMonomialPolynomial a b U
                    ((if S = U then c else 0) +
                      GroupPolynomial.coeff ({terms := us} :
                        GroupPolynomial (Fin N) G) U)) T) =
                ∑ U : Finset (Fin N),
                  (GroupPolynomial.coeff
                    (claim65_matchingBasisMonomialPolynomial a b U
                      (if S = U then c else 0)) T +
                    GroupPolynomial.coeff
                    (claim65_matchingBasisMonomialPolynomial a b U
                      (GroupPolynomial.coeff ({terms := us} :
                        GroupPolynomial (Fin N) G) U)) T) := by
            apply Finset.sum_congr rfl
            intro U hU
            exact hsplit U
          have hhead :
              (∑ U : Finset (Fin N),
                GroupPolynomial.coeff
                  (claim65_matchingBasisMonomialPolynomial a b U
                    (if S = U then c else 0)) T) =
                GroupPolynomial.coeff
                  (claim65_matchingBasisMonomialPolynomial a b S c) T := by
            have hhead' := Finset.sum_eq_single S
              (f := fun U : Finset (Fin N) =>
                GroupPolynomial.coeff
                  (claim65_matchingBasisMonomialPolynomial a b U
                    (if S = U then c else 0)) T)
              (s := (Finset.univ : Finset (Finset (Fin N))))
              (by
                intro U hU hne
                have hne' : S ≠ U := Ne.symm hne
                simpa [hne'] using
                  (claim65_matchingBasisMonomialPolynomial_coeff_zero
                    a b hdisjoint U T))
              (by
                intro hnot
                exact (hnot (Finset.mem_univ S)).elim)
            simpa using hhead'
          have hleft :
              GroupPolynomial.coeff
                  (claim65_matchingBasisRealization a b
                    ({terms := (c, S) :: us} : GroupPolynomial (Fin N) G)) T =
                GroupPolynomial.coeff
                    (claim65_matchingBasisMonomialPolynomial a b S c) T +
                  GroupPolynomial.coeff
                    (claim65_matchingBasisRealization a b
                      ({terms := us} : GroupPolynomial (Fin N) G)) T := by
            simp [claim65_matchingBasisRealization, GroupPolynomial.coeff,
              List.flatMap_cons, List.map_append, List.sum_append]
          rw [hleft, ih, hright, hsplitSum, Finset.sum_add_distrib, hhead]

/-- Uniqueness of coefficients in the modified matching basis: two polynomials with the same
modified-basis evaluation at every point of the cube have the same coefficients. -/
lemma claim65_matchingBasisCoeff_eq_of_eval_eq
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (horder : ∀ i, a i < b i)
    (p q : GroupPolynomial (Fin N) G)
    (hEq : ∀ x : BooleanCube N,
      claim65_matchingBasisEval a b p x =
        claim65_matchingBasisEval a b q x) :
    ∀ S, GroupPolynomial.coeff p S = GroupPolynomial.coeff q S := by
  classical
  have hrawCoeff : ∀ T : Finset (Fin N),
      GroupPolynomial.coeff
          (claim65_matchingBasisRealization a b p) T =
        GroupPolynomial.coeff
          (claim65_matchingBasisRealization a b q) T := by
    intro T
    apply coeff_booleanCube_eq_of_eval_eq
    intro x
    rw [eval_claim65_matchingBasisRealization a b hdisjoint p x,
      eval_claim65_matchingBasisRealization a b hdisjoint q x,
      hEq x]
  by_contra hnot
  push Not at hnot
  obtain ⟨T, hTdiff⟩ := hnot
  let D : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Finset (Fin N))).filter
      (fun U => GroupPolynomial.coeff p U ≠ GroupPolynomial.coeff q U)
  have hD : D.Nonempty := by
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTdiff⟩⟩
  obtain ⟨T, hTmem, hTmax⟩ :=
    exists_paperGradedLex_max_finset D hD
  have hTdiff' :
      GroupPolynomial.coeff p T ≠ GroupPolynomial.coeff q T :=
    (Finset.mem_filter.mp hTmem).2
  let fp : Finset (Fin N) → G := fun U =>
    GroupPolynomial.coeff
      (claim65_matchingBasisMonomialPolynomial a b U
        (GroupPolynomial.coeff p U)) T
  let fq : Finset (Fin N) → G := fun U =>
    GroupPolynomial.coeff
      (claim65_matchingBasisMonomialPolynomial a b U
        (GroupPolynomial.coeff q U)) T
  have htail : ∀ U ∈
      (Finset.univ : Finset (Finset (Fin N))).erase T, fp U = fq U := by
    intro U hU
    have hne : T ≠ U := by
      exact (Finset.mem_erase.mp hU).1.symm
    by_cases hUD : U ∈ D
    · have hnotlt : ¬paperGradedLexLt T U := by
        intro hlex
        exact hTmax U hUD hlex
      have hzeroP : fp U = 0 := by
        dsimp [fp]
        exact claim65_matchingBasisMonomialPolynomial_coeff_zero_of_not_eq_or_lt
          a b hedge hdisjoint horder U T (GroupPolynomial.coeff p U)
          hne hnotlt
      have hzeroQ : fq U = 0 := by
        dsimp [fq]
        exact claim65_matchingBasisMonomialPolynomial_coeff_zero_of_not_eq_or_lt
          a b hedge hdisjoint horder U T (GroupPolynomial.coeff q U)
          hne hnotlt
      rw [hzeroP, hzeroQ]
    · have hcoef :
          GroupPolynomial.coeff p U = GroupPolynomial.coeff q U := by
        by_contra hne'
        exact hUD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      dsimp [fp, fq]
      rw [hcoef]
  have htailSum :
      (∑ U ∈ (Finset.univ : Finset (Finset (Fin N))).erase T, fp U) =
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin N))).erase T, fq U := by
    apply Finset.sum_congr rfl
    intro U hU
    exact htail U hU
  have hdecompP :
      (∑ U : Finset (Fin N),
        GroupPolynomial.coeff
          (claim65_matchingBasisMonomialPolynomial a b U
            (GroupPolynomial.coeff p U)) T) =
        fp T + ∑ U ∈
          (Finset.univ : Finset (Finset (Fin N))).erase T, fp U := by
    dsimp [fp]
    rw [← Finset.sum_erase_add
      (Finset.univ : Finset (Finset (Fin N))) _ (Finset.mem_univ T), add_comm]
  have hdecompQ :
      (∑ U : Finset (Fin N),
        GroupPolynomial.coeff
          (claim65_matchingBasisMonomialPolynomial a b U
            (GroupPolynomial.coeff q U)) T) =
        fq T + ∑ U ∈
          (Finset.univ : Finset (Finset (Fin N))).erase T, fq U := by
    dsimp [fq]
    rw [← Finset.sum_erase_add
      (Finset.univ : Finset (Finset (Fin N))) _ (Finset.mem_univ T), add_comm]
  have hrawAtT := hrawCoeff T
  rw [claim65_matchingBasisRealization_coeff_eq_sum_coeff
      a b hdisjoint p T,
    claim65_matchingBasisRealization_coeff_eq_sum_coeff
      a b hdisjoint q T,
    hdecompP, hdecompQ, htailSum] at hrawAtT
  have hfp : fp T = fq T := add_right_cancel hrawAtT
  have htopP : fp T = GroupPolynomial.coeff p T := by
    dsimp [fp]
    exact claim65_matchingBasisMonomialPolynomial_coeff_self
      a b hedge hdisjoint horder T (GroupPolynomial.coeff p T)
  have htopQ : fq T = GroupPolynomial.coeff q T := by
    dsimp [fq]
    exact claim65_matchingBasisMonomialPolynomial_coeff_self
      a b hedge hdisjoint horder T (GroupPolynomial.coeff q T)
  exact hTdiff' (by rw [← htopP, hfp, htopQ])

/-- The terms of `p` whose support is disjoint from `E`. -/
noncomputable def claim65_matchingBasisRestrict
    {N : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin N) G) (E : Finset (Fin N)) :
    GroupPolynomial (Fin N) G :=
  ⟨p.terms.filter (fun u => Disjoint u.2 E)⟩

lemma claim65_matchingBasisMonomialValue_eq_zero_of_not_disjoint
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (c : G) (S E : Finset (Fin N))
    (x : BooleanCube N)
    (hzero : ∀ k ∈ E, claim65_matchingBasisCoordinate a b x k = 0)
    (hnot : ¬Disjoint S E) :
    claim65_matchingBasisMonomialValue a b c S x = 0 := by
  rcases Finset.not_disjoint_iff.mp hnot with ⟨k, hkS, hkE⟩
  unfold claim65_matchingBasisMonomialValue
  have hprod : (∏ k ∈ S,
      claim65_matchingBasisCoordinate a b x k) = 0 :=
    Finset.prod_eq_zero hkS (hzero k hkE)
  rw [hprod]
  simp

lemma claim65_matchingBasisEval_restrict_of_zero
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (p : GroupPolynomial (Fin N) G) (E : Finset (Fin N))
    (x : BooleanCube N)
    (hzero : ∀ k ∈ E, claim65_matchingBasisCoordinate a b x k = 0) :
    claim65_matchingBasisEval a b
        (claim65_matchingBasisRestrict p E) x =
      claim65_matchingBasisEval a b p x := by
  have hfilter : ∀ (terms : List (G × Finset (Fin N))),
      (List.map (fun t =>
        claim65_matchingBasisMonomialValue a b t.1 t.2 x)
        (terms.filter (fun u => Disjoint u.2 E))).sum =
      (List.map (fun t =>
        claim65_matchingBasisMonomialValue a b t.1 t.2 x) terms).sum := by
    intro terms
    induction terms with
    | nil => simp
    | cons u us ih =>
        rcases u with ⟨c, S⟩
        by_cases hdis : Disjoint S E
        · simp [hdis, ih]
        · have hz := claim65_matchingBasisMonomialValue_eq_zero_of_not_disjoint
            a b c S E x hzero hdis
          simp [hdis, hz, ih]
  cases p with
  | mk terms =>
      simpa [claim65_matchingBasisRestrict, claim65_matchingBasisEval] using
        hfilter terms

lemma claim65_matchingBasisEval_restrict_congr
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (p : GroupPolynomial (Fin N) G) (E : Finset (Fin N))
    (x y : BooleanCube N)
    (hcoord : ∀ k, k ∉ E →
      claim65_matchingBasisCoordinate a b x k =
        claim65_matchingBasisCoordinate a b y k) :
    claim65_matchingBasisEval a b
        (claim65_matchingBasisRestrict p E) x =
      claim65_matchingBasisEval a b
        (claim65_matchingBasisRestrict p E) y := by
  have hfilter : ∀ (terms : List (G × Finset (Fin N))),
      (List.map (fun t =>
        claim65_matchingBasisMonomialValue a b t.1 t.2 x)
        (terms.filter (fun u => Disjoint u.2 E))).sum =
      (List.map (fun t =>
        claim65_matchingBasisMonomialValue a b t.1 t.2 y)
        (terms.filter (fun u => Disjoint u.2 E))).sum := by
    intro terms
    induction terms with
    | nil => simp
    | cons u us ih =>
        rcases u with ⟨c, S⟩
        by_cases hdis : Disjoint S E
        · have hmono :
              claim65_matchingBasisMonomialValue a b c S x =
                claim65_matchingBasisMonomialValue a b c S y := by
            unfold claim65_matchingBasisMonomialValue
            congr 1
            apply Finset.prod_congr rfl
            intro k hk
            apply hcoord k
            intro hkE
            exact (Finset.disjoint_left.mp hdis) hk hkE
          simp [hdis, hmono, ih]
        · simp [hdis, ih]
  cases p with
  | mk terms =>
      simpa [claim65_matchingBasisRestrict, claim65_matchingBasisEval] using
        hfilter terms

lemma claim65_matchingBasisRestrict_coeff_of_disjoint
    {N : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin N) G) (E S : Finset (Fin N))
    (hdis : Disjoint S E) :
    GroupPolynomial.coeff (claim65_matchingBasisRestrict p E) S =
      GroupPolynomial.coeff p S := by
  classical
  have hfilter : ∀ (terms : List (G × Finset (Fin N))),
      GroupPolynomial.coeff
          ({terms := terms.filter (fun u => Disjoint u.2 E)} :
            GroupPolynomial (Fin N) G) S =
        GroupPolynomial.coeff
          ({terms := terms} : GroupPolynomial (Fin N) G) S := by
    intro terms
    induction terms with
    | nil => simp [GroupPolynomial.coeff]
    | cons u us ih =>
        rcases u with ⟨c, T⟩
        by_cases hT : T = S
        · subst T
          by_cases hTE : Disjoint S E
          · simpa [GroupPolynomial.coeff, hTE] using ih
          · exact (hTE hdis).elim
        · by_cases hTE : Disjoint T E
          · simpa [GroupPolynomial.coeff, hT, hTE] using ih
          · simpa [GroupPolynomial.coeff, hT, hTE] using ih
  cases p with
  | mk terms =>
      simpa [claim65_matchingBasisRestrict] using hfilter terms

lemma eval_claim65_edgeSubstitute_matchingBasisMonomialPolynomial_of_mem
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (c : G) (x : BooleanCube N) (i : Fin t)
    (hS : b i ∈ S) :
    GroupPolynomial.eval
        (claim65_edgeSubstitute (a i) (b i)
          (claim65_matchingBasisMonomialPolynomial a b S c))
        (fun b k => b k) x = 0 := by
  rw [claim65_edgeSubstitute, eval_affinePairSubstitutePolynomial]
  · change GroupPolynomial.eval (claim65_matchingBasisMonomialPolynomial a b S c)
      (fun b k => b k)
      (fun k =>
        affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse (a i) (b i)) (b i) x k) = 0
    rw [eval_claim65_matchingBasisMonomialPolynomial a b hdisjoint S c]
    exact claim65_matchingBasisMonomialValue_on_edge_eq_zero
      a b hedge hdisjoint c S x i hS
  · exact (hedge i).symm
  · simp [claim65_edgeCollapse, hedge i]

lemma claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
    {N t : ℕ}
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (x : BooleanCube N) (i : Fin t)
    (k : Fin N) (hk : k ∈ S) (hbi : b i ∉ S) :
    claim65_matchingBasisCoordinate a b
        (affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse (a i) (b i)) (b i) x) k =
      claim65_matchingBasisCoordinate a b x k := by
  have hpoint : ∀ v : Fin N, v ≠ b i →
      affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse (a i) (b i)) (b i) x v = x v := by
    intro v hv
    simp [affinePairSubstituteCoordinate, claim65_edgeCollapse, hv]
  have ha_not : ∀ j, a j ≠ b i := by
    intro j hji
    by_cases hji' : j = i
    · subst j
      exact hedge i hji
    · have hd := hdisjoint i j (Ne.symm hji')
      have hmemi : b i ∈ ({a i, b i} : Finset (Fin N)) := by simp
      have hmemj : b i ∈ ({a j, b j} : Finset (Fin N)) := by
        simp [hji]
      exact (Finset.disjoint_left.mp hd) hmemi hmemj
  have hknot : k ≠ b i := by
    intro h
    exact hbi (h ▸ hk)
  unfold claim65_matchingBasisCoordinate
  rw [hpoint k hknot]
  apply congrArg (fun z : ℤ => claim65_bitInt (x k) + z)
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hbk : b j = k
  · rw [hbk, hpoint (a j) (ha_not j)]
  · simp [hbk]

lemma eval_claim65_edgeSubstitute_matchingBasisMonomialPolynomial_of_not_mem
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (c : G) (x : BooleanCube N) (i : Fin t)
    (hS : b i ∉ S) :
    GroupPolynomial.eval
        (claim65_edgeSubstitute (a i) (b i)
          (claim65_matchingBasisMonomialPolynomial a b S c))
        (fun b k => b k) x =
      claim65_matchingBasisMonomialValue a b c S x := by
  rw [claim65_edgeSubstitute, eval_affinePairSubstitutePolynomial]
  · change GroupPolynomial.eval (claim65_matchingBasisMonomialPolynomial a b S c)
      (fun b k => b k)
      (fun k =>
        affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse (a i) (b i)) (b i) x k) =
      claim65_matchingBasisMonomialValue a b c S x
    rw [eval_claim65_matchingBasisMonomialPolynomial a b hdisjoint S c]
    unfold claim65_matchingBasisMonomialValue
    apply congrArg (fun z : ℤ => z • c)
    apply Finset.prod_congr rfl
    intro k hk
    exact claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
      a b hedge hdisjoint S x i k hk hS
  · exact (hedge i).symm
  · simp [claim65_edgeCollapse, hedge i]

lemma eval_claim65_twoEdgeSubstitute_matchingBasisMonomialPolynomial
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (S : Finset (Fin N)) (c : G) (x : BooleanCube N)
    (i j : Fin t) (hSi : b i ∉ S) (hSj : b j ∉ S) :
    GroupPolynomial.eval
        (claim65_twoEdgeSubstitute (a i) (b i) (a j) (b j)
          (claim65_matchingBasisMonomialPolynomial a b S c))
        (fun b k => b k) x =
      claim65_matchingBasisMonomialValue a b c S x := by
  rw [claim65_twoEdgeSubstitute, eval_affinePairSubstitutePolynomial]
  · change GroupPolynomial.eval
      (claim65_edgeSubstitute (a i) (b i)
        (claim65_matchingBasisMonomialPolynomial a b S c))
      (fun b k => b k)
      (fun k =>
        affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse (a j) (b j)) (b j) x k) =
      claim65_matchingBasisMonomialValue a b c S x
    rw [eval_claim65_edgeSubstitute_matchingBasisMonomialPolynomial_of_not_mem
      a b hedge hdisjoint S c
      (fun k =>
        affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse (a j) (b j)) (b j) x k) i hSi]
    unfold claim65_matchingBasisMonomialValue
    apply congrArg (fun z : ℤ => z • c)
    apply Finset.prod_congr rfl
    intro k hk
    exact claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
      a b hedge hdisjoint S x j k hk hSj
  · exact (hedge j).symm
  · simp [claim65_edgeCollapse, hedge j]

lemma claim65_twoEdge_eval_eq_nested
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (i j : Fin t)
    (hedge : ∀ k, a k ≠ b k)
    (p : GroupPolynomial (Fin N) G) (x : BooleanCube N) :
    GroupPolynomial.eval
        (claim65_twoEdgeSubstitute (a i) (b i) (a j) (b j) p)
        (fun b k => b k) x =
      GroupPolynomial.eval p (fun b k => b k)
        (affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse (a i) (b i)) (b i)
          (affinePairSubstituteCoordinate (fun b k => b k)
            (claim65_edgeCollapse (a j) (b j)) (b j) x)) := by
  rw [claim65_twoEdgeSubstitute, eval_affinePairSubstitutePolynomial]
  · rw [claim65_edgeSubstitute, eval_affinePairSubstitutePolynomial]
    · rfl
    · exact (hedge i).symm
    · simp [claim65_edgeCollapse, hedge i]
  · exact (hedge j).symm
  · simp [claim65_edgeCollapse, hedge j]

/-- Pairwise consistency in coefficients: if `R_i` and `R_j` agree after restriction to both
edges `{a i, b i}` and `{a j, b j}`, then their modified-basis expansions have the same
coefficient on every set `S` that avoids both right endpoints `b i` and `b j`. -/
lemma claim65_matchingBasisCoeff_eq_of_twoEdgeCompatibility
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N)
    (hedge : ∀ k, a k ≠ b k)
    (hdisjoint : ∀ k l, k ≠ l →
      Disjoint ({a k, b k} : Finset (Fin N)) ({a l, b l}))
    (horder : ∀ k, a k < b k)
    (i j : Fin t) (hij : i ≠ j)
    (Ri Rj : GroupPolynomial (Fin N) G)
    (hcompat : ∀ x : BooleanCube N,
      GroupPolynomial.eval
          (claim65_twoEdgeSubstitute (a i) (b i) (a j) (b j) Ri)
          (fun b k => b k) x =
        GroupPolynomial.eval
          (claim65_twoEdgeSubstitute (a j) (b j) (a i) (b i) Rj)
          (fun b k => b k) x) :
    ∀ S, b i ∉ S → b j ∉ S →
      GroupPolynomial.coeff
        (claim65_standardBasisExpansion a b Ri) S =
      GroupPolynomial.coeff
        (claim65_standardBasisExpansion a b Rj) S := by
  classical
  have hbij : b i ≠ b j := by
    intro h
    have hd := hdisjoint i j hij
    have hmemi : b i ∈ ({a i, b i} : Finset (Fin N)) := by simp
    have hmemj : b i ∈ ({a j, b j} : Finset (Fin N)) := by simp [h]
    exact (Finset.disjoint_left.mp hd) hmemi hmemj
  let E : Finset (Fin N) := {b i, b j}
  intro S hSi hSj
  have hSdis : Disjoint S E := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkE
    simp [E] at hkE
    rcases hkE with rfl | rfl
    · exact hSi hkS
    · exact hSj hkS
  let qi := claim65_standardBasisExpansion a b Ri
  let qj := claim65_standardBasisExpansion a b Rj
  have hEq : ∀ x : BooleanCube N,
      claim65_matchingBasisEval a b
          (claim65_matchingBasisRestrict qi E) x =
        claim65_matchingBasisEval a b
          (claim65_matchingBasisRestrict qj E) x := by
    intro x
    let xi : BooleanCube N :=
      affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse (a i) (b i)) (b i) x
    let xj : BooleanCube N :=
      affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse (a j) (b j)) (b j) x
    have hcoord_i : ∀ k, k ∉ E →
        claim65_matchingBasisCoordinate a b
            (affinePairSubstituteCoordinate (fun b k => b k)
              (claim65_edgeCollapse (a i) (b i)) (b i) xj) k =
          claim65_matchingBasisCoordinate a b x k := by
      intro k hk
      have hkbi : b i ∉ ({k} : Finset (Fin N)) := by
        intro hmem
        have hmem' : b i = k := Finset.mem_singleton.mp hmem
        exact hk (by simp [E, hmem'])
      have hkbj : b j ∉ ({k} : Finset (Fin N)) := by
        intro hmem
        have hmem' : b j = k := Finset.mem_singleton.mp hmem
        exact hk (by simp [E, hmem'])
      have hi' :=
        claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
          a b hedge hdisjoint {k} xj i k (by simp) hkbi
      have hj' :=
        claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
          a b hedge hdisjoint {k} x j k (by simp) hkbj
      exact hi'.trans hj'
    have hcoord_j : ∀ k, k ∉ E →
        claim65_matchingBasisCoordinate a b
            (affinePairSubstituteCoordinate (fun b k => b k)
              (claim65_edgeCollapse (a j) (b j)) (b j) xi) k =
          claim65_matchingBasisCoordinate a b x k := by
      intro k hk
      have hkbi : b i ∉ ({k} : Finset (Fin N)) := by
        intro hmem
        have hmem' : b i = k := Finset.mem_singleton.mp hmem
        exact hk (by simp [E, hmem'])
      have hkbj : b j ∉ ({k} : Finset (Fin N)) := by
        intro hmem
        have hmem' : b j = k := Finset.mem_singleton.mp hmem
        exact hk (by simp [E, hmem'])
      have hj' :=
        claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
          a b hedge hdisjoint {k} xi j k (by simp) hkbj
      have hi' :=
        claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
          a b hedge hdisjoint {k} x i k (by simp) hkbi
      exact hj'.trans hi'
    let yi : BooleanCube N :=
      affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse (a i) (b i)) (b i) xj
    let yj : BooleanCube N :=
      affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse (a j) (b j)) (b j) xi
    have hzero_i : ∀ k ∈ E,
        claim65_matchingBasisCoordinate a b yi k = 0 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with hki | hkj
      · subst k
        simpa [yi] using
          claim65_matchingBasisCoordinate_on_edge_rightEndpoint_zero
            a b hedge hdisjoint xj i
      · have hkj' : k = b j := Finset.mem_singleton.mp hkj
        subst k
        have hread :=
          claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
            a b hedge hdisjoint {b j} xj i (b j) (by simp)
            (by simp [hbij])
        have hzero :=
          claim65_matchingBasisCoordinate_on_edge_rightEndpoint_zero
            a b hedge hdisjoint x j
        calc
          claim65_matchingBasisCoordinate a b yi (b j) =
              claim65_matchingBasisCoordinate a b xj (b j) := by
                exact hread
          _ = 0 := by exact hzero
    have hzero_j : ∀ k ∈ E,
        claim65_matchingBasisCoordinate a b yj k = 0 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with hki | hkj
      · subst k
        have hread :=
          claim65_matchingBasisCoordinate_edgeSubstitute_eq_of_not_mem
            a b hedge hdisjoint {b i} xi j (b i) (by simp)
            (by simp [hbij.symm])
        have hzero :=
          claim65_matchingBasisCoordinate_on_edge_rightEndpoint_zero
            a b hedge hdisjoint x i
        calc
          claim65_matchingBasisCoordinate a b yj (b i) =
              claim65_matchingBasisCoordinate a b xi (b i) := by
                exact hread
          _ = 0 := by exact hzero
      · have hkj' : k = b j := Finset.mem_singleton.mp hkj
        subst k
        simpa [yj] using
          claim65_matchingBasisCoordinate_on_edge_rightEndpoint_zero
            a b hedge hdisjoint xi j
    have hleft := claim65_twoEdge_eval_eq_nested a b i j hedge Ri x
    have hright := claim65_twoEdge_eval_eq_nested a b j i hedge Rj x
    have hraw :
        GroupPolynomial.eval Ri (fun b k => b k) yi =
          GroupPolynomial.eval Rj (fun b k => b k) yj := by
      calc
        GroupPolynomial.eval Ri (fun b k => b k) yi =
            GroupPolynomial.eval
              (claim65_twoEdgeSubstitute (a i) (b i) (a j) (b j) Ri)
              (fun b k => b k) x := by
                simpa [yi, xj] using hleft.symm
        _ = GroupPolynomial.eval
              (claim65_twoEdgeSubstitute (a j) (b j) (a i) (b i) Rj)
              (fun b k => b k) x := hcompat x
        _ = GroupPolynomial.eval Rj (fun b k => b k) yj := by
                simpa [yj, xi] using hright
    have hfull :
        claim65_matchingBasisEval a b qi yi =
          claim65_matchingBasisEval a b qj yj := by
      calc
        claim65_matchingBasisEval a b qi yi =
            GroupPolynomial.eval Ri (fun b k => b k) yi := by
              exact claim65_matchingBasisEval_standardBasisExpansion
                a b hedge hdisjoint Ri yi
        _ = GroupPolynomial.eval Rj (fun b k => b k) yj := hraw
        _ = claim65_matchingBasisEval a b qj yj := by
              exact (claim65_matchingBasisEval_standardBasisExpansion
                a b hedge hdisjoint Rj yj).symm
    have hri_zero :
        claim65_matchingBasisEval a b
            (claim65_matchingBasisRestrict qi E) yi =
          claim65_matchingBasisEval a b qi yi := by
      apply claim65_matchingBasisEval_restrict_of_zero
      exact hzero_i
    have hrj_zero :
        claim65_matchingBasisEval a b
            (claim65_matchingBasisRestrict qj E) yj =
          claim65_matchingBasisEval a b qj yj := by
      apply claim65_matchingBasisEval_restrict_of_zero
      exact hzero_j
    have hri_congr :
        claim65_matchingBasisEval a b
            (claim65_matchingBasisRestrict qi E) x =
          claim65_matchingBasisEval a b
            (claim65_matchingBasisRestrict qi E) yi := by
      apply claim65_matchingBasisEval_restrict_congr
      intro k hk
      exact (hcoord_i k hk).symm
    have hrj_congr :
        claim65_matchingBasisEval a b
            (claim65_matchingBasisRestrict qj E) x =
          claim65_matchingBasisEval a b
            (claim65_matchingBasisRestrict qj E) yj := by
      apply claim65_matchingBasisEval_restrict_congr
      intro k hk
      exact (hcoord_j k hk).symm
    calc
      claim65_matchingBasisEval a b
          (claim65_matchingBasisRestrict qi E) x =
          claim65_matchingBasisEval a b qi yi := by
            rw [hri_congr, hri_zero]
      _ = claim65_matchingBasisEval a b qj yj := hfull
      _ = claim65_matchingBasisEval a b
          (claim65_matchingBasisRestrict qj E) x := by
            rw [hrj_congr, hrj_zero]
  have hcoeff := claim65_matchingBasisCoeff_eq_of_eval_eq
    a b hedge hdisjoint horder
    (claim65_matchingBasisRestrict qi E)
    (claim65_matchingBasisRestrict qj E) hEq
  calc
    GroupPolynomial.coeff qi S =
        GroupPolynomial.coeff (claim65_matchingBasisRestrict qi E) S := by
          symm
          apply claim65_matchingBasisRestrict_coeff_of_disjoint
          exact hSdis
    _ = GroupPolynomial.coeff (claim65_matchingBasisRestrict qj E) S :=
      hcoeff S
    _ = GroupPolynomial.coeff qj S := by
      apply claim65_matchingBasisRestrict_coeff_of_disjoint
      exact hSdis

lemma claim65_coeff_eq_zero_of_hasDegreeAtMost_of_card_gt
    {N d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin N) G)
    (hp : p.HasDegreeAtMost d)
    (S : Finset (Fin N)) (hS : d < S.card) :
    GroupPolynomial.coeff p S = 0 := by
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [GroupPolynomial.coeff]
      | cons u us ih =>
          rcases u with ⟨c, T⟩
          have hT : T.card ≤ d := hp (c, T) (by simp)
          have hne : T ≠ S := by
            intro hEq
            subst T
            omega
          have htail :
              GroupPolynomial.coeff ({terms := us} :
                GroupPolynomial (Fin N) G) S = 0 := by
            apply ih
            intro v hv
            exact hp v (by simp [hv])
          simpa [GroupPolynomial.coeff, hne] using htail

/-! ### TR26-152 Claim 6.9, matching case -/

/-- Claim 6.9 of TR26-152, matching case. Let `{a i, b i}` (`i < t`) be disjoint edges with
`a i < b i`, and let `R i` be polynomials of degree at most `d`, where `d + 2 ≤ t`. If for all
`i ≠ j` the restrictions of `R i` and `R j` to both edges agree on the cube (the input from
Claim 6.7), then there is a single polynomial of degree at most `d` whose restriction to each
edge `{a i, b i}` agrees with that of `R i`. The polynomial is built by choosing common
coefficients in the modified matching basis; this gluing is used in Claim 6.6. -/
theorem claim65_matching_globalPolynomial_of_pairwiseSubstitution
    {N t d : ℕ} {G : Type*} [AddCommGroup G]
    (hdt : d + 2 ≤ t)
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (horder : ∀ i, a i < b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (R : Fin t → GroupPolynomial (Fin N) G)
    (hR : ∀ i, (R i).HasDegreeAtMost d)
    (hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube N,
        GroupPolynomial.eval
            (claim65_twoEdgeSubstitute (a i) (b i) (a j) (b j) (R i))
            (fun b k => b k) x =
          GroupPolynomial.eval
            (claim65_twoEdgeSubstitute (a j) (b j) (a i) (b i) (R j))
            (fun b k => b k) x) :
    ∃ globalPoly : GroupPolynomial (Fin N) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i,
        ∀ x : BooleanCube N,
          GroupPolynomial.eval
              (claim65_edgeSubstitute (a i) (b i) globalPoly)
              (fun b k => b k) x =
      GroupPolynomial.eval
              (claim65_edgeSubstitute (a i) (b i) (R i))
              (fun b k => b k) x := by
  classical
  have hbinj : Function.Injective b := by
    intro i j h
    by_contra hij
    have hd' := hdisjoint i j hij
    have hmemi : b i ∈ ({a i, b i} : Finset (Fin N)) := by simp
    have hmemj : b i ∈ ({a j, b j} : Finset (Fin N)) := by simp [h]
    exact (Finset.disjoint_left.mp hd') hmemi hmemj

  have havoid :
      ∀ S : Finset (Fin N), S.card ≤ d → ∃ i, b i ∉ S := by
    intro S hS
    by_contra hnone
    push Not at hnone
    let B := (Finset.univ : Finset (Fin t)).image b
    have hBcard : B.card = t := by
      dsimp [B]
      simpa using Finset.card_image_of_injective
        (Finset.univ : Finset (Fin t)) hbinj
    have hBsub : B ⊆ S := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact hnone i
    have hle := Finset.card_le_card hBsub
    omega

  let Q : Fin t → GroupPolynomial (Fin N) G := fun i =>
    claim65_standardBasisExpansion a b (R i)

  let commonCoeff : Finset (Fin N) → G := fun S =>
    if h : ∃ i, b i ∉ S then
      GroupPolynomial.coeff (Q (Classical.choose h)) S
    else 0

  have hcommon :
      ∀ (i : Fin t) (S : Finset (Fin N)),
        S.card ≤ d → b i ∉ S →
        commonCoeff S = GroupPolynomial.coeff (Q i) S := by
    intro i S hS hbi
    dsimp [commonCoeff]
    split
    · rename_i hex
      have hk := Classical.choose_spec hex
      by_cases hki : Classical.choose hex = i
      · subst i
        rfl
      · simpa [Q] using
          (claim65_matchingBasisCoeff_eq_of_twoEdgeCompatibility
            a b hedge hdisjoint horder
            (Classical.choose hex) i hki
            (R (Classical.choose hex)) (R i)
            (hcompat (Classical.choose hex) i hki)
            S hk hbi)
    · rename_i hex
      exact (hex (havoid S hS)).elim

  let A := (Finset.univ : Finset (Finset (Fin N))).filter
    (fun S => S.card ≤ d)
  let q : GroupPolynomial (Fin N) G :=
    ⟨A.toList.map (fun S => (commonCoeff S, S))⟩

  have hqcoeff :
      ∀ S : Finset (Fin N),
        GroupPolynomial.coeff q S =
          if S.card ≤ d then commonCoeff S else 0 := by
    dsimp [q, A]
    intro S
    simp [GroupPolynomial.coeff]

  have hqdegree : q.HasDegreeAtMost d := by
    intro u hu
    change u ∈ A.toList.map (fun S => (commonCoeff S, S)) at hu
    rcases List.mem_map.mp hu with ⟨S, hS, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2

  let globalPoly := claim65_matchingBasisRealization a b q
  have hglobaldegree :=
    hasDegreeAtMost_claim65_matchingBasisRealization a b q hqdegree

  have hqmatch :
      ∀ (i : Fin t) (x : BooleanCube N),
        claim65_matchingBasisEval a b q
            (affinePairSubstituteCoordinate (fun b k => b k)
              (claim65_edgeCollapse (a i) (b i)) (b i) x) =
          claim65_matchingBasisEval a b (Q i)
            (affinePairSubstituteCoordinate (fun b k => b k)
              (claim65_edgeCollapse (a i) (b i)) (b i) x) := by
    intro i x
    let y : BooleanCube N :=
      affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse (a i) (b i)) (b i) x
    have hQiDegree : (Q i).HasDegreeAtMost d := by
      dsimp [Q]
      exact claim65_standardBasisExpansion_hasDegreeAtMost
        a b hedge hdisjoint horder (R i) (hR i)
    rw [claim65_matchingBasisEval_eq_sum_coeff a b q y,
      claim65_matchingBasisEval_eq_sum_coeff a b (Q i) y]
    apply Finset.sum_congr rfl
    intro S hsum
    by_cases hbi : b i ∈ S
    · have hzeroQ :
          claim65_matchingBasisMonomialValue a b
              (GroupPolynomial.coeff q S) S y = 0 := by
        simpa [y] using
          claim65_matchingBasisMonomialValue_on_edge_eq_zero
            a b hedge hdisjoint (GroupPolynomial.coeff q S) S
            x i hbi
      have hzeroQi :
          claim65_matchingBasisMonomialValue a b
              (GroupPolynomial.coeff (Q i) S) S y = 0 := by
        simpa [y] using
          claim65_matchingBasisMonomialValue_on_edge_eq_zero
            a b hedge hdisjoint (GroupPolynomial.coeff (Q i) S) S
            x i hbi
      rw [hzeroQ, hzeroQi]
    · by_cases hS : S.card ≤ d
      · have hc := hcommon i S hS hbi
        rw [hqcoeff S, ite_eq_left hS, hc]
      · have hzero :=
          claim65_coeff_eq_zero_of_hasDegreeAtMost_of_card_gt
            (Q i) hQiDegree S (Nat.lt_of_not_ge hS)
        rw [hqcoeff S, ite_eq_right hS, hzero]

  have hedgeEval : ∀ (i : Fin t) (p : GroupPolynomial (Fin N) G)
      (x : BooleanCube N),
      GroupPolynomial.eval
          (claim65_edgeSubstitute (a i) (b i) p)
          (fun b k => b k) x =
        GroupPolynomial.eval p (fun b k => b k)
          (affinePairSubstituteCoordinate (fun b k => b k)
            (claim65_edgeCollapse (a i) (b i)) (b i) x) := by
    intro i p x
    rw [claim65_edgeSubstitute, eval_affinePairSubstitutePolynomial]
    · rfl
    · exact (hedge i).symm
    · simp [claim65_edgeCollapse, hedge i]

  refine ⟨globalPoly, hglobaldegree, ?_⟩
  intro i x
  let y : BooleanCube N :=
    affinePairSubstituteCoordinate (fun b k => b k)
      (claim65_edgeCollapse (a i) (b i)) (b i) x
  calc
    GroupPolynomial.eval
        (claim65_edgeSubstitute (a i) (b i) globalPoly)
        (fun b k => b k) x =
        GroupPolynomial.eval globalPoly (fun b k => b k) y := by
          simpa [y] using hedgeEval i globalPoly x
    _ = claim65_matchingBasisEval a b q y := by
      dsimp [globalPoly]
      exact eval_claim65_matchingBasisRealization a b hdisjoint q y
    _ = claim65_matchingBasisEval a b (Q i) y := by
      simpa [y] using hqmatch i x
    _ = GroupPolynomial.eval (R i) (fun b k => b k) y := by
      dsimp [Q]
      exact claim65_matchingBasisEval_standardBasisExpansion
        a b hedge hdisjoint (R i) y
    _ = GroupPolynomial.eval
        (claim65_edgeSubstitute (a i) (b i) (R i))
        (fun b k => b k) x := by
      symm
      exact hedgeEval i (R i) x

end

end Slice.LowDegreeTest
