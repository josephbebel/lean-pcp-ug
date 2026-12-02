import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Slice.LowDegreeTest.BooleanCube.Distance
import Slice.LowDegreeTest.FixedEndpointSlice
import Slice.LowDegreeTest.BooleanCube.Affine
import Slice.LowDegreeTest.Matching.Switch
import Slice.LowDegreeTest.Section5.SmallDistance
import Slice.LowDegreeTest.Section5.SmallDistanceSampling
import Slice.LowDegreeTest.Section4.ErrorUnion

/-!
# TR26-152 Lemma 2.14: distance of polynomials on the mixed cube/slice domain

On the domain `{0,1}^n × Slice N (N / 2)`, a nonzero polynomial of degree at most `d` is nonzero
on a large fraction of points. Two forms are proved:

* `mixedSlice_strong_disagreement_prob_ge`: Lemma 2.14 of TR26-152 (Amireddy, Behera, Srinivasan,
  Sudan, Willumsgaard, *Low-Degree Testing Over Boolean Slices*): the fraction is at least
  `2^(-d) (1 - N^(-α))` for `d ≤ N^α`. This is [ABSS25, Theorem 1.1] (Amireddy, Behera,
  Srinivasan, Sudan, *A Near-Optimal Polynomial Distance Lemma over Boolean Slices*), extended to
  products with a cube as in Appendix A of TR26-152;
* `mixedSlice_disagreement_prob_ge`: the weaker bound `2^(-2d)` of Remark 2.15, valid for
  `2 d ≤ N`.

The balanced-slice case (`mixedSlice_abss25_middle_slice_distance`) is derived from the matching
sampling bound of Lemma 5.1 (`lemma51_matching_sampling`). The cube coordinates are then removed
one at a time by induction on `n`, splitting a polynomial according to the value of its last cube
variable.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Variables of the mixed domain `{0,1}^n × Slice N r`: `n` cube coordinates and `N` slice
coordinates. -/
abbrev MixedSliceVariable (n N : ℕ) := Fin n ⊕ Fin N

/-- The evaluation of the variables `MixedSliceVariable n N` at a point `(x, S)`: cube variables
read `x`, and the slice variable `k` is the indicator of `k ∈ S`. -/
def mixedSliceCoordinate {n N r : ℕ}
    (z : BooleanCube n × Slice N r) : MixedSliceVariable n N → Bool :=
  Sum.elim z.1 (fun k => if k ∈ z.2.1 then true else false)

/-- The points of `{0,1}^n × Slice N r` at which the polynomials `p` and `q` take different
values. -/
def mixedSliceDisagreement
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (MixedSliceVariable n N) G) :
    Finset (BooleanCube n × Slice N r) :=
  (Finset.univ : Finset (BooleanCube n × Slice N r)).filter (fun z =>
    GroupPolynomial.eval p mixedSliceCoordinate z ≠
      GroupPolynomial.eval q mixedSliceCoordinate z)

/-- The points of `{0,1}^n × Slice N r` at which the polynomial `p` is nonzero. -/
def mixedSliceSupport
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n N) G) :
    Finset (BooleanCube n × Slice N r) :=
  (Finset.univ : Finset (BooleanCube n × Slice N r)).filter (fun z =>
    GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0)

lemma mem_mixedSliceSupport
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n N) G)
    (z : BooleanCube n × Slice N r) :
    z ∈ mixedSliceSupport p ↔
      GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0 := by
  simp [mixedSliceSupport]

/-- A function on the slice `Slice N r` that is not constant changes value along some edge of
the Johnson graph, that is, between `S` and the set obtained from `S` by swapping some `a ∈ S`
for some `b ∉ S`. This starts the degree induction for the slice-distance bound. -/
lemma exists_slice_adjacent_ne
    {N r : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice N r → G)
    (hvar : ∃ S T : Slice N r, f S ≠ f T) :
    ∃ (S : Slice N r) (a b : Fin N)
      (ha : a ∈ (S : Finset (Fin N))) (hb : b ∉ (S : Finset (Fin N))),
      f S ≠ f (Slice.swap S a ha b hb) := by
  by_contra h
  push Not at h
  rcases hvar with ⟨S, T, hST⟩
  apply hST
  apply johnson_graph_connected_addCommGroup f
  intro U a b ha hb
  exact h U a b ha hb

/-- The point of `{0,1}^(n+1) × Slice N r` obtained from `z` by appending `b` as the last cube
coordinate. -/
def mixedSliceExtension {n N r : ℕ} (b : Bool)
    (z : BooleanCube n × Slice N r) :
    BooleanCube (n + 1) × Slice N r :=
  (Fin.lastCases b (fun i => z.1 i), z.2)

/-- The last cube variable of `MixedSliceVariable (n + 1) N`. -/
def mixedSliceLast {n N : ℕ} : MixedSliceVariable (n + 1) N :=
  Sum.inl (Fin.last n)

/-- The variable map `MixedSliceVariable (n + 1) N → MixedSliceVariable n N` that fixes the first
`n` cube variables and the slice variables. The last cube variable, which is always erased before
this map is applied (`mixedSliceDropTerm`), is sent to the slice variable `0`; this needs
`0 < N`. -/
def mixedSliceLastIndex {n N : ℕ} (hN : 0 < N) :
    MixedSliceVariable (n + 1) N → MixedSliceVariable n N :=
  Sum.elim
    (Fin.lastCases (Sum.inr ⟨0, hN⟩) (fun i => Sum.inl i))
    Sum.inr

/-- A monomial with the last cube variable removed from its support, reindexed to
`MixedSliceVariable n N`. -/
def mixedSliceDropTerm {n N : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (t : G × Finset (MixedSliceVariable (n + 1) N)) :
    G × Finset (MixedSliceVariable n N) :=
  (t.1, (t.2.erase mixedSliceLast).image (mixedSliceLastIndex hN))

/-- The monomials of `p` that do not contain the last cube variable. This polynomial is the
restriction of `p` to last cube coordinate `false`. -/
def mixedSliceFalsePolynomial {n N : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G) :
    GroupPolynomial (MixedSliceVariable n N) G :=
  ⟨p.terms.filterMap (fun t =>
    dite (mixedSliceLast ∉ t.2) (fun _ => some (mixedSliceDropTerm hN t)) (fun _ => none))⟩

/-- The monomials of `p` that contain the last cube variable, with that variable removed. This
polynomial is the difference between the restrictions of `p` to last coordinate `true` and
`false`, and has degree one less than `p`. -/
def mixedSliceDifferencePolynomial {n N : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G) :
    GroupPolynomial (MixedSliceVariable n N) G :=
  ⟨p.terms.filterMap (fun t =>
    dite (mixedSliceLast ∈ t.2) (fun _ => some (mixedSliceDropTerm hN t)) (fun _ => none))⟩

/-- The sum of `mixedSliceFalsePolynomial` and `mixedSliceDifferencePolynomial`: the restriction
of `p` to last cube coordinate `true`. -/
def mixedSliceTruePolynomial {n N : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G) :
    GroupPolynomial (MixedSliceVariable n N) G :=
  groupPolynomialAdd (mixedSliceFalsePolynomial hN p)
    (mixedSliceDifferencePolynomial hN p)

lemma mixedSliceCoordinate_lastIndex_cast
    {n N r : ℕ} (hN : 0 < N) (b : Bool)
    (z : BooleanCube n × Slice N r) (i : Fin n) :
    mixedSliceCoordinate z (mixedSliceLastIndex hN (Sum.inl i.castSucc)) =
      mixedSliceCoordinate (mixedSliceExtension b z) (Sum.inl i.castSucc) := by
  simp [mixedSliceLastIndex, mixedSliceExtension, mixedSliceCoordinate]

lemma monomialEval_mixedSliceDropTerm_of_not_mem
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (b : Bool) (c : G)
    (S : Finset (MixedSliceVariable (n + 1) N))
    (hS : mixedSliceLast (n := n) ∉ S)
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.monomialEval mixedSliceCoordinate c
        (mixedSliceDropTerm hN (c, S)).2 z =
      GroupPolynomial.monomialEval mixedSliceCoordinate c S
        (mixedSliceExtension b z) := by
  unfold mixedSliceDropTerm
  unfold GroupPolynomial.monomialEval
  by_cases hleft : ∀ i ∈ (S.erase mixedSliceLast).image
      (mixedSliceLastIndex hN), mixedSliceCoordinate z i = true
  · rw [ite_eq_left hleft]
    rw [ite_eq_left]
    intro i hi
    cases i with
    | inl i =>
        by_cases hilast : i = Fin.last n
        · subst i
          exact (hS hi).elim
        · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr hilast
          subst i
          have hjmem : Sum.inl j.castSucc ∈ S.erase mixedSliceLast := by
            apply Finset.mem_erase.mpr
            exact ⟨by simp [mixedSliceLast], hi⟩
          rw [← mixedSliceCoordinate_lastIndex_cast hN b z j]
          exact hleft _ (Finset.mem_image.mpr ⟨_, hjmem, rfl⟩)
    | inr j =>
        have hjmem : Sum.inr j ∈ S.erase mixedSliceLast := by
          apply Finset.mem_erase.mpr
          exact ⟨by simp [mixedSliceLast], hi⟩
        exact hleft _ (Finset.mem_image.mpr ⟨_, hjmem, rfl⟩)
  · rw [ite_eq_right hleft]
    rw [ite_eq_right]
    intro hall
    apply hleft
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_erase.mp hj
    cases j with
    | inl j =>
        by_cases hjlast : j = Fin.last n
        · subst j
          exact (hj'.1 (by simp [mixedSliceLast])).elim
        · obtain ⟨i, hi⟩ := (Fin.exists_castSucc_eq).mpr hjlast
          subst j
          rw [mixedSliceCoordinate_lastIndex_cast hN b z i]
          exact hall _ hj'.2
    | inr j =>
        exact hall _ hj'.2

lemma monomialEval_mixedSliceLast_false
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (MixedSliceVariable (n + 1) N))
    (z : BooleanCube n × Slice N r)
    (hS : mixedSliceLast ∈ S) :
    GroupPolynomial.monomialEval mixedSliceCoordinate c S
        (mixedSliceExtension false z) = 0 := by
  unfold GroupPolynomial.monomialEval
  rw [ite_eq_right]
  intro hall
  have hlast := hall (mixedSliceLast) hS
  simp [mixedSliceLast, mixedSliceExtension, mixedSliceCoordinate] at hlast

lemma monomialEval_mixedSliceDropTerm_of_mem
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (c : G)
    (S : Finset (MixedSliceVariable (n + 1) N))
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.monomialEval mixedSliceCoordinate c
        (mixedSliceDropTerm hN (c, S)).2 z =
      GroupPolynomial.monomialEval mixedSliceCoordinate c S
        (mixedSliceExtension true z) := by
  unfold mixedSliceDropTerm
  unfold GroupPolynomial.monomialEval
  by_cases hleft : ∀ i ∈ (S.erase mixedSliceLast).image
      (mixedSliceLastIndex hN), mixedSliceCoordinate z i = true
  · rw [ite_eq_left hleft]
    rw [ite_eq_left]
    intro i hi
    cases i with
    | inl i =>
        by_cases hilast : i = Fin.last n
        · subst i
          simp [mixedSliceExtension, mixedSliceCoordinate]
        · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr hilast
          subst i
          have hjmem : Sum.inl j.castSucc ∈ S.erase mixedSliceLast := by
            apply Finset.mem_erase.mpr
            exact ⟨by simp [mixedSliceLast], hi⟩
          rw [← mixedSliceCoordinate_lastIndex_cast hN true z j]
          exact hleft _ (Finset.mem_image.mpr ⟨_, hjmem, rfl⟩)
    | inr j =>
        have hjmem : Sum.inr j ∈ S.erase mixedSliceLast := by
          apply Finset.mem_erase.mpr
          exact ⟨by simp [mixedSliceLast], hi⟩
        exact hleft _ (Finset.mem_image.mpr ⟨_, hjmem, rfl⟩)
  · rw [ite_eq_right hleft]
    rw [ite_eq_right]
    intro hall
    apply hleft
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_erase.mp hj
    cases j with
    | inl j =>
        by_cases hjlast : j = Fin.last n
        · subst j
          exact (hj'.1 (by simp [mixedSliceLast])).elim
        · obtain ⟨i, hi⟩ := (Fin.exists_castSucc_eq).mpr hjlast
          subst j
          rw [mixedSliceCoordinate_lastIndex_cast hN true z i]
          exact hall _ hj'.2
    | inr j =>
        exact hall _ hj'.2

lemma monomialEval_mixedSliceLast_true_sub_false
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (c : G)
    (S : Finset (MixedSliceVariable (n + 1) N))
    (hS : mixedSliceLast (n := n) ∈ S)
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.monomialEval mixedSliceCoordinate c S
        (mixedSliceExtension true z) -
      GroupPolynomial.monomialEval mixedSliceCoordinate c S
        (mixedSliceExtension false z) =
      GroupPolynomial.monomialEval mixedSliceCoordinate c
        (mixedSliceDropTerm hN (c, S)).2 z := by
  have hfalse : GroupPolynomial.monomialEval mixedSliceCoordinate c S
      (mixedSliceExtension false z) = 0 := by
    exact monomialEval_mixedSliceLast_false c S z hS
  rw [hfalse, sub_zero]
  exact (monomialEval_mixedSliceDropTerm_of_mem hN c S z).symm

lemma monomialEval_mixedSliceLast_independent
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (c : G)
    (S : Finset (MixedSliceVariable (n + 1) N))
    (hS : mixedSliceLast (n := n) ∉ S)
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.monomialEval mixedSliceCoordinate c S
        (mixedSliceExtension true z) =
      GroupPolynomial.monomialEval mixedSliceCoordinate c S
        (mixedSliceExtension false z) := by
  exact (monomialEval_mixedSliceDropTerm_of_not_mem hN true c S hS z).symm.trans
    (monomialEval_mixedSliceDropTerm_of_not_mem hN false c S hS z)

lemma eval_mixedSliceDifferencePolynomial
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G)
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.eval (mixedSliceDifferencePolynomial hN p)
        mixedSliceCoordinate z =
      GroupPolynomial.eval p mixedSliceCoordinate (mixedSliceExtension true z) -
        GroupPolynomial.eval p mixedSliceCoordinate (mixedSliceExtension false z) := by
  classical
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [mixedSliceDifferencePolynomial, GroupPolynomial.eval]
      | cons t ts ih =>
          by_cases hS : mixedSliceLast ∈ t.2
          · simp only [mixedSliceDifferencePolynomial, GroupPolynomial.eval,
              List.filterMap_cons, dite_eq_left hS, List.map_cons, List.sum_cons]
            have hterm :
                GroupPolynomial.monomialEval mixedSliceCoordinate
                    (mixedSliceDropTerm hN t).1 (mixedSliceDropTerm hN t).2 z =
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension true z) -
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension false z) := by
              simpa [mixedSliceDropTerm] using
                (monomialEval_mixedSliceLast_true_sub_false hN t.1 t.2 hS z).symm
            rw [hterm]
            have ih' :
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 z)
                  (List.filterMap (fun t =>
                    if h : mixedSliceLast ∈ t.2 then
                      some (mixedSliceDropTerm hN t) else none) ts)).sum =
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension true z)) ts).sum -
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension false z)) ts).sum := by
              simpa [mixedSliceDifferencePolynomial, GroupPolynomial.eval] using ih
            rw [ih']
            abel
          · have hS' : mixedSliceLast ∉ t.2 := by simpa using hS
            simp only [mixedSliceDifferencePolynomial, GroupPolynomial.eval,
              List.filterMap_cons, dite_eq_right hS, List.map_cons, List.sum_cons]
            have ih' :
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 z)
                  (List.filterMap (fun t =>
                    if h : mixedSliceLast ∈ t.2 then
                      some (mixedSliceDropTerm hN t) else none) ts)).sum =
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension true z)) ts).sum -
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension false z)) ts).sum := by
              simpa [mixedSliceDifferencePolynomial, GroupPolynomial.eval] using ih
            have hterm :
                GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension true z) =
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension false z) :=
              monomialEval_mixedSliceLast_independent hN t.1 t.2 hS' z
            rw [hterm]
            simpa using ih'

lemma eval_mixedSliceFalsePolynomial
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G)
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.eval (mixedSliceFalsePolynomial hN p) mixedSliceCoordinate z =
      GroupPolynomial.eval p mixedSliceCoordinate (mixedSliceExtension false z) := by
  classical
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [mixedSliceFalsePolynomial, GroupPolynomial.eval]
      | cons t ts ih =>
          by_cases hS : mixedSliceLast ∉ t.2
          · simp only [mixedSliceFalsePolynomial, GroupPolynomial.eval,
              List.filterMap_cons, dite_eq_left hS, List.map_cons, List.sum_cons]
            have hterm : GroupPolynomial.monomialEval mixedSliceCoordinate
                (mixedSliceDropTerm hN t).1 (mixedSliceDropTerm hN t).2 z =
                GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                  (mixedSliceExtension false z) := by
              simpa [mixedSliceDropTerm] using
                (monomialEval_mixedSliceDropTerm_of_not_mem hN false t.1 t.2 hS z)
            rw [hterm]
            have ih' :
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 z)
                  (List.filterMap (fun t =>
                    if h : mixedSliceLast ∉ t.2 then
                      some (mixedSliceDropTerm hN t) else none) ts)).sum =
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension false z)) ts).sum := by
              simpa [mixedSliceFalsePolynomial, GroupPolynomial.eval] using ih
            exact congrArg (fun w : G =>
              GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                  (mixedSliceExtension false z) + w) ih'
          · have hS' : mixedSliceLast ∈ t.2 := by simpa using hS
            simp only [mixedSliceFalsePolynomial, GroupPolynomial.eval,
              List.filterMap_cons, dite_eq_right hS, List.map_cons, List.sum_cons]
            rw [monomialEval_mixedSliceLast_false t.1 t.2 z hS']
            have ih' :
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 z)
                  (List.filterMap (fun t =>
                    if h : mixedSliceLast ∉ t.2 then
                      some (mixedSliceDropTerm hN t) else none) ts)).sum =
                (List.map (fun t =>
                  GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2
                    (mixedSliceExtension false z)) ts).sum := by
              simpa [mixedSliceFalsePolynomial, GroupPolynomial.eval] using ih
            simpa using ih'

lemma eval_groupPolynomialAdd_mixed
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (MixedSliceVariable n N) G)
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.eval (groupPolynomialAdd p q) mixedSliceCoordinate z =
      GroupPolynomial.eval p mixedSliceCoordinate z +
        GroupPolynomial.eval q mixedSliceCoordinate z := by
  simp [groupPolynomialAdd, GroupPolynomial.eval]

lemma eval_groupPolynomialNeg_mixed
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n N) G)
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.eval (groupPolynomialNeg p) mixedSliceCoordinate z =
      -GroupPolynomial.eval p mixedSliceCoordinate z := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.map (fun t => (-t.1, t.2))).map
          (fun t : G × Finset (MixedSliceVariable n N) =>
            GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 z)).sum =
          -(terms.map (fun t =>
            GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 z)).sum
      simp only [List.map_map, Function.comp_def]
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [monomialEval_neg]
          abel

lemma eval_mixedSliceTruePolynomial
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G)
    (z : BooleanCube n × Slice N r) :
    GroupPolynomial.eval (mixedSliceTruePolynomial hN p)
        mixedSliceCoordinate z =
      GroupPolynomial.eval p mixedSliceCoordinate (mixedSliceExtension true z) := by
  rw [mixedSliceTruePolynomial, eval_groupPolynomialAdd_mixed,
    eval_mixedSliceFalsePolynomial, eval_mixedSliceDifferencePolynomial]
  abel

lemma hasDegreeAtMost_mixedSliceFalsePolynomial
    {n N d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G)
    (hp : p.HasDegreeAtMost d) :
    (mixedSliceFalsePolynomial hN p).HasDegreeAtMost d := by
  classical
  intro t ht
  change t ∈ p.terms.filterMap (fun u =>
    if h : mixedSliceLast ∉ u.2 then some (mixedSliceDropTerm hN u) else none) at ht
  rcases List.mem_filterMap.mp ht with ⟨u, hu, htu⟩
  split at htu
  · have htu' : mixedSliceDropTerm hN u = t := by simpa using htu
    subst t
    dsimp [mixedSliceDropTerm]
    calc
      ((u.2.erase mixedSliceLast).image (mixedSliceLastIndex hN)).card ≤
          (u.2.erase mixedSliceLast).card := Finset.card_image_le
      _ ≤ u.2.card := Finset.card_erase_le
      _ ≤ d := hp u hu
  · cases htu

lemma hasDegreeAtMost_mixedSliceDifferencePolynomial
    {n N d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G)
    (hp : p.HasDegreeAtMost d) :
    (mixedSliceDifferencePolynomial hN p).HasDegreeAtMost (d - 1) := by
  classical
  intro t ht
  change t ∈ p.terms.filterMap (fun u =>
    if h : mixedSliceLast ∈ u.2 then some (mixedSliceDropTerm hN u) else none) at ht
  rcases List.mem_filterMap.mp ht with ⟨u, hu, htu⟩
  split at htu
  · have htu' : mixedSliceDropTerm hN u = t := by simpa using htu
    subst t
    have hcard :
        ((u.2.erase mixedSliceLast).image (mixedSliceLastIndex hN)).card ≤
          u.2.card - 1 := by
      calc
        ((u.2.erase mixedSliceLast).image (mixedSliceLastIndex hN)).card ≤
            (u.2.erase mixedSliceLast).card := Finset.card_image_le
        _ = u.2.card - 1 := Finset.card_erase_of_mem ‹_›
    dsimp [mixedSliceDropTerm]
    have hdeg := hp u hu
    omega
  · cases htu

lemma hasDegreeAtMost_mixedSliceTruePolynomial
    {n N d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N) (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G)
    (hp : p.HasDegreeAtMost d) :
    (mixedSliceTruePolynomial hN p).HasDegreeAtMost d := by
  have hdiff : (mixedSliceDifferencePolynomial hN p).HasDegreeAtMost (d - 1) :=
    hasDegreeAtMost_mixedSliceDifferencePolynomial hN p hp
  have hdiff' : (mixedSliceDifferencePolynomial hN p).HasDegreeAtMost d := by
    intro t ht
    exact (hdiff t ht).trans (Nat.sub_le d 1)
  exact groupPolynomialAdd_hasDegreeAtMost _ _
    (hasDegreeAtMost_mixedSliceFalsePolynomial hN p hp) hdiff'

/-- The point of `{0,1}^n × Slice N r` obtained by forgetting the last cube coordinate. -/
def mixedSliceRestriction {n N r : ℕ}
    (z : BooleanCube (n + 1) × Slice N r) :
    BooleanCube n × Slice N r :=
  (fun i => z.1 i.castSucc, z.2)

lemma mixedSliceFalseExtension_restriction
    {n N r : ℕ} (z : BooleanCube (n + 1) × Slice N r)
    (h : z.1 (Fin.last n) = false) :
    mixedSliceExtension false (mixedSliceRestriction z) = z := by
  apply Prod.ext
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [mixedSliceExtension] using h.symm
    · simp [mixedSliceExtension, mixedSliceRestriction]
  · rfl

lemma mixedSliceTrueExtension_restriction
    {n N r : ℕ} (z : BooleanCube (n + 1) × Slice N r)
    (h : z.1 (Fin.last n) = true) :
    mixedSliceExtension true (mixedSliceRestriction z) = z := by
  apply Prod.ext
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [mixedSliceExtension] using h.symm
    · simp [mixedSliceExtension, mixedSliceRestriction]
  · rfl

lemma mixedSliceExtension_injective
    {n N r : ℕ} (b : Bool) :
    Function.Injective
      (mixedSliceExtension (n := n) (N := N) (r := r) b) := by
  intro z z' h
  rcases z with ⟨x, s⟩
  rcases z' with ⟨x', s'⟩
  have hs : s = s' := congrArg Prod.snd h
  have hx : x = x' := by
    funext i
    have hi := congrFun (congrArg Prod.fst h) i.castSucc
    simpa [mixedSliceExtension] using hi
  exact Prod.ext hx hs

lemma mixedSliceSupport_split
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N)
    (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G) :
    mixedSliceSupport (n := n + 1) (N := N) (r := r) p =
      (mixedSliceSupport (n := n) (N := N) (r := r)
        (mixedSliceFalsePolynomial hN p)).image
          (mixedSliceExtension (n := n) (N := N) (r := r) false) ∪
        (mixedSliceSupport (n := n) (N := N) (r := r)
          (mixedSliceTruePolynomial hN p)).image
          (mixedSliceExtension (n := n) (N := N) (r := r) true) := by
  classical
  ext z
  constructor
  · intro hz
    have hz' : GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0 := by
      exact (mem_mixedSliceSupport p z).mp hz
    cases hlast : z.1 (Fin.last n) with
    | false =>
        apply Finset.mem_union.mpr
        left
        refine Finset.mem_image.mpr ⟨mixedSliceRestriction z, ?_, ?_⟩
        · rw [mem_mixedSliceSupport]
          rw [eval_mixedSliceFalsePolynomial]
          rw [mixedSliceFalseExtension_restriction z hlast]
          exact hz'
        · exact mixedSliceFalseExtension_restriction z hlast
    | true =>
        apply Finset.mem_union.mpr
        right
        refine Finset.mem_image.mpr ⟨mixedSliceRestriction z, ?_, ?_⟩
        · rw [mem_mixedSliceSupport]
          rw [eval_mixedSliceTruePolynomial]
          rw [mixedSliceTrueExtension_restriction z hlast]
          exact hz'
        · exact mixedSliceTrueExtension_restriction z hlast
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_image.mp hz with ⟨z', hz', rfl⟩
      rw [mem_mixedSliceSupport] at hz' ⊢
      rw [eval_mixedSliceFalsePolynomial] at hz'
      exact hz'
    · rcases Finset.mem_image.mp hz with ⟨z', hz', rfl⟩
      rw [mem_mixedSliceSupport] at hz' ⊢
      rw [eval_mixedSliceTruePolynomial] at hz'
      exact hz'

lemma mixedSliceSupport_card_split
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 0 < N)
    (p : GroupPolynomial (MixedSliceVariable (n + 1) N) G) :
    (mixedSliceSupport (n := n + 1) (N := N) (r := r) p).card =
      (mixedSliceSupport (n := n) (N := N) (r := r)
        (mixedSliceFalsePolynomial hN p)).card +
        (mixedSliceSupport (n := n) (N := N) (r := r)
          (mixedSliceTruePolynomial hN p)).card := by
  classical
  rw [mixedSliceSupport_split (n := n) (N := N) (r := r) hN p]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (mixedSliceExtension_injective false),
      Finset.card_image_of_injective _ (mixedSliceExtension_injective true)]
  · rw [Finset.disjoint_left]
    intro z hzFalse hzTrue
    rcases Finset.mem_image.mp hzFalse with ⟨z₁, _, hfalse⟩
    rcases Finset.mem_image.mp hzTrue with ⟨z₂, _, htrue⟩
    have hEq : mixedSliceExtension false z₁ =
        mixedSliceExtension true z₂ := hfalse.trans htrue.symm
    have hlast := congrFun (congrArg Prod.fst hEq) (Fin.last n)
    simp [mixedSliceExtension] at hlast

lemma eval_mixedSlice_eq_of_hasDegreeAtMost_zero
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n N) G)
    (hp : p.HasDegreeAtMost 0)
    (z z' : BooleanCube n × Slice N r) :
    GroupPolynomial.eval p mixedSliceCoordinate z =
      GroupPolynomial.eval p mixedSliceCoordinate z' := by
  classical
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [GroupPolynomial.eval]
      | cons t ts ih =>
          have ht : t.2.card ≤ 0 := hp t (by simp)
          have ht0 : t.2 = ∅ :=
            Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
          have hpTail : ({ terms := ts } : GroupPolynomial
              (MixedSliceVariable n N) G).HasDegreeAtMost 0 := by
            intro u hu
            exact hp u (by simp [hu])
          have ih' := ih hpTail
          have ih'' :
              (List.map (fun u =>
                GroupPolynomial.monomialEval mixedSliceCoordinate u.1 u.2 z) ts).sum =
              (List.map (fun u =>
                GroupPolynomial.monomialEval mixedSliceCoordinate u.1 u.2 z') ts).sum := by
            simpa [GroupPolynomial.eval] using ih'
          simp only [GroupPolynomial.eval, List.map_cons, List.sum_cons]
          rw [show GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 z = t.1 by
                simp [GroupPolynomial.monomialEval, ht0],
              show GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 z' = t.1 by
                simp [GroupPolynomial.monomialEval, ht0],
              ih'']

lemma mixedSliceSupport_eq_empty_of_eval_eq_zero
    {n N r : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n N) G)
    (hzero : ∀ z : BooleanCube n × Slice N r,
      GroupPolynomial.eval p mixedSliceCoordinate z = 0) :
    mixedSliceSupport (n := n) (N := N) (r := r) p =
      (∅ : Finset (BooleanCube n × Slice N r)) := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hs
  rcases hs with ⟨z, hz⟩
  exact (mem_mixedSliceSupport p z).mp hz (hzero z)

/-- A nonzero polynomial of degree `0` (a nonzero constant) is nonzero at every point of
`{0,1}^n × Slice N (N / 2)`. -/
theorem mixedSlice_nonzero_support_card_ge_zero
    {n N : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n N) G)
    (hp : p.HasDegreeAtMost 0)
    (hnz : ∃ z : BooleanCube n × Slice N (N / 2),
      GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0) :
    Fintype.card (BooleanCube n × Slice N (N / 2)) ≤
      (mixedSliceSupport (n := n) (N := N) (r := N / 2) p).card := by
  rcases hnz with ⟨z₀, hz₀⟩
  have hsub : (Finset.univ : Finset (BooleanCube n × Slice N (N / 2))) ⊆
      mixedSliceSupport p := by
    intro z hz
    rw [mem_mixedSliceSupport]
    intro hz'
    apply hz₀
    calc
      GroupPolynomial.eval p mixedSliceCoordinate z₀ =
          GroupPolynomial.eval p mixedSliceCoordinate z :=
        (eval_mixedSlice_eq_of_hasDegreeAtMost_zero p hp z z₀).symm
      _ = 0 := hz'
  have hcard := Finset.card_le_card hsub
  simpa using hcard


/-- The underlying set of `mixedSlicePairLift`: the vertex `j` if `b` is true and `i` otherwise,
together with the image of `S` under the embedding of the residual coordinates
`[N] \ {i, j}`. -/
def mixedSlicePairLiftVal {N M s : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (b : Bool) (S : Slice M s) : Finset (Fin N) :=
  (if b then ({j} : Finset (Fin N)) else {i}) ∪
    S.1.image (fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard)

/-- The point of `Slice N r` obtained from `S` in the slice on the `M` residual coordinates
`[N] \ {i, j}` by adding `j` (if `b` is true) or `i` (if `b` is false); here `r = 1 + s`. -/
noncomputable def mixedSlicePairLift {N M s r : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (b : Bool) (S : Slice M s) : Slice N r := by
  have heinj := fixedEndpointEmbed_injective
    ({i} : Finset (Fin N)) {j} hdis hcard
  have himage :
      (S.1.image (fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard)).card = s := by
    rw [Finset.card_image_of_injective _ heinj]
    exact S.2
  have hdisj : Disjoint
      (if b then ({j} : Finset (Fin N)) else {i})
      (S.1.image (fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard)) := by
    by_cases hb : b
    · simp only [hb, ↓reduceIte]
      rw [Finset.disjoint_left]
      intro x hxj hxI
      rcases Finset.mem_image.mp hxI with ⟨k, hk, hki⟩
      apply fixedEndpointEmbed_mem_not_union
        ({i} : Finset (Fin N)) {j} hdis hcard k
      apply Finset.mem_union_right
      simpa [hki] using hxj
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.disjoint_left]
      intro x hxi hxI
      rcases Finset.mem_image.mp hxI with ⟨k, hk, hki⟩
      apply fixedEndpointEmbed_mem_not_union
        ({i} : Finset (Fin N)) {j} hdis hcard k
      apply Finset.mem_union_left
      simpa [hki] using hxi
  refine ⟨mixedSlicePairLiftVal i j hdis hcard b S, ?_⟩
  dsimp [mixedSlicePairLiftVal]
  rw [Finset.card_union_of_disjoint hdisj, himage]
  by_cases hb : b
  · simp [hb]
    omega
  · simp [hb]
    omega

lemma mixedSlicePairLift_i_mem
    {N M s r : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (S : Slice M s) :
    i ∈ (mixedSlicePairLift i j hdis hcard hsr false S).1 := by
  rw [mixedSlicePairLift]
  simp [mixedSlicePairLiftVal]

lemma mixedSlicePairLift_i_not_mem
    {N M s r : ℕ} (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (S : Slice M s) :
    i ∉ (mixedSlicePairLift i j hdis hcard hsr true S).1 := by
  rw [mixedSlicePairLift]
  simp only [mixedSlicePairLiftVal, ↓reduceIte, Finset.mem_union, Finset.mem_singleton]
  intro h
  rcases h with h | h
  · exact hij h
  · rcases Finset.mem_image.mp h with ⟨k, hk, hki⟩
    apply fixedEndpointEmbed_mem_not_union
      ({i} : Finset (Fin N)) {j} hdis hcard k
    exact Finset.mem_union_left _ (by simp [hki])

lemma mixedSlicePairLift_j_mem
    {N M s r : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (S : Slice M s) :
    j ∈ (mixedSlicePairLift i j hdis hcard hsr true S).1 := by
  rw [mixedSlicePairLift]
  simp [mixedSlicePairLiftVal]

lemma mixedSlicePairLift_j_not_mem
    {N M s r : ℕ} (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (S : Slice M s) :
    j ∉ (mixedSlicePairLift i j hdis hcard hsr false S).1 := by
  rw [mixedSlicePairLift]
  simp only [mixedSlicePairLiftVal, Bool.false_eq_true, ↓reduceIte,
    Finset.mem_union, Finset.mem_singleton]
  intro h
  rcases h with h | h
  · exact hij h.symm
  · rcases Finset.mem_image.mp h with ⟨k, hk, hki⟩
    apply fixedEndpointEmbed_mem_not_union
      ({i} : Finset (Fin N)) {j} hdis hcard k
    exact Finset.mem_union_right _ (by simp [hki])

/-- The variable map from `Fin N` to `MixedSliceVariable 1 M` sending `i` and `j` to the single
cube variable and every other coordinate to its index among the residual coordinates. -/
def mixedSliceDropMap {N M : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M) :
    Fin N → MixedSliceVariable 1 M :=
  fun k => if h : k ∈ ({i, j} : Finset (Fin N)) then Sum.inl 0 else
    Sum.inr ((fixedEndpointResidualEquivFin ({i} : Finset (Fin N)) {j}
      hdis hcard) ⟨k, by simp [fixedEndpointResidual, h]⟩)

/-- `mixedSliceDropMap` on the variables `MixedSliceVariable 0 N`, which have no cube part. -/
def mixedSlicePairSourceMap {N M : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M) :
    MixedSliceVariable 0 N → MixedSliceVariable 1 M :=
  Sum.elim (fun k => Fin.elim0 k) (mixedSliceDropMap i j hdis hcard)

lemma mixedSliceDropMap_i
    {N M : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M) :
    mixedSliceDropMap i j hdis hcard i = Sum.inl 0 := by
  simp [mixedSliceDropMap]

lemma mixedSliceDropMap_j
    {N M : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M) :
    mixedSliceDropMap i j hdis hcard j = Sum.inl 0 := by
  simp [mixedSliceDropMap]

lemma mixedSliceDropMap_residual
    {N M : ℕ} (i j k : Fin N)
    (hki : k ≠ i) (hkj : k ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M) :
    mixedSliceDropMap i j hdis hcard k =
      Sum.inr ((fixedEndpointResidualEquivFin ({i} : Finset (Fin N)) {j}
        hdis hcard) ⟨k, by simp [fixedEndpointResidual, hki, hkj]⟩) := by
  simp [mixedSliceDropMap, fixedEndpointResidual, hki, hkj]

lemma mixedSliceEmbed_image_mem_iff
    {N M s : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (S : Slice M s) (k : Fin N)
    (hk : k ∈ fixedEndpointResidual ({i} : Finset (Fin N)) {j}) :
    fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard
        ((fixedEndpointResidualEquivFin ({i} : Finset (Fin N)) {j}
          hdis hcard) ⟨k, hk⟩) ∈
      S.1.image (fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard) ↔
      (fixedEndpointResidualEquivFin ({i} : Finset (Fin N)) {j}
        hdis hcard) ⟨k, hk⟩ ∈ S.1 := by
  let e := fixedEndpointResidualEquivFin
    ({i} : Finset (Fin N)) {j} hdis hcard
  constructor
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨m, hm, hmk⟩
    have hsub : e.symm m = ⟨k, hk⟩ := by
      apply Subtype.ext
      simpa [e, fixedEndpointEmbed] using hmk
    have hm_eq : m = e ⟨k, hk⟩ := by
      simpa [e] using congrArg e hsub
    simpa [hm_eq] using hm
  · intro hmem
    apply Finset.mem_image.mpr
    refine ⟨e ⟨k, hk⟩, hmem, ?_⟩
    simp [e, fixedEndpointEmbed]

lemma mixedSlicePairLift_residual_mem_iff
    {N M s r : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (b : Bool) (S : Slice M s) (k : Fin N)
    (hki : k ≠ i) (hkj : k ≠ j) :
    k ∈ (mixedSlicePairLift i j hdis hcard hsr b S).1 ↔
      (fixedEndpointResidualEquivFin ({i} : Finset (Fin N)) {j}
        hdis hcard) ⟨k, by simp [fixedEndpointResidual, hki, hkj]⟩ ∈ S.1 := by
  let e := fixedEndpointResidualEquivFin
    ({i} : Finset (Fin N)) {j} hdis hcard
  let f := fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard
  rw [mixedSlicePairLift]
  have hkres : k ∈ fixedEndpointResidual ({i} : Finset (Fin N)) {j} := by
    simp [fixedEndpointResidual, hki, hkj]
  change
    k ∈ (if b then ({j} : Finset (Fin N)) else {i}) ∪ S.1.image f ↔
      e ⟨k, hkres⟩ ∈ S.1
  simp only [Finset.mem_union]
  have himage := mixedSliceEmbed_image_mem_iff i j hdis hcard S k hkres
  have hkeq : f (e ⟨k, hkres⟩) = k := by
    apply Fin.ext
    simp [f, e, fixedEndpointEmbed]
  have himage' : k ∈ S.1.image f ↔ e ⟨k, hkres⟩ ∈ S.1 := by
    have htmp :
        f (e ⟨k, hkres⟩) ∈ S.1.image f ↔ e ⟨k, hkres⟩ ∈ S.1 := by
      simpa [f, e] using himage
    simpa only [hkeq] using htmp
  by_cases hb : b
  · simp only [hb, ↓reduceIte]
    rw [himage']
    constructor
    · intro h
      exact h.resolve_left (by
        intro hkj'
        exact hkj (Finset.mem_singleton.mp hkj'))
    · intro h
      exact Or.inr h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [himage']
    constructor
    · intro h
      exact h.resolve_left (by
        intro hki'
        exact hki (Finset.mem_singleton.mp hki'))
    · intro h
      exact Or.inr h

lemma mixedSliceExtensionLast
    {M s : ℕ} (b : Bool) (z : BooleanCube 0 × Slice M s) :
    mixedSliceCoordinate (mixedSliceExtension b z) (Sum.inl 0) = b := by
  cases b
  · change Fin.lastCases false (fun i => z.1 i) 0 = false
    have h : (0 : Fin 1) = Fin.last 0 := by
      apply Fin.ext
      rfl
    rw [h, Fin.lastCases_last]
  · change Fin.lastCases true (fun i => z.1 i) 0 = true
    have h : (0 : Fin 1) = Fin.last 0 := by
      apply Fin.ext
      rfl
    rw [h, Fin.lastCases_last]

lemma mixedSliceAffineSource_i
    {N M s : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (b : Bool) (z : BooleanCube 0 × Slice M s) :
    affinePairSubstituteCoordinate mixedSliceCoordinate
        (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i)
        (mixedSliceExtension b z) (Sum.inr i) =
      !b := by
  unfold affinePairSubstituteCoordinate
  rw [ite_eq_left rfl]
  have hmap :
      mixedSlicePairSourceMap i j hdis hcard
          (Sum.inr i : MixedSliceVariable 0 N) = Sum.inl 0 := by
    simp [mixedSlicePairSourceMap, mixedSliceDropMap]
  rw [hmap, mixedSliceExtensionLast]

lemma mixedSliceAffineSource_j
    {N M s : ℕ} (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (b : Bool) (z : BooleanCube 0 × Slice M s) :
    affinePairSubstituteCoordinate mixedSliceCoordinate
        (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i)
        (mixedSliceExtension b z) (Sum.inr j) =
      b := by
  unfold affinePairSubstituteCoordinate
  rw [ite_eq_right (by exact fun h => hij (Sum.inr.inj h).symm)]
  have hmap :
      mixedSlicePairSourceMap i j hdis hcard
          (Sum.inr j : MixedSliceVariable 0 N) = Sum.inl 0 := by
    simp [mixedSlicePairSourceMap, mixedSliceDropMap]
  rw [hmap, mixedSliceExtensionLast]

lemma mixedSliceAffineCoordinate_j
    {N M s r : ℕ} (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (b : Bool) (z : BooleanCube 0 × Slice M s) :
    affinePairSubstituteCoordinate mixedSliceCoordinate
        (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i)
        (mixedSliceExtension b z) (Sum.inr j) =
      mixedSliceCoordinate
        (z.1, mixedSlicePairLift i j hdis hcard hsr b z.2) (Sum.inr j) := by
  cases b
  · rw [mixedSliceAffineSource_j i j hij hdis hcard false z]
    simp only [mixedSliceCoordinate]
    simp [mixedSlicePairLift_j_not_mem i j hij hdis hcard hsr z.2]
  · rw [mixedSliceAffineSource_j i j hij hdis hcard true z]
    simp only [mixedSliceCoordinate]
    simp [mixedSlicePairLift_j_mem i j hdis hcard hsr z.2]

lemma mixedSliceAffineCoordinate_i
    {N M s r : ℕ} (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (b : Bool) (z : BooleanCube 0 × Slice M s) :
    affinePairSubstituteCoordinate mixedSliceCoordinate
        (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i)
        (mixedSliceExtension b z) (Sum.inr i) =
      mixedSliceCoordinate
        (z.1, mixedSlicePairLift i j hdis hcard hsr b z.2) (Sum.inr i) := by
  cases b
  · rw [mixedSliceAffineSource_i i j hdis hcard false z]
    simp only [mixedSliceCoordinate]
    simp [mixedSlicePairLift_i_mem i j hdis hcard hsr z.2]
  · rw [mixedSliceAffineSource_i i j hdis hcard true z]
    simp only [mixedSliceCoordinate]
    simp [mixedSlicePairLift_i_not_mem i j hij hdis hcard hsr z.2]

lemma mixedSliceAffineCoordinate_residual
    {N M s r : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (b : Bool) (z : BooleanCube 0 × Slice M s)
    (k : Fin N) (hki : k ≠ i) (hkj : k ≠ j) :
    affinePairSubstituteCoordinate mixedSliceCoordinate
        (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i)
        (mixedSliceExtension b z) (Sum.inr k) =
      mixedSliceCoordinate
        (z.1, mixedSlicePairLift i j hdis hcard hsr b z.2) (Sum.inr k) := by
  unfold affinePairSubstituteCoordinate
  rw [ite_eq_right (by exact fun h => hki (Sum.inr.inj h))]
  let hkres : k ∈ fixedEndpointResidual ({i} : Finset (Fin N)) {j} := by
    simp [fixedEndpointResidual, hki, hkj]
  have hmap := mixedSliceDropMap_residual i j k hki hkj hdis hcard
  change mixedSliceCoordinate (mixedSliceExtension b z)
      (mixedSliceDropMap i j hdis hcard k) =
    mixedSliceCoordinate
      (z.1, mixedSlicePairLift i j hdis hcard hsr b z.2) (Sum.inr k)
  rw [hmap]
  change
    (if (fixedEndpointResidualEquivFin ({i} : Finset (Fin N)) {j}
        hdis hcard) ⟨k, hkres⟩ ∈ z.2.1 then true else false) =
      (if k ∈ (mixedSlicePairLift i j hdis hcard hsr b z.2).1 then true else false)
  have hmem := mixedSlicePairLift_residual_mem_iff
    i j hdis hcard hsr b z.2 k hki hkj
  by_cases hk :
      (fixedEndpointResidualEquivFin ({i} : Finset (Fin N)) {j}
        hdis hcard) ⟨k, hkres⟩ ∈ z.2.1
  · rw [ite_eq_left hk, ite_eq_left (hmem.mpr hk)]
  · rw [ite_eq_right hk, ite_eq_right (fun h => hk (hmem.mp h))]

lemma mixedSlicePairLift_false_of_fiber
    {N M s r : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (S : Slice N r)
    (ha : i ∈ S.1) (hb : j ∉ S.1) :
    ∃ R : Slice M s,
      mixedSlicePairLift i j hdis hcard hsr false R = S := by
  have hpr : ({i} : Finset (Fin N)).card + s = r := by
    simpa using hsr
  have hpred : fixedEndpointFiberPredicate ({i} : Finset (Fin N)) {j} S := by
    rw [fixedEndpointFiberPredicate]
    constructor
    · intro k hk
      have hki : k = i := Finset.mem_singleton.mp hk
      simpa [hki] using ha
    · rw [← Finset.disjoint_iff_inter_eq_empty]
      rw [Finset.disjoint_left]
      intro k hkS hkj
      apply hb
      simpa [Finset.mem_singleton.mp hkj] using hkS
  let R : Slice M s :=
    (fixedEndpointSliceEquiv ({i} : Finset (Fin N)) {j} hdis hcard hpr).symm
      ⟨S, hpred⟩
  refine ⟨R, ?_⟩
  have heq :=
    (fixedEndpointSliceEquiv ({i} : Finset (Fin N)) {j} hdis hcard hpr).apply_symm_apply
      ⟨S, hpred⟩
  have hv := congrArg Subtype.val heq
  change fixedEndpointSliceMap ({i} : Finset (Fin N)) {j} hdis hcard hpr R = S
  exact hv

lemma mixedSlicePairLift_true_eq_swap_false
    {N M s r : ℕ} (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (R : Slice M s) :
    Slice.swap (mixedSlicePairLift i j hdis hcard hsr false R)
        i (mixedSlicePairLift_i_mem i j hdis hcard hsr R)
        j (mixedSlicePairLift_j_not_mem i j hij hdis hcard hsr R) =
      mixedSlicePairLift i j hdis hcard hsr true R := by
  have hnoti : i ∉ R.1.image
      (fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard) := by
    intro hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, hki⟩
    apply fixedEndpointEmbed_mem_not_union
      ({i} : Finset (Fin N)) {j} hdis hcard k
    apply Finset.mem_union_left
    simp [hki]
  apply Subtype.ext
  rw [Slice.swap_val]
  rw [mixedSlicePairLift, mixedSlicePairLift]
  dsimp [mixedSlicePairLiftVal]
  ext k
  by_cases hki : k = i
  · subst k
    simp [hij, hnoti]
  · by_cases hkR : k ∈ (R.1.image
    (fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard))
    · simp [hki, hkR]
    · simp [hki, hkR]

lemma mixedSlicePairSourceMap_i_eq_j
    {N M : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M) :
    mixedSlicePairSourceMap i j hdis hcard (Sum.inr i) =
      mixedSlicePairSourceMap i j hdis hcard (Sum.inr j) := by
  have hi := mixedSliceDropMap_i i j hdis hcard
  have hj := mixedSliceDropMap_j i j hdis hcard
  change mixedSliceDropMap i j hdis hcard i = mixedSliceDropMap i j hdis hcard j
  exact hi.trans hj.symm

lemma mixedSliceAffineCoordinate_all
    {N M s r : ℕ} (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (b : Bool) (z : BooleanCube 0 × Slice M s) :
    ∀ k : MixedSliceVariable 0 N,
      affinePairSubstituteCoordinate mixedSliceCoordinate
          (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i)
          (mixedSliceExtension b z) k =
        mixedSliceCoordinate
          (z.1, mixedSlicePairLift i j hdis hcard hsr b z.2) k := by
  intro k
  cases k with
  | inl k => exact Fin.elim0 k
  | inr k =>
      by_cases hki : k = i
      · subst k
        exact mixedSliceAffineCoordinate_i i j hij hdis hcard hsr b z
      · by_cases hkj : k = j
        · subst k
          exact mixedSliceAffineCoordinate_j i j hij hdis hcard hsr b z
        · exact mixedSliceAffineCoordinate_residual
            i j hdis hcard hsr b z k hki hkj

lemma mixedSliceEvalAffinePair
    {N M s r : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r)
    (p : GroupPolynomial (MixedSliceVariable 0 N) G)
    (b : Bool) (z : BooleanCube 0 × Slice M s) :
    GroupPolynomial.eval
        (affinePairSubstitutePolynomial
          (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p)
        mixedSliceCoordinate (mixedSliceExtension b z) =
      GroupPolynomial.eval p mixedSliceCoordinate
        (z.1, mixedSlicePairLift i j hdis hcard hsr b z.2) := by
  have hsource :
      mixedSlicePairSourceMap i j hdis hcard (Sum.inr i) =
        mixedSlicePairSourceMap i j hdis hcard (Sum.inr j) :=
    mixedSlicePairSourceMap_i_eq_j i j hdis hcard
  calc
    GroupPolynomial.eval
        (affinePairSubstitutePolynomial
          (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p)
        mixedSliceCoordinate (mixedSliceExtension b z) =
      GroupPolynomial.eval p
        (affinePairSubstituteCoordinate mixedSliceCoordinate
          (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i))
        (mixedSliceExtension b z) := by
          exact eval_affinePairSubstitutePolynomial mixedSliceCoordinate
            (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j)
            (by exact fun h => hij (Sum.inr.inj h)) hsource p
            (mixedSliceExtension b z)
    _ = GroupPolynomial.eval p mixedSliceCoordinate
        (z.1, mixedSlicePairLift i j hdis hcard hsr b z.2) := by
      apply eval_groupPolynomial_congr
      intro k
      exact mixedSliceAffineCoordinate_all i j hij hdis hcard hsr b z k

lemma mixedSliceEvalDifference
    {N M s r : ℕ} {G : Type*} [AddCommGroup G]
    (hM : 0 < M) (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r)
    (p : GroupPolynomial (MixedSliceVariable 0 N) G)
    (z : BooleanCube 0 × Slice M s) :
    GroupPolynomial.eval
        (mixedSliceDifferencePolynomial hM
          (affinePairSubstitutePolynomial
            (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p))
        mixedSliceCoordinate z =
      GroupPolynomial.eval p mixedSliceCoordinate
          (z.1, mixedSlicePairLift i j hdis hcard hsr true z.2) -
        GroupPolynomial.eval p mixedSliceCoordinate
          (z.1, mixedSlicePairLift i j hdis hcard hsr false z.2) := by
  rw [eval_mixedSliceDifferencePolynomial]
  rw [mixedSliceEvalAffinePair i j hij hdis hcard hsr p true z]
  rw [mixedSliceEvalAffinePair i j hij hdis hcard hsr p false z]

lemma mixedSliceHasDegreeAtMostDifference
    {N M d : ℕ} {G : Type*} [AddCommGroup G]
    (hM : 0 < M) (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (p : GroupPolynomial (MixedSliceVariable 0 N) G)
    (hd : p.HasDegreeAtMost d) :
    (mixedSliceDifferencePolynomial hM
      (affinePairSubstitutePolynomial
        (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p)).HasDegreeAtMost
      (d - 1) := by
  apply hasDegreeAtMost_mixedSliceDifferencePolynomial hM
  exact hasDegreeAtMost_affinePairSubstitutePolynomial
    (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p d hd

lemma mixedSliceEvalDifference_ne_zero_of_lifts_ne
    {N M s r : ℕ} {G : Type*} [AddCommGroup G]
    (hM : 0 < M) (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r)
    (p : GroupPolynomial (MixedSliceVariable 0 N) G)
    (z : BooleanCube 0 × Slice M s)
    (hneq : GroupPolynomial.eval p mixedSliceCoordinate
        (z.1, mixedSlicePairLift i j hdis hcard hsr false z.2) ≠
      GroupPolynomial.eval p mixedSliceCoordinate
        (z.1, mixedSlicePairLift i j hdis hcard hsr true z.2)) :
    GroupPolynomial.eval
        (mixedSliceDifferencePolynomial hM
          (affinePairSubstitutePolynomial
            (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p))
        mixedSliceCoordinate z ≠ 0 := by
  rw [mixedSliceEvalDifference hM i j hij hdis hcard hsr p z]
  exact sub_ne_zero.mpr hneq.symm

lemma mixedSlicePairLift_injective
    {N M s r : ℕ} (i j : Fin N)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (b : Bool) :
    Function.Injective (mixedSlicePairLift i j hdis hcard hsr b) := by
  intro S T hST
  let e := fixedEndpointEmbed ({i} : Finset (Fin N)) {j} hdis hcard
  let pset : Finset (Fin N) := if b then {j} else {i}
  have hST' : pset ∪ S.1.image e = pset ∪ T.1.image e := by
    have hval := congrArg Subtype.val hST
    change mixedSlicePairLiftVal i j hdis hcard b S =
      mixedSlicePairLiftVal i j hdis hcard b T at hval
    simpa [mixedSlicePairLiftVal, pset, e] using hval
  have hSdisjoint : Disjoint pset (S.1.image e) := by
    dsimp [pset]
    by_cases hb : b
    · simp only [hb, ↓reduceIte]
      rw [Finset.disjoint_left]
      intro x hxj hxI
      rcases Finset.mem_image.mp hxI with ⟨k, hk, hki⟩
      apply fixedEndpointEmbed_mem_not_union
        ({i} : Finset (Fin N)) {j} hdis hcard k
      apply Finset.mem_union_right
      simpa [e, hki] using hxj
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.disjoint_left]
      intro x hxi hxI
      rcases Finset.mem_image.mp hxI with ⟨k, hk, hki⟩
      apply fixedEndpointEmbed_mem_not_union
        ({i} : Finset (Fin N)) {j} hdis hcard k
      apply Finset.mem_union_left
      simpa [e, hki] using hxi
  have hTdisjoint : Disjoint pset (T.1.image e) := by
    dsimp [pset]
    by_cases hb : b
    · simp only [hb, ↓reduceIte]
      rw [Finset.disjoint_left]
      intro x hxj hxI
      rcases Finset.mem_image.mp hxI with ⟨k, hk, hki⟩
      apply fixedEndpointEmbed_mem_not_union
        ({i} : Finset (Fin N)) {j} hdis hcard k
      apply Finset.mem_union_right
      simpa [e, hki] using hxj
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.disjoint_left]
      intro x hxi hxI
      rcases Finset.mem_image.mp hxI with ⟨k, hk, hki⟩
      apply fixedEndpointEmbed_mem_not_union
        ({i} : Finset (Fin N)) {j} hdis hcard k
      apply Finset.mem_union_left
      simpa [e, hki] using hxi
  have hSdiff : (pset ∪ S.1.image e) \ pset = S.1.image e := by
    ext x
    by_cases hx : x ∈ pset
    · simp [hx, Finset.disjoint_left.mp hSdisjoint hx]
    · simp [hx]
  have hTdiff : (pset ∪ T.1.image e) \ pset = T.1.image e := by
    ext x
    by_cases hx : x ∈ pset
    · simp [hx, Finset.disjoint_left.mp hTdisjoint hx]
    · simp [hx]
  have hST'' := congrArg (fun U : Finset (Fin N) => U \ pset) hST'
  rw [hSdiff, hTdiff] at hST''
  apply Subtype.ext
  exact Finset.image_injective
    (fixedEndpointEmbed_injective ({i} : Finset (Fin N)) {j} hdis hcard) hST''

lemma mixedSlicePairLift_images_disjoint
    {N M s r : ℕ} (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r) (A B : Finset (BooleanCube 0 × Slice M s)) :
    Disjoint
      (A.image (fun z => (z.1,
        mixedSlicePairLift i j hdis hcard hsr true z.2)))
      (B.image (fun z => (z.1,
        mixedSlicePairLift i j hdis hcard hsr false z.2))) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rcases Finset.mem_image.mp hxA with ⟨S, hS, hSx⟩
  rcases Finset.mem_image.mp hxB with ⟨T, hT, hTx⟩
  have hEq : mixedSlicePairLift i j hdis hcard hsr true S.2 =
      mixedSlicePairLift i j hdis hcard hsr false T.2 :=
    congrArg Prod.snd (hSx.trans hTx.symm)
  have hj : j ∈ (mixedSlicePairLift i j hdis hcard hsr true S.2).1 :=
    mixedSlicePairLift_j_mem i j hdis hcard hsr S.2
  have hj' : j ∈ (mixedSlicePairLift i j hdis hcard hsr false T.2).1 := by
    rw [← hEq]
    exact hj
  exact (mixedSlicePairLift_j_not_mem i j hij hdis hcard hsr T.2) hj'

lemma mixedSliceDifferenceSupport_card_le
    {N M s r : ℕ} {G : Type*} [AddCommGroup G]
    (hM : 0 < M) (i j : Fin N) (hij : i ≠ j)
    (hdis : Disjoint ({i} : Finset (Fin N)) {j})
    (hcard : (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M)
    (hsr : 1 + s = r)
    (p : GroupPolynomial (MixedSliceVariable 0 N) G) :
    (mixedSliceSupport (n := 0) (N := M) (r := s)
      (mixedSliceDifferencePolynomial hM
        (affinePairSubstitutePolynomial
          (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p))).card ≤
      (mixedSliceSupport (n := 0) (N := N) (r := r) p).card := by
  let q := mixedSliceDifferencePolynomial hM
    (affinePairSubstitutePolynomial
      (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p)
  let V := mixedSliceSupport (n := 0) (N := N) (r := r) p
  let T := mixedSliceSupport (n := 0) (N := M) (r := s) q
  let eFalse : (BooleanCube 0 × Slice M s) →
      BooleanCube 0 × Slice N r :=
    fun z => (z.1, mixedSlicePairLift i j hdis hcard hsr false z.2)
  let eTrue : (BooleanCube 0 × Slice M s) →
      BooleanCube 0 × Slice N r :=
    fun z => (z.1, mixedSlicePairLift i j hdis hcard hsr true z.2)
  let TFalse := T.filter (fun z => eFalse z ∈ V)
  let TTrue := T.filter (fun z => eFalse z ∉ V)
  have hFalseInjective : Function.Injective eFalse := by
    intro z z' hzz'
    have hcube : z.1 = z'.1 :=
      congrArg (fun w : BooleanCube 0 × Slice N r => w.1) hzz'
    have hslice : mixedSlicePairLift i j hdis hcard hsr false z.2 =
        mixedSlicePairLift i j hdis hcard hsr false z'.2 := congrArg Prod.snd hzz'
    exact Prod.ext hcube
      (mixedSlicePairLift_injective i j hdis hcard hsr false hslice)
  have hTrueInjective : Function.Injective eTrue := by
    intro z z' hzz'
    have hcube : z.1 = z'.1 :=
      congrArg (fun w : BooleanCube 0 × Slice N r => w.1) hzz'
    have hslice : mixedSlicePairLift i j hdis hcard hsr true z.2 =
        mixedSlicePairLift i j hdis hcard hsr true z'.2 := congrArg Prod.snd hzz'
    exact Prod.ext hcube
      (mixedSlicePairLift_injective i j hdis hcard hsr true hslice)
  have hFalseSubset : TFalse.image eFalse ⊆ V := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact (Finset.mem_filter.mp hy).2
  have hTrueSubset : TTrue.image eTrue ⊆ V := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hyT : y ∈ T := (Finset.mem_filter.mp hy).1
    have hyNotFalse : eFalse y ∉ V := (Finset.mem_filter.mp hy).2
    have hq : GroupPolynomial.eval q mixedSliceCoordinate y ≠ 0 := by
      exact (mem_mixedSliceSupport q y).mp hyT
    have hq' : GroupPolynomial.eval
        (mixedSliceDifferencePolynomial hM
          (affinePairSubstitutePolynomial
            (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p))
        mixedSliceCoordinate y ≠ 0 := by
      simpa [q] using hq
    have hdiff : GroupPolynomial.eval p mixedSliceCoordinate
          (y.1, mixedSlicePairLift i j hdis hcard hsr true y.2) ≠
        GroupPolynomial.eval p mixedSliceCoordinate
          (y.1, mixedSlicePairLift i j hdis hcard hsr false y.2) := by
      intro heq
      apply hq'
      rw [mixedSliceEvalDifference hM i j hij hdis hcard hsr p y]
      rw [heq]
      simp
    have hfalse : GroupPolynomial.eval p mixedSliceCoordinate (eFalse y) = 0 := by
      by_contra hne
      apply hyNotFalse
      exact (mem_mixedSliceSupport p (eFalse y)).mpr hne
    have htrue : GroupPolynomial.eval p mixedSliceCoordinate (eTrue y) ≠ 0 := by
      intro hzero
      apply hdiff
      exact hzero.trans hfalse.symm
    exact (mem_mixedSliceSupport p (eTrue y)).mpr htrue
  have hdisjoint : Disjoint (TFalse.image eFalse) (TTrue.image eTrue) := by
    exact (mixedSlicePairLift_images_disjoint i j hij hdis hcard hsr TTrue TFalse).symm
  have hcardUnion : TFalse.card + TTrue.card ≤ V.card := by
    have hsubset : TFalse.image eFalse ∪ TTrue.image eTrue ⊆ V :=
      Finset.union_subset hFalseSubset hTrueSubset
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_union_of_disjoint hdisjoint,
      Finset.card_image_of_injective _ hFalseInjective,
      Finset.card_image_of_injective _ hTrueInjective] at hcard
    exact hcard
  have hpartition : TFalse.card + TTrue.card = T.card := by
    dsimp [TFalse, TTrue]
    exact Finset.card_filter_add_card_filter_not (s := T)
      (p := fun z => eFalse z ∈ V)
  have hT : T.card ≤ V.card := by
    rw [← hpartition]
    exact hcardUnion
  simpa [q, T, V] using hT

lemma mixedSlice_middle_slice_card_le_four
    {N : ℕ} (hN : 3 ≤ N) :
    Fintype.card (Slice N (N / 2)) ≤
      4 * Fintype.card (Slice (N - 2) ((N - 2) / 2)) := by
  by_cases hN3 : N = 3
  · subst N
    norm_num [slice_card_eq_choose]
  · have hN4 : 4 ≤ N := by omega
    rw [slice_card_eq_choose, slice_card_eq_choose]
    let k := N / 2
    have hk : 2 ≤ k := by
      dsimp [k]
      omega
    have hcenter : (N - 2) / 2 = k - 1 := by
      dsimp [k]
      omega
    have hN1 : N - 2 + 1 = N - 1 := by omega
    have hN2 : N - 1 + 1 = N := by omega
    have hk1 : k - 2 + 1 = k - 1 := by omega
    have hk2 : k - 1 + 1 = k := by omega
    have hA :
        Nat.choose (N - 1) (k - 1) =
          Nat.choose (N - 2) (k - 2) + Nat.choose (N - 2) (k - 1) := by
      simpa [Nat.succ_eq_add_one, hN1, hk1] using
        Nat.choose_succ_succ (N - 2) (k - 2)
    have hB :
        Nat.choose (N - 1) k =
          Nat.choose (N - 2) (k - 1) + Nat.choose (N - 2) k := by
      simpa [Nat.succ_eq_add_one, hN1, hk2] using
        Nat.choose_succ_succ (N - 2) (k - 1)
    have hC :
        Nat.choose N k = Nat.choose (N - 1) (k - 1) + Nat.choose (N - 1) k := by
      simpa [Nat.succ_eq_add_one, hN2, hk2] using
        Nat.choose_succ_succ (N - 1) (k - 1)
    rw [hC, hA, hB]
    have hlow : Nat.choose (N - 2) (k - 2) ≤
        Nat.choose (N - 2) ((N - 2) / 2) :=
      Nat.choose_le_middle (k - 2) (N - 2)
    have hhigh : Nat.choose (N - 2) k ≤
        Nat.choose (N - 2) ((N - 2) / 2) :=
      Nat.choose_le_middle k (N - 2)
    rw [hcenter] at hlow hhigh ⊢
    omega

/-- The weak distance bound on the balanced slice: for `2 d ≤ N`, a nonzero polynomial of degree
at most `d` on `Slice N (N / 2)` is nonzero on at least a `2^(-2d)` fraction of the slice. -/
theorem mixedSlice_base_support_card_le
    {N d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 2 * d ≤ N)
    (p : GroupPolynomial (MixedSliceVariable 0 N) G)

    (hp : p.HasDegreeAtMost d)
    (hnz : ∃ z : BooleanCube 0 × Slice N (N / 2),
      GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0) :
    Fintype.card (Slice N (N / 2)) ≤
      2 ^ (2 * d) * (mixedSliceSupport (n := 0) (r := N / 2) p).card := by
  classical
  let x0 : BooleanCube 0 := fun i => Fin.elim0 i
  induction d using Nat.strong_induction_on generalizing N with
  | ind d ih =>
      by_cases hd0 : d = 0
      · subst d
        have hzero := mixedSlice_nonzero_support_card_ge_zero p hp hnz
        simpa [Fintype.card_prod] using hzero
      · have hdpos : 1 ≤ d := by omega
        by_cases hN2 : N = 2
        · subst N
          have hd1 : d = 1 := by omega
          subst d
          rcases hnz with ⟨z, hz⟩
          have hsupport : 0 <
              (mixedSliceSupport (n := 0) (r := 1) p).card := by
            apply Finset.card_pos.mpr
            exact ⟨z, (mem_mixedSliceSupport p z).mpr hz⟩
          have hsupport' : 1 ≤
              (mixedSliceSupport (n := 0) (r := 1) p).card := by omega
          norm_num [slice_card_eq_choose] at ⊢
          calc
            2 ≤ 4 := by norm_num
            _ = 4 * 1 := by norm_num
            _ ≤ 4 * (mixedSliceSupport (n := 0) (r := 1) p).card :=
              Nat.mul_le_mul_left 4 hsupport'
        · have hN3 : 3 ≤ N := by omega
          let f : Slice N (N / 2) → G := fun S =>
            GroupPolynomial.eval p mixedSliceCoordinate (x0, S)
          by_cases hvar : ∃ S T, f S ≠ f T
          · rcases exists_slice_adjacent_ne f hvar with
              ⟨S, i, j, hi, hj, hchange⟩
            have hij : i ≠ j := by
              intro h
              apply hj
              simpa [h] using hi
            have hdis : Disjoint ({i} : Finset (Fin N)) {j} := by
              rw [Finset.disjoint_left]
              intro x hxi hxj
              exact hij ((Finset.mem_singleton.mp hxi).symm.trans
                (Finset.mem_singleton.mp hxj))
            let M := N - 2
            have hM : 0 < M := by
              dsimp [M]
              omega
            have hcard :
                (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M := by
              calc
                (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card =
                    N - ({i} : Finset (Fin N)).card - ({j} : Finset (Fin N)).card :=
                  fixedEndpointResidual_card _ _ hdis
                _ = M := by
                  simp only [Finset.card_singleton]
                  dsimp [M]
                  omega
            have hsr : 1 + M / 2 = N / 2 := by
              dsimp [M]
              omega
            rcases mixedSlicePairLift_false_of_fiber i j hdis hcard hsr S hi hj with
              ⟨R, hR⟩
            have htrue :
                mixedSlicePairLift i j hdis hcard hsr true R =
                  Slice.swap S i hi j hj := by
              have hswap := mixedSlicePairLift_true_eq_swap_false
                i j hij hdis hcard hsr R
              simpa [hR] using hswap.symm
            have hneq :
                GroupPolynomial.eval p mixedSliceCoordinate
                    (x0, mixedSlicePairLift i j hdis hcard hsr false R) ≠
                  GroupPolynomial.eval p mixedSliceCoordinate
                    (x0, mixedSlicePairLift i j hdis hcard hsr true R) := by
              simpa [f, hR, htrue] using hchange
            let q := mixedSliceDifferencePolynomial hM
              (affinePairSubstitutePolynomial
                (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p)
            have hq : ∃ z : BooleanCube 0 × Slice M (M / 2),
                GroupPolynomial.eval q mixedSliceCoordinate z ≠ 0 := by
              refine ⟨(x0, R), ?_⟩
              have hq' := mixedSliceEvalDifference_ne_zero_of_lifts_ne
                hM i j hij hdis hcard hsr p (x0, R) hneq
              simpa [q] using hq'
            have hqdeg : q.HasDegreeAtMost (d - 1) := by
              dsimp [q]
              exact mixedSliceHasDegreeAtMostDifference hM i j hdis hcard p hp
            have hqbound :
                Fintype.card (Slice M (M / 2)) ≤
                  2 ^ (2 * (d - 1)) *
                    (mixedSliceSupport (n := 0) (N := M) (r := M / 2) q).card := by
              exact ih (d - 1) (by omega) (by omega) q hqdeg hq
            have hqcard := mixedSliceDifferenceSupport_card_le
              hM i j hij hdis hcard hsr p
            have hcardfour :
                Fintype.card (Slice N (N / 2)) ≤
                  4 * Fintype.card (Slice M (M / 2)) := by
              dsimp [M]
              exact mixedSlice_middle_slice_card_le_four (by omega)
            calc
              Fintype.card (Slice N (N / 2)) ≤
                  4 * Fintype.card (Slice M (M / 2)) := hcardfour
              _ ≤ 4 * (2 ^ (2 * (d - 1)) *
                    (mixedSliceSupport (n := 0) (N := M) (r := M / 2) q).card) :=
                Nat.mul_le_mul_left _ hqbound
              _ ≤ 4 * (2 ^ (2 * (d - 1)) *
                    (mixedSliceSupport (n := 0) (N := N) (r := N / 2) p).card) := by
                have hqcard' :
                    (mixedSliceSupport (n := 0) (N := M) (r := M / 2) q).card ≤
                      (mixedSliceSupport (n := 0) (N := N) (r := N / 2) p).card := by
                  simpa [q] using hqcard
                exact Nat.mul_le_mul_left 4
                  (Nat.mul_le_mul_left _ hqcard')
              _ = 2 ^ (2 * d) *
                    (mixedSliceSupport (n := 0) (N := N) (r := N / 2) p).card := by
                rw [show 2 * d = 2 * (d - 1) + 2 by omega, pow_add]
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          · have hconst : ∀ S T : Slice N (N / 2), f S = f T := by
              intro S T
              by_contra hne
              exact hvar ⟨S, T, hne⟩
            have hsub :
                (Finset.univ : Finset (BooleanCube 0 × Slice N (N / 2))) ⊆
                  mixedSliceSupport p := by
              intro z hz
              rw [mem_mixedSliceSupport]
              rcases z with ⟨x, S⟩
              have hnonzero : GroupPolynomial.eval p mixedSliceCoordinate (x0, S) ≠ 0 := by
                intro hzS
                rcases hnz with ⟨z0, hz0⟩
                rcases z0 with ⟨x', S'⟩
                have hxeq' : x' = x0 := Subsingleton.elim _ _
                apply hz0
                rw [hxeq']
                calc
                  GroupPolynomial.eval p mixedSliceCoordinate (x0, S') = f S' := rfl
                  _ = f S := hconst S' S
                  _ = GroupPolynomial.eval p mixedSliceCoordinate (x0, S) := rfl
                  _ = 0 := hzS
              have hxeq : x = x0 := Subsingleton.elim _ _
              rw [hxeq]
              exact hnonzero
            have hcard := Finset.card_le_card hsub
            have hcard' : Fintype.card (Slice N (N / 2)) ≤
                (mixedSliceSupport (n := 0) (r := N / 2) p).card := by
              simpa [Fintype.card_prod] using hcard
            exact hcard'.trans
              (Nat.le_mul_of_pos_left _ (by positivity))


/-- The per-matching step of the matching-sampler argument of [ABSS25]: for a perfect matching
`M` and a polynomial `p` of degree at most `d` on the balanced slice, the probability `ρ` that the
restriction of `p` along `M` is nonzero at a uniform cube point satisfies `2^(-d) ρ ≤ ρ²`. The
restriction has degree at most `d` on the cube, so it is either zero or nonzero on at least a
`2^(-d)` fraction of the cube. -/
theorem mixedSlice_matchingRestriction_square_ge
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n)
    (p : GroupPolynomial (SourceVariable 0 n) G)
    (hp : p.HasDegreeAtMost d) :
    (1 / (2 : ℝ) ^ d) *
        matchingRestrictionDisagreement M
          (fun _ _ => (0 : G)) p ≤
      (matchingRestrictionDisagreement M
        (fun _ _ => (0 : G)) p) ^ 2 := by
  classical
  let E : BooleanCube 0 × BooleanCube n → Prop := fun y =>
    GroupPolynomial.eval
        (matchingMixedSubstitutePolynomial M p) matchingCoordinate y ≠ 0
  let δ : ℝ := matchingRestrictionDisagreement M (fun _ _ => (0 : G)) p
  have hδ : δ = Probability.eventProb E := by
    simp [δ, matchingRestrictionDisagreement, E, ne_comm]
  by_cases hzero : δ = 0
  · simp [δ, hzero]
  · have hδnonneg : 0 ≤ δ := by rw [hδ]; exact Probability.eventProb_nonneg E
    have hδpos : 0 < δ := lt_of_le_of_ne hδnonneg (Ne.symm hzero)
    have hcardR : 0 <
        ((@Finset.filter (BooleanCube 0 × BooleanCube n) E
          (Classical.decPred E) Finset.univ).card : ℝ) := by
      rw [hδ] at hδpos
      rw [Probability.eventProb_eq_filter_card_div] at hδpos
      rcases (div_pos_iff.mp hδpos) with hpos | hneg
      · exact hpos.1
      · have hnonneg : 0 ≤
            ((@Finset.filter (BooleanCube 0 × BooleanCube n) E
              (Classical.decPred E) Finset.univ).card : ℝ) := by positivity
        linarith
    have hcard : 0 <
        (@Finset.filter (BooleanCube 0 × BooleanCube n) E
          (Classical.decPred E) Finset.univ).card := by
      exact_mod_cast hcardR
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
    have hyE : E y := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hy
    have hq : ∃ b : BooleanCube (0 + n),
        GroupPolynomial.eval (flattenGroupPolynomial
          (matchingMixedSubstitutePolynomial M p))
          (fun b k => b k) b ≠ 0 := by
      refine ⟨flattenBooleanCube y.1 y.2, ?_⟩
      rw [eval_flattenGroupPolynomial]
      simpa [E] using hyE
    have hqdeg : (flattenGroupPolynomial
        (matchingMixedSubstitutePolynomial M p)).HasDegreeAtMost d :=
      hasDegreeAtMost_groupPolynomialMap
        (finSumFinEquiv (m := 0) (n := n))
        (matchingMixedSubstitutePolynomial M p) d
        (hasDegreeAtMost_matchingMixedSubstitutePolynomial M p hp)
    have hsupport : (2 : ℕ) ^ (n - d) ≤
        (cubeSupport (flattenGroupPolynomial
          (matchingMixedSubstitutePolynomial M p))).card := by
      by_cases hd : d = 0
      · subst d
        simpa using cube_nonzero_support_card_ge_zero
          (flattenGroupPolynomial (matchingMixedSubstitutePolynomial M p))
          hqdeg hq
      · have hdpos : 1 ≤ d := by omega
        simpa using cube_nonzero_support_card_ge hdpos
          (flattenGroupPolynomial (matchingMixedSubstitutePolynomial M p))
          hqdeg hq
    let e : BooleanCube 0 × BooleanCube n ≃ BooleanCube (0 + n) :=
      { toFun := fun y => flattenBooleanCube y.1 y.2
        invFun := unflattenBooleanCube
        left_inv := by
          intro y
          apply Prod.ext
          · funext i
            simp [unflattenBooleanCube, flattenBooleanCube]
          · funext j
            change (flattenBooleanCube y.1 y.2)
              (finSumFinEquiv (Sum.inr j)) = y.2 j
            rw [finSumFinEquiv_apply_right]
            rw [flattenBooleanCube]
            rw [finSumFinEquiv_symm_apply_natAdd]
            rfl
        right_inv := flatten_unflattenBooleanCube }
    have hδcube : δ =
        ((cubeSupport (flattenGroupPolynomial
          (matchingMixedSubstitutePolynomial M p))).card : ℝ) /
          Fintype.card (BooleanCube (0 + n)) := by
      rw [hδ]
      rw [Probability.eventProb_equiv e E
        (fun b => b ∈ cubeSupport (flattenGroupPolynomial
          (matchingMixedSubstitutePolynomial M p)))]
      · rw [Probability.eventProb_eq_filter_card_div]
        simp [cubeSupport]
      · intro y
        rw [mem_cubeSupport]
        change GroupPolynomial.eval
            (matchingMixedSubstitutePolynomial M p) matchingCoordinate y ≠ 0 ↔
          GroupPolynomial.eval (flattenGroupPolynomial
            (matchingMixedSubstitutePolynomial M p)) (fun b k => b k)
            (flattenBooleanCube y.1 y.2) ≠ 0
        exact iff_of_eq (congrArg (fun z : G => z ≠ 0)
          (eval_flattenGroupPolynomial
            (matchingMixedSubstitutePolynomial M p) y.1 y.2).symm)
    have hcardcube : (Fintype.card (BooleanCube (0 + n)) : ℝ) = 2 ^ n := by
      simp [BooleanCube]
    have hδlower : (1 / (2 : ℝ) ^ d) ≤ δ := by
      rw [hδcube, hcardcube]
      have hsupportR : (2 : ℝ) ^ (n - d) ≤
          ((cubeSupport (flattenGroupPolynomial
            (matchingMixedSubstitutePolynomial M p))).card : ℝ) := by
        exact_mod_cast hsupport
      have hdenpos : 0 < (2 : ℝ) ^ n := by positivity
      by_cases hdn : d ≤ n
      · have hpow : (2 : ℝ) ^ d * 2 ^ (n - d) = 2 ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hdn]
        apply (le_div_iff₀ hdenpos).2
        calc
          (1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ n =
              (1 / (2 : ℝ) ^ d) *
                ((2 : ℝ) ^ d * (2 : ℝ) ^ (n - d)) := by rw [← hpow]
          _ = (2 : ℝ) ^ (n - d) := by
            field_simp [show (2 : ℝ) ^ d ≠ 0 by positivity]
          _ ≤ ((cubeSupport (flattenGroupPolynomial
              (matchingMixedSubstitutePolynomial M p))).card : ℝ) := hsupportR
      · have hnd : n < d := Nat.lt_of_not_ge hdn
        have hpowle : (2 : ℝ) ^ n ≤ 2 ^ d := by
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hnd)
        have hcardge : (1 : ℝ) ≤
            ((cubeSupport (flattenGroupPolynomial
              (matchingMixedSubstitutePolynomial M p))).card : ℝ) := by
          simpa [Nat.sub_eq_zero_of_le (Nat.le_of_lt hnd)] using hsupportR
        apply (le_div_iff₀ hdenpos).2
        calc
          (1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ n =
              (2 : ℝ) ^ n / (2 : ℝ) ^ d := by ring
          _ ≤ 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ d)).2
            (by simpa using hpowle)
          _ ≤ ((cubeSupport (flattenGroupPolynomial
              (matchingMixedSubstitutePolynomial M p))).card : ℝ) := hcardge
    nlinarith [sq_nonneg (δ - 1 / (2 : ℝ) ^ d)]

/-- The averaged form of `mixedSlice_matchingRestriction_square_ge`: for `p` of degree at most
`d`, `2^(-d)` times the probability that `p` is nonzero at a uniform point of the balanced slice
is at most the matching sampling moment of the indicator of `p ≠ 0`. -/
theorem mixedSlice_matchingSamplingMoment_ge_source_product
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (SourceVariable 0 n) G)
    (hp : p.HasDegreeAtMost d) :
    (1 / (2 : ℝ) ^ d) * sourceDisagreement (fun _ _ => (0 : G)) p ≤
      matchingSamplingMoment (fun S : Slice (2 * n) n =>
        Probability.eventProb (fun x : BooleanCube 0 =>
          (0 : G) ≠ GroupPolynomial.eval p sourceCoordinate (x, S))) := by
  let f : BooleanCube 0 → Slice (2 * n) n → G := fun _ _ => 0
  have hpoint : ∀ M : PerfectMatching n,
      (1 / (2 : ℝ) ^ d) * matchingRestrictionDisagreement M f p ≤
        (matchingRestrictionDisagreement M f p) ^ 2 := by
    intro M
    simpa [f] using mixedSlice_matchingRestriction_square_ge M p hp
  have havg : Probability.avg (fun M : PerfectMatching n =>
      matchingRestrictionDisagreement M f p) = sourceDisagreement f p :=
    matchingRestrictionDisagreement_avg_eq_sourceDisagreement f p
  have hcalc :
      (1 / (2 : ℝ) ^ d) * sourceDisagreement f p ≤
        matchingSamplingMoment (fun S : Slice (2 * n) n =>
          Probability.eventProb (fun x : BooleanCube 0 =>
            f x S ≠ GroupPolynomial.eval p sourceCoordinate (x, S))) := by
    calc
      (1 / (2 : ℝ) ^ d) * sourceDisagreement f p =
          (1 / (2 : ℝ) ^ d) * Probability.avg (fun M : PerfectMatching n =>
            matchingRestrictionDisagreement M f p) := by rw [havg]
      _ = Probability.avg (fun M : PerfectMatching n =>
          (1 / (2 : ℝ) ^ d) * matchingRestrictionDisagreement M f p) :=
        (Probability.avg_mul_left _ _).symm
      _ ≤ Probability.avg (fun M : PerfectMatching n =>
          (matchingRestrictionDisagreement M f p) ^ 2) :=
        Probability.avg_le_avg hpoint
      _ = matchingSamplingMoment (fun S : Slice (2 * n) n =>
          Probability.eventProb (fun x : BooleanCube 0 =>
            f x S ≠ GroupPolynomial.eval p sourceCoordinate (x, S))) := by
        symm
        exact matchingSamplingMoment_eq_restrictionDisagreement_sq f p
  change (1 / (2 : ℝ) ^ d) * sourceDisagreement f p ≤
    matchingSamplingMoment (fun S : Slice (2 * n) n =>
      Probability.eventProb (fun x : BooleanCube 0 =>
        f x S ≠ GroupPolynomial.eval p sourceCoordinate (x, S)))
  exact hcalc

/-- The numerical step that ends the matching-sampler argument when `N^α ≥ 2`: if `ρ > 0`,
`2 ≤ F`, `d ≤ F`, `16 F² ≤ e` and `2^(-d) ρ ≤ ρ^(2 - 2/e) + ρ 2^(-e)`, then
`2^(-d) (1 - 1/F) ≤ ρ`. -/
theorem mixedSlice_sampler_numeric_endpoint
    {d : ℕ} {ρ F e : ℝ}
    (hρ : 0 < ρ)
    (hF : 2 ≤ F)
    (hdF : (d : ℝ) ≤ F)
    (he : 16 * F ^ 2 ≤ e)
    (hupper : (2 : ℝ) ^ (-(d : ℝ)) * ρ ≤
      ρ ^ (2 - 2 / e) + ρ * (2 : ℝ) ^ (-e)) :
    (2 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / F) ≤ ρ := by
  have hFpos : 0 < F := by linarith
  have hFsq : 0 < F ^ 2 := sq_pos_of_pos hFpos
  have hepos : 0 < e := lt_of_lt_of_le (by positivity) he
  have hde : (d : ℝ) ≤ e := by
    have hFe : F ≤ e := by
      nlinarith [sq_nonneg (F - 1)]
    exact hdF.trans hFe
  have hq0 : 0 ≤ 2 * (d : ℝ) / e := by positivity
  have hq1 : 2 * (d : ℝ) / e ≤ 1 := by
    apply (div_le_iff₀ hepos).2
    have hFone : 1 ≤ F := by linarith
    nlinarith
  have hr0 : 0 ≤ 1 - 2 / e := by
    have htwo : (2 : ℝ) / e ≤ 1 := by
      apply (div_le_iff₀ hepos).2
      nlinarith [hFsq]
    linarith
  have hr1 : 1 - 2 / e ≤ 1 := by
    have hnonneg : 0 ≤ (2 : ℝ) / e := by positivity
    linarith
  have hrpos : 0 < 1 - 2 / e := by
    have htwo : (2 : ℝ) / e < 1 := by
      apply (div_lt_iff₀ hepos).2
      nlinarith [hFsq]
    linarith
  have htail_exp : 4 * F ≤ e - (d : ℝ) := by
    nlinarith [sq_nonneg (F - 1)]
  have htail_ge_one : 1 ≤ e - (d : ℝ) := by linarith
  have htail_pow : 1 + (e - (d : ℝ)) ≤ (2 : ℝ) ^ (e - (d : ℝ)) := by
    convert one_add_mul_self_le_rpow_one_add
      (s := (1 : ℝ)) (p := e - (d : ℝ)) (by norm_num) htail_ge_one using 1 <;>
      norm_num
  have htail_fourF : 4 * F ≤ (2 : ℝ) ^ (e - (d : ℝ)) :=
    htail_exp.trans (by linarith [htail_pow])
  have hqpow : (2 : ℝ) ^ (2 * (d : ℝ) / e) ≤ 1 + 2 * (d : ℝ) / e := by
    convert rpow_one_add_le_one_add_mul_self
      (s := (1 : ℝ)) (p := 2 * (d : ℝ) / e) (by norm_num) hq0 hq1 using 1 <;>
      norm_num
  have hconc : (1 - 1 / F) ^ (1 - 2 / e) ≤ 1 - (1 - 2 / e) / F := by
    have hbase : -1 ≤ -(1 / F) := by
      apply (neg_le_neg_iff).2
      exact (div_le_iff₀ hFpos).2 (by linarith)
    have hraw := rpow_one_add_le_one_add_mul_self
      (s := -(1 / F)) (p := 1 - 2 / e) hbase hr0 hr1
    convert hraw using 1
    field_simp
    ring
  have hC : 0 ≤ 1 - (1 - 2 / e) / F := by
    have hdiv : (1 - 2 / e) / F ≤ 1 := by
      apply (div_le_iff₀ hFpos).2
      nlinarith [hr1]
    exact sub_nonneg.mpr hdiv
  have hfirst :
      (1 - 1 / F) ^ (1 - 2 / e) * (2 : ℝ) ^ (2 * (d : ℝ) / e) ≤
        (1 - (1 - 2 / e) / F) * (1 + 2 * (d : ℝ) / e) := by
    calc
      (1 - 1 / F) ^ (1 - 2 / e) * (2 : ℝ) ^ (2 * (d : ℝ) / e) ≤
          (1 - (1 - 2 / e) / F) * (2 : ℝ) ^ (2 * (d : ℝ) / e) :=
        mul_le_mul_of_nonneg_right hconc (by positivity)
      _ ≤ (1 - (1 - 2 / e) / F) * (1 + 2 * (d : ℝ) / e) :=
        mul_le_mul_of_nonneg_left hqpow hC
  have htail : (2 : ℝ) ^ ((d : ℝ) - e) ≤ 1 / (4 * F) := by
    calc
      (2 : ℝ) ^ ((d : ℝ) - e) = ((2 : ℝ) ^ (e - (d : ℝ)))⁻¹ := by
        rw [show (d : ℝ) - e = -(e - (d : ℝ)) by ring]
        exact Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _
      _ ≤ 1 / (4 * F) := by
        rw [show 1 / (4 * F) = (4 * F)⁻¹ by ring]
        exact (inv_le_inv₀ (by positivity)
          (by positivity : (0 : ℝ) < 4 * F)).2 htail_fourF
  have hmain :
      (1 - (1 - 2 / e) / F) * (1 + 2 * (d : ℝ) / e) + 1 / (4 * F) < 1 := by
    have hprod : 2 * (d : ℝ) / e ≤ 1 / (8 * F) := by
      apply (div_le_iff₀ hepos).2
      field_simp
      nlinarith [he, mul_nonneg (le_of_lt hFpos) (sub_nonneg.mpr hdF)]
    have hsmall : 2 / e ≤ 1 / (8 * F) := by
      apply (div_le_iff₀ hepos).2
      field_simp
      nlinarith [he, mul_nonneg (le_of_lt hFpos) (sub_nonneg.mpr (by
        linarith : (1 : ℝ) ≤ F))]
    have hCle : 1 - (1 - 2 / e) / F ≤ 1 := by
      have hdiv : 0 ≤ (1 - 2 / e) / F := div_nonneg hr0 (le_of_lt hFpos)
      linarith
    have hCq :
        (1 - (1 - 2 / e) / F) * (2 * (d : ℝ) / e) ≤ 2 * (d : ℝ) / e := by
      simpa using mul_le_mul_of_nonneg_right hCle hq0
    have hprod_le :
        (1 - (1 - 2 / e) / F) * (1 + 2 * (d : ℝ) / e) ≤
          1 - (1 - 2 / e) / F + 2 * (d : ℝ) / e := by
      nlinarith [hCq]
    have hsmallF : (2 / e) / F ≤ (1 / (8 * F)) / F := by
      exact div_le_div_of_nonneg_right hsmall (by positivity)
    have hharith : 1 / (8 * F) + 1 / (4 * F) <
        1 / F - (1 / (8 * F)) / F := by
      field_simp
      nlinarith [hF]
    have hrd : 1 / F - (1 / (8 * F)) / F ≤ (1 - 2 / e) / F := by
      field_simp
      nlinarith [hsmallF]
    have hqtail : 2 * (d : ℝ) / e + 1 / (4 * F) <
        (1 - 2 / e) / F := by
      exact lt_of_le_of_lt (add_le_add hprod (le_refl _)) (hharith.trans_le hrd)
    nlinarith [hprod_le, hqtail]
  by_contra htarget
  have hρlt : ρ < (2 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / F) :=
    lt_of_not_ge htarget
  have hbasepos : 0 < 1 - 1 / F := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hFpos).2
    linarith
  have hρpow : ρ ^ (1 - 2 / e) <
      ((2 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / F)) ^ (1 - 2 / e) :=
    Real.rpow_lt_rpow (le_of_lt hρ) hρlt hrpos
  have hpow_d :
      ((2 : ℝ) ^ (-(d : ℝ))) ^ (1 - 2 / e) =
        (2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ (2 * (d : ℝ) / e) := by
    calc
      ((2 : ℝ) ^ (-(d : ℝ))) ^ (1 - 2 / e) =
          (2 : ℝ) ^ (-(d : ℝ) * (1 - 2 / e)) :=
        (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (-(d : ℝ) + 2 * (d : ℝ) / e) := by congr 1; ring
      _ = (2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ (2 * (d : ℝ) / e) :=
        Real.rpow_add (by norm_num) _ _
  have htarget_pow :
      ((2 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / F)) ^ (1 - 2 / e) =
        (2 : ℝ) ^ (-(d : ℝ)) *
          ((1 - 1 / F) ^ (1 - 2 / e) *
            (2 : ℝ) ^ (2 * (d : ℝ) / e)) := by
    calc
      ((2 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / F)) ^ (1 - 2 / e) =
          ((2 : ℝ) ^ (-(d : ℝ))) ^ (1 - 2 / e) *
            (1 - 1 / F) ^ (1 - 2 / e) :=
        Real.mul_rpow (by positivity) hbasepos.le
      _ = _ := by rw [hpow_d]; ring
  have htail_expand :
      (2 : ℝ) ^ (-e) =
        (2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ ((d : ℝ) - e) := by
    calc
      (2 : ℝ) ^ (-e) =
          (2 : ℝ) ^ (-(d : ℝ) + ((d : ℝ) - e)) := by congr 1; ring
      _ = _ := Real.rpow_add (by norm_num) _ _
  have hpow_le :
      ((2 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / F)) ^ (1 - 2 / e) +
          (2 : ℝ) ^ (-e) < (2 : ℝ) ^ (-(d : ℝ)) := by
    rw [htarget_pow, htail_expand]
    have hmul :
        (2 : ℝ) ^ (-(d : ℝ)) *
            ((1 - 1 / F) ^ (1 - 2 / e) *
              (2 : ℝ) ^ (2 * (d : ℝ) / e)) ≤
          (2 : ℝ) ^ (-(d : ℝ)) *
            ((1 - (1 - 2 / e) / F) * (1 + 2 * (d : ℝ) / e)) :=
      mul_le_mul_of_nonneg_left hfirst (by positivity)
    have htailmul :
        (2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ ((d : ℝ) - e) ≤
          (2 : ℝ) ^ (-(d : ℝ)) * (1 / (4 * F)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    have hscaled := mul_lt_mul_of_pos_left hmain
      (by positivity : 0 < (2 : ℝ) ^ (-(d : ℝ)))
    calc
      (2 : ℝ) ^ (-(d : ℝ)) *
          ((1 - 1 / F) ^ (1 - 2 / e) *
            (2 : ℝ) ^ (2 * (d : ℝ) / e)) +
          (2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ ((d : ℝ) - e) ≤
        (2 : ℝ) ^ (-(d : ℝ)) *
            ((1 - (1 - 2 / e) / F) * (1 + 2 * (d : ℝ) / e)) +
          (2 : ℝ) ^ (-(d : ℝ)) * (1 / (4 * F)) :=
      add_le_add hmul htailmul
      _ = (2 : ℝ) ^ (-(d : ℝ)) *
          ((1 - (1 - 2 / e) / F) * (1 + 2 * (d : ℝ) / e) + 1 / (4 * F)) := by
        ring
      _ < (2 : ℝ) ^ (-(d : ℝ)) := by simpa [mul_one] using hscaled
  have hsum :
      ρ ^ (2 - 2 / e) + ρ * (2 : ℝ) ^ (-e) <
        ρ * (2 : ℝ) ^ (-(d : ℝ)) := by
    have hrho : ρ ^ (2 - 2 / e) = ρ * ρ ^ (1 - 2 / e) := by
      calc
        ρ ^ (2 - 2 / e) = ρ ^ (1 + (1 - 2 / e)) := by congr 1; ring
        _ = ρ ^ (1 : ℝ) * ρ ^ (1 - 2 / e) := Real.rpow_add hρ _ _
        _ = ρ * ρ ^ (1 - 2 / e) := by rw [Real.rpow_one]
    calc
      ρ ^ (2 - 2 / e) + ρ * (2 : ℝ) ^ (-e) <
          ρ * (((2 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / F)) ^
            (1 - 2 / e)) + ρ * (2 : ℝ) ^ (-e) := by
        rw [hrho]
        have hstep := add_lt_add_right
          (mul_lt_mul_of_pos_left hρpow hρ) (ρ * (2 : ℝ) ^ (-e))
        simpa [add_comm, add_left_comm, add_assoc] using hstep
      _ = ρ * (((2 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / F)) ^
            (1 - 2 / e) + (2 : ℝ) ^ (-e)) := by ring
      _ < ρ * (2 : ℝ) ^ (-(d : ℝ)) :=
        mul_lt_mul_of_pos_left hpow_le hρ
  exact (lt_irrefl _ (lt_of_le_of_lt hupper (by simpa [mul_comm] using hsum)))

/-- The balanced-slice case of TR26-152 Lemma 2.14, which is [ABSS25, Theorem 1.1]: there is
`α > 0` such that for even `N > 0` and `d ≤ N^α`, a nonzero polynomial of degree at most `d` on
`Slice N (N / 2)` is nonzero on at least a `2^(-d) (1 - N^(-α))` fraction of the slice. It is
derived from the matching sampling bound `lemma51_matching_sampling`, and is the base case of the
proof of Lemma 2.14. -/
theorem mixedSlice_abss25_middle_slice_distance :
    ∃ α : ℝ, 0 < α ∧
      ∀ {N d : ℕ} {G : Type*} [AddCommGroup G],
        0 < N → Even N →
        (d : ℝ) ≤ Real.rpow (N : ℝ) α →
        ∀ (p : GroupPolynomial (MixedSliceVariable 0 N) G),
          p.HasDegreeAtMost d →
          (∃ z : BooleanCube 0 × Slice N (N / 2),
            GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0) →
          (1 / 2 : ℝ) ^ d * (1 - 1 / Real.rpow (N : ℝ) α) ≤
            ((mixedSliceSupport (n := 0) (N := N) (r := N / 2) p).card : ℝ) /
              (Fintype.card (Slice N (N / 2)) : ℝ) := by
  classical
  rcases lemma51_matching_sampling with ⟨β, hβ, hmatching⟩
  let γ : ℝ := min β (1 / 8)
  have hγ : 0 < γ := by
    dsimp [γ]
    exact lt_min hβ (by norm_num)
  have hγβ : γ ≤ β := by
    exact min_le_left _ _
  have hγsmall : γ ≤ (1 / 8 : ℝ) := by
    exact min_le_right _ _
  let α : ℝ := γ / 33
  have hα : 0 < α := by
    dsimp [α]
    positivity
  refine ⟨α, hα, ?_⟩
  intro N d G _ hN hEven hdegree p hp hnz
  rcases hEven with ⟨n, hn⟩
  have hNform : N = 2 * n := by omega
  clear hn
  subst N
  have hnpos : 0 < n := by omega
  have hhalf : (2 * n) / 2 = n := by omega
  rw [hhalf] at hnz ⊢
  let q : GroupPolynomial (SourceVariable 0 n) G := p
  have hq : q.HasDegreeAtMost d := by
    simpa [q] using hp
  have hqnz : ∃ z : BooleanCube 0 × Slice (2 * n) n,
      GroupPolynomial.eval q sourceCoordinate z ≠ 0 := by
    rcases hnz with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change GroupPolynomial.eval p sourceCoordinate z ≠ 0
    change GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0 at hz
    exact hz
  let F : ℝ := Real.rpow ((2 * n : ℕ) : ℝ) α
  have hFpos : 0 < F := by
    dsimp [F]
    exact Real.rpow_pos_of_pos (by positivity) α
  have hdegreeF : (d : ℝ) ≤ F := by
    simpa [F] using hdegree
  let f : BooleanCube 0 → Slice (2 * n) n → G := fun _ _ => 0
  let ρ : ℝ := sourceDisagreement f q
  have hρeq : ρ =
      ((mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card : ℝ) /
        (Fintype.card (Slice (2 * n) n) : ℝ) := by
    dsimp [ρ, sourceDisagreement, f]
    rw [Probability.eventProb_eq_filter_card_div]
    have hcoord :
        (sourceCoordinate :
          (BooleanCube 0 × Slice (2 * n) n) →
            SourceVariable 0 n → Bool) =
          (mixedSliceCoordinate :
            (BooleanCube 0 × Slice (2 * n) n) →
              MixedSliceVariable 0 (2 * n) → Bool) := by
      funext z v
      cases v with
      | inl i => exact Fin.elim0 i
      | inr j => rfl
    rw [hcoord]
    have hqeval :
        (fun z : BooleanCube 0 × Slice (2 * n) n =>
          (0 : G) ≠ GroupPolynomial.eval q mixedSliceCoordinate z) =
        (fun z : BooleanCube 0 × Slice (2 * n) n =>
          (0 : G) ≠ GroupPolynomial.eval p mixedSliceCoordinate z) := by
      funext z
      have heval :
          GroupPolynomial.eval q mixedSliceCoordinate z =
            GroupPolynomial.eval p mixedSliceCoordinate z := by
        change GroupPolynomial.eval p mixedSliceCoordinate z =
          GroupPolynomial.eval p mixedSliceCoordinate z
        rfl
      rw [heval]
    rw [hqeval]
    simp [mixedSliceSupport, ne_comm]
  have hzsupport :
      (Classical.choose hqnz) ∈
        mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p := by
    apply (mem_mixedSliceSupport p (Classical.choose hqnz)).2
    have hz := Classical.choose_spec hqnz
    change GroupPolynomial.eval p mixedSliceCoordinate (Classical.choose hqnz) ≠ 0 at hz
    exact hz
  have hsupportpos :
      0 < (mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card :=
    Finset.card_pos.mpr ⟨Classical.choose hqnz, hzsupport⟩
  have hcardposNat : 0 < Fintype.card (Slice (2 * n) n) :=
    card_slice_pos (by omega)
  have hcardpos :
      0 < (Fintype.card (Slice (2 * n) n) : ℝ) := by
    exact_mod_cast hcardposNat
  have hρ : 0 < ρ := by
    rw [hρeq]
    exact div_pos (by exact_mod_cast hsupportpos) hcardpos
  by_cases hFlarge : 2 ≤ F
  · let g : Slice (2 * n) n → ℝ := fun S =>
      Probability.eventProb (fun x : BooleanCube 0 =>
        f x S ≠ GroupPolynomial.eval q sourceCoordinate (x, S))
    have hg : ∀ z : Slice (2 * n) n, 0 ≤ g z ∧ g z ≤ 1 := by
      intro z
      exact ⟨Probability.eventProb_nonneg _, Probability.eventProb_le_one _⟩
    have havg : Probability.avg g = sourceDisagreement f q := by
      unfold sourceDisagreement
      rw [Probability.eventProb_prod_eq_avg_left]
    have hlower : (1 / (2 : ℝ) ^ d) * ρ ≤
        matchingSamplingMoment g := by
      have h := mixedSlice_matchingSamplingMoment_ge_source_product q hq
      simpa [ρ, g] using h
    have hα257 : α ≤ (1 / 257 : ℝ) := by
      dsimp [α]
      nlinarith [hγsmall]
    have hNone : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * n by omega)
    have hnlarge : (2 ^ 256 : ℕ) ≤ n := by
      have hFlarge' := hFlarge
      have hFdef : F = Real.rpow ((2 * n : ℕ) : ℝ) α := by
        rfl
      rw [hFdef] at hFlarge'
      change (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ α at hFlarge'
      have hFle := Real.rpow_le_rpow_of_exponent_le hNone hα257
      have hroot : (2 : ℝ) ≤
          ((2 * n : ℕ) : ℝ) ^ (1 / 257 : ℝ) :=
        hFlarge'.trans hFle
      have hrootpow :
          (2 : ℝ) ^ (257 : ℝ) ≤
            (((2 * n : ℕ) : ℝ) ^ (1 / 257 : ℝ)) ^ (257 : ℝ) := by
        exact Real.rpow_le_rpow (by norm_num) hroot (by norm_num)
      have hNlarge : (2 : ℝ) ^ 257 ≤ ((2 * n : ℕ) : ℝ) := by
        calc
          (2 : ℝ) ^ 257 = (2 : ℝ) ^ (257 : ℝ) :=
            (Real.rpow_natCast (2 : ℝ) 257).symm
          _ ≤ (((2 * n : ℕ) : ℝ) ^ (1 / 257 : ℝ)) ^ (257 : ℝ) := hrootpow
          _ = ((2 * n : ℕ) : ℝ) ^ ((1 / 257 : ℝ) * 257) :=
            (Real.rpow_mul (by positivity) _ _).symm
          _ = ((2 * n : ℕ) : ℝ) := by norm_num [Real.rpow_one]
      have hNlargeNat : 2 ^ 257 ≤ 2 * n := by
        exact_mod_cast hNlarge
      omega
    have hupper := hmatching n hnlarge ρ hρ g hg havg
    change matchingSamplingMoment g ≤
        ρ ^ (2 - 2 / ((n : ℝ) ^ β)) +
          ρ * (2 : ℝ) ^ (-(n : ℝ) ^ β) at hupper
    have he : (n : ℝ) ^ γ ≤ (n : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
        hγβ
    have heγ : 0 < (n : ℝ) ^ γ := by positivity
    have heβ : 0 < (n : ℝ) ^ β := by positivity
    have hinv : 1 / ((n : ℝ) ^ β) ≤ 1 / ((n : ℝ) ^ γ) :=
      one_div_le_one_div_of_le heγ he
    have hexp : 2 - 2 / ((n : ℝ) ^ γ) ≤
        2 - 2 / ((n : ℝ) ^ β) := by
      have hinv' : ((n : ℝ) ^ β)⁻¹ ≤ ((n : ℝ) ^ γ)⁻¹ := by
        simpa [one_div] using hinv
      have htwo : 2 * ((n : ℝ) ^ β)⁻¹ ≤ 2 * ((n : ℝ) ^ γ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv' (by norm_num)
      have htarget : 2 - 2 * ((n : ℝ) ^ γ)⁻¹ ≤
          2 - 2 * ((n : ℝ) ^ β)⁻¹ := by
        nlinarith only [htwo]
      simpa [div_eq_mul_inv] using htarget
    have hpow :
        ρ ^ (2 - 2 / ((n : ℝ) ^ β)) ≤
          ρ ^ (2 - 2 / ((n : ℝ) ^ γ)) :=
      Real.rpow_le_rpow_of_exponent_ge hρ (Probability.eventProb_le_one _) hexp
    have htail :
        (2 : ℝ) ^ (-((n : ℝ) ^ β)) ≤
          (2 : ℝ) ^ (-((n : ℝ) ^ γ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hupperγ : matchingSamplingMoment g ≤
        ρ ^ (2 - 2 / ((n : ℝ) ^ γ)) +
          ρ * (2 : ℝ) ^ (-((n : ℝ) ^ γ)) :=
      hupper.trans (add_le_add hpow
        (mul_le_mul_of_nonneg_left htail hρ.le))
    have hcombined := hlower.trans hupperγ
    have hpowd : 1 / (2 : ℝ) ^ d = (2 : ℝ) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    rw [hpowd] at hcombined
    have hscale : 16 * F ^ 2 ≤ (n : ℝ) ^ γ := by
      have hFdef : F = Real.rpow ((2 * n : ℕ) : ℝ) α := by
        rfl
      have hFidentity :
          F ^ (33 : ℕ) = (2 : ℝ) ^ γ * (n : ℝ) ^ γ := by
        have hbase : (0 : ℝ) ≤ (2 * n : ℕ) := by positivity
        calc
          F ^ (33 : ℕ) =
              Real.rpow (Real.rpow ((2 * n : ℕ) : ℝ) α) (33 : ℝ) := by
            rw [hFdef]
            exact (Real.rpow_natCast
              (Real.rpow ((2 * n : ℕ) : ℝ) α) 33).symm
          _ = Real.rpow ((2 * n : ℕ) : ℝ) (α * (33 : ℝ)) := by
            exact (Real.rpow_mul hbase α 33).symm
          _ = Real.rpow ((2 * n : ℕ) : ℝ) γ := by
            rw [show α = γ / 33 by rfl]
            congr 1
            ring
          _ = Real.rpow (2 : ℝ) γ * Real.rpow (n : ℝ) γ := by
            rw [Nat.cast_mul]
            exact Real.mul_rpow (by positivity) (by positivity)
          _ = (2 : ℝ) ^ γ * (n : ℝ) ^ γ := by rfl
      have hpow31 : (2 : ℝ) ^ 31 ≤ F ^ 31 := by
        exact pow_le_pow_left₀ (by norm_num) hFlarge 31
      have hpowmul :
          (2 : ℝ) ^ 31 * F ^ 2 ≤ F ^ 31 * F ^ 2 :=
        mul_le_mul_of_nonneg_right hpow31 (sq_nonneg F)
      have hFpow_lower : 32 * F ^ 2 ≤ F ^ 33 := by
        have hconst : (32 : ℝ) ≤ (2 : ℝ) ^ 31 := by norm_num
        have hconstmul :
            32 * F ^ 2 ≤ (2 : ℝ) ^ 31 * F ^ 2 :=
          mul_le_mul_of_nonneg_right hconst (sq_nonneg F)
        calc
          32 * F ^ 2 ≤ (2 : ℝ) ^ 31 * F ^ 2 := hconstmul
          _ ≤ F ^ 31 * F ^ 2 := hpowmul
          _ = F ^ 33 := by ring
      have hγone : γ ≤ (1 : ℝ) := by linarith
      have h2γ : (2 : ℝ) ^ γ ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ))
          (by norm_num) hγone
        simpa [Real.rpow_one] using h
      have hprod :
          (2 : ℝ) ^ γ * (n : ℝ) ^ γ ≤ 2 * (n : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_right h2γ (by positivity)
      have hFupper : F ^ 33 ≤ 2 * (n : ℝ) ^ γ := by
        rw [hFidentity]
        exact hprod
      nlinarith only [hFpow_lower, hFupper]
    have hend := mixedSlice_sampler_numeric_endpoint hρ hFlarge
      hdegreeF hscale hcombined
    have hFdef : F = Real.rpow ((2 * n : ℕ) : ℝ) α := by
      rfl
    rw [hρeq] at hend
    rw [← hpowd] at hend
    simpa [hFdef, one_div_pow] using hend
  · have hFsmall : F < 2 := lt_of_not_ge hFlarge
    have hdlt2 : (d : ℝ) < 2 := lt_of_le_of_lt hdegreeF hFsmall
    have hdlt2nat : d < 2 := by exact_mod_cast hdlt2
    have hdle1 : d ≤ 1 := by omega
    have hnzweak : ∃ z : BooleanCube 0 × Slice (2 * n) ((2 * n) / 2),
        GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0 := by
      rw [hhalf]
      exact hnz
    have hweak := mixedSlice_base_support_card_le
      (N := 2 * n) (d := d) (G := G) (by omega) p hp
        hnzweak
    rw [hhalf] at hweak
    have hcardnonneg :
        0 ≤ (Fintype.card (Slice (2 * n) n) : ℝ) := by positivity
    have hd_cases : d = 0 ∨ d = 1 := by omega
    apply (le_div_iff₀ hcardpos).2
    rcases hd_cases with rfl | rfl
    · have hweak0 : Fintype.card (Slice (2 * n) n) ≤
          (mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card := by
        simpa using hweak
      have hweak0r :
          (Fintype.card (Slice (2 * n) n) : ℝ) ≤
            (mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card := by
        exact_mod_cast hweak0
      have hfactor : 1 - 1 / F ≤ (1 : ℝ) := by
        have : 0 ≤ (1 : ℝ) / F := by positivity
        linarith
      have hmul :
          (1 - 1 / F) * (Fintype.card (Slice (2 * n) n) : ℝ) ≤
            (Fintype.card (Slice (2 * n) n) : ℝ) := by
        calc
          (1 - 1 / F) * (Fintype.card (Slice (2 * n) n) : ℝ) ≤
              (1 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ) :=
            mul_le_mul_of_nonneg_right hfactor hcardnonneg
          _ = (Fintype.card (Slice (2 * n) n) : ℝ) := by ring
      have hcalc := hmul.trans hweak0r
      simpa only [F, pow_zero, one_mul] using hcalc
    · have hweak1 : Fintype.card (Slice (2 * n) n) ≤
          4 * (mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card := by
        simpa using hweak
      have hweak1r :
          (Fintype.card (Slice (2 * n) n) : ℝ) ≤
            4 * (mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card := by
        exact_mod_cast hweak1
      have hinv : (1 / 2 : ℝ) < 1 / F := by
        apply (lt_div_iff₀ hFpos).2
        linarith only [hFsmall]
      have hfactor : (1 / 2 : ℝ) * (1 - 1 / F) ≤ (1 / 4 : ℝ) := by
        nlinarith only [hinv]
      have hquarter :
          (1 / 4 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ) ≤
            (mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card := by
        calc
          (1 / 4 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ) =
              (Fintype.card (Slice (2 * n) n) : ℝ) / 4 := by ring
          _ ≤ (4 : ℝ) *
              (mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card / 4 :=
            div_le_div_of_nonneg_right hweak1r (by norm_num)
          _ = (mixedSliceSupport (n := 0) (N := 2 * n) (r := n) p).card := by ring
      have hcalc :=
        (mul_le_mul_of_nonneg_right hfactor hcardnonneg).trans hquarter
      simpa only [F, pow_one] using hcalc

/-- TR26-152 Lemma 2.14, the strong `2^(-d)` form: there is `α > 0` such that for even `N > 0`
and `d ≤ N^α`, a nonzero polynomial of degree at most `d` on `{0,1}^n × Slice N (N / 2)` is
nonzero on at least a `2^(-d) (1 - N^(-α))` fraction of the domain. -/
theorem mixedSlice_strong_disagreement_prob_ge :
    ∃ α : ℝ, 0 < α ∧
      ∀ {n N d : ℕ} {G : Type*} [AddCommGroup G],
        0 < N → Even N →
        (d : ℝ) ≤ Real.rpow (N : ℝ) α →
        ∀ (p : GroupPolynomial (MixedSliceVariable n N) G),
          p.HasDegreeAtMost d →
          (∃ z : BooleanCube n × Slice N (N / 2),
            GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0) →
          (1 / 2 : ℝ) ^ d * (1 - 1 / Real.rpow (N : ℝ) α) ≤
            ((mixedSliceSupport (n := n) (N := N) (r := N / 2) p).card : ℝ) /
              (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ) := by
  classical
  rcases mixedSlice_abss25_middle_slice_distance with ⟨α, hα, hbase⟩
  refine ⟨α, hα, ?_⟩
  intro n N d G _inst hN hEven hdegree p hp hnz
  have hbase' : ∀ {m : ℕ}
      (q : GroupPolynomial (MixedSliceVariable 0 N) G),
      q.HasDegreeAtMost m →
      (m : ℝ) ≤ Real.rpow (N : ℝ) α →
      (∃ z : BooleanCube 0 × Slice N (N / 2),
        GroupPolynomial.eval q mixedSliceCoordinate z ≠ 0) →
      (1 / 2 : ℝ) ^ m *
          (1 - 1 / Real.rpow (N : ℝ) α) ≤
        ((mixedSliceSupport (n := 0) (N := N) (r := N / 2) q).card : ℝ) /
          (Fintype.card (Slice N (N / 2)) : ℝ) := by
    intro m q hq hmq hqz
    exact hbase hN hEven hmq q hq hqz
  let factor (m : ℕ) : ℝ :=
    (1 / 2 : ℝ) ^ m * (1 - 1 / Real.rpow (N : ℝ) α)
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega : N ≠ 0))
  have hRpow : (1 : ℝ) ≤ Real.rpow (N : ℝ) α :=
    Real.one_le_rpow hNreal (le_of_lt hα)
  have hRpowpos : 0 < Real.rpow (N : ℝ) α :=
    Real.rpow_pos_of_pos (by positivity) α
  have hfactorNonneg : 0 ≤ 1 - 1 / Real.rpow (N : ℝ) α := by
    rw [sub_nonneg]
    exact (div_le_iff₀ hRpowpos).2 (by simpa using hRpow)
  have hfactorLeOne : 1 - 1 / Real.rpow (N : ℝ) α ≤ 1 := by
    have hdivNonneg : 0 ≤ 1 / Real.rpow (N : ℝ) α := by positivity
    linarith
  have hfactorStep {m : ℕ} (hm : 1 ≤ m) :
      factor m = (1 / 2 : ℝ) * factor (m - 1) := by
    have hm' : m = (m - 1) + 1 := by omega
    have hsub : (m - 1 + 1) - 1 = m - 1 := by omega
    dsimp [factor]
    rw [hm', pow_succ, hsub]
    ring
  induction n generalizing d with
  | zero =>
      simpa [factor, Fintype.card_prod] using hbase' p hp hdegree hnz
  | succ n ih =>
      by_cases hd0 : d = 0
      · subst d
        have hzero := mixedSlice_nonzero_support_card_ge_zero p hp hnz
        have hupper :
            (mixedSliceSupport (n := n + 1) (N := N) (r := N / 2) p).card ≤
              Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) := by
          exact Finset.card_le_card (Finset.filter_subset _ _)
        have heq :
            (mixedSliceSupport (n := n + 1) (N := N) (r := N / 2) p).card =
              Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) :=
          Nat.le_antisymm hupper hzero
        have hD : 0 < Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) := by
          rw [Fintype.card_prod]
          exact Nat.mul_pos (by simp) (card_slice_pos (by omega))
        rw [heq]
        have hfactor0 : factor 0 ≤ 1 := by
          simpa [factor] using hfactorLeOne
        calc
          factor 0 ≤ 1 := hfactor0
          _ = (Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) : ℝ) /
              Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) := by
            field_simp
      · have hdpos : 1 ≤ d := by omega
        have hNpos : 0 < N := hN
        have hD : 0 < Fintype.card (BooleanCube n × Slice N (N / 2)) := by
          rw [Fintype.card_prod]
          exact Nat.mul_pos (by simp) (card_slice_pos (by omega))
        have hdegree' : ((d - 1 : ℕ) : ℝ) ≤ Real.rpow (N : ℝ) α := by
          calc
            ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast (Nat.sub_le d 1)
            _ ≤ Real.rpow (N : ℝ) α := hdegree
        have hcardDomain :
            Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) =
              2 * Fintype.card (BooleanCube n × Slice N (N / 2)) := by
          simp [Fintype.card_prod, pow_succ, Nat.mul_comm]; ring
        by_cases hfalse : ∃ z : BooleanCube n × Slice N (N / 2),
            GroupPolynomial.eval (mixedSliceFalsePolynomial hNpos p)
                mixedSliceCoordinate z ≠ 0
        · by_cases htrue : ∃ z : BooleanCube n × Slice N (N / 2),
              GroupPolynomial.eval (mixedSliceTruePolynomial hNpos p)
                  mixedSliceCoordinate z ≠ 0
          · have hfalseBound := ih (d := d) hdegree
                (mixedSliceFalsePolynomial hNpos p)
                (hasDegreeAtMost_mixedSliceFalsePolynomial hNpos p hp) hfalse
            have htrueBound := ih (d := d) hdegree
                (mixedSliceTruePolynomial hNpos p)
                (hasDegreeAtMost_mixedSliceTruePolynomial hNpos p hp) htrue
            have hsum : factor d ≤
                ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceFalsePolynomial hNpos p)).card +
                  (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceTruePolynomial hNpos p)).card : ℝ) /
                  (2 * (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ)) := by
              have hDr : (0 : ℝ) <
                  (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ) := by
                exact_mod_cast hD
              have hsum' : 2 * factor d ≤
                  ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceFalsePolynomial hNpos p)).card : ℝ) /
                    Fintype.card (BooleanCube n × Slice N (N / 2)) +
                  ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceTruePolynomial hNpos p)).card : ℝ) /
                    Fintype.card (BooleanCube n × Slice N (N / 2)) := by
                nlinarith [add_le_add hfalseBound htrueBound]
              calc
                factor d = (2 * factor d) / 2 := by ring
                _ ≤ (((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceFalsePolynomial hNpos p)).card : ℝ) /
                    Fintype.card (BooleanCube n × Slice N (N / 2)) +
                    ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceTruePolynomial hNpos p)).card : ℝ) /
                    Fintype.card (BooleanCube n × Slice N (N / 2))) / 2 :=
                  div_le_div_of_nonneg_right hsum' (by norm_num)
                _ = ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceFalsePolynomial hNpos p)).card +
                    (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceTruePolynomial hNpos p)).card : ℝ) /
                    (2 * (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ)) := by
                  norm_num [Nat.cast_add]
                  field_simp
            rw [mixedSliceSupport_card_split hNpos p, hcardDomain]
            simpa [factor, Nat.cast_add, Nat.cast_mul] using hsum
          · have htrueZero : ∀ z : BooleanCube n × Slice N (N / 2),
                GroupPolynomial.eval (mixedSliceTruePolynomial hNpos p)
                    mixedSliceCoordinate z = 0 := by
              intro z
              by_contra hz
              exact htrue ⟨z, hz⟩
            have hdiff : ∃ z : BooleanCube n × Slice N (N / 2),
                GroupPolynomial.eval (mixedSliceDifferencePolynomial hNpos p)
                    mixedSliceCoordinate z ≠ 0 := by
              rcases hfalse with ⟨z, hz⟩
              refine ⟨z, ?_⟩
              rw [eval_mixedSliceDifferencePolynomial hNpos p z,
                ← eval_mixedSliceTruePolynomial hNpos p z,
                ← eval_mixedSliceFalsePolynomial hNpos p z, htrueZero z]
              simpa using hz
            have hdiffBound := ih (d := d - 1) hdegree'
                (mixedSliceDifferencePolynomial hNpos p)
                (hasDegreeAtMost_mixedSliceDifferencePolynomial hNpos p hp) hdiff
            have hpfEq :
                mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceFalsePolynomial hNpos p) =
                  mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceDifferencePolynomial hNpos p) := by
              apply Finset.ext
              intro z
              rw [mem_mixedSliceSupport, mem_mixedSliceSupport,
                eval_mixedSliceDifferencePolynomial hNpos p z,
                ← eval_mixedSliceTruePolynomial hNpos p z,
                ← eval_mixedSliceFalsePolynomial hNpos p z, htrueZero z]
              simp
            have hcard := congrArg Finset.card hpfEq
            have htrueCard :
                (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceTruePolynomial hNpos p)).card = 0 := by
              exact Finset.card_eq_zero.mpr
                (mixedSliceSupport_eq_empty_of_eval_eq_zero
                  (mixedSliceTruePolynomial hNpos p) htrueZero)
            have hone : factor d ≤
                ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceDifferencePolynomial hNpos p)).card : ℝ) /
                  (2 * (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ)) := by
              have hDr : (0 : ℝ) <
                  (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ) := by
                exact_mod_cast hD
              rw [hfactorStep hdpos]
              calc
                (1 / 2 : ℝ) * factor (d - 1) ≤
                    (1 / 2 : ℝ) *
                      (((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                        (mixedSliceDifferencePolynomial hNpos p)).card : ℝ) /
                        Fintype.card (BooleanCube n × Slice N (N / 2))) :=
                  mul_le_mul_of_nonneg_left hdiffBound (by norm_num)
                _ = ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceDifferencePolynomial hNpos p)).card : ℝ) /
                    (2 * (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ)) := by
                  field_simp
            rw [mixedSliceSupport_card_split hNpos p, hcard, htrueCard,
              hcardDomain]
            simpa [factor, Nat.cast_add, Nat.cast_mul, Nat.add_zero] using hone
        · have hfalseZero : ∀ z : BooleanCube n × Slice N (N / 2),
              GroupPolynomial.eval (mixedSliceFalsePolynomial hNpos p)
                  mixedSliceCoordinate z = 0 := by
            intro z
            by_contra hz
            exact hfalse ⟨z, hz⟩
          have htrue : ∃ z : BooleanCube n × Slice N (N / 2),
              GroupPolynomial.eval (mixedSliceTruePolynomial hNpos p)
                  mixedSliceCoordinate z ≠ 0 := by
            by_contra htrue
            have htrueZero : ∀ z : BooleanCube n × Slice N (N / 2),
                  GroupPolynomial.eval (mixedSliceTruePolynomial hNpos p)
                      mixedSliceCoordinate z = 0 := by
              intro z
              by_contra hz
              exact htrue ⟨z, hz⟩
            have hpempty :
                mixedSliceSupport (n := n + 1) (N := N) (r := N / 2) p = ∅ := by
              rw [mixedSliceSupport_split hNpos p,
                mixedSliceSupport_eq_empty_of_eval_eq_zero
                  (mixedSliceFalsePolynomial hNpos p) hfalseZero,
                mixedSliceSupport_eq_empty_of_eval_eq_zero
                  (mixedSliceTruePolynomial hNpos p) htrueZero]
              simp
            rcases hnz with ⟨z, hz⟩
            have hzmem := (mem_mixedSliceSupport p z).mpr hz
            rw [hpempty] at hzmem
            simp at hzmem
          have hdiff : ∃ z : BooleanCube n × Slice N (N / 2),
              GroupPolynomial.eval (mixedSliceDifferencePolynomial hNpos p)
                  mixedSliceCoordinate z ≠ 0 := by
            rcases htrue with ⟨z, hz⟩
            refine ⟨z, ?_⟩
            rw [eval_mixedSliceDifferencePolynomial hNpos p z,
              ← eval_mixedSliceTruePolynomial hNpos p z,
              ← eval_mixedSliceFalsePolynomial hNpos p z, hfalseZero z]
            simpa using hz
          have hdiffBound := ih (d := d - 1) hdegree'
              (mixedSliceDifferencePolynomial hNpos p)
              (hasDegreeAtMost_mixedSliceDifferencePolynomial hNpos p hp) hdiff
          have hpfEq :
              mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceTruePolynomial hNpos p) =
                mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceDifferencePolynomial hNpos p) := by
            apply Finset.ext
            intro z
            rw [mem_mixedSliceSupport, mem_mixedSliceSupport,
              eval_mixedSliceDifferencePolynomial hNpos p z,
              ← eval_mixedSliceTruePolynomial hNpos p z,
              ← eval_mixedSliceFalsePolynomial hNpos p z, hfalseZero z]
            simp
          have hcard := congrArg Finset.card hpfEq
          have hfalseCard :
              (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                (mixedSliceFalsePolynomial hNpos p)).card = 0 := by
            exact Finset.card_eq_zero.mpr
              (mixedSliceSupport_eq_empty_of_eval_eq_zero
                (mixedSliceFalsePolynomial hNpos p) hfalseZero)
          have hone : factor d ≤
              ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceDifferencePolynomial hNpos p)).card : ℝ) /
                (2 * (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ)) := by
            have hDr : (0 : ℝ) <
                (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ) := by
              exact_mod_cast hD
            rw [hfactorStep hdpos]
            calc
              (1 / 2 : ℝ) * factor (d - 1) ≤
                  (1 / 2 : ℝ) *
                    (((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceDifferencePolynomial hNpos p)).card : ℝ) /
                      Fintype.card (BooleanCube n × Slice N (N / 2))) :=
                mul_le_mul_of_nonneg_left hdiffBound (by norm_num)
              _ = ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceDifferencePolynomial hNpos p)).card : ℝ) /
                  (2 * (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℝ)) := by
                field_simp
          rw [mixedSliceSupport_card_split hNpos p, hfalseCard, hcard,
            hcardDomain]
          simpa [factor, Nat.cast_add, Nat.cast_mul, Nat.zero_add] using hone

/-- The weak distance bound on the mixed domain: for `1 ≤ d` and `2 d ≤ N`, a nonzero polynomial
of degree at most `d` on `{0,1}^n × Slice N (N / 2)` is nonzero on at least a `2^(-2d)` fraction
of the domain. -/
theorem mixedSlice_nonzero_support_card_ge
    {n N d : ℕ} (hd : 1 ≤ d) (hN : 2 * d ≤ N)
    {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n N) G)
    (hp : p.HasDegreeAtMost d)
    (hnz : ∃ z : BooleanCube n × Slice N (N / 2),
      GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0) :
    Fintype.card (BooleanCube n × Slice N (N / 2)) ≤
      2 ^ (2 * d) *
        (mixedSliceSupport (n := n) (N := N) (r := N / 2) p).card := by
  induction n generalizing d with
  | zero =>
      simpa using mixedSlice_base_support_card_le hN p hp hnz
  | succ n ih =>
      have hNpos : 0 < N := by omega
      have hfalseDegree := hasDegreeAtMost_mixedSliceFalsePolynomial hNpos p hp
      have htrueDegree := hasDegreeAtMost_mixedSliceTruePolynomial hNpos p hp
      by_cases hfalse : ∃ z : BooleanCube n × Slice N (N / 2),
          GroupPolynomial.eval (mixedSliceFalsePolynomial hNpos p)
              mixedSliceCoordinate z ≠ 0
      · by_cases htrue : ∃ z : BooleanCube n × Slice N (N / 2),
            GroupPolynomial.eval (mixedSliceTruePolynomial hNpos p)
                mixedSliceCoordinate z ≠ 0
        · have hfalseBound := ih hd hN (mixedSliceFalsePolynomial hNpos p)
              hfalseDegree hfalse
          have htrueBound := ih hd hN (mixedSliceTruePolynomial hNpos p)
              htrueDegree htrue
          rw [mixedSliceSupport_card_split hNpos p]
          have hcard :
              Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) =
                Fintype.card (BooleanCube n × Slice N (N / 2)) +
                  Fintype.card (BooleanCube n × Slice N (N / 2)) := by
            simp [Fintype.card_prod, pow_succ, Nat.mul_comm]; ring
          calc
            Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) =
                Fintype.card (BooleanCube n × Slice N (N / 2)) +
                  Fintype.card (BooleanCube n × Slice N (N / 2)) := hcard
            _ ≤ 2 ^ (2 * d) *
                  (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceFalsePolynomial hNpos p)).card +
                2 ^ (2 * d) *
                  (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceTruePolynomial hNpos p)).card :=
              add_le_add hfalseBound htrueBound
            _ = 2 ^ (2 * d) *
                  ((mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceFalsePolynomial hNpos p)).card +
                    (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                      (mixedSliceTruePolynomial hNpos p)).card) := by ring
        · have htrueZero : ∀ z : BooleanCube n × Slice N (N / 2),
              GroupPolynomial.eval (mixedSliceTruePolynomial hNpos p)
                  mixedSliceCoordinate z = 0 := by
            intro z
            by_contra hz
            exact htrue ⟨z, hz⟩
          have hdiff : ∃ z : BooleanCube n × Slice N (N / 2),
              GroupPolynomial.eval (mixedSliceDifferencePolynomial hNpos p)
                  mixedSliceCoordinate z ≠ 0 := by
            rcases hfalse with ⟨z, hz⟩
            refine ⟨z, ?_⟩
            rw [eval_mixedSliceDifferencePolynomial hNpos p z,
              ← eval_mixedSliceTruePolynomial hNpos p z,
              ← eval_mixedSliceFalsePolynomial hNpos p z, htrueZero z]
            simpa using hz
          have hdiffDegree :=
            hasDegreeAtMost_mixedSliceDifferencePolynomial hNpos p hp
          have hdiffBound :
              Fintype.card (BooleanCube n × Slice N (N / 2)) ≤
                2 ^ (2 * (d - 1)) *
                  (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceDifferencePolynomial hNpos p)).card := by
            by_cases hd1 : d = 1
            · subst d
              simpa using mixedSlice_nonzero_support_card_ge_zero
                (mixedSliceDifferencePolynomial hNpos p) hdiffDegree hdiff
            · exact ih (d := d - 1) (by omega) (by omega)
                (mixedSliceDifferencePolynomial hNpos p) hdiffDegree hdiff
          have hpfEq :
              mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceFalsePolynomial hNpos p) =
                mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceDifferencePolynomial hNpos p) := by
            apply Finset.ext
            intro z
            rw [mem_mixedSliceSupport, mem_mixedSliceSupport,
              eval_mixedSliceDifferencePolynomial hNpos p z,
              ← eval_mixedSliceTruePolynomial hNpos p z,
              ← eval_mixedSliceFalsePolynomial hNpos p z, htrueZero z]
            simp
          have hcard :
              (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                (mixedSliceFalsePolynomial hNpos p)).card =
                (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceDifferencePolynomial hNpos p)).card :=
            congrArg Finset.card hpfEq
          have htrueCard :
              (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                (mixedSliceTruePolynomial hNpos p)).card = 0 := by
            exact Finset.card_eq_zero.mpr
              (mixedSliceSupport_eq_empty_of_eval_eq_zero
                (mixedSliceTruePolynomial hNpos p) htrueZero)
          rw [mixedSliceSupport_card_split hNpos p, hcard, htrueCard]
          have hcardDomain :
              Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) =
                2 * Fintype.card (BooleanCube n × Slice N (N / 2)) := by
            simp [Fintype.card_prod, pow_succ, Nat.mul_comm]; ring
          have hexp : 2 * d = 2 * (d - 1) + 2 := by omega
          calc
            Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) =
                2 * Fintype.card (BooleanCube n × Slice N (N / 2)) := hcardDomain
            _ ≤ 2 * (2 ^ (2 * (d - 1)) *
                  (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceDifferencePolynomial hNpos p)).card) :=
              Nat.mul_le_mul_left 2 hdiffBound
            _ ≤ 2 ^ (2 * d) *
                  (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                    (mixedSliceDifferencePolynomial hNpos p)).card := by
              rw [hexp, pow_add]
              nlinarith
      · have hfalseZero : ∀ z : BooleanCube n × Slice N (N / 2),
            GroupPolynomial.eval (mixedSliceFalsePolynomial hNpos p)
                mixedSliceCoordinate z = 0 := by
          intro z
          by_contra hz
          exact hfalse ⟨z, hz⟩
        have htrue : ∃ z : BooleanCube n × Slice N (N / 2),
            GroupPolynomial.eval (mixedSliceTruePolynomial hNpos p)
                mixedSliceCoordinate z ≠ 0 := by
          by_contra htrue
          have htrueZero : ∀ z : BooleanCube n × Slice N (N / 2),
                GroupPolynomial.eval (mixedSliceTruePolynomial hNpos p)
                    mixedSliceCoordinate z = 0 := by
            intro z
            by_contra hz
            exact htrue ⟨z, hz⟩
          have hpempty :
              mixedSliceSupport (n := n + 1) (N := N) (r := N / 2) p = ∅ := by
            rw [mixedSliceSupport_split hNpos p,
              mixedSliceSupport_eq_empty_of_eval_eq_zero
                (mixedSliceFalsePolynomial hNpos p) hfalseZero,
              mixedSliceSupport_eq_empty_of_eval_eq_zero
                (mixedSliceTruePolynomial hNpos p) htrueZero]
            simp
          rcases hnz with ⟨z, hz⟩
          have hzmem := (mem_mixedSliceSupport p z).mpr hz
          rw [hpempty] at hzmem
          simp at hzmem
        have hdiff : ∃ z : BooleanCube n × Slice N (N / 2),
            GroupPolynomial.eval (mixedSliceDifferencePolynomial hNpos p)
                mixedSliceCoordinate z ≠ 0 := by
          rcases htrue with ⟨z, hz⟩
          refine ⟨z, ?_⟩
          rw [eval_mixedSliceDifferencePolynomial hNpos p z,
            ← eval_mixedSliceTruePolynomial hNpos p z,
            ← eval_mixedSliceFalsePolynomial hNpos p z, hfalseZero z]
          simpa using hz
        have hdiffDegree :=
          hasDegreeAtMost_mixedSliceDifferencePolynomial hNpos p hp
        have hdiffBound :
            Fintype.card (BooleanCube n × Slice N (N / 2)) ≤
              2 ^ (2 * (d - 1)) *
                (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceDifferencePolynomial hNpos p)).card := by
          by_cases hd1 : d = 1
          · subst d
            simpa using mixedSlice_nonzero_support_card_ge_zero
              (mixedSliceDifferencePolynomial hNpos p) hdiffDegree hdiff
          · exact ih (d := d - 1) (by omega) (by omega)
              (mixedSliceDifferencePolynomial hNpos p) hdiffDegree hdiff
        have hpfEq :
            mixedSliceSupport (n := n) (N := N) (r := N / 2)
                (mixedSliceTruePolynomial hNpos p) =
              mixedSliceSupport (n := n) (N := N) (r := N / 2)
                (mixedSliceDifferencePolynomial hNpos p) := by
          apply Finset.ext
          intro z
          rw [mem_mixedSliceSupport, mem_mixedSliceSupport,
            eval_mixedSliceDifferencePolynomial hNpos p z,
            ← eval_mixedSliceTruePolynomial hNpos p z,
            ← eval_mixedSliceFalsePolynomial hNpos p z, hfalseZero z]
          simp
        have hcard := congrArg Finset.card hpfEq
        have hfalseCard :
            (mixedSliceSupport (n := n) (N := N) (r := N / 2)
              (mixedSliceFalsePolynomial hNpos p)).card = 0 := by
          exact Finset.card_eq_zero.mpr
            (mixedSliceSupport_eq_empty_of_eval_eq_zero
              (mixedSliceFalsePolynomial hNpos p) hfalseZero)
        rw [mixedSliceSupport_card_split hNpos p, hfalseCard, hcard]
        simp only [Nat.zero_add]
        have hcardDomain :
            Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) =
              2 * Fintype.card (BooleanCube n × Slice N (N / 2)) := by
          simp [Fintype.card_prod, pow_succ, Nat.mul_comm]; ring
        have hexp : 2 * d = 2 * (d - 1) + 2 := by omega
        calc
          Fintype.card (BooleanCube (n + 1) × Slice N (N / 2)) =
              2 * Fintype.card (BooleanCube n × Slice N (N / 2)) := hcardDomain
          _ ≤ 2 * (2 ^ (2 * (d - 1)) *
                (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                  (mixedSliceDifferencePolynomial hNpos p)).card) :=
            Nat.mul_le_mul_left 2 hdiffBound
          _ ≤ 2 ^ (2 * d) *
                (mixedSliceSupport (n := n) (N := N) (r := N / 2)
                (mixedSliceDifferencePolynomial hNpos p)).card := by
            rw [hexp, pow_add]
            nlinarith

/-- TR26-152 Remark 2.15, the weak `2^(-2d)` form of Lemma 2.14: for `2 d ≤ N`, two polynomials
of degree at most `d` on `{0,1}^n × Slice N (N / 2)` that differ at some point disagree on at
least a `2^(-2d)` fraction of the domain. This is the minimum-distance bound used on each
fixed-endpoint overlap fiber in Claim 6.5. -/
theorem mixedSlice_disagreement_prob_ge
    {n N d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 2 * d ≤ N)
    (p q : GroupPolynomial (MixedSliceVariable n N) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne : ∃ z : BooleanCube n × Slice N (N / 2),
      GroupPolynomial.eval p mixedSliceCoordinate z ≠
        GroupPolynomial.eval q mixedSliceCoordinate z) :
    (1 / 2 : ℚ) ^ (2 * d) ≤
      ((mixedSliceDisagreement (r := N / 2) p q).card : ℚ) /
        (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℚ) := by
  classical
  let r := groupPolynomialAdd p (groupPolynomialNeg q)
  have hr : r.HasDegreeAtMost d := by
    dsimp [r]
    exact groupPolynomialAdd_hasDegreeAtMost p (groupPolynomialNeg q) hp
      (groupPolynomialNeg_hasDegreeAtMost q hq)
  have hsupport :
      mixedSliceSupport (r := N / 2) r = mixedSliceDisagreement (r := N / 2) p q := by
    ext z
    simp only [mem_mixedSliceSupport, mixedSliceDisagreement,
      Finset.mem_filter, Finset.mem_univ, true_and]
    change
      GroupPolynomial.eval (groupPolynomialAdd p (groupPolynomialNeg q))
          mixedSliceCoordinate z ≠ 0 ↔
        GroupPolynomial.eval p mixedSliceCoordinate z ≠
          GroupPolynomial.eval q mixedSliceCoordinate z
    rw [eval_groupPolynomialAdd_mixed, eval_groupPolynomialNeg_mixed]
    simpa [sub_eq_add_neg] using
      (sub_ne_zero :
        GroupPolynomial.eval p mixedSliceCoordinate z -
            GroupPolynomial.eval q mixedSliceCoordinate z ≠ 0 ↔
          GroupPolynomial.eval p mixedSliceCoordinate z ≠
            GroupPolynomial.eval q mixedSliceCoordinate z)
  have hrnz : ∃ z : BooleanCube n × Slice N (N / 2),
      GroupPolynomial.eval r mixedSliceCoordinate z ≠ 0 := by
    rcases hne with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change
      GroupPolynomial.eval (groupPolynomialAdd p (groupPolynomialNeg q))
          mixedSliceCoordinate z ≠ 0
    rw [eval_groupPolynomialAdd_mixed, eval_groupPolynomialNeg_mixed]
    simpa [sub_eq_add_neg] using (sub_ne_zero.mpr hz)
  have hcard :
      Fintype.card (BooleanCube n × Slice N (N / 2)) ≤
        2 ^ (2 * d) *
          (mixedSliceDisagreement (r := N / 2) p q).card := by
    by_cases hd0 : d = 0
    · subst d
      have hbound := mixedSlice_nonzero_support_card_ge_zero r hr hrnz
      rw [hsupport] at hbound
      simpa using hbound
    · have hd1 : 1 ≤ d := by omega
      have hbound := mixedSlice_nonzero_support_card_ge hd1 hN r hr hrnz
      rw [hsupport] at hbound
      exact hbound
  have hD : 0 < Fintype.card (BooleanCube n × Slice N (N / 2)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos (by simp) (card_slice_pos (by omega))
  have hDq : (0 : ℚ) <
      (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℚ) := by
    exact_mod_cast hD
  have hcardQ :
      (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℚ) ≤
        (2 ^ (2 * d) : ℚ) *
          ((mixedSliceDisagreement (r := N / 2) p q).card : ℚ) := by
    exact_mod_cast hcard
  have hpow : (1 / 2 : ℚ) ^ (2 * d) * (2 ^ (2 * d) : ℚ) = 1 := by
    rw [div_pow]
    norm_num
  apply (le_div_iff₀ hDq).2
  calc
    (1 / 2 : ℚ) ^ (2 * d) *
        (Fintype.card (BooleanCube n × Slice N (N / 2)) : ℚ) ≤
        (1 / 2 : ℚ) ^ (2 * d) *
          ((2 ^ (2 * d) : ℚ) *
            ((mixedSliceDisagreement (r := N / 2) p q).card : ℚ)) :=
      mul_le_mul_of_nonneg_left hcardQ (by positivity)
    _ = (mixedSliceDisagreement (r := N / 2) p q).card := by
      rw [← mul_assoc, hpow]
      simp

end

end Slice.LowDegreeTest
