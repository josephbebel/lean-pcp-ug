import Slice.LowDegreeTest.ARS02Basis
import Slice.Fourier.Connectivity
import Slice.Johnson.Spectrum

/-!
# Degree bounds for the ARS02 coefficients

The graded part of TR26-152 Proposition 2.10: if a function on the slice is the restriction of
a polynomial of degree at most `d`, then its coefficients in the Anstee–Rónyai–Sali basis vanish
on supports of size greater than `d` (`ars02Coefficient_supported_of_groupPolynomial`).
Consequently every such function is represented by a degree-`d` polynomial whose monomials are
all ARS02 supports (`exists_ars02BallotPolynomial`).
-/

namespace Slice.LowDegreeTest

open Gaussian
open Slice.Fourier

/-! ### Ordinary polynomial restrictions for the ARS02 recursion

The graded proof of Proposition 2.10 uses the same first-coordinate split as
the incidence recursion.  These definitions transport an ordinary
indicator-monomial polynomial from `Fin (n + 1)` to the no-head and head
fibers.  The support maps are explicit, so the degree bound is proved term by term.
-/

/-- The Boolean coordinates of a point of the slice: coordinate `v` is `true` iff `v ∈ x`. -/
def sliceCoordinate {n k : ℕ} (x : Slice n k) (v : Fin n) : Bool :=
  if v ∈ x.1 then true else false

lemma monomialEval_sliceCoordinate {n k : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (Fin n)) (x : Slice n k) :
    GroupPolynomial.monomialEval sliceCoordinate c S x =
      if S ⊆ x.1 then c else 0 := by
  unfold GroupPolynomial.monomialEval
  have hcond : (∀ i ∈ S, i ∈ x.1) ↔ S ⊆ x.1 := by
    constructor
    · intro h i hi
      exact h i hi
    · intro h i hi
      exact h hi
  simp [sliceCoordinate, hcond]

/-- The restriction of a polynomial on `Fin (n + 1)` to the fiber where coordinate `0` is off:
monomials containing `0` are dropped and the others are shifted to `Fin n`. -/
noncomputable def noHeadPolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) : GroupPolynomial (Fin n) G :=
  ⟨p.terms.map (fun t =>
    if 0 ∈ t.2 then (0, (∅ : Finset (Fin n))) else (t.1, dropHead t.2))⟩

/-- The restriction of a polynomial on `Fin (n + 1)` to the fiber where coordinate `0` is on:
coordinate `0` is removed from every monomial and the rest is shifted to `Fin n`. -/
noncomputable def headPolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) : GroupPolynomial (Fin n) G :=
  ⟨p.terms.map (fun t => (t.1, dropHead t.2))⟩

lemma dropHead_subset_card {n : ℕ} (S : Finset (Fin (n + 1))) :
    (dropHead S).card ≤ S.card := by
  have hsub : liftHead (dropHead S) ⊆ S := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    simpa [dropHead] using hj
  simpa [liftHead] using Finset.card_le_card hsub

lemma hasDegreeAtMost_noHeadPolynomial {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d) :
    (noHeadPolynomial p).HasDegreeAtMost d := by
  intro t ht
  change t ∈ p.terms.map _ at ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  split
  · simp
  · exact (dropHead_subset_card u.2).trans (hp u hu)

lemma hasDegreeAtMost_headPolynomial {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d) :
    (headPolynomial p).HasDegreeAtMost d := by
  intro t ht
  change t ∈ p.terms.map _ at ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact (dropHead_subset_card u.2).trans (hp u hu)

lemma eval_noHeadPolynomial {n k : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (x : Slice n k) :
    GroupPolynomial.eval (noHeadPolynomial p) sliceCoordinate x =
      GroupPolynomial.eval p sliceCoordinate (liftSlice x) := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.map (fun t =>
          (if 0 ∈ t.2 then (0, (∅ : Finset (Fin n))) else (t.1, dropHead t.2)))).map
          (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum =
          (terms.map (fun t : G × Finset (Fin (n + 1)) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 (liftSlice x))).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          rcases t with ⟨c, S⟩
          by_cases h0 : 0 ∈ S
          · have hnot : ¬ S ⊆ (liftSlice x).1 := by
              intro h
              exact zero_not_mem_liftSlice x (h h0)
            simp [h0, monomialEval_sliceCoordinate, hnot]
          · have hS : liftHead (dropHead S) = S := liftHead_dropHead h0
            have hiff : dropHead S ⊆ x.1 ↔ S ⊆ (liftSlice x).1 := by
              rw [← hS, liftHead_subset_liftSlice_iff x, dropHead_liftHead]
            simp only [h0, ↓reduceIte]
            simp [monomialEval_sliceCoordinate, hiff]

lemma eval_headPolynomial {n k : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (x : Slice n k) :
    GroupPolynomial.eval (headPolynomial p) sliceCoordinate x =
      GroupPolynomial.eval p sliceCoordinate (headSlice x) := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.map (fun t : G × Finset (Fin (n + 1)) =>
          (t.1, dropHead t.2))).map
          (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum =
          (terms.map (fun t : G × Finset (Fin (n + 1)) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 (headSlice x))).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          rcases t with ⟨c, S⟩
          have hiff : dropHead S ⊆ x.1 ↔ S ⊆ (headSlice x).1 := by
            constructor
            · intro h a ha
              by_cases ha0 : a = 0
              · subst a
                exact zero_mem_headSlice x
              · obtain ⟨b, hb⟩ := Fin.exists_succ_eq_of_ne_zero ha0
                have hbS : b ∈ dropHead S := by
                  simpa [dropHead, hb] using ha
                have hmem : Fin.succEmb n b ∈ (headSlice x).1 := by
                  change Fin.succEmb n b ∈ insert 0 (liftHead x.1)
                  exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, h hbS, rfl⟩)
                simpa [hb] using hmem
            · intro h a ha
              have haS : Fin.succEmb n a ∈ S := by
                simpa [dropHead] using ha
              have hmem : Fin.succEmb n a ∈ (headSlice x).1 := h haS
              have htail : Fin.succEmb n a ∈ liftHead x.1 := by
                rcases Finset.mem_insert.mp hmem with hzero | htail
                · simp at hzero
                · exact htail
              rcases Finset.mem_map.mp htail with ⟨b, hb, hba⟩
              have hba' : b = a := (Fin.succEmb n).injective hba
              exact hba' ▸ hb
          simp [monomialEval_sliceCoordinate, hiff]

/-! ### Canonical coefficients and finite polynomial operations -/

/-- The coefficients of `f : Slice n k → G` in the Anstee–Rónyai–Sali basis, the inverse of
`ars02EvaluationHom` (`ars02EvaluationHom_bijective`). -/
noncomputable def ars02Coefficient {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (f : Slice n k → G) : ars02Supports n k → G :=
  (Equiv.ofBijective (ars02EvaluationHom (n := n) (k := k) (G := G))
    (ars02EvaluationHom_bijective hkn)).symm f

lemma ars02EvaluationHom_ars02Coefficient {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (f : Slice n k → G) :
    ars02EvaluationHom (ars02Coefficient hkn f) = f := by
  exact (Equiv.ofBijective (ars02EvaluationHom (n := n) (k := k) (G := G))
    (ars02EvaluationHom_bijective hkn)).apply_symm_apply f

lemma ars02Coefficient_evaluationHom {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (a : ars02Supports n k → G) :
    ars02Coefficient hkn (ars02EvaluationHom a) = a := by
  exact (Equiv.ofBijective (ars02EvaluationHom (n := n) (k := k) (G := G))
    (ars02EvaluationHom_bijective hkn)).symm_apply_apply a

/-- The sum of two polynomials, by concatenating their lists of terms. -/
def groupPolynomialAdd {ι G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial ι G) : GroupPolynomial ι G :=
  ⟨p.terms ++ q.terms⟩

/-- The negation of a polynomial, by negating every coefficient. -/
def groupPolynomialNeg {ι G : Type*} [AddCommGroup G]
    (p : GroupPolynomial ι G) : GroupPolynomial ι G :=
  ⟨p.terms.map (fun t => (-t.1, t.2))⟩

lemma groupPolynomialAdd_hasDegreeAtMost {ι G : Type*} [AddCommGroup G]
    {d : ℕ} (p q : GroupPolynomial ι G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d) :
    (groupPolynomialAdd p q).HasDegreeAtMost d := by
  intro t ht
  change t ∈ p.terms ++ q.terms at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hp t ht
  · exact hq t ht

lemma groupPolynomialNeg_hasDegreeAtMost {ι G : Type*} [AddCommGroup G]
    {d : ℕ} (p : GroupPolynomial ι G) (hp : p.HasDegreeAtMost d) :
    (groupPolynomialNeg p).HasDegreeAtMost d := by
  intro t ht
  change t ∈ p.terms.map _ at ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact hp u hu

lemma eval_groupPolynomialAdd {n k : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (Fin n) G) (x : Slice n k) :
    GroupPolynomial.eval (groupPolynomialAdd p q) sliceCoordinate x =
      GroupPolynomial.eval p sliceCoordinate x +
        GroupPolynomial.eval q sliceCoordinate x := by
  simp [groupPolynomialAdd, GroupPolynomial.eval]

lemma eval_groupPolynomialNeg {n k : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (x : Slice n k) :
    GroupPolynomial.eval (groupPolynomialNeg p) sliceCoordinate x =
      -GroupPolynomial.eval p sliceCoordinate x := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.map (fun t => (-t.1, t.2))).map
          (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum =
          -(terms.map (fun t =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum
      simp only [List.map_map, Function.comp_def]
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [monomialEval_neg]
          abel

/-- The function on `Slice n k` of the single monomial `c · x_A`: `c` on points containing `A`,
`0` elsewhere. -/
def ars02MonomialFunction {n k : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (A : Finset (Fin n)) : Slice n k → G :=
  fun x => if A ⊆ x.1 then c else 0

lemma ars02MonomialFunction_liftSlice {n k : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (A : Finset (Fin (n + 1))) (x : Slice n k) :
    ars02MonomialFunction c A (liftSlice x) =
      if 0 ∈ A then 0 else ars02MonomialFunction c (dropHead A) x := by
  by_cases h0 : 0 ∈ A
  · have hnot : ¬ A ⊆ (liftSlice x).1 := by
      intro hsub
      exact zero_not_mem_liftSlice x (hsub h0)
    simp [ars02MonomialFunction, h0, hnot]
  · have hiff : dropHead A ⊆ x.1 ↔ A ⊆ (liftSlice x).1 := by
      rw [← liftHead_dropHead h0, liftHead_subset_liftSlice_iff,
        dropHead_liftHead]
    simp [ars02MonomialFunction, h0, hiff]

lemma ars02MonomialFunction_headSlice {n k : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (A : Finset (Fin (n + 1))) (x : Slice n k) :
    ars02MonomialFunction c A (headSlice x) =
      ars02MonomialFunction c (dropHead A) x := by
  have hiff : dropHead A ⊆ x.1 ↔ A ⊆ (headSlice x).1 := by
    constructor
    · intro h a ha
      by_cases ha0 : a = 0
      · subst a
        exact zero_mem_headSlice x
      · obtain ⟨b, hb⟩ := Fin.exists_succ_eq_of_ne_zero ha0
        have hbA : b ∈ dropHead A := by
          simpa [dropHead, hb] using ha
        have hmem : Fin.succEmb n b ∈ (headSlice x).1 := by
          change Fin.succEmb n b ∈ insert 0 (liftHead x.1)
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, h hbA, rfl⟩)
        simpa [hb] using hmem
    · intro h a ha
      have haA : Fin.succEmb n a ∈ A := by
        simpa [dropHead] using ha
      have hmem : Fin.succEmb n a ∈ (headSlice x).1 := h haA
      have htail : Fin.succEmb n a ∈ liftHead x.1 := by
        rcases Finset.mem_insert.mp hmem with hzero | htail
        · simp at hzero
        · exact htail
      rcases Finset.mem_map.mp htail with ⟨b, hb, hba⟩
      exact (Fin.succEmb n).injective hba ▸ hb
  simp [ars02MonomialFunction, hiff]

lemma ars02Coefficient_add {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (f g : Slice n k → G) :
    ars02Coefficient hkn (fun x => f x + g x) =
      fun S => ars02Coefficient hkn f S + ars02Coefficient hkn g S := by
  let e := Equiv.ofBijective (ars02EvaluationHom (n := n) (k := k) (G := G))
    (ars02EvaluationHom_bijective hkn)
  apply e.injective
  change ars02EvaluationHom (ars02Coefficient hkn (fun x => f x + g x)) =
    ars02EvaluationHom (fun S => ars02Coefficient hkn f S +
      ars02Coefficient hkn g S)
  have hleft : ars02EvaluationHom (ars02Coefficient hkn (fun x => f x + g x)) =
      (fun x => f x + g x) := ars02EvaluationHom_ars02Coefficient hkn _
  rw [hleft]
  change (fun x => f x + g x) =
    ars02EvaluationHom (fun S => e.symm f S + e.symm g S)
  have hright : ars02EvaluationHom (fun S => e.symm f S + e.symm g S) =
      ars02EvaluationHom (e.symm f) + ars02EvaluationHom (e.symm g) := by
    change ars02EvaluationHom (e.symm f + e.symm g) = _
    exact ars02EvaluationHom.map_add (e.symm f) (e.symm g)
  rw [hright]
  funext x
  have hf : ars02EvaluationHom (e.symm f) = f := by
    change e (e.symm f) = f
    exact e.apply_symm_apply _
  have hg : ars02EvaluationHom (e.symm g) = g := by
    change e (e.symm g) = g
    exact e.apply_symm_apply _
  rw [hf, hg]
  rfl

lemma ars02Coefficient_zero {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) :
    ars02Coefficient hkn (fun _ : Slice n k => (0 : G)) = 0 := by
  let e := Equiv.ofBijective (ars02EvaluationHom (n := n) (k := k) (G := G))
    (ars02EvaluationHom_bijective hkn)
  apply e.injective
  change ars02EvaluationHom (ars02Coefficient hkn
      (fun _ : Slice n k => (0 : G))) = ars02EvaluationHom 0
  have hleft := ars02EvaluationHom_ars02Coefficient hkn
    (fun _ : Slice n k => (0 : G))
  rw [hleft]
  funext x
  rw [ars02EvaluationHom_apply]
  simp

/-- The polynomial `∑ a S · x_S` over the ARS02 supports `S` for `Slice n (k + 1)` of size at
most `d`. -/
noncomputable def ars02CrossPolynomial {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (a : ars02Supports n (k + 1) → G) : GroupPolynomial (Fin n) G :=
  ⟨((Finset.univ : Finset (ars02Supports n (k + 1))).filter
      (fun S => S.1.card ≤ d)).toList.map (fun S => (a S, S.1))⟩

lemma ars02CrossPolynomial_hasDegreeAtMost {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (a : ars02Supports n (k + 1) → G) :
    (ars02CrossPolynomial (d := d) a).HasDegreeAtMost d := by
  intro t ht
  change t ∈ ((Finset.univ : Finset (ars02Supports n (k + 1))).filter
    (fun S => S.1.card ≤ d)).toList.map _ at ht
  rcases List.mem_map.mp ht with ⟨S, hS, rfl⟩
  exact Finset.mem_filter.mp (Finset.mem_toList.mp hS) |>.2

lemma eval_ars02CrossPolynomial {n k d r : ℕ} {G : Type*} [AddCommGroup G]
    (a : ars02Supports n (k + 1) → G)
    (ha : ∀ S, d < S.1.card → a S = 0) (x : Slice n r) :
    GroupPolynomial.eval (ars02CrossPolynomial (d := d) a) sliceCoordinate x =
      ars02CrossEvaluation a x := by
  classical
  simp only [ars02CrossPolynomial, GroupPolynomial.eval, ars02CrossEvaluation]
  simp only [List.map_map, Function.comp_def]
  change
    (((Finset.univ : Finset (ars02Supports n (k + 1))).filter
      (fun S => S.1.card ≤ d)).toList.map (fun S =>
        GroupPolynomial.monomialEval sliceCoordinate (a S) S.1 x)).sum = _
  rw [← List.sum_toFinset
    (f := fun S : ars02Supports n (k + 1) =>
      GroupPolynomial.monomialEval sliceCoordinate (a S) S.1 x)
    (Finset.nodup_toList ((Finset.univ : Finset (ars02Supports n (k + 1))).filter
      (fun S => S.1.card ≤ d)))]
  calc
    (∑ S ∈ (((Finset.univ : Finset (ars02Supports n (k + 1))).filter
        (fun S => S.1.card ≤ d)).toList.toFinset),
        GroupPolynomial.monomialEval sliceCoordinate (a S) S.1 x) =
        ∑ S : ars02Supports n (k + 1),
          if S.1.card ≤ d then
            GroupPolynomial.monomialEval sliceCoordinate (a S) S.1 x else 0 := by
      simp only [Finset.toList_toFinset]
      rw [Finset.sum_filter]
    _ = ∑ S : ars02Supports n (k + 1),
          if S.1.card ≤ d then (if S.1 ⊆ x.1 then a S else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [monomialEval_sliceCoordinate]
    _ = ∑ S : ars02Supports n (k + 1),
          if S.1 ⊆ x.1 then a S else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hcard : S.1.card ≤ d
      · simp [hcard]
      · have hzero : a S = 0 := ha S (Nat.lt_of_not_ge hcard)
        simp [hcard, hzero]
    _ = ars02CrossEvaluation a x := rfl

lemma ars02CrossEvaluation_eq_evaluationHom
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (a : ars02Supports n (k + 1) → G) (x : Slice n (k + 1)) :
    ars02CrossEvaluation a x = ars02EvaluationHom a x := by
  classical
  rw [ars02CrossEvaluation, ars02EvaluationHom_apply]

/-- The part of a polynomial on `Fin (n + 1)` divisible by `x_0`, divided by `x_0` and shifted to
`Fin n`; monomials not containing `0` are dropped. -/
noncomputable def headOnlyPolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) : GroupPolynomial (Fin n) G :=
  ⟨p.terms.map (fun t =>
    if 0 ∈ t.2 then (t.1, dropHead t.2) else (0, (∅ : Finset (Fin n))))⟩

lemma hasDegreeAtMost_headOnlyPolynomial {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d) :
    (headOnlyPolynomial p).HasDegreeAtMost (d - 1) := by
  intro t ht
  change t ∈ p.terms.map _ at ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  by_cases h0 : 0 ∈ u.2
  · have hcard := congrArg Finset.card (headSupport_dropHead (S := u.2) h0)
    have hdrop : (dropHead u.2).card + 1 = u.2.card := by
      simpa [headSupport_card] using hcard
    have hu_degree : u.2.card ≤ d := hp u hu
    simp only [h0, ↓reduceIte]
    omega
  · simp [h0]

lemma eval_headOnlyPolynomial {n k : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (x : Slice n k) :
    GroupPolynomial.eval (headOnlyPolynomial p) sliceCoordinate x =
      GroupPolynomial.eval (headPolynomial p) sliceCoordinate x -
        GroupPolynomial.eval (noHeadPolynomial p) sliceCoordinate x := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.map (fun t =>
          if 0 ∈ t.2 then (t.1, dropHead t.2) else
            (0, (∅ : Finset (Fin n))))).map
          (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum =
          ((terms.map (fun t => (t.1, dropHead t.2))).map
            (fun t : G × Finset (Fin n) =>
              GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum -
            ((terms.map (fun t =>
              (if 0 ∈ t.2 then (0, (∅ : Finset (Fin n))) else
                (t.1, dropHead t.2)))).map
              (fun t : G × Finset (Fin n) =>
                GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          rcases t with ⟨c, S⟩
          by_cases h0 : 0 ∈ S
          · simp [h0, monomialEval_sliceCoordinate]; abel
          · simp [h0, monomialEval_sliceCoordinate]

lemma eval_headOnlyPolynomial_zero_of_degree_zero
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost 0)
    (x : Slice n k) :
    GroupPolynomial.eval (headOnlyPolynomial p) sliceCoordinate x = 0 := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.map (fun t =>
          if 0 ∈ t.2 then (t.1, dropHead t.2) else
            (0, (∅ : Finset (Fin n)) ))).map
          (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum = 0
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases t with ⟨c, S⟩
          have hp_tail : ({ terms := ts } : GroupPolynomial (Fin (n + 1)) G).HasDegreeAtMost 0 := by
            intro u hu
            exact hp u (by simp [hu])
          rw [ih hp_tail]
          have hcard : S.card = 0 := by
            apply Nat.eq_zero_of_le_zero
            exact hp (c, S) (by simp)
          have h0 : 0 ∉ S := by
            intro h
            have : 0 < S.card := Finset.card_pos.mpr ⟨0, h⟩
            omega
          simp [h0, GroupPolynomial.monomialEval]

lemma eval_groupPolynomial_degree_zero_eq
    {n r s : ℕ} {G : Type*} [AddCommGroup G]
    (q : GroupPolynomial (Fin n) G) (hq : q.HasDegreeAtMost 0)
    (x : Slice n r) (y : Slice n s) :
    GroupPolynomial.eval q sliceCoordinate x =
      GroupPolynomial.eval q sliceCoordinate y := by
  cases q with
  | mk terms =>
      change
        (terms.map (fun t : G × Finset (Fin n) =>
          GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)).sum =
          (terms.map (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 y)).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          have hq_tail :
              ({ terms := ts } : GroupPolynomial (Fin n) G).HasDegreeAtMost 0 := by
            intro u hu
            exact hq u (by simp [hu])
          rw [ih hq_tail]
          rcases t with ⟨c, S⟩
          have hS : S.card = 0 := by
            apply Nat.eq_zero_of_le_zero
            exact hq (c, S) (by simp)
          have hS' : S = ∅ := Finset.card_eq_zero.mp hS
          simp [hS', GroupPolynomial.monomialEval]

lemma johnson_graph_connected_addCommGroup
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G)
    (h_adj : ∀ S : Slice n k, ∀ a b : Fin n,
      ∀ (ha : a ∈ (S : Finset _)) (hb : b ∉ (S : Finset _)),
      f S = f (Slice.swap S a ha b hb)) :
    ∀ S T : Slice n k, f S = f T := by
  intro S T
  induction h_ind : Slice.Fourier.sliceSymmDiff S T using Nat.strong_induction_on generalizing S T with
  | _ d ih =>
    by_cases hST : S = T
    · rw [hST]
    · have h_pos : 0 < d := by
        rw [← h_ind]
        exact Slice.Fourier.sliceSymmDiff_pos_of_ne S T hST
      obtain ⟨a, b, ha_S, ha_not_T, hb_not_S, hb_T⟩ :=
        Slice.Fourier.exists_swap_elements S T (by rw [h_ind]; exact h_pos)
      let S' := Slice.swap S a ha_S b hb_not_S
      have hf_step : f S = f S' := h_adj S a b ha_S hb_not_S
      have h_lt : Slice.Fourier.sliceSymmDiff S' T < d := by
        rw [← h_ind]
        exact Slice.Fourier.sliceSymmDiff_step S T a b ha_S ha_not_T hb_not_S hb_T
      have hf_ih : f S' = f T := ih _ h_lt S' T rfl
      rw [hf_step, hf_ih]

/-- The value of a polynomial at the point of the cube with support `X`, without fixing `|X|`. -/
noncomputable def evalOnFinset {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (X : Finset (Fin n)) : G :=
  (p.terms.map (fun t => if t.2 ⊆ X then t.1 else 0)).sum

lemma evalOnFinset_eq_eval_slice {n r : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (X : Finset (Fin n)) (hX : X.card = r) :
    evalOnFinset p X =
      GroupPolynomial.eval p sliceCoordinate ⟨X, hX⟩ := by
  classical
  cases p with
  | mk terms =>
      simp only [evalOnFinset, GroupPolynomial.eval, monomialEval_sliceCoordinate]

lemma evalOnFinset_degree_one_swap_diff
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost 1)
    (A : Finset (Fin n)) (a b : Fin n)
    (ha : a ∉ A) (hb : b ∉ A) (hab : a ≠ b) :
    evalOnFinset p (A ∪ {a}) - evalOnFinset p (A ∪ {b}) =
      evalOnFinset p {a} - evalOnFinset p {b} := by
  classical
  cases p with
  | mk terms =>
      change
        (terms.map (fun t => if t.2 ⊆ A ∪ {a} then t.1 else 0)).sum -
            (terms.map (fun t => if t.2 ⊆ A ∪ {b} then t.1 else 0)).sum =
          (terms.map (fun t => if t.2 ⊆ {a} then t.1 else 0)).sum -
            (terms.map (fun t => if t.2 ⊆ {b} then t.1 else 0)).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp_tail : ({ terms := ts } : GroupPolynomial (Fin n) G).HasDegreeAtMost 1 := by
            intro u hu
            exact hp u (by simp [hu])
          rcases t with ⟨c, S⟩
          have hS_card : S.card ≤ 1 := hp (c, S) (by simp)
          have hterm :
              (if S ⊆ A ∪ {a} then c else 0) -
                  (if S ⊆ A ∪ {b} then c else 0) =
                (if S ⊆ {a} then c else 0) -
                  (if S ⊆ {b} then c else 0) := by
            by_cases hS0 : S = ∅
            · subst S
              simp
            · have hS_pos : 0 < S.card :=
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
              have hS_one : S.card = 1 := by omega
              obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hS_one
              subst S
              by_cases hveqa : v = a
              · subst v
                simp [ha, hab]
              · by_cases hveqb : v = b
                · subst v
                  simp [hb, hveqa]
                · simp [hveqa, hveqb]
          have htail := ih hp_tail
          calc
            (if S ⊆ A ∪ {a} then c else 0) +
                (List.map (fun t => if t.2 ⊆ A ∪ {a} then t.1 else 0) ts).sum -
                ((if S ⊆ A ∪ {b} then c else 0) +
                  (List.map (fun t => if t.2 ⊆ A ∪ {b} then t.1 else 0) ts).sum) =
                ((if S ⊆ A ∪ {a} then c else 0) -
                  (if S ⊆ A ∪ {b} then c else 0)) +
                  ((List.map (fun t => if t.2 ⊆ A ∪ {a} then t.1 else 0) ts).sum -
                    (List.map (fun t => if t.2 ⊆ A ∪ {b} then t.1 else 0) ts).sum) := by
              abel
            _ = ((if S ⊆ {a} then c else 0) -
                  (if S ⊆ {b} then c else 0)) +
                  ((List.map (fun t => if t.2 ⊆ A ∪ {a} then t.1 else 0) ts).sum -
                    (List.map (fun t => if t.2 ⊆ A ∪ {b} then t.1 else 0) ts).sum) := by
              rw [hterm]
            _ = (if S ⊆ {a} then c else 0) +
                  (List.map (fun t => if t.2 ⊆ {a} then t.1 else 0) ts).sum -
                ((if S ⊆ {b} then c else 0) +
                  (List.map (fun t => if t.2 ⊆ {b} then t.1 else 0) ts).sum) := by
              rw [htail]
              abel

lemma ars02AdjacentSliceDegreeDrop_degree_one
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hk : 0 < k) (hhalf : 2 * (k + 1) ≤ n + 1)
    (q : GroupPolynomial (Fin n) G) (hq : q.HasDegreeAtMost 1)
    (hq_zero : ∀ y : Slice n (k + 1),
      GroupPolynomial.eval q sliceCoordinate y = 0) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate 0
        (fun x : Slice n k => GroupPolynomial.eval q sliceCoordinate x) := by
  have hkn : k + 1 ≤ n := by omega
  let f : Slice n k → G := fun x => GroupPolynomial.eval q sliceCoordinate x
  have h_adj : ∀ S : Slice n k, ∀ a b : Fin n,
      ∀ (ha : a ∈ (S : Finset _)) (hb : b ∉ (S : Finset _)),
      f S = f (Slice.swap S a ha b hb) := by
    intro S a b ha hb
    have hab : a ≠ b := by
      intro hab
      subst b
      exact hb ha
    have hcard_union : (S.1 ∪ {b}).card = k + 1 := by
      rw [Finset.card_union_of_disjoint (by simp [hb])]
      simp [S.2]
    have hcard_lt : (S.1 ∪ {b}).card < n := by
      rw [hcard_union]
      omega
    have hcomp_pos : 0 < ((Finset.univ : Finset (Fin n)) \ (S.1 ∪ {b})).card := by
      rw [Finset.card_sdiff]
      simp only [Finset.card_univ, Finset.inter_univ]
      exact Nat.sub_pos_iff_lt.mpr (by simpa using hcard_lt)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcomp_pos
    have hc_not : c ∉ S.1 ∪ {b} := (Finset.mem_sdiff.mp hc).2
    have hcS : c ∉ S.1 := by
      intro hcS
      exact hc_not (Finset.mem_union_left _ hcS)
    have hcb : c ≠ b := by
      intro hcb
      subst c
      exact hc_not (Finset.mem_union_right _ (by simp))
    let R : Finset (Fin n) := S.1.erase a ∪ {c}
    have hca : a ∉ S.1.erase a := by simp
    have hca' : a ≠ c := by
      intro hac
      subst c
      exact hcS ha
    have hRcard : R.card = k := by
      dsimp [R]
      rw [Finset.card_union_of_disjoint (by simp [hcS])]
      simp [Finset.card_erase_of_mem ha, S.2]
      omega
    have haR : a ∉ R := by simp [R, hca']
    have hbR : b ∉ R := by
      intro hbR
      rcases Finset.mem_union.mp (show b ∈ S.1.erase a ∪ {c} from hbR) with hb_erase | hbc
      · exact hb (Finset.mem_of_mem_erase hb_erase)
      · have hbc' : b = c := by simpa using hbc
        exact hcb hbc'.symm
    have hRA : R ∪ {a} = S.1 ∪ {c} := by
      ext v
      simp [R, ha]
    have hswap : (Slice.swap S a ha b hb).1 = S.1.erase a ∪ {b} := by
      simp [Slice.swap]
    have hRB : R ∪ {b} = (Slice.swap S a ha b hb).1 ∪ {c} := by
      rw [hswap]
      ext v
      simp [R, Finset.mem_erase]
      aesop
    have hcard_sc : (S.1 ∪ {c}).card = k + 1 := by
      rw [Finset.card_union_of_disjoint (by simp [hcS])]
      simp [S.2]
    let hupperA : Slice n (k + 1) := ⟨S.1 ∪ {c}, hcard_sc⟩
    have hswap_card : (Slice.swap S a ha b hb).1.card = k :=
      (Slice.swap S a ha b hb).2
    have hc_swap : c ∉ (Slice.swap S a ha b hb).1 := by
      rw [hswap]
      simp [hcS, hcb]
    have hcard_swapc : ((Slice.swap S a ha b hb).1 ∪ {c}).card = k + 1 := by
      rw [Finset.card_union_of_disjoint (by simp [hc_swap])]
      simp [hswap_card]
    let hupperB : Slice n (k + 1) :=
      ⟨(Slice.swap S a ha b hb).1 ∪ {c}, hcard_swapc⟩
    have hsingleton :
        evalOnFinset q {a} - evalOnFinset q {b} = 0 := by
      have hdiff := evalOnFinset_degree_one_swap_diff q hq R a b haR hbR hab
      rw [hRA, hRB] at hdiff
      have hA0 : evalOnFinset q (S.1 ∪ {c}) = 0 := by
        rw [evalOnFinset_eq_eval_slice q (S.1 ∪ {c}) hcard_sc]
        exact hq_zero hupperA
      have hB0 : evalOnFinset q ((Slice.swap S a ha b hb).1 ∪ {c}) = 0 := by
        rw [evalOnFinset_eq_eval_slice q _ hcard_swapc]
        exact hq_zero hupperB
      rw [hA0, hB0] at hdiff
      simpa using hdiff.symm
    have hdiff := evalOnFinset_degree_one_swap_diff q hq (S.1.erase a) a b hca (by
      simp [hb]) hab
    have hS_union : S.1.erase a ∪ {a} = S.1 := Finset.erase_union_eq a S.1 ha
    rw [hS_union] at hdiff
    have hdiff' : evalOnFinset q S.1 -
        evalOnFinset q (Slice.swap S a ha b hb).1 =
          evalOnFinset q {a} - evalOnFinset q {b} := by
      rw [hswap]
      exact hdiff
    rw [hsingleton] at hdiff'
    have hzero : evalOnFinset q S.1 -
        evalOnFinset q (Slice.swap S a ha b hb).1 = 0 := hdiff'
    have hzero' := sub_eq_zero.mp hzero
    calc
      f S = evalOnFinset q S.1 := (evalOnFinset_eq_eval_slice q S.1 S.2).symm
      _ = evalOnFinset q (Slice.swap S a ha b hb).1 := hzero'
      _ = f (Slice.swap S a ha b hb) :=
        by simpa [f] using
          (evalOnFinset_eq_eval_slice q (Slice.swap S a ha b hb).1
            (Slice.swap S a ha b hb).2)
  have hconst : ∀ S T : Slice n k, f S = f T :=
    johnson_graph_connected_addCommGroup f h_adj
  let x0 : Slice n k := Classical.choice (Fintype.card_pos_iff.mp (card_slice_pos (by omega)))
  let p : GroupPolynomial (Fin n) G := ⟨[(f x0, ∅)]⟩
  refine ⟨p, ?_, ?_⟩
  · intro t ht
    change t ∈ [(f x0, ∅)] at ht
    rcases List.mem_singleton.mp ht with rfl
    simp
  · intro x
    calc
      GroupPolynomial.eval p sliceCoordinate x = f x0 := by
        simp [p, f, GroupPolynomial.eval, GroupPolynomial.monomialEval]
      _ = f x := hconst x0 x

/-- Given the increasing enumeration of a `d`-set `S` and a map `right : Fin d → Fin n`, the set
obtained by replacing the `i`-th element of `S` by `right i` for each `i ∈ U`. -/
noncomputable def selectedSupport {n d : ℕ} (S : Finset (Fin n))
    (hS : S.card = d) (right : Fin d → Fin n) (U : Finset (Fin d)) : Finset (Fin n) :=
  Finset.univ.image (fun i => if i ∈ U then right i else S.orderEmbOfFin hS i)

lemma selectedSupport_injective {n d : ℕ} (S : Finset (Fin n))
    (hS : S.card = d) (right : Fin d → Fin n) (hright : Function.Injective right)
    (hright_mem : ∀ i, right i ∉ S) (U : Finset (Fin d)) :
    Function.Injective (fun i => if i ∈ U then right i else S.orderEmbOfFin hS i) := by
  intro i j hij
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
  · simpa [hi, hj] using hright (by simpa [hi, hj] using hij)
  · exfalso
    have hij' : right i = S.orderEmbOfFin hS j := by simpa [hi, hj] using hij
    have hmem : right i ∈ S := by
      rw [hij']
      exact Finset.orderEmbOfFin_mem (s := S) (h := hS) j
    exact hright_mem i hmem
  · exfalso
    have hij' : S.orderEmbOfFin hS i = right j := by simpa [hi, hj] using hij
    have hmem : right j ∈ S := by
      rw [← hij']
      exact Finset.orderEmbOfFin_mem (s := S) (h := hS) i
    exact hright_mem j hmem
  · exact (S.orderEmbOfFin hS).injective (by simpa [hi, hj] using hij)

lemma selectedSupport_card {n d : ℕ} (S : Finset (Fin n))
    (hS : S.card = d) (right : Fin d → Fin n) (hright : Function.Injective right)
    (hright_mem : ∀ i, right i ∉ S) (U : Finset (Fin d)) :
    (selectedSupport S hS right U).card = d := by
  rw [selectedSupport, Finset.card_image_of_injective _
    (selectedSupport_injective S hS right hright hright_mem U)]
  simp

lemma selectedSupport_subset {n d : ℕ} (S : Finset (Fin n))
    (hS : S.card = d) (right : Fin d → Fin n) (U : Finset (Fin d)) :
    selectedSupport S hS right U ⊆ S ∪ Finset.univ.image right := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  by_cases hUi : i ∈ U
  · exact Finset.mem_union_right S (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hUi]⟩)
  · apply Finset.mem_union_left
    simp [hUi]

lemma selectedSupport_finsetLexLt {n : ℕ} (S : Finset (Fin n))
    (p : OrderedPartialMatching n S)
    (U : Finset (Fin S.card)) (hU : U.Nonempty) :
    Slice.Fourier.finsetLexLt S (selectedSupport S rfl p.right U) := by
  classical
  have hright_mem : ∀ i, p.right i ∉ S := by
    intro i
    simpa using p.right_mem_compl i
  have hright_inj : Function.Injective p.right := p.right_injective
  have hcard : (selectedSupport S rfl p.right U).card = S.card :=
    selectedSupport_card S rfl p.right hright_inj hright_mem U
  have hright_selected : ∀ i : Fin S.card, i ∈ U →
      p.right i ∈ selectedSupport S rfl p.right U := by
    intro i hi
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hi]
  let i₀ : Fin S.card := U.min' hU
  have hi₀U : i₀ ∈ U := Finset.min'_mem U hU
  have hleft_mem : S.orderEmbOfFin rfl i₀ ∈ S :=
    Finset.orderEmbOfFin_mem (s := S) (h := rfl) i₀
  have hleft_not_selected : S.orderEmbOfFin rfl i₀ ∉
      selectedSupport S rfl p.right U := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    by_cases hjU : j ∈ U
    · have : p.right j = S.orderEmbOfFin rfl i₀ := by simpa [hjU] using hjeq
      exact hright_mem j (this ▸ hleft_mem)
    · have : S.orderEmbOfFin rfl j = S.orderEmbOfFin rfl i₀ := by
        simpa [hjU] using hjeq
      have : j = i₀ := (S.orderEmbOfFin rfl).injective this
      exact hjU (this ▸ hi₀U)
  have hne : S ≠ selectedSupport S rfl p.right U := by
    intro heq
    exact hleft_not_selected (heq ▸ hleft_mem)
  rcases Slice.Fourier.finsetLexLt_or_gt_of_ne hne with hST | hTS
  · exact hST
  · obtain ⟨a, haT, haS, hsmall⟩ :=
      Slice.Fourier.finsetLexLt_witness hcard rfl hTS
    rcases Finset.mem_image.mp haT with ⟨l, hl, hla⟩
    by_cases hlU : l ∈ U
    · have ha_right : a = p.right l := by simpa [hlU] using hla.symm
      have hleft_not_T : S.orderEmbOfFin rfl l ∉
          selectedSupport S rfl p.right U := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
        by_cases hjU : j ∈ U
        · have hcross : p.right j = S.orderEmbOfFin rfl l := by
            simpa [hjU] using hjeq
          exact hright_mem j (hcross ▸
            Finset.orderEmbOfFin_mem (s := S) (h := rfl) l)
        · have hleft_eq : S.orderEmbOfFin rfl j = S.orderEmbOfFin rfl l := by
            simpa [hjU] using hjeq
          have hjl : j = l := (S.orderEmbOfFin rfl).injective hleft_eq
          exact hjU (hjl ▸ hlU)
      have hleft_sdiff : S.orderEmbOfFin rfl l ∈
          S \ selectedSupport S rfl p.right U :=
        Finset.mem_sdiff.mpr ⟨Finset.orderEmbOfFin_mem (s := S) (h := rfl) l,
          hleft_not_T⟩
      have hlt := hsmall _ hleft_sdiff
      rw [ha_right] at hlt
      exact (Nat.lt_asymm hlt (p.ordered l)).elim
    · have ha_left : a = S.orderEmbOfFin rfl l := by simpa [hlU] using hla.symm
      exact (haS (ha_left ▸ Finset.orderEmbOfFin_mem (s := S) (h := rfl) l)).elim

lemma signed_powerset_cancel_of_insert_invariant
    {α G : Type*} [DecidableEq α] [AddCommGroup G]
    (V : Finset α) (i : α) (hi : i ∉ V) (f : Finset α → G)
    (hinv : ∀ U ∈ V.powerset, f U = f (insert i U)) :
    (insert i V).powerset.sum (fun U => ((-1 : ℤ) ^ U.card) • f U) = 0 := by
  rw [Finset.sum_powerset_insert hi]
  have hsum : V.powerset.sum (fun U => ((-1 : ℤ) ^ (insert i U).card) •
      f (insert i U)) = -V.powerset.sum (fun U => ((-1 : ℤ) ^ U.card) • f U) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    rw [Finset.card_insert_of_notMem
      (Finset.notMem_of_mem_powerset_of_notMem hU hi), hinv U hU]
    simp [pow_succ]
  rw [hsum]
  abel

lemma exists_uncovered_pair {n d : ℕ} (left right : Fin d → Fin n)
    (hleft : Function.Injective left) (hright : Function.Injective right)
    (hcross : ∀ i j, left i ≠ right j) (A : Finset (Fin n))
    (hA : A.card < d) :
    ∃ i, left i ∉ A ∧ right i ∉ A := by
  classical
  let touched : Finset (Fin d) := Finset.univ.filter
    (fun i => left i ∈ A ∨ right i ∈ A)
  let endpoint : Fin d → Fin n := fun i => if left i ∈ A then left i else right i
  have hendpoint_mem : ∀ i ∈ touched, endpoint i ∈ A := by
    intro i hi
    by_cases hleft_i : left i ∈ A
    · have heq : endpoint i = left i := by simp [endpoint, hleft_i]
      rw [heq]
      exact hleft_i
    · have hright_i : right i ∈ A := (Finset.mem_filter.mp hi).2.resolve_left hleft_i
      have heq : endpoint i = right i := by simp [endpoint, hleft_i]
      rw [heq]
      exact hright_i
  have hendpoint_inj : Set.InjOn endpoint (↑touched : Set (Fin d)) := by
    intro i hi j hj hij
    by_cases hleft_i : left i ∈ A <;> by_cases hleft_j : left j ∈ A
    · exact hleft (by simpa [endpoint, hleft_i, hleft_j] using hij)
    · exfalso
      have hcross' : left i = right j := by simpa [endpoint, hleft_i, hleft_j] using hij
      exact hcross i j hcross'
    · exfalso
      have hcross' : right i = left j := by simpa [endpoint, hleft_i, hleft_j] using hij
      exact hcross j i hcross'.symm
    · exact hright (by simpa [endpoint, hleft_i, hleft_j] using hij)
  have htouched_le : touched.card ≤ A.card := by
    calc
      touched.card = (touched.image endpoint).card := by
        symm
        rw [Finset.card_image_iff]
        exact hendpoint_inj
      _ ≤ A.card := Finset.card_le_card (by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact hendpoint_mem i hi)
  by_contra hno
  have htouched_univ : touched = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hnot
    apply hno
    refine ⟨i, ?_, ?_⟩
    · intro hleft_i
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hleft_i⟩)
    · intro hright_i
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hright_i⟩)
  have : d ≤ A.card := by simpa [htouched_univ] using htouched_le
  omega

lemma subset_union_selectedSupport_insert_iff
    {n d : ℕ} (S : Finset (Fin n)) (hS : S.card = d)
    (right : Fin d → Fin n) (R A : Finset (Fin n)) (U : Finset (Fin d))
    (i : Fin d) (hi : i ∉ U)
    (hleft : S.orderEmbOfFin hS i ∉ A) (hright : right i ∉ A) :
    (A ⊆ R ∪ selectedSupport S hS right U) ↔
      A ⊆ R ∪ selectedSupport S hS right (insert i U) := by
  constructor
  · intro hA x hxA
    have htransfer : ∀ {x : Fin n}, x ∈ A →
        x ∈ selectedSupport S hS right U →
        x ∈ selectedSupport S hS right (insert i U) := by
      intro x hxA' hxU
      rcases Finset.mem_image.mp hxU with ⟨j, hj, hxeq⟩
      by_cases hji : j = i
      · subst j
        have : x = S.orderEmbOfFin hS i := by simpa [selectedSupport, hi] using hxeq.symm
        exact (hleft (this ▸ hxA')).elim
      · apply Finset.mem_image.mpr
        refine ⟨j, Finset.mem_univ _, ?_⟩
        simpa [selectedSupport, hji] using hxeq
    rcases Finset.mem_union.mp (hA hxA) with hxR | hxU
    · exact Finset.mem_union_left _ hxR
    · exact Finset.mem_union_right _ (htransfer hxA hxU)
  · intro hA x hxA
    have htransfer : ∀ {x : Fin n}, x ∈ A →
        x ∈ selectedSupport S hS right (insert i U) →
        x ∈ selectedSupport S hS right U := by
      intro x hxA' hxU
      rcases Finset.mem_image.mp hxU with ⟨j, hj, hxeq⟩
      by_cases hji : j = i
      · subst j
        have : x = right i := by simpa [selectedSupport, hi] using hxeq.symm
        exact (hright (this ▸ hxA')).elim
      · apply Finset.mem_image.mpr
        refine ⟨j, Finset.mem_univ _, ?_⟩
        simpa [selectedSupport, hji] using hxeq
    rcases Finset.mem_union.mp (hA hxA) with hxR | hxU
    · exact Finset.mem_union_left _ hxR
    · exact Finset.mem_union_right _ (htransfer hxA hxU)

lemma signed_cube_indicator_zero_of_card_lt
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Finset (Fin n)) (hS : S.card = d) (right : Fin d → Fin n)
    (hright : Function.Injective right) (hright_mem : ∀ i, right i ∉ S)
    (R A : Finset (Fin n)) (g : G) (hA : A.card < d) :
    (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
      ((-1 : ℤ) ^ U.card) •
        (if A ⊆ R ∪ selectedSupport S hS right U then g else 0)) = 0 := by
  classical
  let left : Fin d → Fin n := S.orderEmbOfFin hS
  have hcross : ∀ i j, left i ≠ right j := by
    intro i j hij
    apply hright_mem j
    rw [← hij]
    exact Finset.orderEmbOfFin_mem (s := S) (h := hS) i
  obtain ⟨i, hleft, hright⟩ := exists_uncovered_pair left right
    (S.orderEmbOfFin hS).injective hright hcross A hA
  let V : Finset (Fin d) := Finset.univ.erase i
  have hiV : i ∉ V := by simp [V]
  let f : Finset (Fin d) → G := fun U =>
    if A ⊆ R ∪ selectedSupport S hS right U then g else 0
  have hinv : ∀ U ∈ V.powerset, f U = f (insert i U) := by
    intro U hU
    have hiU : i ∉ U := Finset.notMem_of_mem_powerset_of_notMem hU hiV
    dsimp [f]
    have hiff := subset_union_selectedSupport_insert_iff S hS right R A U i hiU hleft hright
    by_cases hcond : A ⊆ R ∪ selectedSupport S hS right U
    · have hcond' := hiff.mp hcond
      simp [hcond, hcond']
    · have hcond' : ¬ A ⊆ R ∪ selectedSupport S hS right (insert i U) := by
        intro h
        exact hcond (hiff.mpr h)
      simp [hcond, hcond']
  have hcancel := signed_powerset_cancel_of_insert_invariant V i hiV f hinv
  simpa [V, Finset.insert_erase (Finset.mem_univ i), f] using hcancel

lemma signed_cube_extra_coordinate_eq
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Finset (Fin n)) (hS : S.card = d) (right : Fin d → Fin n)
    (hright : Function.Injective right) (hright_mem : ∀ i, right i ∉ S)
    (R A : Finset (Fin n)) (c : Fin n) (g : G)
    (hcR : c ∉ R) (hcS : c ∉ S) (hcRight : ∀ i, right i ≠ c)
    (hA : A.card ≤ d) :
    (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
      ((-1 : ℤ) ^ U.card) •
        (if A ⊆ (R ∪ selectedSupport S hS right U) ∪ {c} then g else 0)) =
      (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
        ((-1 : ℤ) ^ U.card) •
          (if A ⊆ R ∪ selectedSupport S hS right U then g else 0)) := by
  classical
  have hcT : ∀ U : Finset (Fin d),
      c ∉ selectedSupport S hS right U := by
    intro U hc
    rcases Finset.mem_image.mp hc with ⟨i, hi, hceq⟩
    by_cases hiU : i ∈ U
    · have : right i = c := by simpa [selectedSupport, hiU] using hceq
      exact hcRight i this
    · have : S.orderEmbOfFin hS i = c := by simpa [selectedSupport, hiU] using hceq
      exact hcS (this ▸ Finset.orderEmbOfFin_mem (s := S) (h := hS) i)
  by_cases hcA : c ∈ A
  · let B : Finset (Fin n) := A.erase c
    have hApos : 0 < A.card := Finset.card_pos.mpr ⟨c, hcA⟩
    have hBcard : B.card < d := by
      dsimp [B]
      rw [Finset.card_erase_of_mem hcA]
      omega
    have hlower : ∀ U : Finset (Fin d),
        ¬ A ⊆ R ∪ selectedSupport S hS right U := by
      intro U hsub
      have hcu : c ∈ R ∪ selectedSupport S hS right U := hsub hcA
      rcases Finset.mem_union.mp hcu with hR | hT
      · exact hcR hR
      · exact hcT U hT
    have hiff : ∀ U : Finset (Fin d),
        (A ⊆ (R ∪ selectedSupport S hS right U) ∪ {c}) ↔
          B ⊆ R ∪ selectedSupport S hS right U := by
      intro U
      constructor
      · intro hsub x hxB
        have hxA : x ∈ A := Finset.mem_of_mem_erase hxB
        rcases Finset.mem_union.mp (hsub hxA) with hxL | hxc
        · exact hxL
        · have : x = c := Finset.mem_singleton.mp hxc
          exact ((Finset.mem_erase.mp hxB).1 this).elim
      · intro hsub x hxA
        by_cases hxc : x = c
        · subst x
          exact Finset.mem_union_right _ (Finset.mem_singleton_self c)
        · have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxc, hxA⟩
          exact Finset.mem_union_left _ (hsub hxB)
    have htop :
        (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
          ((-1 : ℤ) ^ U.card) •
            (if A ⊆ (R ∪ selectedSupport S hS right U) ∪ {c} then g else 0)) =
          (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
            ((-1 : ℤ) ^ U.card) •
              (if B ⊆ R ∪ selectedSupport S hS right U then g else 0)) := by
      apply Finset.sum_congr rfl
      intro U hU
      have hiffU := hiff U
      by_cases hcond : A ⊆ (R ∪ selectedSupport S hS right U) ∪ {c}
      · have hcond' := hiffU.mp hcond
        rw [ite_eq_left hcond, ite_eq_left hcond']
      · have hcond' : ¬ B ⊆ R ∪ selectedSupport S hS right U := by
          intro h
          exact hcond (hiffU.mpr h)
        rw [ite_eq_right hcond, ite_eq_right hcond']
    have hzero := signed_cube_indicator_zero_of_card_lt S hS right hright
      hright_mem R B g hBcard
    have hbottom :
        (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
          ((-1 : ℤ) ^ U.card) •
            (if A ⊆ R ∪ selectedSupport S hS right U then g else 0)) = 0 := by
      calc
        _ = (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
            ((-1 : ℤ) ^ U.card) • (0 : G)) := by
          apply Finset.sum_congr rfl
          intro U hU
          rw [ite_eq_right (hlower U)]
        _ = 0 := by simp
    rw [htop, hbottom, hzero]
  · apply Finset.sum_congr rfl
    intro U hU
    have hiff :
        (A ⊆ (R ∪ selectedSupport S hS right U) ∪ {c}) ↔
          A ⊆ R ∪ selectedSupport S hS right U := by
      constructor
      · intro hsub x hxA
        rcases Finset.mem_union.mp (hsub hxA) with hxL | hxc
        · exact hxL
        · exact (hcA (Finset.mem_singleton.mp hxc ▸ hxA)).elim
      · intro hsub x hxA
        exact Finset.mem_union_left _ (hsub hxA)
    by_cases hcond : A ⊆ R ∪ selectedSupport S hS right U
    · have hcond' := hiff.mpr hcond
      rw [ite_eq_left hcond', ite_eq_left hcond]
    · have hcond' := fun h => hcond (hiff.mp h)
      rw [ite_eq_right hcond', ite_eq_right hcond]

lemma ars02_top_cube_sum
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (a : ars02Supports n k → G) (S : Finset (Fin n))
    (hS : S ∈ ars02Supports n k) (p : OrderedPartialMatching n S)
    (R : Finset (Fin n)) (hRS : Disjoint S R)
    (hbound : ∀ T : ars02Supports n k, S.card < T.1.card → a T = 0)
    (hmax : ∀ T : ars02Supports n k, T.1.card = S.card →
      Slice.Fourier.finsetLexLt S T.1 → a T = 0) :
    (Finset.univ : Finset (Fin S.card)).powerset.sum (fun U =>
      ((-1 : ℤ) ^ U.card) •
        (∑ T : ars02Supports n k,
          if T.1 ⊆ R ∪ selectedSupport S rfl p.right U then a T else 0)) =
      a ⟨S, hS⟩ := by
  classical
  let S0 : ars02Supports n k := ⟨S, hS⟩
  have hright_mem : ∀ i, p.right i ∉ S := by
    intro i
    simpa using p.right_mem_compl i
  have hselected_card (U : Finset (Fin S.card)) :
      (selectedSupport S rfl p.right U).card = S.card :=
    selectedSupport_card S rfl p.right p.right_injective hright_mem U
  have hselected_empty :
      selectedSupport S rfl p.right (∅ : Finset (Fin S.card)) = S := by
    simp [selectedSupport]
  have hsource : ∀ T : ars02Supports n k,
      (Finset.univ : Finset (Fin S.card)).powerset.sum (fun U =>
        ((-1 : ℤ) ^ U.card) •
          (if T.1 ⊆ R ∪ selectedSupport S rfl p.right U then a T else 0)) =
        (if T = S0 then a T else 0) := by
    intro T
    have hTbound := (mem_ars02Supports_iff T.1).mp T.2 |>.1
    by_cases hTlt : T.1.card < S.card
    · have hzero := signed_cube_indicator_zero_of_card_lt S rfl p.right
        p.right_injective hright_mem R T.1 (a T) hTlt
      have hTS : T ≠ S0 := by
        intro h
        have hcard : T.1.card = S.card := by
          simpa [S0] using congrArg (fun X : ars02Supports n k => X.1.card) h
        omega
      simpa [hTS] using hzero
    · by_cases hTgt : S.card < T.1.card
      · have hsum :
            (Finset.univ : Finset (Fin S.card)).powerset.sum (fun U =>
              ((-1 : ℤ) ^ U.card) •
                (if T.1 ⊆ R ∪ selectedSupport S rfl p.right U then a T else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro U hU
          simp [hbound T hTgt]
        have hTS : T ≠ S0 := by
          intro h
          have hcard : T.1.card = S.card := by
            simpa [S0] using congrArg (fun X : ars02Supports n k => X.1.card) h
          omega
        calc
          _ = 0 := hsum
          _ = if T = S0 then a T else 0 := by simp [hTS]
      · have hTcard : T.1.card = S.card := by omega
        by_cases hTR : Disjoint T.1 R
        · by_cases hTS : T = S0
          · have hterm_nonempty : ∀ U ∈
                (Finset.univ : Finset (Fin S.card)).powerset,
                U ≠ ∅ →
                ((-1 : ℤ) ^ U.card) •
                  (if T.1 ⊆ R ∪ selectedSupport S rfl p.right U then a T else 0) = 0 := by
              intro U hU hUne
              by_cases hsub : T.1 ⊆ R ∪ selectedSupport S rfl p.right U
              · have hsub' : T.1 ⊆ selectedSupport S rfl p.right U := by
                  intro x hxT
                  rcases Finset.mem_union.mp (hsub hxT) with hxR | hxSel
                  · exact (Finset.disjoint_left.mp hTR hxT hxR).elim
                  · exact hxSel
                have hEq : T.1 = selectedSupport S rfl p.right U :=
                  Finset.eq_of_subset_of_card_le hsub' (by
                    rw [hselected_card U, hTcard])
                have hlex := selectedSupport_finsetLexLt S p U
                  (Finset.nonempty_of_ne_empty hUne)
                rw [← hEq] at hlex
                have hTval : T.1 = S := by
                  simpa [S0] using congrArg Subtype.val hTS
                rw [hTval] at hlex
                exact (Slice.Fourier.finsetLexLt_irrefl S hlex).elim
              · simp [hsub]
            have hsingle := Finset.sum_eq_single (∅ : Finset (Fin S.card))
              hterm_nonempty (by simp)
            have hcond_empty : T.1 ⊆ R ∪ selectedSupport S rfl p.right ∅ := by
              rw [hselected_empty]
              intro x hxT
              have hxS : x ∈ S := by simpa [hTS] using hxT
              exact Finset.mem_union_right _ hxS
            rw [ite_eq_left hcond_empty] at hsingle
            simpa [hTS] using hsingle
          · have hterm_empty :
                ((-1 : ℤ) ^ (∅ : Finset (Fin S.card)).card) •
                  (if T.1 ⊆ R ∪ selectedSupport S rfl p.right ∅ then a T else 0) = 0 := by
              have hsub : ¬ T.1 ⊆ R ∪ selectedSupport S rfl p.right ∅ := by
                intro hsub
                have hsub' : T.1 ⊆ S := by
                  intro x hxT
                  have hxUnion := hsub hxT
                  rw [hselected_empty] at hxUnion
                  rcases Finset.mem_union.mp hxUnion with hxR | hxS
                  · exact (Finset.disjoint_left.mp hTR hxT hxR).elim
                  · exact hxS
                have hEq : T.1 = S := Finset.eq_of_subset_of_card_le hsub' (by
                simp [hTcard])
                exact hTS (Subtype.ext hEq)
              simp [hsub]
            have hterm_nonempty : ∀ U ∈
                (Finset.univ : Finset (Fin S.card)).powerset,
                U ≠ ∅ →
                ((-1 : ℤ) ^ U.card) •
                  (if T.1 ⊆ R ∪ selectedSupport S rfl p.right U then a T else 0) = 0 := by
              intro U hU hUne
              by_cases hsub : T.1 ⊆ R ∪ selectedSupport S rfl p.right U
              · have hsub' : T.1 ⊆ selectedSupport S rfl p.right U := by
                  intro x hxT
                  rcases Finset.mem_union.mp (hsub hxT) with hxR | hxSel
                  · exact (Finset.disjoint_left.mp hTR hxT hxR).elim
                  · exact hxSel
                have hEq : T.1 = selectedSupport S rfl p.right U :=
                  Finset.eq_of_subset_of_card_le hsub' (by
                    rw [hselected_card U, hTcard])
                have hlex' := selectedSupport_finsetLexLt S p U
                  (Finset.nonempty_of_ne_empty hUne)
                rw [← hEq] at hlex'
                have haT : a T = 0 := hmax T hTcard hlex'
                simp [hsub, haT]
              · simp [hsub]
            have hsingle := Finset.sum_eq_single (∅ : Finset (Fin S.card))
              hterm_nonempty (by simp)
            have hz := hsingle.trans hterm_empty
            simpa [hTS] using hz
        · have hTS : T ≠ S0 := by
            intro h
            apply hTR
            rw [h]
            exact hRS
          have hinter : (T.1 ∩ R).Nonempty := by
            rcases Finset.not_disjoint_iff.mp hTR with ⟨x, hxT, hxR⟩
            exact ⟨x, Finset.mem_inter.mpr ⟨hxT, hxR⟩⟩
          let B := T.1 \ R
          have hBcard : B.card < S.card := by
            have hcards := Finset.card_sdiff_add_card_inter T.1 R
            have hintercard : 0 < (T.1 ∩ R).card := Finset.card_pos.mpr hinter
            dsimp [B]
            omega
          have hiff : ∀ U : Finset (Fin S.card),
              T.1 ⊆ R ∪ selectedSupport S rfl p.right U ↔
                B ⊆ selectedSupport S rfl p.right U := by
            intro U
            constructor
            · intro hsub x hxB
              rcases Finset.mem_sdiff.mp hxB with ⟨hxT, hxR⟩
              rcases Finset.mem_union.mp (hsub hxT) with hxR' | hxSel
              · exact (hxR hxR').elim
              · exact hxSel
            · intro hsub x hxT
              by_cases hxR : x ∈ R
              · exact Finset.mem_union_left _ hxR
              · exact Finset.mem_union_right _
                  (hsub (Finset.mem_sdiff.mpr ⟨hxT, hxR⟩))
          have hzero := signed_cube_indicator_zero_of_card_lt S rfl p.right
            p.right_injective hright_mem ∅ B (a T) hBcard
          have hzero' :
              (Finset.univ : Finset (Fin S.card)).powerset.sum (fun U =>
                ((-1 : ℤ) ^ U.card) •
                  (if T.1 ⊆ R ∪ selectedSupport S rfl p.right U then a T else 0)) = 0 := by
            calc
              _ = (Finset.univ : Finset (Fin S.card)).powerset.sum (fun U =>
                  ((-1 : ℤ) ^ U.card) •
                    (if B ⊆ selectedSupport S rfl p.right U then a T else 0)) := by
                apply Finset.sum_congr rfl
                intro U hU
                have hiffU := hiff U
                by_cases hcond : T.1 ⊆ R ∪ selectedSupport S rfl p.right U
                · rw [ite_eq_left hcond, ite_eq_left (hiffU.mp hcond)]
                · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiffU.mpr h))]
              _ = 0 := by simpa using hzero
          simpa [hTS] using hzero'
  calc
    _ = (Finset.univ : Finset (Fin S.card)).powerset.sum (fun U =>
        ∑ T : ars02Supports n k,
          ((-1 : ℤ) ^ U.card) •
            (if T.1 ⊆ R ∪ selectedSupport S rfl p.right U then a T else 0)) := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [Finset.smul_sum]
    _ = (Finset.univ : Finset (ars02Supports n k)).sum (fun T =>
        (Finset.univ : Finset (Fin S.card)).powerset.sum (fun U =>
            ((-1 : ℤ) ^ U.card) •
              (if T.1 ⊆ R ∪ selectedSupport S rfl p.right U then a T else 0))) := by
      rw [Finset.sum_comm]
    _ = (Finset.univ : Finset (ars02Supports n k)).sum
        (fun T => if T = S0 then a T else 0) := by
      apply Finset.sum_congr rfl
      intro T hT
      exact hsource T
    _ = a S0 := by simp [S0]

lemma exists_ars02_cube_geometry
    {n k : ℕ} (S : Finset (Fin n)) (hS : S ∈ ars02Supports n k)
    (p : OrderedPartialMatching n S) (hkn : k + 1 ≤ n)
    (hsmall : S.card - 1 < min (k + 1) (n - (k + 1))) :
    ∃ R : Finset (Fin n), ∃ c : Fin n,
      R.card = k - S.card ∧
      Disjoint R S ∧
      Disjoint R (Finset.univ.image p.right) ∧
      c ∉ R ∧ c ∉ S ∧ (∀ i, p.right i ≠ c) ∧
      ∀ U : Finset (Fin S.card),
        (R ∪ selectedSupport S rfl p.right U).card = k ∧
          ((R ∪ selectedSupport S rfl p.right U) ∪ {c}).card = k + 1 := by
  classical
  let rightRange : Finset (Fin n) := Finset.univ.image p.right
  have hrightRange_card : rightRange.card = S.card := by
    dsimp [rightRange]
    rw [Finset.card_image_of_injective _ p.right_injective]
    simp
  have hdisj : Disjoint S rightRange := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    rcases Finset.mem_image.mp hxR with ⟨i, hi, rfl⟩
    exact (Finset.mem_compl.mp (p.right_mem_compl i)) hxS
  let used : Finset (Fin n) := S ∪ rightRange
  have hused_card : used.card = 2 * S.card := by
    dsimp [used]
    rw [Finset.card_union_of_disjoint hdisj, hrightRange_card]
    omega
  let free : Finset (Fin n) := Finset.univ \ used
  have hfree_card : free.card = n - 2 * S.card := by
    dsimp [free]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hused_card]
    simp only [Finset.card_univ, Fintype.card_fin]
  have hSbound : S.card ≤ min k (n - k) := (mem_ars02Supports_iff S).mp hS |>.1
  have hneed : k - S.card ≤ free.card := by
    rw [hfree_card]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hneed
  have hRdisjS : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro x hxR hxS
    exact (Finset.mem_sdiff.mp (hRsub hxR)).2
      (Finset.mem_union_left rightRange hxS)
  have hRdisjRight : Disjoint R rightRange := by
    rw [Finset.disjoint_left]
    intro x hxR hxRight
    exact (Finset.mem_sdiff.mp (hRsub hxR)).2
      (Finset.mem_union_right S hxRight)
  let available : Finset (Fin n) := free \ R
  have havailable_card : available.card = n - k - S.card := by
    dsimp [available]
    rw [Finset.card_sdiff_of_subset hRsub, hfree_card, hRcard]
    omega
  have havailable_pos : 0 < available.card := by
    rw [havailable_card]
    omega
  obtain ⟨c, hcavailable⟩ := Finset.card_pos.mp havailable_pos
  have hcfree : c ∈ free := (Finset.mem_sdiff.mp hcavailable).1
  have hcR : c ∉ R := (Finset.mem_sdiff.mp hcavailable).2
  have hcused : c ∉ used := (Finset.mem_sdiff.mp hcfree).2
  have hcS : c ∉ S := by
    intro hc
    exact hcused (Finset.mem_union_left rightRange hc)
  have hcRight : ∀ i, p.right i ≠ c := by
    intro i hEq
    apply hcused
    apply Finset.mem_union_right S
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, hEq⟩
  have hRselected : ∀ U : Finset (Fin S.card),
      Disjoint R (selectedSupport S rfl p.right U) := by
    intro U
    rw [Finset.disjoint_left]
    intro x hxR hxSelected
    have hxUsed : x ∈ used := by
      change x ∈ S ∪ rightRange
      exact (selectedSupport_subset S rfl p.right U) hxSelected
    exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxUsed
  have hSelectedCard (U : Finset (Fin S.card)) :
      (selectedSupport S rfl p.right U).card = S.card :=
    selectedSupport_card S rfl p.right p.right_injective (by
      intro i
      simpa using p.right_mem_compl i) U
  refine ⟨R, c, hRcard, hRdisjS, hRdisjRight, hcR, hcS, hcRight, ?_⟩
  intro U
  have hlow : (R ∪ selectedSupport S rfl p.right U).card = k := by
    rw [Finset.card_union_of_disjoint (hRselected U), hRcard, hSelectedCard U]
    omega
  have hcLower : c ∉ R ∪ selectedSupport S rfl p.right U := by
    intro hcLower
    rcases Finset.mem_union.mp hcLower with hcR' | hcSelected
    · exact hcR hcR'
    · apply hcused
      change c ∈ S ∪ rightRange
      exact (selectedSupport_subset S rfl p.right U) hcSelected
  constructor
  · exact hlow
  · rw [Finset.card_union_of_disjoint
      (Finset.disjoint_singleton_right.mpr hcLower), hlow]
    simp

lemma groupPolynomial_cube_extra_coordinate_eq
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (q : GroupPolynomial (Fin n) G) (hq : q.HasDegreeAtMost d)
    (S : Finset (Fin n)) (hS : S.card = d) (right : Fin d → Fin n)
    (hright : Function.Injective right) (hright_mem : ∀ i, right i ∉ S)
    (R : Finset (Fin n)) (c : Fin n) (hcR : c ∉ R) (hcS : c ∉ S)
    (hcRight : ∀ i, right i ≠ c)
    (hcardLower : ∀ U : Finset (Fin d),
      (R ∪ selectedSupport S hS right U).card = k)
    (hcardUpper : ∀ U : Finset (Fin d),
      ((R ∪ selectedSupport S hS right U) ∪ {c}).card = k + 1) :
    (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
      ((-1 : ℤ) ^ U.card) •
        GroupPolynomial.eval q sliceCoordinate
          ⟨R ∪ selectedSupport S hS right U, hcardLower U⟩) =
      (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
        ((-1 : ℤ) ^ U.card) •
          GroupPolynomial.eval q sliceCoordinate
            ⟨(R ∪ selectedSupport S hS right U) ∪ {c}, hcardUpper U⟩) := by
  classical
  let C : (Finset (Fin d) → G) → G := fun f =>
    (Finset.univ : Finset (Fin d)).powerset.sum (fun U =>
      ((-1 : ℤ) ^ U.card) • f U)
  have hCadd : ∀ f g : Finset (Fin d) → G,
      C (fun U => f U + g U) = C f + C g := by
    intro f g
    dsimp [C]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    rw [smul_add]
  cases q with
  | mk terms =>
      induction terms with
      | nil =>
          simp [GroupPolynomial.eval]
      | cons t ts ih =>
          have ht : t.2.card ≤ d := hq t (by simp)
          have hts : ({ terms := ts } : GroupPolynomial (Fin n) G).HasDegreeAtMost d := by
            intro u hu
            exact hq u (by simp [hu])
          have hterm := signed_cube_extra_coordinate_eq S hS right hright
            hright_mem R t.2 c t.1 hcR hcS hcRight ht
          have htail := ih hts
          change C (fun U =>
              GroupPolynomial.monomialEval sliceCoordinate t.1 t.2
                ⟨R ∪ selectedSupport S hS right U, hcardLower U⟩ +
                GroupPolynomial.eval ({ terms := ts } : GroupPolynomial (Fin n) G)
                  sliceCoordinate ⟨R ∪ selectedSupport S hS right U, hcardLower U⟩) =
            C (fun U =>
              GroupPolynomial.monomialEval sliceCoordinate t.1 t.2
                ⟨(R ∪ selectedSupport S hS right U) ∪ {c}, hcardUpper U⟩ +
                GroupPolynomial.eval ({ terms := ts } : GroupPolynomial (Fin n) G)
                  sliceCoordinate
                    ⟨(R ∪ selectedSupport S hS right U) ∪ {c}, hcardUpper U⟩)
          rw [hCadd, hCadd]
          have hterm' : C (fun U =>
                GroupPolynomial.monomialEval sliceCoordinate t.1 t.2
                  ⟨R ∪ selectedSupport S hS right U, hcardLower U⟩) =
              C (fun U =>
                GroupPolynomial.monomialEval sliceCoordinate t.1 t.2
                  ⟨(R ∪ selectedSupport S hS right U) ∪ {c}, hcardUpper U⟩) := by
            simpa [C, monomialEval_sliceCoordinate] using hterm.symm
          have htailC : C (fun U =>
                GroupPolynomial.eval ({ terms := ts } : GroupPolynomial (Fin n) G)
                  sliceCoordinate ⟨R ∪ selectedSupport S hS right U, hcardLower U⟩) =
              C (fun U =>
                GroupPolynomial.eval ({ terms := ts } : GroupPolynomial (Fin n) G)
                  sliceCoordinate
                    ⟨(R ∪ selectedSupport S hS right U) ∪ {c}, hcardUpper U⟩) := by
            simpa [C] using htail
          rw [hterm', htailC]

lemma ars02_cube_coefficient_zero_of_top
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 1) ≤ n + 1)
    (q : GroupPolynomial (Fin n) G) (hq : q.HasDegreeAtMost d)
    (hq_zero : ∀ y : Slice n (k + 1),
      GroupPolynomial.eval q sliceCoordinate y = 0)
    (S : ars02Supports n k) (hSdeg : d - 1 < S.1.card)
    (a : ars02Supports n k → G)
    (ha : ars02EvaluationHom a =
      (fun x : Slice n k => GroupPolynomial.eval q sliceCoordinate x))
    (hbound : ∀ T : ars02Supports n k, S.1.card < T.1.card → a T = 0)
    (hmax : ∀ T : ars02Supports n k,
      T.1.card = S.1.card → Slice.Fourier.finsetLexLt S.1 T.1 → a T = 0) :
    a S = 0 := by
  classical
  have hkn : k + 1 ≤ n := by omega
  have hScap := (mem_ars02Supports_iff S.1).mp S.2 |>.1
  let p : OrderedPartialMatching n S.1 :=
    Classical.choice (exists_orderedPartialMatching_of_suffixBallot S.1
      ((mem_ars02Supports_iff S.1).mp S.2).2)
  obtain ⟨R, c, hRcard, hRS, hRright, hcR, hcS, hcRight, hcards⟩ :=
    exists_ars02_cube_geometry S.1 S.2 p hkn (by omega)
  have hqS : q.HasDegreeAtMost S.1.card := by
    intro t ht
    exact (hq t ht).trans (by omega)
  have hcube := groupPolynomial_cube_extra_coordinate_eq q hqS S.1
    (by simp) p.right p.right_injective
    (fun i => by simpa using p.right_mem_compl i)
    R c hcR hcS hcRight
    (fun U => (hcards U).1) (fun U => (hcards U).2)
  have hupper_zero :
      (Finset.univ : Finset (Fin S.1.card)).powerset.sum (fun U =>
        ((-1 : ℤ) ^ U.card) •
          GroupPolynomial.eval q sliceCoordinate
            ⟨(R ∪ selectedSupport S.1 (by simp) p.right U) ∪ {c},
              (hcards U).2⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro U hU
    simp only [hq_zero, smul_zero]
  have hlower_zero :
      (Finset.univ : Finset (Fin S.1.card)).powerset.sum (fun U =>
        ((-1 : ℤ) ^ U.card) •
          GroupPolynomial.eval q sliceCoordinate
            ⟨R ∪ selectedSupport S.1 (by simp) p.right U, (hcards U).1⟩) = 0 := by
    calc
      _ = (Finset.univ : Finset (Fin S.1.card)).powerset.sum (fun U =>
          ((-1 : ℤ) ^ U.card) •
            GroupPolynomial.eval q sliceCoordinate
              ⟨(R ∪ selectedSupport S.1 (by simp) p.right U) ∪ {c},
                (hcards U).2⟩) := hcube
      _ = 0 := hupper_zero
  have htop := ars02_top_cube_sum a S.1 S.2 p R hRS.symm hbound hmax
  have hlower_a :
      (Finset.univ : Finset (Fin S.1.card)).powerset.sum (fun U =>
        ((-1 : ℤ) ^ U.card) •
          (∑ T : ars02Supports n k,
            if T.1 ⊆ R ∪ selectedSupport S.1 (by simp) p.right U then a T else 0)) = 0 := by
    calc
      _ = (Finset.univ : Finset (Fin S.1.card)).powerset.sum (fun U =>
          ((-1 : ℤ) ^ U.card) •
            ars02EvaluationHom a
              ⟨R ∪ selectedSupport S.1 (by simp) p.right U, (hcards U).1⟩) := by
        apply Finset.sum_congr rfl
        intro U hU
        rw [ars02EvaluationHom_apply]
      _ = 0 := by
        have heval : (fun U =>
            ((-1 : ℤ) ^ U.card) •
              ars02EvaluationHom a
                ⟨R ∪ selectedSupport S.1 (by simp) p.right U, (hcards U).1⟩) =
            (fun U => ((-1 : ℤ) ^ U.card) •
              GroupPolynomial.eval q sliceCoordinate
                ⟨R ∪ selectedSupport S.1 (by simp) p.right U, (hcards U).1⟩) := by
          funext U
          rw [congrFun ha]
        rw [heval]
        exact hlower_zero
  calc
    a S = (Finset.univ : Finset (Fin S.1.card)).powerset.sum (fun U =>
      ((-1 : ℤ) ^ U.card) •
        (∑ T : ars02Supports n k,
          if T.1 ⊆ R ∪ selectedSupport S.1 (by simp) p.right U then a T else 0)) :=
      htop.symm
    _ = 0 := hlower_a

lemma ars02_cube_all_high_coefficients_zero
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 1) ≤ n + 1)
    (q : GroupPolynomial (Fin n) G) (hq : q.HasDegreeAtMost d)
    (hq_zero : ∀ y : Slice n (k + 1),
      GroupPolynomial.eval q sliceCoordinate y = 0)
    (a : ars02Supports n k → G)
    (ha : ars02EvaluationHom a =
      (fun x : Slice n k => GroupPolynomial.eval q sliceCoordinate x)) :
    ∀ S : ars02Supports n k, d - 1 < S.1.card → a S = 0 := by
  classical
  have houter : ∀ m : ℕ, ∀ S : ars02Supports n k,
      n - S.1.card = m → d - 1 < S.1.card → a S = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro S hSm hSdeg
        let τ := {T : ars02Supports n k // T.1.card = S.1.card}
        have hwf : WellFounded (fun I J : τ =>
            Slice.Fourier.finsetLexLt J.1.1 I.1.1) := by
          have htrans : IsTrans τ (fun I J : τ =>
              Slice.Fourier.finsetLexLt J.1.1 I.1.1) :=
            ⟨fun _ _ _ hIJ hJK => Slice.Fourier.finsetLexLt_trans hJK hIJ⟩
          have hirrefl : Std.Irrefl (fun I J : τ =>
              Slice.Fourier.finsetLexLt J.1.1 I.1.1) :=
            ⟨fun I => Slice.Fourier.finsetLexLt_irrefl I.1.1⟩
          exact Finite.wellFounded_of_trans_of_irrefl _
        have hsame : ∀ T : τ, a T.1 = 0 := by
          intro T
          refine hwf.induction (C := fun T => a T.1 = 0) T ?_
          intro T ihLex
          have hbound : ∀ U : ars02Supports n k,
              T.1.1.card < U.1.card → a U = 0 := by
            intro U hU
            have hUm : n - U.1.card < m := by
              have hUcard : U.1.card ≤ n := by simpa using (Finset.card_le_univ U.1)
              have hTcard : T.1.1.card ≤ n := by
                simpa using (Finset.card_le_univ T.1.1)
              omega
            apply ih (n - U.1.card) hUm U rfl
            exact lt_trans (by simpa [T.2] using hSdeg) hU
          have hmax : ∀ U : ars02Supports n k,
              U.1.card = T.1.1.card →
                Slice.Fourier.finsetLexLt T.1.1 U.1 → a U = 0 := by
            intro U hUcard hUlex
            apply ihLex ⟨U, hUcard.trans T.2⟩
            exact hUlex
          exact ars02_cube_coefficient_zero_of_top hhalf q hq hq_zero T.1
            (by simpa [T.2] using hSdeg) a ha hbound hmax
        exact hsame ⟨S, rfl⟩
  intro S hSdeg
  exact houter (n - S.1.card) S rfl hSdeg

/-- For `2(k + 2) ≤ n + 1`, if a polynomial of degree at most `d` vanishes on `Slice n (k + 2)`,
its restriction to `Slice n (k + 1)` has degree at most `d - 1`. The ARS02 coefficients `a` of
that restriction are taken as an argument; the degree-`(d - 1)` representative is
`ars02CrossPolynomial a`. -/
lemma ars02_cube_adjacent_low_consumer
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 2) ≤ n + 1)
    (q : GroupPolynomial (Fin n) G) (hq : q.HasDegreeAtMost d)
    (hq_zero : ∀ y : Slice n (k + 2),
      GroupPolynomial.eval q sliceCoordinate y = 0)
    (a : ars02Supports n (k + 1) → G)
    (ha : ars02EvaluationHom a =
      (fun x : Slice n (k + 1) => GroupPolynomial.eval q sliceCoordinate x)) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate (d - 1)
      (fun x : Slice n (k + 1) => GroupPolynomial.eval q sliceCoordinate x) := by
  have hhigh := ars02_cube_all_high_coefficients_zero (k := k + 1)
    hhalf q hq hq_zero a ha
  refine ⟨ars02CrossPolynomial (k := k) (d := d - 1) a, ?_, ?_⟩
  · exact ars02CrossPolynomial_hasDegreeAtMost (d := d - 1) a
  · intro x
    rw [eval_ars02CrossPolynomial (k := k) (d := d - 1) a hhigh x]
    change ars02EvaluationHom a x = GroupPolynomial.eval q sliceCoordinate x
    exact congrFun ha x

/-- Degree drop at the adjacent slice: for `2(k + 1) ≤ n + 1`, a polynomial of degree at most `d`
that vanishes on `Slice n (k + 1)` restricts to a polynomial of degree at most `d - 1` on
`Slice n k`, and to zero when `d = 0`. -/
lemma ars02AdjacentSliceDegreeDrop
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 1) ≤ n + 1)
    (q : GroupPolynomial (Fin n) G) (hq : q.HasDegreeAtMost d)
    (hq_zero : ∀ y : Slice n (k + 1),
      GroupPolynomial.eval q sliceCoordinate y = 0) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate (d - 1)
        (fun x : Slice n k => GroupPolynomial.eval q sliceCoordinate x) ∧
      (d = 0 → ∀ x : Slice n k,
        GroupPolynomial.eval q sliceCoordinate x = 0) := by
  by_cases hd : d = 0
  · subst d
    have hupper : k + 1 ≤ n := by omega
    let y0 : Slice n (k + 1) := Classical.choice
      (Fintype.card_pos_iff.mp (card_slice_pos hupper))
    constructor
    · refine ⟨⟨[]⟩, ?_, ?_⟩
      · intro t ht
        simp at ht
      · intro x
        change GroupPolynomial.eval (⟨[]⟩ : GroupPolynomial (Fin n) G)
            sliceCoordinate x = GroupPolynomial.eval q sliceCoordinate x
        calc
          GroupPolynomial.eval (⟨[]⟩ : GroupPolynomial (Fin n) G)
              sliceCoordinate x = 0 := by simp [GroupPolynomial.eval]
          _ = GroupPolynomial.eval q sliceCoordinate y0 := (hq_zero y0).symm
          _ = GroupPolynomial.eval q sliceCoordinate x :=
            (eval_groupPolynomial_degree_zero_eq q hq x y0).symm
    · intro _ x
      rw [eval_groupPolynomial_degree_zero_eq q hq x y0]
      exact hq_zero y0
  · by_cases hk : k = 0
    · subst k
      let x0 : Slice n 0 := ⟨∅, by simp⟩
      let c : G := GroupPolynomial.eval q sliceCoordinate x0
      let p : GroupPolynomial (Fin n) G := ⟨[(c, ∅)]⟩
      refine ⟨⟨p, ?_, ?_⟩, ?_⟩
      · intro t ht
        change t ∈ [(c, ∅)] at ht
        rcases List.mem_singleton.mp ht with rfl
        simp
      · intro x
        have hxempty : x.1 = ∅ := Finset.card_eq_zero.mp x.2
        have hx : x = x0 := by
          apply Subtype.ext
          simpa [x0] using hxempty
        change GroupPolynomial.eval p sliceCoordinate x =
          GroupPolynomial.eval q sliceCoordinate x
        rw [hx]
        simp [p, c, GroupPolynomial.eval, GroupPolynomial.monomialEval]
      · intro hd'
        exact (hd hd').elim
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (by omega : 0 < k))
      have hkn : k + 1 ≤ n := by omega
      by_cases hone : d = 1
      · subst d
        refine ⟨ars02AdjacentSliceDegreeDrop_degree_one (by omega) hhalf q hq hq_zero, ?_⟩
        intro hd'
        exact (hd hd').elim
      · by_cases hhigh : min (k + 1) (n - (k + 1)) ≤ d - 1
        · let a : ars02Supports n (k + 1) → G :=
            ars02Coefficient hkn
              (fun x : Slice n (k + 1) =>
                GroupPolynomial.eval q sliceCoordinate x)
          have ha : ∀ S : ars02Supports n (k + 1), d - 1 < S.1.card → a S = 0 := by
            intro S hS
            have hbound := (mem_ars02Supports_iff S.1).mp S.2 |>.1
            exfalso
            omega
          refine ⟨?_, ?_⟩
          · refine ⟨ars02CrossPolynomial (k := k) (d := d - 1) a, ?_, ?_⟩
            · exact ars02CrossPolynomial_hasDegreeAtMost (d := d - 1) a
            · intro x
              rw [eval_ars02CrossPolynomial (k := k) (d := d - 1) a ha x]
              change ars02EvaluationHom a x =
                GroupPolynomial.eval q sliceCoordinate x
              exact congrFun (ars02EvaluationHom_ars02Coefficient hkn
                (fun x : Slice n (k + 1) =>
                  GroupPolynomial.eval q sliceCoordinate x)) x
          · intro hd'
            exact (hd hd').elim
        · let a : ars02Supports n (k + 1) → G :=
            ars02Coefficient hkn
              (fun x : Slice n (k + 1) =>
                GroupPolynomial.eval q sliceCoordinate x)
          have ha : ars02EvaluationHom a =
              (fun x : Slice n (k + 1) =>
                GroupPolynomial.eval q sliceCoordinate x) := by
            exact ars02EvaluationHom_ars02Coefficient hkn
              (fun x : Slice n (k + 1) =>
                GroupPolynomial.eval q sliceCoordinate x)
          refine ⟨ars02_cube_adjacent_low_consumer hhalf q hq hq_zero a ha, ?_⟩
          intro hd'
          exact (hd hd').elim

/-- The graded restriction step of the first-coordinate recursion. Let `p` on `Fin (n + 1)` have
degree at most `d`, and let `a0` be the ARS02 coefficients of `x ↦ p (liftSlice x)` (the fiber
with coordinate `0` off), vanishing on supports of size greater than `d`. Then on `Slice n k` the
residual `x ↦ p (headSlice x) - ars02CrossEvaluation a0 x` has degree at most `d - 1`, and is zero
when `d = 0`. -/
lemma ars02TriangularHeadResidual
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 1) ≤ n + 1)
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d)
    (a0 : ars02Supports n (k + 1) → G)
    (ha0_eval : ars02EvaluationHom a0 =
      (fun x => GroupPolynomial.eval p sliceCoordinate (liftSlice x)))
    (ha0_bound : ∀ S, d < S.1.card → a0 S = 0) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate (d - 1)
        (fun x : Slice n k => GroupPolynomial.eval p sliceCoordinate (headSlice x) -
          ars02CrossEvaluation a0 x) ∧
      (d = 0 → ∀ x : Slice n k,
        GroupPolynomial.eval p sliceCoordinate (headSlice x) -
          ars02CrossEvaluation a0 x = 0) := by
  let q0 : GroupPolynomial (Fin n) G :=
    groupPolynomialAdd (noHeadPolynomial p)
      (groupPolynomialNeg (ars02CrossPolynomial (d := d) a0))
  have hq0 : q0.HasDegreeAtMost d := by
    exact groupPolynomialAdd_hasDegreeAtMost (noHeadPolynomial p)
      (groupPolynomialNeg (ars02CrossPolynomial (d := d) a0))
      (hasDegreeAtMost_noHeadPolynomial p hp)
      (groupPolynomialNeg_hasDegreeAtMost (ars02CrossPolynomial (d := d) a0)
        (ars02CrossPolynomial_hasDegreeAtMost (d := d) a0))
  have hq0_zero : ∀ y : Slice n (k + 1),
      GroupPolynomial.eval q0 sliceCoordinate y = 0 := by
    intro y
    have hcross := eval_ars02CrossPolynomial (d := d) a0 ha0_bound y
    have hcross' := ars02CrossEvaluation_eq_evaluationHom a0 y
    calc
      GroupPolynomial.eval q0 sliceCoordinate y =
          GroupPolynomial.eval (noHeadPolynomial p) sliceCoordinate y -
            GroupPolynomial.eval (ars02CrossPolynomial (d := d) a0)
              sliceCoordinate y := by
        simp only [q0, eval_groupPolynomialAdd, eval_groupPolynomialNeg]
        abel
      _ = GroupPolynomial.eval p sliceCoordinate (liftSlice y) -
            ars02EvaluationHom a0 y := by
        rw [eval_noHeadPolynomial p y, hcross, hcross']
      _ = 0 := by rw [ha0_eval]; simp
  have hqdrop := ars02AdjacentSliceDegreeDrop hhalf q0 hq0 hq0_zero
  rcases hqdrop.1 with ⟨q1, hq1, hq1_eval⟩
  let h : GroupPolynomial (Fin n) G := headOnlyPolynomial p
  have hh : h.HasDegreeAtMost (d - 1) := by
    exact hasDegreeAtMost_headOnlyPolynomial p hp
  have hdecomp : ∀ x : Slice n k,
      GroupPolynomial.eval h sliceCoordinate x +
          GroupPolynomial.eval q0 sliceCoordinate x =
        GroupPolynomial.eval p sliceCoordinate (headSlice x) -
          ars02CrossEvaluation a0 x := by
    intro x
    have hcross := eval_ars02CrossPolynomial (d := d) a0 ha0_bound x
    calc
      GroupPolynomial.eval h sliceCoordinate x +
          GroupPolynomial.eval q0 sliceCoordinate x =
          (GroupPolynomial.eval (headPolynomial p) sliceCoordinate x -
            GroupPolynomial.eval (noHeadPolynomial p) sliceCoordinate x) +
            (GroupPolynomial.eval (noHeadPolynomial p) sliceCoordinate x -
              GroupPolynomial.eval (ars02CrossPolynomial (d := d) a0)
                sliceCoordinate x) := by
        simp only [h, eval_headOnlyPolynomial, q0, eval_groupPolynomialAdd,
          eval_groupPolynomialNeg]
        abel
      _ = GroupPolynomial.eval p sliceCoordinate (headSlice x) -
            ars02CrossEvaluation a0 x := by
        rw [eval_headPolynomial p x, eval_noHeadPolynomial p x, hcross]
        abel
  constructor
  · refine ⟨groupPolynomialAdd h q1,
      groupPolynomialAdd_hasDegreeAtMost h q1 hh hq1, ?_⟩
    intro x
    calc
      GroupPolynomial.eval (groupPolynomialAdd h q1) sliceCoordinate x =
          GroupPolynomial.eval h sliceCoordinate x +
            GroupPolynomial.eval q1 sliceCoordinate x :=
        eval_groupPolynomialAdd h q1 x
      _ = GroupPolynomial.eval h sliceCoordinate x +
            GroupPolynomial.eval q0 sliceCoordinate x := by
        rw [hq1_eval x]
      _ = GroupPolynomial.eval p sliceCoordinate (headSlice x) -
            ars02CrossEvaluation a0 x := hdecomp x
  · intro hd x
    have hp0 : p.HasDegreeAtMost 0 := by simpa [hd] using hp
    have hzero : GroupPolynomial.eval h sliceCoordinate x = 0 := by
      exact eval_headOnlyPolynomial_zero_of_degree_zero p hp0 x
    have qzero := hqdrop.2 hd x
    rw [← hdecomp x, hzero, qzero]
    simp

/-- The expansion of the monomial `c · ∏_{i ∈ S} (1 - x_i)` into the monomials
`(-1)^{|T|} c · x_T`, `T ⊆ S`. -/
noncomputable def complementSubstituteTerm {n : ℕ} {G : Type*} [AddCommGroup G]
    (t : G × Finset (Fin n)) : List (G × Finset (Fin n)) :=
  t.2.powerset.toList.map (fun T =>
    (if Even T.card then t.1 else -t.1, T))

/-- The polynomial obtained by substituting `1 - x_i` for every variable `x_i`; it describes a
function composed with complementation of the slice. -/
noncomputable def complementPolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) : GroupPolynomial (Fin n) G :=
  ⟨p.terms.flatMap complementSubstituteTerm⟩

lemma hasDegreeAtMost_complementPolynomial {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d) :
    (complementPolynomial p).HasDegreeAtMost d := by
  intro t ht
  change t ∈ p.terms.flatMap complementSubstituteTerm at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  rcases List.mem_map.mp htu with ⟨T, hT, rfl⟩
  exact (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_toList.mp hT))).trans
    (hp u hu)

lemma eval_complementSubstituteTerm {n r : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (Fin n)) (y : Slice n r) :
    ((complementSubstituteTerm (c, S)).map
        (fun t : G × Finset (Fin n) =>
          GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 y)).sum =
      if Disjoint S y.1 then c else 0 := by
  classical
  simp only [complementSubstituteTerm, List.map_map, Function.comp_def]
  change
    (S.powerset.toList.map (fun T =>
      GroupPolynomial.monomialEval sliceCoordinate
        (if Even T.card then c else -c) T y)).sum = _
  rw [← List.sum_toFinset
    (f := fun T : Finset (Fin n) =>
      GroupPolynomial.monomialEval sliceCoordinate
        (if Even T.card then c else -c) T y)
    (Finset.nodup_toList S.powerset)]
  calc
    (∑ T ∈ S.powerset.toList.toFinset,
        GroupPolynomial.monomialEval sliceCoordinate
          (if Even T.card then c else -c) T y) =
        ∑ T ∈ S.powerset, if T ⊆ y.1 then
          (if Even T.card then c else -c) else 0 := by
      simp only [Finset.toList_toFinset]
      apply Finset.sum_congr rfl
      intro T hT
      rw [monomialEval_sliceCoordinate]
    _ = if Disjoint S y.1 then c else 0 := signed_powerset_disjoint S y.1 c

lemma eval_complementPolynomial {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (p : GroupPolynomial (Fin n) G)
    (y : Slice n (n - k)) :
    GroupPolynomial.eval (complementPolynomial p) sliceCoordinate y =
      GroupPolynomial.eval p sliceCoordinate (Slice.complInv hkn y) := by
  classical
  cases p with
  | mk terms =>
      change
        (terms.flatMap complementSubstituteTerm |>.map
          (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 y)).sum =
          (terms.map (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval sliceCoordinate t.1 t.2
              (Slice.complInv hkn y))).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          rw [ih]
          rcases t with ⟨c, S⟩
          rw [eval_complementSubstituteTerm]
          rw [monomialEval_sliceCoordinate]
          simp only [Slice.complInv, Finset.subset_compl_iff_disjoint_right]

lemma ars02MobiusCoeffBack_zero_of_card_lt {n k d : ℕ} {G : Type*}
    [AddCommGroup G] (b : ars02Supports n (n - k) → G)
    (hb : ∀ T, d < T.1.card → b T = 0)
    (R : ars02Supports n k) (hR : d < R.1.card) :
    ars02MobiusCoeffBack b R = 0 := by
  classical
  unfold ars02MobiusCoeffBack
  split
  · apply Finset.sum_eq_zero
    intro T hT
    by_cases hRT : R.1 ⊆ T.1
    · have hTcard : d < T.1.card :=
        hR.trans_le (Finset.card_le_card hRT)
      simp [hRT, hb T hTcard]
    · simp [hRT]
  · apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro T hT
    by_cases hRT : R.1 ⊆ T.1
    · have hTcard : d < T.1.card :=
        hR.trans_le (Finset.card_le_card hRT)
      simp [hRT, hb T hTcard]
    · simp [hRT]

lemma ars02Coefficient_supported_succ_lower_of
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 1) ≤ n + 1)
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d)
    (ih : ∀ {r e : ℕ} (hre : r ≤ n)
      (q : GroupPolynomial (Fin n) G) (_hq : q.HasDegreeAtMost e),
      ∀ S : ars02Supports n r, e < S.1.card →
        ars02Coefficient hre (fun x => GroupPolynomial.eval q sliceCoordinate x) S = 0) :
    ∀ S : ars02Supports (n + 1) (k + 1), d < S.1.card →
      ars02Coefficient (by omega)
        (fun x => GroupPolynomial.eval p sliceCoordinate x) S = 0 := by
  let f : Slice (n + 1) (k + 1) → G :=
    fun x => GroupPolynomial.eval p sliceCoordinate x
  let a : ars02Supports (n + 1) (k + 1) → G :=
    ars02Coefficient (by omega) f
  have ha_eval : ars02EvaluationHom a = f :=
    ars02EvaluationHom_ars02Coefficient (by omega) f
  have hkn0 : k + 1 ≤ n := by omega
  have hkn1 : k ≤ n := by omega
  let f0 : Slice n (k + 1) → G :=
    fun x => GroupPolynomial.eval (noHeadPolynomial p) sliceCoordinate x
  let a0 : ars02Supports n (k + 1) → G :=
    fun S => a (noHeadSupportEquiv hhalf S)
  have ha0_eval : ars02EvaluationHom a0 = f0 := by
    funext x
    calc
      ars02EvaluationHom a0 x = ars02EvaluationHom a (liftSlice x) := by
        simpa [a0] using
          (ars02EvaluationHom_liftSlice_general hhalf a x).symm
      _ = f (liftSlice x) := congrFun ha_eval (liftSlice x)
      _ = f0 x := by
        exact (eval_noHeadPolynomial p x).symm
  have ha0_cross_eval : ars02EvaluationHom a0 =
      (fun x => GroupPolynomial.eval p sliceCoordinate (liftSlice x)) := by
    funext x
    calc
      ars02EvaluationHom a0 x = f0 x := congrFun ha0_eval x
      _ = GroupPolynomial.eval p sliceCoordinate (liftSlice x) :=
        eval_noHeadPolynomial p x
  have ha0_coeff : ars02Coefficient hkn0 f0 = a0 := by
    calc
      ars02Coefficient hkn0 f0 =
          ars02Coefficient hkn0 (ars02EvaluationHom a0) :=
        congrArg (ars02Coefficient hkn0) ha0_eval.symm
      _ = a0 := ars02Coefficient_evaluationHom hkn0 a0
  have ha0_bound : ∀ S, d < S.1.card → a0 S = 0 := by
    intro S hS
    rw [← ha0_coeff]
    exact ih hkn0 (noHeadPolynomial p)
      (hasDegreeAtMost_noHeadPolynomial p hp) S hS
  have htri := ars02TriangularHeadResidual hhalf p hp a0
    ha0_cross_eval ha0_bound
  rcases htri.1 with ⟨q, hq, hq_eval⟩
  let a1 : ars02Supports n k → G :=
    fun S => a (headSupportEquiv hhalf S)
  have hhead' (x : Slice n k) : ars02EvaluationHom a (headSlice x) =
      ars02CrossEvaluation a0 x + ars02EvaluationHom a1 x := by
    change ars02EvaluationHom a (headSlice x) =
      (∑ S : ars02Supports n (k + 1),
        if S.1 ⊆ x.1 then a0 S else 0) +
      (∑ S : ars02Supports n k,
        if S.1 ⊆ x.1 then a1 S else 0)
    simpa [a0, a1] using ars02EvaluationHom_headSlice hhalf a x
  have ha1_eval : ars02EvaluationHom a1 =
      (fun x => GroupPolynomial.eval q sliceCoordinate x) := by
    funext x
    calc
      ars02EvaluationHom a1 x =
          ars02EvaluationHom a (headSlice x) - ars02CrossEvaluation a0 x := by
        rw [hhead' x]
        abel
      _ = f (headSlice x) - ars02CrossEvaluation a0 x := by
        rw [congrFun ha_eval (headSlice x)]
      _ = GroupPolynomial.eval q sliceCoordinate x := (hq_eval x).symm
  have ha1_coeff : ars02Coefficient hkn1
      (fun x => GroupPolynomial.eval q sliceCoordinate x) = a1 := by
    calc
      ars02Coefficient hkn1 (fun x => GroupPolynomial.eval q sliceCoordinate x) =
          ars02Coefficient hkn1 (ars02EvaluationHom a1) :=
        congrArg (ars02Coefficient hkn1) ha1_eval.symm
      _ = a1 := ars02Coefficient_evaluationHom hkn1 a1
  have ha1_zero_of_d_zero : d = 0 → a1 = 0 := by
    intro hd
    apply (Equiv.ofBijective
      (ars02EvaluationHom (n := n) (k := k) (G := G))
      (ars02EvaluationHom_bijective hkn1)).injective
    change ars02EvaluationHom a1 = ars02EvaluationHom 0
    calc
      ars02EvaluationHom a1 = (fun x => GroupPolynomial.eval q sliceCoordinate x) :=
        ha1_eval
      _ = (fun _ => (0 : G)) := by
        funext x
        exact (hq_eval x).trans (htri.2 hd x)
      _ = ars02EvaluationHom 0 := by
        funext x
        rw [ars02EvaluationHom_apply]
        simp
  intro S hS
  by_cases h0 : 0 ∉ S.1
  · let U : ars02Supports n (k + 1) :=
      (noHeadSupportEquiv hhalf).symm ⟨S, h0⟩
    have hcard : U.1.card = S.1.card := by
      change (dropHead S.1).card = S.1.card
      have hEq := congrArg Finset.card (liftHead_dropHead (S := S.1) h0)
      simpa [liftHead] using hEq
    have hzero : a0 U = 0 := ha0_bound U (by omega)
    simpa [a0, a, U] using hzero
  · have h0' : 0 ∈ S.1 := by
      by_contra h
      exact h0 h
    let U : ars02Supports n k :=
      (headSupportEquiv hhalf).symm ⟨S, h0'⟩
    have hcard : U.1.card + 1 = S.1.card := by
      change (dropHead S.1).card + 1 = S.1.card
      have hEq := congrArg Finset.card (headSupport_dropHead (S := S.1) h0')
      simpa [headSupport_card] using hEq
    by_cases hd : d = 0
    · have hzero : a1 U = 0 := by rw [ha1_zero_of_d_zero hd]; rfl
      simpa [a1, a, U] using hzero
    · have hzero : a1 U = 0 := by
        rw [← ha1_coeff]
        exact ih hkn1 q hq U (by omega)
      simpa [a1, a, U] using hzero

lemma card_ars02Supports_filter_le {n k d : ℕ}
    (hd : d ≤ min k (n - k)) (h2d : 2 * d ≤ n) :
    ((ars02Supports n k).filter (fun S => S.1.card ≤ d)).card = Nat.choose n d := by
  have hfilter :
      (ars02Supports n k).filter (fun S => S.1.card ≤ d) =
        (Finset.Iic d).biUnion (ars02SupportsOfCard n) := by
    ext S
    constructor
    · intro hS
      have hS' := (Finset.mem_filter.mp hS).1
      have hsupport := (mem_ars02Supports_iff S).mp hS'
      refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Iic.mpr ?_, ?_⟩
      · exact Finset.mem_filter.mp hS |>.2
      · simpa [ars02SupportsOfCard] using hsupport.2
    · intro hS
      obtain ⟨r, hr, hSr⟩ := Finset.mem_biUnion.mp hS
      have hrd : r ≤ min k (n - k) := (Finset.mem_Iic.mp hr).trans hd
      have hmem : S ∈ ars02Supports n k := by
        rw [mem_ars02Supports_iff]
        have hSr' : S.card = r ∧ suffixBallotCondition S := by
          simpa [ars02SupportsOfCard] using hSr
        exact ⟨by simpa [hSr'.1] using hrd, hSr'.2⟩
      have hcard : S.card ≤ d := by
        have hSr' : S.card = r ∧ suffixBallotCondition S := by
          simpa [ars02SupportsOfCard] using hSr
        exact hSr'.1.trans_le (Finset.mem_Iic.mp hr)
      exact Finset.mem_filter.mpr ⟨hmem, hcard⟩
  rw [hfilter]
  rw [Finset.card_biUnion (pairwiseDisjoint_ars02SupportsOfCard n d)]
  exact sum_card_ars02SupportsOfCard h2d

/-- `ars02EvaluationHom` for real coefficients, as a linear map. -/
noncomputable def ars02EvaluationLinear {n k : ℕ} :
    (ars02Supports n k → ℝ) →ₗ[ℝ] (Slice n k → ℝ) :=
  { toFun := ars02EvaluationHom
    map_add' := by
      intro a b
      exact (ars02EvaluationHom (G := ℝ)).map_add a b
    map_smul' := by
      intro c a
      ext x
      change (∑ S : ars02Supports n k,
          if S.1 ⊆ x.1 then c • a S else 0) =
        c • (∑ S : ars02Supports n k,
          if S.1 ⊆ x.1 then a S else 0)
      symm
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases h : S.1 ⊆ x.1 <;> simp [h, smul_eq_mul] }

lemma ars02EvaluationLinear_injective {n k : ℕ} (hkn : k ≤ n) :
    Function.Injective (ars02EvaluationLinear (n := n) (k := k)) := by
  change Function.Injective (ars02EvaluationHom (n := n) (k := k) (G := ℝ))
  exact (ars02EvaluationHom_bijective hkn).1

lemma ars02EvaluationLinear_single {n k : ℕ}
    (S : ars02Supports n k) :
    ars02EvaluationLinear (n := n) (k := k) (Pi.single S (1 : ℝ)) =
      (fun x : Slice n k => if S.1 ⊆ x.1 then (1 : ℝ) else 0) := by
  ext x
  change ars02EvaluationHom (G := ℝ) (Pi.single S (1 : ℝ)) x = _
  rw [ars02EvaluationHom_apply]
  classical
  by_cases hSX : S.1 ⊆ x.1
  · rw [show (if S.1 ⊆ x.1 then (1 : ℝ) else 0) = 1 by simp [hSX]]
    change (Finset.univ.sum (fun T : ars02Supports n k =>
      if T.1 ⊆ x.1 then Pi.single S (1 : ℝ) T else 0)) = 1
    rw [Fintype.sum_eq_single S (by
      intro T hTS
      simp [hTS])]
    simp [hSX]
  · rw [show (if S.1 ⊆ x.1 then (1 : ℝ) else 0) = 0 by simp [hSX]]
    change (Finset.univ.sum (fun T : ars02Supports n k =>
      if T.1 ⊆ x.1 then Pi.single S (1 : ℝ) T else 0)) = 0
    apply Fintype.sum_eq_zero
    intro T
    by_cases hTX : T.1 ⊆ x.1
    · have hTS : T ≠ S := by
        intro h
        exact hSX (h ▸ hTX)
      simp [hTX, hTS]
    · simp [hTX]

lemma linearIndependent_ars02Monomials_filter_le {n k d : ℕ}
    (hkn : k ≤ n) :
    LinearIndependent ℝ
      (fun S : {S : ars02Supports n k // S.1.card ≤ d} =>
        fun x : Slice n k => if S.1.1 ⊆ x.1 then (1 : ℝ) else 0) := by
  let e : {S : ars02Supports n k // S.1.card ≤ d} → ars02Supports n k :=
    fun S => S.1
  have he : Function.Injective e := by
    intro A B h
    apply Subtype.ext
    exact h
  let v : {S : ars02Supports n k // S.1.card ≤ d} →
      (ars02Supports n k → ℝ) := fun S => Pi.single (e S) (1 : ℝ)
  have hv : LinearIndependent ℝ v := by
    have hstd : LinearIndependent ℝ
        (fun S : ars02Supports n k => Pi.single S (1 : ℝ)) :=
      Pi.linearIndependent_single_one (R := ℝ) (ars02Supports n k)
    simpa [v, e, Function.comp_def] using hstd.comp e he
  have hker : (ars02EvaluationLinear (n := n) (k := k)).ker = ⊥ := by
    exact LinearMap.ker_eq_bot.mpr (ars02EvaluationLinear_injective hkn)
  have hmap := hv.map' (ars02EvaluationLinear (n := n) (k := k)) hker
  simpa [v, e, Function.comp_def, ars02EvaluationLinear_single] using hmap

lemma ars02FilteredMonomialSpan_eq_polyFilt {n k d : ℕ}
    (hkn : k ≤ n) (hd : d ≤ min k (n - k)) :
    Submodule.span ℝ (Set.range
      (fun S : {S : ars02Supports n k // S.1.card ≤ d} =>
        Slice.indicatorMonomial S.1.1)) =
      Slice.Fourier.polyFilt n k d := by
  let τ := {S : ars02Supports n k // S.1.card ≤ d}
  let b : τ → (Slice n k → ℝ) := fun S => Slice.indicatorMonomial S.1.1
  have hb : LinearIndependent ℝ b := by
    dsimp [b, τ]
    convert (linearIndependent_ars02Monomials_filter_le
      (n := n) (k := k) (d := d) hkn) using 1
    funext S x
    rfl
  have hspan_le : Submodule.span ℝ (Set.range b) ≤
      Slice.Fourier.polyFilt n k d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨S, rfl⟩
    have hmem := indicatorMonomial_mem_polyFilt (n := n) (m := k) S.1.1
    exact (polyFilt_le_of_le n k S.2) hmem
  have hcard_subtype : Fintype.card τ =
      ((ars02Supports n k).filter (fun S => S.1.card ≤ d)).card := by
    let s := (ars02Supports n k).filter (fun S => S.1.card ≤ d)
    let e : τ ≃ {S : Finset (Fin n) // S ∈ s} :=
      { toFun := fun S => ⟨S.1.1, Finset.mem_filter.mpr ⟨S.1.2, S.2⟩⟩
        invFun := fun S =>
          ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩, (Finset.mem_filter.mp S.2).2⟩
        left_inv := by
          intro S
          apply Subtype.ext
          rfl
        right_inv := by
          intro S
          apply Subtype.ext
          rfl }
    calc
      Fintype.card τ = Fintype.card {S : Finset (Fin n) // S ∈ s} :=
        Fintype.card_congr e
      _ = s.card := Fintype.card_coe s
      _ = ((ars02Supports n k).filter (fun S => S.1.card ≤ d)).card := by rfl
  have h2d : 2 * d ≤ n := by
    have hd₁ : d ≤ k := (le_min_iff.mp hd).1
    have hd₂ : d ≤ n - k := (le_min_iff.mp hd).2
    omega
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) = Nat.choose n d := by
    rw [finrank_span_eq_card hb, hcard_subtype]
    exact card_ars02Supports_filter_le hd h2d
  have hdim_filt : Module.finrank ℝ (Slice.Fourier.polyFilt n k d) = Nat.choose n d := by
    apply finrank_polyFilt_eq_choose
    · exact (le_min_iff.mp hd).1
    · omega
  exact Submodule.eq_of_le_of_finrank_eq hspan_le (hdim_span.trans hdim_filt.symm)

lemma ars02Coefficient_smul_real {n k : ℕ} (hkn : k ≤ n)
    (c : ℝ) (f : Slice n k → ℝ) :
    ars02Coefficient hkn (fun x => c • f x) =
      fun S => c • ars02Coefficient hkn f S := by
  apply ars02EvaluationLinear_injective hkn
  change ars02EvaluationHom (G := ℝ)
      (ars02Coefficient hkn (fun x => c • f x)) =
    ars02EvaluationHom (G := ℝ)
      (fun S => c • ars02Coefficient hkn f S)
  rw [ars02EvaluationHom_ars02Coefficient]
  change (fun x => c • f x) = _
  rw [show ars02EvaluationHom (G := ℝ)
      (fun S => c • ars02Coefficient hkn f S) =
      c • ars02EvaluationHom (G := ℝ)
        (ars02Coefficient hkn f) by
        exact (ars02EvaluationLinear (n := n) (k := k)).map_smul _ _]
  rw [ars02EvaluationHom_ars02Coefficient]
  funext x
  rfl

lemma groupPolynomial_eval_mem_polyFilt_real {n k d : ℕ}
    (q : GroupPolynomial (Fin n) ℝ) (hq : q.HasDegreeAtMost d) :
    (fun x : Slice n k => GroupPolynomial.eval q sliceCoordinate x) ∈
      Slice.Fourier.polyFilt n k d := by
  cases q with
  | mk terms =>
      induction terms with
      | nil =>
          change (0 : Slice n k → ℝ) ∈ Slice.Fourier.polyFilt n k d
          exact Submodule.zero_mem _
      | cons t ts ih =>
          have ht : t.2.card ≤ d := hq t (by simp)
          have hts : ({ terms := ts } : GroupPolynomial (Fin n) ℝ).HasDegreeAtMost d := by
            intro u hu
            exact hq u (by simp [hu])
          have hterm :
              (fun x : Slice n k =>
                GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x) ∈
                Slice.Fourier.polyFilt n k d := by
            have heq :
                (fun x : Slice n k =>
                    GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x) =
                  t.1 • Slice.indicatorMonomial t.2 := by
              funext x
              simp [monomialEval_sliceCoordinate, Slice.indicatorMonomial, smul_eq_mul]
            rw [heq]
            exact Submodule.smul_mem _ t.1
              ((polyFilt_le_of_le n k ht)
                (indicatorMonomial_mem_polyFilt (n := n) (m := k) t.2))
          have htail := ih hts
          convert (Submodule.add_mem _ hterm htail) using 1
          funext x
          rfl

lemma ars02Coefficient_supported_real {n k d : ℕ}
    (hkn : k ≤ n) (hd : d ≤ min k (n - k))
    (q : GroupPolynomial (Fin n) ℝ) (hq : q.HasDegreeAtMost d) :
    ∀ S : ars02Supports n k, d < S.1.card →
      ars02Coefficient hkn
        (fun x => GroupPolynomial.eval q sliceCoordinate x) S = 0 := by
  let τ := {S : ars02Supports n k // S.1.card ≤ d}
  let b : τ → (Slice n k → ℝ) := fun S => Slice.indicatorMonomial S.1.1
  let v : τ → (ars02Supports n k → ℝ) := fun S => Pi.single S.1 (1 : ℝ)
  have hcoeff_single (S : τ) :
      ars02Coefficient hkn (b S) = v S := by
    apply ars02EvaluationLinear_injective hkn
    change ars02EvaluationHom (G := ℝ) (ars02Coefficient hkn (b S)) =
      ars02EvaluationHom (G := ℝ) (v S)
    rw [ars02EvaluationHom_ars02Coefficient]
    exact (ars02EvaluationLinear_single S.1).symm
  have hcoeff_span :
      ∀ f : Slice n k → ℝ, f ∈ Submodule.span ℝ (Set.range b) →
        ars02Coefficient hkn f ∈ Submodule.span ℝ (Set.range v) := by
    intro f hf
    apply Submodule.span_induction (R := ℝ) (s := Set.range b) (p := fun f _ =>
      ars02Coefficient hkn f ∈ Submodule.span ℝ (Set.range v))
    · intro g hg
      obtain ⟨S, rfl⟩ := hg
      rw [hcoeff_single S]
      exact Submodule.subset_span ⟨S, rfl⟩
    · rw [show (0 : Slice n k → ℝ) = (fun _ => (0 : ℝ)) by
        funext x; rfl, ars02Coefficient_zero hkn]
      exact Submodule.zero_mem _
    · intro f g hf hg hF hG
      rw [show (f + g : Slice n k → ℝ) = (fun x => f x + g x) by
        funext x; rfl, ars02Coefficient_add hkn]
      exact Submodule.add_mem _ hF hG
    · intro c f hf hF
      rw [show (c • f : Slice n k → ℝ) = (fun x => c • f x) by
        funext x; rfl, ars02Coefficient_smul_real hkn]
      exact Submodule.smul_mem _ c hF
    · exact hf
  have hfilt :
      (fun x : Slice n k => GroupPolynomial.eval q sliceCoordinate x) ∈
        Slice.Fourier.polyFilt n k d :=
    groupPolynomial_eval_mem_polyFilt_real q hq
  have hfspan :
      (fun x : Slice n k => GroupPolynomial.eval q sliceCoordinate x) ∈
        Submodule.span ℝ (Set.range b) := by
    rw [ars02FilteredMonomialSpan_eq_polyFilt hkn hd]
    exact hfilt
  have ha_span := hcoeff_span _ hfspan
  intro S hS
  let evS : (ars02Supports n k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => a S
      map_add' := by intro a b; rfl
      map_smul' := by intro c a; rfl }
  have hker : Submodule.span ℝ (Set.range v) ≤ evS.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T, rfl⟩
    apply LinearMap.mem_ker.mpr
    have hT := T.2
    have hne : T.1 ≠ S := by
      intro h
      have hcard : T.1.1.card = S.1.card := congrArg (fun U : ars02Supports n k => U.1.card) h
      omega
    simp [evS, v, hne]
  have : ars02Coefficient hkn
      (fun x => GroupPolynomial.eval q sliceCoordinate x) ∈ evS.ker :=
    hker ha_span
  exact LinearMap.mem_ker.mp this

lemma ars02Coefficient_map_addHom {n k : ℕ} {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] (hkn : k ≤ n) (φ : G →+ H)
    (f : Slice n k → G) :
    ars02Coefficient hkn (fun x => φ (f x)) =
      fun S => φ (ars02Coefficient hkn f S) := by
  apply (ars02EvaluationHom_bijective hkn).1
  rw [ars02EvaluationHom_ars02Coefficient]
  ext x
  rw [ars02EvaluationHom_apply]
  calc
    φ (f x) = φ (∑ S : ars02Supports n k,
        if S.1 ⊆ x.1 then ars02Coefficient hkn f S else 0) := by
      rw [← ars02EvaluationHom_apply]
      exact congrArg φ (congrFun (ars02EvaluationHom_ars02Coefficient hkn f) x).symm
    _ = ∑ S : ars02Supports n k,
        φ (if S.1 ⊆ x.1 then ars02Coefficient hkn f S else 0) := by
      simp
    _ = ∑ S : ars02Supports n k,
        if S.1 ⊆ x.1 then φ (ars02Coefficient hkn f S) else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      by_cases h : S.1 ⊆ x.1 <;> simp [h]

/-- The cast `ℤ → ℝ` as an additive homomorphism. -/
noncomputable def intCastAddHom : ℤ →+ ℝ :=
  { toFun := fun z => (z : ℝ)
    map_zero' := by simp
    map_add' := by intro a b; simp }

/-- The additive homomorphism `z ↦ z • c` from `ℤ` to `G`. -/
noncomputable def intToAddHom {G : Type*} [AddCommGroup G] (c : G) : ℤ →+ G :=
  { toFun := fun z => z • c
    map_zero' := by simp
    map_add' := by intro a b; simp [add_smul] }

lemma ars02Coefficient_single_int_supported {n k d : ℕ}
    (hkn : k ≤ n) (hd : d ≤ min k (n - k))
    (A : Finset (Fin n)) (hA : A.card ≤ d) :
    ∀ S : ars02Supports n k, d < S.1.card →
      ars02Coefficient hkn
        (fun x => GroupPolynomial.eval
          (⟨[((1 : ℤ), A)]⟩ : GroupPolynomial (Fin n) ℤ) sliceCoordinate x) S = 0 := by
  let qZ : GroupPolynomial (Fin n) ℤ := ⟨[(1, A)]⟩
  let qR : GroupPolynomial (Fin n) ℝ := ⟨[(1, A)]⟩
  have hqR : qR.HasDegreeAtMost d := by
    intro t ht
    change t ∈ [(1, A)] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact hA
  have hmap :
      (fun x : Slice n k => intCastAddHom
          (GroupPolynomial.eval qZ sliceCoordinate x)) =
        (fun x => GroupPolynomial.eval qR sliceCoordinate x) := by
    funext x
    simp [qZ, qR, GroupPolynomial.eval, monomialEval_sliceCoordinate,
          intCastAddHom]
  intro S hS
  have hnat := ars02Coefficient_map_addHom hkn intCastAddHom
    (fun x => GroupPolynomial.eval qZ sliceCoordinate x)
  have hcast := congrFun hnat S
  rw [hmap] at hcast
  have hreal := ars02Coefficient_supported_real hkn hd qR hqR S hS
  have hz : (ars02Coefficient hkn
        (fun x => GroupPolynomial.eval qZ sliceCoordinate x) S : ℤ) = 0 := by
    apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℝ)))
    calc
      ((ars02Coefficient hkn
        (fun x => GroupPolynomial.eval qZ sliceCoordinate x) S : ℤ) : ℝ) =
          intCastAddHom (ars02Coefficient hkn
            (fun x => GroupPolynomial.eval qZ sliceCoordinate x) S) := rfl
      _ = ars02Coefficient hkn (fun x => GroupPolynomial.eval qR sliceCoordinate x) S :=
        hcast.symm
      _ = ((0 : ℤ) : ℝ) := by simpa using hreal
  exact hz

lemma ars02Coefficient_single_group_supported {n k d : ℕ} {G : Type*}
    [AddCommGroup G] (hkn : k ≤ n) (hd : d ≤ min k (n - k))
    (c : G) (A : Finset (Fin n)) (hA : A.card ≤ d) :
    ∀ S : ars02Supports n k, d < S.1.card →
      ars02Coefficient hkn
        (fun x => GroupPolynomial.eval
          (⟨[(c, A)]⟩ : GroupPolynomial (Fin n) G) sliceCoordinate x) S = 0 := by
  let qZ : GroupPolynomial (Fin n) ℤ := ⟨[((1 : ℤ), A)]⟩
  let qG : GroupPolynomial (Fin n) G := ⟨[(c, A)]⟩
  have hmap :
      (fun x : Slice n k => intToAddHom c
          (GroupPolynomial.eval qZ sliceCoordinate x)) =
        (fun x => GroupPolynomial.eval qG sliceCoordinate x) := by
    funext x
    simp [qZ, qG, GroupPolynomial.eval, monomialEval_sliceCoordinate,
      intToAddHom]
  intro S hS
  have hnat := ars02Coefficient_map_addHom hkn (intToAddHom c)
    (fun x => GroupPolynomial.eval qZ sliceCoordinate x)
  have hcast := congrFun hnat S
  rw [hmap] at hcast
  have hz := ars02Coefficient_single_int_supported hkn hd A hA S hS
  rw [hcast, hz]
  simp

lemma ars02Coefficient_supported_group_lower {n k d : ℕ} {G : Type*}
    [AddCommGroup G] (hkn : k ≤ n) (hd : d ≤ min k (n - k))
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d) :
    ∀ S : ars02Supports n k, d < S.1.card →
      ars02Coefficient hkn
        (fun x => GroupPolynomial.eval p sliceCoordinate x) S = 0 := by
  cases p with
  | mk terms =>
      induction terms with
      | nil =>
          intro S hS
          have hzero := ars02Coefficient_zero (G := G) hkn
          rw [show (fun x : Slice n k =>
              GroupPolynomial.eval ({ terms := [] } : GroupPolynomial (Fin n) G)
                sliceCoordinate x) = (fun _ => (0 : G)) by
              funext x; rfl, hzero]
          simp
      | cons t ts ih =>
          intro S hS
          have ht : t.2.card ≤ d := hp t (by simp)
          have hts : ({ terms := ts } : GroupPolynomial (Fin n) G).HasDegreeAtMost d := by
            intro u hu
            exact hp u (by simp [hu])
          have hterm := ars02Coefficient_single_group_supported hkn hd t.1 t.2 ht S hS
          have htail := ih hts S hS
          have hadd := ars02Coefficient_add hkn
            (fun x => GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x)
            (fun x => GroupPolynomial.eval ({ terms := ts } : GroupPolynomial (Fin n) G)
              sliceCoordinate x)
          rw [show (fun x : Slice n k =>
              GroupPolynomial.eval ({ terms := t :: ts } : GroupPolynomial (Fin n) G)
                sliceCoordinate x) =
              (fun x => GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x) +
              (fun x => GroupPolynomial.eval ({ terms := ts } : GroupPolynomial (Fin n) G)
                  sliceCoordinate x) by
              funext x; rfl]
          rw [show
              (fun x : Slice n k =>
                  GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x) +
                (fun x => GroupPolynomial.eval ({ terms := ts } : GroupPolynomial (Fin n) G)
                  sliceCoordinate x) =
              (fun x => GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x +
                GroupPolynomial.eval ({ terms := ts } : GroupPolynomial (Fin n) G)
                  sliceCoordinate x) by
              funext x; rfl, hadd]
          have hterm' : ars02Coefficient hkn
              (fun x => GroupPolynomial.monomialEval sliceCoordinate t.1 t.2 x) S = 0 := by
            simpa [GroupPolynomial.eval] using hterm
          simp [hterm', htail]

/-- The graded part of Proposition 2.10 of TR26-152: if `f : Slice n k → G` is the restriction of
a polynomial of degree at most `d`, its ARS02 coefficients vanish on supports of size greater
than `d`. -/
theorem ars02Coefficient_supported_of_groupPolynomial
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d) :
    ∀ S : ars02Supports n k, d < S.1.card →
      ars02Coefficient hkn
        (fun x => GroupPolynomial.eval p sliceCoordinate x) S = 0 := by
  intro S hS
  have hcard := (mem_ars02Supports_iff S.1).mp S.2 |>.1
  by_cases hd : d ≤ min k (n - k)
  · exact ars02Coefficient_supported_group_lower hkn hd p hp S hS
  · omega

/-- Every restriction to `Slice n k` of a polynomial of degree at most `d` is also the restriction
of a polynomial of degree at most `d` all of whose monomials are ARS02 supports. -/
theorem exists_ars02BallotPolynomial
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d) :
    ∃ q : GroupPolynomial (Fin n) G,
      q.HasDegreeAtMost d ∧
      (∀ t ∈ q.terms, ars02Support (n := n) (k := k) t.2) ∧
      ∀ x : Slice n k,
        GroupPolynomial.eval q sliceCoordinate x =
          GroupPolynomial.eval p sliceCoordinate x := by
  classical
  let f : Slice n k → G :=
    fun x => GroupPolynomial.eval p sliceCoordinate x
  let a : ars02Supports n k → G := ars02Coefficient hkn f
  have ha : ∀ S : ars02Supports n k, d < S.1.card → a S = 0 := by
    intro S hS
    exact ars02Coefficient_supported_of_groupPolynomial hkn p hp S hS
  let q : GroupPolynomial (Fin n) G :=
    ⟨((Finset.univ : Finset (ars02Supports n k)).filter
        (fun S => S.1.card ≤ d)).toList.map (fun S => (a S, S.1))⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · intro t ht
    change t ∈ ((Finset.univ : Finset (ars02Supports n k)).filter
      (fun S => S.1.card ≤ d)).toList.map _ at ht
    rcases List.mem_map.mp ht with ⟨S, hS, rfl⟩
    exact Finset.mem_filter.mp (Finset.mem_toList.mp hS) |>.2
  · intro t ht
    change t ∈ ((Finset.univ : Finset (ars02Supports n k)).filter
      (fun S => S.1.card ≤ d)).toList.map _ at ht
    rcases List.mem_map.mp ht with ⟨S, hS, rfl⟩
    exact (mem_ars02Supports_iff S.1).mp S.2
  · intro x
    change GroupPolynomial.eval q sliceCoordinate x = f x
    simp only [q, GroupPolynomial.eval]
    simp only [List.map_map, Function.comp_def]
    change
      (((Finset.univ : Finset (ars02Supports n k)).filter
        (fun S => S.1.card ≤ d)).toList.map
          (fun S => GroupPolynomial.monomialEval sliceCoordinate (a S) S.1 x)).sum =
        f x
    rw [← List.sum_toFinset
      (f := fun S : ars02Supports n k =>
        GroupPolynomial.monomialEval sliceCoordinate (a S) S.1 x)
      (Finset.nodup_toList ((Finset.univ : Finset (ars02Supports n k)).filter
        (fun S => S.1.card ≤ d)))]
    calc
      (∑ S ∈ (((Finset.univ : Finset (ars02Supports n k)).filter
          (fun S => S.1.card ≤ d)).toList.toFinset),
          GroupPolynomial.monomialEval sliceCoordinate (a S) S.1 x) =
        ∑ S : ars02Supports n k,
          if S.1.card ≤ d then
            GroupPolynomial.monomialEval sliceCoordinate (a S) S.1 x else 0 := by
        simp only [Finset.toList_toFinset]
        rw [Finset.sum_filter]
      _ = ∑ S : ars02Supports n k,
          if S.1.card ≤ d then (if S.1 ⊆ x.1 then a S else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [monomialEval_sliceCoordinate]
      _ = ∑ S : ars02Supports n k,
          if S.1 ⊆ x.1 then a S else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        by_cases hcard : S.1.card ≤ d
        · simp [hcard]
        · have hzero : a S = 0 := ha S (Nat.lt_of_not_ge hcard)
          simp [hcard, hzero]
      _ = ars02EvaluationHom a x := rfl
      _ = f x := congrFun (ars02EvaluationHom_ars02Coefficient hkn f) x

end Slice.LowDegreeTest
