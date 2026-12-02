import Slice.LowDegreeTest.ARS02Graded
import Slice.LowDegreeTest.Matching.Polynomial
import Slice.Colex.Basic

/-!
# TR26-152 Proposition 4.1: matchings characterize low degree

Proposition 4.1: a function on `{0,1}^n₁ × Slice (2 n₀) n₀` has degree at most `d` if and only
if its restriction along every perfect matching has degree at most `d` (`proposition41_mixed`).
The forward direction is `isPolynomialOfDegreeAtMost_matchingRestriction_mixed`. For the converse,
write `f` in the Anstee–Rónyai–Sali (ARS02) ballot basis, take a top support in the graded order
`paperGradedLexLt` of the paper, and choose a matching from that support; the leading coefficient
of the restriction then witnesses the degree.
-/

namespace Slice.LowDegreeTest

open Gaussian
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

/-! ### Canonical ballot realization of a slice function -/

/-- The polynomial on `Fin n` whose terms are the nonzero ARS02 ballot-basis coefficients of
`f : Slice n k → G`, each on its ballot support. -/
noncomputable def ars02BallotPolynomial
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (f : Slice n k → G) : GroupPolynomial (Fin n) G :=
  ⟨((Finset.univ : Finset (ars02Supports n k)).filter
      (fun S => ars02Coefficient hkn f S ≠ 0)).toList.map
    (fun S => (ars02Coefficient hkn f S, S.1))⟩

lemma ars02BallotPolynomial_support
    {n k : ℕ} {G : Type*} [AddCommGroup G]
  (hkn : k ≤ n) (f : Slice n k → G) :
    ∀ t ∈ (ars02BallotPolynomial hkn f).terms,
      ars02Support (n := n) (k := k) t.2 := by
  intro t ht
  change t ∈ ((Finset.univ : Finset (ars02Supports n k)).filter _).toList.map _ at ht
  rcases List.mem_map.mp ht with ⟨S, hS, rfl⟩
  exact (mem_ars02Supports_iff S.1).mp S.2

lemma eval_ars02BallotPolynomial
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (f : Slice n k → G) (x : Slice n k) :
    GroupPolynomial.eval (ars02BallotPolynomial hkn f) sliceCoordinate x =
      f x := by
  classical
  simp only [ars02BallotPolynomial, GroupPolynomial.eval]
  simp only [List.map_map, Function.comp_def]
  change
    (((Finset.univ : Finset (ars02Supports n k)).filter
      (fun S => ars02Coefficient hkn f S ≠ 0)).toList.map (fun S =>
      GroupPolynomial.monomialEval sliceCoordinate
        (ars02Coefficient hkn f S) S.1 x)).sum = f x
  let carriers := (Finset.univ : Finset (ars02Supports n k)).filter
    (fun S => ars02Coefficient hkn f S ≠ 0)
  rw [← List.sum_toFinset
    (f := fun S : ars02Supports n k =>
      GroupPolynomial.monomialEval sliceCoordinate
        (ars02Coefficient hkn f S) S.1 x)
    (Finset.nodup_toList carriers)]
  simp only [Finset.toList_toFinset]
  calc
    (∑ S ∈ carriers,
        GroupPolynomial.monomialEval sliceCoordinate
          (ars02Coefficient hkn f S) S.1 x) =
      ars02EvaluationHom (ars02Coefficient hkn f) x := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S hS
        by_cases hzero : ars02Coefficient hkn f S = 0
        · simp [hzero]
        · rw [ite_eq_left hzero, monomialEval_sliceCoordinate]
        
      
    _ = f x := congrFun (ars02EvaluationHom_ars02Coefficient hkn f) x

/-! ### Finite top-support selection in the paper order -/

/-- The colex rank `∑_{x ∈ S} 2^x` of a finite subset of `Fin m`; on sets of equal size it is
strictly monotone for `paperColexLt`. -/
def finsetColexRank {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ∑ x ∈ S, (2 : ℕ) ^ (x : ℕ)

lemma paperColexLt_finsetColexRank_lt {m r : ℕ} {I J : Finset (Fin m)}
    (hI : I.card = r) (hJ : J.card = r) (h : paperColexLt I J) :
    finsetColexRank I < finsetColexRank J := by
  simpa [finsetColexRank, Slice.colexRank] using
    (show Slice.colexRank ⟨I, hI⟩ < Slice.colexRank ⟨J, hJ⟩ from by
      apply Slice.colexRank_lt_of_colexLT
      exact h)

/-- Every nonempty family of subsets of `Fin m` has an element that is maximal for the graded
order `paperGradedLexLt`. -/
theorem exists_paperGradedLex_max_finset {m : ℕ}
    (A : Finset (Finset (Fin m))) (hA : A.Nonempty) :
    ∃ T ∈ A, ∀ S ∈ A, ¬paperGradedLexLt T S := by
  classical
  let cardImage := A.image Finset.card
  have hcardImage : cardImage.Nonempty := by
    rcases hA with ⟨T, hT⟩
    exact ⟨T.card, Finset.mem_image.mpr ⟨T, hT, rfl⟩⟩
  let D := cardImage.max' hcardImage
  have hDmem : D ∈ cardImage := Finset.max'_mem cardImage hcardImage
  rcases Finset.mem_image.mp hDmem with ⟨T₀, hT₀, hT₀card⟩
  let Amax := A.filter (fun S => S.card = D)
  have hAmax : Amax.Nonempty := by
    exact ⟨T₀, Finset.mem_filter.mpr ⟨hT₀, hT₀card⟩⟩
  let rankImage := Amax.image finsetColexRank
  have hrankImage : rankImage.Nonempty := by
    rcases hAmax with ⟨T, hT⟩
    exact ⟨finsetColexRank T, Finset.mem_image.mpr ⟨T, hT, rfl⟩⟩
  let R := rankImage.max' hrankImage
  have hRmem : R ∈ rankImage := Finset.max'_mem rankImage hrankImage
  rcases Finset.mem_image.mp hRmem with ⟨T, hT, hTR⟩
  have hTmem : T ∈ A := (Finset.mem_filter.mp hT).1
  have hTcard : T.card = D := (Finset.mem_filter.mp hT).2
  refine ⟨T, hTmem, ?_⟩
  intro S hS hTS
  rcases hTS with hcard_lt | ⟨hcard_eq, hcolex⟩
  · have hSle : S.card ≤ D := by
      have hSimage : S.card ∈ cardImage := Finset.mem_image.mpr ⟨S, hS, rfl⟩
      exact Finset.le_max' cardImage S.card hSimage
    omega
  · have hScard : S.card = D := hcard_eq.symm.trans hTcard
    have hSmax : S ∈ Amax := Finset.mem_filter.mpr ⟨hS, hScard⟩
    have hSrank : finsetColexRank S ∈ rankImage :=
      Finset.mem_image.mpr ⟨S, hSmax, rfl⟩
    have hlt : finsetColexRank T < finsetColexRank S := by
      exact paperColexLt_finsetColexRank_lt hcard_eq rfl hcolex
    have hTle : finsetColexRank T ≤ R := by
      rw [← hTR]
    have hSle : finsetColexRank S ≤ R :=
      Finset.le_max' rankImage _ hSrank
    omega

/-! ### Boolean-cube coefficient uniqueness

Evaluating a group polynomial at Boolean indicator points gives the triangular
subset sums of its coefficients.  Strong induction on the support cardinality
therefore recovers every coefficient from the Boolean-cube function.  This is
the coefficient comparison used after the matching substitution in the reverse
direction of Proposition 4.1.
-/

/-- The point of the cube `BooleanCube n` that is the indicator of `S`. -/
def booleanCubePoint {n : ℕ} (S : Finset (Fin n)) : BooleanCube n :=
  fun i => if i ∈ S then true else false

lemma eval_booleanCubePoint_eq_sum_coeff_subset
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (S : Finset (Fin n)) :
    GroupPolynomial.eval p (fun b k => b k) (booleanCubePoint S) =
      ∑ A : Finset (Fin n),
        if A ⊆ S then GroupPolynomial.coeff p A else 0 := by
  classical
  let coeffTerms : List (G × Finset (Fin n)) → Finset (Fin n) → G :=
    fun terms A => GroupPolynomial.coeff (⟨terms⟩ : GroupPolynomial (Fin n) G) A
  have hmono : ∀ (c : G) (A : Finset (Fin n)),
      GroupPolynomial.monomialEval (fun b k => b k) c A
          (booleanCubePoint S) = if A ⊆ S then c else 0 := by
    intro c A
    unfold GroupPolynomial.monomialEval
    by_cases hAS : A ⊆ S
    · have hall : ∀ i ∈ A, (booleanCubePoint S) i = true := by
        intro i hi
        simp [booleanCubePoint, hAS hi]
      rw [ite_eq_left hall, ite_eq_left hAS]
    · have hnot : ¬(∀ i ∈ A, (booleanCubePoint S) i = true) := by
        intro hall
        apply hAS
        intro i hi
        have hi' := hall i hi
        simpa [booleanCubePoint] using hi'
      simp [hAS, hnot]
  have haggregate : ∀ terms : List (G × Finset (Fin n)),
      (terms.map (fun t =>
        GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2
          (booleanCubePoint S))).sum =
        ∑ A : Finset (Fin n), if A ⊆ S then coeffTerms terms A else 0 := by
    intro terms
    induction terms with
    | nil => simp [coeffTerms, GroupPolynomial.coeff]
    | cons t ts ih =>
        rcases t with ⟨c, B⟩
        have hsplit : ∀ A : Finset (Fin n),
            (if A ⊆ S then
                (if B = A then c else 0) + coeffTerms ts A
              else 0) =
              (if A ⊆ S then (if B = A then c else 0) else 0) +
                (if A ⊆ S then coeffTerms ts A else 0) := by
          intro A
          by_cases hAS : A ⊆ S <;> simp [hAS]
        have hhead :
            (∑ A : Finset (Fin n),
              if A ⊆ S then (if B = A then c else 0) else 0) =
              if B ⊆ S then c else 0 := by
          have hsingle :
              (Finset.univ.sum (fun A : Finset (Fin n) =>
                if A ⊆ S then (if B = A then c else 0) else 0)) =
                (if B ⊆ S then if B = B then c else 0 else 0) := by
            refine Finset.sum_eq_single B
              (f := fun A : Finset (Fin n) =>
                if A ⊆ S then (if B = A then c else 0) else 0)
              (s := (Finset.univ : Finset (Finset (Fin n)))) ?_ ?_
            · intro A _ hne
              have hne' : B ≠ A := Ne.symm hne
              simp [hne']
            · intro hnot
              exact (hnot (Finset.mem_univ B)).elim
          simpa using hsingle
        simp only [List.map_cons, List.sum_cons]
        have hcoeff_cons : coeffTerms ((c, B) :: ts) =
            fun A => (if B = A then c else 0) + coeffTerms ts A := by
          funext A
          simp [coeffTerms, GroupPolynomial.coeff]
        rw [hcoeff_cons]
        change
          GroupPolynomial.monomialEval (fun b k => b k) c B
              (booleanCubePoint S) +
            (List.map (fun t =>
              GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2
                (booleanCubePoint S)) ts).sum =
            ∑ A : Finset (Fin n),
              if A ⊆ S then (if B = A then c else 0) + coeffTerms ts A
              else 0
        have hsum_split :
            (∑ A : Finset (Fin n),
              if A ⊆ S then (if B = A then c else 0) + coeffTerms ts A
              else 0) =
              (∑ A : Finset (Fin n),
                if A ⊆ S then (if B = A then c else 0) else 0) +
                ∑ A : Finset (Fin n), if A ⊆ S then coeffTerms ts A else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro A hA
          exact hsplit A
        rw [hsum_split, hhead, hmono, ih]
  cases p with
  | mk terms =>
      change
        (terms.map (fun t =>
          GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2
            (booleanCubePoint S))).sum = _
      simpa [coeffTerms] using haggregate terms

/-- Two polynomials on `Fin n` that agree as functions on `BooleanCube n` have the same
coefficient on every support. -/
theorem coeff_booleanCube_eq_of_eval_eq
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (Fin n) G)
    (hEq : ∀ b : BooleanCube n,
      GroupPolynomial.eval p (fun b k => b k) b =
        GroupPolynomial.eval q (fun b k => b k) b) :
    ∀ S : Finset (Fin n), GroupPolynomial.coeff p S =
      GroupPolynomial.coeff q S := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind d ih =>
      have hEqS := hEq (booleanCubePoint S)
      rw [eval_booleanCubePoint_eq_sum_coeff_subset p S,
        eval_booleanCubePoint_eq_sum_coeff_subset q S] at hEqS
      have hdiff :
          ((∑ A : Finset (Fin n),
            if A ⊆ S then GroupPolynomial.coeff p A else 0) -
              (∑ A : Finset (Fin n),
                if A ⊆ S then GroupPolynomial.coeff q A else 0)) = 0 :=
        sub_eq_zero.mpr hEqS
      rw [← Finset.sum_sub_distrib] at hdiff
      have hnormalize :
          (∑ A : Finset (Fin n),
            ((if A ⊆ S then GroupPolynomial.coeff p A else 0) -
              (if A ⊆ S then GroupPolynomial.coeff q A else 0))) =
            ∑ A : Finset (Fin n),
              (if A ⊆ S then GroupPolynomial.coeff p A - GroupPolynomial.coeff q A
              else 0) := by
        apply Finset.sum_congr rfl
        intro A hA
        by_cases hAS : A ⊆ S <;> simp [hAS]
      rw [hnormalize] at hdiff
      have hsingle :
          (Finset.univ.sum (fun A : Finset (Fin n) =>
            (if A ⊆ S then GroupPolynomial.coeff p A - GroupPolynomial.coeff q A
            else 0))) =
            (if S ⊆ S then GroupPolynomial.coeff p S - GroupPolynomial.coeff q S
            else 0) := by
        refine Finset.sum_eq_single S
          (f := fun A : Finset (Fin n) =>
            (if A ⊆ S then GroupPolynomial.coeff p A - GroupPolynomial.coeff q A
            else 0))
          (s := (Finset.univ : Finset (Finset (Fin n)))) ?_ ?_
        · intro A _ hne
          by_cases hAS : A ⊆ S
          · have hproper : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hne⟩
            have hlt : A.card < d := by
              simpa [hcard] using Finset.card_lt_card hproper
            rw [ite_eq_left hAS, ih A.card hlt A rfl]
            simp
          · simp [hAS]
        · intro hnot
          exact (hnot (Finset.mem_univ S)).elim
      rw [hsingle] at hdiff
      exact sub_eq_zero.mp (by simpa using hdiff)

/-- The indicator of `S`, as a Boolean function on `ι`. -/
def indicatorCoordinate {ι : Type*} [DecidableEq ι]
    (S : Finset ι) : ι → Bool := fun i => if i ∈ S then true else false

lemma eval_indicatorCoordinate_eq_sum_coeff_subset
    {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (p : GroupPolynomial ι G) (S : Finset ι) :
    GroupPolynomial.eval p (fun _ i => indicatorCoordinate S i) S =
      ∑ A : Finset ι, if A ⊆ S then GroupPolynomial.coeff p A else 0 := by
  classical
  let coeffTerms : List (G × Finset ι) → Finset ι → G :=
    fun terms A => GroupPolynomial.coeff (⟨terms⟩ : GroupPolynomial ι G) A
  have hmono : ∀ (c : G) (A : Finset ι),
      GroupPolynomial.monomialEval (fun _ i => indicatorCoordinate S i) c A S =
        if A ⊆ S then c else 0 := by
    intro c A
    unfold GroupPolynomial.monomialEval
    by_cases hAS : A ⊆ S
    · have hall : ∀ i ∈ A, indicatorCoordinate S i = true := by
        intro i hi
        simp [indicatorCoordinate, hAS hi]
      rw [ite_eq_left hall, ite_eq_left hAS]
    · have hnot : ¬(∀ i ∈ A, indicatorCoordinate S i = true) := by
        intro hall
        apply hAS
        intro i hi
        have hi' := hall i hi
        simpa [indicatorCoordinate] using hi'
      rw [ite_eq_right hnot, ite_eq_right hAS]
  have haggregate : ∀ terms : List (G × Finset ι),
      (terms.map (fun t =>
        GroupPolynomial.monomialEval (fun _ i => indicatorCoordinate S i)
          t.1 t.2 S)).sum =
        ∑ A : Finset ι, if A ⊆ S then coeffTerms terms A else 0 := by
    intro terms
    induction terms with
    | nil => simp [coeffTerms, GroupPolynomial.coeff]
    | cons t ts ih =>
        rcases t with ⟨c, B⟩
        have hsplit : ∀ A : Finset ι,
            (if A ⊆ S then (if B = A then c else 0) + coeffTerms ts A
              else 0) =
              (if A ⊆ S then (if B = A then c else 0) else 0) +
                (if A ⊆ S then coeffTerms ts A else 0) := by
          intro A
          by_cases hAS : A ⊆ S <;> simp [hAS]
        have hhead :
            (∑ A : Finset ι,
              if A ⊆ S then (if B = A then c else 0) else 0) =
              if B ⊆ S then c else 0 := by
          have hsingle :
              (Finset.univ.sum (fun A : Finset ι =>
                if A ⊆ S then (if B = A then c else 0) else 0)) =
                (if B ⊆ S then if B = B then c else 0 else 0) := by
            refine Finset.sum_eq_single B
              (f := fun A : Finset ι =>
                if A ⊆ S then (if B = A then c else 0) else 0)
              (s := (Finset.univ : Finset (Finset ι))) ?_ ?_
            · intro A _ hne
              have hne' : B ≠ A := Ne.symm hne
              simp [hne']
            · intro hnot
              exact (hnot (Finset.mem_univ B)).elim
          simpa using hsingle
        simp only [List.map_cons, List.sum_cons]
        have hcoeff_cons : coeffTerms ((c, B) :: ts) =
            fun A => (if B = A then c else 0) + coeffTerms ts A := by
          funext A
          simp [coeffTerms, GroupPolynomial.coeff]
        rw [hcoeff_cons]
        change
          GroupPolynomial.monomialEval (fun _ i => indicatorCoordinate S i)
              c B S +
            (List.map (fun t =>
              GroupPolynomial.monomialEval (fun _ i => indicatorCoordinate S i)
                t.1 t.2 S) ts).sum =
            ∑ A : Finset ι,
              if A ⊆ S then (if B = A then c else 0) + coeffTerms ts A
              else 0
        have hsum_split :
            (∑ A : Finset ι,
              if A ⊆ S then (if B = A then c else 0) + coeffTerms ts A
              else 0) =
              (∑ A : Finset ι,
                if A ⊆ S then (if B = A then c else 0) else 0) +
                ∑ A : Finset ι, if A ⊆ S then coeffTerms ts A else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro A hA
          exact hsplit A
        rw [hsum_split, hhead, hmono, ih]
  cases p with
  | mk terms =>
      change
        (terms.map (fun t =>
          GroupPolynomial.monomialEval (fun _ i => indicatorCoordinate S i)
            t.1 t.2 S)).sum = _
      simpa [coeffTerms] using haggregate terms

/-- Two polynomials on a finite variable type that agree at every indicator point have the same
coefficient on every support. -/
theorem coeff_groupPolynomial_eq_of_eval_indicator_eq
    {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (p q : GroupPolynomial ι G)
    (hEq : ∀ S : Finset ι,
      GroupPolynomial.eval p (fun _ i => indicatorCoordinate S i) S =
        GroupPolynomial.eval q (fun _ i => indicatorCoordinate S i) S) :
    ∀ S : Finset ι, GroupPolynomial.coeff p S =
      GroupPolynomial.coeff q S := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind d ih =>
      have hEqS := hEq S
      rw [eval_indicatorCoordinate_eq_sum_coeff_subset p S,
        eval_indicatorCoordinate_eq_sum_coeff_subset q S] at hEqS
      have hdiff :
          ((∑ A : Finset ι,
            if A ⊆ S then GroupPolynomial.coeff p A else 0) -
              (∑ A : Finset ι,
                if A ⊆ S then GroupPolynomial.coeff q A else 0)) = 0 :=
        sub_eq_zero.mpr hEqS
      rw [← Finset.sum_sub_distrib] at hdiff
      have hnormalize :
          (∑ A : Finset ι,
            ((if A ⊆ S then GroupPolynomial.coeff p A else 0) -
              (if A ⊆ S then GroupPolynomial.coeff q A else 0))) =
            ∑ A : Finset ι,
              (if A ⊆ S then GroupPolynomial.coeff p A -
                GroupPolynomial.coeff q A else 0) := by
        apply Finset.sum_congr rfl
        intro A hA
        by_cases hAS : A ⊆ S <;> simp [hAS]
      rw [hnormalize] at hdiff
      have hsingle :
          (Finset.univ.sum (fun A : Finset ι =>
            (if A ⊆ S then GroupPolynomial.coeff p A -
              GroupPolynomial.coeff q A else 0))) =
            (if S ⊆ S then GroupPolynomial.coeff p S -
              GroupPolynomial.coeff q S else 0) := by
        refine Finset.sum_eq_single S
          (f := fun A : Finset ι =>
            (if A ⊆ S then GroupPolynomial.coeff p A -
              GroupPolynomial.coeff q A else 0))
          (s := (Finset.univ : Finset (Finset ι))) ?_ ?_
        · intro A _ hne
          by_cases hAS : A ⊆ S
          · have hproper : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hne⟩
            have hlt : A.card < d := by
              simpa [hcard] using Finset.card_lt_card hproper
            rw [ite_eq_left hAS, ih A.card hlt A rfl]
            simp
          · simp [hAS]
        · intro hnot
          exact (hnot (Finset.mem_univ S)).elim
      rw [hsingle] at hdiff
      exact sub_eq_zero.mp (by simpa using hdiff)

lemma coeff_matching_eq_of_eval_eq
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hEq : ∀ x : BooleanCube n₁, ∀ b : BooleanCube n₀,
      GroupPolynomial.eval p
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) (x, b) =
        GroupPolynomial.eval q
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) (x, b)) :
    ∀ S : Finset (MatchingVariable n₁ n₀),
      GroupPolynomial.coeff p S = GroupPolynomial.coeff q S := by
  intro S
  apply coeff_groupPolynomial_eq_of_eval_indicator_eq p q
  intro S'
  let xS : BooleanCube n₁ := fun i =>
    if Sum.inl i ∈ S' then true else false
  let bS : BooleanCube n₀ := fun k =>
    if Sum.inr k ∈ S' then true else false
  have hcoord : ∀ v : MatchingVariable n₁ n₀,
      matchingCoordinate (n₁ := n₁) (n₀ := n₀) (xS, bS) v =
        indicatorCoordinate S' v := by
    intro v
    cases v with
    | inl i => simp [matchingCoordinate, xS, indicatorCoordinate]
    | inr k => simp [matchingCoordinate, bS, indicatorCoordinate]
  have hmono : ∀ (c : G) (A : Finset (MatchingVariable n₁ n₀)),
      GroupPolynomial.monomialEval (fun _ v => indicatorCoordinate S' v)
          c A S' =
        GroupPolynomial.monomialEval
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) c A (xS, bS) := by
    intro c A
    simp only [GroupPolynomial.monomialEval]
    have hall :
        (∀ i ∈ A, indicatorCoordinate S' i = true) ↔
          ∀ i ∈ A,
            matchingCoordinate (n₁ := n₁) (n₀ := n₀) (xS, bS) i = true := by
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      rw [hcoord i]
    by_cases hleft : ∀ i ∈ A, indicatorCoordinate S' i = true
    · have hright := hall.mp hleft
      rw [ite_eq_left hleft, ite_eq_left hright]
    · have hright : ¬(∀ i ∈ A,
          matchingCoordinate (n₁ := n₁) (n₀ := n₀) (xS, bS) i = true) := by
        intro h
        exact hleft (hall.mpr h)
      rw [ite_eq_right hleft, ite_eq_right hright]
  have heval : ∀ r : GroupPolynomial (MatchingVariable n₁ n₀) G,
      GroupPolynomial.eval r (fun _ v => indicatorCoordinate S' v) S' =
        GroupPolynomial.eval r
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) (xS, bS) := by
    intro r
    cases r with
    | mk terms =>
        induction terms with
        | nil => simp [GroupPolynomial.eval]
        | cons t ts ih =>
            rcases t with ⟨c, A⟩
            simp only [GroupPolynomial.eval, List.map_cons, List.sum_cons]
            rw [hmono]
            simpa [GroupPolynomial.eval] using ih
  rw [heval p, heval q]
  exact hEq xS bS

/-! ### Additive-group interpolation on the Boolean factor

The mixed product basis uses the ordinary indicator monomials on the cube.
These declarations give its Möbius coefficients and filtered realization over
an arbitrary additive coefficient group, matching Fact 2.8 of TR26-152.
-/

/-- The Möbius coefficient `∑_{B ⊆ A} (-1)^(|A| - |B|) f(1_B)` of `f` at the monomial
`∏_{i ∈ A} x_i`, over an arbitrary additive group (Fact 2.8 of TR26-152). -/
noncomputable def cubeCoefficient
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) (A : Finset (Fin n)) : G :=
  ∑ B ∈ A.powerset,
    ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B)

lemma signed_superset_sum
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (B S : Finset (Fin n)) (hBS : B ⊆ S) :
    (∑ A ∈ S.powerset.filter (B ⊆ ·),
      ((-1 : ℤ) ^ (A.card - B.card)) • c) =
      if B = S then c else 0 := by
  classical
  let C := S \ B
  have hdisj : Disjoint C B := by
    simpa [C] using (Finset.disjoint_sdiff (s := B) (t := S)).symm
  have hCsub : C ⊆ S := Finset.sdiff_subset
  have hCempty : C = ∅ ↔ B = S := by
    constructor
    · intro hC
      apply Finset.Subset.antisymm hBS
      intro x hx
      by_contra hxB
      have hxC : x ∈ C := by
        change x ∈ S \ B
        exact Finset.mem_sdiff.mpr ⟨hx, hxB⟩
      rw [hC] at hxC
      simp at hxC
    · intro hBS'
      subst S
      simp [C]
  have hcancel : ∀ D : Finset (Fin n),
      (∑ U ∈ D.powerset, ((-1 : ℤ) ^ U.card) • c) =
        if D = ∅ then c else 0 := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | @insert a D ha ih =>
        rw [Finset.sum_powerset_insert ha]
        have hsecond :
            (∑ t ∈ D.powerset, ((-1 : ℤ) ^ (insert a t).card) • c) =
              -(∑ t ∈ D.powerset, ((-1 : ℤ) ^ t.card) • c) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro t ht
          have hat : a ∉ t := by
            intro hat
            exact ha ((Finset.mem_powerset.mp ht) hat)
          rw [Finset.card_insert_of_notMem hat]
          simp [pow_succ]
        rw [hsecond, ih]
        by_cases hD : D = ∅
        · simp [hD]
        · simp [hD]
  have himage : C.powerset.image (fun U => U ∪ B) =
      S.powerset.filter (B ⊆ ·) := by
    ext A
    constructor
    · intro hA
      rcases Finset.mem_image.mp hA with ⟨U, hU, rfl⟩
      have hUS : U ⊆ S := (Finset.mem_powerset.mp hU).trans hCsub
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hUS hBS, Finset.subset_union_right⟩
    · intro hA
      have hAS : A ⊆ S :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hBA : B ⊆ A := (Finset.mem_filter.mp hA).2
      refine Finset.mem_image.mpr ⟨A \ B, ?_, ?_⟩
      · simp only [Finset.mem_powerset]
        intro x hx
        change x ∈ S \ B
        exact Finset.mem_sdiff.mpr ⟨hAS (Finset.mem_sdiff.mp hx).1,
          (Finset.mem_sdiff.mp hx).2⟩
      · exact Finset.sdiff_union_of_subset hBA
  rw [← himage, Finset.sum_image]
  · calc
      (∑ U ∈ C.powerset,
          ((-1 : ℤ) ^ ((U ∪ B).card - B.card)) • c) =
          ∑ U ∈ C.powerset, ((-1 : ℤ) ^ U.card) • c := by
            apply Finset.sum_congr rfl
            intro U hU
            have hUB : Disjoint U B := by
              exact Finset.disjoint_of_subset_left
                (Finset.mem_powerset.mp hU) hdisj
            have hcard : (U ∪ B).card - B.card = U.card := by
              rw [Finset.card_union_of_disjoint hUB]
              omega
            rw [hcard]
      _ = if C = ∅ then c else 0 := hcancel C
      _ = if B = S then c else 0 := by simp [hCempty]
  · intro U hU V hV hUV
    have hUV' : U ∪ B = V ∪ B := by
      simpa using hUV
    apply Finset.Subset.antisymm
    · intro x hx
      have hxUV : x ∈ V ∪ B := by
        rw [← hUV']
        exact Finset.mem_union.mpr (Or.inl hx)
      by_contra hxnot
      have hxB : x ∈ B := by
        rcases Finset.mem_union.mp hxUV with hxV | hxB
        · exact (hxnot hxV).elim
        · exact hxB
      exact (Finset.disjoint_left.mp hdisj)
        ((Finset.mem_powerset.mp hU) hx) hxB
    · intro x hx
      have hxUV : x ∈ U ∪ B := by
        rw [hUV']
        exact Finset.mem_union.mpr (Or.inl hx)
      by_contra hxnot
      have hxB : x ∈ B := by
        rcases Finset.mem_union.mp hxUV with hxU | hxB
        · exact (hxnot hxU).elim
        · exact hxB
      exact (Finset.disjoint_left.mp hdisj)
        ((Finset.mem_powerset.mp hV) hx) hxB

lemma cubeCoefficient_subset_sum
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) (S : Finset (Fin n)) :
    (∑ A ∈ S.powerset, cubeCoefficient f A) =
      f (booleanCubePoint S) := by
  classical
  have hinner : ∀ A : Finset (Fin n), A ⊆ S →
      (∑ B ∈ A.powerset,
        ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B)) =
        ∑ B ∈ S.powerset,
          if B ⊆ A then
            ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B)
          else 0 := by
    intro A hAS
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext B
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro hB
        exact ⟨hB.trans hAS, hB⟩
      · intro hB
        exact hB.2
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powerset] at hB
      simp
  have hswap :
      (∑ A ∈ S.powerset, cubeCoefficient f A) =
        ∑ B ∈ S.powerset, ∑ A ∈ S.powerset.filter (B ⊆ ·),
          ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B) := by
    simp only [cubeCoefficient]
    calc
      (∑ A ∈ S.powerset, ∑ B ∈ A.powerset,
          ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B)) =
          ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
            if B ⊆ A then
              ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B)
            else 0 := by
              apply Finset.sum_congr rfl
              intro A hA
              exact hinner A (Finset.mem_powerset.mp hA)
      _ = ∑ B ∈ S.powerset, ∑ A ∈ S.powerset,
            if B ⊆ A then
              ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B)
            else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ B ∈ S.powerset, ∑ A ∈ S.powerset.filter (B ⊆ ·),
            ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B) := by
              apply Finset.sum_congr rfl
              intro B hB
              rw [Finset.sum_filter]
  rw [hswap]
  calc
    (∑ B ∈ S.powerset, ∑ A ∈ S.powerset.filter (B ⊆ ·),
        ((-1 : ℤ) ^ (A.card - B.card)) • f (booleanCubePoint B)) =
        ∑ B ∈ S.powerset,
          if B = S then f (booleanCubePoint B) else 0 := by
            apply Finset.sum_congr rfl
            intro B hB
            rw [signed_superset_sum (f (booleanCubePoint B)) B S
              (Finset.mem_powerset.mp hB)]
    _ = f (booleanCubePoint S) := by
      rw [Finset.sum_ite_eq' S.powerset S
        (fun B => f (booleanCubePoint B))]
      simp

/-- The polynomial on `Fin n` with the nonzero Möbius coefficients `cubeCoefficient f A` of `f`;
it evaluates to `f` on the cube. -/
noncomputable def cubePolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) : GroupPolynomial (Fin n) G :=
  ⟨((Finset.univ : Finset (Finset (Fin n))).filter
      (fun A => cubeCoefficient f A ≠ 0)).toList.map
    (fun A => (cubeCoefficient f A, A))⟩

lemma eval_cubePolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) (S : Finset (Fin n)) :
    GroupPolynomial.eval (cubePolynomial f) (fun b k => b k)
        (booleanCubePoint S) = f (booleanCubePoint S) := by
  classical
  simp only [cubePolynomial, GroupPolynomial.eval]
  simp only [List.map_map, Function.comp_def]
  change
    (((Finset.univ : Finset (Finset (Fin n))).filter
      (fun A => cubeCoefficient f A ≠ 0)).toList.map (fun A =>
        GroupPolynomial.monomialEval (fun b k => b k)
          (cubeCoefficient f A) A (booleanCubePoint S))).sum = _
  let carriers := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun A => cubeCoefficient f A ≠ 0)
  rw [← List.sum_toFinset
    (f := fun A : Finset (Fin n) =>
      GroupPolynomial.monomialEval (fun b k => b k)
        (cubeCoefficient f A) A (booleanCubePoint S))
    (Finset.nodup_toList carriers)]
  simp only [Finset.toList_toFinset]
  calc
    (∑ A ∈ carriers,
        GroupPolynomial.monomialEval (fun b k => b k)
          (cubeCoefficient f A) A (booleanCubePoint S)) =
      ∑ A ∈ carriers, if A ⊆ S then cubeCoefficient f A else 0 := by
        apply Finset.sum_congr rfl
        intro A hA
        unfold GroupPolynomial.monomialEval
        by_cases hAS : A ⊆ S
        · have hall : ∀ i ∈ A, booleanCubePoint S i = true := by
            intro i hi
            simp [booleanCubePoint, hAS hi]
          rw [ite_eq_left hall, ite_eq_left hAS]
        · have hnot : ¬(∀ i ∈ A, booleanCubePoint S i = true) := by
            intro hall
            apply hAS
            intro i hi
            simpa [booleanCubePoint] using hall i hi
          rw [ite_eq_right hnot, ite_eq_right hAS]
    _ = ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))),
        if A ⊆ S then cubeCoefficient f A else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro A hA
          by_cases hAS : A ⊆ S
          · by_cases hzero : cubeCoefficient f A = 0 <;>
              simp [hAS, hzero]
          · simp [hAS]
    _ = ∑ A ∈ S.powerset, cubeCoefficient f A := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext A
            simp
          · intro A hA
            rfl
    _ = f (booleanCubePoint S) := cubeCoefficient_subset_sum f S

lemma hasDegreeAtMost_cubePolynomial
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G)
    (hf : ∀ A, cubeCoefficient f A ≠ 0 → A.card ≤ d) :
    (cubePolynomial f).HasDegreeAtMost d := by
  intro t ht
  change t ∈ ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun A => cubeCoefficient f A ≠ 0)).toList.map _ at ht
  rcases List.mem_map.mp ht with ⟨A, hA, rfl⟩
  exact hf A (Finset.mem_filter.mp (Finset.mem_toList.mp hA)).2

/-! ### Mixed cube--slice ballot realization

The reverse direction of Proposition 4.1 on the mixed domain uses the product of the
Boolean-cube indicator basis with the ARS02 ballot basis.  The coefficient is kept as a
cube coefficient, so the matching substitution can use the degree-preservation theorem
`isPolynomialOfDegreeAtMost_matchingRestriction_mixed` without a field-valued
Fourier encoding.
-/

/-- The set of coordinates where `x` is true. -/
def booleanCubeSupport {n : ℕ} (x : BooleanCube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

lemma booleanCubePoint_booleanCubeSupport {n : ℕ} (x : BooleanCube n) :
    booleanCubePoint (booleanCubeSupport x) = x := by
  funext i
  by_cases hi : x i = true
  · simp [booleanCubePoint, booleanCubeSupport, hi]
  · have hi' : x i ≠ true := hi
    simp [booleanCubePoint, booleanCubeSupport, hi']

/-- The source support obtained from a cube support `A` and an ARS02 slice support `T`. -/
noncomputable def mixedSourceSupport {n₁ n₀ : ℕ}
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    Finset (SourceVariable n₁ n₀) :=
  A.image (fun i => (Sum.inl i : SourceVariable n₁ n₀)) ∪
    T.1.image (fun i => (Sum.inr i : SourceVariable n₁ n₀))

lemma card_mixedSourceSupport {n₁ n₀ : ℕ}
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    (mixedSourceSupport A T).card = A.card + T.1.card := by
  classical
  have hdisj : Disjoint
      (A.image (fun i => (Sum.inl i : SourceVariable n₁ n₀)))
      (T.1.image (fun i => (Sum.inr i : SourceVariable n₁ n₀))) := by
    rw [Finset.disjoint_left]
    intro v hvA hvT
    rcases Finset.mem_image.mp hvA with ⟨i, hi, hvi⟩
    rcases Finset.mem_image.mp hvT with ⟨j, hj, hvj⟩
    exact Sum.inl_ne_inr (hvi.trans hvj.symm)
  rw [mixedSourceSupport, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- The coefficient of the product basis element on `(A, T)`: the cube Möbius coefficient at
`A` of the ARS02 coefficient at `T` of the slice functions `f x`. -/
noncomputable def mixedCoefficient
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) : G :=
  cubeCoefficient (fun x => ars02Coefficient hN (f x) T) A

/-- The polynomial on the source variables with the nonzero product coefficients
`mixedCoefficient hN f A T`, each on the support `mixedSourceSupport A T`; it represents `f`. -/
noncomputable def mixedBallotPolynomial
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    GroupPolynomial (SourceVariable n₁ n₀) G :=
  ⟨((Finset.univ : Finset (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)).filter
      (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0)).toList.map
    (fun AT => (mixedCoefficient hN f AT.1 AT.2,
      mixedSourceSupport AT.1 AT.2))⟩

lemma hasDegreeAtMost_mixedBallotPolynomial
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (hf : ∀ (A : Finset (Fin n₁))
      (T : ars02Supports (2 * n₀) n₀),
      mixedCoefficient hN f A T ≠ 0 → A.card + T.1.card ≤ d) :
  (mixedBallotPolynomial hN f).HasDegreeAtMost d := by
  intro t ht
  have ht' : t ∈ ((Finset.univ : Finset (Finset (Fin n₁) ×
      ars02Supports (2 * n₀) n₀)).filter
      (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0)).toList.map
        (fun AT => (mixedCoefficient hN f AT.1 AT.2,
          mixedSourceSupport AT.1 AT.2)) := by
    simpa only [mixedBallotPolynomial] using ht
  rcases List.mem_map.mp ht' with ⟨AT, hAT, rfl⟩
  have hATfilter : AT ∈
      (Finset.univ : Finset (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)).filter
        (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0) :=
    Finset.mem_toList.mp hAT
  have hcoeff : mixedCoefficient hN f AT.1 AT.2 ≠ 0 :=
    (Finset.mem_filter.mp hATfilter).2
  rw [card_mixedSourceSupport]
  exact hf AT.1 AT.2 hcoeff

lemma monomialEval_mixedSourceSupport
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀)
    (X : Finset (Fin n₁)) (y : Slice (2 * n₀) n₀) :
    GroupPolynomial.monomialEval sourceCoordinate c
      (mixedSourceSupport A T) (booleanCubePoint X, y) =
      if A ⊆ X then if T.1 ⊆ y.1 then c else 0 else 0 := by
  classical
  unfold GroupPolynomial.monomialEval
  by_cases hA : A ⊆ X
  · have hAcoord : ∀ v ∈ A.image (fun i => (Sum.inl i : SourceVariable n₁ n₀)),
        sourceCoordinate (booleanCubePoint X, y) v = true := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      simp [sourceCoordinate, booleanCubePoint, hA hi]
    by_cases hT : T.1 ⊆ y.1
    · have hTcoord : ∀ v ∈ T.1.image (fun i => (Sum.inr i : SourceVariable n₁ n₀)),
          sourceCoordinate (booleanCubePoint X, y) v = true := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        simp [sourceCoordinate, hT hi]
      have hall : ∀ v ∈ mixedSourceSupport A T,
          sourceCoordinate (booleanCubePoint X, y) v = true := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact hAcoord v hv
        · exact hTcoord v hv
      rw [ite_eq_left hall, ite_eq_left hA, ite_eq_left hT]
    · have hnot : ¬(∀ v ∈ mixedSourceSupport A T,
          sourceCoordinate (booleanCubePoint X, y) v = true) := by
        intro hall
        rcases Finset.not_subset.mp hT with ⟨i, hiT, hiY⟩
        have hi := hall (Sum.inr i)
          (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hiT, rfl⟩)))
        simp [sourceCoordinate, hiY] at hi
      rw [ite_eq_right hnot, ite_eq_left hA, ite_eq_right hT]
  · have hnot : ¬(∀ v ∈ mixedSourceSupport A T,
        sourceCoordinate (booleanCubePoint X, y) v = true) := by
      intro hall
      rcases Finset.not_subset.mp hA with ⟨i, hiA, hiX⟩
      have hi := hall (Sum.inl i)
        (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)))
      simp [sourceCoordinate, booleanCubePoint, hiX] at hi
    rw [ite_eq_right hnot, ite_eq_right hA]

lemma eval_mixedBallotPolynomial
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (x : BooleanCube n₁) (y : Slice (2 * n₀) n₀) :
    GroupPolynomial.eval (mixedBallotPolynomial hN f) sourceCoordinate (x, y) =
      f x y := by
  classical
  have hX : booleanCubePoint (booleanCubeSupport x) = x :=
    booleanCubePoint_booleanCubeSupport x
  simp only [mixedBallotPolynomial, GroupPolynomial.eval]
  simp only [List.map_map, Function.comp_def]
  change
    (((Finset.univ : Finset (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)).filter
      (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0)).toList.map (fun AT =>
        GroupPolynomial.monomialEval sourceCoordinate
          (mixedCoefficient hN f AT.1 AT.2)
          (mixedSourceSupport AT.1 AT.2) (x, y))).sum = _
  let carriers := (Finset.univ : Finset (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)).filter
    (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0)
  rw [← List.sum_toFinset
    (f := fun AT : Finset (Fin n₁) × ars02Supports (2 * n₀) n₀ =>
      GroupPolynomial.monomialEval sourceCoordinate
        (mixedCoefficient hN f AT.1 AT.2)
        (mixedSourceSupport AT.1 AT.2) (x, y))
    (Finset.nodup_toList carriers)]
  simp only [Finset.toList_toFinset]
  have hpoint : ∀ A : Finset (Fin n₁),
      ∀ T : ars02Supports (2 * n₀) n₀,
      GroupPolynomial.monomialEval sourceCoordinate
          (mixedCoefficient hN f A T)
          (mixedSourceSupport A T) (x, y) =
        if A ⊆ booleanCubeSupport x then
          if T.1 ⊆ y.1 then mixedCoefficient hN f A T else 0
        else 0 := by
    intro A T
    simpa [hX] using monomialEval_mixedSourceSupport
      (mixedCoefficient hN f A T) A T (booleanCubeSupport x) y
  calc
    (∑ AT ∈ carriers,
        GroupPolynomial.monomialEval sourceCoordinate
          (mixedCoefficient hN f AT.1 AT.2)
          (mixedSourceSupport AT.1 AT.2) (x, y)) =
      ∑ AT ∈ carriers,
        if AT.1 ⊆ booleanCubeSupport x then
          if AT.2.1 ⊆ y.1 then mixedCoefficient hN f AT.1 AT.2 else 0
        else 0 := by
          apply Finset.sum_congr rfl
          intro AT hAT
          exact hpoint AT.1 AT.2
    _ = ∑ AT ∈ (Finset.univ : Finset (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)),
        if AT.1 ⊆ booleanCubeSupport x then
          if AT.2.1 ⊆ y.1 then mixedCoefficient hN f AT.1 AT.2 else 0
        else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro AT hAT
          by_cases hcoeff : mixedCoefficient hN f AT.1 AT.2 ≠ 0
          · simp [hcoeff]
          · have hzero : mixedCoefficient hN f AT.1 AT.2 = 0 :=
              not_ne_iff.mp hcoeff
            simp [hzero]
    _ = ∑ A ∈ (Finset.univ : Finset (Finset (Fin n₁))),
        ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
          if A ⊆ booleanCubeSupport x then
            if T.1 ⊆ y.1 then mixedCoefficient hN f A T else 0
          else 0 := by
          calc
            (∑ AT ∈ (Finset.univ : Finset (Finset (Fin n₁) ×
                ars02Supports (2 * n₀) n₀)),
              if AT.1 ⊆ booleanCubeSupport x then
                if AT.2.1 ⊆ y.1 then mixedCoefficient hN f AT.1 AT.2
                else 0
              else 0) =
                ∑ AT ∈ ((Finset.univ : Finset (Finset (Fin n₁))) ×ˢ
                    (Finset.univ : Finset (ars02Supports (2 * n₀) n₀))),
                  if AT.1 ⊆ booleanCubeSupport x then
                    if AT.2.1 ⊆ y.1 then mixedCoefficient hN f AT.1 AT.2
                    else 0
                  else 0 := by
                    apply Finset.sum_congr rfl
                    intro AT hAT
                    simp
            _ = ∑ A ∈ (Finset.univ : Finset (Finset (Fin n₁))),
                ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
                  if A ⊆ booleanCubeSupport x then
                    if T.1 ⊆ y.1 then mixedCoefficient hN f A T else 0
                  else 0 := by
                    rw [Finset.sum_product]
    _ = f x y := by
      have hcube : ∀ T : ars02Supports (2 * n₀) n₀,
          (∑ A ∈ (Finset.univ : Finset (Finset (Fin n₁))),
            if A ⊆ booleanCubeSupport x then
              mixedCoefficient hN f A T
            else 0) = ars02Coefficient hN (f x) T := by
        intro T
        calc
          (∑ A ∈ (Finset.univ : Finset (Finset (Fin n₁))),
              if A ⊆ booleanCubeSupport x then
                mixedCoefficient hN f A T
              else 0) =
              ∑ A ∈ (booleanCubeSupport x).powerset,
                mixedCoefficient hN f A T := by
                  rw [← Finset.sum_filter]
                  apply Finset.sum_congr
                  · ext A
                    simp
                  · intro A hA
                    rfl
          _ = ∑ A ∈ (booleanCubeSupport x).powerset,
                cubeCoefficient
                  (fun z => ars02Coefficient hN (f z) T) A := by
                  apply Finset.sum_congr rfl
                  intro A hA
                  rfl
          _ = ars02Coefficient hN
                (f (booleanCubePoint (booleanCubeSupport x))) T := by
                  exact cubeCoefficient_subset_sum
                    (fun z => ars02Coefficient hN (f z) T)
                    (booleanCubeSupport x)
          _ = ars02Coefficient hN (f x) T := by
                  rw [hX]
      calc
        (∑ A ∈ (Finset.univ : Finset (Finset (Fin n₁))),
            ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
              if A ⊆ booleanCubeSupport x then
                if T.1 ⊆ y.1 then mixedCoefficient hN f A T else 0
              else 0) =
            ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
              ∑ A ∈ (Finset.univ : Finset (Finset (Fin n₁))),
                if A ⊆ booleanCubeSupport x then
                  if T.1 ⊆ y.1 then mixedCoefficient hN f A T else 0
                else 0 := by
                  rw [Finset.sum_comm]
        _ = ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
              if T.1 ⊆ y.1 then
                ∑ A ∈ (Finset.univ : Finset (Finset (Fin n₁))),
                  if A ⊆ booleanCubeSupport x then
                    mixedCoefficient hN f A T
                  else 0
              else 0 := by
                apply Finset.sum_congr rfl
                intro T hT
                by_cases hTy : T.1 ⊆ y.1 <;> simp [hTy]
        _ = ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
              if T.1 ⊆ y.1 then ars02Coefficient hN (f x) T else 0 := by
                apply Finset.sum_congr rfl
                intro T hT
                by_cases hTy : T.1 ⊆ y.1
                · simp [hTy, hcube T]
                · simp [hTy]
        _ = ars02EvaluationHom (ars02Coefficient hN (f x)) y := by
                rw [ars02EvaluationHom_apply]
        _ = f x y := congrFun (ars02EvaluationHom_ars02Coefficient hN (f x)) y

/-- The matching-variable support made of the cube support `A` and the edges `firstIndex i`. -/
noncomputable def mixedPrefixSupport {n₁ n₀ t : ℕ}
    (A : Finset (Fin n₁)) (firstIndex : Fin t → Fin n₀) :
    Finset (MatchingVariable n₁ n₀) :=
  A.image (fun i => (Sum.inl i : MatchingVariable n₁ n₀)) ∪
    (matchingPrefixPairs firstIndex).image
      (fun i => (Sum.inr i : MatchingVariable n₁ n₀))

lemma card_mixedPrefixSupport
    {n₁ n₀ t : ℕ} (A : Finset (Fin n₁))
    (firstIndex : Fin t → Fin n₀)
    (hfirst : Function.Injective firstIndex) :
    (mixedPrefixSupport A firstIndex).card = A.card + t := by
  classical
  unfold mixedPrefixSupport
  have hdisj : Disjoint
      (A.image (fun i => (Sum.inl i : MatchingVariable n₁ n₀)))
      ((matchingPrefixPairs firstIndex).image
        (fun i => (Sum.inr i : MatchingVariable n₁ n₀))) := by
    rw [Finset.disjoint_left]
    intro v hvA hvP
    rcases Finset.mem_image.mp hvA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hvP with ⟨k, hk, hEq⟩
    cases hEq
  rw [Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_image_of_injective _ (by
    intro i j hEq
    exact Sum.inl.inj hEq)]
  rw [Finset.card_image_of_injective _ (by
    intro i j hEq
    exact Sum.inr.inj hEq)]
  dsimp [matchingPrefixPairs]
  rw [Finset.card_image_of_injective _ hfirst]
  simp

lemma matchingMixedBaseSourceSupport_mixedSourceSupport
    {n₁ n₀ : ℕ} (M : PerfectMatching n₀)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    matchingMixedBaseSourceSupport M (mixedSourceSupport A T) =
      A.image (fun i => (Sum.inl i : SourceVariable n₁ n₀)) ∪
        (matchingLeftPairs M T.1).image
          (fun k => (Sum.inr (M.left k) : SourceVariable n₁ n₀)) := by
  classical
  ext v
  cases v with
  | inl x =>
      simp [mixedSourceSupport]
  | inr v =>
      rcases matchingVertex_eq_left_or_right M v with hleft | hright
      · rw [hleft]
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · intro hv
          right
          refine ⟨matchingPairIndex M v, ?_, rfl⟩
          simpa [mixedSourceSupport, matchingLeftPairs] using
            (mem_matchingMixedBaseSourceSupport_left M
              (mixedSourceSupport A T) (matchingPairIndex M v)).mp hv
        · intro hv
          rcases hv with hcube | ⟨a, ha, hae⟩
          · rcases hcube with ⟨a, ha, hae⟩
            cases hae
          · apply (mem_matchingMixedBaseSourceSupport_left M
              (mixedSourceSupport A T) (matchingPairIndex M v)).mpr
            rw [← hae]
            exact (by simpa [mixedSourceSupport, matchingLeftPairs] using ha)
      · rw [hright]
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · exact fun hv =>
            (not_mem_matchingMixedBaseSourceSupport_right M
              (mixedSourceSupport A T) (matchingPairIndex M v)) hv |>.elim
        · intro hv
          rcases hv with hcube | ⟨a, ha, hae⟩
          · rcases hcube with ⟨a, ha, hae⟩
            cases hae
          · have hsum : (Sum.inl a : Fin n₀ ⊕ Fin n₀) =
                Sum.inr (matchingPairIndex M v) := by
              apply M.vertices_injective
              simpa using hae
            exact (by cases hsum)

lemma matchingMixedRightPairs_mixedSourceSupport
    {n₁ n₀ : ℕ} (M : PerfectMatching n₀)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    matchingMixedRightPairs M (mixedSourceSupport A T) =
      matchingRightPairs M T.1 := by
  classical
  ext k
  simp [matchingMixedRightPairs, matchingRightPairs, mixedSourceSupport]

lemma matchingMixedBaseSourceSupport_image_mixedSourceSupport
    {n₁ n₀ : ℕ} (M : PerfectMatching n₀)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    (matchingMixedBaseSourceSupport M (mixedSourceSupport A T)).image
        (matchingVariableMap (n₁ := n₁) M) =
      A.image (fun i => (Sum.inl i : MatchingVariable n₁ n₀)) ∪
        (matchingLeftPairs M T.1).image
          (fun k => (Sum.inr k : MatchingVariable n₁ n₀)) := by
  rw [matchingMixedBaseSourceSupport_mixedSourceSupport]
  simp only [Finset.image_union, Finset.image_image]
  rw [show (matchingVariableMap (n₁ := n₁) M) ∘
      (fun i => (Sum.inl i : SourceVariable n₁ n₀)) =
        (fun i => (Sum.inl i : MatchingVariable n₁ n₀)) by
        funext i
        rfl]
  rw [show (matchingVariableMap (n₁ := n₁) M) ∘
      (fun k => (Sum.inr (M.left k) : SourceVariable n₁ n₀)) =
        (fun k => (Sum.inr k : MatchingVariable n₁ n₀)) by
        funext k
        simp]

lemma matchingMixedSubstituteSupport_mixedPrefixSupport_iff
    {n₁ n₀ t : ℕ} (M : PerfectMatching n₀)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀)
    (firstIndex : Fin t → Fin n₀) (U : Finset (Fin n₀)) :
    ((matchingMixedBaseSourceSupport M (mixedSourceSupport A T)).image
        (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr =
      mixedPrefixSupport A firstIndex) ↔
      matchingLeftPairs M T.1 ∪ U = matchingPrefixPairs firstIndex := by
  rw [matchingMixedBaseSourceSupport_image_mixedSourceSupport]
  constructor
  · intro h
    ext k
    have hk := congrArg (fun s : Finset (MatchingVariable n₁ n₀) =>
      Sum.inr k ∈ s) h
    simpa [mixedPrefixSupport] using hk
  · intro h
    ext v
    cases v with
    | inl x => simp [mixedPrefixSupport]
    | inr k =>
        have hk := congrArg (fun s : Finset (Fin n₀) => k ∈ s) h
        simpa [mixedPrefixSupport] using hk

lemma coeff_matchingMixedSubstituteTerm_mixedPrefixSupport
    {n₁ n₀ t : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀) (firstIndex : Fin t → Fin n₀)
    (c : G) (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    GroupPolynomial.coeff
        (⟨matchingMixedSubstituteTerm M (c, mixedSourceSupport A T)⟩ :
          GroupPolynomial (MatchingVariable n₁ n₀) G)
        (mixedPrefixSupport A firstIndex) =
      if matchingPrefixSourceCondition M firstIndex T.1 then
        matchingSignedCoefficient c
          (matchingRightPairs M T.1 ∩ matchingPrefixPairs firstIndex)
      else 0 := by
  classical
  by_cases hcond : matchingPrefixSourceCondition M firstIndex T.1
  · have hcompatT := matchingPrefixSourceCondition_compatible M firstIndex T.1 hcond
    have hcompatMixed : matchingMixedSupportCompatible M
        (mixedSourceSupport A T) := by
      intro k hk
      apply hcompatT k
      simpa [mixedSourceSupport] using hk
    simp only [hcond, ↓reduceIte]
    unfold GroupPolynomial.coeff
    simp only [matchingMixedSubstituteTerm, hcompatMixed, ↓reduceIte, List.map_map]
    simp only [Function.comp_def]
    let B := matchingMixedBaseSourceSupport M (mixedSourceSupport A T)
    let R := matchingMixedRightPairs M (mixedSourceSupport A T)
    let target := mixedPrefixSupport A firstIndex
    change
      (R.powerset.toList.map (fun U =>
        if B.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr = target then
          matchingSignedCoefficient c U else 0)).sum =
        matchingSignedCoefficient c
          (matchingRightPairs M T.1 ∩ matchingPrefixPairs firstIndex)
    rw [← List.sum_toFinset
      (f := fun U =>
        if B.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr = target then
          matchingSignedCoefficient c U else 0)
      (Finset.nodup_toList R.powerset)]
    have hEq : ∀ U ∈ R.powerset,
        B.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr = target ↔
          matchingLeftPairs M T.1 ∪ U = matchingPrefixPairs firstIndex := by
      intro U hU
      simpa [B, R, target] using
        matchingMixedSubstituteSupport_mixedPrefixSupport_iff M A T firstIndex U
    have hR : R = matchingRightPairs M T.1 := by
      exact matchingMixedRightPairs_mixedSourceSupport M A T
    have hbase : B.image (matchingVariableMap (n₁ := n₁) M) =
        A.image (fun i => (Sum.inl i : MatchingVariable n₁ n₀)) ∪
          (matchingLeftPairs M T.1).image
            (fun k => (Sum.inr k : MatchingVariable n₁ n₀)) := by
      exact matchingMixedBaseSourceSupport_image_mixedSourceSupport M A T
    let L := matchingLeftPairs M T.1
    let Rpure := matchingRightPairs M T.1
    let targetPure := matchingPrefixPairs firstIndex
    have hLR : L ∪ (Rpure ∩ targetPure) = targetPure := by
      simpa [L, Rpure, targetPure] using
        (matchingPrefixSourceCondition_left_union_prefix_right M firstIndex T.1 hcond)
    have hdisj : Disjoint L Rpure := by
      rw [Finset.disjoint_left]
      intro k hkL hkR
      exact hcompatT k ⟨
        (mem_matchingLeftPairs_iff M T.1 k).mp hkL,
        (mem_matchingRightPairs_iff M T.1 k).mp hkR⟩
    have hprincipal : Rpure ∩ targetPure ∈ R.powerset := by
      rw [hR]
      exact Finset.mem_powerset.mpr Finset.inter_subset_left
    have hunique : ∀ U ∈ R.powerset, U ≠ Rpure ∩ targetPure →
        L ∪ U ≠ targetPure := by
      intro U hU hUne hEqPure
      apply hUne
      apply Finset.Subset.antisymm
      · intro k hkU
        have hkTarget : k ∈ targetPure := by
          rw [← hEqPure]
          exact Finset.mem_union_right L hkU
        exact Finset.mem_inter.mpr ⟨
          (Finset.mem_powerset.mp (by simpa [hR] using hU)) hkU, hkTarget⟩
      · intro k hkRprefix
        have hkTarget : k ∈ targetPure := (Finset.mem_inter.mp hkRprefix).2
        rcases Finset.mem_union.mp (hEqPure ▸ hkTarget) with hkL | hkU
        · exact (Finset.disjoint_left.mp hdisj hkL
            (Finset.mem_inter.mp hkRprefix).1).elim
        · exact hkU
    rw [Finset.sum_eq_single (Rpure ∩ targetPure)]
    · have hprincipal_eq :
          B.image (matchingVariableMap (n₁ := n₁) M) ∪
              (Rpure ∩ targetPure).image Sum.inr = target := by
            exact (hEq (Rpure ∩ targetPure) hprincipal).mpr hLR
      simp [hprincipal_eq, Rpure, targetPure]
    · intro U hU hUne
      have hUp : U ∈ R.powerset := by simpa using hU
      have hUne' : L ∪ U ≠ targetPure := hunique U hUp hUne
      have hguard :
          B.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr ≠ target := by
        intro hguard
        exact hUne' ((hEq U hUp).mp hguard)
      simp [hguard]
    · intro hnot
      have hprincipalList : Rpure ∩ targetPure ∈ R.powerset.toList.toFinset := by
        simpa using hprincipal
      exact (hnot hprincipalList).elim
  · by_cases hcompatMixed : matchingMixedSupportCompatible M
        (mixedSourceSupport A T)
    · have hcompatT : matchingSupportCompatible M T.1 := by
        intro k hk
        apply hcompatMixed k
        simpa [mixedSourceSupport] using hk
      let B := matchingMixedBaseSourceSupport M (mixedSourceSupport A T)
      let R := matchingMixedRightPairs M (mixedSourceSupport A T)
      let target := mixedPrefixSupport A firstIndex
      have hzeroPure : ∀ U ∈ (matchingRightPairs M T.1).powerset,
          matchingLeftPairs M T.1 ∪ U ≠ matchingPrefixPairs firstIndex := by
        intro U hU hEqPure
        apply hcond
        constructor
        · intro i
          have hiTarget : firstIndex i ∈ matchingPrefixPairs firstIndex := by
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          rw [← hEqPure] at hiTarget
          rcases Finset.mem_union.mp hiTarget with hiL | hiU
          · left
            have hleft := (mem_matchingLeftPairs_iff M T.1 _).mp hiL
            have hright_not : M.right (firstIndex i) ∉ T.1 := by
              intro hright
              exact hcompatT (firstIndex i) ⟨hleft, hright⟩
            exact ⟨hleft, hright_not⟩
          · right
            have hright := (mem_matchingRightPairs_iff M T.1 _).mp
              ((Finset.mem_powerset.mp hU) hiU)
            have hleft_not : M.left (firstIndex i) ∉ T.1 := by
              intro hleft
              exact hcompatT (firstIndex i) ⟨hleft, hright⟩
            exact ⟨hright, hleft_not⟩
        · intro k hkPrefix hleft
          have hkL := (mem_matchingLeftPairs_iff M T.1 k).mpr hleft
          have hkTarget : k ∈ matchingPrefixPairs firstIndex := by
            rw [← hEqPure]
            exact Finset.mem_union_left U hkL
          exact hkPrefix hkTarget
      simp only [hcond, ↓reduceIte]
      unfold GroupPolynomial.coeff
      simp only [matchingMixedSubstituteTerm, hcompatMixed, ↓reduceIte, List.map_map]
      simp only [Function.comp_def]
      change
        (R.powerset.toList.map (fun U =>
          if B.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr = target then
            matchingSignedCoefficient c U else 0)).sum = 0
      rw [← List.sum_toFinset
        (f := fun U =>
          if B.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr = target then
            matchingSignedCoefficient c U else 0)
        (Finset.nodup_toList R.powerset)]
      apply Finset.sum_eq_zero
      intro U hU
      have hUp : U ∈ R.powerset := by simpa using hU
      have hguard :
          B.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr ≠ target := by
        intro hEq
        have hEqPure :=
          (matchingMixedSubstituteSupport_mixedPrefixSupport_iff
            M A T firstIndex U).mp hEq
        have hUp' : U ∈ (matchingRightPairs M T.1).powerset := by
          rw [← matchingMixedRightPairs_mixedSourceSupport M A T]
          simpa [R] using hUp
        exact hzeroPure U hUp' hEqPure
      simp [hguard]
    · unfold GroupPolynomial.coeff
      simp [matchingMixedSubstituteTerm, hcompatMixed, hcond]

lemma coeff_matchingMixedSubstituteTerm_mixedPrefixSupport_of_cube
    {n₁ n₀ t : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀) (firstIndex : Fin t → Fin n₀)
    (c : G) (A B : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    GroupPolynomial.coeff
        (⟨matchingMixedSubstituteTerm M (c, mixedSourceSupport A T)⟩ :
          GroupPolynomial (MatchingVariable n₁ n₀) G)
        (mixedPrefixSupport B firstIndex) =
      if A = B then
        if matchingPrefixSourceCondition M firstIndex T.1 then
          matchingSignedCoefficient c
            (matchingRightPairs M T.1 ∩ matchingPrefixPairs firstIndex)
        else 0
      else 0 := by
  classical
  by_cases hAB : A = B
  · subst B
    simpa using coeff_matchingMixedSubstituteTerm_mixedPrefixSupport M firstIndex c A T
  · by_cases hcompatMixed : matchingMixedSupportCompatible M
        (mixedSourceSupport A T)
    · let Bbase := matchingMixedBaseSourceSupport M (mixedSourceSupport A T)
      let R := matchingMixedRightPairs M (mixedSourceSupport A T)
      let target := mixedPrefixSupport B firstIndex
      have hzero : ∀ U ∈ R.powerset,
          Bbase.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr ≠ target := by
        intro U hU hEq
        have hEq' := hEq
        rw [matchingMixedBaseSourceSupport_image_mixedSourceSupport] at hEq'
        apply hAB
        ext i
        have hi := congrArg (fun s : Finset (MatchingVariable n₁ n₀) =>
          Sum.inl i ∈ s) hEq'
        simpa [target, mixedPrefixSupport] using hi
      simp only [hAB, ↓reduceIte]
      unfold GroupPolynomial.coeff
      simp only [matchingMixedSubstituteTerm, hcompatMixed, ↓reduceIte, List.map_map]
      simp only [Function.comp_def]
      change
        (R.powerset.toList.map (fun U =>
          if Bbase.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr = target then
            matchingSignedCoefficient c U else 0)).sum = 0
      rw [← List.sum_toFinset
        (f := fun U =>
          if Bbase.image (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr = target then
            matchingSignedCoefficient c U else 0)
        (Finset.nodup_toList R.powerset)]
      apply Finset.sum_eq_zero
      intro U hU
      simp [hzero U (by simpa using hU)]
    · unfold GroupPolynomial.coeff
      simp [matchingMixedSubstituteTerm, hcompatMixed, hAB]

lemma coeff_matchingMixedSubstitutePolynomial_mixedPrefixSupport
    {n₁ n₀ t : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (M : PerfectMatching n₀) (firstIndex : Fin t → Fin n₀)
    (A : Finset (Fin n₁)) :
    GroupPolynomial.coeff
        (matchingMixedSubstitutePolynomial M (mixedBallotPolynomial hN f))
        (mixedPrefixSupport A firstIndex) =
      ∑ T : ars02Supports (2 * n₀) n₀,
        if matchingPrefixSourceCondition M firstIndex T.1 then
          matchingSignedCoefficient (mixedCoefficient hN f A T)
            (matchingRightPairs M T.1 ∩ matchingPrefixPairs firstIndex)
        else 0 := by
  classical
  unfold GroupPolynomial.coeff
  simp only [matchingMixedSubstitutePolynomial, mixedBallotPolynomial]
  simp only [List.map_flatMap]
  simp only [List.flatMap_map]
  have hflat : ∀ (l : List (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)),
      (l.flatMap (fun AT =>
        (matchingMixedSubstituteTerm M
          (mixedCoefficient hN f AT.1 AT.2, mixedSourceSupport AT.1 AT.2)).map
          (fun t => @ite G (t.2 = mixedPrefixSupport A firstIndex)
            (@Finset.decidableEq (MatchingVariable n₁ n₀)
              (fun a b => Classical.propDecidable (a = b)) t.2
                (mixedPrefixSupport A firstIndex)) t.1 0))).sum =
        (l.map (fun AT =>
          ((matchingMixedSubstituteTerm M
            (mixedCoefficient hN f AT.1 AT.2, mixedSourceSupport AT.1 AT.2)).map
            (fun t => @ite G (t.2 = mixedPrefixSupport A firstIndex)
              (@Finset.decidableEq (MatchingVariable n₁ n₀)
                (fun a b => Classical.propDecidable (a = b)) t.2
                  (mixedPrefixSupport A firstIndex)) t.1 0)).sum)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons AT l ih => simp [ih]
  calc
    _ = (((Finset.univ : Finset (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)).filter
        (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0)).toList.map (fun AT =>
          ((matchingMixedSubstituteTerm M
            (mixedCoefficient hN f AT.1 AT.2, mixedSourceSupport AT.1 AT.2)).map
            (fun t => @ite G (t.2 = mixedPrefixSupport A firstIndex)
              (@Finset.decidableEq (MatchingVariable n₁ n₀)
                (fun a b => Classical.propDecidable (a = b)) t.2
                  (mixedPrefixSupport A firstIndex)) t.1 0)).sum)).sum := by
      convert hflat ((Finset.univ : Finset (Finset (Fin n₁) ×
        ars02Supports (2 * n₀) n₀)).filter
          (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0)).toList using 1
    _ = ∑ AT ∈ (Finset.univ : Finset (Finset (Fin n₁) ×
        ars02Supports (2 * n₀) n₀)).filter
        (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0),
        if AT.1 = A then
          if matchingPrefixSourceCondition M firstIndex AT.2.1 then
            matchingSignedCoefficient (mixedCoefficient hN f AT.1 AT.2)
              (matchingRightPairs M AT.2.1 ∩ matchingPrefixPairs firstIndex)
          else 0
        else 0 := by
      have hterm : ∀ AT : Finset (Fin n₁) × ars02Supports (2 * n₀) n₀,
          ((matchingMixedSubstituteTerm M
            (mixedCoefficient hN f AT.1 AT.2, mixedSourceSupport AT.1 AT.2)).map
            (fun t => @ite G (t.2 = mixedPrefixSupport A firstIndex)
              (@Finset.decidableEq (MatchingVariable n₁ n₀)
                (fun a b => Classical.propDecidable (a = b)) t.2
                (mixedPrefixSupport A firstIndex)) t.1 0)).sum =
            if AT.1 = A then
              if matchingPrefixSourceCondition M firstIndex AT.2.1 then
                matchingSignedCoefficient (mixedCoefficient hN f AT.1 AT.2)
                  (matchingRightPairs M AT.2.1 ∩ matchingPrefixPairs firstIndex)
              else 0
            else 0 := by
        intro AT
        simpa [GroupPolynomial.coeff] using
          coeff_matchingMixedSubstituteTerm_mixedPrefixSupport_of_cube
            M firstIndex (mixedCoefficient hN f AT.1 AT.2) AT.1 A AT.2
      rw [← List.sum_toFinset
        (f := fun AT : Finset (Fin n₁) × ars02Supports (2 * n₀) n₀ =>
          ((matchingMixedSubstituteTerm M
            (mixedCoefficient hN f AT.1 AT.2, mixedSourceSupport AT.1 AT.2)).map
            (fun t => @ite G (t.2 = mixedPrefixSupport A firstIndex)
              (@Finset.decidableEq (MatchingVariable n₁ n₀)
                (fun a b => Classical.propDecidable (a = b)) t.2
                (mixedPrefixSupport A firstIndex)) t.1 0)).sum)
        (Finset.nodup_toList ((Finset.univ : Finset (Finset (Fin n₁) ×
          ars02Supports (2 * n₀) n₀)).filter
            (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0)))]
      simp only [Finset.toList_toFinset]
      apply Finset.sum_congr rfl
      intro AT hAT
      exact hterm AT
    _ = ∑ AT ∈ (Finset.univ : Finset (Finset (Fin n₁) ×
        ars02Supports (2 * n₀) n₀)),
        if AT.1 = A then
          if matchingPrefixSourceCondition M firstIndex AT.2.1 then
            matchingSignedCoefficient (mixedCoefficient hN f AT.1 AT.2)
              (matchingRightPairs M AT.2.1 ∩ matchingPrefixPairs firstIndex)
          else 0
        else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro AT hAT
      by_cases hcoeff : mixedCoefficient hN f AT.1 AT.2 ≠ 0
      · simp [hcoeff]
      · have hzero : mixedCoefficient hN f AT.1 AT.2 = 0 := not_ne_iff.mp hcoeff
        simp [hzero, matchingSignedCoefficient]
    _ = ∑ A' ∈ (Finset.univ : Finset (Finset (Fin n₁))),
        ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
          if A' = A then
            if matchingPrefixSourceCondition M firstIndex T.1 then
              matchingSignedCoefficient (mixedCoefficient hN f A' T)
                (matchingRightPairs M T.1 ∩ matchingPrefixPairs firstIndex)
            else 0
          else 0 := by
      calc
        (∑ AT ∈ (Finset.univ : Finset (Finset (Fin n₁) ×
            ars02Supports (2 * n₀) n₀)),
          if AT.1 = A then
            if matchingPrefixSourceCondition M firstIndex AT.2.1 then
              matchingSignedCoefficient (mixedCoefficient hN f AT.1 AT.2)
                (matchingRightPairs M AT.2.1 ∩ matchingPrefixPairs firstIndex)
            else 0
          else 0) =
            ∑ AT ∈ ((Finset.univ : Finset (Finset (Fin n₁))) ×ˢ
              (Finset.univ : Finset (ars02Supports (2 * n₀) n₀))),
              if AT.1 = A then
                if matchingPrefixSourceCondition M firstIndex AT.2.1 then
                  matchingSignedCoefficient (mixedCoefficient hN f AT.1 AT.2)
                    (matchingRightPairs M AT.2.1 ∩ matchingPrefixPairs firstIndex)
                else 0
              else 0 := by
                apply Finset.sum_congr rfl
                intro AT hAT
                simp
        _ = ∑ A' ∈ (Finset.univ : Finset (Finset (Fin n₁))),
            ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
              if A' = A then
                if matchingPrefixSourceCondition M firstIndex T.1 then
                  matchingSignedCoefficient (mixedCoefficient hN f A' T)
                    (matchingRightPairs M T.1 ∩ matchingPrefixPairs firstIndex)
                else 0
              else 0 := by
                rw [Finset.sum_product]
    _ = ∑ T ∈ (Finset.univ : Finset (ars02Supports (2 * n₀) n₀)),
        if matchingPrefixSourceCondition M firstIndex T.1 then
          matchingSignedCoefficient (mixedCoefficient hN f A T)
            (matchingRightPairs M T.1 ∩ matchingPrefixPairs firstIndex)
        else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.sum_eq_single A]
      · simp
      · intro A' hA' hAne
        simp [hAne]
      · intro hnot
        exact (hnot (Finset.mem_univ A)).elim

lemma card_le_source_of_matchingPrefixSourceCondition
    {N t : ℕ} (M : PerfectMatching N) (firstIndex : Fin t → Fin N)
    (hfirst : Function.Injective firstIndex) (S : Finset (Fin (2 * N)))
    (hcond : matchingPrefixSourceCondition M firstIndex S) :
    t ≤ S.card := by
  classical
  let chosen : Fin t → Fin (2 * N) := fun i =>
    if M.left (firstIndex i) ∈ S then M.left (firstIndex i)
    else M.right (firstIndex i)
  have hchosen_mem : ∀ i, chosen i ∈ S := by
    intro i
    by_cases hleft : M.left (firstIndex i) ∈ S
    · simp [chosen, hleft]
    · have hright : M.right (firstIndex i) ∈ S := by
        rcases hcond.1 i with hleft' | hright'
        · exact (hleft hleft'.1).elim
        · exact hright'.1
      simp [chosen, hleft, hright]
  have hinj : Function.Injective chosen := by
    intro i j hij
    by_cases hlefti : M.left (firstIndex i) ∈ S
    · by_cases hleftj : M.left (firstIndex j) ∈ S
      · apply hfirst
        have hp : (Sum.inl (firstIndex i) : Fin N ⊕ Fin N) =
            Sum.inl (firstIndex j) := by
          apply M.vertices_injective
          simpa [chosen, hlefti, hleftj] using hij
        exact Sum.inl.inj hp
      · have hp : (Sum.inl (firstIndex i) : Fin N ⊕ Fin N) =
            Sum.inr (firstIndex j) := by
          apply M.vertices_injective
          simpa [chosen, hlefti, hleftj] using hij
        exact (by cases hp)
    · by_cases hleftj : M.left (firstIndex j) ∈ S
      · have hp : (Sum.inr (firstIndex i) : Fin N ⊕ Fin N) =
            Sum.inl (firstIndex j) := by
          apply M.vertices_injective
          simpa [chosen, hlefti, hleftj] using hij
        exact (by cases hp)
      · apply hfirst
        have hp : (Sum.inr (firstIndex i) : Fin N ⊕ Fin N) =
            Sum.inr (firstIndex j) := by
          apply M.vertices_injective
          simpa [chosen, hlefti, hleftj] using hij
        exact Sum.inr.inj hp
  let C := (Finset.univ : Finset (Fin t)).image chosen
  have hCsub : C ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact hchosen_mem i
  have hCcard : C.card = t := by
    dsimp [C]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  rw [← hCcard]
  exact Finset.card_le_card hCsub

lemma mixedPrefixAggregate_coeff_eq_zero_of_card_gt
    {n₁ n₀ D : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (M : PerfectMatching n₀) (T : ars02Supports (2 * n₀) n₀)
    (firstIndex : Fin T.1.card → Fin n₀)
    (hfirst : Function.Injective firstIndex)
    (hdegree : ∀ A S, mixedCoefficient hN f A S ≠ 0 →
      A.card + S.1.card ≤ D)
    (A : Finset (Fin n₁)) (hA : D - T.1.card < A.card) :
    (∑ S : ars02Supports (2 * n₀) n₀,
      if matchingPrefixSourceCondition M firstIndex S.1 then
        matchingSignedCoefficient (mixedCoefficient hN f A S)
          (matchingRightPairs M S.1 ∩ matchingPrefixPairs firstIndex)
      else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hcond : matchingPrefixSourceCondition M firstIndex S.1
  · by_cases hcoeff : mixedCoefficient hN f A S ≠ 0
    · have hcard : T.1.card ≤ S.1.card :=
        card_le_source_of_matchingPrefixSourceCondition M firstIndex hfirst S.1 hcond
      have hdeg := hdegree A S hcoeff
      have hcontra : ¬D - T.1.card < A.card := by
        omega
      exact (hcontra hA).elim
    · have hzero : mixedCoefficient hN f A S = 0 := not_ne_iff.mp hcoeff
      simp [hcond, hzero, matchingSignedCoefficient]
  · simp [hcond]

lemma mixedPrefixAggregate_coeff_ne_zero_of_top_support
    {n₁ n₀ D : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (M : PerfectMatching n₀) (T : ars02Supports (2 * n₀) n₀)
    (firstIndex : Fin T.1.card → Fin n₀)
    (hfirst : Function.Injective firstIndex)
    (hleft : ∀ i, M.left (firstIndex i) = T.1.orderEmbOfFin rfl i)
    (hdegree : ∀ A S, mixedCoefficient hN f A S ≠ 0 →
      A.card + S.1.card ≤ D)
    (A : Finset (Fin n₁))
    (hmax : ∀ S : ars02Supports (2 * n₀) n₀,
      T.1.card = S.1.card → paperGradedLexLt T.1 S.1 →
      mixedCoefficient hN f A S = 0)
    (hA : A.card = D - T.1.card)
    (hprincipal : mixedCoefficient hN f A T ≠ 0) :
    (∑ S : ars02Supports (2 * n₀) n₀,
      if matchingPrefixSourceCondition M firstIndex S.1 then
        matchingSignedCoefficient (mixedCoefficient hN f A S)
          (matchingRightPairs M S.1 ∩ matchingPrefixPairs firstIndex)
      else 0) ≠ 0 := by
  classical
  have hleft_mem : ∀ i, M.left (firstIndex i) ∈ T.1 := by
    intro i
    rw [hleft i]
    exact Finset.orderEmbOfFin_mem (s := T.1) (h := rfl) i
  have hright_not_mem : ∀ i, M.right (firstIndex i) ∉ T.1 := by
    intro i hright
    have hright_image : M.right (firstIndex i) ∈
        Finset.image (T.1.orderEmbOfFin rfl) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hright
    rcases Finset.mem_image.mp hright_image with ⟨j, -, hj⟩
    have hsum : (Sum.inl (firstIndex j) : Fin n₀ ⊕ Fin n₀) =
        Sum.inr (firstIndex i) := by
      apply M.vertices_injective
      have hleft_eq : M.left (firstIndex j) = M.right (firstIndex i) := by
        rw [hleft j]
        exact hj
      simpa using hleft_eq
    cases hsum
  have hcondT : matchingPrefixSourceCondition M firstIndex T.1 := by
    constructor
    · intro i
      exact Or.inl ⟨hleft_mem i, hright_not_mem i⟩
    · intro k hk hleft_k
      have himage : M.left k ∈
          Finset.image (T.1.orderEmbOfFin rfl) Finset.univ := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact hleft_k
      rcases Finset.mem_image.mp himage with ⟨i, -, hi⟩
      have hsum : (Sum.inl k : Fin n₀ ⊕ Fin n₀) =
          Sum.inl (firstIndex i) := by
        apply M.vertices_injective
        have hleft_eq : M.left (firstIndex i) = M.left k :=
          (hleft i).trans hi
        simpa using hleft_eq.symm
      apply hk
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Sum.inl.inj hsum).symm⟩
  have hright_empty :
      matchingRightPairs M T.1 ∩ matchingPrefixPairs firstIndex = ∅ := by
    ext k
    constructor
    · intro hk
      rcases Finset.mem_inter.mp hk with ⟨hkR, hkP⟩
      rcases Finset.mem_image.mp hkP with ⟨j, -, hkj⟩
      have hright_mem : M.right (firstIndex j) ∈ T.1 := by
        have hright_mem' : M.right k ∈ T.1 :=
          (mem_matchingRightPairs_iff M T.1 k).mp hkR
        rw [← hkj] at hright_mem'
        exact hright_mem'
      exact (hright_not_mem j hright_mem).elim
    · intro hk
      simp at hk
  rw [Finset.sum_eq_single T]
  · simp only [hcondT, ↓reduceIte]
    simp [hright_empty, matchingSignedCoefficient, hprincipal]
  · intro S hS hne
    by_cases hcondS : matchingPrefixSourceCondition M firstIndex S.1
    · by_cases hzero : mixedCoefficient hN f A S = 0
      · simp [hcondS, hzero, matchingSignedCoefficient]
      · have hcard : T.1.card ≤ S.1.card :=
          card_le_source_of_matchingPrefixSourceCondition M firstIndex hfirst S.1 hcondS
        have hdeg := hdegree A S (by exact fun hz => hzero hz)
        have hcard_le : S.1.card ≤ T.1.card := by
          omega
        have hcard_eq : T.1.card = S.1.card :=
          Nat.le_antisymm hcard hcard_le
        have hlex : paperGradedLexLt T.1 S.1 :=
          paperGradedLexLt_of_matchingPrefixSourceCondition
            M T.1 firstIndex hfirst hleft S.1 hcondS (by
              intro hTS
              exact hne (Subtype.ext hTS).symm)
        have hzero' := hmax S hcard_eq hlex
        simp [hcondS, hzero', matchingSignedCoefficient]
    · simp [hcondS]
  · intro hnot
    exact (hnot (Finset.mem_univ T)).elim

lemma exists_mixed_top_support
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (c : Finset (Fin n₁) → ars02Supports (2 * n₀) n₀ → G)
    (hc : ((Finset.univ : Finset (Finset (Fin n₁) ×
      ars02Supports (2 * n₀) n₀)).filter
        (fun AT => c AT.1 AT.2 ≠ 0)).Nonempty) :
    ∃ (D : ℕ) (A : Finset (Fin n₁))
      (T : ars02Supports (2 * n₀) n₀),
      c A T ≠ 0 ∧ A.card + T.1.card = D ∧
      (∀ A' S, c A' S ≠ 0 → A'.card + S.1.card ≤ D) ∧
      (∀ S, T.1.card = S.1.card → paperGradedLexLt T.1 S.1 →
        c A S = 0) := by
  classical
  let carrier := (Finset.univ : Finset (Finset (Fin n₁) ×
      ars02Supports (2 * n₀) n₀)).filter
    (fun AT => c AT.1 AT.2 ≠ 0)
  let degrees := carrier.image (fun AT => AT.1.card + AT.2.1.card)
  have hdegrees : degrees.Nonempty := by
    rcases hc with ⟨AT, hAT⟩
    exact ⟨AT.1.card + AT.2.1.card,
      Finset.mem_image.mpr ⟨AT, hAT, rfl⟩⟩
  let D := degrees.max' hdegrees
  have hDmem : D ∈ degrees := by
    exact Finset.max'_mem degrees hdegrees
  obtain ⟨AT₀, hAT₀, hATdeg⟩ := Finset.mem_image.mp hDmem
  let topCarrier := carrier.filter
    (fun AT => AT.1.card + AT.2.1.card = D)
  let topSupports := topCarrier.image (fun AT => AT.2.1)
  have htopSupports : topSupports.Nonempty := by
    refine ⟨AT₀.2.1, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨AT₀, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hAT₀, hATdeg⟩
  obtain ⟨Traw, hTraw, hTmax⟩ :=
    exists_paperGradedLex_max_finset topSupports htopSupports
  obtain ⟨AT, hATtop, hATeq⟩ := Finset.mem_image.mp hTraw
  let T : ars02Supports (2 * n₀) n₀ := AT.2
  have hATdeg' : AT.1.card + AT.2.1.card = D :=
    (Finset.mem_filter.mp hATtop).2
  refine ⟨D, AT.1, T, ?_, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hATtop).1).2
  · simpa [T] using hATdeg'
  · intro A' S hnonzero
    have hmem : (A', S) ∈ carrier := by
      simp [carrier, hnonzero]
    exact Finset.le_max' degrees (A'.card + S.1.card)
      (Finset.mem_image.mpr ⟨(A', S), hmem, rfl⟩)
  · intro S hcard hlex
    by_contra hnonzero
    have hmem : (AT.1, S) ∈ carrier := by
      simp [carrier, hnonzero]
    have htotal : AT.1.card + S.1.card = D := by
      simpa [T, hcard] using hATdeg'
    have htopmem : (AT.1, S) ∈ topCarrier :=
      Finset.mem_filter.mpr ⟨hmem, htotal⟩
    have hSraw : S.1 ∈ topSupports :=
      Finset.mem_image.mpr ⟨(AT.1, S), htopmem, rfl⟩
    have hnot := hTmax S.1 hSraw
    have hTrawlex : paperGradedLexLt Traw S.1 := by
      rw [← hATeq]
      exact hlex
    exact hnot hTrawlex

lemma coeff_eq_zero_of_hasDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d)
    (S : Finset (Fin n)) (hSd : d < S.card) :
    GroupPolynomial.coeff p S = 0 := by
  classical
  unfold GroupPolynomial.coeff
  cases p with
  | mk terms =>
      dsimp
      induction terms with
      | nil => simp
      | cons t ts ih =>
          have htail : ∀ u ∈ ts, u.2.card ≤ d := by
            intro u hu
            exact hp u (by simp [hu])
          have hne : t.2 ≠ S := by
            intro heq
            have hcard := hp t (by simp)
            rw [heq] at hcard
            omega
          simp [hne, ih htail]

lemma coeff_eq_zero_of_hasDegreeAtMost_generic
    {ι : Type*} {d : ℕ} {G : Type*} [DecidableEq ι] [AddCommGroup G]
    (p : GroupPolynomial ι G) (hp : p.HasDegreeAtMost d)
    (S : Finset ι) (hSd : d < S.card) :
    GroupPolynomial.coeff p S = 0 := by
  classical
  unfold GroupPolynomial.coeff
  cases p with
  | mk terms =>
      dsimp
      induction terms with
      | nil => simp
      | cons t ts ih =>
          have htail : ∀ u ∈ ts, u.2.card ≤ d := by
            intro u hu
            exact hp u (by simp [hu])
          have hne : t.2 ≠ S := by
            intro heq
            have hcard := hp t (by simp)
            rw [heq] at hcard
            omega
          simp [hne, ih htail]

lemma coeff_ars02BallotPolynomial
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (f : Slice n k → G) (S : Finset (Fin n)) :
    GroupPolynomial.coeff (ars02BallotPolynomial hkn f) S =
      if hS : S ∈ ars02Supports n k then ars02Coefficient hkn f ⟨S, hS⟩ else 0 := by
  classical
  unfold ars02BallotPolynomial GroupPolynomial.coeff
  simp only [List.map_map]
  simp only [Function.comp_def]
  rw [← List.sum_toFinset
    (f := fun T : ars02Supports n k =>
      (fun t : G × Finset (Fin n) => if t.2 = S then t.1 else 0)
        (ars02Coefficient hkn f T, T.1))
    (Finset.nodup_toList
      ((Finset.univ : Finset (ars02Supports n k)).filter
        (fun T => ars02Coefficient hkn f T ≠ 0)))]
  simp only [Finset.toList_toFinset]
  by_cases hS : S ∈ ars02Supports n k
  · let ST : ars02Supports n k := ⟨S, hS⟩
    have hST : ST.1 = S := rfl
    have hmem : ST ∈ (Finset.univ : Finset (ars02Supports n k)).filter
        (fun T => ars02Coefficient hkn f T ≠ 0) ↔
        ars02Coefficient hkn f ST ≠ 0 := by
      simp [ST]
    rw [show S = ST.1 from rfl]
    let carrier := (Finset.univ : Finset (ars02Supports n k)).filter
      (fun T => ars02Coefficient hkn f T ≠ 0)
    have hsum :
        (∑ T ∈ carrier, if T.1 = ST.1 then ars02Coefficient hkn f T else 0) =
          ars02Coefficient hkn f ST := by
      calc
        (∑ T ∈ carrier,
            if T.1 = ST.1 then ars02Coefficient hkn f T else 0) =
            ∑ T ∈ carrier, if T = ST then ars02Coefficient hkn f T else 0 := by
              apply Finset.sum_congr rfl
              intro T hT
              by_cases hTST : T = ST
              · simp [hTST]
              · have hTval : T.1 ≠ ST.1 := by
                  intro hTval
                  exact hTST (Subtype.ext hTval)
                simp [hTST, hTval]
        _ = ars02Coefficient hkn f ST := by
              by_cases hzero : ars02Coefficient hkn f ST = 0
              · have hnot : ST ∉ carrier := by
                  simp [carrier, hzero]
                rw [Finset.sum_ite_eq' carrier ST, ite_eq_right hnot]
                exact hzero.symm
              · have hmemST : ST ∈ carrier := by
                  simp [carrier, hzero]
                rw [Finset.sum_ite_eq' carrier ST, ite_eq_left hmemST]
    simpa [carrier, ST, hS] using hsum
  ·
    let carrier := (Finset.univ : Finset (ars02Supports n k)).filter
      (fun T => ars02Coefficient hkn f T ≠ 0)
    have hsum :
        (∑ T ∈ carrier, if T.1 = S then ars02Coefficient hkn f T else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro T hT
      have hTS : T.1 ≠ S := by
        intro hTS
        apply hS
        rw [← hTS]
        exact T.2
      simp [hTS]
    simpa [carrier, hS] using hsum

/-! ### Leading-support coefficient isolation for Proposition 4.1

The reverse direction of TR26-152 Proposition 4.1 keeps the complete
source-support coefficient sum intact.  Once a top support has been selected,
the matching prefix condition forces every other contributing support above it
in the graded order `paperGradedLexLt`.  This section proves that
coefficient-isolation step over an arbitrary additive group.
-/

/-- Suppose every nonzero coefficient of `p` lies on a set of size at most `|T|`, none lies on a
set of size `|T|` above `T` in `paperGradedLexLt`, and the matching `M` has the elements of `T` as
left endpoints of the edges `firstIndex i`. Then the coefficient of the matching substitution of
`p` on those edges equals the coefficient of `p` on `T`. -/
theorem coeff_matchingSubstitutePolynomial_prefix_eq_of_top_support
    {N : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching N) (T : Finset (Fin (2 * N)))
    (firstIndex : Fin T.card → Fin N) (hfirst : Function.Injective firstIndex)
    (hleft : ∀ i, M.left (firstIndex i) = T.orderEmbOfFin rfl i)
    (p : GroupPolynomial (Fin (2 * N)) G)
    (hdegree : ∀ S, GroupPolynomial.coeff p S ≠ 0 → S.card ≤ T.card)
    (hmax : ∀ S, T.card = S.card → paperGradedLexLt T S →
      GroupPolynomial.coeff p S = 0) :
    GroupPolynomial.coeff (matchingSubstitutePolynomial M p)
        (matchingPrefixPairs firstIndex) = GroupPolynomial.coeff p T := by
  classical
  have hleft_mem : ∀ i, M.left (firstIndex i) ∈ T := by
    intro i
    rw [hleft i]
    exact Finset.orderEmbOfFin_mem (s := T) (h := rfl) i
  have hright_not_mem : ∀ i, M.right (firstIndex i) ∉ T := by
    intro i hright
    have hright_image : M.right (firstIndex i) ∈
        Finset.image (T.orderEmbOfFin rfl) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hright
    rcases Finset.mem_image.mp hright_image with ⟨j, -, hj⟩
    have hsum : (Sum.inl (firstIndex j) : Fin N ⊕ Fin N) =
        Sum.inr (firstIndex i) := by
      apply M.vertices_injective
      have hleft_eq : M.left (firstIndex j) = M.right (firstIndex i) := by
        rw [hleft j]
        exact hj
      simpa using hleft_eq
    cases hsum
  have hcond : matchingPrefixSourceCondition M firstIndex T := by
    constructor
    · intro i
      exact Or.inl ⟨hleft_mem i, hright_not_mem i⟩
    · intro k hk hleft_k
      have himage : M.left k ∈ Finset.image (T.orderEmbOfFin rfl) Finset.univ := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact hleft_k
      rcases Finset.mem_image.mp himage with ⟨i, -, hi⟩
      have hsum : (Sum.inl k : Fin N ⊕ Fin N) = Sum.inl (firstIndex i) := by
        apply M.vertices_injective
        have hleft_eq : M.left (firstIndex i) = M.left k :=
          (hleft i).trans hi
        simpa using hleft_eq.symm
      apply hk
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Sum.inl.inj hsum).symm⟩
  have hright_empty :
      matchingRightPairs M T ∩ matchingPrefixPairs firstIndex = ∅ := by
    ext k
    constructor
    · intro hk
      rcases Finset.mem_inter.mp hk with ⟨hkR, hkP⟩
      rcases Finset.mem_image.mp hkP with ⟨j, -, hkj⟩
      have hright_mem : M.right (firstIndex j) ∈ T := by
        have hright_mem' : M.right k ∈ T :=
          (mem_matchingRightPairs_iff M T k).mp hkR
        rw [← hkj] at hright_mem'
        exact hright_mem'
      exact (hright_not_mem j hright_mem).elim
    · intro hk
      simp at hk
  rw [GroupPolynomial.coeff_matchingSubstitutePolynomial_prefix]
  change
    (Finset.univ.sum (fun S : Finset (Fin (2 * N)) =>
      if matchingPrefixSourceCondition M firstIndex S then
        matchingSignedCoefficient (GroupPolynomial.coeff p S)
          (matchingRightPairs M S ∩ matchingPrefixPairs firstIndex)
      else 0)) = GroupPolynomial.coeff p T
  calc
    (Finset.univ.sum (fun S : Finset (Fin (2 * N)) =>
      if matchingPrefixSourceCondition M firstIndex S then
        matchingSignedCoefficient (GroupPolynomial.coeff p S)
          (matchingRightPairs M S ∩ matchingPrefixPairs firstIndex)
      else 0)) =
      (if matchingPrefixSourceCondition M firstIndex T then
        matchingSignedCoefficient (GroupPolynomial.coeff p T)
          (matchingRightPairs M T ∩ matchingPrefixPairs firstIndex)
      else 0) := by
      refine Finset.sum_eq_single T
        (f := fun S : Finset (Fin (2 * N)) =>
          if matchingPrefixSourceCondition M firstIndex S then
            matchingSignedCoefficient (GroupPolynomial.coeff p S)
              (matchingRightPairs M S ∩ matchingPrefixPairs firstIndex)
          else 0)
        (s := (Finset.univ : Finset (Finset (Fin (2 * N))))) ?_ ?_
      · intro S _ hne
        by_cases hScond : matchingPrefixSourceCondition M firstIndex S
        · have hlex : paperGradedLexLt T S :=
            paperGradedLexLt_of_matchingPrefixSourceCondition
              M T firstIndex hfirst hleft S hScond hne.symm
          by_cases hzero : (GroupPolynomial.coeff p S : G) = (0 : G)
          · simp [hScond, hzero, matchingSignedCoefficient]
          · have hcard : S.card ≤ T.card := hdegree S hzero
            have hnot_lt : ¬ T.card < S.card := by omega
            rcases hlex with hlt | ⟨heq, hcolex⟩
            · exact (hnot_lt hlt).elim
            · have hzero' := hmax S heq (Or.inr ⟨heq, hcolex⟩)
              simp [hScond, hzero', matchingSignedCoefficient]
        · simp [hScond]
      · intro hnot
        exact (hnot (Finset.mem_univ T)).elim
    _ = GroupPolynomial.coeff p T := by
      simp [hcond, hright_empty, matchingSignedCoefficient]

/-! ### Reverse direction of Proposition 4.1 on the slice alone

If every perfect-matching restriction had degree at most `d`, the selected
top ballot coefficient would survive in one Boolean-cube restriction.  Cube
coefficient uniqueness then contradicts the degree bound on that restriction.
-/

/-- The reverse direction of Proposition 4.1 for a function on the slice alone: if `f` on
`Slice (2 * N) N` does not have degree at most `d`, then its restriction along some perfect
matching does not have degree at most `d`. -/
theorem reverse_proposition41_pure
    {N d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice (2 * N) N → G)
    (hf : ¬GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate d f) :
    ∃ M : PerfectMatching N,
      ¬GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d
        (fun b => f (matchingCompletion M b)) := by
  classical
  have hN : N ≤ 2 * N := by omega
  let p : GroupPolynomial (Fin (2 * N)) G :=
    ars02BallotPolynomial (n := 2 * N) (k := N) (hkn := hN) f
  have hpcoeff : ∀ S : Finset (Fin (2 * N)),
      GroupPolynomial.coeff p S =
        if hS : S ∈ ars02Supports (2 * N) N then
          ars02Coefficient (n := 2 * N) (k := N) (hkn := hN) f ⟨S, hS⟩ else 0 := by
    intro S
    simpa [p] using coeff_ars02BallotPolynomial
      (n := 2 * N) (k := N) hN f S
  have hpeval : ∀ x : Slice (2 * N) N,
      GroupPolynomial.eval p sliceCoordinate x = f x := by
    intro x
    simpa [p] using eval_ars02BallotPolynomial
      (n := 2 * N) (k := N) hN f x
  by_contra hnot
  push Not at hnot
  let A : Finset (Finset (Fin (2 * N))) :=
    (Finset.univ : Finset (Finset (Fin (2 * N)))).filter
      (fun S => GroupPolynomial.coeff p S ≠ 0 ∧ d < S.card)
  have hAnonempty : A.Nonempty := by
    by_contra hA
    have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hpdegree : p.HasDegreeAtMost d := by
      intro t ht
      change t ∈ ((Finset.univ : Finset (ars02Supports (2 * N) N)).filter
        (fun S => ars02Coefficient (n := 2 * N) (k := N) (hkn := hN) f S ≠ 0)).toList.map _ at ht
      rcases List.mem_map.mp ht with ⟨S, hS, rfl⟩
      have hSfilter := Finset.mem_filter.mp (Finset.mem_toList.mp hS)
      have hcoeff : GroupPolynomial.coeff p S.1 ≠ 0 := by
        rw [hpcoeff S.1]
        simp [S.2, hSfilter.2]
      by_contra hcard
      have hSmem : S.1 ∈ A := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hcoeff, Nat.lt_of_not_ge hcard⟩
      rw [hAempty] at hSmem
      simp at hSmem
    exact hf ⟨p, hpdegree, hpeval⟩
  obtain ⟨T, hTmem, hTmax⟩ := exists_paperGradedLex_max_finset A hAnonempty
  have hTdata := Finset.mem_filter.mp hTmem
  have hTcoeff : GroupPolynomial.coeff p T ≠ 0 := hTdata.2.1
  have hTd : d < T.card := hTdata.2.2
  have hTsupport : T ∈ ars02Supports (2 * N) N := by
    by_contra hTsupport
    rw [hpcoeff T, dite_eq_right hTsupport] at hTcoeff
    exact hTcoeff rfl
  have hdegree : ∀ S, GroupPolynomial.coeff p S ≠ 0 → S.card ≤ T.card := by
    intro S hS
    by_contra hST
    have hSmem : S ∈ A := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hS, by omega⟩
    exact (hTmax S hSmem) (Or.inl (by omega))
  have hmax : ∀ S, T.card = S.card → paperGradedLexLt T S →
      GroupPolynomial.coeff p S = 0 := by
    intro S hScard hlex
    by_contra hSzero
    have hSmem : S ∈ A := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hSzero, by omega⟩
    exact (hTmax S hSmem) hlex
  obtain ⟨M, firstIndex, hfirst, hleft⟩ :=
    exists_perfectMatching_of_suffixBallot T
      ((mem_ars02Supports_iff T).mp hTsupport).2
  rcases hnot M with ⟨r, hrdegree, hrrepr⟩
  let q : GroupPolynomial (Fin N) G := matchingSubstitutePolynomial M p
  have hqrepr : ∀ b : BooleanCube N,
      GroupPolynomial.eval q (fun b k => b k) b =
        f (matchingCompletion M b) := by
    intro b
    rw [show q = matchingSubstitutePolynomial M p from rfl]
    rw [eval_matchingSubstitutePolynomial]
    change GroupPolynomial.eval p sliceCoordinate (matchingCompletion M b) =
      f (matchingCompletion M b)
    exact hpeval _
  have hqcoeff :
      GroupPolynomial.coeff q (matchingPrefixPairs firstIndex) =
        GroupPolynomial.coeff p T := by
    exact coeff_matchingSubstitutePolynomial_prefix_eq_of_top_support
      M T firstIndex hfirst hleft p hdegree hmax
  have hqr_eval : ∀ b : BooleanCube N,
      GroupPolynomial.eval q (fun b k => b k) b =
        GroupPolynomial.eval r (fun b k => b k) b := by
    intro b
    rw [hqrepr b, hrrepr b]
  have hcoeffeq := coeff_booleanCube_eq_of_eval_eq q r hqr_eval
    (matchingPrefixPairs firstIndex)
  have hprefixcard : (matchingPrefixPairs firstIndex).card = T.card := by
    dsimp [matchingPrefixPairs]
    rw [Finset.card_image_of_injective _ hfirst]
    simp
  have hrzero :
      GroupPolynomial.coeff r (matchingPrefixPairs firstIndex) = 0 := by
    apply coeff_eq_zero_of_hasDegreeAtMost r hrdegree
    rw [hprefixcard]
    omega
  have hqnonzero :
      GroupPolynomial.coeff q (matchingPrefixPairs firstIndex) ≠ 0 := by
    intro hzero
    rw [hqcoeff] at hzero
    exact hTcoeff hzero
  exact hqnonzero (hcoeffeq.trans hrzero)

/-! ### Reverse direction of Proposition 4.1 on the mixed domain

The product coefficient comparison specializes the indicator-point uniqueness
theorem to the cube/slice matching variables.  The selected top mixed support
then gives a nonzero matching-prefix coefficient above the assumed degree.
-/

/-- The reverse direction of Proposition 4.1 on `BooleanCube n₁ × Slice (2 * n₀) n₀`: if `f`
does not have degree at most `d`, then its restriction along some perfect matching does not have
degree at most `d`. -/
theorem reverse_proposition41_mixed
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (hf : ¬GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d
      (fun xy => f xy.1 xy.2)) :
    ∃ M : PerfectMatching n₀,
      ¬GroupPolynomial.IsPolynomialOfDegreeAtMost
        (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) d
        (fun xb => f xb.1 (matchingCompletion M xb.2)) := by
  classical
  let p : GroupPolynomial (SourceVariable n₁ n₀) G :=
    mixedBallotPolynomial hN f
  have hpeval : ∀ x : BooleanCube n₁,
      ∀ y : Slice (2 * n₀) n₀,
        GroupPolynomial.eval p sourceCoordinate (x, y) = f x y := by
    intro x y
    simpa [p] using eval_mixedBallotPolynomial hN f x y
  have hpevalProduct : ∀ xy : BooleanCube n₁ × Slice (2 * n₀) n₀,
      GroupPolynomial.eval p sourceCoordinate xy = f xy.1 xy.2 := by
    intro xy
    exact hpeval xy.1 xy.2
  let carrier :=
    (Finset.univ : Finset (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)).filter
      (fun AT => mixedCoefficient hN f AT.1 AT.2 ≠ 0)
  have hcarrier : carrier.Nonempty := by
    by_contra hcarrier'
    have hcarrier_empty : carrier = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hcarrier'
    have hpdegree : p.HasDegreeAtMost d := by
      intro t ht
      change t ∈ carrier.toList.map (fun AT =>
        (mixedCoefficient hN f AT.1 AT.2, mixedSourceSupport AT.1 AT.2)) at ht
      rw [hcarrier_empty] at ht
      simp at ht
    exact hf ⟨p, hpdegree, hpevalProduct⟩
  obtain ⟨D, A, T, hprincipal, hATdegree, hdegree, hmax⟩ :=
    exists_mixed_top_support
      (fun A T => mixedCoefficient hN f A T) (by simpa [carrier])
  have hpdegreeD : p.HasDegreeAtMost D := by
    intro t ht
    have ht' : t ∈ carrier.toList.map (fun AT =>
        (mixedCoefficient hN f AT.1 AT.2, mixedSourceSupport AT.1 AT.2)) := ht
    rcases List.mem_map.mp ht' with ⟨AT, hAT, rfl⟩
    have hATmem : AT ∈ carrier := Finset.mem_toList.mp hAT
    have hcoeff : mixedCoefficient hN f AT.1 AT.2 ≠ 0 :=
      (Finset.mem_filter.mp hATmem).2
    rw [card_mixedSourceSupport]
    exact hdegree AT.1 AT.2 hcoeff
  have hDgt : d < D := by
    by_contra hD
    have hpdegree : p.HasDegreeAtMost d := by
      intro t ht
      have hcard := hpdegreeD t ht
      omega
    exact hf ⟨p, hpdegree, hpevalProduct⟩
  obtain ⟨M, firstIndex, hfirst, hleft⟩ :=
    exists_perfectMatching_of_suffixBallot T.1
      ((mem_ars02Supports_iff T.1).mp T.2).2
  by_contra hnot
  push Not at hnot
  rcases hnot M with ⟨r, hrdegree, hrrepr⟩
  let q : GroupPolynomial (MatchingVariable n₁ n₀) G :=
    matchingMixedSubstitutePolynomial M p
  have hqrepr : ∀ x : BooleanCube n₁, ∀ b : BooleanCube n₀,
      GroupPolynomial.eval q
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) (x, b) =
        f x (matchingCompletion M b) := by
    intro x b
    rw [show q = matchingMixedSubstitutePolynomial M p from rfl]
    rw [eval_matchingMixedSubstitutePolynomial]
    exact hpeval x (matchingCompletion M b)
  have hqcoeff :
      GroupPolynomial.coeff q (mixedPrefixSupport A firstIndex) =
        ∑ S : ars02Supports (2 * n₀) n₀,
          if matchingPrefixSourceCondition M firstIndex S.1 then
            matchingSignedCoefficient (mixedCoefficient hN f A S)
              (matchingRightPairs M S.1 ∩ matchingPrefixPairs firstIndex)
          else 0 := by
    simpa [q] using
      coeff_matchingMixedSubstitutePolynomial_mixedPrefixSupport
        hN f M firstIndex A
  have hqnonzero :
      GroupPolynomial.coeff q (mixedPrefixSupport A firstIndex) ≠ 0 := by
    rw [hqcoeff]
    exact mixedPrefixAggregate_coeff_ne_zero_of_top_support
      hN f M T firstIndex hfirst hleft hdegree A hmax
        (by omega) hprincipal
  have hqr_eval : ∀ x : BooleanCube n₁, ∀ b : BooleanCube n₀,
      GroupPolynomial.eval q
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) (x, b) =
        GroupPolynomial.eval r
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) (x, b) := by
    intro x b
    rw [hqrepr x b, hrrepr (x, b)]
  have hcoeffeq := coeff_matching_eq_of_eval_eq q r hqr_eval
    (mixedPrefixSupport A firstIndex)
  have htargetcard : (mixedPrefixSupport A firstIndex).card = D := by
    rw [card_mixedPrefixSupport A firstIndex hfirst]
    omega
  have hrzero :
      GroupPolynomial.coeff r (mixedPrefixSupport A firstIndex) = 0 := by
    apply coeff_eq_zero_of_hasDegreeAtMost_generic r hrdegree
    rw [htargetcard]
    exact hDgt
  exact hqnonzero (hcoeffeq.trans hrzero)

/-- Proposition 4.1 of TR26-152: a function on `BooleanCube n₁ × Slice (2 * n₀) n₀` has degree
at most `d` if and only if its restriction along every perfect matching has degree at most `d`. -/
theorem proposition41_mixed
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d
        (fun xy => f xy.1 xy.2) ↔
      ∀ M : PerfectMatching n₀,
        GroupPolynomial.IsPolynomialOfDegreeAtMost
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) d
          (fun z : BooleanCube n₁ × BooleanCube n₀ =>
            matchingRestriction M f z.1 z.2) := by
  have hN : n₀ ≤ 2 * n₀ := by omega
  constructor
  · rintro ⟨p, hp, hrepr⟩ M
    simpa [matchingRestriction] using
      isPolynomialOfDegreeAtMost_matchingRestriction_mixed M f p hp hrepr
  · intro hM
    by_contra hnot
    obtain ⟨M, hbad⟩ := reverse_proposition41_mixed hN f hnot
    exact hbad (by simpa [matchingRestriction] using hM M)

end Slice.LowDegreeTest
