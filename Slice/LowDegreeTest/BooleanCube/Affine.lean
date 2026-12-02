import Slice.LowDegreeTest.BooleanCube.Subcube

/-!
# Affine substitutions in cube polynomials

Two substitutions of Boolean polynomials that do not increase degree, each with its evaluation
formula. `affinePairSubstitutePolynomial` renames variables along `φ` and replaces the variable
`i` by the complement `1 - x_{φ i}`; when `φ i = φ j` for some `j ≠ i`, its value is that of the
original polynomial at the coordinates `affinePairSubstituteCoordinate`. This is the substitution
`x_j := 1 - x_i` behind the edge restrictions. `affineCoordinateComplementPolynomial` complements
a single coordinate.
-/

namespace Slice.LowDegreeTest

/-- The coordinates `k ↦ x_{φ k}`, except that coordinate `i` reads the complement of `x_{φ i}`. -/
noncomputable def affinePairSubstituteCoordinate {X ι κ : Type*}
    (coordinate : X → κ → Bool) (φ : ι → κ) (i : ι) :
    X → ι → Bool :=
  fun x k => if k = i then !(coordinate x (φ k)) else coordinate x (φ k)

/-- The substitution `x_k ↦ x_{φ k}` for `k ≠ i`, `x_i ↦ 1 - x_{φ i}` applied to one term `c x_S`,
written out multilinearly. A term containing both `i` and `j` is dropped: when `φ i = φ j` it
evaluates to `x_{φ i}(1 - x_{φ i}) = 0` on Boolean points. -/
noncomputable def affinePairSubstituteTerm
    {ι κ G : Type*} [AddCommGroup G] [DecidableEq ι] [DecidableEq κ]
    (φ : ι → κ) (i j : ι) (t : G × Finset ι) : List (G × Finset κ) := by
  let c := t.1
  let S := t.2
  exact if i ∈ S then
    if j ∈ S then []
    else
      [(c, (S.erase i).image φ),
        (-c, insert (φ i) ((S.erase i).image φ))]
  else
    [(c, S.image φ)]

/-- The polynomial obtained from `p` by the substitution of `affinePairSubstituteTerm`, term by
term. -/
noncomputable def affinePairSubstitutePolynomial
    {ι κ G : Type*} [AddCommGroup G] [DecidableEq ι] [DecidableEq κ]
    (φ : ι → κ) (i j : ι) (p : GroupPolynomial ι G) :
    GroupPolynomial κ G :=
  ⟨p.terms.flatMap (affinePairSubstituteTerm φ i j)⟩

lemma eval_affinePairSubstituteTerm {X ι κ G : Type*} [AddCommGroup G]
    [DecidableEq ι] [DecidableEq κ]
    (coordinate : X → κ → Bool) (φ : ι → κ) (i j : ι)
    (hij : i ≠ j) (hφ : φ i = φ j) (x : X)
    (c : G) (S : Finset ι) :
    ((affinePairSubstituteTerm φ i j (c, S)).map
      (fun t : G × Finset κ =>
        GroupPolynomial.monomialEval coordinate t.1 t.2 x)).sum =
      GroupPolynomial.monomialEval
        (affinePairSubstituteCoordinate coordinate φ i) c S x := by
  classical
  have hmono_congr : ∀ (T : Finset ι),
      (∀ k ∈ T,
        (affinePairSubstituteCoordinate coordinate φ i) x k =
          coordinate x (φ k)) →
      GroupPolynomial.monomialEval
          (affinePairSubstituteCoordinate coordinate φ i) c T x =
        GroupPolynomial.monomialEval
          (fun x k => coordinate x (φ k)) c T x := by
    intro T hT
    unfold GroupPolynomial.monomialEval
    by_cases htrue : ∀ k ∈ T, coordinate x (φ k) = true
    · have htrue' : ∀ k ∈ T,
          (affinePairSubstituteCoordinate coordinate φ i) x k = true := by
        intro k hk
        rw [hT k hk]
        exact htrue k hk
      rw [ite_eq_left htrue', ite_eq_left htrue]
    · have htrue' : ¬∀ k ∈ T,
          (affinePairSubstituteCoordinate coordinate φ i) x k = true := by
        intro h'
        apply htrue
        intro k hk
        rw [← hT k hk]
        exact h' k hk
      rw [ite_eq_right htrue', ite_eq_right htrue]
  have hmono_image : ∀ (T : Finset ι),
      (∀ k ∈ T,
        (affinePairSubstituteCoordinate coordinate φ i) x k =
          coordinate x (φ k)) →
      GroupPolynomial.monomialEval
          (affinePairSubstituteCoordinate coordinate φ i) c T x =
        GroupPolynomial.monomialEval coordinate c (T.image φ) x := by
    intro T hT
    rw [hmono_congr T hT]
    unfold GroupPolynomial.monomialEval
    have hiff :
        (∀ k ∈ T, coordinate x (φ k) = true) ↔
          ∀ v ∈ T.image φ, coordinate x v = true := by
      constructor
      · intro h v hv
        rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
        exact h k hk
      · intro h k hk
        exact h (φ k) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    by_cases htrue : ∀ k ∈ T, coordinate x (φ k) = true
    · rw [ite_eq_left htrue, ite_eq_left (hiff.mp htrue)]
    · rw [ite_eq_right htrue, ite_eq_right (fun h' => htrue (hiff.mpr h'))]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · have hzero :
          GroupPolynomial.monomialEval
              (affinePairSubstituteCoordinate coordinate φ i) c S x = 0 := by
        unfold GroupPolynomial.monomialEval
        rw [ite_eq_right]
        intro hS
        have hi_true := hS i hi
        have hj_true := hS j hj
        have hcoord : coordinate x (φ i) = true := by
          simpa [affinePairSubstituteCoordinate, hij, Ne.symm hij, hφ] using hj_true
        simp only [affinePairSubstituteCoordinate] at hi_true
        simp [hcoord] at hi_true
      simp [affinePairSubstituteTerm, hi, hj, hzero]
    · let R := (S.erase i).image φ
      have hjR : j ∉ S.erase i := by
        intro hjR
        exact hj (Finset.mem_erase.mp hjR).2
      have hS_erase : ∀ k ∈ S.erase i,
          (affinePairSubstituteCoordinate coordinate φ i) x k =
            coordinate x (φ k) := by
        intro k hk
        simp [affinePairSubstituteCoordinate, Finset.mem_erase.mp hk |>.1]
      have hmono_erase := hmono_image (S.erase i) hS_erase
      have hsource_insert := monomialEval_insert
        (affinePairSubstituteCoordinate coordinate φ i) c i (S.erase i) x
      have hinsert :
          GroupPolynomial.monomialEval coordinate c
              (insert (φ i) ((S.erase i).image φ)) x =
            if coordinate x (φ i) = true then
              GroupPolynomial.monomialEval coordinate c
                ((S.erase i).image φ) x else 0 := by
        by_cases hcoord : coordinate x (φ i) = true
        · simp [GroupPolynomial.monomialEval, hcoord]
        · simp [GroupPolynomial.monomialEval, hcoord]
      rw [Finset.insert_erase hi] at hsource_insert
      simp [affinePairSubstituteTerm, hi, hj]
      rw [monomialEval_neg, hinsert, hsource_insert, hmono_erase]
      by_cases hcoord : coordinate x (φ i) = true
      · have hcoord_j : coordinate x (φ j) = true := by
          simpa [hφ] using hcoord
        have hcoord_i : coordinate x (φ i) = true := by
          simpa [hφ] using hcoord_j
        have hflip :
            (affinePairSubstituteCoordinate coordinate φ i) x i = false := by
          simp [affinePairSubstituteCoordinate, hcoord_i]
        simp [hflip, hcoord]
      · have hcoord_j : coordinate x (φ j) ≠ true := by
          intro htrue
          apply hcoord
          simpa [hφ] using htrue
        have hfalse_j : coordinate x (φ j) = false :=
          Bool.eq_false_of_ne_true hcoord_j
        have hcoord_i : coordinate x (φ i) = false := by
          simpa [hφ] using hfalse_j
        have hflip :
            (affinePairSubstituteCoordinate coordinate φ i) x i = true := by
          simp [affinePairSubstituteCoordinate, hcoord_i]
        simp [hflip, hcoord]
  · have hS : ∀ k ∈ S,
        (affinePairSubstituteCoordinate coordinate φ i) x k =
          coordinate x (φ k) := by
      intro k hk
      by_cases hki : k = i
      · exact False.elim (hi (hki ▸ hk))
      · simp [affinePairSubstituteCoordinate, hki]
    have hmono_S := hmono_image S hS
    simp [affinePairSubstituteTerm, hi]
    rw [hmono_S]

lemma eval_affinePairSubstitutePolynomial
    {X ι κ G : Type*} [AddCommGroup G]
    [DecidableEq ι] [DecidableEq κ]
    (coordinate : X → κ → Bool) (φ : ι → κ) (i j : ι)
    (hij : i ≠ j) (hφ : φ i = φ j)
    (p : GroupPolynomial ι G) (x : X) :
    GroupPolynomial.eval (affinePairSubstitutePolynomial φ i j p)
        coordinate x =
      GroupPolynomial.eval p
        (affinePairSubstituteCoordinate coordinate φ i) x := by
  classical
  cases p with
  | mk terms =>
      simp only [affinePairSubstitutePolynomial, GroupPolynomial.eval]
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          rw [eval_affinePairSubstituteTerm coordinate φ i j hij hφ x t.1 t.2]
          rw [ih]

lemma hasDegreeAtMost_affinePairSubstitutePolynomial
    {ι κ G : Type*} [AddCommGroup G] [DecidableEq ι] [DecidableEq κ]
    (φ : ι → κ) (i j : ι) (p : GroupPolynomial ι G) (d : ℕ)
    (hp : p.HasDegreeAtMost d) :
    (affinePairSubstitutePolynomial φ i j p).HasDegreeAtMost d := by
  classical
  intro t ht
  change t ∈ p.terms.flatMap (affinePairSubstituteTerm φ i j) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have hu_deg : u.2.card ≤ d := hp u hu
  rcases u with ⟨c, S⟩
  have hS_deg : S.card ≤ d := by simpa using hu_deg
  dsimp [affinePairSubstituteTerm] at htu
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp [hi, hj] at htu
    · simp [hi, hj] at htu
      rcases htu with rfl | rfl
      · exact Finset.card_image_le.trans (Finset.card_erase_le.trans hS_deg)
      · have hsubset :
            insert (φ i) ((S.erase i).image φ) ⊆ S.image φ := by
          intro v hv
          simp only [Finset.mem_insert] at hv
          rcases hv with rfl | hv
          · exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
          · rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
            exact Finset.mem_image.mpr
              ⟨k, (Finset.mem_erase.mp hk).2, rfl⟩
        exact Finset.card_le_card hsubset |>.trans
          (Finset.card_image_le.trans hS_deg)
  · simp [hi] at htu
    rcases htu with rfl
    exact Finset.card_image_le.trans hS_deg

/-- The coordinates `x` with coordinate `i` complemented. -/
noncomputable def affineCoordinateComplement {X κ : Type*}
    (coordinate : X → κ → Bool) (i : κ) : X → κ → Bool :=
  fun x k => if k = i then !(coordinate x k) else coordinate x k

/-- The substitution `x_i ↦ 1 - x_i` applied to one term `c x_S`, written out multilinearly. -/
noncomputable def affineCoordinateComplementTerm
    {κ G : Type*} [AddCommGroup G] [DecidableEq κ]
    (i : κ) (t : G × Finset κ) : List (G × Finset κ) := by
  let c := t.1
  let S := t.2
  exact if i ∈ S then
    [(c, S.erase i), (-c, insert i (S.erase i))]
  else
    [(c, S)]

/-- The polynomial obtained from `p` by the substitution `x_i ↦ 1 - x_i`. -/
noncomputable def affineCoordinateComplementPolynomial
    {κ G : Type*} [AddCommGroup G] [DecidableEq κ]
    (i : κ) (p : GroupPolynomial κ G) : GroupPolynomial κ G :=
  ⟨p.terms.flatMap (affineCoordinateComplementTerm i)⟩

lemma eval_affineCoordinateComplementTerm
    {X κ G : Type*} [AddCommGroup G] [DecidableEq κ]
    (coordinate : X → κ → Bool) (i : κ) (x : X)
    (c : G) (S : Finset κ) :
    ((affineCoordinateComplementTerm i (c, S)).map
      (fun t : G × Finset κ =>
        GroupPolynomial.monomialEval coordinate t.1 t.2 x)).sum =
      GroupPolynomial.monomialEval
        (affineCoordinateComplement coordinate i) c S x := by
  classical
  by_cases hi : i ∈ S
  · let R := S.erase i
    have hS_erase : ∀ k ∈ S.erase i,
        (affineCoordinateComplement coordinate i) x k = coordinate x k := by
      intro k hk
      simp [affineCoordinateComplement, Finset.mem_erase.mp hk |>.1]
    have hmono_erase :
        GroupPolynomial.monomialEval
            (affineCoordinateComplement coordinate i) c (S.erase i) x =
          GroupPolynomial.monomialEval coordinate c (S.erase i) x := by
      unfold GroupPolynomial.monomialEval
      by_cases htrue : ∀ k ∈ S.erase i, coordinate x k = true
      · have htrue' : ∀ k ∈ S.erase i,
            (affineCoordinateComplement coordinate i) x k = true := by
          intro k hk
          rw [hS_erase k hk]
          exact htrue k hk
        rw [ite_eq_left htrue', ite_eq_left htrue]
      · have htrue' : ¬∀ k ∈ S.erase i,
            (affineCoordinateComplement coordinate i) x k = true := by
          intro h'
          apply htrue
          intro k hk
          rw [← hS_erase k hk]
          exact h' k hk
        rw [ite_eq_right htrue', ite_eq_right htrue]
    have hsource_insert := monomialEval_insert coordinate c i (S.erase i) x
    rw [Finset.insert_erase hi] at hsource_insert
    have hcomplement_insert := monomialEval_insert
      (affineCoordinateComplement coordinate i) c i (S.erase i) x
    rw [Finset.insert_erase hi] at hcomplement_insert
    simp [affineCoordinateComplementTerm, hi]
    rw [monomialEval_neg, hsource_insert, hcomplement_insert]
    by_cases hcoord : coordinate x i = true
    · have hflip :
          (affineCoordinateComplement coordinate i) x i = false := by
        simp [affineCoordinateComplement, hcoord]
      simp [hflip, hcoord]
    · have hfalse : coordinate x i = false :=
        Bool.eq_false_of_ne_true hcoord
      have hflip :
          (affineCoordinateComplement coordinate i) x i = true := by
        simp [affineCoordinateComplement, hfalse]
      rw [← hmono_erase]
      simp [hflip, hfalse]
  · have hS : ∀ k ∈ S,
        (affineCoordinateComplement coordinate i) x k = coordinate x k := by
      intro k hk
      have hki : k ≠ i := by
        intro hki
        exact hi (hki ▸ hk)
      simp [affineCoordinateComplement, hki]
    simp [affineCoordinateComplementTerm, hi]
    unfold GroupPolynomial.monomialEval
    by_cases htrue : ∀ k ∈ S, coordinate x k = true
    · have htrue' : ∀ k ∈ S,
          (affineCoordinateComplement coordinate i) x k = true := by
        intro k hk
        rw [hS k hk]
        exact htrue k hk
      rw [ite_eq_left htrue', ite_eq_left htrue]
    · have htrue' : ¬∀ k ∈ S,
          (affineCoordinateComplement coordinate i) x k = true := by
        intro h'
        apply htrue
        intro k hk
        rw [← hS k hk]
        exact h' k hk
      rw [ite_eq_right htrue', ite_eq_right htrue]

lemma eval_affineCoordinateComplementPolynomial
    {X κ G : Type*} [AddCommGroup G] [DecidableEq κ]
    (coordinate : X → κ → Bool) (i : κ)
    (p : GroupPolynomial κ G) (x : X) :
    GroupPolynomial.eval (affineCoordinateComplementPolynomial i p)
        coordinate x =
      GroupPolynomial.eval p (affineCoordinateComplement coordinate i) x := by
  classical
  cases p with
  | mk terms =>
      simp only [affineCoordinateComplementPolynomial, GroupPolynomial.eval]
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          rw [eval_affineCoordinateComplementTerm coordinate i x t.1 t.2]
          rw [ih]

lemma hasDegreeAtMost_affineCoordinateComplementPolynomial
    {κ G : Type*} [AddCommGroup G] [DecidableEq κ]
    (i : κ) (p : GroupPolynomial κ G) (d : ℕ)
    (hp : p.HasDegreeAtMost d) :
    (affineCoordinateComplementPolynomial i p).HasDegreeAtMost d := by
  classical
  intro t ht
  change t ∈ p.terms.flatMap (affineCoordinateComplementTerm i) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have hu_deg : u.2.card ≤ d := hp u hu
  rcases u with ⟨c, S⟩
  have hS_deg : S.card ≤ d := by simpa using hu_deg
  dsimp [affineCoordinateComplementTerm] at htu
  by_cases hi : i ∈ S
  · simp [hi] at htu
    rcases htu with rfl | rfl
    · change (S.erase i).card ≤ d
      exact Finset.card_erase_le.trans hS_deg
    · change S.card ≤ d
      exact hS_deg
  · simp [hi] at htu
    rcases htu with rfl
    change S.card ≤ d
    exact hS_deg

end Slice.LowDegreeTest
