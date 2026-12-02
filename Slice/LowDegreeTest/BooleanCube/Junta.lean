import Slice.LowDegreeTest.BooleanCube.Subcube

namespace Slice.LowDegreeTest

/-!
# Junta degree on the Boolean cube

Definition 2.4 of Amireddy, Srinivasan and Sudan [ASS23] writes a function as a finite sum of
functions, each of which depends on at most `d` coordinates. A `BooleanJuntaTerm` records that
dependence directly on the full cube, which avoids choosing an ordering of a coordinate set and
keeps the content of the definition unchanged. The file proves that junta degree at most `d` is
equivalent to being a polynomial of degree at most `d`
(`isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost`,
`booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost`).
-/

/-- A function on `{0,1}^n` together with a coordinate set `support` such that its value depends
only on the coordinates in `support`. -/
structure BooleanJuntaTerm (n : ℕ) (G : Type*) [AddCommGroup G] where
  support : Finset (Fin n)
  value : BooleanCube n → G
  dependsOn : ∀ ⦃x y : BooleanCube n⦄,
    (∀ i ∈ support, x i = y i) → value x = value y

namespace BooleanJuntaTerm

/-- The monomial `c x_S` as a junta term with support `S`. -/
noncomputable def monomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (Fin n)) : BooleanJuntaTerm n G where
  support := S
  value := fun x => GroupPolynomial.monomialEval (fun b k => b k) c S x
  dependsOn := by
    intro x y hxy
    unfold GroupPolynomial.monomialEval
    by_cases hx : ∀ i ∈ S, x i = true
    · have hy : ∀ i ∈ S, y i = true := by
        intro i hi
        rw [← hxy i hi]
        exact hx i hi
      rw [ite_eq_left hx, ite_eq_left hy]
    · have hy : ¬ ∀ i ∈ S, y i = true := by
        intro hy
        apply hx
        intro i hi
        rw [hxy i hi]
        exact hy i hi
      rw [ite_eq_right hx, ite_eq_right hy]

end BooleanJuntaTerm

/-- `f` has junta degree at most `d`: it is a finite sum of functions each depending on at most
`d` coordinates ([ASS23], Definition 2.4). -/
def BooleanJuntaDegreeAtMost {n : ℕ} {G : Type*} [AddCommGroup G]
    (d : ℕ) (f : BooleanCube n → G) : Prop :=
  ∃ terms : List (BooleanJuntaTerm n G),
    (∀ t ∈ terms, t.support.card ≤ d) ∧
    ∀ x, f x = (terms.map (fun t => t.value x)).sum

/-- A polynomial of degree at most `d` on the cube has junta degree at most `d`. -/
theorem isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    [DecidableEq (Fin n)]
    {f : BooleanCube n → G}
    (hf : GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d f) :
    BooleanJuntaDegreeAtMost d f := by
  rcases hf with ⟨p, hp, hpf⟩
  refine ⟨p.terms.map (fun t => BooleanJuntaTerm.monomial t.1 t.2), ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    exact hp u hu
  · intro x
    rw [← hpf x]
    change (p.terms.map (fun t : G × Finset (Fin n) =>
      GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 x)).sum = _
    rw [show
        List.map (fun t : BooleanJuntaTerm n G => t.value x)
            (p.terms.map (fun t => BooleanJuntaTerm.monomial t.1 t.2)) =
          p.terms.map (fun t : G × Finset (Fin n) =>
            (BooleanJuntaTerm.monomial t.1 t.2).value x) by
      rw [List.map_map]
      rfl]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rfl

lemma cubeCoefficient_eq_zero_of_booleanJuntaTerm_not_subset
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (t : BooleanJuntaTerm n G) {A : Finset (Fin n)}
    (hA : ¬ A ⊆ t.support) :
    cubeCoefficient t.value A = 0 := by
  classical
  rw [Finset.not_subset] at hA
  rcases hA with ⟨i, hiA, hiSupport⟩
  let R := A.erase i
  have hiR : i ∉ R := by
    simp [R]
  have hAeq : insert i R = A := by
    exact Finset.insert_erase hiA
  rw [← hAeq, cubeCoefficient, Finset.sum_powerset_insert hiR]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro B hB
  have hBsub : B ⊆ R := Finset.mem_powerset.mp hB
  have hBcard : B.card ≤ R.card := Finset.card_le_card hBsub
  have hiB : i ∉ B := fun hi => hiR (hBsub hi)
  have hpoint :
      t.value (booleanCubePoint (insert i B)) =
        t.value (booleanCubePoint B) := by
    apply t.dependsOn
    intro j hj
    by_cases hji : j = i
    · subst j
      exact (hiSupport hj).elim
    · simp [booleanCubePoint, hji]
  have hfirst :
      ((-1 : ℤ) ^ ((insert i R).card - B.card)) •
          t.value (booleanCubePoint B) =
        -(((-1 : ℤ) ^ (R.card - B.card)) •
          t.value (booleanCubePoint B)) := by
    rw [Finset.card_insert_of_notMem hiR]
    have hexp : R.card + 1 - B.card = (R.card - B.card) + 1 := by
      omega
    rw [hexp]
    have hpow : (-1 : ℤ) ^ ((R.card - B.card) + 1) =
        -((-1 : ℤ) ^ (R.card - B.card)) := by
      rw [pow_succ]
      ring
    rw [hpow, neg_zsmul]
  have hsecond :
      ((-1 : ℤ) ^ ((insert i R).card - (insert i B).card)) •
          t.value (booleanCubePoint (insert i B)) =
        ((-1 : ℤ) ^ (R.card - B.card)) •
          t.value (booleanCubePoint B) := by
    rw [Finset.card_insert_of_notMem hiR, Finset.card_insert_of_notMem hiB,
      hpoint]
    congr 2
    omega
  rw [hfirst, hsecond]
  abel

lemma eval_cubePolynomial_at
    {n : ℕ} {G : Type*} [AddCommGroup G]
    [DecidableEq (Fin n)]
    (g : BooleanCube n → G) (x : BooleanCube n) :
    GroupPolynomial.eval (cubePolynomial g) (fun b k => b k) x = g x := by
  rw [← booleanCubePoint_booleanCubeSupport x]
  exact eval_cubePolynomial g (booleanCubeSupport x)

/-- A function of junta degree at most `d` on the cube is a polynomial of degree at most `d`. -/
theorem booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    [DecidableEq (Fin n)]
    {f : BooleanCube n → G}
    (hf : BooleanJuntaDegreeAtMost d f) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d f := by
  rcases hf with ⟨terms, hterms, heval⟩
  have htermDegree : ∀ t ∈ terms,
      (cubePolynomial t.value).HasDegreeAtMost d := by
    intro t ht
    apply hasDegreeAtMost_cubePolynomial
    intro A hA
    by_cases hsub : A ⊆ t.support
    · exact (Finset.card_le_card hsub).trans (hterms t ht)
    · exfalso
      apply hA
      exact cubeCoefficient_eq_zero_of_booleanJuntaTerm_not_subset t hsub
  have hflat : ∀ (x : BooleanCube n) (ts : List (BooleanJuntaTerm n G)),
      (List.map (fun u : G × Finset (Fin n) =>
        GroupPolynomial.monomialEval (fun b k => b k) u.1 u.2 x)
        (ts.flatMap (fun t => (cubePolynomial t.value).terms))).sum =
        (ts.map (fun t => t.value x)).sum := by
    intro x ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons]
        rw [show
            (List.map (fun u : G × Finset (Fin n) =>
              GroupPolynomial.monomialEval (fun b k => b k) u.1 u.2 x)
              (cubePolynomial t.value).terms).sum = t.value x by
          change GroupPolynomial.eval (cubePolynomial t.value)
            (fun b k => b k) x = t.value x
          exact eval_cubePolynomial_at t.value x]
        rw [ih]
  let p : GroupPolynomial (Fin n) G :=
    ⟨terms.flatMap (fun t => (cubePolynomial t.value).terms)⟩
  refine ⟨p, ?_, ?_⟩
  · intro u hu
    change u ∈ terms.flatMap (fun t => (cubePolynomial t.value).terms) at hu
    rcases List.mem_flatMap.mp hu with ⟨t, ht, hu⟩
    exact htermDegree t ht u hu
  · intro x
    rw [heval x]
    change
      (List.map (fun u : G × Finset (Fin n) =>
        GroupPolynomial.monomialEval (fun b k => b k) u.1 u.2 x)
        (terms.flatMap (fun t => (cubePolynomial t.value).terms))).sum =
        (terms.map (fun t => t.value x)).sum
    exact hflat x terms

end Slice.LowDegreeTest
