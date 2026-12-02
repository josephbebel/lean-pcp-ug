import Slice.LowDegreeTest.Lemma62.Claim67RestrictionSupport

/-!
# Claim 6.7 mixed-basis uniqueness

A polynomial supported on the Anstee–Rónyai–Sali (ARS02) basis of the slice `Slice M k` is
determined by its values on the slice, and its value at every point of the Boolean cube is the
same coefficient sum. Hence two such polynomials that agree on the slice agree on the whole cube
`BooleanCube M` (`claim67_ars02Supported_eval_eq_on_booleanCube_of_eq_on_slice`). The same holds
on the mixed domain, with cube monomials times ARS02 basis monomials
(`claim67_mixedBasisSupported_eval_eq_on_booleanCube_of_eq_on_slice`). This is the
coefficient-uniqueness step in the proof of Claim 6.7 of TR26-152.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Evaluation of a polynomial already supported on the ARS02 basis is its
ARS02 coefficient evaluation. -/
lemma claim67_eval_eq_ars02EvaluationHom_of_terms_supported
    {M k : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin M) G)
    (hp : ∀ t ∈ p.terms, t.2 ∈ ars02Supports M k)
    (y : Slice M k) :
    GroupPolynomial.eval p sliceCoordinate y =
      ars02EvaluationHom (fun U => GroupPolynomial.coeff p U.1) y := by
  classical
  rcases p with ⟨terms⟩
  induction terms with
  | nil =>
      simp [GroupPolynomial.eval, GroupPolynomial.coeff,
        ars02EvaluationHom_apply]
  | cons t ts ih =>
      rcases t with ⟨c, T⟩
      have hT : T ∈ ars02Supports M k := hp (c, T) (by simp)
      let U₀ : ars02Supports M k := ⟨T, hT⟩
      have htail : ∀ u ∈ ts, u.2 ∈ ars02Supports M k := by
        intro u hu
        exact hp u (by simp [hu])
      have ih' := ih htail
      rw [ars02EvaluationHom_apply]
      simp only [GroupPolynomial.eval, List.map_cons, List.sum_cons]
      change GroupPolynomial.monomialEval sliceCoordinate c T y +
        GroupPolynomial.eval ({terms := ts} : GroupPolynomial (Fin M) G)
          sliceCoordinate y = _
      rw [ih']
      rw [ars02EvaluationHom_apply]
      have hhead :
          GroupPolynomial.monomialEval sliceCoordinate c T y =
            ∑ U : ars02Supports M k,
              if U.1 ⊆ y.1 then (if T = U.1 then c else 0) else 0 := by
        rw [Fintype.sum_eq_single U₀]
        · dsimp [U₀]
          rw [ite_eq_left rfl]
          change GroupPolynomial.monomialEval sliceCoordinate c T y =
            if T ⊆ y.1 then c else 0
          by_cases hsub : T ⊆ y.1
          · rw [ite_eq_left hsub]
            unfold GroupPolynomial.monomialEval
            rw [ite_eq_left]
            intro i hi
            simp [sliceCoordinate, hsub hi]
          · rw [ite_eq_right hsub]
            unfold GroupPolynomial.monomialEval
            rw [ite_eq_right]
            intro hall
            apply hsub
            intro i hi
            have hi' := hall i hi
            by_contra hinot
            have hfalse : sliceCoordinate y i = false := by
              simp [sliceCoordinate, hinot]
            rw [hfalse] at hi'
            contradiction
        · intro U hne
          have hTU : T ≠ U.1 := by
            intro h
            apply hne
            apply Subtype.ext
            exact h.symm
          simp [hTU]
      rw [hhead]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro U hU
      by_cases hUy : U.1 ⊆ y.1
      · simp [GroupPolynomial.coeff, hUy]
      · simp [hUy]

/-- The same supported coefficient family evaluates the polynomial at every
Boolean point, not only at points of the slice. -/
lemma claim67_eval_booleanCube_eq_ars02CoefficientSum_of_terms_supported
    {M k : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin M) G)
    (hp : ∀ t ∈ p.terms, t.2 ∈ ars02Supports M k)
    (z : BooleanCube M) :
    GroupPolynomial.eval p (fun z i => z i) z =
      ∑ U : ars02Supports M k,
        if U.1 ⊆ booleanCubeSupport z then
          GroupPolynomial.coeff p U.1 else 0 := by
  classical
  have hbase := eval_booleanCubePoint_eq_sum_coeff_subset
    p (booleanCubeSupport z)
  rw [booleanCubePoint_booleanCubeSupport] at hbase
  rw [hbase]
  let f : Finset (Fin M) → G := fun A =>
    if A ⊆ booleanCubeSupport z then GroupPolynomial.coeff p A else 0
  have hzero : ∀ A : Finset (Fin M), A ∉ ars02Supports M k →
      GroupPolynomial.coeff p A = 0 := by
    intro A hA
    unfold GroupPolynomial.coeff
    apply List.sum_eq_zero
    intro g hg
    rcases List.mem_map.mp hg with ⟨t, ht, rfl⟩
    by_cases hEq : t.2 = A
    · exact (hA (hEq ▸ hp t ht)).elim
    · simp [hEq]
  have hrestrict :
      (∑ A : Finset (Fin M), f A) =
        ∑ A ∈ ars02Supports M k, f A := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro A hAuniv hAnot
    simp [f, hzero A hAnot]
  rw [hrestrict]
  simpa only [f, Finset.attach_eq_univ] using
    (Finset.sum_attach (ars02Supports M k) f).symm

/-- ARS02-supported polynomials that agree on the slice agree on the full
Boolean cube.  This is the coefficient-uniqueness operation used in Claim 6.7. -/
theorem claim67_ars02Supported_eval_eq_on_booleanCube_of_eq_on_slice
    {M k : ℕ} {G : Type*} [AddCommGroup G]
    (hkm : k ≤ M)
    (p q : GroupPolynomial (Fin M) G)
    (hp : ∀ t ∈ p.terms, t.2 ∈ ars02Supports M k)
    (hq : ∀ t ∈ q.terms, t.2 ∈ ars02Supports M k)
    (heq : ∀ y : Slice M k,
      GroupPolynomial.eval p sliceCoordinate y =
        GroupPolynomial.eval q sliceCoordinate y) :
    ∀ z : BooleanCube M,
      GroupPolynomial.eval p (fun z i => z i) z =
        GroupPolynomial.eval q (fun z i => z i) z := by
  have hcoeff :
      (fun U : ars02Supports M k => GroupPolynomial.coeff p U.1) =
        fun U => GroupPolynomial.coeff q U.1 := by
    apply (ars02EvaluationHom_bijective (G := G) hkm).1
    funext y
    rw [← claim67_eval_eq_ars02EvaluationHom_of_terms_supported p hp y,
      ← claim67_eval_eq_ars02EvaluationHom_of_terms_supported q hq y]
    exact heq y
  intro z
  rw [claim67_eval_booleanCube_eq_ars02CoefficientSum_of_terms_supported
      p hp z,
    claim67_eval_booleanCube_eq_ars02CoefficientSum_of_terms_supported
      q hq z]
  apply Finset.sum_congr rfl
  intro U hU
  rw [congrFun hcoeff U]

/-- One mixed term `c x_A y_U` with the cube coordinates fixed to `x`: the slice term `c' y_U`,
where `c' = c` if `x` is true on `A` and `c' = 0` otherwise. -/
noncomputable def claim67_fixedCubeTailTerm
    {n₁ M : ℕ} {G : Type*} [AddCommGroup G]
    (x : BooleanCube n₁)
    (t : G × Finset (MixedSliceVariable n₁ M)) :
    G × Finset (Fin M) :=
  (if ∀ a, Sum.inl a ∈ t.2 → x a = true then t.1 else 0,
    claim65_mixedTailSupport t.2)

/-- The polynomial in the slice variables obtained from a mixed polynomial `p` by fixing the cube
coordinates to `x`. -/
noncomputable def claim67_fixedCubeTailPolynomial
    {n₁ M : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n₁ M) G)
    (x : BooleanCube n₁) : GroupPolynomial (Fin M) G :=
  ⟨p.terms.map (claim67_fixedCubeTailTerm x)⟩

lemma eval_claim67_fixedCubeTailTerm
    {n₁ M : ℕ} {G : Type*} [AddCommGroup G]
    {Y : Type*} (coordinate : Y → Fin M → Bool)
    (x : BooleanCube n₁)
    (c : G) (T : Finset (MixedSliceVariable n₁ M)) (y : Y) :
    GroupPolynomial.monomialEval coordinate
        (claim67_fixedCubeTailTerm x (c, T)).1
        (claim67_fixedCubeTailTerm x (c, T)).2 y =
      GroupPolynomial.monomialEval
        (fun z : BooleanCube n₁ × Y => Sum.elim z.1 (coordinate z.2))
        c T (x, y) := by
  classical
  unfold claim67_fixedCubeTailTerm GroupPolynomial.monomialEval
  have hiff :
      (∀ v ∈ T, Sum.elim x (coordinate y) v = true) ↔
        (∀ a, Sum.inl a ∈ T → x a = true) ∧
          ∀ i ∈ claim65_mixedTailSupport T, coordinate y i = true := by
    constructor
    · intro h
      constructor
      · intro a ha
        exact h (Sum.inl a) ha
      · intro i hi
        exact h (Sum.inr i) ((claim65_mem_mixedTailSupport T i).mp hi)
    · rintro ⟨hx, hy⟩ v hv
      cases v with
      | inl a => exact hx a hv
      | inr i =>
          exact hy i ((claim65_mem_mixedTailSupport T i).mpr hv)
  by_cases hx : ∀ a, Sum.inl a ∈ T → x a = true
  · by_cases hy : ∀ i ∈ claim65_mixedTailSupport T,
        coordinate y i = true
    · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (hiff.mpr ⟨hx, hy⟩)]
    · rw [ite_eq_left hx, ite_eq_right hy,
        ite_eq_right (fun h => hy (hiff.mp h).2)]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hiff.mp h).1)]
    simp

lemma eval_claim67_fixedCubeTailPolynomial
    {n₁ M : ℕ} {G : Type*} [AddCommGroup G]
    {Y : Type*} (coordinate : Y → Fin M → Bool)
    (p : GroupPolynomial (MixedSliceVariable n₁ M) G)
    (x : BooleanCube n₁) (y : Y) :
    GroupPolynomial.eval (claim67_fixedCubeTailPolynomial p x)
        coordinate y =
      GroupPolynomial.eval p
        (fun z : BooleanCube n₁ × Y => Sum.elim z.1 (coordinate z.2))
        (x, y) := by
  classical
  rcases p with ⟨terms⟩
  induction terms with
  | nil => simp [claim67_fixedCubeTailPolynomial, GroupPolynomial.eval]
  | cons t ts ih =>
      rcases t with ⟨c, T⟩
      simp only [claim67_fixedCubeTailPolynomial, GroupPolynomial.eval,
        List.map_cons, List.sum_cons]
      rw [eval_claim67_fixedCubeTailTerm coordinate x c T y]
      exact congrArg
        (fun u => GroupPolynomial.monomialEval
          (fun z : BooleanCube n₁ × Y => Sum.elim z.1 (coordinate z.2))
          c T (x, y) + u) ih

lemma claim67_fixedCubeTailPolynomial_terms_supported
    {n₁ M k : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n₁ M) G)
    (hp : ∀ t ∈ p.terms,
      ∃ (A : Finset (Fin n₁)) (U : ars02Supports M k),
        t.2 = A.image (fun i =>
            (Sum.inl i : MixedSliceVariable n₁ M)) ∪
          U.1.image (fun i =>
            (Sum.inr i : MixedSliceVariable n₁ M)))
    (x : BooleanCube n₁) :
    ∀ t ∈ (claim67_fixedCubeTailPolynomial p x).terms,
      t.2 ∈ ars02Supports M k := by
  classical
  intro t ht
  change t ∈ p.terms.map (claim67_fixedCubeTailTerm x) at ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  rcases hp u hu with ⟨A, U, hsupport⟩
  change claim65_mixedTailSupport u.2 ∈ ars02Supports M k
  rw [hsupport]
  have htail :
      claim65_mixedTailSupport
          (A.image (fun i => (Sum.inl i : MixedSliceVariable n₁ M)) ∪
            U.1.image (fun i => (Sum.inr i : MixedSliceVariable n₁ M))) =
        U.1 := by
    ext i
    simp [claim65_mixedTailSupport]
  rw [htail]
  exact U.2

/-- Product-basis uniqueness on the mixed domain: two polynomials in mixed cube/slice variables
whose terms are each a cube monomial times an ARS02 basis monomial of `Slice M k`, and which agree
on `BooleanCube n₁ × Slice M k`, agree on all of `BooleanCube n₁ × BooleanCube M`. -/
theorem claim67_mixedBasisSupported_eval_eq_on_booleanCube_of_eq_on_slice
    {n₁ M k : ℕ} {G : Type*} [AddCommGroup G]
    (hkm : k ≤ M)
    (p q : GroupPolynomial (MixedSliceVariable n₁ M) G)
    (hp : ∀ t ∈ p.terms,
      ∃ (A : Finset (Fin n₁)) (U : ars02Supports M k),
        t.2 = A.image (fun i =>
            (Sum.inl i : MixedSliceVariable n₁ M)) ∪
          U.1.image (fun i =>
            (Sum.inr i : MixedSliceVariable n₁ M)))
    (hq : ∀ t ∈ q.terms,
      ∃ (A : Finset (Fin n₁)) (U : ars02Supports M k),
        t.2 = A.image (fun i =>
            (Sum.inl i : MixedSliceVariable n₁ M)) ∪
          U.1.image (fun i =>
            (Sum.inr i : MixedSliceVariable n₁ M)))
    (heq : ∀ z : BooleanCube n₁ × Slice M k,
      GroupPolynomial.eval p mixedSliceCoordinate z =
        GroupPolynomial.eval q mixedSliceCoordinate z) :
    ∀ z : BooleanCube n₁ × BooleanCube M,
      GroupPolynomial.eval p (fun z => Sum.elim z.1 z.2) z =
        GroupPolynomial.eval q (fun z => Sum.elim z.1 z.2) z := by
  intro z
  let pTail := claim67_fixedCubeTailPolynomial p z.1
  let qTail := claim67_fixedCubeTailPolynomial q z.1
  have hpTail : ∀ t ∈ pTail.terms, t.2 ∈ ars02Supports M k :=
    claim67_fixedCubeTailPolynomial_terms_supported p hp z.1
  have hqTail : ∀ t ∈ qTail.terms, t.2 ∈ ars02Supports M k :=
    claim67_fixedCubeTailPolynomial_terms_supported q hq z.1
  have htailEq : ∀ y : Slice M k,
      GroupPolynomial.eval pTail sliceCoordinate y =
        GroupPolynomial.eval qTail sliceCoordinate y := by
    intro y
    rw [eval_claim67_fixedCubeTailPolynomial,
      eval_claim67_fixedCubeTailPolynomial]
    exact heq (z.1, y)
  have hfull :=
    claim67_ars02Supported_eval_eq_on_booleanCube_of_eq_on_slice
      hkm pTail qTail hpTail hqTail htailEq z.2
  rw [eval_claim67_fixedCubeTailPolynomial,
    eval_claim67_fixedCubeTailPolynomial] at hfull
  exact hfull

end

end Slice.LowDegreeTest
