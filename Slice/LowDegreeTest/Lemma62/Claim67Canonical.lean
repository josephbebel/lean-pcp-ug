import Slice.LowDegreeTest.Section4.Proposition41
import Slice.LowDegreeTest.BooleanCube.Junta

/-!
# Canonical mixed ballot representations for Claim 6.7

This file proves the graded product-basis step used in Claim 6.7 of TR26-152. Every function on
`BooleanCube n₁ × Slice (2 * n₀) n₀` has a canonical representation in the product of the
monomial basis of the cube and the Anstee–Rónyai–Sali (ARS02) ballot basis of the slice
(`mixedBallotPolynomial`). If the function is given by a source polynomial of degree at most `d`,
then this canonical representation also has total degree at most `d`
(`claim67_hasDegreeAtMost_mixedBallotPolynomial_of_groupPolynomial`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The cube coordinates in a support `S` of source variables. -/
def claim67_sourceCubeSupport {n₁ n₀ : ℕ}
    (S : Finset (SourceVariable n₁ n₀)) : Finset (Fin n₁) :=
  S.preimage Sum.inl Sum.inl_injective.injOn

/-- The slice coordinates in a support `S` of source variables. -/
def claim67_sourceTailSupport {n₁ n₀ : ℕ}
    (S : Finset (SourceVariable n₁ n₀)) : Finset (Fin (2 * n₀)) :=
  S.preimage Sum.inr Sum.inr_injective.injOn

lemma claim67_mem_sourceCubeSupport {n₁ n₀ : ℕ}
    (S : Finset (SourceVariable n₁ n₀)) (i : Fin n₁) :
    i ∈ claim67_sourceCubeSupport S ↔ Sum.inl i ∈ S := by
  simp [claim67_sourceCubeSupport]

lemma claim67_mem_sourceTailSupport {n₁ n₀ : ℕ}
    (S : Finset (SourceVariable n₁ n₀)) (i : Fin (2 * n₀)) :
    i ∈ claim67_sourceTailSupport S ↔ Sum.inr i ∈ S := by
  simp [claim67_sourceTailSupport]

lemma claim67_sourceSupport_card_split {n₁ n₀ : ℕ}
    (S : Finset (SourceVariable n₁ n₀)) :
    (claim67_sourceCubeSupport S).card +
        (claim67_sourceTailSupport S).card = S.card := by
  classical
  let leftPart := S.filter (fun v => v.isLeft)
  let rightPart := S.filter (fun v => v.isRight)
  have hleft :
      (claim67_sourceCubeSupport S).image Sum.inl = leftPart := by
    ext v
    cases v with
    | inl i => simp [leftPart, claim67_mem_sourceCubeSupport]
    | inr i => simp [leftPart]
  have hright :
      (claim67_sourceTailSupport S).image Sum.inr = rightPart := by
    ext v
    cases v with
    | inl i => simp [rightPart]
    | inr i => simp [rightPart, claim67_mem_sourceTailSupport]
  have hunion : leftPart ∪ rightPart = S := by
    ext v
    cases v <;> simp [leftPart, rightPart]
  have hdisjoint : Disjoint leftPart rightPart := by
    rw [Finset.disjoint_left]
    intro v hvleft hvright
    cases v <;> simp [leftPart, rightPart] at hvleft hvright
  calc
    (claim67_sourceCubeSupport S).card +
        (claim67_sourceTailSupport S).card =
        leftPart.card + rightPart.card := by
      rw [← Finset.card_image_of_injective
          (claim67_sourceCubeSupport S)
          (Sum.inl_injective : Function.Injective
            (fun i : Fin n₁ => (Sum.inl i : SourceVariable n₁ n₀))),
        ← Finset.card_image_of_injective
          (claim67_sourceTailSupport S)
          (Sum.inr_injective : Function.Injective
            (fun i : Fin (2 * n₀) => (Sum.inr i : SourceVariable n₁ n₀))),
        hleft, hright]
    _ = (leftPart ∪ rightPart).card :=
      (Finset.card_union_of_disjoint hdisjoint).symm
    _ = S.card := by rw [hunion]

lemma claim67_sourceMonomialEval_eq
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (SourceVariable n₁ n₀))
    (x : BooleanCube n₁) (y : Slice (2 * n₀) n₀) :
    GroupPolynomial.monomialEval sourceCoordinate c S (x, y) =
      if ∀ i ∈ claim67_sourceCubeSupport S, x i = true then
        GroupPolynomial.monomialEval sliceCoordinate c
          (claim67_sourceTailSupport S) y
      else 0 := by
  classical
  have hall :
      (∀ v ∈ S, sourceCoordinate (x, y) v = true) ↔
        (∀ i ∈ claim67_sourceCubeSupport S, x i = true) ∧
          ∀ j ∈ claim67_sourceTailSupport S,
            sliceCoordinate y j = true := by
    constructor
    · intro h
      constructor
      · intro i hi
        exact h (Sum.inl i) ((claim67_mem_sourceCubeSupport S i).mp hi)
      · intro j hj
        exact h (Sum.inr j) ((claim67_mem_sourceTailSupport S j).mp hj)
    · rintro ⟨hx, hy⟩ v hv
      cases v with
      | inl i =>
          exact hx i ((claim67_mem_sourceCubeSupport S i).mpr hv)
      | inr j =>
          exact hy j ((claim67_mem_sourceTailSupport S j).mpr hv)
  unfold GroupPolynomial.monomialEval
  by_cases hx : ∀ i ∈ claim67_sourceCubeSupport S, x i = true
  · by_cases hy : ∀ j ∈ claim67_sourceTailSupport S,
        sliceCoordinate y j = true
    · rw [ite_eq_left (hall.mpr ⟨hx, hy⟩), ite_eq_left hx, ite_eq_left hy]
    · rw [ite_eq_right (fun h => hy (hall.mp h).2),
        ite_eq_left hx, ite_eq_right hy]
  · rw [ite_eq_right (fun h => hx (hall.mp h).1), ite_eq_right hx]

lemma claim67_cubeCoefficient_add
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f g : BooleanCube n → G) (A : Finset (Fin n)) :
    cubeCoefficient (fun x => f x + g x) A =
      cubeCoefficient f A + cubeCoefficient g A := by
  classical
  simp only [cubeCoefficient, smul_add]
  rw [Finset.sum_add_distrib]

lemma claim67_cubeCoefficient_zero
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (A : Finset (Fin n)) :
    cubeCoefficient (fun _ => (0 : G)) A = 0 := by
  simp [cubeCoefficient]

lemma claim67_mixedCoefficient_add
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (f g : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    mixedCoefficient hN (fun x y => f x y + g x y) A T =
      mixedCoefficient hN f A T + mixedCoefficient hN g A T := by
  unfold mixedCoefficient
  rw [show
      (fun x => ars02Coefficient hN (fun y => f x y + g x y) T) =
        (fun x => ars02Coefficient hN (f x) T +
          ars02Coefficient hN (g x) T) by
    funext x
    exact congrFun (ars02Coefficient_add hN (f x) (g x)) T]
  exact claim67_cubeCoefficient_add _ _ A

lemma claim67_mixedCoefficient_zero
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    mixedCoefficient hN (fun _ _ => (0 : G)) A T = 0 := by
  unfold mixedCoefficient
  rw [show
      (fun _ : BooleanCube n₁ =>
        ars02Coefficient hN (fun _ : Slice (2 * n₀) n₀ => (0 : G)) T) =
        (fun _ => (0 : G)) by
    funext x
    exact congrFun (ars02Coefficient_zero (G := G) hN) T]
  exact claim67_cubeCoefficient_zero A

lemma claim67_single_mixedCoefficient_support
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (c : G) (S : Finset (SourceVariable n₁ n₀))
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀)
    (hcoeff : mixedCoefficient hN
      (fun x y => GroupPolynomial.monomialEval sourceCoordinate c S (x, y))
      A T ≠ 0) :
    A.card + T.1.card ≤ S.card := by
  classical
  let g : BooleanCube n₁ → G := fun x =>
    ars02Coefficient hN
      (fun y => GroupPolynomial.monomialEval sourceCoordinate c S (x, y)) T
  let jt : BooleanJuntaTerm n₁ G :=
    { support := claim67_sourceCubeSupport S
      value := g
      dependsOn := by
        intro x x' hxx
        dsimp [g]
        apply congrFun
        apply congrArg (fun f : Slice (2 * n₀) n₀ → G =>
          ars02Coefficient hN f)
        funext y
        rw [claim67_sourceMonomialEval_eq,
          claim67_sourceMonomialEval_eq]
        have hgate :
            (∀ i ∈ claim67_sourceCubeSupport S, x i = true) ↔
              ∀ i ∈ claim67_sourceCubeSupport S, x' i = true := by
          constructor
          · intro hx i hi
            rw [← hxx i hi]
            exact hx i hi
          · intro hx i hi
            rw [hxx i hi]
            exact hx i hi
        by_cases hx : ∀ i ∈ claim67_sourceCubeSupport S, x i = true
        · rw [ite_eq_left hx, ite_eq_left (hgate.mp hx)]
        · rw [ite_eq_right hx,
            ite_eq_right (fun hx' => hx (hgate.mpr hx'))] }
  have hAsub : A ⊆ claim67_sourceCubeSupport S := by
    by_contra hnot
    have hz := cubeCoefficient_eq_zero_of_booleanJuntaTerm_not_subset jt hnot
    apply hcoeff
    simpa [mixedCoefficient, jt, g] using hz
  have hTcard : T.1.card ≤ (claim67_sourceTailSupport S).card := by
    by_contra hnot
    have hlt : (claim67_sourceTailSupport S).card < T.1.card :=
      Nat.lt_of_not_ge hnot
    have hgzero : ∀ x : BooleanCube n₁, g x = 0 := by
      intro x
      dsimp [g]
      rw [show
          (fun y => GroupPolynomial.monomialEval sourceCoordinate c S (x, y)) =
            (fun y => if ∀ i ∈ claim67_sourceCubeSupport S, x i = true then
              GroupPolynomial.monomialEval sliceCoordinate c
                (claim67_sourceTailSupport S) y else 0) by
        funext y
        exact claim67_sourceMonomialEval_eq c S x y]
      by_cases hx : ∀ i ∈ claim67_sourceCubeSupport S, x i = true
      · simp only [ite_eq_left hx]
        let q : GroupPolynomial (Fin (2 * n₀)) G :=
          ⟨[(c, claim67_sourceTailSupport S)]⟩
        have hq : q.HasDegreeAtMost (claim67_sourceTailSupport S).card := by
          intro u hu
          change u ∈ [(c, claim67_sourceTailSupport S)] at hu
          rcases List.mem_singleton.mp hu with rfl
          exact le_rfl
        have hz := ars02Coefficient_supported_of_groupPolynomial
          hN q hq T hlt
        simpa [q, GroupPolynomial.eval] using hz
      · simp only [ite_eq_right hx]
        exact congrFun (ars02Coefficient_zero (G := G) hN) T
    apply hcoeff
    change cubeCoefficient g A = 0
    rw [show g = (fun _ => (0 : G)) by funext x; exact hgzero x]
    exact claim67_cubeCoefficient_zero A
  calc
    A.card + T.1.card ≤
        (claim67_sourceCubeSupport S).card +
          (claim67_sourceTailSupport S).card :=
      Nat.add_le_add (Finset.card_le_card hAsub) hTcard
    _ = S.card := claim67_sourceSupport_card_split S

/-- If the function given by a source polynomial of degree at most `d` has a nonzero mixed
coefficient at the cube set `A` and ballot support `T`, then `|A| + |T| ≤ d`. -/
theorem claim67_mixedCoefficient_supported_of_groupPolynomial
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀)
    (hcoeff : mixedCoefficient hN
      (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y)) A T ≠ 0) :
    A.card + T.1.card ≤ d := by
  classical
  rcases p with ⟨terms⟩
  induction terms with
  | nil =>
      exfalso
      apply hcoeff
      simpa [GroupPolynomial.eval] using
        (claim67_mixedCoefficient_zero (G := G) hN A T)
  | cons t ts ih =>
      let q : GroupPolynomial (SourceVariable n₁ n₀) G := ⟨ts⟩
      let monomial : BooleanCube n₁ → Slice (2 * n₀) n₀ → G := fun x y =>
        GroupPolynomial.monomialEval sourceCoordinate t.1 t.2 (x, y)
      let tail : BooleanCube n₁ → Slice (2 * n₀) n₀ → G := fun x y =>
        GroupPolynomial.eval q sourceCoordinate (x, y)
      have heval :
          (fun x y => GroupPolynomial.eval
            (⟨t :: ts⟩ : GroupPolynomial (SourceVariable n₁ n₀) G)
              sourceCoordinate (x, y)) =
            fun x y => monomial x y + tail x y := by
        funext x y
        simp [GroupPolynomial.eval, monomial, tail, q]
      have hsplit :
          mixedCoefficient hN
              (fun x y => GroupPolynomial.eval
                (⟨t :: ts⟩ : GroupPolynomial (SourceVariable n₁ n₀) G)
                  sourceCoordinate (x, y)) A T =
            mixedCoefficient hN monomial A T +
              mixedCoefficient hN tail A T := by
        rw [heval]
        exact claim67_mixedCoefficient_add hN monomial tail A T
      by_cases hmono : mixedCoefficient hN monomial A T ≠ 0
      · calc
          A.card + T.1.card ≤ t.2.card := by
            exact claim67_single_mixedCoefficient_support hN t.1 t.2 A T hmono
          _ ≤ d := hp t (by simp)
      · have hmonoZero : mixedCoefficient hN monomial A T = 0 :=
          not_ne_iff.mp hmono
        have htailCoeff : mixedCoefficient hN tail A T ≠ 0 := by
          intro htailZero
          apply hcoeff
          rw [hsplit, hmonoZero, htailZero, add_zero]
        have hpTail : q.HasDegreeAtMost d := by
          intro u hu
          exact hp u (by simp [q, hu])
        exact ih hpTail htailCoeff

/-- The canonical mixed cube/ballot representation of a function given by a source polynomial of
degree at most `d` has degree at most `d`. -/
theorem claim67_hasDegreeAtMost_mixedBallotPolynomial_of_groupPolynomial
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    (mixedBallotPolynomial hN
      (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))).HasDegreeAtMost d := by
  apply hasDegreeAtMost_mixedBallotPolynomial hN
  intro A T hcoeff
  exact claim67_mixedCoefficient_supported_of_groupPolynomial hN p hp A T hcoeff

end

end Slice.LowDegreeTest
