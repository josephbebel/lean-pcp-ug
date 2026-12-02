import Slice.LowDegreeTest.Lemma62.Claim69Matching

/-!
# TR26-152 Claim 6.6 for a matching

Claim 6.9 (`claim69_matching_globalPolynomial_of_claim65`) gives a degree-`d` polynomial on the
Boolean cube `{0,1}^{n₁+2n₀}` whose substitution `y_b := 1 - y_a` along each matching edge
`(a, b)` agrees with the polynomial `R_i`: the lifted local polynomial written in the ballot
basis of the mixed domain and read as a polynomial on the cube. On the set `S_i` of points with
`y_a ≠ y_b` this substitution does not move the point, and `R_i` evaluates there as the lift of
the original local polynomial. So the global polynomial agrees with every local lift on its
`S_i`.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Claim 6.6 of TR26-152, matching case. Let `t ≥ d+2` disjoint edges `a i < b i` lie among the
first `2n₀ - 2d` slice coordinates, let `0 ≤ δ ≤ 2^(-(2d+6))`, and let each degree-`d` local
polynomial `p i` have lift disagreeing with `f` on at most `δ·|S_i|` points of `S_i`. Then one
degree-`d` polynomial on `{0,1}^{n₁+2n₀}` equals the lift of `p i` at every point of `S_i`, for
every `i`. -/
theorem claim66_matching_globalPolynomial_of_claim65
    {n₁ n d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hdegree : 2 * d ≤ 2 * n - 4)
    (hdt : d + 2 ≤ t)
    (a b : Fin t → Fin (2 * n))
    (hedge : ∀ i, a i ≠ b i)
    (horder : ∀ i, a i < b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin (2 * n))) ({a j, b j}))
    (haEarly : ∀ i, (a i).val < 2 * n - 2 * d)
    (hbEarly : ∀ i, (b i).val < 2 * n - 2 * d)
    (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : Fin t → GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : ∀ i, (p i).HasDegreeAtMost d)
    (hbad : ∀ i,
      (((claim65_edgeMismatchFiber (n₁ := n₁) (a i) (b i)).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift
            (a i) (b i) (hedge i) (by omega) (p i) z)).card : ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) (a i) (b i)).card) :
    ∃ globalPoly : GroupPolynomial (Fin (n₁ + 2 * n)) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i (z : BooleanCube n₁ × Slice (2 * n) n),
        z ∈ claim65_edgeMismatchFiber (n₁ := n₁) (a i) (b i) →
          GroupPolynomial.eval globalPoly (fun x k => x k)
              (flattenBooleanCube z.1
                (fun k => sourceCoordinate z (Sum.inr k))) =
            claim65_edgePolynomialLift
              (a i) (b i) (hedge i) (by omega) (p i) z := by
  classical
  obtain ⟨globalPoly, hglobalDegree, hglobal⟩ :=
    claim69_matching_globalPolynomial_of_claim65
      hn hdegree hdt a b hedge horder hdisjoint
      haEarly hbEarly delta hdelta hdelta_nonneg f p hp hbad
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i z hz
  let A : Fin (n₁ + 2 * n) := finSumFinEquiv (Sum.inr (a i))
  let B : Fin (n₁ + 2 * n) := finSumFinEquiv (Sum.inr (b i))
  let C : GroupPolynomial (SourceVariable n₁ n) G :=
    mixedBallotPolynomial (by omega)
      (fun x y => GroupPolynomial.eval
        (edgeAmbientPolynomial (a i) (b i) (p i)) sourceCoordinate (x, y))
  let R : GroupPolynomial (Fin (n₁ + 2 * n)) G :=
    flattenGroupPolynomial C
  let tail : BooleanCube (2 * n) := fun k =>
    sourceCoordinate z (Sum.inr k)
  let w : BooleanCube (n₁ + 2 * n) := flattenBooleanCube z.1 tail
  have hzMismatch : ¬ (a i ∈ z.2.1 ↔ b i ∈ z.2.1) := by
    simpa [claim65_edgeMismatchFiber] using hz
  have hzComplement : a i ∈ z.2.1 ↔ ¬ b i ∈ z.2.1 := by
    tauto
  have hAB : A ≠ B := by
    intro h
    apply hedge i
    exact Sum.inr.inj
      ((finSumFinEquiv (m := n₁) (n := 2 * n)).injective h)
  have hrel : w B = !w A := by
    by_cases ha : a i ∈ z.2.1
    · have hb : b i ∉ z.2.1 := hzComplement.mp ha
      simp [w, tail, A, B, flattenBooleanCube, sourceCoordinate, ha, hb]
    · have hb : b i ∈ z.2.1 := by
        by_contra hnb
        exact ha (hzComplement.mpr hnb)
      simp [w, tail, A, B, flattenBooleanCube, sourceCoordinate, ha, hb]
  have hfixed :
      affinePairSubstituteCoordinate (fun x k => x k)
          (claim65_edgeCollapse A B) B w = w := by
    funext k
    by_cases hk : k = B
    · subst k
      simp [affinePairSubstituteCoordinate, claim65_edgeCollapse, hrel]
    · simp [affinePairSubstituteCoordinate, claim65_edgeCollapse, hk]
  have evalSubstitute
      (q : GroupPolynomial (Fin (n₁ + 2 * n)) G) :
      GroupPolynomial.eval (claim65_edgeSubstitute A B q)
          (fun x k => x k) w =
        GroupPolynomial.eval q (fun x k => x k) w := by
    rw [claim65_edgeSubstitute, eval_affinePairSubstitutePolynomial]
    · change GroupPolynomial.eval q (fun x k => x k)
          (affinePairSubstituteCoordinate (fun x k => x k)
            (claim65_edgeCollapse A B) B w) =
        GroupPolynomial.eval q (fun x k => x k) w
      rw [hfixed]
    · exact hAB.symm
    · simp [claim65_edgeCollapse, hAB]
  have hglobalAt :
      GroupPolynomial.eval (claim65_edgeSubstitute A B globalPoly)
          (fun x k => x k) w =
        GroupPolynomial.eval (claim65_edgeSubstitute A B R)
          (fun x k => x k) w := by
    simpa [A, B, R, C] using hglobal i w
  calc
    GroupPolynomial.eval globalPoly (fun x k => x k)
        (flattenBooleanCube z.1
          (fun k => sourceCoordinate z (Sum.inr k))) =
        GroupPolynomial.eval globalPoly (fun x k => x k) w := by rfl
    _ = GroupPolynomial.eval (claim65_edgeSubstitute A B globalPoly)
          (fun x k => x k) w := (evalSubstitute globalPoly).symm
    _ = GroupPolynomial.eval (claim65_edgeSubstitute A B R)
          (fun x k => x k) w := hglobalAt
    _ = GroupPolynomial.eval R (fun x k => x k) w := evalSubstitute R
    _ = GroupPolynomial.eval C matchingCoordinate (z.1, tail) := by
      exact eval_flattenGroupPolynomial C z.1 tail
    _ = GroupPolynomial.eval C sourceCoordinate z := by
      rfl
    _ = GroupPolynomial.eval
          (edgeAmbientPolynomial (a i) (b i) (p i))
          sourceCoordinate z := by
      exact eval_mixedBallotPolynomial (by omega)
        (fun x y => GroupPolynomial.eval
          (edgeAmbientPolynomial (a i) (b i) (p i))
          sourceCoordinate (x, y)) z.1 z.2
    _ = claim65_edgePolynomialLift
          (a i) (b i) (hedge i) (by omega) (p i) z := by
      exact eval_edgeAmbientPolynomial_eq_edgePolynomialLift_of_mismatch
        (a i) (b i) (hedge i) (by omega) (p i) z hzComplement

end

end Slice.LowDegreeTest
