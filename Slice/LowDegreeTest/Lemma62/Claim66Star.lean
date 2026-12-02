import Slice.LowDegreeTest.Lemma62.Claim69Star

/-!
# TR26-152 Claim 6.6 for a star

Claim 6.9 (`claim69_star_globalPolynomial_of_claim65`) gives a degree-`d` polynomial on the
Boolean cube `{0,1}^{n₁+2n₀}` whose substitution `y_leaf := 1 - y_center` agrees, for each leaf,
with the polynomial `R_i`: the lifted local polynomial written in the ballot basis of the mixed
domain and read as a polynomial on the cube. On the set `S_i` of points with
`y_center ≠ y_leaf` this substitution does not move the point, and `R_i` evaluates there as the
lift of the original local polynomial. So the global polynomial agrees with every local lift on
its `S_i`.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Claim 6.6 of TR26-152, star case. Let the center and at least `d+2` leaves lie among the first
`2n₀ - 2d` slice coordinates, with the center below every leaf, let `0 ≤ δ ≤ 2^(-(2d+6))`, and
let each degree-`d` local polynomial `p i` have lift disagreeing with `f` on at most `δ·|S_i|`
points of `S_i`. Then one degree-`d` polynomial on `{0,1}^{n₁+2n₀}` equals the lift of `p i` at
every point of `S_i`, for every leaf `i`. -/
theorem claim66_star_globalPolynomial_of_claim65
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hdegree : 2 * d ≤ 2 * n - 3)
    (center : Fin (2 * n)) (leaves : Finset (Fin (2 * n)))
    (hcenter : center ∉ leaves)
    (horder : ∀ leaf ∈ leaves, center < leaf)
    (hdt : d + 2 ≤ leaves.card)
    (hcenterEarly : center.val < 2 * n - 2 * d)
    (hleafEarly : ∀ leaf ∈ leaves, leaf.val < 2 * n - 2 * d)
    (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : {leaf // leaf ∈ leaves} →
      GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : ∀ i, (p i).HasDegreeAtMost d)
    (hbad : ∀ i,
      (((claim65_edgeMismatchFiber (n₁ := n₁) center i.1).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift center i.1
            (by
              intro h
              apply hcenter
              rw [h]
              exact i.2)
            (by omega) (p i) z)).card : ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) center i.1).card) :
    ∃ globalPoly : GroupPolynomial (Fin (n₁ + 2 * n)) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i (z : BooleanCube n₁ × Slice (2 * n) n),
        z ∈ claim65_edgeMismatchFiber (n₁ := n₁) center i.1 →
          GroupPolynomial.eval globalPoly (fun x k => x k)
              (flattenBooleanCube z.1
                (fun k => sourceCoordinate z (Sum.inr k))) =
            claim65_edgePolynomialLift center i.1
              (by
                intro h
                apply hcenter
                rw [h]
                exact i.2)
              (by omega) (p i) z := by
  classical
  obtain ⟨globalPoly, hglobalDegree, hglobal⟩ :=
    claim69_star_globalPolynomial_of_claim65
      hn hdegree center leaves hcenter horder hdt
      hcenterEarly hleafEarly delta hdelta hdelta_nonneg f p hp hbad
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i z hz
  have hedge : center ≠ i.1 := by
    intro h
    apply hcenter
    rw [h]
    exact i.2
  let C : GroupPolynomial (SourceVariable n₁ n) G :=
    mixedBallotPolynomial (by omega)
      (fun x y => GroupPolynomial.eval
        (edgeAmbientPolynomial center i.1 (p i)) sourceCoordinate (x, y))
  let R : GroupPolynomial (Fin (n₁ + 2 * n)) G :=
    flattenGroupPolynomial C
  let tail : BooleanCube (2 * n) := fun k =>
    sourceCoordinate z (Sum.inr k)
  let w : BooleanCube (n₁ + 2 * n) := flattenBooleanCube z.1 tail
  let centerFull : Fin (n₁ + 2 * n) :=
    finSumFinEquiv (Sum.inr center)
  let leafFull : Fin (n₁ + 2 * n) :=
    finSumFinEquiv (Sum.inr i.1)
  have hzMismatch : ¬ (center ∈ z.2.1 ↔ i.1 ∈ z.2.1) := by
    simpa [claim65_edgeMismatchFiber] using hz
  have hzComplement : center ∈ z.2.1 ↔ ¬ i.1 ∈ z.2.1 := by
    tauto
  have hrel : w leafFull = !w centerFull := by
    by_cases hc : center ∈ z.2.1
    · have hl : i.1 ∉ z.2.1 := hzComplement.mp hc
      simp [w, tail, centerFull, leafFull, flattenBooleanCube,
        sourceCoordinate, hc, hl]
    · have hl : i.1 ∈ z.2.1 := by
        by_contra hnl
        exact hc (hzComplement.mpr hnl)
      simp [w, tail, centerFull, leafFull, flattenBooleanCube,
        sourceCoordinate, hc, hl]
  have hfixed :
      assStarRestrictionPoint centerFull {leafFull} w = w := by
    funext k
    by_cases hk : k = leafFull
    · subst k
      simp [assStarRestrictionPoint, hrel]
    · simp [assStarRestrictionPoint, hk]
  have hglobalAt :
      GroupPolynomial.eval globalPoly (fun x k => x k) w =
        GroupPolynomial.eval R (fun x k => x k) w := by
    have h := hglobal i w
    change GroupPolynomial.eval globalPoly (fun x k => x k)
        (assStarRestrictionPoint centerFull {leafFull} w) =
      GroupPolynomial.eval R (fun x k => x k)
        (assStarRestrictionPoint centerFull {leafFull} w) at h
    rw [hfixed] at h
    exact h
  calc
    GroupPolynomial.eval globalPoly (fun x k => x k)
        (flattenBooleanCube z.1
          (fun k => sourceCoordinate z (Sum.inr k))) =
        GroupPolynomial.eval globalPoly (fun x k => x k) w := by rfl
    _ = GroupPolynomial.eval R (fun x k => x k) w := hglobalAt
    _ = GroupPolynomial.eval C matchingCoordinate (z.1, tail) := by
      exact eval_flattenGroupPolynomial C z.1 tail
    _ = GroupPolynomial.eval C sourceCoordinate z := by
      rfl
    _ = GroupPolynomial.eval
          (edgeAmbientPolynomial center i.1 (p i))
          sourceCoordinate z := by
      exact eval_mixedBallotPolynomial (by omega)
        (fun x y => GroupPolynomial.eval
          (edgeAmbientPolynomial center i.1 (p i))
          sourceCoordinate (x, y)) z.1 z.2
    _ = claim65_edgePolynomialLift center i.1 hedge
          (by omega) (p i) z := by
      exact eval_edgeAmbientPolynomial_eq_edgePolynomialLift_of_mismatch
        center i.1 hedge (by omega) (p i) z hzComplement

end

end Slice.LowDegreeTest
