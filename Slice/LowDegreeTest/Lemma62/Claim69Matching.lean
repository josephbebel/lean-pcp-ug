import Slice.LowDegreeTest.Lemma62.Claim67MatchingFlatten

/-!
# TR26-152 Claim 6.9 for a matching

For each selected matching edge, the lifted local polynomial is written in the ballot basis and
flattened to a polynomial `R_i` on `{0,1}^{n₁+2n}`. Claim 6.7
(`claim67_matchingFlattened_eval_eq_of_claim65`) gives the pairwise two-edge agreements, and the
matching case of Claim 6.9 (`claim65_matching_globalPolynomial_of_pairwiseSubstitution`) then
gives one global degree-`d` polynomial with the prescribed one-edge substitutions.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Claim 6.9 of TR26-152 applied to a matching. Let `t ≥ d+2` disjoint edges `a i < b i` lie
among the first `2n - 2d` slice coordinates, with `0 ≤ δ ≤ 2^(-(2d+6))` and degree-`d` local
polynomials `p i` whose lifts disagree with `f` on at most `δ·|S_i|` points of `S_i`. Then there
is a degree-`d` polynomial `P` on `{0,1}^{n₁+2n}` such that, for every `i`, substituting
`y_{b i} := 1 - y_{a i}` in `P` and in `R_i` gives the same function on the cube. -/
theorem claim69_matching_globalPolynomial_of_claim65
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
      ∀ i,
        ∀ z : BooleanCube (n₁ + 2 * n),
          GroupPolynomial.eval
              (claim65_edgeSubstitute
                (finSumFinEquiv (Sum.inr (a i)))
                (finSumFinEquiv (Sum.inr (b i)))
                globalPoly)
              (fun x k => x k) z =
            GroupPolynomial.eval
              (claim65_edgeSubstitute
                (finSumFinEquiv (Sum.inr (a i)))
                (finSumFinEquiv (Sum.inr (b i)))
                (flattenGroupPolynomial
                  (mixedBallotPolynomial (by omega)
                    (fun x y => GroupPolynomial.eval
                      (edgeAmbientPolynomial (a i) (b i) (p i))
                      sourceCoordinate (x, y)))))
              (fun x k => x k) z := by
  classical
  let A : Fin t → Fin (n₁ + 2 * n) := fun i =>
    finSumFinEquiv (Sum.inr (a i))
  let B : Fin t → Fin (n₁ + 2 * n) := fun i =>
    finSumFinEquiv (Sum.inr (b i))
  let R : Fin t → GroupPolynomial (Fin (n₁ + 2 * n)) G := fun i =>
    flattenGroupPolynomial
      (mixedBallotPolynomial (by omega)
        (fun x y => GroupPolynomial.eval
          (edgeAmbientPolynomial (a i) (b i) (p i))
          sourceCoordinate (x, y)))
  have hAB : ∀ i, A i ≠ B i := by
    intro i hi
    apply hedge i
    exact Sum.inr.inj
      ((finSumFinEquiv (m := n₁) (n := 2 * n)).injective hi)
  have hABorder : ∀ i, A i < B i := by
    intro i
    simpa [A, B] using horder i
  let tail : Fin (2 * n) → Fin (n₁ + 2 * n) := fun k =>
    finSumFinEquiv (Sum.inr k)
  have htail : Function.Injective tail := by
    intro u v huv
    exact Sum.inr.inj
      ((finSumFinEquiv (m := n₁) (n := 2 * n)).injective huv)
  have hABdisjoint : ∀ i j, i ≠ j →
      Disjoint ({A i, B i} : Finset (Fin (n₁ + 2 * n))) ({A j, B j}) := by
    intro i j hij
    simpa [A, B, tail] using
      (Finset.disjoint_image htail).2 (hdisjoint i j hij)
  have hR : ∀ i, (R i).HasDegreeAtMost d := by
    intro i
    dsimp [R, flattenGroupPolynomial]
    apply hasDegreeAtMost_groupPolynomialMap
    exact claim67_hasDegreeAtMost_mixedBallotPolynomial_of_groupPolynomial
      (by omega)
      (edgeAmbientPolynomial (a i) (b i) (p i))
      (hasDegreeAtMost_edgeAmbientPolynomial (a i) (b i) (p i) (hp i))
  have hcompat : ∀ i j, i ≠ j →
      ∀ z : BooleanCube (n₁ + 2 * n),
        GroupPolynomial.eval
            (claim65_twoEdgeSubstitute (A i) (B i) (A j) (B j) (R i))
            (fun x k => x k) z =
          GroupPolynomial.eval
            (claim65_twoEdgeSubstitute (A j) (B j) (A i) (B i) (R j))
            (fun x k => x k) z := by
    intro i j hij z
    simpa [A, B, R] using
      (claim67_matchingFlattened_eval_eq_of_claim65
        hn hdegree
        (a i) (b i) (a j) (b j)
        (hedge i) (hedge j) (hdisjoint i j hij)
        (haEarly i) (hbEarly i) (haEarly j) (hbEarly j)
        delta hdelta hdelta_nonneg f
        (p i) (p j) (hp i) (hp j) (hbad i) (hbad j) z)
  simpa [A, B, R] using
    (claim65_matching_globalPolynomial_of_pairwiseSubstitution
      hdt A B hAB hABorder hABdisjoint R hR hcompat)

end

end Slice.LowDegreeTest
