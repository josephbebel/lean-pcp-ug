import Slice.LowDegreeTest.Lemma62.Claim67StarAgreement
import Slice.LowDegreeTest.GridTester

/-!
# TR26-152 Claim 6.7, star case, on the flattened cube

The ballot-basis polynomials on `{0,1}^{n₁} × {0,1}^{2n}` are reindexed along
`Fin n₁ ⊕ Fin (2n) ≃ Fin (n₁ + 2n)`. The substitution `y_leaf := 1 - y_center` for two leaves then
becomes evaluation at `assStarRestrictionPoint`, the form of the star hypothesis of Claim 6.9.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Flattening commutes with setting both leaves to the complement of the center:
`assStarRestrictionPoint` applied to a flattened point is the flattening of the substituted
point. -/
theorem flattenBooleanCube_starRestrictionPoint
    {n₁ n₂ : ℕ}
    (center leaf₁ leaf₂ : Fin n₂)
    (x : BooleanCube n₁) (y : BooleanCube n₂) :
    assStarRestrictionPoint
        (finSumFinEquiv (Sum.inr center))
        ({finSumFinEquiv (Sum.inr leaf₁),
          finSumFinEquiv (Sum.inr leaf₂)} :
          Finset (Fin (n₁ + n₂)))
        (flattenBooleanCube x y) =
      flattenBooleanCube x
        (fun k => if k ∈ ({leaf₁, leaf₂} : Finset (Fin n₂)) then
          !y center else y k) := by
  have hseparate : ∀ (i : Fin n₁) (j : Fin n₂),
      Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j := by
    intro i j hij
    have hval := congrArg Fin.val hij
    simp at hval
    omega
  funext k
  rcases h : (finSumFinEquiv (m := n₁) (n := n₂)).symm k with i | j
  · have hk : k = finSumFinEquiv (Sum.inl i) := by
      rw [← (finSumFinEquiv (m := n₁) (n := n₂)).apply_symm_apply k, h]
    subst k
    simp [assStarRestrictionPoint, flattenBooleanCube, hseparate]
  · have hk : k = finSumFinEquiv (Sum.inr j) := by
      rw [← (finSumFinEquiv (m := n₁) (n := n₂)).apply_symm_apply k, h]
    subst k
    simp [assStarRestrictionPoint, flattenBooleanCube]

/-- Claim 6.7 for two star edges in the form used by the star case of Claim 6.9: under the local
error bounds of `claim67_starCanonical_eval_eq_of_claim65`, the two flattened ballot-basis
polynomials agree at `assStarRestrictionPoint center {leaf₁, leaf₂} z` for every
`z ∈ {0,1}^{n₁+2n}`. -/
theorem claim67_starFlattened_eval_eq_of_claim65
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 3)
    (center leaf₁ leaf₂ : Fin (2 * n))
    (hc₁ : center ≠ leaf₁) (hc₂ : center ≠ leaf₂)
    (h₁₂ : leaf₁ ≠ leaf₂)
    (hcenterEarly : center.val < 2 * n - 2 * d)
    (hleaf₁Early : leaf₁.val < 2 * n - 2 * d)
    (hleaf₂Early : leaf₂.val < 2 * n - 2 * d)
    (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hbad₁ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) center leaf₁).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p z)).card :
        ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) center leaf₁).card)
    (hbad₂ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) center leaf₂).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q z)).card :
        ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) center leaf₂).card)
    (z : BooleanCube (n₁ + 2 * n)) :
    GroupPolynomial.eval
        (flattenGroupPolynomial
          (mixedBallotPolynomial (by omega)
            (fun x y => GroupPolynomial.eval
              (edgeAmbientPolynomial center leaf₁ p)
              sourceCoordinate (x, y))))
        (fun x k => x k)
        (assStarRestrictionPoint
          (finSumFinEquiv (Sum.inr center))
          ({finSumFinEquiv (Sum.inr leaf₁),
            finSumFinEquiv (Sum.inr leaf₂)} :
            Finset (Fin (n₁ + 2 * n))) z) =
      GroupPolynomial.eval
        (flattenGroupPolynomial
          (mixedBallotPolynomial (by omega)
            (fun x y => GroupPolynomial.eval
              (edgeAmbientPolynomial center leaf₂ q)
              sourceCoordinate (x, y))))
        (fun x k => x k)
        (assStarRestrictionPoint
          (finSumFinEquiv (Sum.inr center))
          ({finSumFinEquiv (Sum.inr leaf₁),
            finSumFinEquiv (Sum.inr leaf₂)} :
            Finset (Fin (n₁ + 2 * n))) z) := by
  let C₁ : GroupPolynomial (SourceVariable n₁ n) G :=
    mixedBallotPolynomial (by omega)
      (fun x y => GroupPolynomial.eval
        (edgeAmbientPolynomial center leaf₁ p) sourceCoordinate (x, y))
  let C₂ : GroupPolynomial (SourceVariable n₁ n) G :=
    mixedBallotPolynomial (by omega)
      (fun x y => GroupPolynomial.eval
        (edgeAmbientPolynomial center leaf₂ q) sourceCoordinate (x, y))
  let R₁ : GroupPolynomial (Fin (n₁ + 2 * n)) G :=
    flattenGroupPolynomial C₁
  let R₂ : GroupPolynomial (Fin (n₁ + 2 * n)) G :=
    flattenGroupPolynomial C₂
  let xy := unflattenBooleanCube z
  have hflat : flattenBooleanCube xy.1 xy.2 = z := by
    exact flatten_unflattenBooleanCube z
  change GroupPolynomial.eval R₁ (fun x k => x k)
      (assStarRestrictionPoint
        (finSumFinEquiv (Sum.inr center))
        ({finSumFinEquiv (Sum.inr leaf₁),
          finSumFinEquiv (Sum.inr leaf₂)} :
          Finset (Fin (n₁ + 2 * n))) z) =
    GroupPolynomial.eval R₂ (fun x k => x k)
      (assStarRestrictionPoint
        (finSumFinEquiv (Sum.inr center))
        ({finSumFinEquiv (Sum.inr leaf₁),
          finSumFinEquiv (Sum.inr leaf₂)} :
          Finset (Fin (n₁ + 2 * n))) z)
  rw [← hflat]
  rw [flattenBooleanCube_starRestrictionPoint]
  rw [eval_flattenGroupPolynomial, eval_flattenGroupPolynomial]
  exact claim67_starCanonical_eval_eq_of_claim65
    hn hN center leaf₁ leaf₂ hc₁ hc₂ h₁₂
    hcenterEarly hleaf₁Early hleaf₂Early
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂ xy

end

end Slice.LowDegreeTest
