import Slice.LowDegreeTest.Lemma62.Claim67MatchingAgreement
import Slice.LowDegreeTest.Lemma62.Claim65GlobalPolynomial
import Slice.LowDegreeTest.Section4.ErrorUnion

/-!
# TR26-152 Claim 6.7, matching case, on the flattened cube

The ballot-basis polynomials on `{0,1}^{n₁} × {0,1}^{2n}` are reindexed along
`Fin n₁ ⊕ Fin (2n) ≃ Fin (n₁ + 2n)`, and the pairwise equality of Claim 6.7 is restated with the
two-edge substitution `claim65_twoEdgeSubstitute` on `{0,1}^{n₁+2n}`, the form of the matching
hypothesis of Claim 6.9.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Flattening commutes with the two substitutions `y_right₂ := 1 - y_left₂` and then
`y_right₁ := 1 - y_left₁` on the slice coordinates. The hypothesis `left₁ ≠ right₂` ensures that
the second substitution reads the original value at `left₁`. -/
theorem flattenBooleanCube_twoEdgeSubstitution
    {n₁ n₂ : ℕ}
    (left₁ right₁ left₂ right₂ : Fin n₂)
    (hleft₁right₂ : left₁ ≠ right₂)
    (x : BooleanCube n₁) (y : BooleanCube n₂) :
    affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse
          (finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr left₁))
          (finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr right₁)))
        (finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr right₁))
        (affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse
            (finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr left₂))
            (finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr right₂)))
          (finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr right₂))
          (flattenBooleanCube x y)) =
      flattenBooleanCube x
        (fun k =>
          if k = right₁ then !y left₁
          else if k = right₂ then !y left₂ else y k) := by
  let A₁ : Fin (n₁ + n₂) :=
    finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr left₁)
  let B₁ : Fin (n₁ + n₂) :=
    finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr right₁)
  let A₂ : Fin (n₁ + n₂) :=
    finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr left₂)
  let B₂ : Fin (n₁ + n₂) :=
    finSumFinEquiv (m := n₁) (n := n₂) (Sum.inr right₂)
  have hA₁B₂ : A₁ ≠ B₂ := by
    intro h
    apply hleft₁right₂
    exact Sum.inr.inj ((finSumFinEquiv (m := n₁) (n := n₂)).injective h)
  have hfull :
      affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse A₁ B₁) B₁
          (affinePairSubstituteCoordinate (fun b k => b k)
            (claim65_edgeCollapse A₂ B₂) B₂
            (flattenBooleanCube x y)) =
        (fun k =>
          if k = B₁ then !(flattenBooleanCube x y A₁)
          else if k = B₂ then !(flattenBooleanCube x y A₂)
          else flattenBooleanCube x y k) := by
    funext k
    by_cases hk₁ : k = B₁
    · subst k
      simp [affinePairSubstituteCoordinate, claim65_edgeCollapse, hA₁B₂]
    · by_cases hk₂ : k = B₂
      · subst k
        simp [affinePairSubstituteCoordinate, claim65_edgeCollapse, hk₁]
      · simp [affinePairSubstituteCoordinate, claim65_edgeCollapse, hk₁, hk₂]
  change
    affinePairSubstituteCoordinate (fun b k => b k)
        (claim65_edgeCollapse A₁ B₁) B₁
        (affinePairSubstituteCoordinate (fun b k => b k)
          (claim65_edgeCollapse A₂ B₂) B₂
          (flattenBooleanCube x y)) = _
  rw [hfull]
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
    simp [B₁, B₂, flattenBooleanCube, hseparate]
  · have hk : k = finSumFinEquiv (Sum.inr j) := by
      rw [← (finSumFinEquiv (m := n₁) (n := n₂)).apply_symm_apply k, h]
    subst k
    simp [A₁, B₁, A₂, B₂, flattenBooleanCube]

/-- Claim 6.7 for two disjoint matching edges in the form used by the matching case of
Claim 6.9: under the local error bounds of `claim67_matchingCanonical_eval_eq_of_claim65`, the
flattened ballot-basis polynomials `R₁` and `R₂` satisfy `R₁|_{both substitutions} =
R₂|_{both substitutions}` at every point of `{0,1}^{n₁+2n}`. -/
theorem claim67_matchingFlattened_eval_eq_of_claim65
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4)
    (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (h₁ : left₁ ≠ right₁) (h₂ : left₂ ≠ right₂)
    (hcross : Disjoint ({left₁, right₁} : Finset (Fin (2 * n)))
      {left₂, right₂})
    (hleft₁Early : left₁.val < 2 * n - 2 * d)
    (hright₁Early : right₁.val < 2 * n - 2 * d)
    (hleft₂Early : left₂.val < 2 * n - 2 * d)
    (hright₂Early : right₂.val < 2 * n - 2 * d)
    (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hbad₁ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p z)).card :
        ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁).card)
    (hbad₂ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) left₂ right₂).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q z)).card :
        ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) left₂ right₂).card)
    (z : BooleanCube (n₁ + 2 * n)) :
    GroupPolynomial.eval
        (claim65_twoEdgeSubstitute
          (finSumFinEquiv (Sum.inr left₁))
          (finSumFinEquiv (Sum.inr right₁))
          (finSumFinEquiv (Sum.inr left₂))
          (finSumFinEquiv (Sum.inr right₂))
          (flattenGroupPolynomial
            (mixedBallotPolynomial (by omega)
              (fun x y => GroupPolynomial.eval
                (edgeAmbientPolynomial left₁ right₁ p)
                sourceCoordinate (x, y)))))
        (fun b k => b k) z =
      GroupPolynomial.eval
        (claim65_twoEdgeSubstitute
          (finSumFinEquiv (Sum.inr left₂))
          (finSumFinEquiv (Sum.inr right₂))
          (finSumFinEquiv (Sum.inr left₁))
          (finSumFinEquiv (Sum.inr right₁))
          (flattenGroupPolynomial
            (mixedBallotPolynomial (by omega)
              (fun x y => GroupPolynomial.eval
                (edgeAmbientPolynomial left₂ right₂ q)
                sourceCoordinate (x, y)))))
        (fun b k => b k) z := by
  classical
  let A₁ : Fin (n₁ + 2 * n) := finSumFinEquiv (Sum.inr left₁)
  let B₁ : Fin (n₁ + 2 * n) := finSumFinEquiv (Sum.inr right₁)
  let A₂ : Fin (n₁ + 2 * n) := finSumFinEquiv (Sum.inr left₂)
  let B₂ : Fin (n₁ + 2 * n) := finSumFinEquiv (Sum.inr right₂)
  let C₁ : GroupPolynomial (SourceVariable n₁ n) G :=
    mixedBallotPolynomial (by omega)
      (fun x y => GroupPolynomial.eval
        (edgeAmbientPolynomial left₁ right₁ p) sourceCoordinate (x, y))
  let C₂ : GroupPolynomial (SourceVariable n₁ n) G :=
    mixedBallotPolynomial (by omega)
      (fun x y => GroupPolynomial.eval
        (edgeAmbientPolynomial left₂ right₂ q) sourceCoordinate (x, y))
  let R₁ : GroupPolynomial (Fin (n₁ + 2 * n)) G :=
    flattenGroupPolynomial C₁
  let R₂ : GroupPolynomial (Fin (n₁ + 2 * n)) G :=
    flattenGroupPolynomial C₂
  have hcross_not : ∀ u ∈
      ({left₁, right₁} : Finset (Fin (2 * n))),
      ∀ v ∈ ({left₂, right₂} : Finset (Fin (2 * n))),
        u ≠ v := by
    intro u hu v hv huv
    subst v
    exact (Finset.disjoint_left.mp hcross) hu hv
  have hleft₁right₂ : left₁ ≠ right₂ :=
    hcross_not left₁ (by simp) right₂ (by simp)
  have hleft₂right₁ : left₂ ≠ right₁ :=
    (hcross_not right₁ (by simp) left₂ (by simp)).symm
  have hright₁right₂ : right₁ ≠ right₂ :=
    hcross_not right₁ (by simp) right₂ (by simp)
  have hA₁B₁ : A₁ ≠ B₁ := by
    intro h
    apply h₁
    exact Sum.inr.inj ((finSumFinEquiv
      (m := n₁) (n := 2 * n)).injective h)
  have hA₂B₂ : A₂ ≠ B₂ := by
    intro h
    apply h₂
    exact Sum.inr.inj ((finSumFinEquiv
      (m := n₁) (n := 2 * n)).injective h)
  have evalTwoEdge
      (A B C D : Fin (n₁ + 2 * n))
      (hAB : A ≠ B) (hCD : C ≠ D)
      (R : GroupPolynomial (Fin (n₁ + 2 * n)) G)
      (w : BooleanCube (n₁ + 2 * n)) :
      GroupPolynomial.eval (claim65_twoEdgeSubstitute A B C D R)
          (fun b k => b k) w =
        GroupPolynomial.eval R (fun b k => b k)
          (affinePairSubstituteCoordinate (fun b k => b k)
            (claim65_edgeCollapse A B) B
            (affinePairSubstituteCoordinate (fun b k => b k)
              (claim65_edgeCollapse C D) D w)) := by
    rw [claim65_twoEdgeSubstitute, eval_affinePairSubstitutePolynomial]
    · rw [claim65_edgeSubstitute, eval_affinePairSubstitutePolynomial]
      · rfl
      · exact hAB.symm
      · simp [claim65_edgeCollapse, hAB]
    · exact hCD.symm
    · simp [claim65_edgeCollapse, hCD]
  let xy := unflattenBooleanCube z
  have hflat : flattenBooleanCube xy.1 xy.2 = z := by
    exact flatten_unflattenBooleanCube z
  have htailCommute :
      (fun k =>
        if k = right₂ then !xy.2 left₂
        else if k = right₁ then !xy.2 left₁ else xy.2 k) =
      (fun k =>
        if k = right₁ then !xy.2 left₁
        else if k = right₂ then !xy.2 left₂ else xy.2 k) := by
    funext k
    by_cases hk₁ : k = right₁
    · subst k
      simp [hright₁right₂]
    · by_cases hk₂ : k = right₂
      · subst k
        simp [hk₁]
      · simp [hk₁, hk₂]
  change GroupPolynomial.eval
      (claim65_twoEdgeSubstitute A₁ B₁ A₂ B₂ R₁)
        (fun b k => b k) z =
    GroupPolynomial.eval
      (claim65_twoEdgeSubstitute A₂ B₂ A₁ B₁ R₂)
        (fun b k => b k) z
  rw [evalTwoEdge A₁ B₁ A₂ B₂ hA₁B₁ hA₂B₂ R₁ z,
    evalTwoEdge A₂ B₂ A₁ B₁ hA₂B₂ hA₁B₁ R₂ z]
  rw [← hflat]
  rw [flattenBooleanCube_twoEdgeSubstitution
    left₁ right₁ left₂ right₂ hleft₁right₂]
  rw [flattenBooleanCube_twoEdgeSubstitution
    left₂ right₂ left₁ right₁ hleft₂right₁]
  rw [htailCommute]
  rw [eval_flattenGroupPolynomial, eval_flattenGroupPolynomial]
  exact claim67_matchingCanonical_eval_eq_of_claim65
    hn hN left₁ right₁ left₂ right₂ h₁ h₂ hcross
    hleft₁Early hright₁Early hleft₂Early hright₂Early
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂ xy

end

end Slice.LowDegreeTest
