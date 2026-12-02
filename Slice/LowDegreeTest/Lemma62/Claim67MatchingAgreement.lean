import Slice.LowDegreeTest.Lemma62.Claim67Matching
import Slice.LowDegreeTest.Lemma62.Claim65FamilyMatchingAgreement

/-!
# TR26-152 Claim 6.7 from Claim 6.5, matching case

For two disjoint matching edges with close local polynomials `p` and `q`, Claim 6.5 gives
agreement of their lifts on each of the four parts of the overlap `S₁ ∩ S₂`. This file combines
the four parts into agreement on the whole overlap
(`claim67_matchingAmbient_eval_eq_on_overlap_of_claim65`) and then applies
`claim67_matchingCanonical_eval_eq_of_eq_on_overlap` to obtain the two-edge substitution
equality of Claim 6.7 on the whole cube (`claim67_matchingCanonical_eval_eq_of_claim65`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Claim 6.5 for two disjoint matching edges: if the lifts of the degree-`d` local polynomials
`p` and `q` each disagree with `f` on at most a `δ ≤ 2^(-(2d+6))` fraction of their sets `S₁`,
`S₂`, then their ambient polynomials `edgeAmbientPolynomial` agree at every point of
`S₁ ∩ S₂`. -/
theorem claim67_matchingAmbient_eval_eq_on_overlap_of_claim65
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4)
    (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (h₁ : left₁ ≠ right₁) (h₂ : left₂ ≠ right₂)
    (hcross : Disjoint ({left₁, right₁} : Finset (Fin (2 * n)))
      {left₂, right₂})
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
    (s : BooleanCube n₁ × Slice (2 * n) n)
    (hs₁ : left₁ ∈ s.2.1 ↔ ¬ right₁ ∈ s.2.1)
    (hs₂ : left₂ ∈ s.2.1 ↔ ¬ right₂ ∈ s.2.1) :
    GroupPolynomial.eval
        (edgeAmbientPolynomial left₁ right₁ p) sourceCoordinate s =
      GroupPolynomial.eval
        (edgeAmbientPolynomial left₂ right₂ q) sourceCoordinate s := by
  classical
  have hagree00 := claim65_matchingPair_agreement
    hn hN left₁ right₁ left₂ right₂ h₁ h₂ hcross
    (0 : Fin 2) (0 : Fin 2)
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂
  have hagree01 := claim65_matchingPair_agreement
    hn hN left₁ right₁ left₂ right₂ h₁ h₂ hcross
    (0 : Fin 2) (1 : Fin 2)
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂
  have hagree10 := claim65_matchingPair_agreement
    hn hN left₁ right₁ left₂ right₂ h₁ h₂ hcross
    (1 : Fin 2) (0 : Fin 2)
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂
  have hagree11 := claim65_matchingPair_agreement
    hn hN left₁ right₁ left₂ right₂ h₁ h₂ hcross
    (1 : Fin 2) (1 : Fin 2)
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂
  have hlift :
      claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p s =
        claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q s := by
    by_cases hl₁ : left₁ ∈ s.2.1
    · have hr₁not : right₁ ∉ s.2.1 := hs₁.mp hl₁
      by_cases hl₂ : left₂ ∈ s.2.1
      · have hr₂not : right₂ ∉ s.2.1 := hs₂.mp hl₂
        have hsFiber :
            s ∈ claim65_matchingPairOverlapFiber
              (n₁ := n₁) left₁ right₁ left₂ right₂
              (0 : Fin 2) (0 : Fin 2) := by
          rw [claim65_matchingPairOverlapFiber, ite_eq_left rfl,
            ite_eq_left rfl]
          simp only [Finset.product_eq_sprod, Finset.mem_product,
            Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · simpa only [Finset.insert_subset_iff,
              Finset.singleton_subset_iff] using And.intro hl₁ hl₂
          · rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_right]
            intro k hk hks
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hr₁not hks
            · exact hr₂not hks
        by_contra hne
        exact ((Finset.filter_eq_empty_iff.mp hagree00) hsFiber) hne
      · have hr₂ : right₂ ∈ s.2.1 := by
          by_contra hr₂not
          exact hl₂ (hs₂.mpr hr₂not)
        have hsFiber :
            s ∈ claim65_matchingPairOverlapFiber
              (n₁ := n₁) left₁ right₁ left₂ right₂
              (0 : Fin 2) (1 : Fin 2) := by
          rw [claim65_matchingPairOverlapFiber, ite_eq_left rfl,
            ite_eq_right (by decide)]
          simp only [Finset.product_eq_sprod, Finset.mem_product,
            Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · simpa only [Finset.insert_subset_iff,
              Finset.singleton_subset_iff] using And.intro hl₁ hr₂
          · rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_right]
            intro k hk hks
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hr₁not hks
            · exact hl₂ hks
        by_contra hne
        exact ((Finset.filter_eq_empty_iff.mp hagree01) hsFiber) hne
    · have hr₁ : right₁ ∈ s.2.1 := by
        by_contra hr₁not
        exact hl₁ (hs₁.mpr hr₁not)
      by_cases hl₂ : left₂ ∈ s.2.1
      · have hr₂not : right₂ ∉ s.2.1 := hs₂.mp hl₂
        have hsFiber :
            s ∈ claim65_matchingPairOverlapFiber
              (n₁ := n₁) left₁ right₁ left₂ right₂
              (1 : Fin 2) (0 : Fin 2) := by
          rw [claim65_matchingPairOverlapFiber, ite_eq_right (by decide),
            ite_eq_left rfl]
          simp only [Finset.product_eq_sprod, Finset.mem_product,
            Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · simpa only [Finset.insert_subset_iff,
              Finset.singleton_subset_iff] using And.intro hr₁ hl₂
          · rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_right]
            intro k hk hks
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hl₁ hks
            · exact hr₂not hks
        by_contra hne
        exact ((Finset.filter_eq_empty_iff.mp hagree10) hsFiber) hne
      · have hr₂ : right₂ ∈ s.2.1 := by
          by_contra hr₂not
          exact hl₂ (hs₂.mpr hr₂not)
        have hsFiber :
            s ∈ claim65_matchingPairOverlapFiber
              (n₁ := n₁) left₁ right₁ left₂ right₂
              (1 : Fin 2) (1 : Fin 2) := by
          rw [claim65_matchingPairOverlapFiber, ite_eq_right (by decide),
            ite_eq_right (by decide)]
          simp only [Finset.product_eq_sprod, Finset.mem_product,
            Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · simpa only [Finset.insert_subset_iff,
              Finset.singleton_subset_iff] using And.intro hr₁ hr₂
          · rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_right]
            intro k hk hks
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hl₁ hks
            · exact hl₂ hks
        by_contra hne
        exact ((Finset.filter_eq_empty_iff.mp hagree11) hsFiber) hne
  calc
    GroupPolynomial.eval
        (edgeAmbientPolynomial left₁ right₁ p) sourceCoordinate s =
        claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p s :=
      eval_edgeAmbientPolynomial_eq_edgePolynomialLift_of_mismatch
        left₁ right₁ h₁ (by omega) p s hs₁
    _ = claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q s := hlift
    _ = GroupPolynomial.eval
        (edgeAmbientPolynomial left₂ right₂ q) sourceCoordinate s :=
      (eval_edgeAmbientPolynomial_eq_edgePolynomialLift_of_mismatch
        left₂ right₂ h₂ (by omega) q s hs₂).symm

/-- Claim 6.7 for two disjoint matching edges among the first `2n - 2d` coordinates, from the
local error bounds: under the hypotheses of
`claim67_matchingAmbient_eval_eq_on_overlap_of_claim65`, the ballot-basis representations of the
two lifted local polynomials agree at every point of `{0,1}^{n₁} × {0,1}^{2n}` after substituting
`y_right₁ := 1 - y_left₁` and `y_right₂ := 1 - y_left₂`. -/
theorem claim67_matchingCanonical_eval_eq_of_claim65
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
    (z : BooleanCube n₁ × BooleanCube (2 * n)) :
    GroupPolynomial.eval
        (mixedBallotPolynomial (by omega)
          (fun x y => GroupPolynomial.eval
            (edgeAmbientPolynomial left₁ right₁ p) sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2)
        (z.1, fun k =>
          if k = right₁ then !z.2 left₁
          else if k = right₂ then !z.2 left₂ else z.2 k) =
      GroupPolynomial.eval
        (mixedBallotPolynomial (by omega)
          (fun x y => GroupPolynomial.eval
            (edgeAmbientPolynomial left₂ right₂ q) sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2)
        (z.1, fun k =>
          if k = right₁ then !z.2 left₁
          else if k = right₂ then !z.2 left₂ else z.2 k) := by
  apply claim67_matchingCanonical_eval_eq_of_eq_on_overlap
    hn hN left₁ right₁ left₂ right₂ h₁ h₂ hcross
    hleft₁Early hright₁Early hleft₂Early hright₂Early
    (edgeAmbientPolynomial left₁ right₁ p)
    (edgeAmbientPolynomial left₂ right₂ q)
    (hasDegreeAtMost_edgeAmbientPolynomial left₁ right₁ p hp)
    (hasDegreeAtMost_edgeAmbientPolynomial left₂ right₂ q hq)
  intro s hs₁ hs₂
  exact claim67_matchingAmbient_eval_eq_on_overlap_of_claim65
    hn hN left₁ right₁ left₂ right₂ h₁ h₂ hcross
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂
    s hs₁ hs₂

end

end Slice.LowDegreeTest
