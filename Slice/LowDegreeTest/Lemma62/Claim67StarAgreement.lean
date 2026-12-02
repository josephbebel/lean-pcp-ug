import Slice.LowDegreeTest.Lemma62.Claim67Star
import Slice.LowDegreeTest.Lemma62.Claim65FamilyAgreement

/-!
# TR26-152 Claim 6.7 from Claim 6.5, star case

For two star edges with close local polynomials `p` and `q`, Claim 6.5 gives agreement of their
lifts on the overlap `S₁ ∩ S₂` (`claim67_starAmbient_eval_eq_on_overlap_of_claim65`). With
`claim67_starCanonical_eval_eq_of_eq_on_overlap` this gives the star substitution equality of
Claim 6.7 on the whole cube (`claim67_starCanonical_eval_eq_of_claim65`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Claim 6.5 for two star edges `(center, leaf₁)`, `(center, leaf₂)`: if the lifts of the
degree-`d` local polynomials `p` and `q` each disagree with `f` on at most a `δ ≤ 2^(-(2d+6))`
fraction of their sets `S₁`, `S₂`, then their ambient polynomials `edgeAmbientPolynomial` agree
at every point of `S₁ ∩ S₂`. -/
theorem claim67_starAmbient_eval_eq_on_overlap_of_claim65
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 3)
    (center leaf₁ leaf₂ : Fin (2 * n))
    (hc₁ : center ≠ leaf₁) (hc₂ : center ≠ leaf₂)
    (h₁₂ : leaf₁ ≠ leaf₂)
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
    (s : BooleanCube n₁ × Slice (2 * n) n)
    (hs₁ : center ∈ s.2.1 ↔ ¬ leaf₁ ∈ s.2.1)
    (hs₂ : center ∈ s.2.1 ↔ ¬ leaf₂ ∈ s.2.1) :
    GroupPolynomial.eval
        (edgeAmbientPolynomial center leaf₁ p) sourceCoordinate s =
      GroupPolynomial.eval
        (edgeAmbientPolynomial center leaf₂ q) sourceCoordinate s := by
  classical
  have hagree0 := claim65_starPair_agreement
    hn hN center leaf₁ leaf₂ hc₁ hc₂ h₁₂ (0 : Fin 2)
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂
  have hagree1 := claim65_starPair_agreement
    hn hN center leaf₁ leaf₂ hc₁ hc₂ h₁₂ (1 : Fin 2)
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂
  refine ?_
  ·
    have hlift :
        claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p s =
          claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q s := by
      by_cases hc : center ∈ s.2.1
      · have hl₁not : leaf₁ ∉ s.2.1 := hs₁.mp hc
        have hl₂not : leaf₂ ∉ s.2.1 := hs₂.mp hc
        have hsFiber :
            s ∈ claim65_starPairOverlapFiber
              (n₁ := n₁) center leaf₁ leaf₂ (1 : Fin 2) := by
          simp [claim65_starPairOverlapFiber, Finset.product_eq_sprod,
            hc, hl₁not, hl₂not]
        by_contra hne
        exact ((Finset.filter_eq_empty_iff.mp hagree1) hsFiber) hne
      · have hl₁ : leaf₁ ∈ s.2.1 := by
          by_contra hl₁not
          exact hc (hs₁.mpr hl₁not)
        have hl₂ : leaf₂ ∈ s.2.1 := by
          by_contra hl₂not
          exact hc (hs₂.mpr hl₂not)
        have hsFiber :
            s ∈ claim65_starPairOverlapFiber
              (n₁ := n₁) center leaf₁ leaf₂ (0 : Fin 2) := by
          rw [claim65_starPairOverlapFiber, ite_eq_left rfl]
          simp only [Finset.product_eq_sprod, Finset.mem_product,
            Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · simpa only [Finset.insert_subset_iff,
              Finset.singleton_subset_iff] using And.intro hl₁ hl₂
          · rw [← Finset.disjoint_iff_inter_eq_empty,
              Finset.disjoint_right]
            intro k hkcenter hks
            have hk : k = center := by simpa using hkcenter
            exact hc (hk ▸ hks)
        by_contra hne
        exact ((Finset.filter_eq_empty_iff.mp hagree0) hsFiber) hne
    calc
      GroupPolynomial.eval
          (edgeAmbientPolynomial center leaf₁ p) sourceCoordinate s =
          claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p s :=
        eval_edgeAmbientPolynomial_eq_edgePolynomialLift_of_mismatch
          center leaf₁ hc₁ (by omega) p s hs₁
      _ = claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q s :=
        hlift
      _ = GroupPolynomial.eval
          (edgeAmbientPolynomial center leaf₂ q) sourceCoordinate s :=
        (eval_edgeAmbientPolynomial_eq_edgePolynomialLift_of_mismatch
          center leaf₂ hc₂ (by omega) q s hs₂).symm

/-- Claim 6.7 for two star edges among the first `2n - 2d` coordinates, from the local error
bounds: under the hypotheses of `claim67_starAmbient_eval_eq_on_overlap_of_claim65`, the
ballot-basis representations of the two lifted local polynomials agree at every point of
`{0,1}^{n₁} × {0,1}^{2n}` after substituting `y_leaf := 1 - y_center` for both leaves. -/
theorem claim67_starCanonical_eval_eq_of_claim65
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
    (z : BooleanCube n₁ × BooleanCube (2 * n)) :
    GroupPolynomial.eval
        (mixedBallotPolynomial (by omega)
          (fun x y => GroupPolynomial.eval
            (edgeAmbientPolynomial center leaf₁ p) sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2)
        (z.1, fun k => if k ∈ ({leaf₁, leaf₂} : Finset _) then
          !z.2 center else z.2 k) =
      GroupPolynomial.eval
        (mixedBallotPolynomial (by omega)
          (fun x y => GroupPolynomial.eval
            (edgeAmbientPolynomial center leaf₂ q) sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2)
        (z.1, fun k => if k ∈ ({leaf₁, leaf₂} : Finset _) then
          !z.2 center else z.2 k) := by
  apply claim67_starCanonical_eval_eq_of_eq_on_overlap
    hn hN center leaf₁ leaf₂ hc₁ hc₂ h₁₂
    hcenterEarly hleaf₁Early hleaf₂Early
    (edgeAmbientPolynomial center leaf₁ p)
    (edgeAmbientPolynomial center leaf₂ q)
    (hasDegreeAtMost_edgeAmbientPolynomial center leaf₁ p hp)
    (hasDegreeAtMost_edgeAmbientPolynomial center leaf₂ q hq)
  intro s hs₁ hs₂
  exact claim67_starAmbient_eval_eq_on_overlap_of_claim65
    hn hN center leaf₁ leaf₂ hc₁ hc₂ h₁₂
    delta hdelta hdelta_nonneg f p q hp hq hbad₁ hbad₂
    s hs₁ hs₂

end

end Slice.LowDegreeTest
