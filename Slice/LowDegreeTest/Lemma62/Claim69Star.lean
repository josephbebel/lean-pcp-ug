import Slice.LowDegreeTest.Lemma62.Claim67StarFlatten

/-!
# Claim 6.9 for a star family

The star case of Claim 6.9 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree
Testing Over Boolean Slices* (ECCC TR26-152). For each leaf of the star, the edge polynomial
from Claim 6.5 is turned into the canonical mixed cube–slice polynomial and flattened to the
Boolean cube. Claim 6.7 gives agreement of every pair of these restrictions, and Claim 6.9 then
produces one global degree-`d` polynomial whose restriction along each star edge is the
prescribed one.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Star case of Claim 6.9 applied to the local polynomials of Claim 6.5. Let the star have
center `center` and at least `d + 2` leaves, all later than the center, with the center and every
leaf of index below `2 * n - 2 * d`, and let `0 ≤ delta ≤ (1 / 2) ^ (2 * d + 6)`. If each
degree-`d` edge polynomial `p i` disagrees with `f` on at most a `delta` fraction of the mismatch
fiber of the edge `{center, i}`, then there is a degree-`d` polynomial on the `n₁ + 2 * n` cube
coordinates that agrees, at every point restricted by `assStarRestrictionPoint` (leaf set to the
negation of the center), with the flattened mixed polynomial built from `p i`. -/
theorem claim69_star_globalPolynomial_of_claim65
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
      ∀ i,
        ∀ z : BooleanCube (n₁ + 2 * n),
          GroupPolynomial.eval globalPoly (fun x k => x k)
              (assStarRestrictionPoint
                (finSumFinEquiv (Sum.inr center))
                {finSumFinEquiv (Sum.inr i.1)} z) =
            GroupPolynomial.eval
              (flattenGroupPolynomial
                (mixedBallotPolynomial (by omega)
                  (fun x y => GroupPolynomial.eval
                    (edgeAmbientPolynomial center i.1 (p i))
                    sourceCoordinate (x, y))))
              (fun x k => x k)
              (assStarRestrictionPoint
                (finSumFinEquiv (Sum.inr center))
                {finSumFinEquiv (Sum.inr i.1)} z) := by
  classical
  let tail : Fin (2 * n) → Fin (n₁ + 2 * n) := fun k =>
    finSumFinEquiv (Sum.inr k)
  have htail : Function.Injective tail := by
    intro u v huv
    exact Sum.inr.inj
      ((finSumFinEquiv (m := n₁) (n := 2 * n)).injective huv)
  let tailEmb : Fin (2 * n) ↪ Fin (n₁ + 2 * n) :=
    ⟨tail, htail⟩
  let fullLeaves : Finset (Fin (n₁ + 2 * n)) := leaves.map tailEmb
  let centerFull : Fin (n₁ + 2 * n) := tail center
  let mapLeaf : {leaf // leaf ∈ leaves} →
      {leaf // leaf ∈ fullLeaves} := fun i =>
    ⟨tail i.1, by simp [fullLeaves, tailEmb]⟩
  have hmapLeafInjective : Function.Injective mapLeaf := by
    intro i j hij
    apply Subtype.ext
    apply htail
    exact congrArg Subtype.val hij
  have hmapLeafSurjective : Function.Surjective mapLeaf := by
    intro I
    have hI : I.1 ∈ leaves.map tailEmb := by
      have h := I.2
      change I.1 ∈ leaves.map tailEmb at h
      exact h
    rcases Finset.mem_map.mp hI with ⟨leaf, hleaf, hleafValue⟩
    refine ⟨⟨leaf, hleaf⟩, ?_⟩
    apply Subtype.ext
    simpa [mapLeaf, tailEmb, tail] using hleafValue
  let leafEquiv : {leaf // leaf ∈ leaves} ≃
      {leaf // leaf ∈ fullLeaves} :=
    Equiv.ofBijective mapLeaf ⟨hmapLeafInjective, hmapLeafSurjective⟩
  let R : {leaf // leaf ∈ fullLeaves} →
      GroupPolynomial (Fin (n₁ + 2 * n)) G := fun I =>
    flattenGroupPolynomial
      (mixedBallotPolynomial (by omega)
        (fun x y => GroupPolynomial.eval
          (edgeAmbientPolynomial center (leafEquiv.symm I).1
            (p (leafEquiv.symm I)))
          sourceCoordinate (x, y)))
  have hcenterFull : centerFull ∉ fullLeaves := by
    intro hmem
    have hmem' : tail center ∈ leaves.map tailEmb := by
      simpa [centerFull, fullLeaves] using hmem
    rcases Finset.mem_map.mp hmem' with ⟨leaf, hleaf, heq⟩
    apply hcenter
    have : center = leaf := htail (by simpa [tailEmb, tail] using heq.symm)
    simpa [this] using hleaf
  have horderFull : ∀ leaf ∈ fullLeaves, centerFull < leaf := by
    intro leaf hleaf
    have hleaf' : leaf ∈ leaves.map tailEmb := by
      simpa [fullLeaves] using hleaf
    rcases Finset.mem_map.mp hleaf' with ⟨original, horiginal, heq⟩
    subst leaf
    simpa [centerFull, tail, tailEmb] using horder original horiginal
  have hcard : fullLeaves.card = leaves.card := by
    change (leaves.map tailEmb).card = leaves.card
    exact Finset.card_map tailEmb
  have hdtFull : d + 2 ≤ fullLeaves.card := by
    simpa [hcard] using hdt
  have hR : ∀ I, (R I).HasDegreeAtMost d := by
    intro I
    dsimp [R, flattenGroupPolynomial]
    apply hasDegreeAtMost_groupPolynomialMap
    exact claim67_hasDegreeAtMost_mixedBallotPolynomial_of_groupPolynomial
      (by omega)
      (edgeAmbientPolynomial center (leafEquiv.symm I).1
        (p (leafEquiv.symm I)))
      (hasDegreeAtMost_edgeAmbientPolynomial center (leafEquiv.symm I).1
        (p (leafEquiv.symm I)) (hp (leafEquiv.symm I)))
  have hcompat : ∀ I J, I ≠ J →
      ∀ z : BooleanCube (n₁ + 2 * n),
        GroupPolynomial.eval (R I) (fun x k => x k)
            (assStarRestrictionPoint centerFull {I.1, J.1} z) =
          GroupPolynomial.eval (R J) (fun x k => x k)
            (assStarRestrictionPoint centerFull {I.1, J.1} z) := by
    intro I J hIJ z
    let i := leafEquiv.symm I
    let j := leafEquiv.symm J
    have hij : i ≠ j := by
      intro heq
      apply hIJ
      exact leafEquiv.symm.injective (by simpa [i, j] using heq)
    have hci : center ≠ i.1 := by
      intro h
      apply hcenter
      rw [h]
      exact i.2
    have hcj : center ≠ j.1 := by
      intro h
      apply hcenter
      rw [h]
      exact j.2
    have hijValue : i.1 ≠ j.1 := by
      intro h
      apply hij
      exact Subtype.ext h
    have hpair := claim67_starFlattened_eval_eq_of_claim65
      hn hdegree center i.1 j.1 hci hcj hijValue
      hcenterEarly (hleafEarly i.1 i.2) (hleafEarly j.1 j.2)
      delta hdelta hdelta_nonneg f (p i) (p j) (hp i) (hp j)
      (hbad i) (hbad j) z
    have hI : leafEquiv i = I := leafEquiv.apply_symm_apply I
    have hJ : leafEquiv j = J := leafEquiv.apply_symm_apply J
    have hIval := congrArg Subtype.val hI
    have hJval := congrArg Subtype.val hJ
    change tail i.1 = I.1 at hIval
    change tail j.1 = J.1 at hJval
    simpa [R, centerFull, i, j, tail, hIval, hJval] using hpair
  obtain ⟨globalPoly, hglobalDegree, hglobal⟩ :=
    assStar_globalPolynomial_of_pairwiseSubstitution
      centerFull fullLeaves hcenterFull horderFull hdtFull R hR hcompat
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i z
  have h := hglobal (leafEquiv i) z
  simpa [R, centerFull, leafEquiv, mapLeaf, tail, tailEmb] using h

end

end Slice.LowDegreeTest
