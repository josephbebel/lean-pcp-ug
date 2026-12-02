import Slice.LowDegreeTest.Lemma62.Claim66Star

/-!
# Lemma 6.2 for a star family

The star case of Lemma 6.2 (global function) of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard,
*Low-Degree Testing Over Boolean Slices* (ECCC TR26-152). Claim 6.6 gives a global polynomial
agreeing with each lifted local polynomial on the mismatch fiber of its edge. Completing an
arbitrary center–leaf input gives a point of that fiber, where the lift evaluates to the
original local polynomial; this is the restriction identity of Lemma 6.2.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Star case of Lemma 6.2, in the local edge coordinates. For a star with center `center`
and at least `d + 2` leaves, all later than the center, with the center and every leaf of index
below `2 * n - 2 * d`, and `0 ≤ delta ≤ (1 / 2) ^ (2 * d + 6)`: if each degree-`d` edge
polynomial `p i` disagrees with `f` on at most a `delta` fraction of the mismatch fiber of the
edge `{center, i}`, then some
degree-`d` polynomial on `n₁ + 2 * n` cube coordinates, evaluated at the completion of any local
input `(x, edgeBit, y)` of that edge, equals `p i` at that input. -/
theorem lemma62_star_globalPolynomial_of_localPolynomials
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
      ∀ i (x : BooleanCube n₁) (edgeBit : Bool)
          (y : EdgeSlice (2 * n) (n - 1) center i.1),
        GroupPolynomial.eval globalPoly (fun z k => z k)
            (flattenBooleanCube x
              (fun k => sourceCoordinate
                (x, edgeCompletion center i.1
                  (by
                    intro h
                    apply hcenter
                    rw [h]
                    exact i.2)
                  edgeBit y)
                (Sum.inr k))) =
          GroupPolynomial.eval (p i) (edgeCoordinate center i.1)
            (x, (edgeBit, y)) := by
  classical
  obtain ⟨globalPoly, hglobalDegree, hglobal⟩ :=
    claim66_star_globalPolynomial_of_claim65
      hn hdegree center leaves hcenter horder hdt
      hcenterEarly hleafEarly delta hdelta hdelta_nonneg f p hp hbad
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i x edgeBit y
  have hedge : center ≠ i.1 := by
    intro h
    apply hcenter
    rw [h]
    exact i.2
  let S : Slice (2 * n) n :=
    ⟨(edgeCompletion center i.1 hedge edgeBit y).1, by
      calc
        _ = (n - 1) + 1 :=
          (edgeCompletion center i.1 hedge edgeBit y).2
        _ = n := by omega⟩
  have hcomplement : center ∈ S.1 ↔ ¬ i.1 ∈ S.1 := by
    simpa [S] using
      (edgeCompletion_mem_mismatch center i.1 hedge edgeBit y)
  have hS :
      (x, S) ∈ claim65_edgeMismatchFiber (n₁ := n₁) center i.1 := by
    rw [claim65_edgeMismatchFiber, Finset.product_eq_sprod]
    simp only [Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and]
    tauto
  have htail :
      (fun k => sourceCoordinate
        (x, edgeCompletion center i.1 hedge edgeBit y) (Sum.inr k)) =
        (fun k => sourceCoordinate (x, S) (Sum.inr k)) := by
    funext k
    rfl
  calc
    GroupPolynomial.eval globalPoly (fun z k => z k)
        (flattenBooleanCube x
          (fun k => sourceCoordinate
            (x, edgeCompletion center i.1 hedge edgeBit y)
            (Sum.inr k))) =
        GroupPolynomial.eval globalPoly (fun z k => z k)
          (flattenBooleanCube x
            (fun k => sourceCoordinate (x, S) (Sum.inr k))) := by
      rw [htail]
    _ = claim65_edgePolynomialLift center i.1 hedge
          (by omega) (p i) (x, S) := by
      exact hglobal i (x, S) hS
    _ = GroupPolynomial.eval (p i) (edgeCoordinate center i.1)
          (x, (edgeBit, y)) := by
      simpa [S] using
        (claim65_edgePolynomialLift_on_edgeCompletion
          center i.1 hedge (by omega) (p i) x edgeBit y)

end

end Slice.LowDegreeTest
