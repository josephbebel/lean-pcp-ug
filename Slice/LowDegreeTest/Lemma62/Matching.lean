import Slice.LowDegreeTest.Lemma62.Claim66Matching

/-!
# Lemma 6.2 for a matching family

The matching case of Lemma 6.2 (global function) of Amireddy–Behera–Srinivasan–Sudan–
Willumsgaard, *Low-Degree Testing Over Boolean Slices* (ECCC TR26-152). Claim 6.6 gives a global
polynomial agreeing with each lifted local polynomial on the mismatch fiber of its edge.
Completing an arbitrary input in the local edge coordinates gives a point of that fiber, where
the lift evaluates to the original local polynomial; this is the restriction identity of
Lemma 6.2.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Matching case of Lemma 6.2, in the local edge coordinates. For a matching of `t ≥ d + 2`
disjoint edges `a i < b i` with all endpoints of index below `2 * n - 2 * d`, and
`0 ≤ delta ≤ (1 / 2) ^ (2 * d + 6)`: if each degree-`d` edge polynomial `p i` disagrees with
`f` on at most a `delta` fraction of the mismatch fiber of edge `i`, then some degree-`d`
polynomial on `n₁ + 2 * n` cube coordinates, evaluated at the completion of any local input
`(x, edgeBit, y)` of edge `i`, equals `p i` at that input. -/
theorem lemma62_matching_globalPolynomial_of_localPolynomials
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
      ∀ i (x : BooleanCube n₁) (edgeBit : Bool)
          (y : EdgeSlice (2 * n) (n - 1) (a i) (b i)),
        GroupPolynomial.eval globalPoly (fun z k => z k)
            (flattenBooleanCube x
              (fun k => sourceCoordinate
                (x, edgeCompletion (a i) (b i) (hedge i) edgeBit y)
                (Sum.inr k))) =
          GroupPolynomial.eval (p i) (edgeCoordinate (a i) (b i))
            (x, (edgeBit, y)) := by
  classical
  obtain ⟨globalPoly, hglobalDegree, hglobal⟩ :=
    claim66_matching_globalPolynomial_of_claim65
      hn hdegree hdt a b hedge horder hdisjoint
      haEarly hbEarly delta hdelta hdelta_nonneg f p hp hbad
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i x edgeBit y
  let S : Slice (2 * n) n :=
    ⟨(edgeCompletion (a i) (b i) (hedge i) edgeBit y).1, by
      calc
        _ = (n - 1) + 1 :=
          (edgeCompletion (a i) (b i) (hedge i) edgeBit y).2
        _ = n := by omega⟩
  have hcomplement : a i ∈ S.1 ↔ ¬ b i ∈ S.1 := by
    simpa [S] using
      (edgeCompletion_mem_mismatch (a i) (b i) (hedge i) edgeBit y)
  have hS :
      (x, S) ∈ claim65_edgeMismatchFiber (n₁ := n₁) (a i) (b i) := by
    rw [claim65_edgeMismatchFiber, Finset.product_eq_sprod]
    simp only [Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and]
    tauto
  have htail :
      (fun k => sourceCoordinate
        (x, edgeCompletion (a i) (b i) (hedge i) edgeBit y) (Sum.inr k)) =
        (fun k => sourceCoordinate (x, S) (Sum.inr k)) := by
    funext k
    rfl
  calc
    GroupPolynomial.eval globalPoly (fun z k => z k)
        (flattenBooleanCube x
          (fun k => sourceCoordinate
            (x, edgeCompletion (a i) (b i) (hedge i) edgeBit y)
            (Sum.inr k))) =
        GroupPolynomial.eval globalPoly (fun z k => z k)
          (flattenBooleanCube x
            (fun k => sourceCoordinate (x, S) (Sum.inr k))) := by
      rw [htail]
    _ =
        claim65_edgePolynomialLift
          (a i) (b i) (hedge i) (by omega) (p i) (x, S) := by
      exact hglobal i (x, S) hS
    _ = GroupPolynomial.eval (p i) (edgeCoordinate (a i) (b i))
          (x, (edgeBit, y)) := by
      simpa [S] using
        (claim65_edgePolynomialLift_on_edgeCompletion
          (a i) (b i) (hedge i) (by omega) (p i) x edgeBit y)

end

end Slice.LowDegreeTest
