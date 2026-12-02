import Slice.LowDegreeTest.Lemma61.GoodEdges

/-!
# TR26-152 Lemma 6.1: a star or a matching of good edges

From the probability hypothesis of Lemma 6.1 the good edges form a large graph; by
`ass_exists_indexed_matching_or_star_of_ordered` it contains a matching or a star with `t`
edges, and each selected edge carries a closest degree-`d` local polynomial.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The matching-or-star selection in the proof of TR26-152 Lemma 6.1. If the good edges are at
least a `2t²/C(2n, 2)` fraction of all pairs, then either there are `t` pairwise disjoint good
edges `a i < b i`, or a center and `t` leaves each joined to the center by a good edge; in both
cases every selected edge has a degree-`d` local polynomial with normalized error at most
`delta`. -/
theorem lemma61_exists_structuredGoodLocalPolynomials
    {n₁ n d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (ht : 1 ≤ t) (delta : ℝ)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (hprob :
      ((2 * t * t : ℕ) : ℝ) / (((2 * n).choose 2 : ℕ) : ℝ) ≤
        ((lemma61GoodOrderedEdges (d := d) hn delta f).card : ℝ) /
          (((2 * n).choose 2 : ℕ) : ℝ)) :
    (∃ a b : Fin t → Fin (2 * n),
      (∀ i j, i ≠ j →
        Disjoint ({a i, b i} : Finset (Fin (2 * n)))
          ({a j, b j} : Finset (Fin (2 * n)))) ∧
      ∀ i, ∃ horder : a i < b i,
        (a i, b i) ∈ lemma61GoodOrderedEdges (d := d) hn delta f ∧
        ∃ p : GroupPolynomial (EdgeVariable n₁ n) G,
          p.HasDegreeAtMost d ∧
          (lemma61EdgeMismatchCount hn f (a i) (b i)
              (ne_of_lt horder) p : ℝ) /
              (Fintype.card
                (BooleanCube n₁ ×
                  (Bool × EdgeSlice (2 * n) (n - 1) (a i) (b i))) : ℝ) ≤
            delta) ∨
      ∃ center : Fin (2 * n), ∃ leaves : Finset (Fin (2 * n)),
        center ∉ leaves ∧ leaves.card = t ∧
        ∀ leaf, leaf ∈ leaves →
          ∃ a b : Fin (2 * n), ∃ horder : a < b,
            (a, b) ∈ lemma61GoodOrderedEdges (d := d) hn delta f ∧
            ({a, b} : Finset (Fin (2 * n))) = {center, leaf} ∧
            ∃ p : GroupPolynomial (EdgeVariable n₁ n) G,
              p.HasDegreeAtMost d ∧
              (lemma61EdgeMismatchCount hn f a b
                  (ne_of_lt horder) p : ℝ) /
                  (Fintype.card
                    (BooleanCube n₁ ×
                      (Bool × EdgeSlice (2 * n) (n - 1) a b)) : ℝ) ≤
                delta := by
  classical
  obtain ⟨horderD, hlarge, hwitness⟩ :=
    lemma61_goodOrderedEdges_large_with_witnesses
      (d := d) hn ht delta f hprob
  rcases ass_exists_indexed_matching_or_star_of_ordered
      (lemma61GoodOrderedEdges (d := d) hn delta f) t horderD hlarge with
    hmatching | hstar
  · rcases hmatching with
      ⟨a, b, horder, hgood, hdisjoint⟩
    refine Or.inl ⟨a, b, hdisjoint, ?_⟩
    intro i
    obtain ⟨p, hp, hbad⟩ :=
      hwitness (a i, b i) (horder i) (hgood i)
    exact ⟨horder i, hgood i, p, hp, hbad⟩
  · rcases hstar with
      ⟨center, leaves, hcenter, hcard, hedge⟩
    refine Or.inr ⟨center, leaves, hcenter, hcard, ?_⟩
    intro leaf hleaf
    rcases Finset.mem_image.mp (hedge leaf hleaf) with ⟨e, heD, heq⟩
    have heorder := horderD e heD
    obtain ⟨p, hp, hbad⟩ := hwitness e heorder heD
    refine ⟨e.1, e.2, heorder, heD, ?_, p, hp, hbad⟩
    simpa [assUndirectedEdge] using heq

end

end Slice.LowDegreeTest
