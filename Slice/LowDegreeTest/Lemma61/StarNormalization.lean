import Slice.LowDegreeTest.Lemma61.MatchingNormalization

/-!
# TR26-152 Lemma 6.1: putting a star in canonical position

A selected star is relabeled so that its center becomes `0` and its leaves, indexed by `Fin t`,
become `1, …, t`. The good edges are pairs `(a, b)` with `a < b`, so a center–leaf edge may have
the center as either endpoint. When the center is the first endpoint, the local polynomial is
transported by `lemma61_exists_permutedLocalPolynomial`; when it is the second, the edge is first
reversed with `lemma61_exists_reversedLocalPolynomial`.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

lemma lemma61_pair_eq_or_swap
    {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b} : Finset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hcoe := congrArg (fun s : Finset α => (s : Set α)) h
  have hset : ({a, b} : Set α) = {c, d} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hcoe
  exact Set.pair_eq_pair_iff.mp hset

/-- Reversing an edge does not change the size of its restricted domain. -/
lemma lemma61LocalDomain_card_reverse
    {n₁ n r : ℕ} (a b : Fin (2 * n)) :
    Fintype.card
        (BooleanCube n₁ × (Bool × EdgeSlice (2 * n) r a b)) =
      Fintype.card
        (BooleanCube n₁ × (Bool × EdgeSlice (2 * n) r b a)) := by
  exact Fintype.card_congr
    (Equiv.prodCongr (Equiv.refl (BooleanCube n₁))
      (Equiv.prodCongr assComplementPermutation
        (lemma61EdgeSliceSwapEquiv a b)))

/-- The "without loss of generality" step for a star in the proof of TR26-152 Lemma 6.1.
Given a center, `t` leaves, an ordered good edge `(a, b)` with `{a, b} = {center, leaf}` for each
leaf, and degree-`d` local polynomials with normalized local error at most `delta`, there are an
indexing of the leaves by `Fin t`, a permutation `sigma` sending the center to `0` and the `i`-th
leaf to `i+1`, and degree-`d` local polynomials on the edges `(sigma center, sigma leaf)` of the
permuted function with the same mismatch counts and error bounds. -/
theorem lemma61_exists_normalizedStarLocalPolynomials
    {n₁ n d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (htpos : 1 ≤ t) (htn : t ≤ n)
    (center : Fin (2 * n)) (leaves : Finset (Fin (2 * n)))
    (hcenter : center ∉ leaves) (hcard : leaves.card = t)
    (a b : {leaf // leaf ∈ leaves} → Fin (2 * n))
    (horder : ∀ leaf, a leaf < b leaf)
    (hpair : ∀ leaf,
      ({a leaf, b leaf} : Finset (Fin (2 * n))) = {center, leaf.1})
    (delta : ℝ)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : {leaf // leaf ∈ leaves} →
      GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : ∀ leaf, (p leaf).HasDegreeAtMost d)
    (hbad : ∀ leaf,
      (lemma61EdgeMismatchCount hn f (a leaf) (b leaf)
          (ne_of_lt (horder leaf)) (p leaf) : ℝ) /
          (Fintype.card
            (BooleanCube n₁ ×
              (Bool × EdgeSlice (2 * n) (n - 1)
                (a leaf) (b leaf))) : ℝ) ≤
        delta) :
    ∃ e : Fin t ≃ {leaf // leaf ∈ leaves},
      ∃ sigma : Equiv.Perm (Fin (2 * n)),
        ∃ p' : Fin t → GroupPolynomial (EdgeVariable n₁ n) G,
          sigma center = claim61_starCoordinate htn ⟨0, htpos⟩ 0 ∧
          (∀ i, sigma (e i).1 = claim61_starCoordinate htn i 1) ∧
          ∀ i,
            (p' i).HasDegreeAtMost d ∧
            lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
                (sigma center) (sigma (e i).1)
                (sigma.injective.ne (by
                  intro h
                  apply hcenter
                  rw [h]
                  exact (e i).2)) (p' i) =
              lemma61EdgeMismatchCount hn f (a (e i)) (b (e i))
                (ne_of_lt (horder (e i))) (p (e i)) ∧
            (lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
                (sigma center) (sigma (e i).1)
                (sigma.injective.ne (by
                  intro h
                  apply hcenter
                  rw [h]
                  exact (e i).2)) (p' i) : ℝ) /
                (Fintype.card
                  (BooleanCube n₁ ×
                    (Bool × EdgeSlice (2 * n) (n - 1)
                      (sigma center) (sigma (e i).1))) : ℝ) ≤
              delta := by
  classical
  obtain ⟨e, sigma, hsigmaCenter, hsigmaLeaf⟩ :=
    lemma61_exists_starCoordinateNormalization
      htpos htn center leaves hcenter hcard
  have hdata : ∀ i, ∃ q : GroupPolynomial (EdgeVariable n₁ n) G,
      q.HasDegreeAtMost d ∧
      lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
          (sigma center) (sigma (e i).1)
          (sigma.injective.ne (by
            intro h
            apply hcenter
            rw [h]
            exact (e i).2)) q =
        lemma61EdgeMismatchCount hn f (a (e i)) (b (e i))
          (ne_of_lt (horder (e i))) (p (e i)) ∧
      Fintype.card
          (BooleanCube n₁ ×
            (Bool × EdgeSlice (2 * n) (n - 1)
              (a (e i)) (b (e i)))) =
        Fintype.card
          (BooleanCube n₁ ×
            (Bool × EdgeSlice (2 * n) (n - 1)
              (sigma center) (sigma (e i).1))) := by
    intro i
    let leaf := e i
    have hcenterLeaf : center ≠ leaf.1 := by
      intro h
      apply hcenter
      rw [h]
      exact leaf.2
    rcases lemma61_pair_eq_or_swap (hpair leaf) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨q, hq, hcount⟩ :=
        lemma61_exists_permutedLocalPolynomial hn sigma
          (a leaf) (b leaf) (ne_of_lt (horder leaf)) f (p leaf) (hp leaf)
      have hcount' :
          lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
              (sigma (a leaf)) (sigma (b leaf))
              (sigma.injective.ne (ne_of_lt (horder leaf))) q =
            lemma61EdgeMismatchCount hn f (a leaf) (b leaf)
              (ne_of_lt (horder leaf)) (p leaf) := by
        unfold lemma61EdgeMismatchCount
        exact hcount
      refine ⟨q, hq, ?_, ?_⟩
      · simpa [leaf, ha, hb] using hcount'
      · simpa [leaf, ha, hb] using
          (lemma61LocalDomain_card_perm
            (n₁ := n₁) (r := n - 1) sigma (a leaf) (b leaf))
    · obtain ⟨q₀, hq₀, hcount₀⟩ :=
        lemma61_exists_permutedLocalPolynomial hn sigma
          (a leaf) (b leaf) (ne_of_lt (horder leaf)) f (p leaf) (hp leaf)
      have hcount₀' :
          lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
              (sigma (a leaf)) (sigma (b leaf))
              (sigma.injective.ne (ne_of_lt (horder leaf))) q₀ =
            lemma61EdgeMismatchCount hn f (a leaf) (b leaf)
              (ne_of_lt (horder leaf)) (p leaf) := by
        unfold lemma61EdgeMismatchCount
        exact hcount₀
      obtain ⟨q, hq, hcountReverse⟩ :=
        lemma61_exists_reversedLocalPolynomial hn
          (sigma (a leaf)) (sigma (b leaf))
          (sigma.injective.ne (ne_of_lt (horder leaf)))
          (lemma61PermutedFunction sigma f) q₀ hq₀
      have hcountReverse' :
          lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
              (sigma (b leaf)) (sigma (a leaf))
              (sigma.injective.ne (ne_of_lt (horder leaf))).symm q =
            lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
              (sigma (a leaf)) (sigma (b leaf))
              (sigma.injective.ne (ne_of_lt (horder leaf))) q₀ := by
        unfold lemma61EdgeMismatchCount
        exact hcountReverse
      refine ⟨q, hq, ?_, ?_⟩
      · simpa [leaf, ha, hb] using hcountReverse'.trans hcount₀'
      · have hperm := lemma61LocalDomain_card_perm
          (n₁ := n₁) (r := n - 1) sigma (a leaf) (b leaf)
        have hreverse := lemma61LocalDomain_card_reverse
          (n₁ := n₁) (r := n - 1) (sigma (a leaf)) (sigma (b leaf))
        simpa [leaf, ha, hb] using hperm.trans hreverse
  let p' : Fin t → GroupPolynomial (EdgeVariable n₁ n) G :=
    fun i => Classical.choose (hdata i)
  refine ⟨e, sigma, p', hsigmaCenter, hsigmaLeaf, ?_⟩
  intro i
  have hp' := (Classical.choose_spec (hdata i)).1
  have hcount := (Classical.choose_spec (hdata i)).2.1
  have hdomain := (Classical.choose_spec (hdata i)).2.2
  refine ⟨hp', hcount, ?_⟩
  rw [hcount]
  rw [← hdomain]
  exact hbad (e i)

end

end Slice.LowDegreeTest
