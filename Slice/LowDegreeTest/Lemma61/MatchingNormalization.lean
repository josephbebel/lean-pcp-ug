import Slice.LowDegreeTest.Lemma61.StructuredSelection

/-!
# TR26-152 Lemma 6.1: putting a matching in canonical position

One permutation of the slice coordinates sends a selected matching of disjoint edges to the
canonical matching `(2i, 2i+1)`. Transporting every local polynomial along that permutation
keeps its degree, its mismatch count, and its normalized local error
(`lemma61_exists_normalizedMatchingLocalPolynomials`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The ambient function after relabeling its slice coordinates by `sigma`. -/
def lemma61PermutedFunction
    {n₁ n : ℕ} {G : Type*}
    (sigma : Equiv.Perm (Fin (2 * n)))
    (f : BooleanCube n₁ × Slice (2 * n) n → G) :
    BooleanCube n₁ × Slice (2 * n) n → G :=
  fun z => f (z.1, permOnSlice sigma.symm z.2)

/-- A permutation of the slice coordinates does not change the size of the restricted domain
of an edge. -/
lemma lemma61LocalDomain_card_perm
    {n₁ n r : ℕ} (sigma : Equiv.Perm (Fin (2 * n)))
    (a b : Fin (2 * n)) :
    Fintype.card
        (BooleanCube n₁ × (Bool × EdgeSlice (2 * n) r a b)) =
      Fintype.card
        (BooleanCube n₁ ×
          (Bool × EdgeSlice (2 * n) r (sigma a) (sigma b))) := by
  exact Fintype.card_congr
    (Equiv.prodCongr (Equiv.refl (BooleanCube n₁))
      (Equiv.prodCongr (Equiv.refl Bool)
        (lemma61EdgeSlicePermEquiv sigma a b)))

/-- The "without loss of generality" step for a matching in the proof of TR26-152 Lemma 6.1.
Given `t` disjoint edges `a i < b i` and degree-`d` local polynomials `p i` with normalized
local error at most `delta`, there is a permutation `sigma` sending each edge to `(2i, 2i+1)` and
degree-`d` local polynomials `p' i` for the permuted function with the same mismatch counts, hence
the same normalized error bound. -/
theorem lemma61_exists_normalizedMatchingLocalPolynomials
    {n₁ n d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (htn : t ≤ n)
    (a b : Fin t → Fin (2 * n))
    (horder : ∀ i, a i < b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin (2 * n)))
        ({a j, b j} : Finset (Fin (2 * n))))
    (delta : ℝ)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : Fin t → GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : ∀ i, (p i).HasDegreeAtMost d)
    (hbad : ∀ i,
      (lemma61EdgeMismatchCount hn f (a i) (b i)
          (ne_of_lt (horder i)) (p i) : ℝ) /
          (Fintype.card
            (BooleanCube n₁ ×
              (Bool × EdgeSlice (2 * n) (n - 1) (a i) (b i))) : ℝ) ≤
        delta) :
    ∃ sigma : Equiv.Perm (Fin (2 * n)),
      ∃ p' : Fin t → GroupPolynomial (EdgeVariable n₁ n) G,
        (∀ i, sigma (a i) = claim64_pairCoordinate htn i 0) ∧
        (∀ i, sigma (b i) = claim64_pairCoordinate htn i 1) ∧
        ∀ i,
          (p' i).HasDegreeAtMost d ∧
          lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
              (sigma (a i)) (sigma (b i))
              (sigma.injective.ne (ne_of_lt (horder i))) (p' i) =
            lemma61EdgeMismatchCount hn f (a i) (b i)
              (ne_of_lt (horder i)) (p i) ∧
          (lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
              (sigma (a i)) (sigma (b i))
              (sigma.injective.ne (ne_of_lt (horder i))) (p' i) : ℝ) /
              (Fintype.card
                (BooleanCube n₁ ×
                  (Bool × EdgeSlice (2 * n) (n - 1)
                    (sigma (a i)) (sigma (b i)))) : ℝ) ≤
            delta := by
  classical
  obtain ⟨sigma, hsigmaA, hsigmaB⟩ :=
    lemma61_exists_matchingCoordinateNormalization
      htn a b (fun i => ne_of_lt (horder i)) hdisjoint
  have hdata : ∀ i, ∃ q : GroupPolynomial (EdgeVariable n₁ n) G,
      q.HasDegreeAtMost d ∧
      lemma61EdgeMismatchCount hn (lemma61PermutedFunction sigma f)
          (sigma (a i)) (sigma (b i))
          (sigma.injective.ne (ne_of_lt (horder i))) q =
        lemma61EdgeMismatchCount hn f (a i) (b i)
          (ne_of_lt (horder i)) (p i) := by
    intro i
    obtain ⟨q, hq, hcount⟩ :=
      lemma61_exists_permutedLocalPolynomial
        hn sigma (a i) (b i) (ne_of_lt (horder i)) f (p i) (hp i)
    refine ⟨q, hq, ?_⟩
    unfold lemma61EdgeMismatchCount
    exact hcount
  let p' : Fin t → GroupPolynomial (EdgeVariable n₁ n) G :=
    fun i => Classical.choose (hdata i)
  refine ⟨sigma, p', hsigmaA, hsigmaB, ?_⟩
  intro i
  have hp' := (Classical.choose_spec (hdata i)).1
  have hcount := (Classical.choose_spec (hdata i)).2
  refine ⟨hp', hcount, ?_⟩
  rw [hcount]
  rw [← lemma61LocalDomain_card_perm
    (n₁ := n₁) (r := n - 1) sigma (a i) (b i)]
  exact hbad i

end

end Slice.LowDegreeTest
