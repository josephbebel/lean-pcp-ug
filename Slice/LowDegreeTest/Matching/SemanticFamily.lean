import Slice.LowDegreeTest.Matching.PolynomialReindex

/-!
# Local matching polynomials depend only on the edge set

Two degree-`d` local polynomials that are both close to the restriction of `f` along the same
matching agree everywhere (`matching_eval_eq_of_error_bounds`), also after relabelling the
edges (`matching_reindex_eval_eq_of_error_bounds`). So a family of close local polynomials
defines a value `matchingSemanticLocalValue` that depends only on the edge set of the matching.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-! ### Reindex covariance for local matching polynomials -/

lemma card_matchingCubeDisagreement_le_error_sum
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p q : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    (cubeDisagreement (flattenGroupPolynomial p) (flattenGroupPolynomial q)).card ≤
      (matchingErrorSet M f p).card + (matchingErrorSet M f q).card := by
  let errors : Finset (BooleanCube n₁ × BooleanCube n₀) :=
    matchingErrorSet M f p ∪ matchingErrorSet M f q
  have hsub :
      cubeDisagreement (flattenGroupPolynomial p) (flattenGroupPolynomial q) ⊆
        Finset.univ.filter (fun c : BooleanCube (n₁ + n₀) =>
          unflattenBooleanCube c ∈ errors) := by
    intro c hc
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    by_cases hp : unflattenBooleanCube c ∈ matchingErrorSet M f p
    · change unflattenBooleanCube c ∈
        matchingErrorSet M f p ∪ matchingErrorSet M f q
      exact Finset.mem_union.mpr (Or.inl hp)
    · change unflattenBooleanCube c ∈
        matchingErrorSet M f p ∪ matchingErrorSet M f q
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_univ _
      by_contra hq
      have hpeval :
          GroupPolynomial.eval p matchingCoordinate
              (unflattenBooleanCube c) =
            f (unflattenBooleanCube c).1
              (matchingCompletion M (unflattenBooleanCube c).2) := by
        by_contra hne
        exact hp ((mem_matchingErrorSet M f p _).mpr hne)
      have hqeval :
          GroupPolynomial.eval q matchingCoordinate
              (unflattenBooleanCube c) =
            f (unflattenBooleanCube c).1
              (matchingCompletion M (unflattenBooleanCube c).2) := hq
      have hcneq := (Finset.mem_filter.mp hc).2
      apply hcneq
      have hflat := flatten_unflattenBooleanCube c
      rw [← hflat, eval_flattenGroupPolynomial, eval_flattenGroupPolynomial]
      exact hpeval.trans hqeval.symm
  calc
    _ ≤ (Finset.univ.filter (fun c : BooleanCube (n₁ + n₀) =>
          unflattenBooleanCube c ∈ errors)).card :=
      Finset.card_le_card hsub
    _ ≤ errors.card :=
      card_filter_le_of_injective
        (unflattenBooleanCube (n₁ := n₁) (n₂ := n₀))
        unflattenBooleanCube_injective errors
    _ ≤ (matchingErrorSet M f p).card +
        (matchingErrorSet M f q).card := by
      exact Finset.card_union_le _ _

/-- Uniqueness of the local polynomial: for `1 ≤ d`, `d + 1 ≤ n₀` and `δ ≤ 2^{-(d+3)}`, two
polynomials of degree at most `d` that each disagree with the restriction of `f` along `M` on at
most `δ · 2^(n₁ + n₀)` points of `BooleanCube n₁ × BooleanCube n₀` agree everywhere. The two
error sets cover fewer than `2^(n₁ + n₀ - d)` points, below the minimum number of disagreements
of two distinct degree-`d` polynomials on the cube. -/
theorem matching_eval_eq_of_error_bounds
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀) (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p q : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (δ : ℚ) (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (herror_p :
      ((matchingErrorSet M f p).card : ℚ) ≤ δ * (2 : ℚ) ^ (n₁ + n₀))
    (herror_q :
      ((matchingErrorSet M f q).card : ℚ) ≤ δ * (2 : ℚ) ^ (n₁ + n₀))
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d) :
    ∀ x : BooleanCube n₁, ∀ b : BooleanCube n₀,
      GroupPolynomial.eval p matchingCoordinate (x, b) =
        GroupPolynomial.eval q matchingCoordinate (x, b) := by
  have hcard_le := card_matchingCubeDisagreement_le_error_sum M f p q
  have hcard_le_q :
      ((cubeDisagreement
          (flattenGroupPolynomial p)
          (flattenGroupPolynomial q)).card : ℚ) ≤
        (matchingErrorSet M f p).card + (matchingErrorSet M f q).card := by
    exact_mod_cast hcard_le
  have herror_sum :
      ((matchingErrorSet M f p).card : ℚ) +
          (matchingErrorSet M f q).card ≤
        2 * δ * (2 : ℚ) ^ (n₁ + n₀) := by
    calc
      _ ≤ δ * (2 : ℚ) ^ (n₁ + n₀) +
          δ * (2 : ℚ) ^ (n₁ + n₀) := add_le_add herror_p herror_q
      _ = 2 * δ * (2 : ℚ) ^ (n₁ + n₀) := by ring
  have hexp : n₁ + n₀ = (n₁ + (n₀ - 1) - d) + d + 1 := by omega
  have hpower :
      (2 : ℚ) * ((1 / 2 : ℚ) ^ (d + 3)) *
        (2 : ℚ) ^ (n₁ + n₀) =
      (1 / 2 : ℚ) * (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := by
    rw [hexp, pow_add, pow_add]
    rw [pow_add]
    norm_num [pow_succ]
    have hpow : ((1 / 2 : ℚ) ^ d) * (2 : ℚ) ^ d = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      2 * ((1 / 2 : ℚ) ^ d * (1 / 8)) *
          ((2 : ℚ) ^ (n₁ + (n₀ - 1) - d) * (2 : ℚ) ^ d * 2) =
        (((1 / 2 : ℚ) ^ d) * (2 : ℚ) ^ d) *
          ((1 / 2 : ℚ) * (2 : ℚ) ^ (n₁ + (n₀ - 1) - d)) := by ring
      _ = (1 / 2 : ℚ) *
          (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := by rw [hpow]; ring
  have hstrict :
      2 * δ * (2 : ℚ) ^ (n₁ + n₀) <
        (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := by
    calc
      2 * δ * (2 : ℚ) ^ (n₁ + n₀) ≤
          2 * ((1 / 2 : ℚ) ^ (d + 3)) *
            (2 : ℚ) ^ (n₁ + n₀) := by
        gcongr
      _ = (1 / 2 : ℚ) *
          (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := hpower
      _ < (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := by
        have hpowpos : (0 : ℚ) < 2 ^ (n₁ + (n₀ - 1) - d) := by
          positivity
        nlinarith
  have hcard_lt_small :
      ((cubeDisagreement
          (flattenGroupPolynomial p)
          (flattenGroupPolynomial q)).card : ℚ) <
        (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) :=
    hcard_le_q.trans_lt (herror_sum.trans_lt hstrict)
  have hexp_le : n₁ + (n₀ - 1) - d ≤ n₁ + n₀ - d := by omega
  have hpow_le :
      (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) ≤
        (2 : ℚ) ^ (n₁ + n₀ - d) := by
    gcongr
    norm_num
  have hcard_lt_q :
      ((cubeDisagreement
          (flattenGroupPolynomial p)
          (flattenGroupPolynomial q)).card : ℚ) <
        (2 : ℚ) ^ (n₁ + n₀ - d) :=
    hcard_lt_small.trans_le hpow_le
  have hcard_lt :
      (cubeDisagreement
          (flattenGroupPolynomial p)
          (flattenGroupPolynomial q)).card <
        2 ^ (n₁ + n₀ - d) := by
    exact_mod_cast hcard_lt_q
  have heq := cube_eq_of_disagreement_card_lt (by omega : 1 ≤ d)
    (flattenGroupPolynomial p) (flattenGroupPolynomial q)
    (hasDegreeAtMost_groupPolynomialMap
      (finSumFinEquiv (m := n₁) (n := n₀)) p d hp)
    (hasDegreeAtMost_groupPolynomialMap
      (finSumFinEquiv (m := n₁) (n := n₀)) q d hq)
    hcard_lt
  intro x b
  have heq' := heq (flattenBooleanCube x b)
  rw [eval_flattenGroupPolynomial, eval_flattenGroupPolynomial] at heq'
  exact heq'

/-- The uniqueness statement `matching_eval_eq_of_error_bounds` for two matchings `M`, `N` with
the same edge set: the local polynomial for `M` agrees everywhere with the local polynomial for
`N` after relabelling its edge variables by `matchingEdgeReindex M N hEdges`. -/
theorem matching_reindex_eval_eq_of_error_bounds
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀) {M N : PerfectMatching n₀}
    (hEdges : matchingEdges M = matchingEdges N)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (pM pN : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (δ : ℚ) (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (hpM : pM.HasDegreeAtMost d) (hpN : pN.HasDegreeAtMost d)
    (herrorM :
      ((matchingErrorSet M f pM).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀))
    (herrorN :
      ((matchingErrorSet N f pN).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀)) :
    ∀ x : BooleanCube n₁, ∀ b : BooleanCube n₀,
      GroupPolynomial.eval pM matchingCoordinate (x, b) =
        GroupPolynomial.eval
          (matchingReindexPolynomial (matchingEdgeReindex M N hEdges) pN)
          matchingCoordinate (x, b) := by
  let τ := matchingEdgeReindex M N hEdges
  have hM : matchingReindex N τ = M := by
    simpa [τ] using matchingReindex_eq_of_edges_eq hEdges
  have htransport := matchingReindex_preserves_local_bounds
    N τ f pN hpN δ herrorN
  rw [hM] at htransport
  exact matching_eval_eq_of_error_bounds hd hnd M f pM
    (matchingReindexPolynomial τ pN) δ hδ herrorM htransport.2 hpM
    htransport.1

lemma matchingCompletion_injective {n : ℕ} (M : PerfectMatching n) :
    Function.Injective (matchingCompletion M) := by
  intro b c hbc
  funext k
  have hmem : matchingSelectedVertex M b k ∈
      (matchingCompletion M c).1 := by
    rw [← hbc]
    exact matchingSelectedVertex_mem_matchingCompletion M b k
  have hmem' : matchingSelectedVertex M b k ∈
      Finset.univ.image (matchingSelectedVertex M c) := by
    simpa [matchingCompletion] using hmem
  rcases Finset.mem_image.mp hmem' with ⟨l, hl, hkl⟩
  cases hbl : b k <;> cases hcl : c l
  · have hs : M.right k = M.right l := by
      simpa [matchingSelectedVertex, hbl, hcl] using hkl.symm
    have hsum : (Sum.inr k : Fin n ⊕ Fin n) = Sum.inr l :=
      M.vertices_injective (by simpa using hs)
    have hkl' : k = l := by simpa using hsum
    subst l
    simp [hcl]
  · have hs : M.right k = M.left l := by
      simpa [matchingSelectedVertex, hbl, hcl] using hkl.symm
    have hsum : (Sum.inr k : Fin n ⊕ Fin n) = Sum.inl l :=
      M.vertices_injective (by simpa using hs)
    cases hsum
  · have hs : M.left k = M.right l := by
      simpa [matchingSelectedVertex, hbl, hcl] using hkl.symm
    have hsum : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inr l :=
      M.vertices_injective (by simpa using hs)
    cases hsum
  · have hs : M.left k = M.left l := by
      simpa [matchingSelectedVertex, hbl, hcl] using hkl.symm
    have hsum : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inl l :=
      M.vertices_injective (by simpa using hs)
    have hkl' : k = l := by simpa using hsum
    subst l
    simp [hcl]

/-- Given a choice `p M` of local polynomial for every perfect matching, the value at `(x, S)`
for an edge set `E`: pick some matching `M` with edge set `E` and some `b` with
`matchingCompletion M b = S`, and evaluate `p M` at `(x, b)`; it is `0` if no such pair exists.
Under the error bounds of `matchingSemanticLocalValue_repr` the result does not depend on the
choice. -/
noncomputable def matchingSemanticLocalValue
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (p : PerfectMatching n₀ → GroupPolynomial (MatchingVariable n₁ n₀) G)
    (E : Finset (Finset (Fin (2 * n₀))))
    (x : BooleanCube n₁) (S : Slice (2 * n₀) n₀) : G :=
  if h : ∃ M : PerfectMatching n₀, ∃ b : BooleanCube n₀,
      matchingEdges M = E ∧ matchingCompletion M b = S then
    GroupPolynomial.eval (p (Classical.choose h)) matchingCoordinate
      (x, Classical.choose (Classical.choose_spec h))
  else 0

/-- If every `p M` has degree at most `d` and is `δ`-close to the restriction of `f` along `M`,
with `1 ≤ d`, `d + 1 ≤ n₀` and `δ ≤ 2^{-(d+3)}`, then `p M` evaluated at `(x, b)` equals
`matchingSemanticLocalValue p (matchingEdges M) x (matchingCompletion M b)`. So the local
values depend only on the edge set and the slice point. -/
theorem matchingSemanticLocalValue_repr
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : PerfectMatching n₀ →
      GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : ∀ M : PerfectMatching n₀, (p M).HasDegreeAtMost d)
    (δ : ℚ) (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (herror : ∀ M : PerfectMatching n₀,
      ((matchingErrorSet M f (p M)).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀)) :
    ∀ (M : PerfectMatching n₀) (x : BooleanCube n₁) (b : BooleanCube n₀),
      GroupPolynomial.eval (p M) matchingCoordinate (x, b) =
        matchingSemanticLocalValue p (matchingEdges M) x
          (matchingCompletion M b) := by
  intro M x b
  have h :
      ∃ N : PerfectMatching n₀, ∃ c : BooleanCube n₀,
        matchingEdges N = matchingEdges M ∧
          matchingCompletion N c = matchingCompletion M b :=
    ⟨M, b, rfl, rfl⟩
  rw [matchingSemanticLocalValue, dite_eq_left h]
  let N := Classical.choose h
  let c := Classical.choose (Classical.choose_spec h)
  have hpair :
      matchingEdges N = matchingEdges M ∧
        matchingCompletion N c = matchingCompletion M b := by
    dsimp [N, c]
    exact Classical.choose_spec (Classical.choose_spec h)
  let τ := matchingEdgeReindex N M hpair.1
  have hNM : matchingReindex M τ = N := by
    simpa [τ] using matchingReindex_eq_of_edges_eq hpair.1
  have hsame :
      matchingCompletion N (matchingReindexCube τ b) =
        matchingCompletion N c := by
    calc
      matchingCompletion N (matchingReindexCube τ b) =
          matchingCompletion M b := by
            rw [← hNM]
            exact matchingReindex_completion M τ b
      _ = matchingCompletion N c := hpair.2.symm
  have hbc : matchingReindexCube τ b = c :=
    matchingCompletion_injective N hsame
  have hcov := matching_reindex_eval_eq_of_error_bounds
    hd hnd hpair.1 f (p N) (p M) δ hδ
    (hp N) (hp M) (herror N) (herror M)
  calc
    GroupPolynomial.eval (p M) matchingCoordinate (x, b) =
        GroupPolynomial.eval (matchingReindexPolynomial τ (p M))
          matchingCoordinate (x, matchingReindexCube τ b) := by
      symm
      exact matchingReindexPolynomial_eval τ (p M) x b
    _ = GroupPolynomial.eval (p N) matchingCoordinate
        (x, matchingReindexCube τ b) := by
      symm
      exact hcov x (matchingReindexCube τ b)
    _ = GroupPolynomial.eval (p N) matchingCoordinate (x, c) := by
      rw [hbc]

end
end Slice.LowDegreeTest
