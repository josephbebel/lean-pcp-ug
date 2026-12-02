import Slice.LowDegreeTest.Matching.Basic
import Slice.LowDegreeTest.Polynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Matching restrictions of slice polynomials

The restriction of a degree-`d` polynomial on the mixed cube/slice domain along a perfect
matching is a degree-`d` polynomial on the cube
(`isPolynomialOfDegreeAtMost_matchingRestriction_mixed`). On a selected edge the two endpoint
variables are `x` and `1 - x`, so monomials containing both endpoints of an edge vanish and the
others are expanded by an explicit signed substitution.
-/

namespace Slice.LowDegreeTest


open scoped BigOperators

/-- A support `S ⊆ [2n]` is compatible with the matching `M` if it contains no edge of `M`,
that is, no pair of endpoints `M.left k`, `M.right k`. -/
noncomputable def matchingSupportCompatible {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) : Prop :=
  ∀ k, ¬(M.left k ∈ S ∧ M.right k ∈ S)

/-- The edges `k` of `M` whose left endpoint `M.left k` lies in `S`. -/
noncomputable def matchingLeftPairs {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter (fun k => M.left k ∈ S)

/-- The edges `k` of `M` whose right endpoint `M.right k` lies in `S`. -/
noncomputable def matchingRightPairs {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter (fun k => M.right k ∈ S)

/-- The edges of `M` that meet `S`: the image of `S` under the edge-index map
`matchingPairIndex M`. -/
noncomputable def matchingPairSupport {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) : Finset (Fin n) :=
  S.image (matchingPairIndex M)

@[simp] lemma mem_matchingLeftPairs_iff {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) (k : Fin n) :
    k ∈ matchingLeftPairs M S ↔ M.left k ∈ S := by
  simp [matchingLeftPairs]

@[simp] lemma mem_matchingRightPairs_iff {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) (k : Fin n) :
    k ∈ matchingRightPairs M S ↔ M.right k ∈ S := by
  simp [matchingRightPairs]

lemma matchingLeftPairs_subset_pairSupport {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) :
    matchingLeftPairs M S ⊆ matchingPairSupport M S := by
  intro k hk
  apply Finset.mem_image.mpr
  refine ⟨M.left k, (mem_matchingLeftPairs_iff M S k).mp hk, ?_⟩
  simp

lemma matchingRightPairs_subset_pairSupport {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) :
    matchingRightPairs M S ⊆ matchingPairSupport M S := by
  intro k hk
  apply Finset.mem_image.mpr
  refine ⟨M.right k, (mem_matchingRightPairs_iff M S k).mp hk, ?_⟩
  simp

lemma card_matchingSubstituteSupport_le {n : ℕ} (M : PerfectMatching n)
    (S : Finset (Fin (2 * n))) (U : Finset (Fin n))
    (hU : U ⊆ matchingRightPairs M S) :
    (matchingLeftPairs M S ∪ U).card ≤ S.card := by
  have hsub : matchingLeftPairs M S ∪ U ⊆ matchingPairSupport M S :=
    Finset.union_subset (matchingLeftPairs_subset_pairSupport M S)
      (hU.trans (matchingRightPairs_subset_pairSupport M S))
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma matchingSourceCondition_iff {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (S : Finset (Fin (2 * n))) :
    (∀ v ∈ S, (if v ∈ (matchingCompletion M b).1 then true else false) = true) ↔
      (∀ k ∈ matchingLeftPairs M S, b k = true) ∧
        ∀ k ∈ matchingRightPairs M S, b k = false := by
  constructor
  · intro h
    constructor
    · intro k hk
      have hmem : M.left k ∈ (matchingCompletion M b).1 := by
        have hsource := h (M.left k) ((mem_matchingLeftPairs_iff M S k).mp hk)
        simpa using hsource
      exact (matchingCompletion_mem_left_iff M b k).mp hmem
    · intro k hk
      have hmem : M.right k ∈ (matchingCompletion M b).1 := by
        have hsource := h (M.right k) ((mem_matchingRightPairs_iff M S k).mp hk)
        simpa using hsource
      exact (matchingCompletion_mem_right_iff M b k).mp hmem
  · rintro ⟨hleft, hright⟩ v hv
    obtain ⟨s, rfl⟩ := (matchingVertexEquiv M).surjective v
    cases s with
    | inl k =>
        have hk : k ∈ matchingLeftPairs M S :=
          (mem_matchingLeftPairs_iff M S k).mpr hv
        have hmem : M.left k ∈ (matchingCompletion M b).1 :=
          (matchingCompletion_mem_left_iff M b k).mpr (hleft k hk)
        simpa using hmem
    | inr k =>
        have hk : k ∈ matchingRightPairs M S :=
          (mem_matchingRightPairs_iff M S k).mpr hv
        have hmem : M.right k ∈ (matchingCompletion M b).1 :=
          (matchingCompletion_mem_right_iff M b k).mpr (hright k hk)
        simpa using hmem

/-- The coefficient `(-1)^|U| • c`. Expanding `∏_{k ∈ R} (1 - x_k)` produces the monomial
`∏_{k ∈ U} x_k` with this sign, for each `U ⊆ R`. -/
def matchingSignedCoefficient {G : Type*} [AddCommGroup G]
    (c : G) (U : Finset (Fin n)) : G := ((-1 : ℤ) ^ U.card) • c

lemma matchingSignedCoefficient_insert {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (a : Fin n) (U : Finset (Fin n)) (ha : a ∉ U) :
    matchingSignedCoefficient c (insert a U) = -matchingSignedCoefficient c U := by
  simp [matchingSignedCoefficient, Finset.card_insert_of_notMem ha, pow_succ]

lemma monomialEval_union {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (L U : Finset (Fin n)) (b : BooleanCube n) :
    GroupPolynomial.monomialEval (fun b k => b k) c (L ∪ U) b =
      if (∀ k ∈ L, b k = true) ∧ (∀ k ∈ U, b k = true) then c else 0 := by
  have hall :
      (∀ k ∈ L ∪ U, b k = true) ↔
        (∀ k ∈ L, b k = true) ∧ (∀ k ∈ U, b k = true) := by
    constructor
    · intro h
      exact ⟨fun k hk => h k (Finset.mem_union_left U hk),
        fun k hk => h k (Finset.mem_union_right L hk)⟩
    · rintro ⟨hL, hU⟩ k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact hL k hk
      · exact hU k hk
  simp only [GroupPolynomial.monomialEval, hall]

lemma sum_matchingSignedPowerset_eval {n : ℕ} {G : Type*} [AddCommGroup G]
    (L R : Finset (Fin n)) (b : BooleanCube n) (c : G) :
    (∑ U ∈ R.powerset,
      GroupPolynomial.monomialEval (fun b k => b k)
        (matchingSignedCoefficient c U) (L ∪ U) b) =
      if (∀ k ∈ L, b k = true) ∧ (∀ k ∈ R, b k = false) then c else 0 := by
  classical
  induction R using Finset.induction_on with
  | empty =>
      simp [monomialEval_union, matchingSignedCoefficient]
  | @insert a R ha ih =>
      rw [Finset.sum_powerset_insert ha]
      have hterm : ∀ U ∈ R.powerset,
          GroupPolynomial.monomialEval (fun b k => b k)
              (matchingSignedCoefficient c (insert a U)) (L ∪ insert a U) b =
            if b a = true then
              -GroupPolynomial.monomialEval (fun b k => b k)
                (matchingSignedCoefficient c U) (L ∪ U) b
            else 0 := by
        intro U hU
        have hUsub : U ⊆ R := Finset.mem_powerset.mp hU
        have haU : a ∉ U := by
          intro ha'
          exact ha (hUsub ha')
        have hsign := matchingSignedCoefficient_insert c a U haU
        have hIns :
            (∀ k ∈ insert a U, b k = true) ↔
              (b a = true ∧ ∀ k ∈ U, b k = true) := by
          simp [Finset.mem_insert]
        by_cases hb : b a = true
        · rw [monomialEval_union, monomialEval_union]
          simp only [hIns]
          by_cases hA : (∀ k ∈ L, b k = true) ∧ (∀ k ∈ U, b k = true)
          · have hA' : (∀ k ∈ L, b k = true) ∧
                (∀ a ∈ U, b a = true) := by simpa using hA
            have hfirst : (∀ k ∈ L, b k = true) ∧
                (b a = true ∧ ∀ k ∈ U, b k = true) :=
              ⟨hA.1, hb, hA.2⟩
            rw [ite_eq_left hfirst, ite_eq_left hA, hsign]
            simp [hb]
          · have hfirst : ¬((∀ k ∈ L, b k = true) ∧
                (b a = true ∧ ∀ k ∈ U, b k = true)) := by
              intro h
              exact hA ⟨h.1, h.2.2⟩
            rw [ite_eq_right hfirst, ite_eq_right hA]
            simp [hb]
        · rw [monomialEval_union]
          simp only [hIns]
          have hfirst : ¬((∀ k ∈ L, b k = true) ∧
              (b a = true ∧ ∀ k ∈ U, b k = true)) := by
            intro h
            exact hb h.2.1
          rw [ite_eq_right hfirst]
          simp [hb]
      have hsecond :
          (∑ U ∈ R.powerset,
            GroupPolynomial.monomialEval (fun b k => b k)
              (matchingSignedCoefficient c (insert a U)) (L ∪ insert a U) b) =
            if b a = true then
              -(∑ U ∈ R.powerset,
                GroupPolynomial.monomialEval (fun b k => b k)
                  (matchingSignedCoefficient c U) (L ∪ U) b)
            else 0 := by
        by_cases hb : b a = true
        · calc
            (∑ U ∈ R.powerset,
                GroupPolynomial.monomialEval (fun b k => b k)
                  (matchingSignedCoefficient c (insert a U)) (L ∪ insert a U) b) =
                ∑ U ∈ R.powerset, -GroupPolynomial.monomialEval (fun b k => b k)
                  (matchingSignedCoefficient c U) (L ∪ U) b := by
                    apply Finset.sum_congr rfl
                    intro U hU
                    simpa [hb] using hterm U hU
            _ = -(∑ U ∈ R.powerset,
                GroupPolynomial.monomialEval (fun b k => b k)
                  (matchingSignedCoefficient c U) (L ∪ U) b) := by
                    simp
            _ = if b a = true then
                -(∑ U ∈ R.powerset,
                  GroupPolynomial.monomialEval (fun b k => b k)
                    (matchingSignedCoefficient c U) (L ∪ U) b)
              else 0 := by simp [hb]
        · calc
            (∑ U ∈ R.powerset,
                GroupPolynomial.monomialEval (fun b k => b k)
                  (matchingSignedCoefficient c (insert a U)) (L ∪ insert a U) b) =
                ∑ _U ∈ R.powerset, (0 : G) := by
                    apply Finset.sum_congr rfl
                    intro U hU
                    simpa [hb] using hterm U hU
            _ = 0 := by simp
            _ = if b a = true then
                -(∑ U ∈ R.powerset,
                  GroupPolynomial.monomialEval (fun b k => b k)
                    (matchingSignedCoefficient c U) (L ∪ U) b)
              else 0 := by simp [hb]
      rw [hsecond, ih]
      by_cases hb : b a = true <;> simp [hb]

/-- Substitution of a single slice monomial `c · ∏_{v ∈ S} x_v` along `M`: on the completion
of `b`, the left endpoint of edge `k` takes the value `b k` and the right endpoint `1 - b k`.
If `S` contains a whole edge the monomial vanishes and the result is `[]`; otherwise it is
the signed expansion `∑_{U ⊆ R} (-1)^|U| c · ∏_{k ∈ L ∪ U} b_k`, where `L` and `R` are the edges
whose left, resp. right, endpoint lies in `S`. -/
noncomputable def matchingSubstituteTerm {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n) (t : G × Finset (Fin (2 * n))) :
    List (G × Finset (Fin n)) := by
  classical
  let S := t.2
  exact if matchingSupportCompatible M S then
    ((matchingRightPairs M S).powerset.toList.map fun U =>
      (matchingSignedCoefficient t.1 U, matchingLeftPairs M S ∪ U))
  else
    []

lemma eval_matchingSubstituteTerm_of_compatible {n : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n) (b : BooleanCube n)
    (c : G) (S : Finset (Fin (2 * n)))
    (hcompat : matchingSupportCompatible M S) :
    ((matchingSubstituteTerm M (c, S)).map
      (fun t : G × Finset (Fin n) =>
        GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b)).sum =
      GroupPolynomial.monomialEval
        (fun (T : Slice (2 * n) n) v =>
          if v ∈ T.1 then true else false) c S (matchingCompletion M b) := by
  classical
  let L := matchingLeftPairs M S
  let R := matchingRightPairs M S
  have hsum :
      ((R.powerset.toList.map fun U =>
          (matchingSignedCoefficient c U, L ∪ U)).map
        (fun t : G × Finset (Fin n) =>
          GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b)).sum =
        ∑ U ∈ R.powerset,
          GroupPolynomial.monomialEval (fun b k => b k)
            (matchingSignedCoefficient c U) (L ∪ U) b := by
    simp only [List.map_map]
    change
      (R.powerset.toList.map (fun U =>
        GroupPolynomial.monomialEval (fun b k => b k)
          (matchingSignedCoefficient c U) (L ∪ U) b)).sum = _
    rw [← List.sum_toFinset
      (f := fun U => GroupPolynomial.monomialEval (fun b k => b k)
        (matchingSignedCoefficient c U) (L ∪ U) b)
      (Finset.nodup_toList R.powerset)]
    simp [L, R]
  simp only [matchingSubstituteTerm, hcompat, ↓reduceIte]
  change
    ((R.powerset.toList.map fun U =>
        (matchingSignedCoefficient c U, L ∪ U)).map
      (fun t : G × Finset (Fin n) =>
        GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b)).sum = _
  rw [hsum, sum_matchingSignedPowerset_eval]
  simp only [GroupPolynomial.monomialEval]
  have hcond :
      (∀ v ∈ S, (if v ∈ (matchingCompletion M b).1 then true else false) = true) ↔
        (∀ k ∈ L, b k = true) ∧ ∀ k ∈ R, b k = false := by
    simpa [L, R] using matchingSourceCondition_iff M b S
  simp only [hcond]

lemma eval_matchingSubstituteTerm_of_incompatible {n : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n) (b : BooleanCube n)
    (c : G) (S : Finset (Fin (2 * n)))
    (hcompat : ¬matchingSupportCompatible M S) :
    ((matchingSubstituteTerm M (c, S)).map
      (fun t : G × Finset (Fin n) =>
        GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b)).sum =
      GroupPolynomial.monomialEval
        (fun (T : Slice (2 * n) n) v =>
          if v ∈ T.1 then true else false) c S (matchingCompletion M b) := by
  classical
  have hpair : ∃ k, M.left k ∈ S ∧ M.right k ∈ S := by
    by_contra hnone
    apply hcompat
    intro k hk
    apply hnone
    exact ⟨k, hk⟩
  obtain ⟨k, hleft, hright⟩ := hpair
  have hsource : ¬(∀ v ∈ S, v ∈ (matchingCompletion M b).1) := by
    intro h
    have hleft' : M.left k ∈ (matchingCompletion M b).1 := by
      exact h (M.left k) hleft
    have hright' : M.right k ∈ (matchingCompletion M b).1 := by
      exact h (M.right k) hright
    have htrue := (matchingCompletion_mem_left_iff M b k).mp hleft'
    have hfalse := (matchingCompletion_mem_right_iff M b k).mp hright'
    simp [htrue] at hfalse
  simp [matchingSubstituteTerm, hcompat, GroupPolynomial.monomialEval, hsource]

lemma eval_matchingSubstituteTerm {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n) (b : BooleanCube n) (c : G)
    (S : Finset (Fin (2 * n))) :
    ((matchingSubstituteTerm M (c, S)).map
      (fun t : G × Finset (Fin n) =>
        GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b)).sum =
      GroupPolynomial.monomialEval
        (fun (T : Slice (2 * n) n) v =>
          if v ∈ T.1 then true else false) c S (matchingCompletion M b) := by
  by_cases hcompat : matchingSupportCompatible M S
  · exact eval_matchingSubstituteTerm_of_compatible M b c S hcompat
  · exact eval_matchingSubstituteTerm_of_incompatible M b c S hcompat

/-- The cube polynomial on `Fin n` obtained from a slice polynomial `p` on `Fin (2 * n)` by
substituting every monomial along the matching `M` (`matchingSubstituteTerm`). It evaluates
at `b` to `p` evaluated at `matchingCompletion M b` (`eval_matchingSubstitutePolynomial`). -/
noncomputable def matchingSubstitutePolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n) (p : GroupPolynomial (Fin (2 * n)) G) :
    GroupPolynomial (Fin n) G :=
  ⟨p.terms.flatMap (matchingSubstituteTerm M)⟩

lemma eval_matchingSubstitutePolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n) (p : GroupPolynomial (Fin (2 * n)) G)
    (b : BooleanCube n) :
    GroupPolynomial.eval (matchingSubstitutePolynomial M p)
        (fun b k => b k) b =
      GroupPolynomial.eval p
        (fun (T : Slice (2 * n) n) v =>
          if v ∈ T.1 then true else false) (matchingCompletion M b) := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.flatMap (matchingSubstituteTerm M)).map
          (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b)).sum =
          (terms.map (fun t : G × Finset (Fin (2 * n)) =>
            GroupPolynomial.monomialEval
              (fun (T : Slice (2 * n) n) v =>
                if v ∈ T.1 then true else false) t.1 t.2
              (matchingCompletion M b))).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp [List.flatMap_cons, ih]
          simpa using eval_matchingSubstituteTerm M b t.1 t.2

lemma hasDegreeAtMost_matchingSubstitutePolynomial {n d : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n)
    (p : GroupPolynomial (Fin (2 * n)) G) (hp : p.HasDegreeAtMost d) :
    (matchingSubstitutePolynomial M p).HasDegreeAtMost d := by
  intro t ht
  change t ∈ p.terms.flatMap (matchingSubstituteTerm M) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have hu_deg : u.2.card ≤ d := hp u hu
  rcases u with ⟨c, S⟩
  dsimp [matchingSubstituteTerm] at htu
  split at htu
  · rcases List.mem_map.mp htu with ⟨U, hUlist, rfl⟩
    have hU : U ∈ (matchingRightPairs M S).powerset :=
      Finset.mem_toList.mp hUlist
    have hUsub : U ⊆ matchingRightPairs M S := Finset.mem_powerset.mp hU
    exact (card_matchingSubstituteSupport_le M S U hUsub).trans hu_deg
  · simp at htu

/-- If `f` on the slice `Slice (2 * n) n` is represented by a polynomial of degree at most `d`,
then its restriction `b ↦ f (matchingCompletion M b)` along a perfect matching is a degree-`d`
polynomial on the cube `BooleanCube n`. -/
theorem isPolynomialOfDegreeAtMost_matchingRestriction {n d : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n)
    (f : Slice (2 * n) n → G) (p : GroupPolynomial (Fin (2 * n)) G)
    (hp : p.HasDegreeAtMost d)
    (hrepr : ∀ S,
      GroupPolynomial.eval p
        (fun (T : Slice (2 * n) n) v =>
          if v ∈ T.1 then true else false) S = f S) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d
      (fun b => f (matchingCompletion M b)) := by
  refine ⟨matchingSubstitutePolynomial M p,
    hasDegreeAtMost_matchingSubstitutePolynomial M p hp, ?_⟩
  intro b
  rw [eval_matchingSubstitutePolynomial M p b]
  exact hrepr (matchingCompletion M b)

/-- Variables of the restricted mixed domain: `n₁` cube coordinates and one coordinate per edge
of a perfect matching on `2 * n₀` vertices. -/
abbrev MatchingVariable (n₁ n₀ : ℕ) := Fin n₁ ⊕ Fin n₀

/-- The evaluation of the variables `MatchingVariable n₁ n₀` at a point of
`BooleanCube n₁ × BooleanCube n₀`. -/
def matchingCoordinate {n₁ n₀ : ℕ}
    (p : BooleanCube n₁ × BooleanCube n₀) : MatchingVariable n₁ n₀ → Bool :=
  Sum.elim p.1 p.2

/-- The map from source variables to matching variables: cube coordinates are kept, and a slice
vertex is sent to the index of its edge in `M`. -/
noncomputable def matchingVariableMap {n₁ n₀ : ℕ} (M : PerfectMatching n₀) :
    SourceVariable n₁ n₀ → MatchingVariable n₁ n₀ :=
  Sum.elim Sum.inl (fun v => Sum.inr (matchingPairIndex M v))

@[simp] lemma matchingVariableMap_apply_cube {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (x : Fin n₁) :
    matchingVariableMap M (Sum.inl x) = Sum.inl x := by
  rfl

@[simp] lemma matchingVariableMap_apply_left {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (k : Fin n₀) :
    matchingVariableMap (n₁ := n₁) M (Sum.inr (M.left k)) =
      (Sum.inr k : MatchingVariable n₁ n₀) := by
  simp [matchingVariableMap]

@[simp] lemma matchingVariableMap_apply_right {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (k : Fin n₀) :
    matchingVariableMap (n₁ := n₁) M (Sum.inr (M.right k)) =
      (Sum.inr k : MatchingVariable n₁ n₀) := by
  simp [matchingVariableMap]

lemma matchingVertex_eq_left_or_right {n : ℕ} (M : PerfectMatching n)
    (v : Fin (2 * n)) :
    v = M.left (matchingPairIndex M v) ∨ v = M.right (matchingPairIndex M v) := by
  obtain ⟨s, rfl⟩ := (matchingVertexEquiv M).surjective v
  cases s with
  | inl k => simp
  | inr k => simp

/-- A mixed support `S` is compatible with `M` if its slice part contains no edge of `M`. -/
noncomputable def matchingMixedSupportCompatible {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀)) : Prop :=
  ∀ k, ¬(Sum.inr (M.left k) ∈ S ∧ Sum.inr (M.right k) ∈ S)

/-- The part of a mixed support `S` that survives substitution unchanged: its cube variables and
the slice vertices that are left endpoints of their edge. -/
noncomputable def matchingMixedBaseSourceSupport {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀)) :
    Finset (SourceVariable n₁ n₀) :=
  by
    classical
    exact S.filter (fun v => match v with
      | Sum.inl _ => True
      | Sum.inr v => v = M.left (matchingPairIndex M v))

/-- The edges `k` of `M` whose right endpoint `M.right k` lies in the slice part of `S`. -/
noncomputable def matchingMixedRightPairs {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀)) : Finset (Fin n₀) :=
  by
    classical
    exact Finset.univ.filter (fun k => Sum.inr (M.right k) ∈ S)

lemma matchingMixedBaseSourceSupport_subset {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀)) :
    matchingMixedBaseSourceSupport M S ⊆ S := by
  classical
  exact Finset.filter_subset _ _

@[simp] lemma mem_matchingMixedBaseSourceSupport_cube {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀)) (x : Fin n₁) :
    Sum.inl x ∈ matchingMixedBaseSourceSupport M S ↔ Sum.inl x ∈ S := by
  simp [matchingMixedBaseSourceSupport]

@[simp] lemma mem_matchingMixedBaseSourceSupport_left {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀)) (k : Fin n₀) :
    Sum.inr (M.left k) ∈ matchingMixedBaseSourceSupport M S ↔
      Sum.inr (M.left k) ∈ S := by
  simp [matchingMixedBaseSourceSupport]

lemma not_mem_matchingMixedBaseSourceSupport_right {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀)) (k : Fin n₀) :
    Sum.inr (M.right k) ∉ matchingMixedBaseSourceSupport M S := by
  simp [matchingMixedBaseSourceSupport, Fin.ne_of_lt (M.left_lt_right k), ne_comm]

@[simp] lemma mem_matchingMixedRightPairs_iff {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀)) (k : Fin n₀) :
    k ∈ matchingMixedRightPairs M S ↔ Sum.inr (M.right k) ∈ S := by
  simp [matchingMixedRightPairs]

lemma matchingMixedRightSourceImage_subset {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀))
    (U : Finset (Fin n₀)) (hU : U ⊆ matchingMixedRightPairs M S) :
    U.image (fun k => (Sum.inr (M.right k) : SourceVariable n₁ n₀)) ⊆ S := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
  exact (mem_matchingMixedRightPairs_iff M S k).mp (hU hk)

lemma matchingVariableMap_injOn_of_mixedCompatible {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (T : Finset (SourceVariable n₁ n₀))
    (hT : matchingMixedSupportCompatible M T) :
    Set.InjOn (matchingVariableMap (n₁ := n₁) M) T := by
  intro v hv w hw hmap
  cases v with
  | inl x =>
      cases w with
      | inl y =>
          cases hmap
          rfl
      | inr w =>
          cases hmap
  | inr v =>
      cases w with
      | inl y =>
          cases hmap
      | inr w =>
          have hpair : matchingPairIndex M v = matchingPairIndex M w := by
            simpa [matchingVariableMap] using hmap
          rcases matchingVertex_eq_left_or_right M v with hvleft | hvright
          · rcases matchingVertex_eq_left_or_right M w with hwleft | hwright
            · apply congrArg Sum.inr
              calc
                v = M.left (matchingPairIndex M v) := hvleft
                _ = M.left (matchingPairIndex M w) := by rw [hpair]
                _ = w := hwleft.symm
            · exfalso
              have hleft :
                  Sum.inr (M.left (matchingPairIndex M v)) ∈ T := by
                rw [← hvleft]
                exact hv
              have hright_eq :
                  M.right (matchingPairIndex M v) = w := by
                calc
                  M.right (matchingPairIndex M v) =
                      M.right (matchingPairIndex M w) := by rw [hpair]
                  _ = w := hwright.symm
              have hright : Sum.inr (M.right (matchingPairIndex M v)) ∈ T := by
                rw [hright_eq]
                exact hw
              exact (hT (matchingPairIndex M v) ⟨hleft, hright⟩).elim
          · rcases matchingVertex_eq_left_or_right M w with hwleft | hwright
            · exfalso
              have hleft_eq :
                  M.left (matchingPairIndex M v) = w := by
                calc
                  M.left (matchingPairIndex M v) =
                      M.left (matchingPairIndex M w) := by rw [hpair]
                  _ = w := hwleft.symm
              have hleft : Sum.inr (M.left (matchingPairIndex M v)) ∈ T := by
                rw [hleft_eq]
                exact hw
              have hright :
                  Sum.inr (M.right (matchingPairIndex M v)) ∈ T := by
                rw [← hvright]
                exact hv
              exact (hT (matchingPairIndex M v) ⟨hleft, hright⟩).elim
            · apply congrArg Sum.inr
              calc
                v = M.right (matchingPairIndex M v) := hvright
                _ = M.right (matchingPairIndex M w) := by rw [hpair]
                _ = w := hwright.symm

/-- The subset of `S` consisting of `matchingMixedBaseSourceSupport M S` together with the right
endpoints of the edges in `U`. It is used to bound the degree of the substituted monomials. -/
noncomputable def matchingMixedSelectedSourceSupport {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀))
    (U : Finset (Fin n₀)) : Finset (SourceVariable n₁ n₀) :=
  matchingMixedBaseSourceSupport M S ∪
    U.image (fun k => (Sum.inr (M.right k) : SourceVariable n₁ n₀))

lemma matchingMixedSelectedSourceSupport_subset {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀))
    (U : Finset (Fin n₀)) (hU : U ⊆ matchingMixedRightPairs M S) :
    matchingMixedSelectedSourceSupport M S U ⊆ S := by
  apply Finset.union_subset
  · exact matchingMixedBaseSourceSupport_subset M S
  · exact matchingMixedRightSourceImage_subset M S U hU

lemma matchingMixedSelectedSourceSupport_compatible {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀))
    (U : Finset (Fin n₀)) (hcompat : matchingMixedSupportCompatible M S)
    (hU : U ⊆ matchingMixedRightPairs M S) :
    matchingMixedSupportCompatible M (matchingMixedSelectedSourceSupport M S U) := by
  intro k hk
  apply hcompat k
  exact ⟨(matchingMixedSelectedSourceSupport_subset M S U hU) hk.1,
    (matchingMixedSelectedSourceSupport_subset M S U hU) hk.2⟩

lemma matchingMixedSelectedMappedSupport_eq {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀))
    (U : Finset (Fin n₀)) :
    (matchingMixedSelectedSourceSupport M S U).image
        (matchingVariableMap (n₁ := n₁) M) =
      (matchingMixedBaseSourceSupport M S).image
          (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr := by
  classical
  simp [matchingMixedSelectedSourceSupport, Finset.image_union,
    Finset.image_image]
  have hmap :
      (matchingVariableMap (n₁ := n₁) M) ∘
          (fun k => (Sum.inr (M.right k) : SourceVariable n₁ n₀)) =
        (fun k => (Sum.inr k : MatchingVariable n₁ n₀)) := by
    funext k
    simp
  rw [hmap]

lemma card_matchingMixedSubstituteSupport_le {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (S : Finset (SourceVariable n₁ n₀))
    (U : Finset (Fin n₀)) (hcompat : matchingMixedSupportCompatible M S)
    (hU : U ⊆ matchingMixedRightPairs M S) :
    ((matchingMixedBaseSourceSupport M S).image
        (matchingVariableMap (n₁ := n₁) M) ∪ U.image Sum.inr).card ≤ S.card := by
  let T := matchingMixedSelectedSourceSupport M S U
  have hTsub : T ⊆ S := matchingMixedSelectedSourceSupport_subset M S U hU
  have hTcompat : matchingMixedSupportCompatible M T :=
    matchingMixedSelectedSourceSupport_compatible M S U hcompat hU
  have hcard : (T.image (matchingVariableMap (n₁ := n₁) M)).card = T.card :=
    Finset.card_image_of_injOn (matchingVariableMap_injOn_of_mixedCompatible M T hTcompat)
  rw [← matchingMixedSelectedMappedSupport_eq M S U, hcard]
  exact Finset.card_le_card hTsub

/-- The mixed analogue of `matchingSubstituteTerm`: substitution of one monomial on
`SourceVariable n₁ n₀` along `M`. Cube variables are kept, left endpoints become the edge
variable `x_k` and right endpoints `1 - x_k`, expanded with signs; a monomial containing a whole
edge of `M` vanishes. -/
noncomputable def matchingMixedSubstituteTerm {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (t : G × Finset (SourceVariable n₁ n₀)) :
    List (G × Finset (MatchingVariable n₁ n₀)) := by
  classical
  let S := t.2
  let base := matchingMixedBaseSourceSupport M S
  let R := matchingMixedRightPairs M S
  exact if matchingMixedSupportCompatible M S then
    R.powerset.toList.map (fun U =>
      (matchingSignedCoefficient t.1 U,
        base.image (matchingVariableMap M) ∪ U.image Sum.inr))
  else
    []

/-- The polynomial on `MatchingVariable n₁ n₀` obtained by substituting each monomial of `p`
along `M` (`matchingMixedSubstituteTerm`). -/
noncomputable def matchingMixedSubstitutePolynomial {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G) :
    GroupPolynomial (MatchingVariable n₁ n₀) G :=
  ⟨p.terms.flatMap (matchingMixedSubstituteTerm M)⟩

lemma monomialEval_union_of_coordinate {X ι G : Type*} [AddCommGroup G]
    [DecidableEq ι] (coordinate : X → ι → Bool) (c : G)
    (L U : Finset ι) (x : X) :
    GroupPolynomial.monomialEval coordinate c (L ∪ U) x =
      if (∀ k ∈ L, coordinate x k = true) ∧
          (∀ k ∈ U, coordinate x k = true) then c else 0 := by
  have hall :
      (∀ k ∈ L ∪ U, coordinate x k = true) ↔
        (∀ k ∈ L, coordinate x k = true) ∧
          (∀ k ∈ U, coordinate x k = true) := by
    constructor
    · intro h
      exact ⟨fun k hk => h k (Finset.mem_union_left U hk),
        fun k hk => h k (Finset.mem_union_right L hk)⟩
    · rintro ⟨hL, hU⟩ k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact hL k hk
      · exact hU k hk
  simp only [GroupPolynomial.monomialEval, hall]

lemma sum_matchingMixedSignedPowerset_eval {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (L : Finset (MatchingVariable n₁ n₀)) (R : Finset (Fin n₀))
    (x : BooleanCube n₁) (b : BooleanCube n₀) (c : G) :
    (∑ U ∈ R.powerset,
      GroupPolynomial.monomialEval (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
        (matchingSignedCoefficient c U)
        (L ∪ U.image (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b)) =
      if (∀ v ∈ L,
            matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true) ∧
          (∀ k ∈ R, b k = false) then c else 0 := by
  classical
  induction R using Finset.induction_on with
  | empty =>
      simp [monomialEval_union_of_coordinate, matchingSignedCoefficient]
  | @insert a R ha ih =>
      rw [Finset.sum_powerset_insert ha]
      have hterm : ∀ U ∈ R.powerset,
          GroupPolynomial.monomialEval
              (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
              (matchingSignedCoefficient c (insert a U))
              (L ∪ (insert a U).image
                (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b) =
            if b a = true then
              -GroupPolynomial.monomialEval
                (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                (matchingSignedCoefficient c U)
                (L ∪ U.image (fun k => (Sum.inr k : MatchingVariable n₁ n₀)))
                (x, b)
            else 0 := by
        intro U hU
        have hUsub : U ⊆ R := Finset.mem_powerset.mp hU
        have haU : a ∉ U := by
          intro ha'
          exact ha (hUsub ha')
        have hsign := matchingSignedCoefficient_insert c a U haU
        have hIns :
            (∀ v ∈ (insert a U).image
                (fun k => (Sum.inr k : MatchingVariable n₁ n₀)),
              matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true) ↔
              (b a = true ∧
                ∀ v ∈ U.image (fun k =>
                  (Sum.inr k : MatchingVariable n₁ n₀)),
                  matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true) := by
          simp [matchingCoordinate, Finset.mem_image]
        by_cases hb : b a = true
        · rw [monomialEval_union_of_coordinate, monomialEval_union_of_coordinate]
          simp only [hIns]
          by_cases hA :
              (∀ v ∈ L,
                matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true) ∧
                (∀ v ∈ U.image (fun k =>
                  (Sum.inr k : MatchingVariable n₁ n₀)),
                  matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true)
          · have hfirst :
                (∀ v ∈ L,
                  matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true) ∧
                (b a = true ∧
                  ∀ v ∈ U.image (fun k =>
                    (Sum.inr k : MatchingVariable n₁ n₀)),
                    matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true) :=
              ⟨hA.1, hb, hA.2⟩
            rw [ite_eq_left hfirst, ite_eq_left hA, hsign]
            simp [hb]
          · have hfirst : ¬(
                (∀ v ∈ L,
                  matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true) ∧
                (b a = true ∧
                  ∀ v ∈ U.image (fun k =>
                    (Sum.inr k : MatchingVariable n₁ n₀)),
                    matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true)) := by
              intro h
              exact hA ⟨h.1, h.2.2⟩
            rw [ite_eq_right hfirst, ite_eq_right hA]
            simp [hb]
        · rw [monomialEval_union_of_coordinate]
          simp only [hIns]
          have hfirst : ¬(
              (∀ v ∈ L,
                matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true) ∧
              (b a = true ∧
                ∀ v ∈ U.image (fun k =>
                  (Sum.inr k : MatchingVariable n₁ n₀)),
                  matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) v = true)) := by
            intro h
            exact hb h.2.1
          rw [ite_eq_right hfirst]
          simp [hb]
      have hsecond :
          (∑ U ∈ R.powerset,
            GroupPolynomial.monomialEval
                (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                (matchingSignedCoefficient c (insert a U))
                (L ∪ (insert a U).image
                  (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b)) =
            if b a = true then
              -(∑ U ∈ R.powerset,
                GroupPolynomial.monomialEval
                  (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                  (matchingSignedCoefficient c U)
                  (L ∪ U.image
                    (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b))
            else 0 := by
        by_cases hb : b a = true
        · calc
            (∑ U ∈ R.powerset,
                GroupPolynomial.monomialEval
                  (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                  (matchingSignedCoefficient c (insert a U))
                  (L ∪ (insert a U).image
                    (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b)) =
                ∑ U ∈ R.powerset, -GroupPolynomial.monomialEval
                  (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                  (matchingSignedCoefficient c U)
                  (L ∪ U.image
                    (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b) := by
                    apply Finset.sum_congr rfl
                    intro U hU
                    simpa [hb] using hterm U hU
            _ = -(∑ U ∈ R.powerset,
                GroupPolynomial.monomialEval
                  (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                  (matchingSignedCoefficient c U)
                  (L ∪ U.image
                    (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b)) := by
                    simp
            _ = if b a = true then
                -(∑ U ∈ R.powerset,
                  GroupPolynomial.monomialEval
                    (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                    (matchingSignedCoefficient c U)
                    (L ∪ U.image
                      (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b))
              else 0 := by simp [hb]
        · calc
            (∑ U ∈ R.powerset,
                GroupPolynomial.monomialEval
                  (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                  (matchingSignedCoefficient c (insert a U))
                  (L ∪ (insert a U).image
                    (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b)) =
                ∑ _U ∈ R.powerset, (0 : G) := by
                    apply Finset.sum_congr rfl
                    intro U hU
                    simpa [hb] using hterm U hU
            _ = 0 := by simp
            _ = if b a = true then
                -(∑ U ∈ R.powerset,
                  GroupPolynomial.monomialEval
                    (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
                    (matchingSignedCoefficient c U)
                    (L ∪ U.image
                      (fun k => (Sum.inr k : MatchingVariable n₁ n₀))) (x, b))
              else 0 := by simp [hb]
      rw [hsecond, ih]
      by_cases hb : b a = true <;> simp [hb]

lemma matchingMixedBaseCoordinate_eq {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (x : BooleanCube n₁) (b : BooleanCube n₀)
    (S : Finset (SourceVariable n₁ n₀)) :
    ∀ v ∈ matchingMixedBaseSourceSupport M S,
      sourceCoordinate (x, matchingCompletion M b) v =
        matchingCoordinate (x, b) (matchingVariableMap M v) := by
  classical
  intro v hv
  cases v with
  | inl a =>
      rfl
  | inr v =>
      have hvfilter : Sum.inr v ∈ S.filter (fun w => match w with
          | Sum.inl _ => True
          | Sum.inr w => w = M.left (matchingPairIndex M w)) := by
        simpa [matchingMixedBaseSourceSupport] using hv
      have hleft : v = M.left (matchingPairIndex M v) :=
        (Finset.mem_filter.mp hvfilter).2
      rw [hleft]
      simp [sourceCoordinate, matchingCoordinate, matchingCompletion_mem_left_iff]

lemma matchingMixedSourceCondition_iff {n₁ n₀ : ℕ}
    (M : PerfectMatching n₀) (x : BooleanCube n₁) (b : BooleanCube n₀)
    (S : Finset (SourceVariable n₁ n₀)) :
    (∀ v ∈ S, sourceCoordinate (x, matchingCompletion M b) v = true) ↔
      (∀ v ∈ matchingMixedBaseSourceSupport M S,
        sourceCoordinate (x, matchingCompletion M b) v = true) ∧
        ∀ k ∈ matchingMixedRightPairs M S, b k = false := by
  constructor
  · intro h
    constructor
    · intro v hv
      exact h v (matchingMixedBaseSourceSupport_subset M S hv)
    · intro k hk
      have hv := h (Sum.inr (M.right k))
        ((mem_matchingMixedRightPairs_iff M S k).mp hk)
      have hmem : M.right k ∈ (matchingCompletion M b).1 := by
        simpa [sourceCoordinate] using hv
      exact (matchingCompletion_mem_right_iff M b k).mp hmem
  · rintro ⟨hbase, hright⟩ v hv
    cases v with
    | inl a =>
        apply hbase
        exact (mem_matchingMixedBaseSourceSupport_cube M S a).mpr hv
    | inr v =>
        rcases matchingVertex_eq_left_or_right M v with hleft | hright'
        · apply hbase
          rw [hleft]
          have hv' : Sum.inr (M.left (matchingPairIndex M v)) ∈ S := by
            rw [← hleft]
            exact hv
          exact (mem_matchingMixedBaseSourceSupport_left M S
            (matchingPairIndex M v)).mpr hv'
        · have hk : matchingPairIndex M v ∈ matchingMixedRightPairs M S := by
            apply (mem_matchingMixedRightPairs_iff M S _).mpr
            rw [← hright']
            exact hv
          have hb : b (matchingPairIndex M v) = false := hright _ hk
          rw [hright']
          have hmem : M.right (matchingPairIndex M v) ∈
              (matchingCompletion M b).1 :=
            (matchingCompletion_mem_right_iff M b _).mpr hb
          simpa [sourceCoordinate] using hmem

lemma eval_matchingMixedBaseSupport {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀) (x : BooleanCube n₁)
    (b : BooleanCube n₀) (c : G) (S : Finset (SourceVariable n₁ n₀)) :
    GroupPolynomial.monomialEval (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) c
        ((matchingMixedBaseSourceSupport M S).image
          (matchingVariableMap (n₁ := n₁) M)) (x, b) =
      GroupPolynomial.monomialEval sourceCoordinate c
        (matchingMixedBaseSourceSupport M S)
        (x, matchingCompletion M b) := by
  apply monomialEval_image_of_coord_eq
  exact matchingMixedBaseCoordinate_eq M x b S

lemma eval_matchingMixedSubstituteTerm_of_compatible {n₁ n₀ : ℕ}
    {G : Type*} [AddCommGroup G] (M : PerfectMatching n₀)
    (x : BooleanCube n₁) (b : BooleanCube n₀) (c : G)
    (S : Finset (SourceVariable n₁ n₀))
    (hcompat : matchingMixedSupportCompatible M S) :
    ((matchingMixedSubstituteTerm M (c, S)).map
      (fun t : G × Finset (MatchingVariable n₁ n₀) =>
        GroupPolynomial.monomialEval
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) t.1 t.2 (x, b))).sum =
      GroupPolynomial.monomialEval sourceCoordinate c S
        (x, matchingCompletion M b) := by
  classical
  let B := matchingMixedBaseSourceSupport M S
  let R := matchingMixedRightPairs M S
  let map := matchingVariableMap (n₁ := n₁) M
  let rightMap := fun k : Fin n₀ => (Sum.inr k : MatchingVariable n₁ n₀)
  have hsum :
      ((R.powerset.toList.map fun U =>
          (matchingSignedCoefficient c U, B.image map ∪ U.image rightMap)).map
        (fun t : G × Finset (MatchingVariable n₁ n₀) =>
          GroupPolynomial.monomialEval
            (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) t.1 t.2 (x, b))).sum =
        ∑ U ∈ R.powerset,
          GroupPolynomial.monomialEval
            (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
            (matchingSignedCoefficient c U) (B.image map ∪ U.image rightMap) (x, b) := by
    simp only [List.map_map]
    change
      (R.powerset.toList.map (fun U =>
        GroupPolynomial.monomialEval
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
          (matchingSignedCoefficient c U) (B.image map ∪ U.image rightMap) (x, b))).sum = _
    rw [← List.sum_toFinset
      (f := fun U => GroupPolynomial.monomialEval
        (matchingCoordinate (n₁ := n₁) (n₀ := n₀))
        (matchingSignedCoefficient c U) (B.image map ∪ U.image rightMap) (x, b))
      (Finset.nodup_toList R.powerset)]
    simp [B, R, map, rightMap]
  have hbasecond :
      (∀ v ∈ B, matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) (map v) = true) ↔
        (∀ v ∈ B, sourceCoordinate (x, matchingCompletion M b) v = true) := by
    constructor
    · intro h v hv
      rw [matchingMixedBaseCoordinate_eq M x b S v hv]
      exact h v hv
    · intro h v hv
      rw [← matchingMixedBaseCoordinate_eq M x b S v hv]
      exact h v hv
  have himagecond :
      (∀ w ∈ B.image map,
        matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) w = true) ↔
        (∀ v ∈ B,
          matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) (map v) = true) := by
    constructor
    · intro h v hv
      exact h (map v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    · intro h w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      exact h v hv
  have hcombined :
      ((∀ v ∈ B,
          matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) (map v) = true) ∧
        ∀ k ∈ R, b k = false) ↔
        (∀ v ∈ S, sourceCoordinate (x, matchingCompletion M b) v = true) := by
    calc
      ((∀ v ∈ B,
          matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) (map v) = true) ∧
        ∀ k ∈ R, b k = false) ↔
          ((∀ v ∈ B, sourceCoordinate (x, matchingCompletion M b) v = true) ∧
            ∀ k ∈ R, b k = false) := by rw [hbasecond]
      _ ↔ (∀ v ∈ S, sourceCoordinate (x, matchingCompletion M b) v = true) :=
        (matchingMixedSourceCondition_iff M x b S).symm
  simp only [matchingMixedSubstituteTerm, hcompat, ↓reduceIte]
  change
    ((R.powerset.toList.map fun U =>
        (matchingSignedCoefficient c U, B.image map ∪ U.image rightMap)).map
      (fun t : G × Finset (MatchingVariable n₁ n₀) =>
        GroupPolynomial.monomialEval
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) t.1 t.2 (x, b))).sum = _
  rw [hsum, sum_matchingMixedSignedPowerset_eval]
  simp only [GroupPolynomial.monomialEval]
  have hfinal :
      ((∀ w ∈ B.image map,
          matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) w = true) ∧
        ∀ k ∈ R, b k = false) ↔
        (∀ v ∈ S, sourceCoordinate (x, matchingCompletion M b) v = true) := by
    calc
      ((∀ w ∈ B.image map,
          matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) w = true) ∧
        ∀ k ∈ R, b k = false) ↔
          ((∀ v ∈ B,
            matchingCoordinate (n₁ := n₁) (n₀ := n₀) (x, b) (map v) = true) ∧
            ∀ k ∈ R, b k = false) := by rw [himagecond]
      _ ↔ (∀ v ∈ S, sourceCoordinate (x, matchingCompletion M b) v = true) :=
        hcombined
  simp only [hfinal]

lemma eval_matchingMixedSubstituteTerm_of_incompatible {n₁ n₀ : ℕ}
    {G : Type*} [AddCommGroup G] (M : PerfectMatching n₀)
    (x : BooleanCube n₁) (b : BooleanCube n₀) (c : G)
    (S : Finset (SourceVariable n₁ n₀))
    (hcompat : ¬matchingMixedSupportCompatible M S) :
    ((matchingMixedSubstituteTerm M (c, S)).map
      (fun t : G × Finset (MatchingVariable n₁ n₀) =>
        GroupPolynomial.monomialEval
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) t.1 t.2 (x, b))).sum =
      GroupPolynomial.monomialEval sourceCoordinate c S
        (x, matchingCompletion M b) := by
  classical
  have hpair : ∃ k, Sum.inr (M.left k) ∈ S ∧ Sum.inr (M.right k) ∈ S := by
    by_contra hnone
    apply hcompat
    intro k hk
    apply hnone
    exact ⟨k, hk⟩
  obtain ⟨k, hleft, hright⟩ := hpair
  have hsource : ¬(∀ v ∈ S,
      sourceCoordinate (x, matchingCompletion M b) v = true) := by
    intro h
    have hleft' := h (Sum.inr (M.left k)) hleft
    have hright' := h (Sum.inr (M.right k)) hright
    have hleftmem : M.left k ∈ (matchingCompletion M b).1 := by
      simpa [sourceCoordinate] using hleft'
    have hrightmem : M.right k ∈ (matchingCompletion M b).1 := by
      simpa [sourceCoordinate] using hright'
    have htrue := (matchingCompletion_mem_left_iff M b k).mp hleftmem
    have hfalse := (matchingCompletion_mem_right_iff M b k).mp hrightmem
    simp [htrue] at hfalse
  simp only [matchingMixedSubstituteTerm, hcompat, ↓reduceIte,
    List.map_nil, List.sum_nil]
  unfold GroupPolynomial.monomialEval
  rw [ite_eq_right hsource]

lemma eval_matchingMixedSubstituteTerm {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀) (x : BooleanCube n₁)
    (b : BooleanCube n₀) (c : G) (S : Finset (SourceVariable n₁ n₀)) :
    ((matchingMixedSubstituteTerm M (c, S)).map
      (fun t : G × Finset (MatchingVariable n₁ n₀) =>
        GroupPolynomial.monomialEval
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) t.1 t.2 (x, b))).sum =
      GroupPolynomial.monomialEval sourceCoordinate c S
        (x, matchingCompletion M b) := by
  by_cases hcompat : matchingMixedSupportCompatible M S
  · exact eval_matchingMixedSubstituteTerm_of_compatible M x b c S hcompat
  · exact eval_matchingMixedSubstituteTerm_of_incompatible M x b c S hcompat

lemma hasDegreeAtMost_matchingMixedSubstitutePolynomial
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    (matchingMixedSubstitutePolynomial M p).HasDegreeAtMost d := by
  intro t ht
  change t ∈ p.terms.flatMap (matchingMixedSubstituteTerm M) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have hu_deg : u.2.card ≤ d := hp u hu
  rcases u with ⟨c, S⟩
  dsimp [matchingMixedSubstituteTerm] at htu
  by_cases hcompat : matchingMixedSupportCompatible M S
  · simp only [hcompat, ↓reduceIte] at htu
    rcases List.mem_map.mp htu with ⟨U, hUlist, rfl⟩
    have hU : U ∈ (matchingMixedRightPairs M S).powerset :=
      Finset.mem_toList.mp hUlist
    have hUsub : U ⊆ matchingMixedRightPairs M S := Finset.mem_powerset.mp hU
    exact (card_matchingMixedSubstituteSupport_le M S U hcompat hUsub).trans hu_deg
  · simp only [hcompat, ↓reduceIte] at htu
    simp at htu

lemma eval_matchingMixedSubstitutePolynomial {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (x : BooleanCube n₁) (b : BooleanCube n₀) :
    GroupPolynomial.eval (matchingMixedSubstitutePolynomial M p)
        (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) (x, b) =
      GroupPolynomial.eval p sourceCoordinate
        (x, matchingCompletion M b) := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.flatMap (matchingMixedSubstituteTerm M)).map
          (fun t : G × Finset (MatchingVariable n₁ n₀) =>
            GroupPolynomial.monomialEval
              (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) t.1 t.2 (x, b))).sum =
          (terms.map (fun t : G × Finset (SourceVariable n₁ n₀) =>
            GroupPolynomial.monomialEval sourceCoordinate t.1 t.2
              (x, matchingCompletion M b))).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp [List.flatMap_cons, ih]
          simpa using eval_matchingMixedSubstituteTerm M x b t.1 t.2

/-- Restriction along a matching preserves degree on the mixed domain: if `f` on
`BooleanCube n₁ × Slice (2 * n₀) n₀` is represented by a polynomial of degree at most `d`, then
`(x, b) ↦ f x (matchingCompletion M b)` is a degree-`d` polynomial on
`BooleanCube n₁ × BooleanCube n₀`. -/
theorem isPolynomialOfDegreeAtMost_matchingRestriction_mixed
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d)
    (hrepr : ∀ z : BooleanCube n₁ × Slice (2 * n₀) n₀,
      GroupPolynomial.eval p sourceCoordinate z = f z.1 z.2) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost
      (matchingCoordinate (n₁ := n₁) (n₀ := n₀)) d
      (fun z : BooleanCube n₁ × BooleanCube n₀ =>
        matchingRestriction M f z.1 z.2) := by
  refine ⟨matchingMixedSubstitutePolynomial M p,
    hasDegreeAtMost_matchingMixedSubstitutePolynomial M p hp, ?_⟩
  intro z
  rw [eval_matchingMixedSubstitutePolynomial M p z.1 z.2]
  exact hrepr (z.1, matchingCompletion M z.2)

end Slice.LowDegreeTest
