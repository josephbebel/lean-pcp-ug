import Slice.LowDegreeTest.Section4.ErrorProbability

/-!
# TR26-152 Proposition 4.2: robust characterization of low degree

Proposition 4.2: for `f` on `{0,1}^n₁ × Slice (2 n₀) n₀` with `d ≥ 1` and `n₀ ≥ d + 1`, some perfect
matching `M` has `δ_d(f^(M)) ≥ min(δ_d(f), 2^(-(d+3)))` (`proposition42`). The file defines
the distances `matchingRestrictionDistance` and `mixedFunctionDistance` as minimal normalized
error counts and relates them to closeness.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Some polynomial of degree at most `d` in the matching variables has a matching error set
along `M` with exactly `k` points. -/
def matchingRestrictionHasErrorCard
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (k : ℕ) : Prop :=
  ∃ p : GroupPolynomial (MatchingVariable n₁ n₀) G,
    p.HasDegreeAtMost d ∧ (matchingErrorSet M f p).card = k

lemma matchingRestrictionHasErrorCard_exists
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    ∃ k, matchingRestrictionHasErrorCard (d := d) M f k := by
  let p₀ : GroupPolynomial (MatchingVariable n₁ n₀) G := ⟨[]⟩
  refine ⟨(matchingErrorSet M f p₀).card, p₀, ?_, rfl⟩
  intro t ht
  dsimp [p₀] at ht
  exact False.elim (by simp at ht)

/-- The least size of the matching error set along `M` of a polynomial of degree at most `d`:
the unnormalized distance of the restriction `f^(M)` to degree `d`. -/
noncomputable def matchingRestrictionErrorCard
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) : ℕ :=
  Nat.find (matchingRestrictionHasErrorCard_exists (d := d) M f)

lemma matchingRestrictionErrorCard_spec
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    matchingRestrictionHasErrorCard (d := d) M f
      (matchingRestrictionErrorCard (d := d) M f) :=
  Nat.find_spec (matchingRestrictionHasErrorCard_exists (d := d) M f)

lemma matchingRestrictionErrorCard_min
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    {p : GroupPolynomial (MatchingVariable n₁ n₀) G}
    (hp : p.HasDegreeAtMost d) :
    matchingRestrictionErrorCard (d := d) M f ≤
      (matchingErrorSet M f p).card := by
  apply Nat.find_min' (matchingRestrictionHasErrorCard_exists (d := d) M f)
  exact ⟨p, hp, rfl⟩

/-- The distance `δ_d(f^(M))` of the restriction of `f` along `M` to degree `d`: the least error
count `matchingRestrictionErrorCard`, normalized by the size `2^(n₁ + n₀)` of the cube. -/
def matchingRestrictionDistance
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) : ℚ :=
  (matchingRestrictionErrorCard (d := d) M f : ℚ) /
    (2 : ℚ) ^ (n₁ + n₀)

/-- Some function of degree at most `d` on `BooleanCube n₁ × Slice (2 * n₀) n₀` differs from `f`
on exactly `k` points. -/
def mixedFunctionHasErrorCard
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (k : ℕ) : Prop :=
  ∃ F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G,
    GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d
      (fun z => F z) ∧ (globalErrorSet f F).card = k

lemma mixedFunctionHasErrorCard_exists
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    ∃ k, mixedFunctionHasErrorCard (d := d) f k := by
  let p₀ : GroupPolynomial (SourceVariable n₁ n₀) G := ⟨[]⟩
  let F₀ : BooleanCube n₁ × Slice (2 * n₀) n₀ → G := fun _ => 0
  refine ⟨(globalErrorSet f F₀).card, F₀, ?_, rfl⟩
  refine ⟨p₀, ?_, ?_⟩
  · intro t ht
    dsimp [p₀] at ht
    exact False.elim (by simp at ht)
  · intro z
    simp [F₀, p₀, GroupPolynomial.eval]

/-- The least number of points on which a function of degree at most `d` on
`BooleanCube n₁ × Slice (2 * n₀) n₀` differs from `f`. -/
noncomputable def mixedFunctionErrorCard
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) : ℕ :=
  Nat.find (mixedFunctionHasErrorCard_exists (d := d) f)

lemma mixedFunctionErrorCard_spec
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    mixedFunctionHasErrorCard (d := d) f
      (mixedFunctionErrorCard (d := d) f) :=
  Nat.find_spec (mixedFunctionHasErrorCard_exists (d := d) f)

lemma mixedFunctionErrorCard_min
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    {F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G}
    (hF : GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d
      (fun z => F z)) :
    mixedFunctionErrorCard (d := d) f ≤
      (globalErrorSet f F).card := by
  apply Nat.find_min' (mixedFunctionHasErrorCard_exists (d := d) f)
  exact ⟨F, hF, rfl⟩

/-- The distance `δ_d(f)` of `f` to degree `d`: the least error count `mixedFunctionErrorCard`,
normalized by the size of `BooleanCube n₁ × Slice (2 * n₀) n₀`. -/
def mixedFunctionDistance
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) : ℚ :=
  (mixedFunctionErrorCard (d := d) f : ℚ) /
    (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℚ)

/-- `f` is `δ`-close to degree `d`: some function of degree at most `d` on
`BooleanCube n₁ × Slice (2 * n₀) n₀` differs from it on at most a `δ` fraction of the points. -/
def mixedFunctionClose
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (d : ℕ) (δ : ℚ) : Prop :=
  ∃ F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G,
    GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d
      (fun z => F z) ∧
    ((globalErrorSet f F).card : ℚ) ≤
      δ * (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℚ)

lemma mixedDomain_card_pos
    {n₁ n₀ : ℕ} :
    0 < Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) := by
  obtain ⟨M⟩ := perfectMatching_nonempty n₀
  apply Fintype.card_pos_iff.mpr
  exact ⟨(fun _ => false, matchingCompletion M (fun _ => false))⟩

/-- Closeness of the matching restriction is the bound `δ_d(f^(M)) ≤ δ`. -/
theorem matchingRestrictionClose_iff_distance_le
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (δ : ℚ) :
    matchingRestrictionClose M f d δ ↔
      matchingRestrictionDistance (d := d) M f ≤ δ := by
  have hden : (0 : ℚ) < (2 : ℚ) ^ (n₁ + n₀) := by positivity
  constructor
  · rintro ⟨p, hp, herror⟩
    apply (div_le_iff₀ hden).mpr
    calc
      (matchingRestrictionErrorCard (d := d) M f : ℚ) ≤
          ((matchingErrorSet M f p).card : ℚ) := by
        exact_mod_cast matchingRestrictionErrorCard_min M f hp
      _ ≤ δ * (2 : ℚ) ^ (n₁ + n₀) := herror
  · intro hdist
    rcases matchingRestrictionErrorCard_spec M f with ⟨p, hp, hcard⟩
    refine ⟨p, hp, ?_⟩
    have hcard' :
        ((matchingErrorSet M f p).card : ℚ) =
          (matchingRestrictionErrorCard (d := d) M f : ℚ) := by
      exact_mod_cast hcard
    rw [hcard']
    exact (div_le_iff₀ hden).mp hdist

/-- Closeness of `f` to degree `d` is the bound `δ_d(f) ≤ δ`. -/
theorem mixedFunctionClose_iff_distance_le
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (δ : ℚ) :
    mixedFunctionClose f d δ ↔
      mixedFunctionDistance (d := d) f ≤ δ := by
  have hden : (0 : ℚ) <
      Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) := by
    exact_mod_cast mixedDomain_card_pos (n₁ := n₁) (n₀ := n₀)
  constructor
  · rintro ⟨F, hF, herror⟩
    apply (div_le_iff₀ hden).mpr
    calc
      (mixedFunctionErrorCard (d := d) f : ℚ) ≤
          ((globalErrorSet f F).card : ℚ) := by
        exact_mod_cast mixedFunctionErrorCard_min f hF
      _ ≤ δ *
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℚ) := herror
  · intro hdist
    rcases mixedFunctionErrorCard_spec f with ⟨F, hF, hcard⟩
    refine ⟨F, hF, ?_⟩
    have hcard' :
        ((globalErrorSet f F).card : ℚ) =
          (mixedFunctionErrorCard (d := d) f : ℚ) := by
      exact_mod_cast hcard
    rw [hcard']
    exact (div_le_iff₀ hden).mp hdist

lemma globalError_eventProb_eq_card_div
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G) :
    Probability.eventProb (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
      z ∈ globalErrorSet f F) =
      ((globalErrorSet f F).card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by
  classical
  unfold Probability.eventProb Probability.avg
  simp [globalErrorSet, Finset.card_filter]

/-- Proposition 4.2 of TR26-152 in contrapositive form, stated with error counts: if
`2 ≤ n₀`, `1 ≤ d`, `d + 1 ≤ n₀`, `δ ≤ 2^-(d + 3)` and every matching restriction of `f` is
`δ`-close to degree `d`, then `f` is `δ`-close to degree `d`. -/
theorem proposition42_distance_contrapositive_card
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (δ : ℚ) (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (hclose : ∀ M : PerfectMatching n₀,
      matchingRestrictionClose M f d δ) :
    mixedFunctionClose f d δ := by
  obtain ⟨F, hF, hprob⟩ :=
    proposition42_distance_contrapositive hn hd hnd f δ hδ hclose
  refine ⟨F, hF, ?_⟩
  rw [globalError_eventProb_eq_card_div] at hprob
  obtain ⟨M⟩ := perfectMatching_nonempty n₀
  have hDomainNonempty : Nonempty (BooleanCube n₁ × Slice (2 * n₀) n₀) :=
    ⟨(fun _ => false, matchingCompletion M (fun _ => false))⟩
  have hden : (0 : ℝ) <
      (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hDomainNonempty)
  have hcardR :
      ((globalErrorSet f F).card : ℝ) ≤
        (δ : ℝ) *
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by
    exact (div_le_iff₀ hden).mp hprob
  exact_mod_cast hcardR

/-- Proposition 4.2 of TR26-152. For `2 ≤ n₀`, `1 ≤ d` and `d + 1 ≤ n₀`, some perfect matching
`M` satisfies `min(δ_d(f), 2^-(d + 3)) ≤ δ_d(f^(M))`. -/
theorem proposition42
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    ∃ M : PerfectMatching n₀,
      min (mixedFunctionDistance (d := d) f)
          ((1 / 2 : ℚ) ^ (d + 3)) ≤
        matchingRestrictionDistance (d := d) M f := by
  classical
  have hMatchingNonempty : Nonempty (PerfectMatching n₀) :=
    perfectMatching_nonempty n₀
  let S : Finset (PerfectMatching n₀) := Finset.univ
  have hS : S.Nonempty := by
    obtain ⟨M⟩ := hMatchingNonempty
    exact ⟨M, Finset.mem_univ M⟩
  let D : Finset ℚ :=
    S.image (fun M => matchingRestrictionDistance (d := d) M f)
  have hD : D.Nonempty := hS.image _
  let δmax : ℚ := D.max' hD
  have hδmem : δmax ∈ D := Finset.max'_mem D hD
  rcases Finset.mem_image.mp hδmem with ⟨Mmax, hMmax, hMmaxeq⟩
  have hmax (M : PerfectMatching n₀) :
      matchingRestrictionDistance (d := d) M f ≤ δmax := by
    apply Finset.le_max' D
    exact Finset.mem_image.mpr ⟨M, by simp [S], rfl⟩
  by_contra hnot
  have hnotM (M : PerfectMatching n₀) :
      ¬ min (mixedFunctionDistance (d := d) f)
            ((1 / 2 : ℚ) ^ (d + 3)) ≤
        matchingRestrictionDistance (d := d) M f := by
    intro hM
    exact hnot ⟨M, hM⟩
  have hlt :
      δmax <
        min (mixedFunctionDistance (d := d) f)
          ((1 / 2 : ℚ) ^ (d + 3)) := by
    rw [← hMmaxeq]
    exact lt_of_not_ge (hnotM Mmax)
  have hδmax : δmax ≤ (1 / 2 : ℚ) ^ (d + 3) := by
    calc
      δmax ≤ min (mixedFunctionDistance (d := d) f)
          ((1 / 2 : ℚ) ^ (d + 3)) := le_of_lt hlt
      _ ≤ (1 / 2 : ℚ) ^ (d + 3) := min_le_right _ _
  have hclose : ∀ M : PerfectMatching n₀,
      matchingRestrictionClose M f d δmax := by
    intro M
    apply (matchingRestrictionClose_iff_distance_le M f δmax).mpr
    exact hmax M
  have hglobal := proposition42_distance_contrapositive_card
    hn hd hnd f δmax hδmax hclose
  have hglobalDist :
      mixedFunctionDistance (d := d) f ≤ δmax :=
    (mixedFunctionClose_iff_distance_le f δmax).mp hglobal
  have hglobalMin :
      min (mixedFunctionDistance (d := d) f)
          ((1 / 2 : ℚ) ^ (d + 3)) ≤
        mixedFunctionDistance (d := d) f := min_le_left _ _
  exact (not_lt_of_ge (hglobalMin.trans hglobalDist)) hlt

end
end Slice.LowDegreeTest
