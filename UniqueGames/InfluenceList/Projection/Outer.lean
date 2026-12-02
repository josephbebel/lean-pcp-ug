import UniqueGames.InfluenceList.Local

/-!
# Projection Label Cover with bounded multiplicity

This file defines projection Label Cover instances on a single label set
(`BoundedMultiplicityProjectionOuter R D`): a finite graph whose edges carry maps
`Fin R → Fin R` with fibres of size at most `D`, so the constraints are many-to-one rather than
permutations. For q-ary long-code partitions at the endpoints of an edge, it proves the
thresholding bound used in influence-list decoding: if the thresholded influence-score lists
contain no pair `(i, π i)`, the score overlap `∑ᵢ score₀(i) · score₁(π i)` is at most
`θ B₀ + θ D B₁`, where `B₀`, `B₁` bound the total scores. This step uses only the multiplicity bound, not the noise distribution of the
projection test.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The thresholded influence-score lists of `h0` and `h1` are compatible along `π`: some `i` has
score at least `θ` in `h0` and `π i` has score at least `θ` in `h1`. -/
def longCodeProjectionScoreListsCompatible
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ) (π : Fin R → Fin R)
    (h0 h1 : LongCodeInfluencePartition q R) : Prop :=
  ∃ i : Fin R,
    i ∈ longCodeInfluenceScoreList (q := q) (R := R) L θ h0 ∧
      π i ∈ longCodeInfluenceScoreList (q := q) (R := R) L θ h1

instance instDecidable_longCodeProjectionScoreListsCompatible
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ) (π : Fin R → Fin R)
    (h0 h1 : LongCodeInfluencePartition q R) :
    Decidable
      (longCodeProjectionScoreListsCompatible (q := q) (R := R) L θ π h0 h1) := by
  classical
  unfold longCodeProjectionScoreListsCompatible
  infer_instance

/-- The overlap `∑ᵢ score_{h0}(i) · score_{h1}(π i)` of the degree-`L` influence scores along `π`.
-/
def longCodeProjectionInfluenceScoreOverlap
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Fin R → Fin R)
    (h0 h1 : LongCodeInfluencePartition q R) : ℝ :=
  ∑ i : Fin R,
    longCodeInfluenceScore (q := q) (R := R) L h0 i *
      longCodeInfluenceScore (q := q) (R := R) L h1 (π i)

/-- Score-overlap nonnegativity for projection edges. -/
theorem longCodeProjectionInfluenceScoreOverlap_nonneg
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Fin R → Fin R)
    (h0 h1 : LongCodeInfluencePartition q R) :
    0 ≤ longCodeProjectionInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 := by
  unfold longCodeProjectionInfluenceScoreOverlap
  exact Finset.sum_nonneg fun i _hi =>
    mul_nonneg
      (longCodeInfluenceScore_nonneg (q := q) (R := R) L h0 i)
      (longCodeInfluenceScore_nonneg (q := q) (R := R) L h1 (π i))

/--
If every fibre of `π : Fin R → Fin R` has at most `D` elements and `w ≥ 0`, then
`∑ᵢ w (π i) ≤ D · ∑ⱼ w j`.
-/
theorem sum_comp_projection_le_multiplicity_mul_sum
    {R D : ℕ} [NeZero R] (π : Fin R → Fin R)
    (hmult :
      ∀ j : Fin R,
        (Finset.univ.filter fun i : Fin R => π i = j).card ≤ D)
    (score : Fin R → ℝ) (hscore : ∀ j, 0 ≤ score j) :
    (∑ i : Fin R, score (π i)) ≤ (D : ℝ) * ∑ j : Fin R, score j := by
  classical
  have hfiber :
      (∑ i : Fin R, score (π i))
        =
      ∑ j : Fin R,
        (Finset.univ.filter (fun i : Fin R => π i = j)).sum (fun _ => score j) := by
    simpa using
      (Finset.sum_fiberwise' (s := (Finset.univ : Finset (Fin R)))
        (g := π) (f := score)).symm
  have hinner :
      ∀ j : Fin R,
        (Finset.univ.filter (fun i : Fin R => π i = j)).sum (fun _ => score j)
          ≤
        (D : ℝ) * score j := by
    intro j
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult j) (hscore j)
  calc
    (∑ i : Fin R, score (π i))
        =
      ∑ j : Fin R,
        (Finset.univ.filter (fun i : Fin R => π i = j)).sum (fun _ => score j) := hfiber
    _ ≤ ∑ j : Fin R, (D : ℝ) * score j := by
      exact Finset.sum_le_sum fun j _hj => hinner j
    _ = (D : ℝ) * ∑ j : Fin R, score j := by
      rw [Finset.mul_sum]

/-- If the score lists are incompatible along `π`, then for every `i` either `score_{h0}(i) < θ` or
`score_{h1}(π i) < θ`. -/
theorem projection_score_disjoint_or_of_not_compatible
    {q R : ℕ} [NeZero q] (L : ℕ) {θ : ℝ}
    (π : Fin R → Fin R)
    (h0 h1 : LongCodeInfluencePartition q R)
    (hno :
      ¬ longCodeProjectionScoreListsCompatible (q := q) (R := R) L θ π h0 h1)
    (i : Fin R) :
    longCodeInfluenceScore (q := q) (R := R) L h0 i < θ ∨
      longCodeInfluenceScore (q := q) (R := R) L h1 (π i) < θ := by
  classical
  by_cases h0big : θ ≤ longCodeInfluenceScore (q := q) (R := R) L h0 i
  · right
    by_contra h1not
    have h1big : θ ≤ longCodeInfluenceScore (q := q) (R := R) L h1 (π i) :=
      not_lt.mp h1not
    apply hno
    refine ⟨i, ?_, ?_⟩
    · simp [longCodeInfluenceScoreList, h0big]
    · simp [longCodeInfluenceScoreList, h1big]
  · left
    exact not_le.mp h0big

/--
If the score lists of `h0` and `h1` are incompatible along `π`, the fibres of `π` have size at most
`D`, and the total scores are at most `B0` and `B1`, then the score overlap is at most
`θ B0 + θ D B1`.
-/
theorem longCodeProjectionInfluenceScoreOverlap_le_threshold_mul_mass_of_no_compatible
    {q R D : ℕ} [NeZero q] [NeZero R] (L : ℕ) {θ B0 B1 : ℝ}
    (hθ : 0 < θ) (π : Fin R → Fin R)
    (hmult :
      ∀ j : Fin R,
        (Finset.univ.filter fun i : Fin R => π i = j).card ≤ D)
    (h0 h1 : LongCodeInfluencePartition q R)
    (hmass0 :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h0 i) ≤ B0)
    (hmass1 :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h1 i) ≤ B1)
    (hno :
      ¬ longCodeProjectionScoreListsCompatible (q := q) (R := R) L θ π h0 h1) :
    longCodeProjectionInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
      ≤ θ * B0 + θ * ((D : ℝ) * B1) := by
  classical
  let score0 : Fin R → ℝ :=
    fun i => longCodeInfluenceScore (q := q) (R := R) L h0 i
  let score1 : Fin R → ℝ :=
    fun i => longCodeInfluenceScore (q := q) (R := R) L h1 i
  have hpoint : ∀ i : Fin R,
      score0 i * score1 (π i) ≤ θ * score0 i + θ * score1 (π i) := by
    intro i
    have hs0 : 0 ≤ score0 i :=
      longCodeInfluenceScore_nonneg (q := q) (R := R) L h0 i
    have hs1 : 0 ≤ score1 (π i) :=
      longCodeInfluenceScore_nonneg (q := q) (R := R) L h1 (π i)
    by_cases h0big : θ ≤ score0 i
    · have h1not : ¬ θ ≤ score1 (π i) := by
        intro h1big
        apply hno
        refine ⟨i, ?_, ?_⟩
        · simp [longCodeInfluenceScoreList, score0, h0big]
        · simp [longCodeInfluenceScoreList, score1, h1big]
      have hs1le : score1 (π i) ≤ θ := le_of_not_ge h1not
      have hprod_le : score0 i * score1 (π i) ≤ score0 i * θ :=
        mul_le_mul_of_nonneg_left hs1le hs0
      have hextra : 0 ≤ θ * score0 i := mul_nonneg (le_of_lt hθ) hs0
      nlinarith
    · have hs0le : score0 i ≤ θ := le_of_not_ge h0big
      have hprod_le : score0 i * score1 (π i) ≤ θ * score1 (π i) :=
        mul_le_mul_of_nonneg_right hs0le hs1
      have hextra : 0 ≤ θ * score1 (π i) := mul_nonneg (le_of_lt hθ) hs1
      nlinarith
  have hsum_point :
      (∑ i : Fin R, score0 i * score1 (π i))
        ≤
      ∑ i : Fin R, (θ * score0 i + θ * score1 (π i)) := by
    exact Finset.sum_le_sum fun i _hi => hpoint i
  have hsum_rewrite :
      (∑ i : Fin R, (θ * score0 i + θ * score1 (π i)))
        =
      θ * (∑ i : Fin R, score0 i) +
        θ * (∑ i : Fin R, score1 (π i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmass0' : (∑ i : Fin R, score0 i) ≤ B0 := by
    simpa [score0] using hmass0
  have hmass1' : (∑ i : Fin R, score1 i) ≤ B1 := by
    simpa [score1] using hmass1
  have hcomp :
      (∑ i : Fin R, score1 (π i)) ≤ (D : ℝ) * ∑ j : Fin R, score1 j := by
    exact sum_comp_projection_le_multiplicity_mul_sum
      (R := R) (D := D) π hmult score1
      (fun j => longCodeInfluenceScore_nonneg (q := q) (R := R) L h1 j)
  have hcomp_mass :
      (∑ i : Fin R, score1 (π i)) ≤ (D : ℝ) * B1 := by
    exact le_trans hcomp
      (mul_le_mul_of_nonneg_left hmass1' (by positivity))
  unfold longCodeProjectionInfluenceScoreOverlap
  change (∑ i : Fin R, score0 i * score1 (π i)) ≤ θ * B0 + θ * ((D : ℝ) * B1)
  calc
    (∑ i : Fin R, score0 i * score1 (π i))
        ≤ ∑ i : Fin R, (θ * score0 i + θ * score1 (π i)) := hsum_point
    _ = θ * (∑ i : Fin R, score0 i) +
          θ * (∑ i : Fin R, score1 (π i)) := hsum_rewrite
    _ ≤ θ * B0 + θ * ((D : ℝ) * B1) := by
      nlinarith [hmass0', hcomp_mass, le_of_lt hθ]

/-- With a common bound `B` on both total scores, the overlap of incompatible score lists is at
most `θ (1 + D) B`. -/
theorem longCodeProjectionInfluenceScoreOverlap_le_one_add_multiplicity_mul_mass_mul_threshold
    {q R D : ℕ} [NeZero q] [NeZero R] (L : ℕ) {θ B : ℝ}
    (hθ : 0 < θ) (π : Fin R → Fin R)
    (hmult :
      ∀ j : Fin R,
        (Finset.univ.filter fun i : Fin R => π i = j).card ≤ D)
    (h0 h1 : LongCodeInfluencePartition q R)
    (hmass0 :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h0 i) ≤ B)
    (hmass1 :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h1 i) ≤ B)
    (hno :
      ¬ longCodeProjectionScoreListsCompatible (q := q) (R := R) L θ π h0 h1) :
    longCodeProjectionInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
      ≤ θ * ((1 + (D : ℝ)) * B) := by
  have h :=
    longCodeProjectionInfluenceScoreOverlap_le_threshold_mul_mass_of_no_compatible
      (q := q) (R := R) (D := D) L hθ π hmult h0 h1 hmass0 hmass1 hno
  nlinarith

/--
A finite projection Label Cover instance on the label set `Fin R`: vertices `V`, a nonempty finite
set of edges `E` with endpoints `source e`, `target e`, and on each edge a map
`proj e : Fin R → Fin R` all of whose fibres have at most `D` elements.
-/
structure BoundedMultiplicityProjectionOuter (R D : ℕ) [NeZero R] where
  V : Type*
  E : Type*
  vFintype : Fintype V
  eFintype : Fintype E
  eNonempty : Nonempty E
  source : E → V
  target : E → V
  proj : E → Fin R → Fin R
  multiplicity :
    ∀ e : E, ∀ j : Fin R,
      (Finset.univ.filter fun i : Fin R => proj e i = j).card ≤ D

attribute [instance] BoundedMultiplicityProjectionOuter.vFintype
attribute [instance] BoundedMultiplicityProjectionOuter.eFintype
attribute [instance] BoundedMultiplicityProjectionOuter.eNonempty

namespace BoundedMultiplicityProjectionOuter

variable {R D : ℕ} [NeZero R] (G : BoundedMultiplicityProjectionOuter R D)

/-- The edge `e` is satisfied by the label lists `L`: some `i ∈ L (source e)` has
`proj e i ∈ L (target e)`. -/
def listSatisfied (L : G.V → Finset (Fin R)) (e : G.E) : Prop :=
  ∃ i : Fin R, i ∈ L (G.source e) ∧ G.proj e i ∈ L (G.target e)

/-- The fraction of edges satisfied by the label lists `L`. -/
def listValue (L : G.V → Finset (Fin R)) : ℝ := by
  classical
  exact Probability.avg fun e : G.E => if G.listSatisfied L e then 1 else 0

/-- List soundness: every assignment of lists of at most `N` labels satisfies at most a `ν`
fraction of the edges. -/
def ListSound (N : ℕ) (ν : ℝ) : Prop :=
  ∀ L : G.V → Finset (Fin R),
    (∀ v, (L v).card ≤ N) →
      G.listValue L ≤ ν

/-- An assignment of a q-ary long-code partition (nonnegative, summing to one, with balanced
means `1 / q`) to every vertex. -/
structure VertexPartitionFamily (q : ℕ) [NeZero q] where
  table : G.V → LongCodeInfluencePartition q R
  nonneg : ∀ v, LongCodeInfluencePartitionNonneg (table v)
  sumsToOne : ∀ v, LongCodeInfluencePartitionSumsToOne (table v)
  balanced : ∀ v, LongCodeInfluencePartitionBalanced (table v)

/-- The labels of `v` whose degree-`Ldeg` influence score in `P.table v` is at least `θ`. -/
def decodedScoreLists
    {q : ℕ} [NeZero q] (Ldeg : ℕ) (θ : ℝ)
    (P : G.VertexPartitionFamily q) (v : G.V) : Finset (Fin R) :=
  longCodeInfluenceScoreList (q := q) (R := R) Ldeg θ (P.table v)

/-- Each decoded list has at most `N` elements when `Ldeg (1 - 1/q) / θ ≤ N`. -/
theorem decodedScoreLists_card_le
    {q : ℕ} [NeZero q] (Ldeg : ℕ) {θ : ℝ} {N : ℕ}
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (v : G.V) :
    ((G.decodedScoreLists (q := q) Ldeg θ P v).card) ≤ N := by
  have hcard_real :
      ((G.decodedScoreLists (q := q) Ldeg θ P v).card : ℝ)
        ≤
      ((Ldeg : ℝ) * (1 - 1 / q)) / θ := by
    exact longCodeInfluenceScoreList_card_le_of_partition
      (q := q) (R := R) Ldeg θ hθ
      (P.nonneg v) (P.sumsToOne v) (P.balanced v)
  have hcard_real_N :
      ((G.decodedScoreLists (q := q) Ldeg θ P v).card : ℝ) ≤ (N : ℝ) :=
    le_trans hcard_real hN
  exact_mod_cast hcard_real_N

/-- The decoded score lists satisfy the edge `e` if and only if the endpoint score lists are
compatible along `proj e`. -/
theorem listSatisfied_decodedScoreLists_iff
    {q : ℕ} [NeZero q] (Ldeg : ℕ) (θ : ℝ)
    (P : G.VertexPartitionFamily q) (e : G.E) :
    G.listSatisfied (G.decodedScoreLists (q := q) Ldeg θ P) e
      ↔
    longCodeProjectionScoreListsCompatible (q := q) (R := R) Ldeg θ
      (G.proj e) (P.table (G.source e)) (P.table (G.target e)) := by
  rfl

/-- If the decoded score lists do not satisfy the edge `e`, and the endpoint total scores are at
most `B0` and `B1`, then the score overlap on `e` is at most `θ B0 + θ D B1`. -/
theorem projectionScoreOverlap_le_threshold_mul_mass_of_not_listSatisfied
    {q : ℕ} [NeZero q] (Ldeg : ℕ) {θ B0 B1 : ℝ}
    (hθ : 0 < θ) (P : G.VertexPartitionFamily q) (e : G.E)
    (hmass0 :
      (∑ i : Fin R,
        longCodeInfluenceScore (q := q) (R := R) Ldeg (P.table (G.source e)) i) ≤ B0)
    (hmass1 :
      (∑ i : Fin R,
        longCodeInfluenceScore (q := q) (R := R) Ldeg (P.table (G.target e)) i) ≤ B1)
    (hno :
      ¬ G.listSatisfied (G.decodedScoreLists (q := q) Ldeg θ P) e) :
    longCodeProjectionInfluenceScoreOverlap (q := q) (R := R) Ldeg
      (G.proj e) (P.table (G.source e)) (P.table (G.target e))
        ≤ θ * B0 + θ * ((D : ℝ) * B1) := by
  exact
    longCodeProjectionInfluenceScoreOverlap_le_threshold_mul_mass_of_no_compatible
      (q := q) (R := R) (D := D) Ldeg hθ (G.proj e) (G.multiplicity e)
      (P.table (G.source e)) (P.table (G.target e)) hmass0 hmass1
      (by
        rwa [← G.listSatisfied_decodedScoreLists_iff (q := q) Ldeg θ P e])

end BoundedMultiplicityProjectionOuter

end

end
end UniqueGames
