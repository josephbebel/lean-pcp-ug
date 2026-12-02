import UniqueGames.InfluenceList.Projection.Product

/-!
# Bipartite projection Label Cover for influence-list decoding

This file defines bipartite projection Label Cover instances `ProjectionOuter RL RR D`: left
vertices with labels `Fin RL`, right vertices with labels `Fin RR`, and on each edge a projection
`Fin RL → Fin RR` whose fibres have size at most `D`. These are many-to-one constraints, as
produced by standard PCP reductions, rather than permutation constraints; unlike
`BoundedMultiplicityProjectionOuter`, the two label sets may have different sizes. The game
obtained by composing such an instance with folded q-ary long codes is still a Unique Game, since
its final constraint is equality of two q-ary long-code answers.

For q-ary long-code partitions `h` at the two endpoints of an edge, the file bounds the overlap
`∑ᵢ score_L(i) · score_R(π i)` of their influence scores when the thresholded score lists contain
no compatible label pair, and identifies list satisfaction of the decoded score lists with this
compatibility.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The thresholded influence-score lists of `hL` and `hR` are compatible along `π`: some left label
`i` has score at least `θ` in `hL` and `π i` has score at least `θ` in `hR`. -/
def longCodeProjectionScoreListsCompatibleLR
    {q RL RR : ℕ} [NeZero q] (L : ℕ) (θ : ℝ) (π : Fin RL → Fin RR)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR) : Prop :=
  ∃ i : Fin RL,
    i ∈ longCodeInfluenceScoreList (q := q) (R := RL) L θ hL ∧
      π i ∈ longCodeInfluenceScoreList (q := q) (R := RR) L θ hR

instance instDecidable_longCodeProjectionScoreListsCompatibleLR
    {q RL RR : ℕ} [NeZero q] (L : ℕ) (θ : ℝ) (π : Fin RL → Fin RR)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR) :
    Decidable
      (longCodeProjectionScoreListsCompatibleLR
        (q := q) (RL := RL) (RR := RR) L θ π hL hR) := by
  classical
  unfold longCodeProjectionScoreListsCompatibleLR
  infer_instance

/-- The overlap `∑ᵢ score_{hL}(i) · score_{hR}(π i)` of the degree-`L` influence scores of `hL` and
`hR` along the projection `π`. -/
def longCodeProjectionInfluenceScoreOverlapLR
    {q RL RR : ℕ} [NeZero q] (L : ℕ) (π : Fin RL → Fin RR)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR) : ℝ :=
  ∑ i : Fin RL,
    longCodeInfluenceScore (q := q) (R := RL) L hL i *
      longCodeInfluenceScore (q := q) (R := RR) L hR (π i)

/-- The influence-score overlap along a projection is nonnegative. -/
theorem longCodeProjectionInfluenceScoreOverlapLR_nonneg
    {q RL RR : ℕ} [NeZero q] (L : ℕ) (π : Fin RL → Fin RR)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR) :
    0 ≤ longCodeProjectionInfluenceScoreOverlapLR
      (q := q) (RL := RL) (RR := RR) L π hL hR := by
  unfold longCodeProjectionInfluenceScoreOverlapLR
  exact Finset.sum_nonneg fun i _hi =>
    mul_nonneg
      (longCodeInfluenceScore_nonneg (q := q) (R := RL) L hL i)
      (longCodeInfluenceScore_nonneg (q := q) (R := RR) L hR (π i))

/--
If every fibre of `π : Fin RL → Fin RR` has at most `D` elements and `w ≥ 0`, then
`∑ᵢ w (π i) ≤ D · ∑ⱼ w j`.
-/
theorem sum_comp_projectionLR_le_multiplicity_mul_sum
    {RL RR D : ℕ} (π : Fin RL → Fin RR)
    (hmult :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    (score : Fin RR → ℝ) (hscore : ∀ j, 0 ≤ score j) :
    (∑ i : Fin RL, score (π i)) ≤ (D : ℝ) * ∑ j : Fin RR, score j := by
  classical
  have hfiber :
      (∑ i : Fin RL, score (π i))
        =
      ∑ j : Fin RR,
        (Finset.univ.filter (fun i : Fin RL => π i = j)).sum (fun _ => score j) := by
    simpa using
      (Finset.sum_fiberwise' (s := (Finset.univ : Finset (Fin RL)))
        (g := π) (f := score)).symm
  have hinner :
      ∀ j : Fin RR,
        (Finset.univ.filter (fun i : Fin RL => π i = j)).sum (fun _ => score j)
          ≤
        (D : ℝ) * score j := by
    intro j
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult j) (hscore j)
  calc
    (∑ i : Fin RL, score (π i))
        =
      ∑ j : Fin RR,
        (Finset.univ.filter (fun i : Fin RL => π i = j)).sum (fun _ => score j) := hfiber
    _ ≤ ∑ j : Fin RR, (D : ℝ) * score j := by
      exact Finset.sum_le_sum fun j _hj => hinner j
    _ = (D : ℝ) * ∑ j : Fin RR, score j := by
      rw [Finset.mul_sum]

/--
If the thresholded score lists of `hL` and `hR` are not compatible along `π`, the fibres of `π`
have size at most `D`, and the total scores are at most `BL` and `BR`, then the score overlap is at
most `θ BL + θ D BR`: each term has a factor below `θ`, and summing a right-side score along `π`
costs the multiplicity `D`.
-/
theorem longCodeProjectionInfluenceScoreOverlapLR_le_threshold_mul_mass_of_no_compatible
    {q RL RR D : ℕ} [NeZero q] (L : ℕ) {θ BL BR : ℝ}
    (hθ : 0 < θ) (π : Fin RL → Fin RR)
    (hmult :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR)
    (hmassL :
      (∑ i : Fin RL, longCodeInfluenceScore (q := q) (R := RL) L hL i) ≤ BL)
    (hmassR :
      (∑ j : Fin RR, longCodeInfluenceScore (q := q) (R := RR) L hR j) ≤ BR)
    (hno :
      ¬ longCodeProjectionScoreListsCompatibleLR
        (q := q) (RL := RL) (RR := RR) L θ π hL hR) :
    longCodeProjectionInfluenceScoreOverlapLR
        (q := q) (RL := RL) (RR := RR) L π hL hR
      ≤ θ * BL + θ * ((D : ℝ) * BR) := by
  classical
  let scoreL : Fin RL → ℝ :=
    fun i => longCodeInfluenceScore (q := q) (R := RL) L hL i
  let scoreR : Fin RR → ℝ :=
    fun j => longCodeInfluenceScore (q := q) (R := RR) L hR j
  have hpoint : ∀ i : Fin RL,
      scoreL i * scoreR (π i) ≤ θ * scoreL i + θ * scoreR (π i) := by
    intro i
    have hsL : 0 ≤ scoreL i :=
      longCodeInfluenceScore_nonneg (q := q) (R := RL) L hL i
    have hsR : 0 ≤ scoreR (π i) :=
      longCodeInfluenceScore_nonneg (q := q) (R := RR) L hR (π i)
    by_cases hLbig : θ ≤ scoreL i
    · have hRnot : ¬ θ ≤ scoreR (π i) := by
        intro hRbig
        apply hno
        refine ⟨i, ?_, ?_⟩
        · simp [longCodeInfluenceScoreList, scoreL, hLbig]
        · simp [longCodeInfluenceScoreList, scoreR, hRbig]
      have hsRle : scoreR (π i) ≤ θ := le_of_not_ge hRnot
      have hprod_le : scoreL i * scoreR (π i) ≤ scoreL i * θ :=
        mul_le_mul_of_nonneg_left hsRle hsL
      have hextra : 0 ≤ θ * scoreL i := mul_nonneg (le_of_lt hθ) hsL
      nlinarith
    · have hsLle : scoreL i ≤ θ := le_of_not_ge hLbig
      have hprod_le : scoreL i * scoreR (π i) ≤ θ * scoreR (π i) :=
        mul_le_mul_of_nonneg_right hsLle hsR
      have hextra : 0 ≤ θ * scoreR (π i) := mul_nonneg (le_of_lt hθ) hsR
      nlinarith
  have hsum_point :
      (∑ i : Fin RL, scoreL i * scoreR (π i))
        ≤
      ∑ i : Fin RL, (θ * scoreL i + θ * scoreR (π i)) := by
    exact Finset.sum_le_sum fun i _hi => hpoint i
  have hsum_rewrite :
      (∑ i : Fin RL, (θ * scoreL i + θ * scoreR (π i)))
        =
      θ * (∑ i : Fin RL, scoreL i) +
        θ * (∑ i : Fin RL, scoreR (π i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmassL' : (∑ i : Fin RL, scoreL i) ≤ BL := by
    simpa [scoreL] using hmassL
  have hmassR' : (∑ j : Fin RR, scoreR j) ≤ BR := by
    simpa [scoreR] using hmassR
  have hcomp :
      (∑ i : Fin RL, scoreR (π i)) ≤ (D : ℝ) * ∑ j : Fin RR, scoreR j := by
    exact sum_comp_projectionLR_le_multiplicity_mul_sum
      (RL := RL) (RR := RR) (D := D) π hmult scoreR
      (fun j => longCodeInfluenceScore_nonneg (q := q) (R := RR) L hR j)
  have hcomp_mass :
      (∑ i : Fin RL, scoreR (π i)) ≤ (D : ℝ) * BR := by
    exact le_trans hcomp
      (mul_le_mul_of_nonneg_left hmassR' (by positivity))
  unfold longCodeProjectionInfluenceScoreOverlapLR
  change (∑ i : Fin RL, scoreL i * scoreR (π i)) ≤ θ * BL + θ * ((D : ℝ) * BR)
  calc
    (∑ i : Fin RL, scoreL i * scoreR (π i))
        ≤ ∑ i : Fin RL, (θ * scoreL i + θ * scoreR (π i)) := hsum_point
    _ = θ * (∑ i : Fin RL, scoreL i) +
          θ * (∑ i : Fin RL, scoreR (π i)) := hsum_rewrite
    _ ≤ θ * BL + θ * ((D : ℝ) * BR) := by
      nlinarith [hmassL', hcomp_mass, le_of_lt hθ]

/--
A finite bipartite projection Label Cover instance: left vertices `U`, right vertices `V`, a
nonempty finite set of edges `E` with endpoints `source e : U` and `target e : V`, and on each
edge a projection `proj e : Fin RL → Fin RR` all of whose fibres have at most `D` elements.
-/
structure ProjectionOuter (RL RR D : ℕ) where
  U : Type*
  V : Type*
  E : Type*
  uFintype : Fintype U
  vFintype : Fintype V
  eFintype : Fintype E
  eNonempty : Nonempty E
  source : E → U
  target : E → V
  proj : E → Fin RL → Fin RR
  multiplicity :
    ∀ e : E, ∀ j : Fin RR,
      (Finset.univ.filter fun i : Fin RL => proj e i = j).card ≤ D

attribute [instance] ProjectionOuter.uFintype
attribute [instance] ProjectionOuter.vFintype
attribute [instance] ProjectionOuter.eFintype
attribute [instance] ProjectionOuter.eNonempty

namespace ProjectionOuter

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/-- The edge `e` is satisfied by the label lists `LU`, `LV`: some label `i ∈ LU (source e)` has
`proj e i ∈ LV (target e)`. -/
def listSatisfied
    (LU : G.U → Finset (Fin RL)) (LV : G.V → Finset (Fin RR)) (e : G.E) : Prop :=
  ∃ i : Fin RL, i ∈ LU (G.source e) ∧ G.proj e i ∈ LV (G.target e)

/-- The fraction of edges satisfied by the label lists `LU`, `LV`. -/
def listValue
    (LU : G.U → Finset (Fin RL)) (LV : G.V → Finset (Fin RR)) : ℝ := by
  classical
  exact Probability.avg fun e : G.E => if G.listSatisfied LU LV e then 1 else 0

/-- List soundness: every assignment of lists of at most `NU` labels to left vertices and at most
`NV` labels to right vertices satisfies at most a `ν` fraction of the edges. -/
def ListSound (NU NV : ℕ) (ν : ℝ) : Prop :=
  ∀ LU LV,
    (∀ u, (LU u).card ≤ NU) →
    (∀ v, (LV v).card ≤ NV) →
      G.listValue LU LV ≤ ν

/-- An assignment of a q-ary long-code partition (nonnegative, summing to one, with balanced
means `1 / q`) to every vertex of the projection instance. -/
structure VertexPartitionFamily (q : ℕ) [NeZero q] where
  leftTable : G.U → LongCodeInfluencePartition q RL
  rightTable : G.V → LongCodeInfluencePartition q RR
  leftNonneg : ∀ u, LongCodeInfluencePartitionNonneg (leftTable u)
  rightNonneg : ∀ v, LongCodeInfluencePartitionNonneg (rightTable v)
  leftSumsToOne : ∀ u, LongCodeInfluencePartitionSumsToOne (leftTable u)
  rightSumsToOne : ∀ v, LongCodeInfluencePartitionSumsToOne (rightTable v)
  leftBalanced : ∀ u, LongCodeInfluencePartitionBalanced (leftTable u)
  rightBalanced : ∀ v, LongCodeInfluencePartitionBalanced (rightTable v)

/-- The labels of the left vertex `u` whose degree-`Ldeg` influence score in `P.leftTable u` is at
least `θ`. -/
def decodedLeftScoreLists
    {q : ℕ} [NeZero q] (Ldeg : ℕ) (θ : ℝ)
    (P : G.VertexPartitionFamily q) (u : G.U) : Finset (Fin RL) :=
  longCodeInfluenceScoreList (q := q) (R := RL) Ldeg θ (P.leftTable u)

/-- The labels of the right vertex `v` whose degree-`Ldeg` influence score in `P.rightTable v` is
at least `θ`. -/
def decodedRightScoreLists
    {q : ℕ} [NeZero q] (Ldeg : ℕ) (θ : ℝ)
    (P : G.VertexPartitionFamily q) (v : G.V) : Finset (Fin RR) :=
  longCodeInfluenceScoreList (q := q) (R := RR) Ldeg θ (P.rightTable v)

/-- Each decoded left list has at most `N` elements when `Ldeg (1 - 1/q) / θ ≤ N`, since the total
score of a partition is at most `Ldeg (1 - 1/q)`. -/
theorem decodedLeftScoreLists_card_le
    {q : ℕ} [NeZero q] (Ldeg : ℕ) {θ : ℝ} {N : ℕ}
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (u : G.U) :
    ((G.decodedLeftScoreLists (q := q) Ldeg θ P u).card) ≤ N := by
  have hcard_real :
      ((G.decodedLeftScoreLists (q := q) Ldeg θ P u).card : ℝ)
        ≤
      ((Ldeg : ℝ) * (1 - 1 / q)) / θ := by
    exact longCodeInfluenceScoreList_card_le_of_partition
      (q := q) (R := RL) Ldeg θ hθ
      (P.leftNonneg u) (P.leftSumsToOne u) (P.leftBalanced u)
  have hcard_real_N :
      ((G.decodedLeftScoreLists (q := q) Ldeg θ P u).card : ℝ) ≤ (N : ℝ) :=
    le_trans hcard_real hN
  exact_mod_cast hcard_real_N

/-- Each decoded right list has at most `N` elements when `Ldeg (1 - 1/q) / θ ≤ N`. -/
theorem decodedRightScoreLists_card_le
    {q : ℕ} [NeZero q] (Ldeg : ℕ) {θ : ℝ} {N : ℕ}
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (v : G.V) :
    ((G.decodedRightScoreLists (q := q) Ldeg θ P v).card) ≤ N := by
  have hcard_real :
      ((G.decodedRightScoreLists (q := q) Ldeg θ P v).card : ℝ)
        ≤
      ((Ldeg : ℝ) * (1 - 1 / q)) / θ := by
    exact longCodeInfluenceScoreList_card_le_of_partition
      (q := q) (R := RR) Ldeg θ hθ
      (P.rightNonneg v) (P.rightSumsToOne v) (P.rightBalanced v)
  have hcard_real_N :
      ((G.decodedRightScoreLists (q := q) Ldeg θ P v).card : ℝ) ≤ (N : ℝ) :=
    le_trans hcard_real hN
  exact_mod_cast hcard_real_N

/-- The decoded score lists satisfy the edge `e` if and only if the endpoint score lists are
compatible along `proj e`. -/
theorem listSatisfied_decodedScoreLists_iff
    {q : ℕ} [NeZero q] (Ldeg : ℕ) (θ : ℝ)
    (P : G.VertexPartitionFamily q) (e : G.E) :
    G.listSatisfied
        (G.decodedLeftScoreLists (q := q) Ldeg θ P)
        (G.decodedRightScoreLists (q := q) Ldeg θ P) e
      ↔
    longCodeProjectionScoreListsCompatibleLR (q := q) (RL := RL) (RR := RR)
      Ldeg θ (G.proj e) (P.leftTable (G.source e)) (P.rightTable (G.target e)) := by
  rfl

end ProjectionOuter

end

end
end UniqueGames
