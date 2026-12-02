import Grassmann.Graph.Degree

/-!
# Expansion of a set in the Grassmann graph

Section 1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), defines the expansion of a vertex set `S` of a `d`-regular graph as
`Φ(S) = |E(S, S̄)| / (d · |S|)`, equivalently the probability that a uniformly random neighbour of a
uniformly random vertex of `S` leaves `S`.

We define `grExpansion` through the inside mass,
`grExpansion S = 1 - grInsideCount S / (d · |S|)`, so that `grExpansion ∅ = 1`.  The `H`-graph
expansion `Grassmann.Pseudorandom.hGraphExpansion` behaves the same way:
`Grassmann.Pseudorandom.hGraphInsideMass` divides by `Probability.avg F`, so the empty set gives
`1 - 0/0 = 1`.  Defining `grExpansion` as `grBoundaryCount / (d · |S|)` instead would give `0` at
`S = ∅` and make Lemma 2.7 of the paper false there.  The paper's edge-count form is recovered as
`grExpansion_eq_boundaryCount_div` for nonempty `S`.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Expansion

variable [Fintype V] [DecidableEq V]

/-- The number of ordered edges of the Grassmann graph with both endpoints in `S`. -/
def grInsideCount (S : Finset (GrVertex ell V)) : ℕ :=
  ∑ L ∈ S, (S.filter (GrVertex.Adjacent L)).card

/-- The number of ordered edges of the Grassmann graph leaving `S`, i.e. `|E(S, S̄)|`. -/
def grBoundaryCount (S : Finset (GrVertex ell V)) : ℕ :=
  ∑ L ∈ S, (Sᶜ.filter (GrVertex.Adjacent L)).card

/-- The density of `S` in the whole Grassmann graph. -/
def grDensity (S : Finset (GrVertex ell V)) : ℝ :=
  (S.card : ℝ) / (Fintype.card (GrVertex ell V) : ℝ)

/-- The probability that a uniformly random neighbour of a uniformly random vertex of `S`
stays inside `S`. -/
def grInsideMass (m : ℕ) (S : Finset (GrVertex ell V)) : ℝ :=
  (grInsideCount S : ℝ) / ((grDegree ell m : ℝ) * (S.card : ℝ))

/-- The expansion `Φ(S)` of `S` in the Grassmann graph (TR18-006, §1): one minus the inside
mass. -/
def grExpansion (m : ℕ) (S : Finset (GrVertex ell V)) : ℝ :=
  1 - grInsideMass m S

omit [Fintype V] [DecidableEq V] in
@[simp] theorem grInsideCount_empty :
    grInsideCount (∅ : Finset (GrVertex ell V)) = 0 := by
  simp [grInsideCount]

omit [Fintype V] [DecidableEq V] in
/-- The empty set has expansion `1`, matching `hGraphExpansion` on the zero table. -/
@[simp] theorem grExpansion_empty (m : ℕ) :
    grExpansion m (∅ : Finset (GrVertex ell V)) = 1 := by
  simp [grExpansion, grInsideMass]

omit [Fintype V] [DecidableEq V] in
theorem grInsideMass_nonneg (m : ℕ) (S : Finset (GrVertex ell V)) :
    0 ≤ grInsideMass m S := by
  rw [grInsideMass]
  positivity

omit [Fintype V] [DecidableEq V] in
/-- At `ell = 0` the factor `2 ^ ell - 1` vanishes, so a positive degree forces `0 < ell`.
This is what lets the bounds below keep the hypothesis-free form: at `ell = 0` the
Grassmann graph has one vertex, a self-loop, and degree `0`. -/
theorem pos_of_grDegree_pos {m : ℕ} (h : 0 < grDegree ell m) : 0 < ell := by
  rcases Nat.eq_zero_or_pos ell with rfl | h'
  · simp [grDegree] at h
  · exact h'

/-! ## The degree identity `inside + boundary = d · |S|` -/

omit [DecidableEq V] in
/-- Splitting the neighbourhood of a vertex into the part inside `S` and the part
outside `S`. -/
theorem card_filter_add_card_filter_compl {m : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m)
    (S : Finset (GrVertex ell V)) (L : GrVertex ell V) :
    (S.filter (GrVertex.Adjacent L)).card + (Sᶜ.filter (GrVertex.Adjacent L)).card =
      grDegree ell m := by
  classical
  rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (disjoint_compl_right)),
    ← Finset.filter_union, Finset.union_compl, card_adjacent_eq_grDegree hell hk]

omit [DecidableEq V] in
/-- **Every edge out of `S` either stays inside or crosses the boundary.** -/
theorem grInsideCount_add_grBoundaryCount {m : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m)
    (S : Finset (GrVertex ell V)) :
    grInsideCount S + grBoundaryCount S = grDegree ell m * S.card := by
  rw [grInsideCount, grBoundaryCount, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun L _ => card_filter_add_card_filter_compl hell hk S L,
    Finset.sum_const, smul_eq_mul, mul_comm]

omit [DecidableEq V] in
theorem grInsideCount_le {m : ℕ} (hell : 0 < ell) (hk : Module.finrank F2 V = ell + m)
    (S : Finset (GrVertex ell V)) : grInsideCount S ≤ grDegree ell m * S.card := by
  rw [← grInsideCount_add_grBoundaryCount hell hk S]
  exact Nat.le_add_right _ _

omit [DecidableEq V] in
/-- Inside mass never exceeds one: each vertex of `S` has at most `grDegree ell m`
neighbours inside `S`. -/
theorem grInsideMass_le_one {m : ℕ} (hk : Module.finrank F2 V = ell + m)
    (S : Finset (GrVertex ell V)) : grInsideMass m S ≤ 1 := by
  rcases Nat.eq_zero_or_pos (grDegree ell m) with hd | hd
  · rw [grInsideMass, hd]
    simp
  · rw [grInsideMass]
    refine div_le_one_of_le₀ ?_ (by positivity)
    have h : (grInsideCount S : ℝ) ≤ ((grDegree ell m * S.card : ℕ) : ℝ) :=
      Nat.cast_le.2 (grInsideCount_le (pos_of_grDegree_pos hd) hk S)
    rwa [Nat.cast_mul] at h

omit [DecidableEq V] in
theorem grExpansion_nonneg {m : ℕ} (hk : Module.finrank F2 V = ell + m)
    (S : Finset (GrVertex ell V)) : 0 ≤ grExpansion m S := by
  have h := grInsideMass_le_one hk S
  rw [grExpansion]
  linarith

omit [Fintype V] [DecidableEq V] in
theorem grExpansion_le_one (m : ℕ) (S : Finset (GrVertex ell V)) :
    grExpansion m S ≤ 1 := by
  have h := grInsideMass_nonneg m S
  rw [grExpansion]
  linarith

omit [DecidableEq V] in
/-- **The paper's edge-count form of the expansion**: for nonempty `S`,
`Φ(S) = |E(S, S̄)| / (d · |S|)`. -/
theorem grExpansion_eq_boundaryCount_div {m : ℕ} (hk : Module.finrank F2 V = ell + m)
    (hm : 0 < m) (hell : 0 < ell) {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    grExpansion m S = (grBoundaryCount S : ℝ) / ((grDegree ell m : ℝ) * (S.card : ℝ)) := by
  have hd : (0 : ℝ) < (grDegree ell m : ℝ) := by
    exact_mod_cast grDegree_pos (ell := ell) hell hm
  have hn : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hS
  have hid : (grInsideCount S : ℝ) + (grBoundaryCount S : ℝ) =
      (grDegree ell m : ℝ) * (S.card : ℝ) := by
    have h := grInsideCount_add_grBoundaryCount hell hk S
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
  rw [grExpansion, grInsideMass, eq_div_iff (by positivity), sub_mul,
    div_mul_cancel₀ _ (by positivity : ((grDegree ell m : ℝ) * (S.card : ℝ)) ≠ 0), one_mul]
  linarith

omit [DecidableEq V] in
/-- Inside mass written through the neighbour chart, i.e. as the paper's sampler
probability. -/
theorem grInsideMass_eq_avg_grChart {m : ℕ} (hell : 0 < ell) (S : Finset (GrVertex ell V)) :
    grInsideMass m S =
      (∑ L ∈ S, ∑ p : GrChart L, (if p.vertex ∈ S then (1 : ℝ) else 0)) /
        (((2 : ℝ) ^ (ell - 1) * (grDegree ell m : ℝ)) * (S.card : ℝ)) := by
  classical
  have key : ∀ L : GrVertex ell V,
      (∑ p : GrChart L, (if p.vertex ∈ S then (1 : ℝ) else 0)) =
        (2 : ℝ) ^ (ell - 1) * ((S.filter (GrVertex.Adjacent L)).card : ℝ) := by
    intro L
    have hfilter : (Finset.univ.filter (GrVertex.Adjacent L)).filter (fun L' => L' ∈ S) =
        S.filter (GrVertex.Adjacent L) := by
      ext x
      simp [and_comm]
    rw [sum_grChart_eq hell L (fun L' => if L' ∈ S then (1 : ℝ) else 0), Finset.sum_boole,
      hfilter]
  rw [Finset.sum_congr rfl fun L _ => key L, ← Finset.mul_sum, grInsideMass, grInsideCount,
    Nat.cast_sum, mul_assoc, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ (ell - 1) ≠ 0)]

end Expansion

end Grassmann
