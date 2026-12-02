import Grassmann.Graph.HyperplaneCount

/-!
# The adjacency form of a shifted indicator

The up–down inequality `Grassmann.sum_adjacent_mul_ge_neg` is applied to the centred indicator
`f = 1_S - ε` in the proof of the density bound `Grassmann.grInsideMass_ge_density_sub_exact`.
This file evaluates the two sums that appear there for `f = 1_S - c`:

* the diagonal `∑_L f L ²` (`sum_sq_shift`), and
* the adjacency form `∑_L ∑_{L' ~ L} f L · f L'` (`sum_adj_shift`).

By regularity of the Grassmann graph, both reduce to `grInsideCount S`, the degree
`grDegree ell m`, `|S|` and the number of vertices.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section AdjForm

variable [Fintype V] [DecidableEq V]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Summing a weight that does not depend on the neighbour: regularity. -/
theorem sum_adj_const {m : ℕ} (hell : 0 < ell) (hk : Module.finrank F2 V = ell + m)
    (g : GrVertex ell V → ℝ) :
    (∑ L : GrVertex ell V, ∑ _L' ∈ Finset.univ.filter (GrVertex.Adjacent L), g L) =
      (grDegree ell m : ℝ) * ∑ L : GrVertex ell V, g L := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_const, card_adjacent_eq_grDegree hell hk L, nsmul_eq_mul]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Summing a weight carried by the neighbour: regularity again, after swapping the two
summations with `adjacent_comm`. -/
theorem sum_adj_swap {m : ℕ} (hell : 0 < ell) (hk : Module.finrank F2 V = ell + m)
    (g : GrVertex ell V → ℝ) :
    (∑ L : GrVertex ell V, ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), g L') =
      (grDegree ell m : ℝ) * ∑ L : GrVertex ell V, g L := by
  classical
  have h1 : ∀ L : GrVertex ell V,
      (∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), g L') =
        ∑ L' : GrVertex ell V, if GrVertex.Adjacent L L' then g L' else 0 :=
    fun L => Finset.sum_filter _ _
  have h2 : ∀ L' : GrVertex ell V,
      (∑ L : GrVertex ell V, if GrVertex.Adjacent L L' then g L' else 0) =
        (grDegree ell m : ℝ) * g L' := by
    intro L'
    have hset : (Finset.univ.filter fun L : GrVertex ell V => GrVertex.Adjacent L L') =
        Finset.univ.filter (GrVertex.Adjacent L') := by
      ext L
      simp [GrVertex.adjacent_comm]
    rw [← Finset.sum_filter, Finset.sum_const, hset, card_adjacent_eq_grDegree hell hk L',
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun L _ => h1 L, Finset.sum_comm,
    Finset.sum_congr rfl fun L' _ => h2 L', ← Finset.mul_sum]

omit [DecidableEq V] in
open Classical in
/-- The adjacency form of the plain indicator counts the inside edges. -/
theorem sum_adj_indicator (S : Finset (GrVertex ell V)) :
    (∑ L : GrVertex ell V, ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
        (if L ∈ S then (1 : ℝ) else 0) * (if L' ∈ S then (1 : ℝ) else 0)) =
      (grInsideCount S : ℝ) := by
  classical
  have hinner : ∀ L : GrVertex ell V,
      (∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), (if L' ∈ S then (1 : ℝ) else 0)) =
        ((S.filter (GrVertex.Adjacent L)).card : ℝ) := by
    intro L
    have hf : (Finset.univ.filter (GrVertex.Adjacent L)).filter (fun L' => L' ∈ S) =
        S.filter (GrVertex.Adjacent L) := by
      ext x
      simp [and_comm]
    rw [Finset.sum_boole, hf]
  have hterm : ∀ L : GrVertex ell V,
      (∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
          (if L ∈ S then (1 : ℝ) else 0) * (if L' ∈ S then (1 : ℝ) else 0)) =
        if L ∈ S then ((S.filter (GrVertex.Adjacent L)).card : ℝ) else 0 := by
    intro L
    rw [← Finset.mul_sum, hinner L]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun L _ => hterm L, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, grInsideCount, Nat.cast_sum]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The adjacency form of a centred indicator.**  This is the right-hand side of the
up–down inequality when `f = 1_S - c`. -/
theorem sum_adj_shift {m : ℕ} (hell : 0 < ell) (hk : Module.finrank F2 V = ell + m)
    (S : Finset (GrVertex ell V)) (c : ℝ) :
    (∑ L : GrVertex ell V, ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
        ((if L ∈ S then (1 : ℝ) else 0) - c) * ((if L' ∈ S then (1 : ℝ) else 0) - c)) =
      (grInsideCount S : ℝ) - 2 * c * ((grDegree ell m : ℝ) * (S.card : ℝ)) +
        c ^ 2 * ((grDegree ell m : ℝ) * (Fintype.card (GrVertex ell V) : ℝ)) := by
  classical
  have hsumInd : (∑ L : GrVertex ell V, (if L ∈ S then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hexp : ∀ L : GrVertex ell V,
      (∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
          ((if L ∈ S then (1 : ℝ) else 0) - c) * ((if L' ∈ S then (1 : ℝ) else 0) - c)) =
        (∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
            (if L ∈ S then (1 : ℝ) else 0) * (if L' ∈ S then (1 : ℝ) else 0)) -
          (∑ _L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
            (if L ∈ S then (1 : ℝ) else 0) * c) -
          (∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
            c * (if L' ∈ S then (1 : ℝ) else 0)) +
          ∑ _L' ∈ Finset.univ.filter (GrVertex.Adjacent L), c * c := by
    intro L
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun L' _ => by ring
  have h2 : (∑ L : GrVertex ell V, (if L ∈ S then (1 : ℝ) else 0) * c) = (S.card : ℝ) * c := by
    rw [← Finset.sum_mul, hsumInd]
  have h3 : (∑ L : GrVertex ell V, c * (if L ∈ S then (1 : ℝ) else 0)) = c * (S.card : ℝ) := by
    rw [← Finset.mul_sum, hsumInd]
  have h4 : (∑ _L : GrVertex ell V, c * c) =
      (Fintype.card (GrVertex ell V) : ℝ) * (c * c) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun L _ => hexp L, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_adj_indicator S, sum_adj_const hell hk
      (fun L => (if L ∈ S then (1 : ℝ) else 0) * c),
    sum_adj_swap hell hk (fun L => c * (if L ∈ S then (1 : ℝ) else 0)),
    sum_adj_const (m := m) hell hk (fun _ => c * c), h2, h3, h4]
  ring

omit [DecidableEq V] in
/-- The diagonal sum of a centred indicator. -/
theorem sum_sq_shift (S : Finset (GrVertex ell V)) (c : ℝ) :
    (∑ L : GrVertex ell V, ((if L ∈ S then (1 : ℝ) else 0) - c) ^ 2) =
      (S.card : ℝ) - 2 * c * (S.card : ℝ) +
        c ^ 2 * (Fintype.card (GrVertex ell V) : ℝ) := by
  classical
  have hterm : ∀ L : GrVertex ell V,
      ((if L ∈ S then (1 : ℝ) else 0) - c) ^ 2 =
        (if L ∈ S then (1 : ℝ) else 0) - 2 * c * (if L ∈ S then (1 : ℝ) else 0) + c ^ 2 := by
    intro L
    split_ifs <;> ring
  have hsumInd : (∑ L : GrVertex ell V, (if L ∈ S then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun L _ => hterm L, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hsumInd, ← Finset.mul_sum, hsumInd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm ((Fintype.card (GrVertex ell V) : ℝ)) (c ^ 2)]

end AdjForm

end Grassmann
