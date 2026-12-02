import Grassmann.Graph.NeighborChart

/-!
# The degree of the Grassmann graph

The Grassmann graph `Gr_{k,ℓ}` is regular (`card_adjacent_eq_grDegree`).  A neighbour of `L` is
obtained by choosing one of the `2 ^ ell - 1` hyperplanes `T ⊆ L` and then one of the
`2 ^ (k - ell + 1) - 2` subspaces of dimension `ell` that contain `T` and differ from `L` (the
lines of `F₂^k / T` other than `L / T`).

The ambient dimension is written `k = ell + m`, so that `k - ell + 1 = m + 1` and no truncated
subtraction appears in an exponent.

The proof does not count hyperplanes and lines separately.  It counts the charts `GrChart L`
(a nonzero functional on `L` and a point outside `L`, see `Grassmann.Graph.NeighborChart`), of
which there are `(2 ^ ell - 1) · (2 ^ (ell+m) - 2 ^ ell)`, and divides by the constant fibre size
`2 ^ (ell - 1)`.

The hypothesis `0 < ell` is necessary.  At `ell = 0` the only vertex is `⊥`, and the adjacency
condition of Definition 1.5 of Khot–Minzer–Safra reads `finrank (⊥ ⊓ ⊥) = 0 - 1 = 0`, which
holds: the single vertex is adjacent to itself, so the neighbourhood has size `1`, while
`grDegree 0 m = 0`.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-- The degree of `Gr_{k,ℓ}` with `k = ell + m`: `(2 ^ ell - 1) * (2 ^ (m+1) - 2)`. -/
def grDegree (ell m : ℕ) : ℕ :=
  (2 ^ ell - 1) * (2 ^ (m + 1) - 2)

/-- The degree of `Gr_{k,ℓ}` as a real number, with the truncated subtractions resolved. -/
theorem cast_grDegree (ell m : ℕ) :
    (grDegree ell m : ℝ) = ((2 : ℝ) ^ ell - 1) * ((2 : ℝ) ^ (m + 1) - 2) := by
  have h1 : (1 : ℕ) ≤ 2 ^ ell := Nat.one_le_two_pow
  have h2 : (2 : ℕ) ≤ 2 ^ (m + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [grDegree, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  ring


section Counting

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The number of points outside `L`. -/
theorem card_notMem_submodule {m : ℕ} (hk : Module.finrank F2 V = ell + m)
    (L : GrVertex ell V) :
    Nat.card { y : V // y ∉ (L : Submodule F2 V) } = 2 ^ (ell + m) - 2 ^ ell := by
  classical
  have hV : Fintype.card V = 2 ^ (ell + m) := by
    rw [← Nat.card_eq_fintype_card, card_eq_two_pow_finrank (W := V), hk]
  have hL : Fintype.card { y : V // y ∈ (L : Submodule F2 V) } = 2 ^ ell := by
    rw [← Nat.card_eq_fintype_card (α := { y : V // y ∈ (L : Submodule F2 V) }),
      card_eq_two_pow_finrank (W := (L : Submodule F2 V)), L.2]
  have hcompl : Fintype.card { y : V // ¬ (y ∈ (L : Submodule F2 V)) } =
      Fintype.card V - Fintype.card { y : V // y ∈ (L : Submodule F2 V) } :=
    Fintype.card_subtype_compl _
  rw [Nat.card_eq_fintype_card (α := { y : V // y ∉ (L : Submodule F2 V) }), hcompl, hV, hL]

omit [DecidableEq V] in
/-- The number of charts of `L`: a nonzero functional times a point outside `L`. -/
theorem card_grChart {m : ℕ} (hk : Module.finrank F2 V = ell + m) (L : GrVertex ell V) :
    Fintype.card (GrChart L) = (2 ^ ell - 1) * (2 ^ (ell + m) - 2 ^ ell) := by
  classical
  have e : { p : (((L : Submodule F2 V) →ₗ[F2] F2) × V) //
        p.1 ≠ 0 ∧ p.2 ∉ (L : Submodule F2 V) } ≃
      { b : (L : Submodule F2 V) →ₗ[F2] F2 // b ≠ 0 } ×
        { y : V // y ∉ (L : Submodule F2 V) } :=
    Equiv.subtypeProdEquivProd (α := ((L : Submodule F2 V) →ₗ[F2] F2)) (β := V)
      (p := fun b => b ≠ 0) (q := fun y => y ∉ (L : Submodule F2 V))
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (show GrChart L ≃ _ from e), Nat.card_prod,
    card_nonzero_dual L.2, card_notMem_submodule hk L]

omit [DecidableEq V] in
/-- The chart-count identity behind regularity: charts cover the neighbourhood
`2 ^ (ell - 1)` times. -/
theorem card_grChart_eq_card_adjacent_mul (hell : 0 < ell) (L : GrVertex ell V) :
    Fintype.card (GrChart L) =
      (Finset.univ.filter (GrVertex.Adjacent L)).card * 2 ^ (ell - 1) := by
  classical
  have hfib : Fintype.card (GrChart L) =
      ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
        (Finset.univ.filter fun p : GrChart L => p.vertex = L').card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise
      (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.adjacent_vertex⟩)
  rw [hfib, Finset.sum_congr rfl fun L' hL' =>
      card_filter_grChart_eq hell (Finset.mem_filter.1 hL').2,
    Finset.sum_const, smul_eq_mul]

/-- The arithmetic behind regularity, with `ell = t + 1` so that the exponents need no truncated
subtraction. -/
theorem grDegree_mul_two_pow (t m : ℕ) :
    grDegree (t + 1) m * 2 ^ t = (2 ^ (t + 1) - 1) * (2 ^ (t + 1 + m) - 2 ^ (t + 1)) := by
  rw [grDegree, mul_assoc]
  congr 1
  rw [Nat.sub_mul]
  congr 1
  · rw [← pow_add]
    congr 1
    omega
  · rw [pow_succ]
    ring

omit [DecidableEq V] in
/-- **The Grassmann graph is `grDegree ell m`-regular.** -/
theorem card_adjacent_eq_grDegree {m : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m) (L : GrVertex ell V) :
    (Finset.univ.filter (GrVertex.Adjacent L)).card = grDegree ell m := by
  obtain ⟨t, rfl⟩ : ∃ t, ell = t + 1 := ⟨ell - 1, by omega⟩
  have hcount := card_grChart_eq_card_adjacent_mul hell L
  rw [card_grChart hk L, Nat.add_sub_cancel] at hcount
  refine Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ t by positivity) ?_
  rw [grDegree_mul_two_pow]
  exact hcount.symm

end Counting

/-- The degree is positive once `ell ≥ 1` and the ambient space is strictly larger. -/
theorem grDegree_pos {m : ℕ} (hell : 0 < ell) (hm : 0 < m) : 0 < grDegree ell m := by
  have h1 : 2 ≤ 2 ^ ell := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) hell
  have h2 : 4 ≤ 2 ^ (m + 1) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Nat.mul_pos (by omega) (by omega)

/-- The Grassmann graph is nonempty as soon as `ell` does not exceed the ambient
dimension. -/
theorem card_grVertex_pos [Fintype V] [DecidableEq V]
    (hell : ell ≤ Module.finrank F2 V) : 0 < Fintype.card (GrVertex ell V) := by
  classical
  have _ : Module.Finite F2 V := Module.Finite.of_finite
  set b := Module.finBasis F2 V with hb
  have hli : LinearIndependent F2 fun i : Fin ell => b (Fin.castLE hell i) :=
    b.linearIndependent.comp _ (Fin.castLE_injective hell)
  refine Fintype.card_pos_iff.2 ⟨⟨Submodule.span F2
    (Set.range fun i : Fin ell => b (Fin.castLE hell i)), ?_⟩⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

end Grassmann
