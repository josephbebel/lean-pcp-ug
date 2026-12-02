import Games.BVY.ClassicalFortification

/-!
# Biregularization of a graphical game

This file proves Lemma 2.10 (biregularization lemma, graphical case) of Bavarian–Vidick–Yuen,
*Parallel repetition via fortification: analytic view and the quantum case* (arXiv:1603.05349),
following its proof in Appendix A. Only the classical value is treated.

> Let `G` be a graphical game with edge set `E`.  There is a biregular game `G_int` with question
> sets of size `|E|`, the same answer alphabets, and `val(G_int) = val(G)`.

The classical fortification theorem (Theorem 1.2, `isWeaklyFortifiedE_game`) assumes
`IsBiregular G.q`; this file shows that for a graphical game the assumption costs nothing.

## The construction

A **graphical game** is one whose question law is uniform on a set of edges: there is a finite
edge type `Ed` with endpoint maps `ex : Ed → X`, `ey : Ed → Y` and
`G.q = (uniform Ed).map (fun e => (ex e, ey e))`.  Multiple edges between the same pair are
allowed, as the remark after Lemma 2.10 of the paper requires: `Ed` is an abstract type, not a
subset of `X × Y`.

`biregGame` is the concatenation of `G` with the two "edge-splitting" graphs: Alice's outer
question is an edge incident to `x`, drawn uniformly among the `deg x` of them, and her answer is
a label for the single inner question `x` at that edge.  So both outer question sets are `Ed`,
both answer alphabets are unchanged, and the question law is

`μ_int(e₁, e₂) = E_{e ∼ Ed} [ex e = ex e₁]/deg(ex e) · [ey e = ey e₂]/deg(ey e)`.

This is not an instance of `ConcatData`: the index law (uniform on the edges at `x`) depends on
`x`, whereas a `ConcatData` has one index law for all inner questions.  The value computation is
therefore done directly.

Everything is derived from one computation, `sum_qBireg`, which evaluates the bilinear form of the
new question law.  Its three instances give the mass, the uniform marginals (`isBiregular_qBireg`),
and both inequalities behind `biregular_graphical`.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

section Bireg

variable {X Y A B Ed : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ed]
variable [DecidableEq X] [DecidableEq Y]

/-! ## Degrees and fibre averages -/

/-- The number of edges at an inner question of Alice's. -/
def degX (ex : Ed → X) (x : X) : ℕ :=
  (Finset.univ.filter (fun e : Ed => ex e = x)).card

/-- The number of edges at an inner question of Bob's. -/
def degY (ey : Ed → Y) (y : Y) : ℕ :=
  (Finset.univ.filter (fun e : Ed => ey e = y)).card

omit [Fintype X] in
theorem degX_pos (ex : Ed → X) (e : Ed) : 0 < degX ex (ex e) := by
  classical
  refine Finset.card_pos.mpr ⟨e, ?_⟩
  simp [Finset.mem_filter]

omit [Fintype Y] in
theorem degY_pos (ey : Ed → Y) (e : Ed) : 0 < degY ey (ey e) := by
  classical
  refine Finset.card_pos.mpr ⟨e, ?_⟩
  simp [Finset.mem_filter]

/-- The average of a function on edges over the edges at a given inner question of Alice's. -/
def avgX (ex : Ed → X) (u : Ed → ℝ) (x : X) : ℝ :=
  (∑ e₁ : Ed, if ex e₁ = x then u e₁ else 0) / (degX ex x : ℝ)

/-- The average of a function on edges over the edges at a given inner question of Bob's. -/
def avgY (ey : Ed → Y) (v : Ed → ℝ) (y : Y) : ℝ :=
  (∑ e₂ : Ed, if ey e₂ = y then v e₂ else 0) / (degY ey y : ℝ)

omit [Fintype X] in
theorem avgX_one (ex : Ed → X) (e : Ed) : avgX ex (fun _ => 1) (ex e) = 1 := by
  classical
  have hpos : (0 : ℝ) < (degX ex (ex e) : ℝ) := by exact_mod_cast degX_pos ex e
  unfold avgX degX
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt hpos)

omit [Fintype Y] in
theorem avgY_one (ey : Ed → Y) (e : Ed) : avgY ey (fun _ => 1) (ey e) = 1 := by
  classical
  have hpos : (0 : ℝ) < (degY ey (ey e) : ℝ) := by exact_mod_cast degY_pos ey e
  unfold avgY degY
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt hpos)

omit [Fintype X] in
theorem avgX_le_one (ex : Ed → X) {u : Ed → ℝ} (h1 : ∀ e, u e ≤ 1) (x : X) :
    avgX ex u x ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos (degX ex x) with hd | hd
  · unfold avgX
    rw [hd]
    norm_num
  · have hpos : (0 : ℝ) < (degX ex x : ℝ) := by exact_mod_cast hd
    unfold avgX
    rw [div_le_one hpos]
    calc (∑ e₁ : Ed, if ex e₁ = x then u e₁ else 0)
        ≤ ∑ e₁ : Ed, if ex e₁ = x then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun e₁ _ => ?_
          by_cases hh : ex e₁ = x
          · rw [ite_eq_left hh, ite_eq_left hh]; exact h1 e₁
          · rw [ite_eq_right hh, ite_eq_right hh]
      _ = (degX ex x : ℝ) := by
          unfold degX
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

omit [Fintype X] in
theorem avgX_nonneg (ex : Ed → X) {u : Ed → ℝ} (h0 : ∀ e, 0 ≤ u e) (x : X) :
    0 ≤ avgX ex u x := by
  unfold avgX
  refine div_nonneg (Finset.sum_nonneg fun e₁ _ => ?_) (by positivity)
  split
  · exact h0 e₁
  · exact le_rfl

omit [Fintype Y] in
theorem avgY_le_one (ey : Ed → Y) {v : Ed → ℝ} (h1 : ∀ e, v e ≤ 1) (y : Y) :
    avgY ey v y ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos (degY ey y) with hd | hd
  · unfold avgY
    rw [hd]
    norm_num
  · have hpos : (0 : ℝ) < (degY ey y : ℝ) := by exact_mod_cast hd
    unfold avgY
    rw [div_le_one hpos]
    calc (∑ e₂ : Ed, if ey e₂ = y then v e₂ else 0)
        ≤ ∑ e₂ : Ed, if ey e₂ = y then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun e₂ _ => ?_
          by_cases hh : ey e₂ = y
          · rw [ite_eq_left hh, ite_eq_left hh]; exact h1 e₂
          · rw [ite_eq_right hh, ite_eq_right hh]
      _ = (degY ey y : ℝ) := by
          unfold degY
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

omit [Fintype Y] in
theorem avgY_nonneg (ey : Ed → Y) {v : Ed → ℝ} (h0 : ∀ e, 0 ≤ v e) (y : Y) :
    0 ≤ avgY ey v y := by
  unfold avgY
  refine div_nonneg (Finset.sum_nonneg fun e₂ _ => ?_) (by positivity)
  split
  · exact h0 e₂
  · exact le_rfl

/-! ## The edge-splitting law -/

/-- The uniform law on the edges at `ex e`. -/
def fiberX (ex : Ed → X) (e : Ed) : FDist Ed where
  p := fun e₁ => if ex e₁ = ex e then ((degX ex (ex e) : NNReal))⁻¹ else 0
  mass_one := by
    classical
    have hd : degX ex (ex e) ≠ 0 := Nat.pos_iff_ne_zero.mp (degX_pos ex e)
    have hne : ((degX ex (ex e) : NNReal)) ≠ 0 := by exact_mod_cast hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    show ((degX ex (ex e) : ℕ) : NNReal) * _ = 1
    rw [mul_inv_cancel₀ hne]

/-- The uniform law on the edges at `ey e`. -/
def fiberY (ey : Ed → Y) (e : Ed) : FDist Ed where
  p := fun e₂ => if ey e₂ = ey e then ((degY ey (ey e) : NNReal))⁻¹ else 0
  mass_one := by
    classical
    have hd : degY ey (ey e) ≠ 0 := Nat.pos_iff_ne_zero.mp (degY_pos ey e)
    have hne : ((degY ey (ey e) : NNReal)) ≠ 0 := by exact_mod_cast hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    show ((degY ey (ey e) : ℕ) : NNReal) * _ = 1
    rw [mul_inv_cancel₀ hne]

/-- The step weight of Alice's edge-splitting graph, as a real number. -/
def stepX (ex : Ed → X) (e e₁ : Ed) : ℝ :=
  if ex e₁ = ex e then 1 / (degX ex (ex e) : ℝ) else 0

/-- The step weight of Bob's edge-splitting graph. -/
def stepY (ey : Ed → Y) (e e₂ : Ed) : ℝ :=
  if ey e₂ = ey e then 1 / (degY ey (ey e) : ℝ) else 0

omit [Fintype X] in
theorem fiberX_coe (ex : Ed → X) (e e₁ : Ed) :
    (((fiberX ex e).p e₁ : NNReal) : ℝ) = stepX ex e e₁ := by
  unfold fiberX stepX
  by_cases h : ex e₁ = ex e <;> simp [h, one_div]

omit [Fintype Y] in
theorem fiberY_coe (ey : Ed → Y) (e e₂ : Ed) :
    (((fiberY ey e).p e₂ : NNReal) : ℝ) = stepY ey e e₂ := by
  unfold fiberY stepY
  by_cases h : ey e₂ = ey e <;> simp [h, one_div]

omit [Fintype X] in
/-- Summing a function against Alice's step weight is averaging over the fibre. -/
theorem sum_stepX (ex : Ed → X) (u : Ed → ℝ) (e : Ed) :
    (∑ e₁ : Ed, stepX ex e e₁ * u e₁) = avgX ex u (ex e) := by
  classical
  unfold stepX avgX
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  by_cases h : ex e₁ = ex e
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp

omit [Fintype Y] in
theorem sum_stepY (ey : Ed → Y) (v : Ed → ℝ) (e : Ed) :
    (∑ e₂ : Ed, stepY ey e e₂ * v e₂) = avgY ey v (ey e) := by
  classical
  unfold stepY avgY
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  by_cases h : ey e₂ = ey e
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp

variable [Nonempty Ed]

/-- **The question law of the biregularized game**: pick an edge, then split each endpoint. -/
def qBireg (ex : Ed → X) (ey : Ed → Y) : FDist (Ed × Ed) :=
  (FDist.uniform Ed).bind (fun e => (fiberX ex e).prod (fiberY ey e))

omit [Fintype X] [Fintype Y] in
theorem qBireg_coe (ex : Ed → X) (ey : Ed → Y) (z : Ed × Ed) :
    ((qBireg ex ey).p z : ℝ) =
      ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) * (stepX ex e z.1 * stepY ey e z.2) := by
  classical
  unfold qBireg
  rw [FDist.bind_apply]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [FDist.prod_apply]
  push_cast
  rw [FDist.uniform_apply, fiberX_coe, fiberY_coe]
  push_cast
  rw [one_div]

omit [Fintype X] [Fintype Y] in
/-- The bilinear form of the biregularized question law, with a weight depending on the two
*inner* questions, is the corresponding average over edges of the fibre averages. -/
theorem sum_qBireg (ex : Ed → X) (ey : Ed → Y) (K : X → Y → ℝ) (u v : Ed → ℝ) :
    (∑ z : Ed × Ed, ((qBireg ex ey).p z : ℝ) * (K (ex z.1) (ey z.2) * u z.1 * v z.2)) =
      ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) *
        (K (ex e) (ey e) * avgX ex u (ex e) * avgY ey v (ey e)) := by
  classical
  set N := (1 / (Fintype.card Ed : ℝ)) with hN
  -- Expand the law and exchange the order of summation.
  have hexp : (∑ z : Ed × Ed, ((qBireg ex ey).p z : ℝ) * (K (ex z.1) (ey z.2) * u z.1 * v z.2)) =
      ∑ e : Ed, ∑ e₁ : Ed, ∑ e₂ : Ed,
        N * (stepX ex e e₁ * stepY ey e e₂) * (K (ex e₁) (ey e₂) * u e₁ * v e₂) := by
    rw [Fintype.sum_prod_type]
    rw [show (∑ e₁ : Ed, ∑ e₂ : Ed,
          ((qBireg ex ey).p (e₁, e₂) : ℝ) * (K (ex e₁) (ey e₂) * u e₁ * v e₂)) =
        ∑ e₁ : Ed, ∑ e₂ : Ed, ∑ e : Ed,
          N * (stepX ex e e₁ * stepY ey e e₂) * (K (ex e₁) (ey e₂) * u e₁ * v e₂) from
      Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => by
        rw [qBireg_coe ex ey (e₁, e₂), Finset.sum_mul]]
    calc (∑ e₁ : Ed, ∑ e₂ : Ed, ∑ e : Ed,
            N * (stepX ex e e₁ * stepY ey e e₂) * (K (ex e₁) (ey e₂) * u e₁ * v e₂))
        = ∑ e₁ : Ed, ∑ e : Ed, ∑ e₂ : Ed,
            N * (stepX ex e e₁ * stepY ey e e₂) * (K (ex e₁) (ey e₂) * u e₁ * v e₂) :=
          Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
      _ = ∑ e : Ed, ∑ e₁ : Ed, ∑ e₂ : Ed,
            N * (stepX ex e e₁ * stepY ey e e₂) * (K (ex e₁) (ey e₂) * u e₁ * v e₂) :=
          Finset.sum_comm
  rw [hexp]
  refine Finset.sum_congr rfl fun e _ => ?_
  -- The step weights force the inner questions to be those of `e`.
  have hK : ∀ e₁ e₂ : Ed,
      N * (stepX ex e e₁ * stepY ey e e₂) * (K (ex e₁) (ey e₂) * u e₁ * v e₂) =
        N * K (ex e) (ey e) * ((stepX ex e e₁ * u e₁) * (stepY ey e e₂ * v e₂)) := by
    intro e₁ e₂
    by_cases h1 : ex e₁ = ex e
    · by_cases h2 : ey e₂ = ey e
      · rw [h1, h2]; ring
      · unfold stepY
        rw [ite_eq_right h2]; ring
    · unfold stepX
      rw [ite_eq_right h1]; ring
  rw [Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => hK e₁ e₂]
  rw [show (∑ e₁ : Ed, ∑ e₂ : Ed, N * K (ex e) (ey e) *
        ((stepX ex e e₁ * u e₁) * (stepY ey e e₂ * v e₂))) =
      (N * K (ex e) (ey e)) *
        ((∑ e₁ : Ed, stepX ex e e₁ * u e₁) * (∑ e₂ : Ed, stepY ey e e₂ * v e₂)) from ?_]
  · rw [sum_stepX, sum_stepY]
    ring
  · rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]

/-! ## The biregularized game -/

/-- **The biregularized game.**  Both question sets are the edge set; the constraint is the inner
one applied to the endpoints of the two edges. -/
def biregGame (ex : Ed → X) (ey : Ed → Y) (G : Game X Y A B) : Game Ed Ed A B where
  q := qBireg ex ey
  accept := fun e₁ e₂ a b => G.accept (ex e₁) (ey e₂) a b

@[simp] theorem biregGame_q (ex : Ed → X) (ey : Ed → Y) (G : Game X Y A B) :
    (biregGame ex ey G).q = qBireg ex ey := rfl

/-! ## Row and column sums of the edge-splitting weights -/

omit [Nonempty Ed] [Fintype X] in
theorem sum_stepX_row (ex : Ed → X) (e : Ed) : (∑ e₁ : Ed, stepX ex e e₁) = 1 := by
  have h := sum_stepX ex (fun _ => (1 : ℝ)) e
  rw [avgX_one ex e] at h
  rw [← h]
  exact Finset.sum_congr rfl fun e₁ _ => by ring

omit [Nonempty Ed] [Fintype Y] in
theorem sum_stepY_row (ey : Ed → Y) (e : Ed) : (∑ e₂ : Ed, stepY ey e e₂) = 1 := by
  have h := sum_stepY ey (fun _ => (1 : ℝ)) e
  rw [avgY_one ey e] at h
  rw [← h]
  exact Finset.sum_congr rfl fun e₂ _ => by ring

omit [Nonempty Ed] [Fintype X] in
theorem sum_stepX_col (ex : Ed → X) (e₀ : Ed) : (∑ e : Ed, stepX ex e e₀) = 1 := by
  classical
  unfold stepX
  have hpos : (0 : ℝ) < (degX ex (ex e₀) : ℝ) := by exact_mod_cast degX_pos ex e₀
  rw [show (∑ e : Ed, if ex e₀ = ex e then 1 / (degX ex (ex e) : ℝ) else 0) =
      ∑ e : Ed, (if ex e = ex e₀ then 1 / (degX ex (ex e₀) : ℝ) else 0) from
    Finset.sum_congr rfl fun e _ => by
      by_cases h : ex e = ex e₀
      · rw [ite_eq_left h.symm, ite_eq_left h, h]
      · rw [ite_eq_right (fun hc => h hc.symm), ite_eq_right h]]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  show (degX ex (ex e₀) : ℝ) * _ = 1
  field_simp

omit [Nonempty Ed] [Fintype Y] in
theorem sum_stepY_col (ey : Ed → Y) (e₀ : Ed) : (∑ e : Ed, stepY ey e e₀) = 1 := by
  classical
  unfold stepY
  have hpos : (0 : ℝ) < (degY ey (ey e₀) : ℝ) := by exact_mod_cast degY_pos ey e₀
  rw [show (∑ e : Ed, if ey e₀ = ey e then 1 / (degY ey (ey e) : ℝ) else 0) =
      ∑ e : Ed, (if ey e = ey e₀ then 1 / (degY ey (ey e₀) : ℝ) else 0) from
    Finset.sum_congr rfl fun e _ => by
      by_cases h : ey e = ey e₀
      · rw [ite_eq_left h.symm, ite_eq_left h, h]
      · rw [ite_eq_right (fun hc => h hc.symm), ite_eq_right h]]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  show (degY ey (ey e₀) : ℝ) * _ = 1
  field_simp

omit [Fintype X] [Fintype Y] in
/-- **The biregularized game is bi-regular**: both marginals of its question law are uniform on
the edge set. -/
theorem isBiregular_qBireg (ex : Ed → X) (ey : Ed → Y) : IsBiregular (qBireg ex ey) := by
  classical
  have hN : (0 : ℝ) < (Fintype.card Ed : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro e₁
    rw [Finset.sum_congr rfl fun e₂ _ => qBireg_coe ex ey (e₁, e₂)]
    rw [Finset.sum_comm]
    rw [show (∑ e : Ed, ∑ e₂ : Ed,
          (1 / (Fintype.card Ed : ℝ)) * (stepX ex e e₁ * stepY ey e e₂)) =
        ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) * stepX ex e e₁ from
      Finset.sum_congr rfl fun e _ => by
        rw [show (∑ e₂ : Ed, (1 / (Fintype.card Ed : ℝ)) * (stepX ex e e₁ * stepY ey e e₂)) =
            ((1 / (Fintype.card Ed : ℝ)) * stepX ex e e₁) * ∑ e₂ : Ed, stepY ey e e₂ from by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e₂ _ => by ring]
        rw [sum_stepY_row ey e, mul_one]]
    rw [← Finset.mul_sum, sum_stepX_col ex e₁, mul_one]
  · intro e₂
    rw [Finset.sum_congr rfl fun e₁ _ => qBireg_coe ex ey (e₁, e₂)]
    rw [Finset.sum_comm]
    rw [show (∑ e : Ed, ∑ e₁ : Ed,
          (1 / (Fintype.card Ed : ℝ)) * (stepX ex e e₁ * stepY ey e e₂)) =
        ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) * stepY ey e e₂ from
      Finset.sum_congr rfl fun e _ => by
        rw [show (∑ e₁ : Ed, (1 / (Fintype.card Ed : ℝ)) * (stepX ex e e₁ * stepY ey e e₂)) =
            ((1 / (Fintype.card Ed : ℝ)) * stepY ey e e₂) * ∑ e₁ : Ed, stepX ex e e₁ from by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e₁ _ => by ring]
        rw [sum_stepX_row ex e, mul_one]]
    rw [← Finset.mul_sum, sum_stepY_col ey e₂, mul_one]

/-! ## Graphical games -/

/-- **A graphical game**: the questions are a uniformly random edge of a bipartite (multi-)graph.
`Ed` is an abstract finite type of edges with endpoint maps, so parallel edges are allowed. -/
def IsGraphical (G : Game X Y A B) (ex : Ed → X) (ey : Ed → Y) : Prop :=
  G.q = (FDist.uniform Ed).map (fun e => (ex e, ey e))

/-- Expectations against a graphical game's question law are averages over the edges. -/
theorem sum_graphical {G : Game X Y A B} {ex : Ed → X} {ey : Ed → Y}
    (h : IsGraphical G ex ey) (φ : X → Y → ℝ) :
    (∑ z : X × Y, ((G.q.p z : NNReal) : ℝ) * φ z.1 z.2) =
      ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) * φ (ex e) (ey e) := by
  classical
  have hp : ∀ z : X × Y, ((G.q.p z : NNReal) : ℝ) =
      ∑ e : Ed, (if (ex e, ey e) = z then (1 / (Fintype.card Ed : ℝ)) else 0) := by
    intro z
    rw [h, FDist.map_apply]
    show ((FDist.uniform Ed).prob (fun e => (ex e, ey e) = z)) = _
    rw [FDist.prob_eq_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hh : (ex e, ey e) = z
    · rw [ite_eq_left hh, ite_eq_left hh, FDist.uniform_apply]
      push_cast
      rw [one_div]
    · rw [ite_eq_right hh, ite_eq_right hh]
  rw [Finset.sum_congr rfl fun z _ => by rw [hp z, Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show (∑ z : X × Y, (if (ex e, ey e) = z then (1 / (Fintype.card Ed : ℝ)) else 0) *
        φ z.1 z.2) =
      ∑ z : X × Y, (if (ex e, ey e) = z then
        (1 / (Fintype.card Ed : ℝ)) * φ z.1 z.2 else 0) from
    Finset.sum_congr rfl fun z _ => by
      by_cases hh : (ex e, ey e) = z
      · rw [ite_eq_left hh, ite_eq_left hh]
      · rw [ite_eq_right hh, ite_eq_right hh, zero_mul]]
  rw [Finset.sum_ite_eq (Finset.univ : Finset (X × Y)) (ex e, ey e)
    fun z => (1 / (Fintype.card Ed : ℝ)) * φ z.1 z.2]
  simp

/-! ## The value of the biregularized game -/

omit [DecidableEq X] [DecidableEq Y] in
/-- The win probability, as a weighted sum of the acceptance indicator. -/
theorem winProb_eq_sum (G : Game X Y A B) (σ : Strategy X Y A B) :
    G.winProb σ =
      ∑ z : X × Y, ((G.q.p z : NNReal) : ℝ) *
        (if G.accept z.1 z.2 (σ.1 z.1) (σ.2 z.2) then (1 : ℝ) else 0) := by
  classical
  unfold Game.winProb
  rw [FDist.prob_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hh : G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2) <;> simp [Game.wins] at hh ⊢ <;> simp [hh]

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq X] [DecidableEq Y] in
/-- The acceptance indicator, expanded over the answer alphabets. -/
theorem accW_expand (G : Game X Y A B) (x : X) (y : Y) (a' : A) (b' : B) :
    (if G.accept x y a' b' then (1 : ℝ) else 0) =
      ∑ a : A, ∑ b : B, accW G x y a b *
        (if a' = a then (1 : ℝ) else 0) * (if b' = b then (1 : ℝ) else 0) := by
  classical
  have hb : ∀ a : A, (∑ b : B, accW G x y a b *
      (if a' = a then (1 : ℝ) else 0) * (if b' = b then (1 : ℝ) else 0)) =
        accW G x y a b' * (if a' = a then (1 : ℝ) else 0) := by
    intro a
    rw [show (∑ b : B, accW G x y a b * (if a' = a then (1 : ℝ) else 0) *
          (if b' = b then (1 : ℝ) else 0)) =
        ∑ b : B, (if b' = b then accW G x y a b * (if a' = a then (1 : ℝ) else 0) else 0) from
      Finset.sum_congr rfl fun b _ => by by_cases hh : b' = b <;> simp [hh]]
    rw [Finset.sum_ite_eq (Finset.univ : Finset B) b'
      fun b => accW G x y a b * (if a' = a then (1 : ℝ) else 0)]
    simp
  rw [Finset.sum_congr rfl fun a _ => hb a]
  rw [show (∑ a : A, accW G x y a b' * (if a' = a then (1 : ℝ) else 0)) =
      ∑ a : A, (if a' = a then accW G x y a b' else 0) from
    Finset.sum_congr rfl fun a _ => by by_cases hh : a' = a <;> simp [hh]]
  rw [Finset.sum_ite_eq (Finset.univ : Finset A) a' fun a => accW G x y a b']
  simp [accW]

/-- **The induced substrategy on Alice's side**: at the inner question `x`, answer as the outer
strategy labels a uniformly random edge at `x`. -/
def indX (ex : Ed → X) (p : Ed → A) : Substrategy X A where
  w := fun x a => avgX ex (fun e₁ => if p e₁ = a then (1 : ℝ) else 0) x
  nonneg := fun x a => avgX_nonneg ex (fun e₁ => by split <;> norm_num) x
  mass_le_one := by
    intro x
    classical
    have hsum : (∑ a : A, avgX ex (fun e₁ => if p e₁ = a then (1 : ℝ) else 0) x) =
        avgX ex (fun _ => (1 : ℝ)) x := by
      unfold avgX
      rw [← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [show (∑ a : A, if ex e₁ = x then (if p e₁ = a then (1 : ℝ) else 0) else 0) =
          (if ex e₁ = x then (∑ a : A, if p e₁ = a then (1 : ℝ) else 0) else 0) from ?_]
      · rw [Finset.sum_ite_eq (Finset.univ : Finset A) (p e₁) fun _ => (1 : ℝ)]
        simp
      · by_cases hh : ex e₁ = x <;> simp [hh]
    rw [hsum]
    exact avgX_le_one ex (fun _ => le_rfl) x

/-- The induced substrategy on Bob's side. -/
def indY (ey : Ed → Y) (q : Ed → B) : Substrategy Y B where
  w := fun y b => avgY ey (fun e₂ => if q e₂ = b then (1 : ℝ) else 0) y
  nonneg := fun y b => avgY_nonneg ey (fun e₂ => by split <;> norm_num) y
  mass_le_one := by
    intro y
    classical
    have hsum : (∑ b : B, avgY ey (fun e₂ => if q e₂ = b then (1 : ℝ) else 0) y) =
        avgY ey (fun _ => (1 : ℝ)) y := by
      unfold avgY
      rw [← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [show (∑ b : B, if ey e₂ = y then (if q e₂ = b then (1 : ℝ) else 0) else 0) =
          (if ey e₂ = y then (∑ b : B, if q e₂ = b then (1 : ℝ) else 0) else 0) from ?_]
      · rw [Finset.sum_ite_eq (Finset.univ : Finset B) (q e₂) fun _ => (1 : ℝ)]
        simp
      · by_cases hh : ey e₂ = y <;> simp [hh]
    rw [hsum]
    exact avgY_le_one ey (fun _ => le_rfl) y

/-- **A strategy for the biregularized game scores what its induced substrategy scores in the
inner game.**  This is the analogue of the value identity for concatenated games, proved directly
because the edge-splitting graphs have question-dependent index laws. -/
theorem winProb_biregGame_eq_valSub {G : Game X Y A B} {ex : Ed → X} {ey : Ed → Y}
    (h : IsGraphical G ex ey) (p : Ed → A) (q : Ed → B) :
    (biregGame ex ey G).winProb (p, q) = valSub G (indX ex p) (indY ey q) := by
  classical
  rw [winProb_eq_sum]
  show (∑ z : Ed × Ed, (((qBireg ex ey).p z : NNReal) : ℝ) *
      (if G.accept (ex z.1) (ey z.2) (p z.1) (q z.2) then (1 : ℝ) else 0)) = _
  -- Expand the acceptance indicator over the answer alphabets.
  have hexpand : ∀ z : Ed × Ed,
      (((qBireg ex ey).p z : NNReal) : ℝ) *
          (if G.accept (ex z.1) (ey z.2) (p z.1) (q z.2) then (1 : ℝ) else 0) =
        ∑ a : A, ∑ b : B, (((qBireg ex ey).p z : NNReal) : ℝ) *
          (accW G (ex z.1) (ey z.2) a b *
            (if p z.1 = a then (1 : ℝ) else 0) * (if q z.2 = b then (1 : ℝ) else 0)) := by
    intro z
    rw [accW_expand G (ex z.1) (ey z.2) (p z.1) (q z.2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [show (∑ z : Ed × Ed, (((qBireg ex ey).p z : NNReal) : ℝ) *
        (if G.accept (ex z.1) (ey z.2) (p z.1) (q z.2) then (1 : ℝ) else 0)) =
      ∑ a : A, ∑ b : B, ∑ z : Ed × Ed, (((qBireg ex ey).p z : NNReal) : ℝ) *
        (accW G (ex z.1) (ey z.2) a b *
          (if p z.1 = a then (1 : ℝ) else 0) * (if q z.2 = b then (1 : ℝ) else 0)) from ?_]
  · -- Apply `sum_qBireg` for each pair of inner answers.
    rw [show (∑ a : A, ∑ b : B, ∑ z : Ed × Ed, (((qBireg ex ey).p z : NNReal) : ℝ) *
          (accW G (ex z.1) (ey z.2) a b *
            (if p z.1 = a then (1 : ℝ) else 0) * (if q z.2 = b then (1 : ℝ) else 0))) =
        ∑ a : A, ∑ b : B, ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) *
          (accW G (ex e) (ey e) a b * (indX ex p).w (ex e) a * (indY ey q).w (ey e) b) from
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        sum_qBireg ex ey (fun x y => accW G x y a b)
          (fun e₁ => if p e₁ = a then (1 : ℝ) else 0)
          (fun e₂ => if q e₂ = b then (1 : ℝ) else 0)]
    -- Regroup as an average over edges, then recognize the inner game's substrategy value.
    rw [show (∑ a : A, ∑ b : B, ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) *
          (accW G (ex e) (ey e) a b * (indX ex p).w (ex e) a * (indY ey q).w (ey e) b)) =
        ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) *
          ∑ a : A, ∑ b : B,
            accW G (ex e) (ey e) a b * (indX ex p).w (ex e) a * (indY ey q).w (ey e) b from ?_]
    · rw [valSub_eq_wsum]
      unfold wsum
      rw [← sum_graphical h (fun x y => ∑ a : A, ∑ b : B,
        accW G x y a b * (indX ex p).w x a * (indY ey q).w y b)]
    · calc (∑ a : A, ∑ b : B, ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) *
              (accW G (ex e) (ey e) a b * (indX ex p).w (ex e) a * (indY ey q).w (ey e) b))
          = ∑ a : A, ∑ e : Ed, ∑ b : B, (1 / (Fintype.card Ed : ℝ)) *
              (accW G (ex e) (ey e) a b * (indX ex p).w (ex e) a * (indY ey q).w (ey e) b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ e : Ed, ∑ a : A, ∑ b : B, (1 / (Fintype.card Ed : ℝ)) *
              (accW G (ex e) (ey e) a b * (indX ex p).w (ex e) a * (indY ey q).w (ey e) b) :=
            Finset.sum_comm
        _ = ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) * ∑ a : A, ∑ b : B,
              accW G (ex e) (ey e) a b * (indX ex p).w (ex e) a * (indY ey q).w (ey e) b := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  · rw [Finset.sum_congr rfl fun z _ => hexpand z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]

omit [DecidableEq A] [DecidableEq B] in
/-- **Lifting an inner strategy** to the biregularized game loses nothing: each player answers
according to the endpoint of the edge they receive. -/
theorem winProb_biregGame_lift {G : Game X Y A B} {ex : Ed → X} {ey : Ed → Y}
    (h : IsGraphical G ex ey) (p₀ : X → A) (q₀ : Y → B) :
    (biregGame ex ey G).winProb (fun e => p₀ (ex e), fun e => q₀ (ey e)) = G.winProb (p₀, q₀) := by
  classical
  set K : X → Y → ℝ := fun x y => if G.accept x y (p₀ x) (q₀ y) then (1 : ℝ) else 0 with hK
  rw [winProb_eq_sum]
  show (∑ z : Ed × Ed, (((qBireg ex ey).p z : NNReal) : ℝ) * K (ex z.1) (ey z.2)) = _
  rw [show (∑ z : Ed × Ed, (((qBireg ex ey).p z : NNReal) : ℝ) * K (ex z.1) (ey z.2)) =
      ∑ z : Ed × Ed, (((qBireg ex ey).p z : NNReal) : ℝ) *
        (K (ex z.1) (ey z.2) * (fun _ : Ed => (1 : ℝ)) z.1 * (fun _ : Ed => (1 : ℝ)) z.2) from
    Finset.sum_congr rfl fun z _ => by ring]
  rw [sum_qBireg ex ey K (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))]
  rw [show (∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) *
        (K (ex e) (ey e) * avgX ex (fun _ => (1 : ℝ)) (ex e) *
          avgY ey (fun _ => (1 : ℝ)) (ey e))) =
      ∑ e : Ed, (1 / (Fintype.card Ed : ℝ)) * K (ex e) (ey e) from
    Finset.sum_congr rfl fun e _ => by rw [avgX_one ex e, avgY_one ey e]; ring]
  rw [← sum_graphical h K, winProb_eq_sum]

/-- **Lemma 2.10 of [BVY]** (biregularization, graphical case).

For a graphical game `G`, the biregularized game `biregGame ex ey G`, whose question sets are
both the edge type `Ed` and whose answer alphabets are those of `G`, is bi-regular and has exactly
the value of `G`.

The paper's bound `|X_int| ≤ |E| · |X|` comes from its presentation of `X_int` as
`⋃_x {x} × [d_x]`; here `X_int` is the edge type itself, so the count is exactly `|E|`. -/
theorem biregular_graphical [Nonempty A] [Nonempty B] {G : Game X Y A B}
    {ex : Ed → X} {ey : Ed → Y} (h : IsGraphical G ex ey) :
    IsBiregular (biregGame ex ey G).q ∧ (biregGame ex ey G).value = G.value := by
  classical
  refine ⟨isBiregular_qBireg ex ey, le_antisymm ?_ ?_⟩
  · refine Game.value_le_of_forall_strategy _ fun σ => ?_
    have hσ : (biregGame ex ey G).winProb σ = (biregGame ex ey G).winProb (σ.1, σ.2) := rfl
    rw [hσ, winProb_biregGame_eq_valSub h σ.1 σ.2]
    exact valSub_le_value G _ _
  · refine Game.value_le_of_forall_strategy _ fun σ => ?_
    have hσ : G.winProb σ = G.winProb (σ.1, σ.2) := rfl
    rw [hσ, ← winProb_biregGame_lift h σ.1 σ.2]
    exact Game.strategyValue_le_value _ _

end Bireg

end

end Games.BVY
