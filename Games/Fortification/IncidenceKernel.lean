import Games.Fortification.Projection

/-!
# The walk kernel of an incidence structure

`Games.Fortification.Concatenation` presents a bi-regular bipartite graph as an `Incidence`:
`nbr w s` is the `s`-th neighbour of `w`, and `rev x i` is the `i`-th way of writing `x` as a
neighbour.  `Games.Fortification.Fortifier` presents the same graph as a `WalkKernel`.  This file
connects the two (`Incidence.kernel`), so that "`H₁` is a fortifier" can be said about the graph
a concatenation is performed with.  It also proves the counting step behind equation (3.1) of
Bhangale–Saptharishi–Varma–Venkat (BSVV), *On fortification of projection games*
(`Incidence.card_filter_rev_mem`): the number of incidences of `x` with left endpoint in `S` is
`|S|·|Sl|` times the probability that the walk from `S` reaches `x`.

The connection needs one property that `Incidence` does not record: that `rev x` enumerates the
incidences of `x` exactly once.  Without it `rev` is just some family of incidences and the
graph need not be right-regular at all.  That property is `Incidence.IsProper`, and it is what
makes the column sums of the kernel constant.
-/

namespace Games.Fortification

open Games
open scoped BigOperators

noncomputable section

namespace Incidence

variable {W X Sl I : Type*} [Fintype W] [Fintype X] [Fintype Sl] [Fintype I]

/-- **The reverse indexing is an enumeration.**

`rev x` lists each incidence `(w, s)` of `x` exactly once.  Together with `Incidence.spec` (which
says every listed pair *is* an incidence of `x`) this says `rev x : I ≃ {(w,s) | nbr w s = x}`,
i.e. the graph is right-regular of degree `|I|`. -/
structure IsProper (H : Incidence W X Sl I) : Prop where
  /-- No incidence is listed twice. -/
  inj : ∀ x : X, Function.Injective (H.rev x)
  /-- Every incidence is listed. -/
  surj : ∀ (x : X) (w : W) (s : Sl), H.nbr w s = x → ∃ i, H.rev x i = (w, s)

variable [DecidableEq X]

/-- The number of slots in which `w` sees `x`; the adjacency multiplicity. -/
def deg (H : Incidence W X Sl I) (w : W) (x : X) : ℕ :=
  (Finset.univ.filter fun s => H.nbr w s = x).card

/-- Left-regularity: every left vertex has `|Sl|` slots. -/
theorem sum_deg_right (H : Incidence W X Sl I) (w : W) :
    (∑ x, H.deg w x) = Fintype.card Sl := by
  classical
  unfold deg
  rw [← Finset.card_univ (α := Sl)]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun s => H.nbr w s) (s := (Finset.univ : Finset Sl))
    (t := (Finset.univ : Finset X)) (fun s _ => Finset.mem_univ _)).symm

/-- Both ways of counting the incidences of `x`. -/
theorem sum_deg_eq_card_filter (H : Incidence W X Sl I) (x : X) :
    (∑ w, H.deg w x) =
      (Finset.univ.filter fun ws : W × Sl => H.nbr ws.1 ws.2 = x).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [deg, Finset.card_filter]

/-- Right-regularity, from properness: every right vertex has `|I|` incidences. -/
theorem sum_deg_left (H : Incidence W X Sl I) (hp : H.IsProper) (x : X) :
    (∑ w, H.deg w x) = Fintype.card I := by
  classical
  rw [H.sum_deg_eq_card_filter x, ← Finset.card_univ (α := I)]
  refine (Finset.card_bij (fun i _ => H.rev x i) ?_ ?_ ?_).symm
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact H.spec x i
  · intro i _ j _ hij
    exact hp.inj x hij
  · intro ws hws
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hws
    obtain ⟨i, hi⟩ := hp.surj x ws.1 ws.2 hws
    exact ⟨i, Finset.mem_univ i, by simpa using hi⟩

/-- Both ways of counting the incidences of `x` whose left endpoint lies in `S`. -/
theorem sum_deg_mem_eq_card_filter (H : Incidence W X Sl I) (S : Finset W) (x : X) :
    (∑ w ∈ S, H.deg w x) =
      ((S ×ˢ (Finset.univ : Finset Sl)).filter fun ws => H.nbr ws.1 ws.2 = x).card := by
  classical
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun w _ => by rw [deg, Finset.card_filter]

/-- **The `S`-restricted right-regularity count.**  The incidences of `x` whose left endpoint
lies in `S` are enumerated, exactly once each, by the reverse indices `i` with `rev x i` landing
in `S`.  This is the counting fact behind BSVV equation (3.1). -/
theorem sum_deg_mem [DecidableEq W] (H : Incidence W X Sl I) (hp : H.IsProper) (S : Finset W)
    (x : X) :
    (∑ w ∈ S, H.deg w x) =
      (Finset.univ.filter fun i : I => (H.rev x i).1 ∈ S).card := by
  classical
  rw [H.sum_deg_mem_eq_card_filter S x]
  refine (Finset.card_bij (fun i _ => H.rev x i) ?_ ?_ ?_).symm
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hi, H.spec x i⟩
  · intro i _ j _ hij
    exact hp.inj x hij
  · intro ws hws
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hws
    obtain ⟨i, hi⟩ := hp.surj x ws.1 ws.2 hws.2
    refine ⟨i, ?_, by simpa using hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi]
    exact hws.1

/-- Double counting the incidences of the whole graph: `|W|·|Sl| = |X|·|I|`. -/
theorem card_mul_card (H : Incidence W X Sl I) (hp : H.IsProper) :
    Fintype.card W * Fintype.card Sl = Fintype.card X * Fintype.card I := by
  classical
  have h1 : (∑ w : W, ∑ x : X, H.deg w x) = Fintype.card W * Fintype.card Sl := by
    rw [Finset.sum_congr rfl fun w _ => H.sum_deg_right w, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have h2 : (∑ x : X, ∑ w : W, H.deg w x) = Fintype.card X * Fintype.card I := by
    rw [Finset.sum_congr rfl fun x _ => H.sum_deg_left hp x, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [← h1, ← h2, Finset.sum_comm]

/-- **The walk kernel of a proper incidence structure.**  `step w x` is the probability that a
uniformly random slot of `w` points at `x`. -/
def kernel (H : Incidence W X Sl I) (hp : H.IsProper) [Nonempty Sl] [Nonempty X] :
    WalkKernel W X where
  step := fun w x => (H.deg w x : ℝ) / (Fintype.card Sl : ℝ)
  nonneg := fun w x => by positivity
  row_sum := fun w => by
    have hSl : (0 : ℝ) < (Fintype.card Sl : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [← Finset.sum_div]
    have : (∑ x, (H.deg w x : ℝ)) = (Fintype.card Sl : ℝ) := by
      rw [← Nat.cast_sum, H.sum_deg_right w]
    rw [this, div_self (ne_of_gt hSl)]
  col_sum := fun x => by
    have hSl : (0 : ℝ) < (Fintype.card Sl : ℝ) := by exact_mod_cast Fintype.card_pos
    have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [← Finset.sum_div]
    have hsum : (∑ w, (H.deg w x : ℝ)) = (Fintype.card I : ℝ) := by
      rw [← Nat.cast_sum, H.sum_deg_left hp x]
    rw [hsum]
    have hcards : (Fintype.card W : ℝ) * (Fintype.card Sl : ℝ) =
        (Fintype.card X : ℝ) * (Fintype.card I : ℝ) := by
      exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) (H.card_mul_card hp)
    field_simp
    linarith [hcards]

@[simp]
theorem kernel_step (H : Incidence W X Sl I) (hp : H.IsProper) [Nonempty Sl] [Nonempty X]
    (w : W) (x : X) :
    (H.kernel hp).step w x = (H.deg w x : ℝ) / (Fintype.card Sl : ℝ) := rfl

/-- The distribution "pick `w` uniform in `S`, then a uniform slot of `w`" assigns to `x` the
fraction of the `|S|·|Sl|` such choices that land on `x`. -/
theorem fromSet_kernel_apply [DecidableEq W] (H : Incidence W X Sl I) (hp : H.IsProper)
    [Nonempty Sl] [Nonempty X] (S : Finset W) (x : X) :
    (H.kernel hp).fromSet S x =
      ((∑ w ∈ S, H.deg w x : ℕ) : ℝ) / ((S.card : ℝ) * (Fintype.card Sl : ℝ)) := by
  classical
  have hstep : ∀ w : W,
      (if w ∈ S then 1 / (S.card : ℝ) else 0) * (H.kernel hp).step w x =
        if w ∈ S then (H.deg w x : ℝ) / ((S.card : ℝ) * (Fintype.card Sl : ℝ)) else 0 := by
    intro w
    by_cases hw : w ∈ S
    · simp only [hw, ite_true, kernel_step]
      ring
    · simp [hw]
  have hunfold : (H.kernel hp).fromSet S x =
      ∑ w, (if w ∈ S then 1 / (S.card : ℝ) else 0) * (H.kernel hp).step w x := rfl
  rw [hunfold, Finset.sum_congr rfl fun w _ => hstep w, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.sum_div, Nat.cast_sum]

/-- **BSVV equation (3.1), the counting step.**  The number of reverse indices of `x` landing in
`S` is `|S|·|Sl|` times the probability that the walk from `S` reaches `x`. -/
theorem card_filter_rev_mem [DecidableEq W] (H : Incidence W X Sl I) (hp : H.IsProper)
    [Nonempty Sl] [Nonempty X] (S : Finset W) (x : X) :
    ((Finset.univ.filter fun i : I => (H.rev x i).1 ∈ S).card : ℝ) =
      (S.card : ℝ) * (Fintype.card Sl : ℝ) * (H.kernel hp).fromSet S x := by
  classical
  have hSl : (0 : ℝ) < (Fintype.card Sl : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [H.fromSet_kernel_apply hp S x, ← H.sum_deg_mem hp S x]
  by_cases hS : S.card = 0
  · have hempty : S = ∅ := Finset.card_eq_zero.mp hS
    simp [hempty]
  · have hScard : (0 : ℝ) < (S.card : ℝ) := by
      have : 0 < S.card := Nat.pos_of_ne_zero hS
      exact_mod_cast this
    field_simp

end Incidence

end

end Games.Fortification
