import UniqueGames.RichGames.Transport
import UniqueGames.DKKMS.Statements
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# A Unique Game of arbitrarily small value

This file constructs the low-value game used in the degeneracy analysis of the
`BundledGame`-level Theorem 1.8 in `UniqueGames.RichGames.Conjectures`: **for every `δ > 0`
there is a Unique Game all of whose assignments have value at most `δ`**, together with a Unique
Game of value `1` over the *same* alphabet size.

## Why it is needed

`UniqueGames.DKKMS.GapReduces` allows the reduction to be an arbitrary function, so a map that
decides whether the input has a good assignment and outputs a fixed YES or NO instance is a
reduction (`exists_longCodeReduction_degenerate` in `UniqueGames.RichGames.Conjectures`).  That
argument needs a Unique Game of value below `ε` over the same alphabet size as a satisfiable one.
A one-letter alphabet (the hypothesis `Gno.sA = 1` of `exists_longCodeReduction_of_degenerate`)
does not work for `ε ≤ 1`, because a Unique Game with a one-letter alphabet has value `1`
(`uniqueGame_value_eq_one_of_sA_one`); the construction below uses a common alphabet with
arbitrarily small NO value instead.

The construction works for every `ε > 0`, and `UniqueGames.RichGames.ugc_of_richTwoToOne` uses it
through `UniqueGames.RichGames.exists_gapUniqueGames`.

## The construction

The standard "linear" Unique Game on `Z_p`, `p` prime: vertices `Z_p` on both sides, all `p²`
edges, and the constraint on the edge `(i, j)` is the translation

`b_j = a_i + i · j`.

Its value is `O(p^{-1/2})`.  The proof is the usual second-moment count, and it is done here with
no asymptotics and no square roots: writing `N` for the number of satisfied edges,

* `∑_j c_j = N` where `c_j = #{i : a_i + i·j = b_j}`;
* `∑_j c_j² ≤ N + p²`, because for `i ≠ i'` the two equations pin `j` (this is the one place
  primality is used — `i - i'` must be invertible);
* Cauchy–Schwarz gives `N² ≤ p · ∑_j c_j² ≤ p·N + p³`,

whence, dividing by `p⁴`, the clean **square-free** estimate

`value² ≤ (value + 1) / p`   (`linUG_value_sq_le`).

Since `value ≤ 1` this gives `value ≤ δ` as soon as `p ≥ 2/δ²`, by contradiction — no `Real.sqrt`
anywhere.
-/

namespace UniqueGames.RichGames
open Games

open Finset
open scoped BigOperators

noncomputable section

/-! ## A one-letter Unique Game has value `1` -/

section OneLetter

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- **A Unique Game over a one-letter left alphabet is trivially satisfiable.**

If `Σ_A` is a singleton then uniqueness forces `Σ_B` to be a singleton too, and then *every*
assignment satisfies *every* edge, so the value is `1`.

This is recorded because `UniqueGames.RichGames.exists_longCodeReduction_of_degenerate` asks for
a Unique Game `Gno` with `Gno.sA = 1` and `value < ε`: by this lemma those hypotheses are jointly
unsatisfiable whenever `ε ≤ 1`, so that theorem is vacuous exactly in the range one cares about.
`exists_gapUniqueGames` below instead produces the two games over a common, *large*, alphabet. -/
theorem uniqueGame_value_eq_one_of_sA_one {LB : Type*} [Fintype LB] [DecidableEq LB]
    (G : LabelCover A B (Fin 1) LB) (h : G.IsUniqueGame) (c : LabelCover.Assignment G) :
    G.value c = 1 := by
  classical
  have hsat : ∀ e ∈ G.edges, G.satisfies c e := by
    intro e he
    obtain ⟨f, hgraph, hone⟩ := h e he
    have hb : c.labelB e.2 = f (c.labelA e.1) := by
      -- `f` is injective on a one-element domain, and every `b` has exactly one preimage,
      -- so `f` is a bijection `Fin 1 → LB`; in particular it is surjective onto a singleton.
      have hcard : (Finset.univ.filter fun a : Fin 1 => f a = c.labelB e.2).card = 1 :=
        hone _
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
      have hmem : (0 : Fin 1) ∈ Finset.univ.filter fun a : Fin 1 => f a = c.labelB e.2 := by
        rw [ha]
        have : a = (0 : Fin 1) := Subsingleton.elim _ _
        simp [this]
      have := (Finset.mem_filter.1 hmem).2
      rw [← this]
      congr 1
      exact Subsingleton.elim _ _
    exact (hgraph _ _).2 hb.symm
  rw [LabelCover.value, LabelCover.numSatisfied, Finset.filter_true_of_mem hsat]
  have hpos : (0 : ℝ) < (G.edges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 G.edges_nonempty
  field_simp

end OneLetter

/-! ## The linear Unique Game on `Z_p` -/

variable (p : ℕ) [NeZero p]

/-- **The linear Unique Game on `Z_p`**: vertices `Z_p` on both sides, all `p²` edges, and the
constraint on `(i, j)` is the translation `b_j = a_i + i·j` of `Z_p`. -/
def linUG : LabelCover (ZMod p) (ZMod p) (ZMod p) (ZMod p) where
  edges := Finset.univ
  constraint := fun e => graphOf fun x : ZMod p => x + e.1 * e.2
  edges_nonempty := Finset.univ_nonempty

@[simp] theorem linUG_edges : (linUG p).edges = Finset.univ := rfl

theorem linUG_card_edges : (linUG p).edges.card = p * p := by
  rw [linUG_edges, Finset.card_univ, Fintype.card_prod, ZMod.card]

/-- **The linear game is a Unique Game**: each constraint is the graph of a translation. -/
theorem linUG_isUniqueGame : (linUG p).IsUniqueGame := by
  classical
  intro e _he
  refine ⟨(fun x : ZMod p => x + e.1 * e.2), fun a b => mem_graphOf, fun b => ?_⟩
  have hfil : (Finset.univ.filter fun a : ZMod p => a + e.1 * e.2 = b) = {b - e.1 * e.2} := by
    ext a
    simp [Finset.mem_filter, eq_sub_iff_add_eq]
  rw [hfil, Finset.card_singleton]

variable {p}

/-- Membership in the satisfied set, unfolded. -/
theorem linUG_satisfies_iff (a b : ZMod p → ZMod p) (e : ZMod p × ZMod p) :
    (linUG p).satisfies ⟨a, b⟩ e ↔ a e.1 + e.1 * e.2 = b e.2 := mem_graphOf

/-- The number of left vertices whose edge to `j` is satisfied. -/
def satCount (a b : ZMod p → ZMod p) (j : ZMod p) : ℕ :=
  (Finset.univ.filter fun i : ZMod p => a i + i * j = b j).card

/-- The number of right vertices whose edge from `i` is satisfied. -/
def rowCount (a b : ZMod p → ZMod p) (i : ZMod p) : ℕ :=
  (Finset.univ.filter fun j : ZMod p => a i + i * j = b j).card

/-- The number of right vertices whose edges from **both** `i` and `i'` are satisfied. -/
def pairCount (a b : ZMod p → ZMod p) (i i' : ZMod p) : ℕ :=
  (Finset.univ.filter fun j : ZMod p =>
    a i + i * j = b j ∧ a i' + i' * j = b j).card

/-- The satisfied-edge count, fibred over the right vertex. -/
theorem numSatisfied_eq_sum_satCount (a b : ZMod p → ZMod p) :
    (linUG p).numSatisfied ⟨a, b⟩ = ∑ j : ZMod p, satCount a b j := by
  classical
  rw [LabelCover.numSatisfied, linUG_edges, Finset.card_filter, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [satCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i + i * j = b j
  · rw [ite_eq_left ((linUG_satisfies_iff a b (i, j)).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h ((linUG_satisfies_iff a b (i, j)).1 hc)), ite_eq_right h]

/-- The satisfied-edge count, fibred over the left vertex. -/
theorem sum_rowCount_eq_sum_satCount (a b : ZMod p → ZMod p) :
    ∑ i : ZMod p, rowCount a b i = ∑ j : ZMod p, satCount a b j := by
  classical
  simp only [rowCount, satCount, Finset.card_filter]
  exact Finset.sum_comm

/-- `pairCount i i` is `rowCount i`. -/
theorem pairCount_self (a b : ZMod p → ZMod p) (i : ZMod p) :
    pairCount a b i i = rowCount a b i := by
  rw [pairCount, rowCount]
  congr 1
  exact Finset.filter_congr fun j _ => by simp

/-- **The one place primality is used.**  For `i ≠ i'` the two equations `a_i + i·j = b_j` and
`a_{i'} + i'·j = b_j` pin `j`, because `i - i'` is invertible. -/
theorem pairCount_le_one [Fact p.Prime] (a b : ZMod p → ZMod p) {i i' : ZMod p} (h : i ≠ i') :
    pairCount a b i i' ≤ 1 := by
  classical
  rw [pairCount]
  refine Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ => ?_
  obtain ⟨h₁, h₁'⟩ := (Finset.mem_filter.1 hj₁).2
  obtain ⟨h₂, h₂'⟩ := (Finset.mem_filter.1 hj₂).2
  have e₁ : (i - i') * j₁ = a i' - a i := by
    have : a i + i * j₁ = a i' + i' * j₁ := by rw [h₁, h₁']
    linear_combination this
  have e₂ : (i - i') * j₂ = a i' - a i := by
    have : a i + i * j₂ = a i' + i' * j₂ := by rw [h₂, h₂']
    linear_combination this
  have hne : i - i' ≠ 0 := sub_ne_zero.2 h
  exact mul_left_cancel₀ hne (e₁.trans e₂.symm)

/-- The second moment of the fibre counts, expanded as a double count over pairs of left
vertices. -/
theorem sum_sq_satCount_eq (a b : ZMod p → ZMod p) :
    ∑ j : ZMod p, (satCount a b j) ^ 2
      = ∑ i : ZMod p, ∑ i' : ZMod p, pairCount a b i i' := by
  classical
  have hexp : ∀ j : ZMod p, (satCount a b j) ^ 2
      = ∑ i : ZMod p, ∑ i' : ZMod p,
          (if a i + i * j = b j then 1 else 0) * (if a i' + i' * j = b j then 1 else 0) := by
    intro j
    rw [satCount, Finset.card_filter, sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [pairCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h₁ : a i + i * j = b j <;> by_cases h₂ : a i' + i' * j = b j <;>
    simp [h₁, h₂]

/-- **The second-moment bound.**  `∑_j c_j² ≤ N + p²`. -/
theorem sum_sq_satCount_le [Fact p.Prime] (a b : ZMod p → ZMod p) :
    ∑ j : ZMod p, (satCount a b j) ^ 2
      ≤ (∑ j : ZMod p, satCount a b j) + p * p := by
  classical
  rw [sum_sq_satCount_eq, ← sum_rowCount_eq_sum_satCount]
  have hrow : ∀ i : ZMod p, ∑ i' : ZMod p, pairCount a b i i' ≤ rowCount a b i + p := by
    intro i
    rw [← Finset.add_sum_erase _ (fun i' => pairCount a b i i') (Finset.mem_univ i),
      pairCount_self]
    refine Nat.add_le_add_left ?_ _
    calc ∑ i' ∈ Finset.univ.erase i, pairCount a b i i'
        ≤ ∑ _i' ∈ Finset.univ.erase i, 1 :=
          Finset.sum_le_sum fun i' hi' =>
            pairCount_le_one a b (fun hc => (Finset.mem_erase.1 hi').1 hc.symm)
      _ = (Finset.univ.erase i).card := by simp
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ = p := by rw [Finset.card_univ, ZMod.card]
  calc ∑ i : ZMod p, ∑ i' : ZMod p, pairCount a b i i'
      ≤ ∑ i : ZMod p, (rowCount a b i + p) := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : ZMod p, rowCount a b i) + p * p := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]

/-- **Cauchy–Schwarz, applied.**  `N² ≤ p·N + p³`. -/
theorem numSatisfied_sq_le [Fact p.Prime] (a b : ZMod p → ZMod p) :
    ((linUG p).numSatisfied ⟨a, b⟩ : ℝ) ^ 2
      ≤ (p : ℝ) * ((linUG p).numSatisfied ⟨a, b⟩ : ℝ) + (p : ℝ) ^ 3 := by
  classical
  have hsum : (linUG p).numSatisfied ⟨a, b⟩ = ∑ j : ZMod p, satCount a b j :=
    numSatisfied_eq_sum_satCount a b
  have hcs : ((∑ j : ZMod p, satCount a b j : ℕ) : ℝ) ^ 2
      ≤ ((Finset.univ : Finset (ZMod p)).card : ℝ)
        * ((∑ j : ZMod p, (satCount a b j) ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
    rw [Finset.card_univ, ZMod.card]
  have h2 : ((∑ j : ZMod p, (satCount a b j) ^ 2 : ℕ) : ℝ)
      ≤ ((∑ j : ZMod p, satCount a b j : ℕ) : ℝ) + (p : ℝ) * (p : ℝ) := by
    have := sum_sq_satCount_le a b
    exact_mod_cast this
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [hcard] at hcs
  rw [hsum]
  nlinarith [hcs, h2, hp0]

/-- **The square-free value estimate**: `value² ≤ (value + 1)/p`.

Dividing `N² ≤ p·N + p³` by `p⁴ = (edge count)²`.  No square roots are taken: the estimate is
used by contradiction in `linUG_value_le`. -/
theorem linUG_value_sq_le [Fact p.Prime] (c : LabelCover.Assignment (linUG p)) :
    ((linUG p).value c) ^ 2 ≤ (((linUG p).value c) + 1) / (p : ℝ) := by
  classical
  obtain ⟨a, b⟩ := c
  have hp0 : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hcard : (((linUG p).edges.card : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) := by
    rw [linUG_card_edges]; push_cast; ring
  have hval : (linUG p).value ⟨a, b⟩
      = ((linUG p).numSatisfied ⟨a, b⟩ : ℝ) / ((p : ℝ) * (p : ℝ)) := by
    rw [LabelCover.value, hcard]
  have hsq := numSatisfied_sq_le a b
  rw [hval, div_pow, div_le_div_iff₀ (by positivity) hp0]
  have hexp : (((linUG p).numSatisfied ⟨a, b⟩ : ℝ) / ((p : ℝ) * (p : ℝ)) + 1)
      * (((p : ℝ) * (p : ℝ)) ^ 2)
      = ((linUG p).numSatisfied ⟨a, b⟩ : ℝ) * (p : ℝ) ^ 2 + (p : ℝ) ^ 4 := by
    field_simp
  rw [hexp]
  nlinarith [hsq, hp0.le]

/-- **The value of the linear game is small.**  For `2 ≤ p·δ²` every assignment has value at most
`δ`. -/
theorem linUG_value_le [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) (hp : 2 ≤ (p : ℝ) * δ ^ 2)
    (c : LabelCover.Assignment (linUG p)) :
    (linUG p).value c ≤ δ := by
  by_contra hcon
  push Not at hcon
  have hp0 : (0 : ℝ) < (p : ℝ) := by
    nlinarith [sq_nonneg δ]
  have hv1 : (linUG p).value c ≤ 1 := (linUG p).value_le_one c
  have hv0 : 0 ≤ (linUG p).value c := (linUG p).value_nonneg c
  have hsq := linUG_value_sq_le c
  rw [le_div_iff₀ hp0] at hsq
  nlinarith [hsq, hcon, hv1, hv0, hp, hp0]

/-! ## The `Yes` side, over the same alphabet -/

/-- A single edge with the identity constraint: value `1`, and a Unique Game. -/
def idUG (s : ℕ) [NeZero s] : LabelCover (Fin 1) (Fin 1) (Fin s) (Fin s) where
  edges := {(0, 0)}
  constraint := fun _ => graphOf id
  edges_nonempty := ⟨(0, 0), Finset.mem_singleton_self _⟩

theorem idUG_isUniqueGame (s : ℕ) [NeZero s] : (idUG s).IsUniqueGame := by
  classical
  intro e _he
  refine ⟨id, fun a b => mem_graphOf, fun b => ?_⟩
  have hfil : (Finset.univ.filter fun a : Fin s => id a = b) = {b} := by
    ext a; simp
  rw [hfil, Finset.card_singleton]

theorem idUG_value_eq_one (s : ℕ) [NeZero s] :
    (idUG s).value ⟨fun _ => (0 : Fin s), fun _ => (0 : Fin s)⟩ = 1 := by
  classical
  have hsat : ∀ e ∈ (idUG s).edges,
      (idUG s).satisfies ⟨fun _ => (0 : Fin s), fun _ => (0 : Fin s)⟩ e := by
    intro e _he
    exact mem_graphOf.2 rfl
  rw [LabelCover.value, LabelCover.numSatisfied, Finset.filter_true_of_mem hsat]
  have : ((idUG s).edges.card : ℝ) = 1 := by
    show (({((0 : Fin 1), (0 : Fin 1))} : Finset (Fin 1 × Fin 1)).card : ℝ) = 1
    simp
  rw [this, div_one]

/-! ## Packaged as `UniqueGames.DKKMS.BundledGame`

`BundledGame` wants `Fin`-indexed vertex and alphabet types, so both games are transported along
`ZMod p ≃ Fin p` (`UniqueGames.RichGames.reindex`, which preserves the value and
`d`-to-`1`-ness). -/

open DKKMS

/-- `Z_p ≃ Fin p`. -/
def zmodFinEquiv (p : ℕ) [NeZero p] : ZMod p ≃ Fin p :=
  Fintype.equivFinOfCardEq (ZMod.card p)

/-- The linear game, bundled: `p` vertices on each side, alphabet size `p`. -/
def linBundled (p : ℕ) [NeZero p] : BundledGame where
  nA := p
  nB := p
  sA := p
  sB := p
  game := reindex (zmodFinEquiv p) (zmodFinEquiv p) (zmodFinEquiv p) (zmodFinEquiv p) (linUG p)

theorem linBundled_isUniqueGame (p : ℕ) [NeZero p] : (linBundled p).IsUniqueGame :=
  reindex_isDTo1 (linUG_isUniqueGame p)

theorem linBundled_no [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) (hp : 2 ≤ (p : ℝ) * δ ^ 2) :
    (linBundled p).No δ := by
  intro c
  rw [show (linBundled p).game.value c = (linUG p).value (reindexAssignmentSymm c) from
    reindex_value_symm c]
  exact linUG_value_le hδ hp _

/-- The single-edge identity game, bundled: one vertex on each side, alphabet size `s`. -/
def idBundled (s : ℕ) [NeZero s] : BundledGame where
  nA := 1
  nB := 1
  sA := s
  sB := s
  game := idUG s

theorem idBundled_isUniqueGame (s : ℕ) [NeZero s] : (idBundled s).IsUniqueGame :=
  idUG_isUniqueGame s

theorem idBundled_yes (s : ℕ) [NeZero s] : (idBundled s).Yes 1 :=
  ⟨⟨fun _ => (0 : Fin s), fun _ => (0 : Fin s)⟩, le_of_eq (idUG_value_eq_one s).symm⟩

/-- **A YES/NO pair of Unique Games over a common alphabet size.**

For every `δ > 0` there are a common alphabet size `sU` and two Unique Games over it, one of value
`1` and one all of whose assignments have value at most `δ`.

This is the input the degeneracy analysis of `UniqueGames.RichGames.Conjectures` needs.  Unlike
the hypothesis `Gno.sA = 1` of `exists_longCodeReduction_of_degenerate`, which
`uniqueGame_value_eq_one_of_sA_one` shows cannot hold together with a NO value below `1`, this
pair exists for every `δ > 0`. -/
theorem exists_gapUniqueGames {δ : ℝ} (hδ : 0 < δ) :
    ∃ sU : ℕ, ∃ Gyes Gno : BundledGame,
      Gyes.sA = sU ∧ Gyes.IsUniqueGame ∧ Gyes.Yes 1 ∧
      Gno.sA = sU ∧ Gno.IsUniqueGame ∧ Gno.No δ ∧
      Nonempty (LabelCover.Assignment Gno.game) := by
  classical
  obtain ⟨q, hq, hqprime⟩ := Nat.exists_infinite_primes (Nat.ceil (2 / δ ^ 2) + 1)
  have : Fact q.Prime := ⟨hqprime⟩
  have : NeZero q := ⟨hqprime.ne_zero⟩
  have hq2 : 2 ≤ (q : ℝ) * δ ^ 2 := by
    have h1 : (2 : ℝ) / δ ^ 2 ≤ (Nat.ceil (2 / δ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (2 / δ ^ 2) : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hq
    have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
    rw [div_le_iff₀ hδ2] at h1
    nlinarith [h1, h2, hδ2]
  exact ⟨q, idBundled q, linBundled q, rfl, idBundled_isUniqueGame q, idBundled_yes q,
    rfl, linBundled_isUniqueGame q, linBundled_no hδ hq2,
    ⟨⟨fun _ => (0 : Fin q), fun _ => (0 : Fin q)⟩⟩⟩

end

end UniqueGames.RichGames
