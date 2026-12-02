import Grassmann.NonExpanding.Level2.Main

/-!
# Appendix E of Dinur–Khot–Kindler–Minzer–Safra: Proposition E.1 and §E.2

Appendix E of Dinur, Khot, Kindler, Minzer and Safra, *On Non-Optimally Expanding Sets in
Grassmann Graphs* (ECCC TR17-094), contains two proofs.

* **E.1** proves Lemma 7.4, the level-two analogue of Lemma 4.2.  Its auxiliary statement is
  Proposition E.1: if `(x, y)` is uniform on `U = {(x, y) : x ∉ W_{S₁}, y ∉ W_{S₂}}`, then
  `x + y` is uniform on `V`.  The proof then passes to the subset `U' = {(x, y) ∈ U : x ≠ y}`.
* **E.2** derives Theorem 3.7 from Theorem 7.17 by contraposition.

`lemma74` and `propositionE1` (in `Grassmann.NonExpanding.Level2.Setup`) and `theorem37` (in
`Grassmann.NonExpanding.MainStatements`) state the paper's results.  This module proves the
fibre count for pairs spanning a plane, which shows that `x + y` is uniform on `V \ {0}` for
`(x, y)` uniform on such pairs (the situation of `U'`), and the E.2 implication
`theorem717_implies_theorem37`.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section AppendixE

variable [Fintype V] [DecidableEq V]

open Boolean
open Classical in
/-- The zero fibre of the plane-spanning pairs is empty.  Over `F₂`, `x + y = 0` forces
`y = x`, and `Span{x, x} = Span{x}` has dimension at most `1`, never `2`.

This is why, for the restricted set `U' = {(x, y) ∈ U : x ≠ y}` of Appendix E.1, `x + y` is
uniform on `V \ {0}` rather than on `V`.  Proposition E.1 itself concerns the unrestricted
`U = {(x, y) : x ∉ W_{S₁}, y ∉ W_{S₂}}` and is true as printed; see `propositionE1`. -/
theorem propositionE1_zero_fibre_empty :
    (Finset.univ.filter fun p : V × V =>
        Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 ∧ p.1 + p.2 = 0)
      = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr ?_
  rintro ⟨x, y⟩ -
  rintro ⟨hdim, hsum⟩
  simp only at hdim hsum
  have hyx : y = x := by
    have h : x + y = x + x := by rw [hsum, add_self_eq_zero_f2]
    exact add_left_cancel h
  rw [hyx, Set.pair_eq_singleton] at hdim
  by_cases hx : x = 0
  · rw [hx, Submodule.span_zero_singleton] at hdim
    simp at hdim
  · rw [finrank_span_singleton hx] at hdim
    exact absurd hdim (by norm_num)

open Boolean
open Classical in
/-- Fibre count for plane-spanning pairs: for `u ≠ 0`, the pairs `(x, y)` spanning a
two-dimensional subspace with `x + y = u` are exactly `(x, x + u)` for `x ∉ {0, u}`, so there
are `|V| - 2` of them, independently of `u`. -/
theorem card_fibre_pair_span {u : V} (hu : u ≠ 0) :
    (Finset.univ.filter fun p : V × V =>
        Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 ∧ p.1 + p.2 = u).card
      = Fintype.card V - 2 := by
  classical
  have hbij : (Finset.univ.filter fun p : V × V =>
      Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 ∧ p.1 + p.2 = u).card
      = (Finset.univ.filter fun x : V => x ≠ 0 ∧ x ≠ u).card := by
    refine Finset.card_nbij' (fun p => p.1) (fun x => (x, x + u)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨hdim, hsum⟩ := (Finset.mem_filter.mp hp).2
      have hb : b = a + u := by rw [← hsum, ← add_assoc, add_self_eq_zero_f2, zero_add]
      subst hb
      rw [span_pair_add, finrank_span_pair_eq_two_iff hu] at hdim
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdim⟩
    · intro x hx
      obtain ⟨hx0, hxu⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [span_pair_add, finrank_span_pair_eq_two_iff hu]
        exact ⟨hx0, hxu⟩
      · rw [← add_assoc, add_self_eq_zero_f2, zero_add]
    · rintro ⟨a, b⟩ hp
      obtain ⟨-, hsum⟩ := (Finset.mem_filter.mp hp).2
      have hb : b = a + u := by rw [← hsum, ← add_assoc, add_self_eq_zero_f2, zero_add]
      simp [hb]
    · intro x _
      rfl
  rw [hbij]
  have hset : (Finset.univ.filter fun x : V => x ≠ 0 ∧ x ≠ u)
      = (Finset.univ : Finset V) \ {0, u} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    push Not
    tauto
  rw [hset, ← Finset.compl_eq_univ_sdiff, Finset.card_compl,
    Finset.card_insert_of_notMem (by simp [Ne.symm hu]), Finset.card_singleton]

open Boolean
open Classical in
/-- Uniformity for the plane-spanning pairs: any two nonzero vectors `z, w` have fibres of
the same size, `|V| - 2` (`card_fibre_pair_span`), among the pairs spanning a two-dimensional
subspace.  So when `(x, y)` is uniform over such pairs, `x + y` is uniform over `V \ {0}`; the
zero fibre is empty (`propositionE1_zero_fibre_empty`).

This is not Proposition E.1 of the paper (that is `propositionE1`): the paper's `U` is
`{(x, y) : x ∉ W_{S₁}, y ∉ W_{S₂}}`, and the independence restriction
`U' = {(x, y) ∈ U : x ≠ y}` enters only afterwards.  This statement concerns pairs as in `U'`. -/
theorem card_fibre_pair_span_eq {z w : V} (hz : z ≠ 0) (hw : w ≠ 0) :
    (Finset.univ.filter fun p : V × V =>
        Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 ∧ p.1 + p.2 = z).card
      = (Finset.univ.filter fun p : V × V =>
        Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 ∧ p.1 + p.2 = w).card := by
  have key : ∀ u : V, u ≠ 0 →
      (Finset.univ.filter fun p : V × V =>
          Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2
            ∧ p.1 + p.2 = u).card
        = Fintype.card V - 2 := fun u hu => card_fibre_pair_span hu
  rw [key z hz, key w hw]

/-! ### Proposition E.1

The paper sets `U = {(x, y) : x ∉ W_{S₁}, y ∉ W_{S₂}}`, with no independence condition, and
Proposition E.1 says `x + y` is uniform over `V` for `(x, y)` uniform on `U`.  That is true as
printed; `propositionE1` in `Grassmann.NonExpanding.Level2.Setup` proves it, and `lemma74` uses
it.
-/

/-- §E.2 of the paper: Theorem 7.17 implies Theorem 3.7.  If `F` were `(2, ε)`-pseudorandom at
`ε = 2^{-52}(η/δ)³`, Theorem 7.17's bound `η ≤ 2^17 δ ε^{1/3}` would be violated: for
`δ, η > 0`, `c³ = ε` and `ε = 2^{-52}(η/δ)³`, the inequality `η ≤ 2^17 δ c` is false.

The cube root is a variable `c` with `c³ = ε`; over `ℝ` this determines `c` uniquely, so `c` is
`ε^{1/3}`.  Cubing `h717` gives `η³ ≤ η³/2`, which contradicts `η > 0`. -/
theorem theorem717_implies_theorem37 {delta eta eps c : ℝ}
    (hdpos : 0 < delta) (hepos : 0 < eta) (hc3 : c ^ 3 = eps)
    (heps : eps = (2 : ℝ) ^ (-(52 : ℤ)) * (eta / delta) ^ 3)
    (h717 : eta ≤ (2 : ℝ) ^ (17 : ℕ) * delta * c) :
    False := by
  have h52 : (2 : ℝ) ^ (-(52 : ℤ)) = 1 / (2 : ℝ) ^ (52 : ℕ) := by
    norm_num
  have hc3' : c ^ 3 = 1 / (2 : ℝ) ^ (52 : ℕ) * (eta / delta) ^ 3 := by
    rw [hc3, heps, h52]
  have hX : ((2 : ℝ) ^ (17 : ℕ) * delta * c) ^ 3 = eta ^ 3 / 2 := by
    have hexpand : ((2 : ℝ) ^ (17 : ℕ) * delta * c) ^ 3
        = (2 : ℝ) ^ (51 : ℕ) * delta ^ 3 * c ^ 3 := by
      ring
    rw [hexpand, hc3']
    field_simp
  have hcube : eta ^ 3 ≤ ((2 : ℝ) ^ (17 : ℕ) * delta * c) ^ 3 :=
    pow_le_pow_left₀ hepos.le h717 3
  rw [hX] at hcube
  nlinarith [pow_pos hepos 3]

end AppendixE

end Grassmann.NonExpanding
