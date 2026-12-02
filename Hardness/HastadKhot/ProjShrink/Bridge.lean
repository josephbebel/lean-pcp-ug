import Hardness.HastadKhot.ProjShrink.Core
import Hardness.HastadKhot.Basic.Fourier
import Hardness.HastadKhot.TwoProver

/-!
# From the abstract shrinking lemma to `2PP(u)`

Reference: Johan Håstad, *Some optimal inapproximability results*, JACM 48 (2001), Lemma 6.9.

`Hardness.HastadKhot.ProjShrink.Core` proves Lemma 6.9 for the coordinate restriction
`restrictAt k b = fun j => b j (k j)`, averaged uniformly over the `3^u` position tuples `k`.
This file identifies that average with the average over the questions of `2PP(u)`:

* the question distribution factorises, `q.p (x, y) = ∏ j, q₀.p (x j, y j)` (`twoPP_q_apply`),
  and `q₀` gives mass `(3m)⁻¹` to a variable occurring in the chosen clause and `0` otherwise
  (`questionDist_var`, `questionDist_eq_zero`);
* so the questions of `P₂` that the verifier can ask, given `y`, are exactly the tuples
  `varTuple φ y k = fun j => (φ.clause (y j)).var (k j)`, one for each position tuple `k`, and
  they are equidistributed (`sum_q_mul`);
* on answers that satisfy their clauses the game's projection is the coordinate restriction:
  `repair` is the identity there (`Clause3.repair_of_satBy`) and `posOf` inverts `var`
  (`Clause3.posOf_var`), so `projImage … β = β.image (restrictAt k)`
  (`projImage_varTuple`).

The result is `hastad_lemma_6_9_of_core`.  The satisfaction hypothesis cannot be dropped: without
it `repair` collapses each clause's falsifying answer onto `C.val`, and the conclusion is false —
see `Hardness.HastadKhot.repair_refutes_unconditioned_outerBigBetaSum_le`.
-/

namespace Hardness.HastadKhot

open Games ProjShrink

open scoped BigOperators
open Probability

noncomputable section

variable {Var : Type*} [Fintype Var] [DecidableEq Var]

/-! ## The question distribution -/

/-- The verifier asks for a variable of the chosen clause with probability `(3m)⁻¹`. -/
theorem questionDist_var (φ : CNF3 Var) [NeZero φ.numClauses] (c : Fin φ.numClauses) (i : Fin 3) :
    (questionDist φ).p ((φ.clause c).var i, c)
      = ((Fintype.card (Fin φ.numClauses × Fin 3) : NNReal))⁻¹ := by
  classical
  rw [questionDist, FDist.map_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single (c, i)]
  · rw [ite_eq_left rfl, FDist.uniform_apply]
  · rintro ⟨c', i'⟩ - hne
    refine ite_eq_right ?_
    rintro hcon
    apply hne
    have h2 : c' = c := congrArg Prod.snd hcon
    subst h2
    have h1 : (φ.clause c').var i' = (φ.clause c').var i := congrArg Prod.fst hcon
    rw [(φ.clause c').var_inj h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The verifier never asks for a variable outside the chosen clause. -/
theorem questionDist_eq_zero (φ : CNF3 Var) [NeZero φ.numClauses] (v : Var)
    (c : Fin φ.numClauses) (h : ∀ i, (φ.clause c).var i ≠ v) :
    (questionDist φ).p (v, c) = 0 := by
  classical
  rw [questionDist, FDist.map_apply]
  unfold FDist.probNNReal
  refine Finset.sum_eq_zero ?_
  rintro ⟨c', i'⟩ -
  refine ite_eq_right ?_
  rintro hcon
  exact h i' (by
    have h2 : c' = c := congrArg Prod.snd hcon
    subst h2
    exact congrArg Prod.fst hcon)

/-- **The questions of `2PP(u)` are `u` independent copies.** -/
theorem twoPP_q_apply (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (x : Fin u → Var) (y : Fin u → Fin φ.numClauses) :
    (twoPP φ u).q.p (x, y) = ∏ j, (questionDist φ).p (x j, y j) := by
  classical
  have hq : (twoPP φ u).q.p (x, y)
      = ((FDist.iid (questionDist φ) u).map
          fun q => (ProjectionGame.qx q, ProjectionGame.qy q)).p (x, y) := rfl
  rw [hq, FDist.map_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single (fun j => (x j, y j))]
  · have hc : (ProjectionGame.qx (fun j => (x j, y j)),
        ProjectionGame.qy (fun j => (x j, y j))) = (x, y) := rfl
    rw [ite_eq_left hc, FDist.iid_apply_pointwise]
  · rintro q - hq'
    refine ite_eq_right ?_
    intro hcon
    apply hq'
    funext j
    have h1 : ProjectionGame.qx q = x := congrArg Prod.fst hcon
    have h2 : ProjectionGame.qy q = y := congrArg Prod.snd hcon
    exact Prod.ext (congrFun h1 j) (congrFun h2 j)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The questions of `P₂`, indexed by position tuples -/

/-- The question of `P₂` that goes with reading position `k j` of clause `y j`. -/
def varTuple (φ : CNF3 Var) {u : ℕ} (y : Fin u → Fin φ.numClauses) (k : Fin u → Fin 3) :
    Fin u → Var :=
  fun j => (φ.clause (y j)).var (k j)

omit [Fintype Var] [DecidableEq Var] in
theorem varTuple_injective (φ : CNF3 Var) {u : ℕ} (y : Fin u → Fin φ.numClauses) :
    Function.Injective (varTuple φ y) := by
  intro k k' h
  funext j
  exact (φ.clause (y j)).var_inj (congrFun h j)

omit [Fintype Var] in
/-- Every question of `P₂` in the support comes from a position tuple. -/
theorem mem_image_varTuple (φ : CNF3 Var) [NeZero φ.numClauses] {u : ℕ}
    {x : Fin u → Var} {y : Fin u → Fin φ.numClauses}
    (h : ∀ j, ∃ i, (φ.clause (y j)).var i = x j) :
    x ∈ Finset.univ.image (varTuple φ y) := by
  refine Finset.mem_image.2 ⟨fun j => (φ.clause (y j)).posOf (x j), Finset.mem_univ _, ?_⟩
  funext j
  exact (φ.clause (y j)).var_posOf (h j)

theorem twoPP_q_varTuple (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (y : Fin u → Fin φ.numClauses) (k : Fin u → Fin 3) :
    (((twoPP φ u).q.p (varTuple φ y k, y) : ℝ))
      = ((3 * (φ.numClauses : ℝ)) ^ u)⁻¹ := by
  have hcard : (Fintype.card (Fin φ.numClauses × Fin 3) : NNReal) = 3 * (φ.numClauses : NNReal) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [twoPP_q_apply]
  have hterm : ∀ j, (questionDist φ).p (varTuple φ y k j, y j)
      = (3 * (φ.numClauses : NNReal))⁻¹ := by
    intro j
    rw [varTuple, questionDist_var, hcard]
  rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  rw [← inv_pow]

theorem twoPP_q_eq_zero (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    {x : Fin u → Var} {y : Fin u → Fin φ.numClauses}
    (h : ¬ ∀ j, ∃ i, (φ.clause (y j)).var i = x j) :
    (twoPP φ u).q.p (x, y) = 0 := by
  rw [twoPP_q_apply]
  simp only [not_forall, not_exists] at h
  obtain ⟨j, hj⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  exact questionDist_eq_zero φ (x j) (y j) hj

/-- **The average over the questions of `P₂` is the uniform average over position tuples.** -/
theorem sum_q_mul (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (y : Fin u → Fin φ.numClauses) (F : (Fin u → Var) → ℝ) :
    (∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ) * F x)
      = ((3 * (φ.numClauses : ℝ)) ^ u)⁻¹ * ∑ k : Fin u → Fin 3, F (varTuple φ y k) := by
  classical
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin u → Var)),
      x ∉ Finset.univ.image (varTuple φ y) →
        ((twoPP φ u).q.p (x, y) : ℝ) * F x = 0 := by
    rintro x - hx
    have h : ¬ ∀ j, ∃ i, (φ.clause (y j)).var i = x j := fun hall =>
      hx (mem_image_varTuple φ hall)
    rw [twoPP_q_eq_zero φ u h]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (varTuple φ y))) hzero,
    Finset.sum_image fun k _ k' _ h => varTuple_injective φ y h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [twoPP_q_varTuple]

/-! ## The projection is the coordinate restriction -/

omit [DecidableEq Var] in
/-- **On answers that satisfy their clauses the game's projection is the paper's coordinate
restriction.**  `repair` is the identity there, and `posOf` inverts `var`. -/
theorem projImage_varTuple (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (y : Fin u → Fin φ.numClauses) (β : Finset (Fin u → Fin 3 → Bool)) (k : Fin u → Fin 3)
    (hsat : ∀ b ∈ β, ∀ j, (φ.clause (y j)).SatBy (b j)) :
    projImage ((twoPP φ u).proj (varTuple φ y k) y) β = β.image (restrictAt k) := by
  refine Finset.image_congr ?_
  intro b hb
  funext j
  show (φ.clause (y j)).repair (b j) ((φ.clause (y j)).posOf (varTuple φ y k j)) = b j (k j)
  rw [varTuple, Clause3.posOf_var, Clause3.repair_of_satBy _ (hsat b hb j)]

/-! ## Lemma 6.9 for `2PP(u)` -/

/-- **Håstad, Lemma 6.9, for the question distribution of `2PP(u)`.**  For a nonempty set `β` of
answers that all satisfy their clauses,
`∑ₓ q(x, y) · |π_{x,y}(β)|⁻¹ ≤ |β|^{-1/35} · ∑ₓ q(x, y)`.

`Hardness.HastadKhot.hastad_lemma_6_9` is this statement.  Both sides carry the unnormalised
weight `∑ x, q(x, y)`, so the normalising constant `(3m)^{-u}` cancels and what remains is
`sum_inv_projCard_le`. -/
theorem hastad_lemma_6_9_of_core (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (y : Fin u → Fin φ.numClauses) (β : Finset (Fin u → Fin 3 → Bool))
    (hne : β.Nonempty)
    (hsat : ∀ b ∈ β, ∀ j, (φ.clause (y j)).SatBy (b j)) :
    (∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ)
        * (((projImage ((twoPP φ u).proj x y) β).card : ℝ))⁻¹)
      ≤ (β.card : ℝ) ^ (-(1 : ℝ) / 35)
          * ∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ) := by
  classical
  set C : ℝ := ((3 * (φ.numClauses : ℝ)) ^ u)⁻¹ with hC
  have hm : (0 : ℝ) < (φ.numClauses : ℝ) := by
    have := NeZero.ne φ.numClauses
    positivity
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  -- the left-hand side, reindexed
  have hlhs : (∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ)
        * (((projImage ((twoPP φ u).proj x y) β).card : ℝ))⁻¹)
      = C * ∑ k : Fin u → Fin 3, ((projCard k β : ℝ))⁻¹ := by
    rw [sum_q_mul φ u y fun x => (((projImage ((twoPP φ u).proj x y) β).card : ℝ))⁻¹]
    refine congrArg (fun z => C * z) (Finset.sum_congr rfl fun k _ => ?_)
    rw [projImage_varTuple φ u y β k hsat]
    rfl
  -- the right-hand side, reindexed
  have hrhs : (∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ)) = C * (3 : ℝ) ^ u := by
    have h1 := sum_q_mul φ u y (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hlhs, hrhs]
  have hkey := sum_inv_projCard_le β hne
  calc C * ∑ k : Fin u → Fin 3, ((projCard k β : ℝ))⁻¹
      ≤ C * ((3 : ℝ) ^ u * (β.card : ℝ) ^ (-(1 : ℝ) / 35)) :=
        mul_le_mul_of_nonneg_left hkey hC0
    _ = (β.card : ℝ) ^ (-(1 : ℝ) / 35) * (C * (3 : ℝ) ^ u) := by ring

end

end Hardness.HastadKhot
