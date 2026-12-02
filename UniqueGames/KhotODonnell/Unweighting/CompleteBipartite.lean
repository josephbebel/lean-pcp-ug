import UniqueGames.KhotODonnell.CutInstance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Complete-bipartite blow-ups and the multilinear relaxation of Max-Cut

`UniqueGames.DKKMS.BundledGraph` is an *unweighted* graph, while the Khot–O'Donnell gadget produces
a weighted edge distribution (`UniqueGames.KhotODonnell.NegProbOp`).  This file introduces the
multilinear relaxation `NegProbOp.relaxedCut` of the cut fraction, proves that it can be rounded
to an actual cut when the diagonal vanishes, and shows that the zero-diagonal hypothesis cannot be
dropped.  The rounding theorem is the soundness step of the quasirandom blow-up in
`UniqueGames.KhotODonnell.Unweighting.Blowup`, which proves the unweighting theorem
`exists_bundledGraph_of_diagFree` (stated in `UniqueGames.KhotODonnell.Unweighting.SimpleGraph`).

## The relaxation

Replace each vertex `v` by a blob of `m` copies, and spread the weight `w(v,w)` evenly over the
*complete* bipartite graph between blobs `v` and `w` (and, for `v = w`, over the complete graph
inside blob `v`).  A cut of the blow-up is then described entirely by the imbalance
`x v = 2·(fraction of blob v on side +1) − 1 ∈ [-1, 1]`, and a direct count gives its value as the
**multilinear relaxation**

  `relaxedCut P x = ∑_{v,w} w(v,w) · (1 - x v · x w) / 2`

including the diagonal, where blob `v` contributes `w(v,v)·(1 - x v ^ 2)/2`.  It agrees with
`P.cutFraction` at the `±1` points (`relaxedCut_signVec`), so the blow-up is sound exactly when the
relaxation is not larger than the discrete maximum.

## Main results

* `exists_cutFraction_ge_relaxedCut`: if the diagonal vanishes, every value of the relaxation on
  `[-1,1]^V` is matched by a cut.  With `P.A v v = 0` the relaxation is affine in each coordinate
  separately, so `relaxedCut P x` is a convex combination of its two values at `x v = ±1`
  (`relaxedCut_interp`); rounding the coordinates one at a time never decreases it.
* `exists_relaxedCut_gt_cutFraction`: if the diagonal does not vanish, this fails, already for the
  one-vertex instance `selfLoop` with a single self-loop: every cut has `cutFraction = 0` while the
  relaxation at `x = 0` is `1/2`.
* `padding_ratio_bound`, `no_constant_padding_bridge`: deleting a diagonal of mass `D` and
  rescaling moves the baseline of the cut fraction off `1/2`, and mixing in a padding instance with
  max cut `1/2` cannot restore the gap ratio that `UniqueGames.DKKMS.MaxCutGainStatement` requires.
  These results are not used elsewhere.

What matters is the diagonal, not blowing up as such.  For the uniformly weighted triangle (max cut
`2/3`), a matching-style blow-up that joins the copies of the blobs in a cycle gives `C₆`, which is
bipartite and has all six edges cut; the complete-bipartite blow-up of the same triangle is the
octahedron `K_{2,2,2}`, whose max cut is `2/3`, the weighted value.

The Khot–O'Donnell construction avoids both issues by making the diagonal small instead.  The cube
operator `A_ε = -(p·T₁ + (1-p)·T_{-1/2})` puts mass `p ≈ 1/3` on `x = y`, but in the constructed
graph the two endpoints `(v_k, π_k·x)` and `(v_{k'}, π_{k'}·y)` coincide only if the two
independently chosen incident edges of the outer left vertex also collide.  Duplicating the outer
game's right vertices `m` times (`UniqueGames.KhotODonnell.dupOuter`) preserves its value in both
directions and drives that collision probability to `1/m`
(`UniqueGames.KhotODonnell.diagMass_koOperator_dupOuter_le`).  Deleting the diagonal then costs at
most its mass `D`, uniformly over cuts, because a self-loop is never cut
(`NegProbOp.cutFraction_killDiag`: `cutFraction = (1 - D)·cutFraction'`).  The resulting
zero-diagonal instance with the Khot–O'Donnell YES/NO bounds is
`UniqueGames.KhotODonnell.exists_dupOuter_diagFree`.

Complete bipartite blobs realize only weights of the product form `N_i·N_j`, so arbitrary weighted
zero-diagonal instances need a different blow-up: the quasirandom construction of
`UniqueGames.KhotODonnell.Unweighting.Blowup`, with the explicit additive-character patterns of
`Boolean.Regularity.QuasirandomField` between blobs.  It plays the role of the
Crescenzi–Silvestri–Trevisan unweighting cited by Khot–O'Donnell.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

namespace NegProbOp

variable {V : Type*} [Fintype V] [DecidableEq V] (P : NegProbOp V)

/-- **The multilinear relaxation of the cut fraction**, `∑_{v,w} w(v,w)·(1 - x v · x w)/2`.  For
`x v ∈ [-1,1]` the imbalance of the blob replacing `v` in a complete-bipartite blow-up, this is the
blow-up's cut fraction. -/
def relaxedCut (x : V → ℝ) : ℝ := ∑ v, ∑ w, P.w v w * (1 - x v * x w) / 2

/-- The `±1` embedding of a cut. -/
def signVec (s : V → Bool) : V → ℝ := fun v => if s v then 1 else -1

omit [Fintype V] [DecidableEq V] in
lemma abs_signVec_le_one (s : V → Bool) (v : V) : |signVec s v| ≤ 1 := by
  unfold signVec
  split_ifs <;> norm_num

omit [DecidableEq V] in
/-- The relaxation agrees with the cut fraction at the `±1` points, so it really is a relaxation. -/
theorem relaxedCut_signVec (s : V → Bool) : P.relaxedCut (signVec s) = P.cutFraction s := by
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  unfold signVec
  rcases Bool.eq_false_or_eq_true (s v) with hv | hv <;>
    rcases Bool.eq_false_or_eq_true (s w) with hw | hw <;>
      simp [hv, hw] <;> ring

/-- **Affine interpolation in one coordinate.**  With a zero diagonal, `relaxedCut x` is the convex
combination, with weights `(1 ± x u)/2`, of its values at `x u = 1` and `x u = -1`.  This is the
only place the zero-diagonal hypothesis is used: the `(u, u)` term of `relaxedCut` contributes
`w(u,u)·(1 - x u ^ 2)/2`, which is quadratic in `x u`, and the identity fails for it. -/
theorem relaxedCut_interp (hdiag : ∀ v, P.A v v = 0) (x : V → ℝ) (u : V) :
    P.relaxedCut x
      = (1 + x u) / 2 * P.relaxedCut (Function.update x u 1)
        + (1 - x u) / 2 * P.relaxedCut (Function.update x u (-1)) := by
  have hw : P.w u u = 0 := by rw [w, hdiag u, neg_zero]
  rw [relaxedCut, relaxedCut, relaxedCut, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hv : v = u <;> by_cases hww : w = u
  · subst hv; subst hww
    simp only [Function.update_self]
    rw [hw]; ring
  · subst hv
    simp only [Function.update_self, Function.update_of_ne hww]
    ring
  · subst hww
    simp only [Function.update_self, Function.update_of_ne hv]
    ring
  · simp only [Function.update_of_ne hv, Function.update_of_ne hww]
    ring

/-- Rounding one coordinate to `±1` never decreases the relaxation. -/
lemma relaxedCut_le_update (hdiag : ∀ v, P.A v v = 0) {x : V → ℝ} (u : V) (hx : |x u| ≤ 1) :
    P.relaxedCut x
      ≤ max (P.relaxedCut (Function.update x u 1)) (P.relaxedCut (Function.update x u (-1))) := by
  have habs := abs_le.mp hx
  rw [relaxedCut_interp P hdiag x u]
  set a := P.relaxedCut (Function.update x u 1)
  set b := P.relaxedCut (Function.update x u (-1))
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    nlinarith [habs.1, habs.2]
  · rw [max_eq_left h]
    nlinarith [habs.1, habs.2]

/-- Rounding one coordinate: some choice `c = ±1` for `x u` does not decrease the relaxation. -/
lemma exists_relaxedCut_le_update (hdiag : ∀ v, P.A v v = 0) {x : V → ℝ} (hx : ∀ v, |x v| ≤ 1)
    (u : V) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ P.relaxedCut x ≤ P.relaxedCut (Function.update x u c) := by
  rcases le_total (P.relaxedCut (Function.update x u 1))
    (P.relaxedCut (Function.update x u (-1))) with h | h
  · exact ⟨-1, Or.inr rfl, le_trans (relaxedCut_le_update P hdiag u (hx u))
      (by rw [max_eq_right h])⟩
  · exact ⟨1, Or.inl rfl, le_trans (relaxedCut_le_update P hdiag u (hx u))
      (by rw [max_eq_left h])⟩

/-- **Rounding all the coordinates in a set.**  For every `S` and `x ∈ [-1,1]^V` there is
`y ∈ [-1,1]^V`, equal to `±1` on `S` and to `x` off `S`, with `relaxedCut x ≤ relaxedCut y`.  The
invariant "unchanged off `S`" is what lets the `insert` step read off the value the new
coordinate was rounded to. -/
lemma exists_round_on (hdiag : ∀ v, P.A v v = 0) :
    ∀ (S : Finset V) (x : V → ℝ), (∀ v, |x v| ≤ 1) →
      ∃ y : V → ℝ, (∀ v, |y v| ≤ 1) ∧ (∀ v ∈ S, y v = 1 ∨ y v = -1) ∧
        (∀ v ∉ S, y v = x v) ∧ P.relaxedCut x ≤ P.relaxedCut y := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun x hx => ⟨x, hx, by simp, fun _ _ => rfl, le_rfl⟩
  | insert u S hu ih =>
      intro x hx
      obtain ⟨c, hc, hle⟩ := exists_relaxedCut_le_update P hdiag hx u
      have hupd : ∀ v, |Function.update x u c v| ≤ 1 := by
        intro v
        by_cases hv : v = u
        · subst hv
          rw [Function.update_self]
          rcases hc with rfl | rfl <;> norm_num
        · rw [Function.update_of_ne hv]
          exact hx v
      obtain ⟨y, hy, hyS, hyoff, hyle⟩ := ih (Function.update x u c) hupd
      refine ⟨y, hy, ?_, ?_, le_trans hle hyle⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with hvu | hvS
        · subst hvu
          rw [hyoff v hu, Function.update_self]
          exact hc
        · exact hyS v hvS
      · intro v hv
        have hvu : v ≠ u := fun h => hv (h ▸ Finset.mem_insert_self u S)
        have hvS : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
        rw [hyoff v hvS, Function.update_of_ne hvu]

/-- **If the diagonal vanishes, the relaxation can be rounded to a cut**: for every
`x ∈ [-1,1]^V` there is a cut `s` with `relaxedCut x ≤ cutFraction s`.  So the complete-bipartite
blow-up's max cut equals the weighted instance's. -/
theorem exists_cutFraction_ge_relaxedCut (hdiag : ∀ v, P.A v v = 0) {x : V → ℝ}
    (hx : ∀ v, |x v| ≤ 1) :
    ∃ s : V → Bool, P.relaxedCut x ≤ P.cutFraction s := by
  classical
  obtain ⟨y, -, hyS, -, hyle⟩ := exists_round_on P hdiag Finset.univ x hx
  refine ⟨fun v => decide (y v = 1), le_trans hyle (le_of_eq ?_)⟩
  rw [← relaxedCut_signVec]
  have hval : ∀ u : V, signVec (fun u => decide (y u = 1)) u = y u := by
    intro u
    rcases hyS u (Finset.mem_univ u) with h | h <;> norm_num [signVec, h]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [hval, hval]

/-! ## With a nonzero diagonal the rounding fails -/

/-- The one-vertex instance carrying a single self-loop. -/
def selfLoop : NegProbOp (Fin 1) where
  A := fun _ _ => -1
  nonpos := fun _ _ => by norm_num
  symm := fun _ _ => rfl
  total_abs := by simp

/-- A self-loop is never cut. -/
@[simp] lemma cutFraction_selfLoop (s : Fin 1 → Bool) : selfLoop.cutFraction s = 0 := by
  simp [NegProbOp.cutFraction]

/-- At `x = 0` (a blob split in half) the relaxation of `selfLoop` is `1/2`. -/
lemma relaxedCut_selfLoop : selfLoop.relaxedCut (fun _ => 0) = 1 / 2 := by
  simp [NegProbOp.relaxedCut, NegProbOp.w, selfLoop]

/-- **The zero-diagonal hypothesis is necessary.**  For the one-vertex instance `selfLoop`, the
relaxation at `x = 0` strictly exceeds the cut fraction of every cut: splitting the blob in half
collects half of the mass that the self-loop contributes nothing to.

The hypothesis `∀ v, P.A v v = 0` of `exists_cutFraction_ge_relaxedCut` is attainable for the
Khot–O'Donnell instances: `UniqueGames.KhotODonnell.exists_dupOuter_diagFree`
(`UniqueGames.KhotODonnell.Unweighting.DiagonalFree`) makes the diagonal `O(1/m)` by duplicating the
outer game's right vertices `m` times, and deletes it. -/
theorem exists_relaxedCut_gt_cutFraction :
    ∃ (x : Fin 1 → ℝ), (∀ v, |x v| ≤ 1) ∧ ∀ s, selfLoop.cutFraction s < selfLoop.relaxedCut x :=
  ⟨fun _ => 0, fun _ => by norm_num, fun s => by
    rw [cutFraction_selfLoop, relaxedCut_selfLoop]; norm_num⟩

end NegProbOp

/-! ## Padding cannot restore the baseline

Deleting diagonal mass `D` rescales `cutFraction` by `1/(1-D)`, moving the baseline off `1/2`, to
around `3/4` at `D = 1/3`.  One could dilute the result with a diagonal-free instance whose max cut
is `1/2`, mixing in a fraction `M` of it.  The two theorems below bound the achievable ratio and
show that the gap cannot be preserved this way with a fixed positive baseline offset.

Write the diagonal-free instance's YES and NO max-cut fractions as `1/2 + β + δyes` and
`1/2 + β + δno`, where `β > 0` is the *baseline offset* left behind by deleting the diagonal and
`δyes > δno ≥ 0` are the excesses carrying the gap.  Mixing in a fraction `M` of padding
with max cut exactly `1/2` gives values `1/2 + (1-M)(β + δ)`. -/

/-- **What padding can and cannot buy.**  If the padded instance clears the YES bar `1/2 + ε` and
respects the NO bar `1/2 + θ`, then `θ/ε ≥ (β + δno)/(β + δyes)`.

Diluting scales the YES and NO excesses by the *same* factor `1 - M`, so it moves the baseline but
leaves that ratio untouched: padding cannot make the achievable gap ratio better than the one
already present. -/
theorem padding_ratio_bound {beta deltaYes deltaNo eps theta M : ℝ}
    (hbeta : 0 < beta) (hdyes : 0 ≤ deltaYes) (hdno : 0 ≤ deltaNo) (hM : M ≤ 1)
    (hyes : eps ≤ (1 - M) * (beta + deltaYes))
    (hno : (1 - M) * (beta + deltaNo) ≤ theta) :
    eps * (beta + deltaNo) ≤ theta * (beta + deltaYes) := by
  have hM0 : 0 ≤ 1 - M := by linarith
  have h1 : eps * (beta + deltaNo) ≤ (1 - M) * (beta + deltaYes) * (beta + deltaNo) :=
    mul_le_mul_of_nonneg_right hyes (by linarith)
  have h2 : (1 - M) * (beta + deltaNo) * (beta + deltaYes) ≤ theta * (beta + deltaYes) :=
    mul_le_mul_of_nonneg_right hno (by linarith)
  nlinarith [h1, h2]

/-- **No constant `c₁` survives padding.**  For a fixed positive baseline offset `β` and any YES
excess `δyes ≤ β`, there is an `ε ∈ (0, 1/2)` for which no amount of padding meets the pair of
bounds `1/2 + ε` versus `1/2 + c₁·ε/log(1/ε)` that `UniqueGames.DKKMS.MaxCutGainStatement`
demands.

The NO bar is smaller than the YES bar by a factor `log(1/ε)` that grows as `ε → 0`, whereas
`padding_ratio_bound` says dilution can only deliver a ratio bounded below by
`β/(β + δyes) ≥ 1/2`.  The witness is `ε = exp(-(2c₁+1))`, which makes
`log(1/ε) = 2c₁ + 1 > 2c₁`. -/
theorem no_constant_padding_bridge {beta : ℝ} (hbeta : 0 < beta) {c1 : ℝ} (hc1 : 0 < c1) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 1 / 2 ∧
      ∀ deltaYes deltaNo M : ℝ, 0 ≤ deltaYes → deltaYes ≤ beta → 0 ≤ deltaNo → M ≤ 1 →
        ¬ (eps ≤ (1 - M) * (beta + deltaYes) ∧
            (1 - M) * (beta + deltaNo) ≤ c1 * eps / Real.log (1 / eps)) := by
  refine ⟨Real.exp (-(2 * c1 + 1)), Real.exp_pos _, ?_, ?_⟩
  · -- `exp(-(2c₁+1)) < exp(-1) < 1/2`
    have h1 : Real.exp (-(2 * c1 + 1)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
      linarith
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  · intro deltaYes deltaNo M hdyes hdyes' hdno hM ⟨hyes, hno⟩
    set eps : ℝ := Real.exp (-(2 * c1 + 1)) with hepsdef
    have heps : 0 < eps := Real.exp_pos _
    -- the log of the witness is exactly `2c₁ + 1`
    have hlog : Real.log (1 / eps) = 2 * c1 + 1 := by
      rw [hepsdef, one_div, ← Real.exp_neg, Real.log_exp]
      ring
    have hlogpos : (0 : ℝ) < Real.log (1 / eps) := by rw [hlog]; linarith
    -- `padding_ratio_bound` with `θ = c₁ε/log(1/ε)`
    have hratio := padding_ratio_bound hbeta hdyes hdno hM hyes hno
    -- `β ≤ β + δno` and `β + δyes ≤ 2β`
    have hlhs : eps * beta ≤ eps * (beta + deltaNo) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt heps)
    have hrhs : c1 * eps / Real.log (1 / eps) * (beta + deltaYes)
        ≤ c1 * eps / Real.log (1 / eps) * (2 * beta) := by
      refine mul_le_mul_of_nonneg_left (by linarith) ?_
      positivity
    -- so `β·log(1/ε) ≤ 2c₁β`, i.e. `2c₁ + 1 ≤ 2c₁`
    have hkey : eps * beta ≤ c1 * eps / Real.log (1 / eps) * (2 * beta) := by linarith
    rw [hlog] at hkey
    have hpos : (0 : ℝ) < 2 * c1 + 1 := by linarith
    have : eps * beta * (2 * c1 + 1) ≤ c1 * eps * (2 * beta) := by
      have h := mul_le_mul_of_nonneg_right hkey (le_of_lt hpos)
      calc eps * beta * (2 * c1 + 1) ≤ c1 * eps / (2 * c1 + 1) * (2 * beta) * (2 * c1 + 1) := h
        _ = c1 * eps * (2 * beta) := by field_simp
    nlinarith [this, heps, hbeta]

end

end UniqueGames.KhotODonnell
