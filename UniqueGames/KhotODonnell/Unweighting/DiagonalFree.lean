import UniqueGames.KhotODonnell.Reduction.Main
import UniqueGames.KhotODonnell.Unweighting.CompleteBipartite
import UniqueGames.KhotODonnell.MaxCutGain
import Probability.Average.Fubini

/-!
# Removing the graph diagonal in the Khot–O'Donnell reduction

The multilinear relaxation can be rounded to a cut for zero-diagonal instances
(`NegProbOp.exists_cutFraction_ge_relaxedCut`).  This module makes the diagonal mass of the
Khot–O'Donnell instance small by duplicating the right vertices of the outer game, then deletes the
diagonal and renormalizes, with a controlled loss in both gap bounds.

## Cube diagonal and graph diagonal

`A_ε = -(p·T₁ + (1-p)·T_{-1/2})` does put mass `p ≈ 1/3` on `x = y`, but that is the diagonal of
the operator *on the cube*, not of the *constructed graph*.  A sample of the reduction is
`(u, (k,k'), (x,y))` and the two graph endpoints are

  `(v_k, π_k·x)` and `(v_{k'}, π_{k'}·y)`.

They coincide only if additionally `v_k = v_{k'}`, i.e. the two independently chosen incident edges
of `u` land on the same right vertex.  The graph's diagonal mass is therefore the cube diagonal
diluted by that collision probability, and the collision probability can be driven to `0` without
changing the value of the outer game.

## What is proved here

* `dupOuter G m` — duplicate every right vertex of the outer game `m` times, splitting each left
  vertex's `D` edge slots into `D·m` slots that carry the copy index along.  Its value is
  exactly the original's:
  * `longCodeOuterValue_dupOuter_comp_fst` (YES transfers: lift any labelling),
  * `exists_longCodeOuterValue_le_of_dupOuter` (NO transfers: some copy-slice beats the average).
* `diagMass_koOperator_dupOuter_le` — the constructed instance on `dupOuter G m` has diagonal mass
  at most `1/m`.
* `NegProbOp.killDiag` — delete the diagonal and renormalize, with the exact identity
  `cutFraction_killDiag`: `P.cutFraction s = (1 - D) · (killDiag P).cutFraction s`, because a
  self-loop is never cut.  Hence `abs_cutFraction_sub_killDiag_le`: the two cut fractions differ
  by at most the diagonal mass, uniformly over cuts.
* `exists_dupOuter_diagFree` — for every `δ > 0` the Khot–O'Donnell YES/NO bounds of an outer
  game hold, up to `δ`, for a zero-diagonal instance, at
  `1/2 + ε/8 - δ` versus `1/2 + koGoodThreshold ε + δ`.
* `exists_bundledNegProbOp_weighted_diagFree` — the same for the reduction from weighted bundled
  unique games: `UniqueGames.KhotODonnell.exists_bundledNegProbOp_weighted` with
  `∀ a, H.op.A a a = 0` added and `δ` lost on each side.  Its degenerate cases use
  `exists_degenerate_diagFree` (the uniform instance
  `uniformOp n` with its diagonal deleted, max cut `≤ 1/2 + δ`) in place of the self-loop, since a
  self-loop is exactly what has to be avoided.

`UniqueGames.KhotODonnell.Unweighting.Blowup` realizes zero-diagonal weighted instances as simple
graphs by a quasirandom construction. `Blowup.exists_bundledGraph_poly` gives a polynomial size
bound
and cut-fraction transfer in both directions up to a prescribed positive additive error.
A complete-bipartite blow-up would not suffice: its weights have the restricted product form
`N_i·N_j`.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

open Boolean.Cube ConstantRegime

noncomputable section

/-! ## Averaging helpers -/

/-- Some value of a function on a nonempty finite type is at least its average. -/
lemma exists_ge_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, Probability.avg f ≤ f a := by
  by_contra h
  push Not at h
  exact absurd (Probability.avg_lt_of_forall_lt f (Probability.avg f) h) (lt_irrefl _)

/-- Averaging a function of the *second* coordinate over a product forgets the first. -/
lemma avg_prod_snd_const {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (g : β → ℝ) :
    Probability.avg (fun p : α × β => g p.2) = Probability.avg g :=
  (Probability.avg_equiv (Equiv.prodComm α β) (fun ab : β × α => g ab.1)).trans
    (Probability.avg_product_right_const g)

/-- The probability that two independent uniform copy indices agree. -/
lemma avg_indicator_eq_fst_snd (m : ℕ) (hm : 0 < m) :
    Probability.avg (fun r : Fin m × Fin m => if r.1 = r.2 then (1 : ℝ) else 0) = 1 / m := by
  classical
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Probability.avg_prod_eq_avg_avg (f := fun a b : Fin m => if a = b then (1 : ℝ) else 0)]
  have hinner : ∀ a : Fin m,
      Probability.avg (fun b : Fin m => if a = b then (1 : ℝ) else 0) = 1 / m := by
    intro a
    unfold Probability.avg
    rw [Finset.sum_ite_eq Finset.univ a (fun _ => (1 : ℝ))]
    simp
  simp only [hinner]
  exact Probability.avg_const _

/-! ## Part 1: right-vertex duplication of the outer game -/

/-- Splitting a duplicated edge slot into the original slot and the copy index. -/
def dupSlot {D m : ℕ} (j : Fin (D * m)) : Fin D × Fin m := finProdFinEquiv.symm j

@[simp] lemma dupSlot_finProdFinEquiv {D m : ℕ} (p : Fin D × Fin m) :
    dupSlot (finProdFinEquiv p) = p := finProdFinEquiv.symm_apply_apply p

lemma finProdFinEquiv_dupSlot {D m : ℕ} (j : Fin (D * m)) :
    finProdFinEquiv (dupSlot j) = j := finProdFinEquiv.apply_symm_apply j

/-- **Right-vertex duplication.**  Replace each right vertex `v` of `G` by `m` copies `(v, i)`,
and split each left vertex's `D` edge slots into `D·m` slots: slot `(k, i)` goes to the `i`-th copy
of `G`'s `k`-th neighbour, with the same permutation. -/
def dupOuter {R D : ℕ} (G : LongCodeOuter R D) (m : ℕ) : LongCodeOuter R (D * m) where
  U := G.U
  V := G.V × Fin m
  uFintype := G.uFintype
  vFintype := inferInstance
  edgeVertex u j := (G.edgeVertex u (dupSlot j).1, (dupSlot j).2)
  edgePerm u j := G.edgePerm u (dupSlot j).1

variable {R D : ℕ} (G : LongCodeOuter R D) {m : ℕ}

instance dupOuter_nonempty_U [Nonempty G.U] : Nonempty (dupOuter G m).U := ‹Nonempty G.U›

instance neZero_mul (D m : ℕ) [NeZero D] [NeZero m] : NeZero (D * m) :=
  ⟨Nat.mul_ne_zero (NeZero.ne D) (NeZero.ne m)⟩

@[simp] lemma dupOuter_edgeVertex (u : G.U) (j : Fin (D * m)) :
    (dupOuter G m).edgeVertex u j = (G.edgeVertex u (dupSlot j).1, (dupSlot j).2) := rfl

@[simp] lemma dupOuter_edgePerm (u : G.U) (j : Fin (D * m)) :
    (dupOuter G m).edgePerm u j = G.edgePerm u (dupSlot j).1 := rfl

/-- One edge of the duplicated game is satisfied exactly when the corresponding edge of `G` is,
against the copy-slice of the labelling. -/
lemma longCodeOuterEdgeSatisfied_dupOuter (labU : G.U → Fin R) (labV : G.V × Fin m → Fin R)
    (u : G.U) (j : Fin (D * m)) :
    longCodeOuterEdgeSatisfied (dupOuter G m) labU labV u j
      = longCodeOuterEdgeSatisfied G labU (fun v => labV (v, (dupSlot j).2)) u (dupSlot j).1 := rfl

/-- Regrouping a left vertex together with a duplicated edge slot. -/
def dupIndexEquiv : (G.U × Fin D) × Fin m ≃ G.U × Fin (D * m) where
  toFun q := (q.1.1, finProdFinEquiv (q.1.2, q.2))
  invFun p := ((p.1, (dupSlot p.2).1), (dupSlot p.2).2)
  left_inv q := by simp
  right_inv p := by
    obtain ⟨u, j⟩ := p
    show (u, finProdFinEquiv ((dupSlot j).1, (dupSlot j).2)) = (u, j)
    rw [Prod.mk.eta, finProdFinEquiv_dupSlot]

/-- **The duplicated game's value is the average over copies of the slice values.** -/
theorem longCodeOuterValue_dupOuter [Nonempty G.U] [NeZero D] (hm : 0 < m)
    (labU : G.U → Fin R) (labV : G.V × Fin m → Fin R) :
    longCodeOuterValue (dupOuter G m) labU labV
      = Probability.avg (fun i : Fin m => longCodeOuterValue G labU (fun v => labV (v, i))) := by
  classical
  have hnem : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hneD : Nonempty (Fin D) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩⟩
  have h1 : Probability.avg (fun q : (G.U × Fin D) × Fin m =>
        longCodeOuterEdgeSatisfied G labU (fun v => labV (v, q.2)) q.1.1 q.1.2)
      = longCodeOuterValue (dupOuter G m) labU labV := by
    refine Eq.trans ?_ (Probability.avg_equiv (dupIndexEquiv G (m := m))
      (fun uk : G.U × Fin (D * m) =>
        longCodeOuterEdgeSatisfied (dupOuter G m) labU labV uk.1 uk.2))
    refine UniqueGames.avg_congr fun q => ?_
    rw [longCodeOuterEdgeSatisfied_dupOuter]
    simp [dupIndexEquiv]
  rw [← h1, Probability.avg_prod_eq_avg_avg
    (f := fun (uk : G.U × Fin D) (i : Fin m) =>
      longCodeOuterEdgeSatisfied G labU (fun v => labV (v, i)) uk.1 uk.2),
    Probability.avg_avg_comm]
  rfl

/-- **YES transfers.**  Any labelling of `G` lifts to the duplicated game with the same value. -/
theorem longCodeOuterValue_dupOuter_comp_fst [Nonempty G.U] [NeZero D] (hm : 0 < m)
    (labU : G.U → Fin R) (labV : G.V → Fin R) :
    longCodeOuterValue (dupOuter G m) labU (fun p => labV p.1)
      = longCodeOuterValue G labU labV := by
  have hnem : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (longCodeOuterValue_dupOuter G hm labU (fun p => labV p.1)).trans
    (Probability.avg_const (α := Fin m) (longCodeOuterValue G labU labV))

/-- **NO transfers.**  Every labelling of the duplicated game is dominated by one of `G`: the
duplicated value is the average of the copy-slice values, and some slice beats the average. -/
theorem exists_longCodeOuterValue_le_of_dupOuter [Nonempty G.U] [NeZero D] (hm : 0 < m)
    (labU : G.U → Fin R) (labV : G.V × Fin m → Fin R) :
    ∃ labV' : G.V → Fin R,
      longCodeOuterValue (dupOuter G m) labU labV ≤ longCodeOuterValue G labU labV' := by
  have hnem : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, hi⟩ := exists_ge_avg
    (fun i : Fin m => longCodeOuterValue G labU (fun v => labV (v, i)))
  exact ⟨fun v => labV (v, i), (longCodeOuterValue_dupOuter G hm labU labV).trans_le hi⟩

/-! ## Part 2: the diagonal mass of a pushforward -/

section Pushforward

variable {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V] {μ : S → ℝ} {e : S → V × V}

/-- The self-loop mass of a pushforward is the mass of the samples whose two ends coincide. -/
lemma sum_pushforward_diag :
    ∑ a : V, pushforward μ e a a
      = ∑ s : S, (if (e s).1 = (e s).2 then μ s else 0) := by
  classical
  have hswap : ∑ a : V, pushforward μ e a a
      = ∑ s : S, ∑ a : V, (if e s = (a, a) then μ s else 0) := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : (e s).1 = (e s).2
  · rw [ite_eq_left h, Finset.sum_eq_single (e s).1]
    · exact ite_eq_left (by rw [Prod.ext_iff]; exact ⟨rfl, h.symm⟩)
    · intro a _ ha
      refine ite_eq_right fun hcon => ha ?_
      rw [Prod.ext_iff] at hcon
      exact hcon.1.symm
    · intro hcon
      exact absurd (Finset.mem_univ (e s).1) hcon
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun hcon => h ?_
    rw [Prod.ext_iff] at hcon
    rw [hcon.1, hcon.2]

/-- Any event implied by "both ends coincide" bounds the self-loop mass. -/
lemma sum_pushforward_diag_le (hμ : ∀ s, 0 ≤ μ s) (Q : S → Prop) [DecidablePred Q]
    (hQ : ∀ s, (e s).1 = (e s).2 → Q s) :
    ∑ a : V, pushforward μ e a a ≤ ∑ s : S, μ s * (if Q s then 1 else 0) := by
  rw [sum_pushforward_diag]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : (e s).1 = (e s).2
  · rw [ite_eq_left h, ite_eq_left (hQ s h), mul_one]
  · rw [ite_eq_right h]
    by_cases hq : Q s
    · rw [ite_eq_left hq, mul_one]; exact hμ s
    · rw [ite_eq_right hq, mul_zero]

end Pushforward

/-! ### The diagonal of the constructed instance -/

lemma koOperator_w [Nonempty G.U] [NeZero D] [DecidableEq G.V]
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2) (a b : KOVertex G) :
    (koOperator eps G heps0 heps1).w a b
      = pushforward (koSampleWeight eps G) (koSampleEnds G) a b := by
  simp [NegProbOp.w, koOperator]

/-- Under the sample measure, the mass of any event depending only on the pair of edge slots is
its uniform probability. -/
lemma sum_koSampleWeight_slotEvent [Nonempty G.U] [NeZero D] (eps : ℝ)
    (Q : Fin D × Fin D → Prop) [DecidablePred Q] :
    ∑ s : KOSample G, koSampleWeight eps G s * (if Q s.2.1 then 1 else 0)
      = Probability.avg (fun kk : Fin D × Fin D => if Q kk then (1 : ℝ) else 0) := by
  classical
  have hneD : Nonempty (Fin D) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩⟩
  have hker : ∀ c : ℝ, (∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y * c) = c := by
    intro c
    simp_rw [← Finset.sum_mul]
    rw [sum_sum_koKernel eps, one_mul]
  rw [sum_koSampleWeight_mul eps G (fun s => if Q s.2.1 then (1 : ℝ) else 0)]
  have hu : ∀ u : G.U,
      Probability.avg (fun kk : Fin D × Fin D =>
          ∑ x : Ω (Fin R), ∑ y : Ω (Fin R),
            koKernel eps x y * (if Q (u, kk, (x, y)).2.1 then (1 : ℝ) else 0))
        = Probability.avg (fun kk : Fin D × Fin D => if Q kk then (1 : ℝ) else 0) :=
    fun u => UniqueGames.avg_congr fun kk => hker (if Q kk then (1 : ℝ) else 0)
  simp only [hu]
  exact Probability.avg_const _

/-- Regrouping a pair of duplicated slots into (pair of original slots, pair of copy indices). -/
def dupPairEquiv (D m : ℕ) :
    (Fin D × Fin D) × (Fin m × Fin m) ≃ Fin (D * m) × Fin (D * m) where
  toFun q := (finProdFinEquiv (q.1.1, q.2.1), finProdFinEquiv (q.1.2, q.2.2))
  invFun p := (((dupSlot p.1).1, (dupSlot p.2).1), ((dupSlot p.1).2, (dupSlot p.2).2))
  left_inv q := by simp
  right_inv p := by
    obtain ⟨j, j'⟩ := p
    show (finProdFinEquiv ((dupSlot j).1, (dupSlot j).2),
        finProdFinEquiv ((dupSlot j').1, (dupSlot j').2)) = (j, j')
    rw [Prod.mk.eta, Prod.mk.eta, finProdFinEquiv_dupSlot, finProdFinEquiv_dupSlot]

/-- **The collision probability of two independent duplicated edge slots is `1/m`.** -/
lemma avg_dupSlot_snd_eq (D m : ℕ) [NeZero D] (hm : 0 < m) :
    Probability.avg (fun kk : Fin (D * m) × Fin (D * m) =>
      if (dupSlot kk.1).2 = (dupSlot kk.2).2 then (1 : ℝ) else 0) = 1 / m := by
  classical
  have hneD : Nonempty (Fin D) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩⟩
  have hnem : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← Probability.avg_equiv (dupPairEquiv D m)
    (fun kk : Fin (D * m) × Fin (D * m) =>
      if (dupSlot kk.1).2 = (dupSlot kk.2).2 then (1 : ℝ) else 0)]
  have hpt : ∀ q : (Fin D × Fin D) × (Fin m × Fin m),
      (if (dupSlot (dupPairEquiv D m q).1).2 = (dupSlot (dupPairEquiv D m q).2).2
          then (1 : ℝ) else 0)
        = (if q.2.1 = q.2.2 then (1 : ℝ) else 0) := by
    intro q
    simp [dupPairEquiv]
  simp only [hpt]
  rw [avg_prod_snd_const (α := Fin D × Fin D)
    (fun r : Fin m × Fin m => if r.1 = r.2 then (1 : ℝ) else 0)]
  exact avg_indicator_eq_fst_snd m hm

/-! ## Part 3: deleting the diagonal is exact -/

namespace NegProbOp

variable {V : Type*} [Fintype V] (P : NegProbOp V)

/-- The total self-loop mass of the instance. -/
def diagMass : ℝ := ∑ v, P.w v v

lemma diagMass_nonneg : 0 ≤ P.diagMass := Finset.sum_nonneg fun v _ => P.w_nonneg v v

lemma cutFraction_nonneg (s : V → Bool) : 0 ≤ P.cutFraction s :=
  Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
    mul_nonneg (P.w_nonneg v w) (by split_ifs <;> norm_num)

lemma cutFraction_le_one (s : V → Bool) : P.cutFraction s ≤ 1 := by
  calc P.cutFraction s ≤ ∑ v, ∑ w, P.w v w :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ =>
          mul_le_of_le_one_right (P.w_nonneg v w) (by split_ifs <;> norm_num)
    _ = 1 := P.sum_w

variable [DecidableEq V]

/-- The off-diagonal mass is what is left after the self-loops. -/
lemma sum_offDiag_w : ∑ v, ∑ w, (if v = w then (0 : ℝ) else P.w v w) = 1 - P.diagMass := by
  classical
  have hrow : ∀ v : V, ∑ w, (if v = w then (0 : ℝ) else P.w v w)
      = (∑ w, P.w v w) - P.w v v := by
    intro v
    have hpt : ∀ w : V, (if v = w then (0 : ℝ) else P.w v w)
        = P.w v w - (if v = w then P.w v w else 0) := by
      intro w; split_ifs <;> ring
    simp only [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ v (fun w => P.w v w)]
    simp
  simp only [hrow]
  rw [Finset.sum_sub_distrib, P.sum_w]
  rfl

/-- **Deleting the diagonal.**  Zero out the self-loops and renormalize by the mass removed. -/
def killDiag (h : P.diagMass < 1) : NegProbOp V where
  A v w := if v = w then 0 else P.A v w / (1 - P.diagMass)
  nonpos v w := by
    have hc : (0 : ℝ) < 1 - P.diagMass := by linarith
    split_ifs with hvw
    · exact le_refl 0
    · exact (div_le_iff₀ hc).mpr (by simpa using P.nonpos v w)
  symm v w := by
    by_cases hvw : v = w
    · subst hvw; rfl
    · rw [ite_eq_right hvw, ite_eq_right (Ne.symm hvw), P.symm v w]
  total_abs := by
    have hc : (0 : ℝ) < 1 - P.diagMass := by linarith
    have habs : ∀ v w : V, |if v = w then (0 : ℝ) else P.A v w / (1 - P.diagMass)|
        = (if v = w then (0 : ℝ) else P.w v w) / (1 - P.diagMass) := by
      intro v w
      split_ifs with hvw
      · simp
      · rw [abs_div, abs_of_pos hc, P.abs_A]
    simp only [habs, ← Finset.sum_div]
    rw [P.sum_offDiag_w]
    exact div_self (ne_of_gt hc)

@[simp] lemma killDiag_A_diag (h : P.diagMass < 1) (v : V) : (P.killDiag h).A v v = 0 := by
  simp [killDiag]

lemma killDiag_w_of_ne (h : P.diagMass < 1) {v w : V} (hvw : v ≠ w) :
    (P.killDiag h).w v w = P.w v w / (1 - P.diagMass) := by
  simp [NegProbOp.w, killDiag, hvw, neg_div]

/-- **Deleting the diagonal is exact, not approximate.**  A self-loop is never cut, so removing it
rescales every cut fraction by exactly the mass removed. -/
theorem cutFraction_killDiag (h : P.diagMass < 1) (s : V → Bool) :
    P.cutFraction s = (1 - P.diagMass) * (P.killDiag h).cutFraction s := by
  have hc : (0 : ℝ) < 1 - P.diagMass := by linarith
  rw [cutFraction, cutFraction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hvw : v = w
  · subst hvw; simp
  · rw [P.killDiag_w_of_ne h hvw]
    field_simp

end NegProbOp

/-- The arithmetic behind `abs_cutFraction_sub_killDiag_le`. -/
lemma abs_sub_of_scale {Dg k c δ : ℝ} (hDg : 0 ≤ Dg) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hc : c = (1 - Dg) * k) (hδ : Dg ≤ δ) : |c - k| ≤ δ := by
  rw [hc, abs_le]
  constructor <;> nlinarith

namespace NegProbOp

variable {V : Type*} [Fintype V] [DecidableEq V] (P : NegProbOp V)

/-- **Deleting the diagonal moves no cut by more than the diagonal mass.** -/
theorem abs_cutFraction_sub_killDiag_le (h : P.diagMass < 1) {δ : ℝ} (hδ : P.diagMass ≤ δ)
    (s : V → Bool) : |P.cutFraction s - (P.killDiag h).cutFraction s| ≤ δ :=
  abs_sub_of_scale P.diagMass_nonneg ((P.killDiag h).cutFraction_nonneg s)
    ((P.killDiag h).cutFraction_le_one s) (P.cutFraction_killDiag h s) hδ

end NegProbOp

/-! ### The diagonal mass of the duplicated Khot–O'Donnell instance -/

/-- **The duplicated instance's diagonal is at most `1/m`.**

The two graph endpoints of a sample can only coincide if the two independently chosen edge slots
land on the same *copy*, which happens with probability exactly `1/m`; everything else is bounded
by `1`.  Nothing about `koKernel` is used beyond its being a probability distribution. -/
theorem diagMass_koOperator_dupOuter_le [Nonempty G.U] [NeZero D] [NeZero m]
    [DecidableEq (dupOuter G m).V] (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2) :
    (koOperator eps (dupOuter G m) heps0 heps1).diagMass ≤ 1 / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hQ : ∀ s : KOSample (dupOuter G m),
      (koSampleEnds (dupOuter G m) s).1 = (koSampleEnds (dupOuter G m) s).2 →
        (dupSlot s.2.1.1).2 = (dupSlot s.2.1.2).2 := by
    intro s h
    have h1 : (G.edgeVertex s.1 (dupSlot s.2.1.1).1, (dupSlot s.2.1.1).2)
        = (G.edgeVertex s.1 (dupSlot s.2.1.2).1, (dupSlot s.2.1.2).2) := congrArg Prod.fst h
    exact congrArg (fun p : G.V × Fin m => p.2) h1
  have hrw : (koOperator eps (dupOuter G m) heps0 heps1).diagMass
      = ∑ a : KOVertex (dupOuter G m),
          pushforward (koSampleWeight eps (dupOuter G m)) (koSampleEnds (dupOuter G m)) a a :=
    Finset.sum_congr rfl fun a _ => koOperator_w (dupOuter G m) eps heps0 heps1 a a
  rw [hrw]
  refine le_trans (sum_pushforward_diag_le
    (koSampleWeight_nonneg eps (dupOuter G m) heps0 heps1)
    (fun s : KOSample (dupOuter G m) => (dupSlot s.2.1.1).2 = (dupSlot s.2.1.2).2) hQ)
    (le_of_eq ?_)
  rw [sum_koSampleWeight_slotEvent (dupOuter G m) eps
    (fun kk : Fin (D * m) × Fin (D * m) => (dupSlot kk.1).2 = (dupSlot kk.2).2)]
  exact avg_dupSlot_snd_eq D m hm

/-! ## Part 4: a zero-diagonal Khot–O'Donnell instance -/

/-- A copy count large enough to push the diagonal below `δ` and keep it below `1`. -/
lemma exists_dupCount {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ (1 : ℝ) / m ≤ δ ∧ (1 : ℝ) / m ≤ 1 / 2 := by
  refine ⟨max 2 ⌈1 / δ⌉₊, by positivity, ?_, ?_⟩
  · have h1 : (1 : ℝ) / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈1 / δ⌉₊ : ℕ) : ℝ) ≤ ((max 2 ⌈1 / δ⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_right 2 ⌈1 / δ⌉₊
    have hpos : (0 : ℝ) < (max 2 ⌈1 / δ⌉₊ : ℕ) := by
      have : (2 : ℕ) ≤ max 2 ⌈1 / δ⌉₊ := Nat.le_max_left _ _
      have : (0 : ℕ) < max 2 ⌈1 / δ⌉₊ := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hpos]
    have : (1 : ℝ) / δ ≤ (max 2 ⌈1 / δ⌉₊ : ℕ) := le_trans h1 h2
    rw [div_le_iff₀ hδ] at this
    linarith
  · have h2 : ((2 : ℕ) : ℝ) ≤ ((max 2 ⌈1 / δ⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_left 2 ⌈1 / δ⌉₊
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < (max 2 ⌈1 / δ⌉₊ : ℕ)) (by norm_num : (0:ℝ) < 2)]
    linarith

/-- **A zero-diagonal Khot–O'Donnell instance.**  For `0 < ε ≤ 1/100` and every `δ > 0` there
are a copy count `m > 0` and a zero-diagonal instance `Q` on the vertices of the Khot–O'Donnell
construction over `dupOuter G m` such that

* if some labelling of `G` has value at least `1/2`, some cut of `Q` has cut fraction at least
  `1/2 + ε/8 - δ`;
* if some cut of `Q` has cut fraction at least `1/2 + koGoodThreshold ε + δ`, some labelling of `G`
  has value at least `koGamma ε`.

`Q` is the construction's operator on `dupOuter G m` with its diagonal (of mass at most `1/m ≤ δ`)
deleted.  Zero diagonal is the hypothesis under which `NegProbOp.exists_cutFraction_ge_relaxedCut`
rounds the multilinear relaxation.  These are the two directions of Theorem 3 of Khot–O'Donnell
(UGC-hardness of Max-Cut-Gain), each shifted by `δ`. -/
theorem exists_dupOuter_diagFree [NeZero R] [Nonempty G.U] [NeZero D]
    {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (Q : NegProbOp (KOVertex (dupOuter G m))),
      0 < m ∧ (∀ a, Q.A a a = 0) ∧
      (∀ labU labV, 1 / 2 ≤ longCodeOuterValue G labU labV →
        ∃ t, 1 / 2 + eps / 8 - δ ≤ Q.cutFraction t) ∧
      (∀ t, 1 / 2 + koGoodThreshold eps + δ ≤ Q.cutFraction t →
        ∃ labU labV, koGamma eps ≤ longCodeOuterValue G labU labV) := by
  classical
  obtain ⟨m, hm, hmδ, hm2⟩ := exists_dupCount hδ
  have : NeZero m := ⟨by omega⟩
  have heps0 : (0 : ℝ) ≤ eps := le_of_lt heps
  have heps1 : eps ≤ 1 / 2 := by linarith
  set P : NegProbOp (KOVertex (dupOuter G m)) := koOperator eps (dupOuter G m) heps0 heps1 with hP
  have hdiag : P.diagMass ≤ 1 / m := diagMass_koOperator_dupOuter_le G eps heps0 heps1
  have hlt : P.diagMass < 1 := by linarith
  have hdiagδ : P.diagMass ≤ δ := le_trans hdiag hmδ
  refine ⟨m, P.killDiag hlt, hm, fun a => by simp, ?_, ?_⟩
  · -- completeness
    intro labU labV hval
    have hval' : 1 / 2 ≤ longCodeOuterValue (dupOuter G m) labU (fun p => labV p.1) := by
      rw [longCodeOuterValue_dupOuter_comp_fst G hm labU labV]; exact hval
    obtain ⟨t, ht⟩ := koReduction_completeness (dupOuter G m) heps0 heps1 labU
      (fun p => labV p.1) hval'
    refine ⟨t, ?_⟩
    have habs := P.abs_cutFraction_sub_killDiag_le hlt hdiagδ t
    have := (abs_le.mp habs).2
    have ht' : 1 / 2 + eps / 8 ≤ P.cutFraction t := ht
    linarith
  · -- soundness
    intro t ht
    have habs := P.abs_cutFraction_sub_killDiag_le hlt hdiagδ t
    have h1 := (abs_le.mp habs).1
    have hcut : 1 / 2 + koGoodThreshold eps ≤ P.cutFraction t := by linarith
    obtain ⟨labU, labV, hval⟩ :=
      koReduction_soundness (dupOuter G m) heps heps' heps1 t hcut
    obtain ⟨labV', hle⟩ := exists_longCodeOuterValue_le_of_dupOuter G hm labU labV
    exact ⟨labU, labV', le_trans hval hle⟩

/-! ## A diagonal-free instance with max cut close to `1/2`

The bundled reduction needs a fallback instance for degenerate inputs.  The one used in
`exists_bundledNegProbOp_weighted` is the single self-loop, whose max cut is `0`, but that instance
has a nonzero diagonal.  The replacement is the uniform instance on `n` vertices (`uniformOp`),
whose max cut is exactly `1/2` because its quadratic form is `-(∑ sgn)²/n² ≤ 0`, with its diagonal
deleted. -/

/-- The uniform instance on `n` vertices: every ordered pair, diagonal included, carries weight
`1/n²`. -/
def uniformOp (n : ℕ) [NeZero n] : NegProbOp (Fin n) where
  A _ _ := -(1 / ((n : ℝ) * n))
  nonpos _ _ := neg_nonpos.mpr (by positivity)
  symm _ _ := rfl
  total_abs := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hc : |(-(1 / ((n : ℝ) * n)))| = 1 / ((n : ℝ) * n) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

lemma diagMass_uniformOp (n : ℕ) [NeZero n] : (uniformOp n).diagMass = 1 / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [NegProbOp.diagMass, NegProbOp.w, uniformOp, neg_neg, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The quadratic form of the uniform instance is `-(∑ sgn)²/n²`. -/
lemma gain_uniformOp (n : ℕ) [NeZero n] (s : Fin n → Bool) :
    (uniformOp n).gain s = -(1 / ((n : ℝ) * n)) * (∑ i, sgn (s i)) ^ 2 := by
  rw [NegProbOp.gain, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [uniformOp]; ring

/-- **The uniform instance has max cut at most `1/2`.** -/
lemma cutFraction_uniformOp_le (n : ℕ) [NeZero n] (s : Fin n → Bool) :
    (uniformOp n).cutFraction s ≤ 1 / 2 := by
  have hg : (uniformOp n).gain s ≤ 0 := by
    rw [gain_uniformOp]
    have h1 : (0 : ℝ) ≤ 1 / ((n : ℝ) * n) := by positivity
    nlinarith [sq_nonneg (∑ i, sgn (s i))]
  rw [NegProbOp.cutFraction_eq_half_add_half_gain]
  linarith

/-- **A diagonal-free instance whose every cut is at most `1/2 + δ`.**  It is the output of the
bundled diagonal-free reduction on degenerate inputs, in place of the single self-loop. -/
lemma exists_degenerate_diagFree {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (Q : NegProbOp (Fin n)),
      (∀ a, Q.A a a = 0) ∧ ∀ t, Q.cutFraction t ≤ 1 / 2 + δ := by
  obtain ⟨n, hn, hnδ, hn2⟩ := exists_dupCount hδ
  have : NeZero n := ⟨by omega⟩
  have hd : (uniformOp n).diagMass = 1 / n := diagMass_uniformOp n
  have hlt : (uniformOp n).diagMass < 1 := by rw [hd]; linarith
  have hdδ : (uniformOp n).diagMass ≤ δ := by rw [hd]; exact hnδ
  refine ⟨n, (uniformOp n).killDiag hlt, fun a => by simp, fun t => ?_⟩
  have habs := (uniformOp n).abs_cutFraction_sub_killDiag_le hlt hdδ t
  have h1 := (abs_le.mp habs).1
  have h2 := cutFraction_uniformOp_le n t
  linarith

/-! ## Part 4b: the bundled, diagonal-free reduction

`UniqueGames.KhotODonnell.exists_bundledNegProbOp_weighted` produces a `BundledNegProbOp` from a
weighted bundled unique game.  This is the same theorem with the diagonal removed: the outer game
is duplicated before the gadget is run, and the resulting instance's diagonal, now small, is
deleted.  The cost is `δ` in the objective on both sides, for any `δ > 0`. -/

open scoped Classical in
/-- **`exists_bundledNegProbOp_weighted`, with a zero diagonal.**  For `0 < ε ≤ 1/100`, `δ > 0` and
a weighted bundled game `Gm` there is a zero-diagonal `BundledNegProbOp` `H` such that: if `Gm` is a
unique game with value at least `1/2`, some cut of `H` has cut fraction at least
`1/2 + ε/9 - δ`; if `Gm` is a unique game whose every assignment has value at most
`koGamma ε / 2`, every cut of `H` has cut fraction at most `1/2 + koGoodThreshold ε + δ`.

The proof follows `exists_bundledNegProbOp_weighted`, except that the gadget is run on
`dupOuter Gout m` rather than `Gout` (which preserves the outer value exactly, in both directions)
and the constructed operator is passed through `NegProbOp.killDiag` (which moves no cut by more
than the diagonal mass, itself at most `1/m ≤ δ`).  The degenerate cases use
`exists_degenerate_diagFree` instead of the self-loop. -/
theorem exists_bundledNegProbOp_weighted_diagFree {eps : ℝ} (heps : 0 < eps)
    (heps' : eps ≤ 1 / 100) {δ : ℝ} (hδ : 0 < δ) (Gm : DKKMS.WeightedBundledGame) :
    ∃ H : BundledNegProbOp,
      (∀ a, H.op.A a a = 0) ∧
      ((Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + eps / 9 - δ ≤ H.op.cutFraction t) ∧
      ((Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ) := by
  classical
  have hgpos := koGamma_pos heps heps'
  obtain ⟨nd, Qd, hQd0, hQd⟩ := exists_degenerate_diagFree hδ
  have hdegen : ∀ t : Fin nd → Bool, Qd.cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ := by
    intro t
    have h := hQd t
    linarith [koGoodThreshold_pos heps heps']
  by_cases hsA : Gm.sA = 0
  · exact ⟨⟨nd, Qd⟩, hQd0, fun h => absurd h.2 (not_yes_of_sA_eq_zero_weighted hsA _),
      fun _ => hdegen⟩
  by_cases huniq : Gm.IsUniqueGame
  swap
  · exact ⟨⟨nd, Qd⟩, hQd0, fun h => absurd h.1 huniq, fun h => absurd h.1 huniq⟩
  -- round the edge distribution
  set eta : ℝ := min (koGamma eps / 4) (1 / 40) with hetadef
  have hetapos : 0 < eta := lt_min (by linarith) (by norm_num)
  have hetag : eta ≤ koGamma eps / 4 := min_le_left _ _
  have heta40 : eta ≤ 1 / 40 := min_le_right _ _
  obtain ⟨mult, M, hMpos, hMsum, hTV⟩ := exists_mult_approx Gm.game.edges Gm.game.weight
    Gm.game.weight_nonneg Gm.game.weight_total hetapos
  have hMpos' : 0 < ∑ e ∈ Gm.game.edges, mult e := by rw [hMsum]; exact hMpos
  have huniq' : ∀ e ∈ Gm.game.edges, ∃ f : Fin Gm.sA → Fin Gm.sB,
      (∀ x y, Gm.game.accepts e x y ↔ f x = y) ∧
      ∀ y : Fin Gm.sB, (Finset.univ.filter fun x => f x = y).card = 1 := by
    intro e he
    obtain ⟨f, hf, hf1⟩ := huniq e he
    refine ⟨f, hf, fun y => ?_⟩
    have h1 := hf1 y
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  obtain ⟨D, Gout, hne, hD, hyes, hno⟩ := exists_outer_of_weightedData
    Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e) hMpos' huniq'
  have : NeZero Gm.sA := ⟨hsA⟩
  have : Nonempty Gout.U := hne
  have : NeZero D := hD
  have heps0 : (0 : ℝ) ≤ eps := le_of_lt heps
  have heps1 : eps ≤ 1 / 2 := by linarith
  -- duplicate the right vertices, then delete the (now tiny) diagonal
  obtain ⟨m, hm, hmδ, hm2⟩ := exists_dupCount hδ
  have : NeZero m := ⟨by omega⟩
  set P : NegProbOp (KOVertex (dupOuter Gout m)) :=
    koOperator eps (dupOuter Gout m) heps0 heps1 with hP
  have hdiag : P.diagMass ≤ 1 / m := diagMass_koOperator_dupOuter_le Gout eps heps0 heps1
  have hlt : P.diagMass < 1 := by linarith
  have hdiagδ : P.diagMass ≤ δ := le_trans hdiag hmδ
  set Q : NegProbOp (KOVertex (dupOuter Gout m)) := P.killDiag hlt with hQ
  set enum := (Fintype.equivFin (KOVertex (dupOuter Gout m))).symm with henum
  refine ⟨⟨Fintype.card (KOVertex (dupOuter Gout m)), Q.reindex enum⟩, fun a => ?_, ?_, ?_⟩
  · show Q.A (enum a) (enum a) = 0
    simp [hQ]
  · -- completeness
    rintro ⟨-, x, hx⟩
    have hwv : 1 / 2 - eta
        ≤ wvalue Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e)
            x.labelA x.labelB := by
      have habs := abs_wvalue_sub_value_le Gm mult M hMpos hMsum hTV x.labelA x.labelB
      have hxv : (1 : ℝ) / 2 ≤ Gm.game.value ⟨x.labelA, x.labelB⟩ := hx
      have := abs_le.mp habs
      linarith [this.1]
    obtain ⟨labU, labV, hval⟩ := hyes (1 / 2 - eta) ⟨x.labelA, x.labelB, hwv⟩
    have hval' : 1 / 2 - eta
        ≤ UniqueGames.longCodeOuterValue (dupOuter Gout m) labU (fun p => labV p.1) := by
      rw [longCodeOuterValue_dupOuter_comp_fst Gout hm labU labV]; exact hval
    refine ⟨fun a => koDictatorCut (dupOuter Gout m) (fun p => labV p.1) (enum a), ?_⟩
    rw [NegProbOp.cutFraction_reindex_comp]
    -- the constructed instance's cut, before the diagonal is deleted
    have hPcut : 1 / 2 + eps / 9
        ≤ P.cutFraction (koDictatorCut (dupOuter Gout m) (fun p => labV p.1)) := by
      refine le_trans ?_ (koCutFraction_dictatorCut_ge eps (dupOuter Gout m) labU
        (fun p => labV p.1) heps0 heps1)
      have hv : (19 : ℝ) / 40
          ≤ UniqueGames.longCodeOuterValue (dupOuter Gout m) labU (fun p => labV p.1) := by
        linarith
      have hsq : (2 : ℝ) / 9
          ≤ (UniqueGames.longCodeOuterValue (dupOuter Gout m) labU
              (fun p => labV p.1)) ^ 2 := by nlinarith
      nlinarith [heps0, hsq]
    have habs := P.abs_cutFraction_sub_killDiag_le hlt hdiagδ
      (koDictatorCut (dupOuter Gout m) (fun p => labV p.1))
    have h2 := (abs_le.mp habs).2
    linarith
  · -- soundness
    rintro ⟨-, hNo⟩ t
    by_contra hcon
    have hgt : 1 / 2 + koGoodThreshold eps + δ ≤ (Q.reindex enum).cutFraction t := by
      linarith [not_le.mp hcon]
    rw [NegProbOp.cutFraction_reindex] at hgt
    have habs := P.abs_cutFraction_sub_killDiag_le hlt hdiagδ (fun v => t (enum.symm v))
    have h1 := (abs_le.mp habs).1
    have hPcut : 1 / 2 + koGoodThreshold eps ≤ P.cutFraction (fun v => t (enum.symm v)) := by
      linarith
    obtain ⟨labU, labV, hval⟩ :=
      koReduction_soundness (dupOuter Gout m) heps heps' heps1 _ hPcut
    obtain ⟨labV', hle⟩ := exists_longCodeOuterValue_le_of_dupOuter Gout hm labU labV
    have hbound : ∀ lA lB,
        wvalue Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e) lA lB
          ≤ koGamma eps / 2 + eta := by
      intro lA lB
      have habs2 := abs_wvalue_sub_value_le Gm mult M hMpos hMsum hTV lA lB
      have hv := hNo ⟨lA, lB⟩
      have := abs_le.mp habs2
      linarith [this.2]
    have hle2 := hno (koGamma eps / 2 + eta) hbound labU labV'
    linarith

open scoped Classical in
/-- **`exists_bundledNegProbOp_weighted_diagFree`, over a polynomial-degree regularization.**

Identical conclusion to `exists_bundledNegProbOp_weighted_diagFree`, but the outer instance is
built by `exists_outer_of_weightedData_approx`, whose slot count `M * (⌈1/η⌉ + 1)` is polynomial in
the total multiplicity and in `1/η`, rather than by `exists_outer_of_weightedData`, whose slot count
is `M!`.

The approximate regularization transfers values only up to `η`, so the proof takes
`η = min (koGamma ε / 8) (1/80)`: one `η` for the rounding of the edge distribution and one for
the enumeration, and the two together still leave the YES side above `19/40` and the NO side
strictly below `koGamma ε`. -/
theorem exists_bundledNegProbOp_weighted_diagFree_approx {eps : ℝ} (heps : 0 < eps)
    (heps' : eps ≤ 1 / 100) {δ : ℝ} (hδ : 0 < δ) (Gm : DKKMS.WeightedBundledGame) :
    ∃ H : BundledNegProbOp,
      (∀ a, H.op.A a a = 0) ∧
      ((Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + eps / 9 - δ ≤ H.op.cutFraction t) ∧
      ((Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ) := by
  classical
  have hgpos := koGamma_pos heps heps'
  obtain ⟨nd, Qd, hQd0, hQd⟩ := exists_degenerate_diagFree hδ
  have hdegen : ∀ t : Fin nd → Bool, Qd.cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ := by
    intro t
    have h := hQd t
    linarith [koGoodThreshold_pos heps heps']
  by_cases hsA : Gm.sA = 0
  · exact ⟨⟨nd, Qd⟩, hQd0, fun h => absurd h.2 (not_yes_of_sA_eq_zero_weighted hsA _),
      fun _ => hdegen⟩
  by_cases huniq : Gm.IsUniqueGame
  swap
  · exact ⟨⟨nd, Qd⟩, hQd0, fun h => absurd h.1 huniq, fun h => absurd h.1 huniq⟩
  -- one `eta` for the rounding, one for the approximate enumeration
  set eta : ℝ := min (koGamma eps / 8) (1 / 80) with hetadef
  have hetapos : 0 < eta := lt_min (by linarith) (by norm_num)
  have hetag : eta ≤ koGamma eps / 8 := min_le_left _ _
  have heta80 : eta ≤ 1 / 80 := min_le_right _ _
  obtain ⟨mult, M, hMpos, hMsum, hTV⟩ := exists_mult_approx Gm.game.edges Gm.game.weight
    Gm.game.weight_nonneg Gm.game.weight_total hetapos
  have hMpos' : 0 < ∑ e ∈ Gm.game.edges, mult e := by rw [hMsum]; exact hMpos
  have huniq' : ∀ e ∈ Gm.game.edges, ∃ f : Fin Gm.sA → Fin Gm.sB,
      (∀ x y, Gm.game.accepts e x y ↔ f x = y) ∧
      ∀ y : Fin Gm.sB, (Finset.univ.filter fun x => f x = y).card = 1 := by
    intro e he
    obtain ⟨f, hf, hf1⟩ := huniq e he
    refine ⟨f, hf, fun y => ?_⟩
    have h1 := hf1 y
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  obtain ⟨D, Gout, hne, hD, -, hyes, hno⟩ := exists_outer_of_weightedData_approx
    Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e) hMpos' huniq'
    hetapos
  have : NeZero Gm.sA := ⟨hsA⟩
  have : Nonempty Gout.U := hne
  have : NeZero D := hD
  have heps0 : (0 : ℝ) ≤ eps := le_of_lt heps
  have heps1 : eps ≤ 1 / 2 := by linarith
  -- duplicate the right vertices, then delete the (now tiny) diagonal
  obtain ⟨m, hm, hmδ, hm2⟩ := exists_dupCount hδ
  have : NeZero m := ⟨by omega⟩
  set P : NegProbOp (KOVertex (dupOuter Gout m)) :=
    koOperator eps (dupOuter Gout m) heps0 heps1 with hP
  have hdiag : P.diagMass ≤ 1 / m := diagMass_koOperator_dupOuter_le Gout eps heps0 heps1
  have hlt : P.diagMass < 1 := by linarith
  have hdiagδ : P.diagMass ≤ δ := le_trans hdiag hmδ
  set Q : NegProbOp (KOVertex (dupOuter Gout m)) := P.killDiag hlt with hQ
  set enum := (Fintype.equivFin (KOVertex (dupOuter Gout m))).symm with henum
  refine ⟨⟨Fintype.card (KOVertex (dupOuter Gout m)), Q.reindex enum⟩, fun a => ?_, ?_, ?_⟩
  · show Q.A (enum a) (enum a) = 0
    simp [hQ]
  · -- completeness
    rintro ⟨-, x, hx⟩
    have hwv : 1 / 2 - eta
        ≤ wvalue Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e)
            x.labelA x.labelB := by
      have habs := abs_wvalue_sub_value_le Gm mult M hMpos hMsum hTV x.labelA x.labelB
      have hxv : (1 : ℝ) / 2 ≤ Gm.game.value ⟨x.labelA, x.labelB⟩ := hx
      have := abs_le.mp habs
      linarith [this.1]
    obtain ⟨labU, labV, hval⟩ := hyes (1 / 2 - eta) ⟨x.labelA, x.labelB, hwv⟩
    have hval' : 1 / 2 - eta - eta
        ≤ UniqueGames.longCodeOuterValue (dupOuter Gout m) labU (fun p => labV p.1) := by
      rw [longCodeOuterValue_dupOuter_comp_fst Gout hm labU labV]; exact hval
    refine ⟨fun a => koDictatorCut (dupOuter Gout m) (fun p => labV p.1) (enum a), ?_⟩
    rw [NegProbOp.cutFraction_reindex_comp]
    have hPcut : 1 / 2 + eps / 9
        ≤ P.cutFraction (koDictatorCut (dupOuter Gout m) (fun p => labV p.1)) := by
      refine le_trans ?_ (koCutFraction_dictatorCut_ge eps (dupOuter Gout m) labU
        (fun p => labV p.1) heps0 heps1)
      have hv : (19 : ℝ) / 40
          ≤ UniqueGames.longCodeOuterValue (dupOuter Gout m) labU (fun p => labV p.1) := by
        linarith
      have hsq : (2 : ℝ) / 9
          ≤ (UniqueGames.longCodeOuterValue (dupOuter Gout m) labU
              (fun p => labV p.1)) ^ 2 := by nlinarith
      nlinarith [heps0, hsq]
    have habs := P.abs_cutFraction_sub_killDiag_le hlt hdiagδ
      (koDictatorCut (dupOuter Gout m) (fun p => labV p.1))
    have h2 := (abs_le.mp habs).2
    linarith
  · -- soundness
    rintro ⟨-, hNo⟩ t
    by_contra hcon
    have hgt : 1 / 2 + koGoodThreshold eps + δ ≤ (Q.reindex enum).cutFraction t := by
      linarith [not_le.mp hcon]
    rw [NegProbOp.cutFraction_reindex] at hgt
    have habs := P.abs_cutFraction_sub_killDiag_le hlt hdiagδ (fun v => t (enum.symm v))
    have h1 := (abs_le.mp habs).1
    have hPcut : 1 / 2 + koGoodThreshold eps ≤ P.cutFraction (fun v => t (enum.symm v)) := by
      linarith
    obtain ⟨labU, labV, hval⟩ :=
      koReduction_soundness (dupOuter Gout m) heps heps' heps1 _ hPcut
    obtain ⟨labV', hle⟩ := exists_longCodeOuterValue_le_of_dupOuter Gout hm labU labV
    have hbound : ∀ lA lB,
        wvalue Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e) lA lB
          ≤ koGamma eps / 2 + eta := by
      intro lA lB
      have habs2 := abs_wvalue_sub_value_le Gm mult M hMpos hMsum hTV lA lB
      have hv := hNo ⟨lA, lB⟩
      have := abs_le.mp habs2
      linarith [this.2]
    have hle2 := hno (koGamma eps / 2 + eta) hbound labU labV'
    linarith


end

end UniqueGames.KhotODonnell
