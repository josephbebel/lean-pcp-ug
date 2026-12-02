import UniqueGames.DKKMS.Applications.QuasirandomBlowup
import UniqueGames.DKKMS.Applications.RoundWeights

/-!
# The quasirandom blow-up of a weighted game

This file builds an unweighted `BundledGame` that simulates a `WeightedBundledGame`, from two
ingredients: a `QuasirandomBlowup` datum (module `UniqueGames.DKKMS.Applications.QuasirandomBlowup`)
and integer multiplicities approximating the edge weights (`exists_round_weights`, module
`UniqueGames.DKKMS.Applications.RoundWeights`).  The result, `Blowup.exists_bundledGame`, is
restated as `UniqueGames.DKKMS.exists_bundledGame_of_weightedBundled` in
`UniqueGames.DKKMS.Applications.Unweighted`.

## The construction

Fix multiplicities `m : Fin W.nE → ℕ` and a `QuasirandomBlowup` datum `qb` for them.  Each left
vertex `a` becomes `qb.K` copies and each right vertex `b` becomes `qb.T` copies, so the blow-up
has vertex sets `Fin (W.nA * qb.K)` and `Fin (W.nB * qb.T)`; the weighted edge `e` is simulated by
the `qb.N * m e` pairs of copies in `qb.edgeSet e`, transported by `Blowup.emb`.  Because parallel
weighted edges get disjoint `edgeSet`s, every pair of copies carries at most one weighted edge, so
`Blowup.constraint` — which asks for *some* weighted edge simulated at that pair and accepting the
two labels — is the constraint of that unique edge.

## Why the two directions behave differently

* **Completeness is exact.**  The copy-constant lift of an assignment `c` satisfies exactly the
  simulated copies of the edges `c` satisfies, so the blow-up value is `∑_{e satisfied} m e / ∑ m`.
  `UniqueGames.DKKMS.exists_round_weights` chooses `m` by rounding *up* on the edges satisfied by
  an optimal assignment and *down* elsewhere, which makes that at least the true weighted value.
* **Soundness is lossy.**  An assignment `c'` of the blow-up is rounded to the weighted game by
  reading off the labels of copy `u` on the left and copy `v` on the right, for a single shared
  pair `(u, v) ∈ Fin qb.K × Fin qb.T`.  Averaging over `(u, v)` reproduces the *full product*
  average of each edge's acceptance matrix, which `QuasirandomBlowup.mixing` compares with the
  average over `qb.edgeSet e` at a cost of `η`.  One shared `(u, v)` suffices in place of an
  independent copy per vertex: each edge sees only one left and one right copy, so the marginal
  is the same.

Only the *average* over `(u, v)` is used, and the `No` clause bounds every assignment of the
weighted game, so no "average is at most the maximum" step is needed.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace Blowup
open Games

/-- Swapping a double sum across two divisions. -/
theorem sum_div_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (g : ι → ℝ) (F : κ → ι → ℝ)
    (A B : ℝ) : (∑ i, g i * ((∑ p, F p i) / A)) / B = (∑ p, (∑ i, g i * F p i) / B) / A := by
  have e1 : ∀ i, g i * ((∑ p, F p i) / A) = (∑ p, g i * F p i) / A := fun i => by
    rw [← mul_div_assoc, Finset.mul_sum]
  simp only [e1]
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm, mul_comm A B]

variable {W : WeightedBundledGame} {m : Fin W.nE → ℕ} {η : ℝ}

open Classical in
/-- The acceptance relation of a weighted edge, as a `Bool`, to match
`QuasirandomBlowup.mixing`. -/
def accB (W : WeightedBundledGame) (e : Fin W.nE) (σ : Fin W.sA) (τ : Fin W.sB) : Bool :=
  decide (W.game.accepts e σ τ)

theorem accB_iff (W : WeightedBundledGame) (e : Fin W.nE) (σ : Fin W.sA) (τ : Fin W.sB) :
    accB W e σ τ = true ↔ W.game.accepts e σ τ := by
  classical
  simp [accB]

section

variable (qb : QuasirandomBlowup W.nA W.nB W.nE W.sA W.sB W.game.left W.game.right m η)

/-- The embedding of the copy-pairs simulating `e` into the blow-up's edge type. -/
def emb (e : Fin W.nE) : Fin qb.K × Fin qb.T ↪ Fin (W.nA * qb.K) × Fin (W.nB * qb.T) where
  toFun p := (finProdFinEquiv (W.game.left e, p.1), finProdFinEquiv (W.game.right e, p.2))
  inj' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp only [Prod.mk.injEq] at h
    have h1 := finProdFinEquiv.injective h.1
    have h2 := finProdFinEquiv.injective h.2
    simp only [Prod.mk.injEq] at h1 h2
    exact Prod.ext h1.2 h2.2

@[simp] theorem emb_apply (e : Fin W.nE) (p : Fin qb.K × Fin qb.T) :
    emb qb e p = (finProdFinEquiv (W.game.left e, p.1), finProdFinEquiv (W.game.right e, p.2)) :=
  rfl

@[simp] theorem symm_fst_emb (e : Fin W.nE) (p : Fin qb.K × Fin qb.T) :
    finProdFinEquiv.symm (emb qb e p).1 = (W.game.left e, p.1) :=
  finProdFinEquiv.symm_apply_apply _

@[simp] theorem symm_snd_emb (e : Fin W.nE) (p : Fin qb.K × Fin qb.T) :
    finProdFinEquiv.symm (emb qb e p).2 = (W.game.right e, p.2) :=
  finProdFinEquiv.symm_apply_apply _

/-- **At most one weighted edge is simulated at any pair of copies.** -/
theorem emb_unique {e e' : Fin W.nE} {p p' : Fin qb.K × Fin qb.T}
    (hp : p ∈ qb.edgeSet e) (hp' : p' ∈ qb.edgeSet e') (h : emb qb e p = emb qb e' p') :
    e = e' := by
  by_contra hne
  simp only [emb_apply, Prod.mk.injEq] at h
  have h1 := finProdFinEquiv.injective h.1
  have h2 := finProdFinEquiv.injective h.2
  simp only [Prod.mk.injEq] at h1 h2
  have hpp : p = p' := Prod.ext h1.2 h2.2
  have := qb.disjoint_parallel e e' hne h1.1 h2.1
  rw [Finset.disjoint_left] at this
  exact this hp (hpp ▸ hp')

/-- The blocks of simulating pairs are pairwise disjoint. -/
theorem block_disjoint {e e' : Fin W.nE} (hne : e ≠ e') :
    Disjoint ((qb.edgeSet e).map (emb qb e)) ((qb.edgeSet e').map (emb qb e')) := by
  rw [Finset.disjoint_left]
  rintro x hx hx'
  rw [Finset.mem_map] at hx hx'
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨p', hp', hpe⟩ := hx'
  exact hne (emb_unique qb hp hp' hpe.symm)

/-- **The edge set of the blow-up.** -/
def edges : Finset (Fin (W.nA * qb.K) × Fin (W.nB * qb.T)) :=
  Finset.univ.biUnion fun e : Fin W.nE => (qb.edgeSet e).map (emb qb e)

theorem edges_card : (edges qb).card = qb.N * ∑ e : Fin W.nE, m e := by
  classical
  rw [edges, Finset.card_biUnion (fun e _ e' _ h => block_disjoint qb h)]
  simp only [Finset.card_map, qb.card_edgeSet]
  rw [Finset.mul_sum]

/-- Counting the pairs of the blow-up satisfying a predicate, block by block. -/
theorem edges_filter_card (P : Fin (W.nA * qb.K) × Fin (W.nB * qb.T) → Prop)
    [DecidablePred P] :
    ((edges qb).filter P).card
      = ∑ e : Fin W.nE, ((qb.edgeSet e).filter fun p => P (emb qb e p)).card := by
  classical
  rw [edges, Finset.filter_biUnion,
    Finset.card_biUnion (fun e _ e' _ h => (block_disjoint qb h).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.filter_map, Finset.card_map]
  rfl

open Classical in
/-- **The constraint carried by a pair of copies**: the constraint of the unique weighted edge
simulated there, and the empty constraint at a pair that simulates none. -/
def constraint (x : Fin (W.nA * qb.K)) (y : Fin (W.nB * qb.T)) : Finset (Fin W.sA × Fin W.sB) :=
  Finset.univ.filter fun q => ∃ e : Fin W.nE,
    W.game.left e = (finProdFinEquiv.symm x).1 ∧ W.game.right e = (finProdFinEquiv.symm y).1 ∧
      ((finProdFinEquiv.symm x).2, (finProdFinEquiv.symm y).2) ∈ qb.edgeSet e ∧
      W.game.accepts e q.1 q.2

/-- At a simulated pair, the constraint is the constraint of the weighted edge simulated there. -/
theorem mem_constraint_emb {e : Fin W.nE} {p : Fin qb.K × Fin qb.T} (hp : p ∈ qb.edgeSet e)
    (q : Fin W.sA × Fin W.sB) :
    q ∈ constraint qb (emb qb e p).1 (emb qb e p).2 ↔ W.game.accepts e q.1 q.2 := by
  classical
  rw [constraint, Finset.mem_filter]
  simp only [symm_fst_emb, symm_snd_emb, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e', h1, h2, hmem, hacc⟩
    have : emb qb e' p = emb qb e p := by
      simp only [emb_apply, h1, h2]
    have hee : e' = e := emb_unique qb (by simpa using hmem) hp this
    subst hee
    exact hacc
  · intro hacc
    exact ⟨e, rfl, rfl, by simpa using hp, hacc⟩

variable (hm : 0 < ∑ e : Fin W.nE, m e)

include hm in
theorem edges_nonempty : (edges qb).Nonempty := by
  rw [← Finset.card_pos, edges_card]
  exact Nat.mul_pos qb.N_pos hm

include hm in
/-- **The blow-up, as a `LabelCover`.** -/
def cover : LabelCover (Fin (W.nA * qb.K)) (Fin (W.nB * qb.T)) (Fin W.sA) (Fin W.sB) where
  edges := edges qb
  constraint := fun p => constraint qb p.1 p.2
  edges_nonempty := edges_nonempty qb hm

include hm in
/-- **The blow-up, as a `BundledGame`.** -/
@[reducible] def game : BundledGame where
  nA := W.nA * qb.K
  nB := W.nB * qb.T
  sA := W.sA
  sB := W.sB
  game := cover qb hm

@[simp] theorem game_sA : (game qb hm).sA = W.sA := rfl

/-! ### The two colourings an assignment of the blow-up induces -/

/-- The colouring of the left copies. -/
def phi (c : LabelCover.Assignment (cover qb hm)) : Fin W.nA → Fin qb.K → Fin W.sA :=
  fun a u => c.labelA (finProdFinEquiv (a, u))

/-- The colouring of the right copies. -/
def psi (c : LabelCover.Assignment (cover qb hm)) : Fin W.nB → Fin qb.T → Fin W.sB :=
  fun b v => c.labelB (finProdFinEquiv (b, v))

/-- The assignment of the weighted game read off at the copy pair `(u, v)`. -/
def roundAssign (c : LabelCover.Assignment (cover qb hm)) (u : Fin qb.K) (v : Fin qb.T) :
    W.game.Assignment where
  labelA a := phi qb hm c a u
  labelB b := psi qb hm c b v

/-- The copy-constant lift of an assignment of the weighted game. -/
def liftAssign (c : W.game.Assignment) : LabelCover.Assignment (cover qb hm) where
  labelA x := c.labelA (finProdFinEquiv.symm x).1
  labelB y := c.labelB (finProdFinEquiv.symm y).1

/-- A simulated pair is satisfied exactly when its weighted edge is accepted by the two copy
labels. -/
theorem satisfies_emb (c : LabelCover.Assignment (cover qb hm)) {e : Fin W.nE}
    {p : Fin qb.K × Fin qb.T} (hp : p ∈ qb.edgeSet e) :
    (cover qb hm).satisfies c (emb qb e p)
      ↔ accB W e (phi qb hm c (W.game.left e) p.1) (psi qb hm c (W.game.right e) p.2) = true := by
  rw [LabelCover.satisfies]
  show _ ∈ constraint qb (emb qb e p).1 (emb qb e p).2 ↔ _
  rw [mem_constraint_emb qb hp, accB_iff]
  rfl

/-- **The satisfied-pair count of the blow-up, block by block.** -/
theorem numSatisfied_eq (c : LabelCover.Assignment (cover qb hm)) :
    (cover qb hm).numSatisfied c
      = ∑ e : Fin W.nE, ((qb.edgeSet e).filter fun p =>
          accB W e (phi qb hm c (W.game.left e) p.1) (psi qb hm c (W.game.right e) p.2)).card := by
  classical
  rw [LabelCover.numSatisfied]
  show ((edges qb).filter _).card = _
  rw [edges_filter_card qb]
  refine Finset.sum_congr rfl fun e _ => congrArg Finset.card ?_
  exact Finset.filter_congr fun p hp => by
    simpa using satisfies_emb qb hm c hp

theorem sum_mult_pos (hm : 0 < ∑ e : Fin W.nE, m e) :
    (0 : ℝ) < ∑ e : Fin W.nE, (m e : ℝ) := by
  have h : ((0 : ℕ) : ℝ) < ((∑ e : Fin W.nE, m e : ℕ) : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_sum] at h
  simpa using h

/-! ### Completeness: the copy-constant lift loses nothing -/

@[simp] theorem phi_liftAssign (c : W.game.Assignment) (a : Fin W.nA) (u : Fin qb.K) :
    phi qb hm (liftAssign qb hm c) a u = c.labelA a := by
  show c.labelA (finProdFinEquiv.symm (finProdFinEquiv (a, u))).1 = c.labelA a
  rw [Equiv.symm_apply_apply]

@[simp] theorem psi_liftAssign (c : W.game.Assignment) (b : Fin W.nB) (v : Fin qb.T) :
    psi qb hm (liftAssign qb hm c) b v = c.labelB b := by
  show c.labelB (finProdFinEquiv.symm (finProdFinEquiv (b, v))).1 = c.labelB b
  rw [Equiv.symm_apply_apply]

open Classical in
theorem numSatisfied_liftAssign (c : W.game.Assignment) :
    (((cover qb hm).numSatisfied (liftAssign qb hm c) : ℕ) : ℝ)
      = (qb.N : ℝ) * ∑ e : Fin W.nE, (if W.game.Satisfies c e then (m e : ℝ) else 0) := by
  classical
  rw [numSatisfied_eq, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : W.game.Satisfies c e
  · have hall : ∀ p ∈ qb.edgeSet e,
        accB W e (phi qb hm (liftAssign qb hm c) (W.game.left e) p.1)
          (psi qb hm (liftAssign qb hm c) (W.game.right e) p.2) = true := by
      intro p _
      have h' : W.game.accepts e (c.labelA (W.game.left e)) (c.labelB (W.game.right e)) := h
      simpa using (accB_iff W e (c.labelA (W.game.left e)) (c.labelB (W.game.right e))).2 h'
    rw [Finset.filter_true_of_mem hall, qb.card_edgeSet, ite_eq_left h]
    push_cast; ring
  · have hall : ∀ p ∈ qb.edgeSet e,
        ¬ (accB W e (phi qb hm (liftAssign qb hm c) (W.game.left e) p.1)
          (psi qb hm (liftAssign qb hm c) (W.game.right e) p.2) = true) := by
      intro p _ hc
      refine h ?_
      show W.game.accepts e (c.labelA (W.game.left e)) (c.labelB (W.game.right e))
      exact (accB_iff W e _ _).1 (by simpa using hc)
    rw [Finset.filter_false_of_mem hall, ite_eq_right h]
    simp

open Classical in
/-- **The value of the copy-constant lift** is the simulated weight of the satisfied edges. -/
theorem value_liftAssign (c : W.game.Assignment) :
    (cover qb hm).value (liftAssign qb hm c)
      = (∑ e : Fin W.nE, (if W.game.Satisfies c e then (m e : ℝ) else 0))
          / (∑ e : Fin W.nE, (m e : ℝ)) := by
  have hN : (qb.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 qb.N_pos.ne'
  rw [LabelCover.value, numSatisfied_liftAssign]
  show _ / (((edges qb).card : ℕ) : ℝ) = _
  rw [edges_card]
  push_cast
  rw [mul_div_mul_left _ _ hN]

/-! ### Soundness: the blow-up value is the rounded value, up to the mixing error -/

/-- The mixing inequality, divided through by the number of simulated pairs. -/
theorem value_le_density (c : LabelCover.Assignment (cover qb hm)) :
    (cover qb hm).value c
      ≤ (∑ e : Fin W.nE, (m e : ℝ) *
            (((Finset.univ.filter fun p : Fin qb.K × Fin qb.T =>
                accB W e (phi qb hm c (W.game.left e) p.1)
                  (psi qb hm c (W.game.right e) p.2)).card : ℝ) / ((qb.K : ℝ) * (qb.T : ℝ))))
          / (∑ e : Fin W.nE, (m e : ℝ)) + η := by
  classical
  have hS : (0 : ℝ) < ∑ e : Fin W.nE, (m e : ℝ) := sum_mult_pos hm
  have hN : (0 : ℝ) < (qb.N : ℝ) := by exact_mod_cast qb.N_pos
  have hmix := qb.mixing (phi qb hm c) (psi qb hm c) (accB W)
  have hcast : ∀ e : Fin W.nE, (((qb.N * m e : ℕ) : ℝ)) = (qb.N : ℝ) * (m e : ℝ) := by
    intro e; push_cast; ring
  simp only [hcast] at hmix
  rw [LabelCover.value, numSatisfied_eq, Nat.cast_sum]
  show (∑ e : Fin W.nE, _) / (((edges qb).card : ℕ) : ℝ) ≤ _
  rw [edges_card]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have hrw : ∑ e : Fin W.nE, (qb.N : ℝ) * (m e : ℝ) *
      (((Finset.univ.filter fun p : Fin qb.K × Fin qb.T =>
          accB W e (phi qb hm c (W.game.left e) p.1)
            (psi qb hm c (W.game.right e) p.2)).card : ℝ) / ((qb.K : ℝ) * (qb.T : ℝ)))
      = (qb.N : ℝ) * ∑ e : Fin W.nE, (m e : ℝ) *
        (((Finset.univ.filter fun p : Fin qb.K × Fin qb.T =>
            accB W e (phi qb hm c (W.game.left e) p.1)
              (psi qb hm c (W.game.right e) p.2)).card : ℝ) / ((qb.K : ℝ) * (qb.T : ℝ))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [hrw] at hmix
  have hdiv : ((∑ e : Fin W.nE, (m e : ℝ) *
      (((Finset.univ.filter fun p : Fin qb.K × Fin qb.T =>
          accB W e (phi qb hm c (W.game.left e) p.1)
            (psi qb hm c (W.game.right e) p.2)).card : ℝ) / ((qb.K : ℝ) * (qb.T : ℝ))))
        / (∑ e : Fin W.nE, (m e : ℝ)) + η) * ((qb.N : ℝ) * ∑ e : Fin W.nE, (m e : ℝ))
      = (qb.N : ℝ) * (∑ e : Fin W.nE, (m e : ℝ) *
          (((Finset.univ.filter fun p : Fin qb.K × Fin qb.T =>
              accB W e (phi qb hm c (W.game.left e) p.1)
                (psi qb hm c (W.game.right e) p.2)).card : ℝ) / ((qb.K : ℝ) * (qb.T : ℝ))))
        + η * ((qb.N : ℝ) * ∑ e : Fin W.nE, (m e : ℝ)) := by
    field_simp
  rw [hdiv]
  exact hmix

open Classical in
/-- The full-product acceptance count of an edge, as a sum of indicators of the assignments
read off at the copy pairs. -/
theorem card_full_filter (c : LabelCover.Assignment (cover qb hm)) (e : Fin W.nE) :
    ((Finset.univ.filter fun p : Fin qb.K × Fin qb.T =>
        accB W e (phi qb hm c (W.game.left e) p.1)
          (psi qb hm c (W.game.right e) p.2)).card : ℝ)
      = ∑ p : Fin qb.K × Fin qb.T,
          (if W.game.Satisfies (roundAssign qb hm c p.1 p.2) e then (1 : ℝ) else 0) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : (accB W e (phi qb hm c (W.game.left e) p.1)
      (psi qb hm c (W.game.right e) p.2) = true)
      ↔ W.game.Satisfies (roundAssign qb hm c p.1 p.2) e := accB_iff W e _ _
  by_cases h : W.game.Satisfies (roundAssign qb hm c p.1 p.2) e
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; norm_num
  · rw [ite_eq_right (fun hc => h (hiff.1 hc)), ite_eq_right h]; norm_num

open Classical in
/-- Averaging the full-product densities over the copy pairs. -/
theorem density_sum_eq (c : LabelCover.Assignment (cover qb hm)) :
    (∑ e : Fin W.nE, (m e : ℝ) *
        (((Finset.univ.filter fun p : Fin qb.K × Fin qb.T =>
            accB W e (phi qb hm c (W.game.left e) p.1)
              (psi qb hm c (W.game.right e) p.2)).card : ℝ) / ((qb.K : ℝ) * (qb.T : ℝ))))
        / (∑ e : Fin W.nE, (m e : ℝ))
      = (∑ p : Fin qb.K × Fin qb.T,
          (∑ e : Fin W.nE, (m e : ℝ) *
              (if W.game.Satisfies (roundAssign qb hm c p.1 p.2) e then (1 : ℝ) else 0))
            / (∑ e : Fin W.nE, (m e : ℝ))) / ((qb.K : ℝ) * (qb.T : ℝ)) := by
  simp only [card_full_filter qb hm c]
  have e1 : ∀ e : Fin W.nE, (m e : ℝ) * ((∑ p : Fin qb.K × Fin qb.T,
        (if W.game.Satisfies (roundAssign qb hm c p.1 p.2) e then (1 : ℝ) else 0))
          / ((qb.K : ℝ) * (qb.T : ℝ)))
      = (∑ p : Fin qb.K × Fin qb.T, (m e : ℝ) *
          (if W.game.Satisfies (roundAssign qb hm c p.1 p.2) e then (1 : ℝ) else 0))
          / ((qb.K : ℝ) * (qb.T : ℝ)) := by
    intro e; rw [← mul_div_assoc, Finset.mul_sum]
  simp only [e1]
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm,
    mul_comm ((qb.K : ℝ) * (qb.T : ℝ)) (∑ e : Fin W.nE, (m e : ℝ))]

include hm in
open Classical in
/-- **The simulated value of a weighted assignment is its true value, up to the `ℓ¹` error of the
multiplicities.**  Combined with the `No` promise this bounds every rounded assignment. -/
theorem sum_mult_ind_le {t ε : ℝ} (ht : W.No t)
    (hsupp : ∀ e, e ∉ W.game.edges → m e = 0)
    (hclose : ∑ e ∈ W.game.edges,
      |(m e : ℝ) / (∑ e' : Fin W.nE, (m e' : ℝ)) - W.game.weight e| ≤ ε)
    (d : W.game.Assignment) :
    (∑ e : Fin W.nE, (m e : ℝ) * (if W.game.Satisfies d e then (1 : ℝ) else 0))
        / (∑ e : Fin W.nE, (m e : ℝ)) ≤ t + ε := by
  have hS : (0 : ℝ) < ∑ e : Fin W.nE, (m e : ℝ) := sum_mult_pos hm
  set S : ℝ := ∑ e : Fin W.nE, (m e : ℝ) with hSdef
  set ind : Fin W.nE → ℝ := fun e => if W.game.Satisfies d e then (1 : ℝ) else 0 with hind
  have hstep1 : (∑ e : Fin W.nE, (m e : ℝ) * ind e) / S
      = ∑ e ∈ W.game.edges, ((m e : ℝ) / S) * ind e := by
    rw [Finset.sum_div]
    refine (Finset.sum_subset (Finset.subset_univ W.game.edges) ?_).symm.trans ?_
    · intro e _ he
      rw [hsupp e he]
      simp
    · exact Finset.sum_congr rfl fun e _ => by ring
  have hval : W.game.value d = ∑ e ∈ W.game.edges, W.game.weight e * ind e := by
    rw [WeightedGame.value, wexp]
  have hterm : ∀ e ∈ W.game.edges,
      ((m e : ℝ) / S) * ind e - W.game.weight e * ind e
        ≤ |(m e : ℝ) / S - W.game.weight e| := by
    intro e _
    have hsub : ((m e : ℝ) / S) * ind e - W.game.weight e * ind e
        = ((m e : ℝ) / S - W.game.weight e) * ind e := by ring
    rw [hsub, hind]
    by_cases h : W.game.Satisfies d e
    · simp only [ite_eq_left h, mul_one]
      exact le_abs_self _
    · simp only [ite_eq_right h, mul_zero]
      exact abs_nonneg _
  have hdiff : (∑ e ∈ W.game.edges, ((m e : ℝ) / S) * ind e)
      - (∑ e ∈ W.game.edges, W.game.weight e * ind e) ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum hterm).trans hclose
  have hvle : W.game.value d ≤ t := ht d
  rw [hstep1]
  rw [hval] at hvle
  linarith

/-- **The soundness estimate.**  If every assignment of the weighted game has value at most `t`
(`W.No t`) and the normalized multiplicities are within `ℓ¹` distance `ε` of the weights, every
assignment of the blow-up has value at most `t + ε + η`. -/
theorem value_le_of_no {t ε : ℝ} (ht : W.No t)
    (hsupp : ∀ e, e ∉ W.game.edges → m e = 0)
    (hclose : ∑ e ∈ W.game.edges,
      |(m e : ℝ) / (∑ e' : Fin W.nE, (m e' : ℝ)) - W.game.weight e| ≤ ε)
    (c : LabelCover.Assignment (cover qb hm)) :
    (cover qb hm).value c ≤ t + ε + η := by
  classical
  have hKT : (0 : ℝ) < (qb.K : ℝ) * (qb.T : ℝ) := by
    have hK : (0 : ℝ) < (qb.K : ℝ) := by exact_mod_cast qb.K_pos
    have hT : (0 : ℝ) < (qb.T : ℝ) := by exact_mod_cast qb.T_pos
    positivity
  have h1 := value_le_density qb hm c
  rw [density_sum_eq qb hm c] at h1
  have h2 : (∑ p : Fin qb.K × Fin qb.T,
      (∑ e : Fin W.nE, (m e : ℝ) *
        (if W.game.Satisfies (roundAssign qb hm c p.1 p.2) e then (1 : ℝ) else 0))
          / (∑ e : Fin W.nE, (m e : ℝ)))
      ≤ ((qb.K : ℝ) * (qb.T : ℝ)) * (t + ε) := by
    refine (Finset.sum_le_sum fun p _ =>
      sum_mult_ind_le hm ht hsupp hclose (roundAssign qb hm c p.1 p.2)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring_nf
    rfl
  have h3 : (∑ p : Fin qb.K × Fin qb.T,
      (∑ e : Fin W.nE, (m e : ℝ) *
        (if W.game.Satisfies (roundAssign qb hm c p.1 p.2) e then (1 : ℝ) else 0))
          / (∑ e : Fin W.nE, (m e : ℝ))) / ((qb.K : ℝ) * (qb.T : ℝ)) ≤ t + ε := by
    rw [div_le_iff₀ hKT]
    calc _ ≤ ((qb.K : ℝ) * (qb.T : ℝ)) * (t + ε) := h2
      _ = (t + ε) * ((qb.K : ℝ) * (qb.T : ℝ)) := by ring
  linarith

/-! ### The constraint degree is inherited -/

/-- Only edges of the weighted game are simulated. -/
theorem mem_edges_of_edgeSet (hsupp : ∀ e, e ∉ W.game.edges → m e = 0) {e : Fin W.nE}
    {p : Fin qb.K × Fin qb.T} (hp : p ∈ qb.edgeSet e) : e ∈ W.game.edges := by
  by_contra he
  have hc : (qb.edgeSet e).card = 0 := by rw [qb.card_edgeSet, hsupp e he, Nat.mul_zero]
  rw [Finset.card_eq_zero] at hc
  rw [hc] at hp
  exact absurd hp (Finset.notMem_empty p)

include hm in
/-- **The blow-up is `d`-to-`1` whenever the weighted game is.**  Every simulated pair carries the
constraint of its unique weighted edge, unchanged. -/
theorem isDTo1 (hsupp : ∀ e, e ∉ W.game.edges → m e = 0) {d : ℕ} (hd : W.IsDTo1 d) :
    (game qb hm).IsDTo1 d := by
  classical
  intro x hx
  obtain ⟨e, -, hx'⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx'
  obtain ⟨f, hf1, hf2⟩ := hd e (mem_edges_of_edgeSet qb hsupp hp)
  refine ⟨f, ?_, ?_⟩
  · intro σ τ
    show (σ, τ) ∈ constraint qb (emb qb e p).1 (emb qb e p).2 ↔ _
    rw [mem_constraint_emb qb hp]
    exact hf1 σ τ
  · intro τ
    have h := hf2 τ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    simpa using h

end

/-! ### Assembling the unweighted game -/

/-- An assignment of a bundled weighted game is a pair of label functions. -/
def assignEquiv (W : WeightedBundledGame) :
    W.game.Assignment ≃ ((Fin W.nA → Fin W.sA) × (Fin W.nB → Fin W.sB)) where
  toFun c := (c.labelA, c.labelB)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance (W : WeightedBundledGame) : Finite W.game.Assignment :=
  Finite.of_equiv _ (assignEquiv W).symm

open Classical in
/-- The weighted value of an assignment is the mass of the edges it satisfies. -/
theorem value_eq_sum_filter (W : WeightedBundledGame) (c : W.game.Assignment) :
    W.game.value c
      = ∑ e ∈ W.game.edges.filter (fun e => W.game.Satisfies c e), W.game.weight e := by
  rw [WeightedGame.value, wexp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  split <;> ring

open Classical in
/-- **The blow-up simulation, with the favoured edge set as a parameter.**  Completeness is stated
for an assignment that satisfies all of `U`; the transfer below instantiates `U` at the edges an
optimal assignment satisfies, which is what makes the completeness clause exact. -/
theorem exists_game_aux (W : WeightedBundledGame) {η : ℝ} (hη : 0 < η)
    (U : Finset (Fin W.nE)) (hU : U ⊆ W.game.edges) :
    ∃ G : BundledGame, G.sA = W.sA ∧ (∀ d : ℕ, W.IsDTo1 d → G.IsDTo1 d) ∧
      (∀ t : ℝ, W.No t → G.No (t + η)) ∧
      (∀ c : W.game.Assignment, (∀ e ∈ U, W.game.Satisfies c e) →
        G.Yes (∑ e ∈ U, W.game.weight e)) := by
  obtain ⟨m, hsupp, hMpos, hUmass, hclose⟩ :=
    exists_round_weights W.game.edges W.game.weight W.game.weight_nonneg W.game.weight_total hU
      (half_pos hη)
  have hsum_eq : ∑ e : Fin W.nE, (m e : ℝ) = ∑ e ∈ W.game.edges, (m e : ℝ) := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro e _ he
    rw [hsupp e he]
    simp
  have hmpos : 0 < ∑ e : Fin W.nE, m e := by
    refine lt_of_lt_of_le hMpos (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_)
    exact fun _ _ _ => Nat.zero_le _
  obtain ⟨qb⟩ := exists_quasirandomBlowup W.nA W.nB W.nE W.sA W.sB W.game.left W.game.right m
    (half_pos hη)
  have hS : (0 : ℝ) < ∑ e : Fin W.nE, (m e : ℝ) := Blowup.sum_mult_pos hmpos
  refine ⟨Blowup.game qb hmpos, rfl, fun d hd => Blowup.isDTo1 qb hmpos hsupp hd, ?_, ?_⟩
  · intro t ht c
    have := Blowup.value_le_of_no qb hmpos (ε := η / 2) ht hsupp
      (by rw [hsum_eq]; exact hclose) c
    have heq : t + η / 2 + η / 2 = t + η := by ring
    rw [heq] at this
    exact this
  · intro c hc
    refine ⟨Blowup.liftAssign qb hmpos c, ?_⟩
    rw [Blowup.value_liftAssign]
    have h1 : ∑ e ∈ U, (m e : ℝ)
        ≤ ∑ e : Fin W.nE, (if W.game.Satisfies c e then (m e : ℝ) else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro e he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ e, hc e he⟩
    rw [le_div_iff₀ hS]
    rw [hsum_eq]
    calc (∑ e ∈ U, W.game.weight e) * ∑ e ∈ W.game.edges, (m e : ℝ)
        ≤ ∑ e ∈ U, (m e : ℝ) := hUmass
      _ ≤ _ := h1

/-- **Unweighting.**  Every weighted bundled game is simulated by an unweighted bundled game with
the same left alphabet that keeps `d`-to-`1` constraints, keeps the completeness threshold
exactly, and loses at most `η` in soundness. -/
theorem exists_bundledGame (W : WeightedBundledGame) {η : ℝ} (hη : 0 < η) :
    ∃ G : BundledGame, G.sA = W.sA ∧ (∀ d : ℕ, W.IsDTo1 d → G.IsDTo1 d) ∧
      (∀ t : ℝ, W.Yes t → G.Yes t) ∧ (∀ t : ℝ, W.No t → G.No (t + η)) := by
  classical
  by_cases hne : Nonempty W.game.Assignment
  · have := hne
    obtain ⟨c₀, hc₀⟩ := Finite.exists_max W.game.value
    obtain ⟨G, hsA, hdeg, hno, hyes⟩ := exists_game_aux W hη
      (W.game.edges.filter fun e => W.game.Satisfies c₀ e) (Finset.filter_subset _ _)
    refine ⟨G, hsA, hdeg, ?_, hno⟩
    intro t ht
    obtain ⟨c, hc⟩ := ht
    obtain ⟨cG, hcG⟩ := hyes c₀ fun e he => (Finset.mem_filter.1 he).2
    refine ⟨cG, le_trans (hc.trans (hc₀ c)) ?_⟩
    rw [value_eq_sum_filter W c₀]
    exact hcG
  · obtain ⟨G, hsA, hdeg, hno, -⟩ := exists_game_aux W hη ∅ (Finset.empty_subset _)
    exact ⟨G, hsA, hdeg, fun _ ht => absurd ⟨ht.choose⟩ hne, hno⟩

end Blowup

end UniqueGames.DKKMS
