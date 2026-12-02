import Hardness.ThreeLin.Basic
import CslibFrontier.Computability.PCP.ConstraintGraph
import Games.Projection.Basic
import Probability.FDist.Uniform
import Probability.FDist.MapBind

/-!
# A constraint graph as a projection game

For a constraint graph `G` over `α` (with `|α| ≥ 2`) we build a two-prover projection game in the
`Games.ProjectionGame` model (the model of Rao's parallel repetition theorem and of
the folded Håstad verifier).  The question distribution is uniform over `2m + 1` *slots*: two per
edge occurrence (edge indices are kept, so parallel edges count separately) plus one dummy slot.

* right prover (`B = α × α`) gets an edge `(e, copy)`, left prover (`A = α`) gets a vertex;
* a *live* edge (one admitting a valid label pair, where a valid pair satisfies the relation and,
  for a loop, has equal coordinates) has its two slots at `(tail, (e, false))` and
  `(head, (e, false))`; the projection reads the coordinate of the *repaired* pair `D.r e b` (the
  repair is the identity on valid pairs and lands in valid pairs);
* a *dead* edge has its two slots at `(tail, (e, false))` and `(tail, (e, true))` with constant
  projections `c₀ ≠ c₁`, so every strategy loses one of them.

Results: `value_eq_one_of_satisfiable` and `value_le_of_unsatVal` (`value ≤ 1 - unsatVal/3` once
`G` has an edge).  The repair, `c₀` and `c₁` are a parameter `D : Data G`, so that a
polynomial-time implementation of the reduction can supply explicit choices rather than classical
ones.
-/

namespace Hardness.ThreeLin

open Cslib.PCP Games

noncomputable section

namespace GraphGame

variable {α : Type} [Fintype α] [DecidableEq α]
variable {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m) α)

/-- A valid label pair for edge `e`. -/
def Valid (e : Fin m) (p : α × α) : Prop :=
  G.rel e p.1 p.2 ∧ (G.src e = G.dst e → p.1 = p.2)

/-- An edge admitting a valid label pair. -/
def Live (e : Fin m) : Prop := ∃ p, Valid G e p

/-- The choices the game depends on: a repair map `r` on the label pairs of each edge, which fixes
valid pairs (`r_fix`) and maps every pair of a live edge to a valid one (`r_valid`), and two
distinct labels `c0 ≠ c1`, the constant projections of the two slots of a dead edge (`c0` is also
the projection of the dummy slot). -/
structure Data where
  r : Fin m → α × α → α × α
  c0 : α
  c1 : α
  c_ne : c0 ≠ c1
  r_fix : ∀ e p, Valid G e p → r e p = p
  r_valid : ∀ e p, Live G e → Valid G e (r e p)

/-- Some choice of data exists when `α` has two distinct elements. -/
theorem nonempty_data [Nontrivial α] : Nonempty (Data G) := by
  classical
  obtain ⟨c0, c1, hc⟩ := exists_pair_ne α
  refine ⟨{ r := fun e p => if Valid G e p then p else
              if h : Live G e then h.choose else p
            c0 := c0, c1 := c1, c_ne := hc, r_fix := ?_, r_valid := ?_ }⟩
  · intro e p hp; simp [hp]
  · intro e p hl
    by_cases hp : Valid G e p
    · simp [hp]
    · simp only [hp, ite_false, dif_pos hl]; exact hl.choose_spec

/-- Left questions (vertices, plus a dummy). -/
abbrev X (_ : ConstraintGraph (Fin n) (Fin m) α) := Option (Fin n)
/-- Right questions (edge copies, plus a dummy). -/
abbrev Y (_ : ConstraintGraph (Fin n) (Fin m) α) := Option (Fin m × Bool)
/-- Slots: two per edge, plus a dummy. -/
abbrev Slot (_ : ConstraintGraph (Fin n) (Fin m) α) := Option (Fin m × Bool)

open Classical in
/-- The question pair of a slot. -/
def slotQ : Slot G → X G × Y G
  | none => (none, none)
  | some (e, false) => (some (G.src e), some (e, false))
  | some (e, true) =>
      if Live G e then (some (G.dst e), some (e, false)) else (some (G.src e), some (e, true))

open Probability
open Classical in
/-- The projection constraints. -/
def proj (D : Data G) (x : X G) : Y G → α × α → α
  | none, _ => D.c0
  | some (e, t), b =>
      if Live G e then
        (if t then D.c0 else if x = some (G.src e) then (D.r e b).1 else (D.r e b).2)
      else (if t then D.c1 else D.c0)

/-- **The projection game of a constraint graph**: questions are the `slotQ` images of a uniform
slot, and the constraints are `proj G D`. -/
def game (D : Data G) : ProjectionGame (X G) (Y G) α (α × α) where
  q := (FDist.uniform (Slot G)).map (slotQ G)
  proj := proj G D

/-- Winning at a slot. -/
def WinAt (D : Data G) (σ : Strategy (X G) (Y G) α (α × α)) (s : Slot G) : Prop :=
  σ.1 (slotQ G s).1 = proj G D (slotQ G s).1 (slotQ G s).2 (σ.2 (slotQ G s).2)

theorem card_slot : Fintype.card (Slot G) = 2 * m + 1 := by
  simp [Fintype.card_option, Fintype.card_prod]; ring

open Classical in
theorem winProb_eq (D : Data G) (σ : Strategy (X G) (Y G) α (α × α)) :
    (game G D).winProb σ =
      ((Finset.univ.filter (WinAt G D σ)).card : ℝ) / (2 * m + 1 : ℕ) := by
  classical
  unfold ProjectionGame.winProb game
  simp only
  rw [FDist.prob_map_preimage, FDist.uniform_prob_eq_average_indicator, card_slot]
  congr 1
  rw [Finset.sum_boole]
  rfl

/-- The vertex assignment read from a strategy. -/
def assignOf (σ : Strategy (X G) (Y G) α (α × α)) : Fin n → α := fun v => σ.1 (some v)

/-- **Local soundness.** Winning both slots of an edge forces the edge to be satisfied. -/
theorem satisfies_of_win_both (D : Data G) (σ : Strategy (X G) (Y G) α (α × α))
    (e : Fin m) (h0 : WinAt G D σ (some (e, false)))
    (h1 : WinAt G D σ (some (e, true))) : G.Satisfies (assignOf G σ) e := by
  classical
  unfold WinAt at h0 h1
  by_cases hl : Live G e
  · have hv := D.r_valid e (σ.2 (some (e, false))) hl
    simp only [slotQ, proj, hl, ite_true, Bool.false_eq_true, ite_false] at h0 h1
    unfold ConstraintGraph.Satisfies
    simp only [assignOf]
    rw [h0]
    by_cases hht : G.dst e = G.src e
    · rw [if_pos (by rw [hht])] at h1
      rw [h1]
      have hrel := hv.1
      rwa [← hv.2 hht.symm] at hrel
    · rw [if_neg (by simpa using hht)] at h1
      rw [h1]
      exact hv.1
  · simp only [slotQ, proj, hl, ite_false, Bool.false_eq_true, ite_true] at h0 h1
    exact absurd (h0.symm.trans h1) D.c_ne

/-- **Soundness count.** A strategy wins with probability at most `1 - u/(2m + 1)`, where `u` is
the number of edges its vertex assignment leaves unsatisfied. -/
theorem winProb_le (D : Data G) (σ : Strategy (X G) (Y G) α (α × α)) :
    (game G D).winProb σ ≤
      1 - ((G.unsatEdges (assignOf G σ)).card : ℝ) / (2 * m + 1 : ℕ) := by
  classical
  rw [winProb_eq]
  set N : ℕ := 2 * m + 1
  have hN : (0 : ℝ) < N := by positivity
  -- an injection from unsatisfied edges into losing slots
  let lose : Fin m → Slot G := fun e =>
    if WinAt G D σ (some (e, false)) then some (e, true) else some (e, false)
  have hlose_inj : Function.Injective lose := by
    intro e e' h
    simp only [lose] at h
    split_ifs at h <;> simp_all
  have hlose_mem : ∀ e ∈ G.unsatEdges (assignOf G σ),
      lose e ∈ Finset.univ.filter (fun s => ¬ WinAt G D σ s) := by
    intro e he
    rw [ConstraintGraph.mem_unsatEdges] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lose]
    split_ifs with h0
    · exact fun h1 => he (satisfies_of_win_both G D σ e h0 h1)
    · exact h0
  have hcard : (G.unsatEdges (assignOf G σ)).card ≤
      (Finset.univ.filter (fun s => ¬ WinAt G D σ s)).card :=
    Finset.card_le_card_of_injOn lose (fun e he => hlose_mem e he)
      (fun e _ e' _ h => hlose_inj h)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Slot G)))
    (p := WinAt G D σ)
  rw [Finset.card_univ, card_slot] at hsplit
  have hle : ((Finset.univ.filter (WinAt G D σ)).card : ℝ) ≤
      (N : ℝ) - ((G.unsatEdges (assignOf G σ)).card : ℝ) := by
    have : (Finset.univ.filter (WinAt G D σ)).card + (G.unsatEdges (assignOf G σ)).card ≤ N := by
      omega
    have : ((Finset.univ.filter (WinAt G D σ)).card : ℝ) +
        ((G.unsatEdges (assignOf G σ)).card : ℝ) ≤ N := by exact_mod_cast this
    linarith
  rw [div_le_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne', one_mul]
  exact hle

/-- **Soundness.** If `G` has an edge, the game value is at most `1 - unsatVal/3`. -/
theorem value_le_of_unsatVal [Nonempty α] (D : Data G) (hm : 0 < m) :
    (game G D).value ≤ 1 - G.unsatVal / 3 := by
  classical
  apply ProjectionGame.value_le_of_forall_strategy
  intro σ
  refine (winProb_le G D σ).trans ?_
  have hval : G.unsatVal ≤ G.unsatFrac (assignOf G σ) := by
    exact G.unsatVal_le (assignOf G σ)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfrac : G.unsatFrac (assignOf G σ) =
      ((G.unsatEdges (assignOf G σ)).card : ℝ) / m := by
    simp [ConstraintGraph.unsatFrac]
  set u : ℝ := ((G.unsatEdges (assignOf G σ)).card : ℝ)
  have hu : 0 ≤ u := by positivity
  have hkey : u / m / 3 ≤ u / ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith [hfrac ▸ hval]

/-- **Completeness.** A satisfiable constraint graph gives a game of value `1`. -/
theorem value_eq_one_of_satisfiable [Nonempty α] (D : Data G) (hsat : G.Satisfiable) :
    (game G D).value = 1 := by
  classical
  obtain ⟨a, ha⟩ := hsat
  let σ : Strategy (X G) (Y G) α (α × α) :=
    (fun x => match x with | none => D.c0 | some v => a v,
     fun y => match y with | none => (D.c0, D.c0) | some (e, _) => (a (G.src e), a (G.dst e)))
  have hvalid : ∀ e, Valid G e (a (G.src e), a (G.dst e)) := fun e =>
    ⟨ha e, fun h => by simp [h]⟩
  have hwin : ∀ s, WinAt G D σ s := by
    intro s
    rcases s with _ | ⟨e, t⟩
    · simp [WinAt, slotQ, proj, σ]
    · have hl : Live G e := ⟨_, hvalid e⟩
      have hr := D.r_fix e _ (hvalid e)
      cases t
      · simp [WinAt, slotQ, proj, σ, hl, hr]
      · simp only [WinAt, slotQ, proj, σ, hl, ite_true, Bool.false_eq_true, ite_false, hr]
        by_cases hht : G.dst e = G.src e
        · simp [hht]
        · simp [hht]
  apply le_antisymm
  · apply ProjectionGame.value_le_of_forall_strategy
    exact fun τ => ProjectionGame.winProb_le_one _ τ
  · have h1 : (game G D).winProb σ = 1 := by
      rw [winProb_eq]
      have : Finset.univ.filter (WinAt G D σ) = Finset.univ := by
        ext s; simp [hwin s]
      rw [this, Finset.card_univ, card_slot]
      have : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      field_simp
    rw [← h1]
    exact ProjectionGame.strategyValue_le_value _ σ

end GraphGame

end

end Hardness.ThreeLin
