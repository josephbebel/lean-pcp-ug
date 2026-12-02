import PCP.SlidingScale.Bundled
import PCP.Verifier.Query
import PCP.Composition.Soundness
import Probability.Events.Averaging

/-!
# Unconditional parameter lower bounds for PCP verifiers

This file formalizes the *unconditional* parameter lower bounds stated in §2 of
Dana Moshkovitz's column *Sliding Scale Conjectures in PCP*, in the paragraph beginning
"To clarify the parameters":

> "The lowest the error probability ε can be is exponentially small in the
> randomness r, which is polynomially small in n.  […]  the alphabet size must be
> at least polynomially large in 1/ε, since a random assignment satisfies the
> verifier with probability 1/|Σ|^q."

Concretely, we prove:

1. **Random-proof averaging** (`queryVerifier_exists_proof_acceptanceProb_ge`): for a
   `PCP.QueryPCPVerifier` whose query map hits distinct proof positions
   (injectivity per random string) and which has at least one accepting local view
   for every random string, some proof table is accepted with probability at least
   `|Σ|^{-q}` — the "random assignment" bound.  The proof averages the acceptance
   indicator over a uniformly random proof table, using the exact identity that the
   local view of a uniform table at `q` distinct positions is uniform on `Σ^q`
   (`eventProb_precomp_eq_of_injective`).
2. **Soundness forces a large alphabet** (`queryVerifier_error_ge_alphabet_zpow`,
   `queryVerifier_one_le_error_mul_alphabet_pow`, `queryVerifier_one_le_two_pow_mul_error`):
   under soundness `ε` on a no-instance, `|Σ|^{-q} ≤ ε`, i.e. `1 ≤ ε·|Σ|^q`, i.e.
   `1 ≤ 2^{answerBits·queryCount}·ε`.
3. **Random labeling for Label-Cover** (`BundledProjectionGame.exists_labeling_satFrac_ge`):
   for any left labeling `A` of a bundled projection game, choosing the right
   labeling uniformly at random satisfies in expectation a `definedFrac A / |Σ_Y|`
   fraction of the edges, so some right labeling achieves that much.  Hence a NO
   instance with a fully-defined left labeling forces `1/|Σ_Y| ≤ ε`
   (`BundledProjectionGame.one_div_sY_le_of_no`), i.e. the alphabet is at least
   `1/ε` (`BundledProjectionGame.one_div_error_le_sY`).
4. **The ε₀ floor** (`pcpVerifier_one_div_card_rand_le_error`,
   `pcpVerifier_error_floor_two_pow`): a verifier with soundness `ε` on a
   no-instance that accepts some proof on even one random string has
   `1/|Rand| ≤ ε`; with `|Rand| ≤ 2^r` this is the column's "the lowest the error
   can be is exponentially small in the randomness".
-/

namespace PCP.SlidingScale

noncomputable section

open scoped BigOperators

open Probability Probability

/-! ## Finite averaging helpers

Small general-purpose lemmas about `Probability.avg` and `Probability.eventProb` that the
parameter bounds below share.
-/

/-- Pointwise domination of functions gives domination of finite averages. -/
theorem avg_le_avg {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    Probability.avg f ≤ Probability.avg g := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- The average of a constant function over a nonempty finite type is that constant. -/
theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    Probability.avg (fun _ : α => c) = c := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Probability.avg, Finset.sum_const, nsmul_eq_mul, hcard]

/-- A uniform pointwise lower bound is a lower bound on the finite average. -/
theorem le_avg_of_forall_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ∀ x, c ≤ f x) : c ≤ Probability.avg f := by
  calc c = Probability.avg (fun _ : α => c) := (avg_const c).symm
    _ ≤ Probability.avg f := avg_le_avg h

/-- Some point of a nonempty finite type attains at least the average value. -/
theorem exists_avg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x : α, Probability.avg f ≤ f x := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image (Finset.univ : Finset α) f
    ⟨Classical.arbitrary α, Finset.mem_univ _⟩
  refine ⟨x, ?_⟩
  calc Probability.avg f ≤ Probability.avg (fun _ : α => f x) :=
        avg_le_avg fun y => hx y (Finset.mem_univ y)
    _ = f x := avg_const _

/-- Constants factor out of finite averages. -/
theorem avg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    Probability.avg (fun x => c * f x) = c * Probability.avg f := by
  unfold Probability.avg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- `eventProb` as a filtered-cardinality ratio. -/
theorem eventProb_eq_card_filter_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop)
    [DecidablePred E] :
    eventProb E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold eventProb Probability.avg
  congr 1
  rw [← Finset.sum_boole (p := E) (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : E ω <;> simp [h]

/-- An event with at least one witness has probability at least `1/|Ω|`. -/
theorem one_div_card_le_eventProb {Ω : Type*} [Fintype Ω] {E : Ω → Prop}
    (ω₀ : Ω) (h : E ω₀) :
    1 / (Fintype.card Ω : ℝ) ≤ eventProb E := by
  classical
  rw [eventProb_eq_card_filter_div E]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hpos : 0 < (Finset.univ.filter E).card :=
    Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  exact_mod_cast hpos

/-- Negative integer powers as reciprocals of natural powers, in the form the
alphabet bound uses. -/
theorem zpow_neg_natCast_eq_one_div (c : ℝ) (q : ℕ) :
    c ^ (-(q : ℤ)) = 1 / c ^ q := by
  rw [zpow_neg, zpow_natCast, one_div]

/-- From `1/a ≤ ε` with `a > 0`, conclude `1 ≤ ε·a`. -/
theorem one_le_mul_of_one_div_le {a ε : ℝ} (ha : 0 < a) (h : 1 / a ≤ ε) :
    1 ≤ ε * a := by
  rw [div_le_iff₀ ha] at h
  exact h

/-- From `1/a ≤ ε` with `a, ε > 0`, conclude `1/ε ≤ a`: an upper bound on the
error probability is a lower bound on the alphabet size. -/
theorem one_div_le_of_one_div_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (h : 1 / a ≤ ε) : 1 / ε ≤ a := by
  rw [div_le_iff₀ ha] at h
  rw [div_le_iff₀ hε, mul_comm]
  exact h

/-! ## Uniform local views of a uniformly random table

The core combinatorial fact behind the random-assignment bound: if
`f : κ → ι` is injective (the queried positions are pairwise distinct), then the
restriction `g ↦ g ∘ f` of a uniformly random table `g : ι → S` is uniform on
`κ → S`.  We prove it by exhibiting, for any two prescribed local views `v, w`,
a measure-preserving bijection of tables carrying one event onto the other
(coordinatewise transpositions), and then summing the equal fiber probabilities
to `1`.
-/

/-- For injective `f`, the events `g ∘ f = v` and `g ∘ f = w` are exchanged by a
coordinatewise transposition of `S`, hence are equiprobable. -/
theorem eventProb_precomp_swap {ι κ S : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype κ] [Fintype S]
    {f : κ → ι} (hf : Function.Injective f) (v w : κ → S) :
    eventProb (fun g : ι → S => g ∘ f = v) =
      eventProb (fun g : ι → S => g ∘ f = w) := by
  classical
  refine eventProb_equiv
    (Equiv.piCongrRight fun x : ι =>
      if h : ∃ k, f k = x then Equiv.swap (v h.choose) (w h.choose) else Equiv.refl S)
    _ _ (fun g => ?_)
  have he : ∀ k : κ,
      (if h : ∃ k', f k' = f k then Equiv.swap (v h.choose) (w h.choose)
        else Equiv.refl S) = Equiv.swap (v k) (w k) := by
    intro k
    have hex : ∃ k', f k' = f k := ⟨k, rfl⟩
    rw [dite_eq_left hex, hf hex.choose_spec]
  constructor
  · intro hg
    funext k
    have h1 : g (f k) = v k := congrFun hg k
    show (if h : ∃ k', f k' = f k then Equiv.swap (v h.choose) (w h.choose)
        else Equiv.refl S) (g (f k)) = w k
    rw [he k, h1, Equiv.swap_apply_left]
  · intro hg
    funext k
    have h1 := congrFun hg k
    have h2 : Equiv.swap (v k) (w k) (g (f k)) = w k := by
      rw [← he k]
      exact h1
    have h3 : Equiv.swap (v k) (w k) (g (f k)) = Equiv.swap (v k) (w k) (v k) := by
      rw [h2, Equiv.swap_apply_left]
    exact (Equiv.swap (v k) (w k)).injective h3

/-- **Distinct positions ⇒ uniform local view.**  For injective `f : κ → ι`, the
restriction of a uniformly random table `g : ι → S` along `f` takes any
prescribed value `v : κ → S` with probability exactly `|S|^{-|κ|}`. -/
theorem eventProb_precomp_eq_of_injective {ι κ S : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ]
    [Fintype S] [Nonempty S] {f : κ → ι} (hf : Function.Injective f) (v : κ → S) :
    eventProb (fun g : ι → S => g ∘ f = v) =
      1 / ((Fintype.card S : ℝ) ^ Fintype.card κ) := by
  classical
  have hsum : (∑ w : κ → S, eventProb (fun g : ι → S => g ∘ f = w)) = 1 :=
    sum_eventProb_eq_one_of_unique (fun g : ι → S => g ∘ f)
  rw [Finset.sum_congr rfl
      (fun w _ => eventProb_precomp_swap hf w v), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  rw [eq_one_div_of_mul_eq_one_right hsum, Fintype.card_fun]
  push_cast
  ring

/-- Single-coordinate case of the uniform-restriction identity: a uniformly
random table takes any prescribed value at one coordinate with probability
`1/|S|`. -/
theorem eventProb_eval_eq {ι S : Type*} [DecidableEq ι] [Fintype ι] [Fintype S]
    [Nonempty S] (i : ι) (s : S) :
    eventProb (fun g : ι → S => g i = s) = 1 / (Fintype.card S : ℝ) := by
  classical
  have hinj : Function.Injective (fun _ : Fin 1 => i) :=
    Function.injective_of_subsingleton _
  have heq : eventProb (fun g : ι → S => g i = s)
      = eventProb (fun g : ι → S => g ∘ (fun _ : Fin 1 => i) = fun _ => s) := by
    refine eventProb_equiv (Equiv.refl _) _ _ (fun g => ?_)
    simp only [Equiv.refl_apply]
    constructor
    · intro h
      funext k
      exact h
    · intro h
      exact congrFun h 0
  rw [heq, eventProb_precomp_eq_of_injective hinj]
  simp

/-! ## 1. Random-proof averaging for query PCPs

If every random string has at least one accepting local view and the queried
positions are distinct, then a uniformly random proof table is accepted with
probability at least `|Σ|^{-q}` for every random string; averaging, some fixed
proof table does at least as well.
-/

section QueryVerifier

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ} [Fintype Rand]

/-- For a fixed random string with an accepting local view and distinct query
positions, a uniformly random proof table is accepted with probability at least
`|Σ|^{-q} = (2^answerBits)^{-queryCount}`. -/
theorem queryVerifier_eventProb_accepts_ge
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (φ : Stmt) (R : Rand)
    (hacc : ∃ v : Fin queryCount → Fin (2 ^ answerBits), V.acceptLocal φ R v)
    (hinj : Function.Injective (V.query φ R)) :
    1 / ((2 : ℝ) ^ answerBits) ^ queryCount ≤
      eventProb (fun π : QueryProof proofSize answerBits => V.accepts φ π R) := by
  classical
  have : Nonempty (Fin (2 ^ answerBits)) := ⟨⟨0, Nat.pow_pos (by norm_num)⟩⟩
  obtain ⟨v, hv⟩ := hacc
  have hmono : ∀ π : QueryProof proofSize answerBits,
      (π ∘ V.query φ R = v) → V.accepts φ π R := by
    intro π hπ
    have hview : V.localView φ π R = v := funext fun i => congrFun hπ i
    unfold QueryPCPVerifier.accepts
    rw [hview]
    exact hv
  calc 1 / ((2 : ℝ) ^ answerBits) ^ queryCount
      = 1 / ((Fintype.card (Fin (2 ^ answerBits)) : ℝ)) ^ (Fintype.card (Fin queryCount)) := by
        rw [Fintype.card_fin, Fintype.card_fin]
        push_cast
        ring
    _ = eventProb (fun π : QueryProof proofSize answerBits => π ∘ V.query φ R = v) :=
        (eventProb_precomp_eq_of_injective hinj v).symm
    _ ≤ eventProb (fun π : QueryProof proofSize answerBits => V.accepts φ π R) :=
        eventProb_mono hmono

/-- **Random-proof averaging** (column §2: "a random assignment satisfies the
verifier with probability 1/|Σ|^q").  If every random string has some accepting
local view and the query positions are pairwise distinct, then some proof table
is accepted with probability at least `|Σ|^{-q}`. -/
theorem queryVerifier_exists_proof_acceptanceProb_ge
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    [Nonempty Rand] (φ : Stmt)
    (hacc : ∀ R : Rand, ∃ v : Fin queryCount → Fin (2 ^ answerBits), V.acceptLocal φ R v)
    (hinj : ∀ R : Rand, Function.Injective (V.query φ R)) :
    ∃ π : QueryProof proofSize answerBits,
      (Fintype.card (Fin (2 ^ answerBits)) : ℝ) ^ (-(queryCount : ℤ)) ≤
        V.acceptanceProb φ π := by
  classical
  have : Nonempty (Fin (2 ^ answerBits)) := ⟨⟨0, Nat.pow_pos (by norm_num)⟩⟩
  have hprodR : eventProb (fun p : QueryProof proofSize answerBits × Rand =>
        V.accepts φ p.1 p.2)
      = Probability.avg (fun π : QueryProof proofSize answerBits => V.acceptanceProb φ π) :=
    eventProb_prod_eq_avg_right _
  have hprodL : eventProb (fun p : QueryProof proofSize answerBits × Rand =>
        V.accepts φ p.1 p.2)
      = Probability.avg (fun R : Rand =>
          eventProb (fun π : QueryProof proofSize answerBits => V.accepts φ π R)) :=
    eventProb_prod_eq_avg_left _
  have hlow : 1 / ((2 : ℝ) ^ answerBits) ^ queryCount
      ≤ Probability.avg (fun π : QueryProof proofSize answerBits => V.acceptanceProb φ π) := by
    rw [← hprodR, hprodL]
    exact le_avg_of_forall_le fun R =>
      queryVerifier_eventProb_accepts_ge V φ R (hacc R) (hinj R)
  obtain ⟨π, hπ⟩ :=
    exists_avg_le (fun π : QueryProof proofSize answerBits => V.acceptanceProb φ π)
  refine ⟨π, ?_⟩
  calc (Fintype.card (Fin (2 ^ answerBits)) : ℝ) ^ (-(queryCount : ℤ))
      = 1 / ((2 : ℝ) ^ answerBits) ^ queryCount := by
        rw [zpow_neg_natCast_eq_one_div, Fintype.card_fin]
        push_cast
        ring
    _ ≤ Probability.avg (fun π : QueryProof proofSize answerBits => V.acceptanceProb φ π) := hlow
    _ ≤ V.acceptanceProb φ π := hπ

/-! ## 2. Soundness forces a large alphabet -/

/-- Soundness `ε` on a statement with no valid proof forces `|Σ|^{-q} ≤ ε`
(under the random-assignment hypotheses of part 1). -/
theorem queryVerifier_error_ge_alphabet_zpow
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    [Nonempty Rand] {ε : ℝ} (hs : V.Soundness ε) {φ : Stmt}
    (hno : ¬ V.HasValidProof φ)
    (hacc : ∀ R : Rand, ∃ v : Fin queryCount → Fin (2 ^ answerBits), V.acceptLocal φ R v)
    (hinj : ∀ R : Rand, Function.Injective (V.query φ R)) :
    (Fintype.card (Fin (2 ^ answerBits)) : ℝ) ^ (-(queryCount : ℤ)) ≤ ε := by
  obtain ⟨π, hπ⟩ := queryVerifier_exists_proof_acceptanceProb_ge V φ hacc hinj
  exact hπ.trans (hs φ hno π)

/-- Multiplied-out form of the alphabet bound: `1 ≤ ε·|Σ|^q`, i.e.
`1/ε ≤ |Σ|^q` — the alphabet size must be at least polynomially large in
`1/ε`. -/
theorem queryVerifier_one_le_error_mul_alphabet_pow
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    [Nonempty Rand] {ε : ℝ} (hs : V.Soundness ε) {φ : Stmt}
    (hno : ¬ V.HasValidProof φ)
    (hacc : ∀ R : Rand, ∃ v : Fin queryCount → Fin (2 ^ answerBits), V.acceptLocal φ R v)
    (hinj : ∀ R : Rand, Function.Injective (V.query φ R)) :
    1 ≤ ε * ((2 : ℝ) ^ answerBits) ^ queryCount := by
  have h := queryVerifier_error_ge_alphabet_zpow V hs hno hacc hinj
  rw [zpow_neg_natCast_eq_one_div, Fintype.card_fin] at h
  push_cast at h
  refine one_le_mul_of_one_div_le (by positivity) h

/-- The alphabet bound with a natural-number power: `1 ≤ 2^{answerBits·queryCount}·ε`. -/
theorem queryVerifier_one_le_two_pow_mul_error
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    [Nonempty Rand] {ε : ℝ} (hs : V.Soundness ε) {φ : Stmt}
    (hno : ¬ V.HasValidProof φ)
    (hacc : ∀ R : Rand, ∃ v : Fin queryCount → Fin (2 ^ answerBits), V.acceptLocal φ R v)
    (hinj : ∀ R : Rand, Function.Injective (V.query φ R)) :
    (1 : ℝ) ≤ ((2 : ℕ) ^ (answerBits * queryCount) : ℕ) * ε := by
  have h := queryVerifier_one_le_error_mul_alphabet_pow V hs hno hacc hinj
  have hcast : (((2 : ℕ) ^ (answerBits * queryCount) : ℕ) : ℝ)
      = ((2 : ℝ) ^ answerBits) ^ queryCount := by
    push_cast
    rw [pow_mul]
  rw [hcast, mul_comm]
  exact h

end QueryVerifier

/-! ## 3. Random-labeling bound for Label-Cover -/

namespace BundledProjectionGame

variable (G : BundledProjectionGame)

/-- The fraction of edges on which the left labeling `A` chooses a label whose
projection is defined. -/
def definedFrac (A : Fin G.nX → Fin G.sX) : ℝ :=
  (((Finset.univ : Finset (Fin G.nE)).filter
      (fun e => (G.game.project e (A (G.game.left e))).isSome = true)).card : ℝ) /
    (Fintype.card (Fin G.nE) : ℝ)

/-- If `A` makes the projection defined on every edge, its defined fraction is one. -/
theorem definedFrac_eq_one (A : Fin G.nX → Fin G.sX)
    (hA : ∀ e : Fin G.nE, (G.game.project e (A (G.game.left e))).isSome = true) :
    G.definedFrac A = 1 := by
  unfold definedFrac
  rw [Finset.filter_true_of_mem fun e _ => hA e, Finset.card_univ,
    div_self G.card_edge_pos.ne']

/-- The satisfied fraction is the probability, over a uniformly random edge, of
satisfying that edge. -/
theorem satFrac_eq_eventProb (L : G.Labeling) :
    G.satFrac L = eventProb (fun e : Fin G.nE => G.game.SatisfiesEdge L e) := by
  classical
  rw [eventProb_eq_card_filter_div]
  rfl

/-- Per-edge lower bound for a uniformly random right labeling: an edge whose
projection is defined under `A` is satisfied with probability exactly `1/sY`
(and every edge with probability at least `0/sY`). -/
theorem indicator_div_le_eventProb_satisfiesEdge (hsY : 0 < G.sY)
    (A : Fin G.nX → Fin G.sX) (e : Fin G.nE) :
    (if (G.game.project e (A (G.game.left e))).isSome = true then (1 : ℝ) else 0) /
        (G.sY : ℝ)
      ≤ eventProb (fun B : Fin G.nY → Fin G.sY =>
          G.game.SatisfiesEdge (A, B) e) := by
  classical
  have : Nonempty (Fin G.sY) := Fin.pos_iff_nonempty.mp hsY
  by_cases hdef : (G.game.project e (A (G.game.left e))).isSome = true
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    have heq : eventProb (fun B : Fin G.nY → Fin G.sY => G.game.SatisfiesEdge (A, B) e)
        = eventProb (fun B : Fin G.nY → Fin G.sY => B (G.game.right e) = b) := by
      refine eventProb_equiv (Equiv.refl _) _ _ (fun B => ?_)
      simp only [Equiv.refl_apply]
      unfold ProjectionLabelCoverMultigraph.SatisfiesEdge
      rw [hb]
      exact ⟨fun h => (Option.some_inj.mp h).symm, fun h => congrArg some h.symm⟩
    rw [heq, eventProb_eval_eq]
    simp [hdef]
  · rw [ite_eq_right hdef, zero_div]
    exact eventProb_nonneg _

/-- Averaging the per-edge defined-indicator over a uniformly random edge
recovers `definedFrac A / sY`. -/
theorem avg_defined_indicator_div (A : Fin G.nX → Fin G.sX) :
    Probability.avg (fun e : Fin G.nE =>
        (if (G.game.project e (A (G.game.left e))).isSome = true then (1 : ℝ) else 0) /
          (G.sY : ℝ))
      = G.definedFrac A / (G.sY : ℝ) := by
  classical
  have h := Probability.avg_dite_indicator (α := Fin G.nE)
    (fun e => (G.game.project e (A (G.game.left e))).isSome = true)
  calc Probability.avg (fun e : Fin G.nE =>
        (if (G.game.project e (A (G.game.left e))).isSome = true then (1 : ℝ) else 0) /
          (G.sY : ℝ))
      = Probability.avg (fun e : Fin G.nE => (1 / (G.sY : ℝ)) *
          (if (G.game.project e (A (G.game.left e))).isSome = true then (1 : ℝ) else 0)) :=
        Probability.avg_eq_of_const fun e => by ring
    _ = (1 / (G.sY : ℝ)) * Probability.avg (fun e : Fin G.nE =>
          if (G.game.project e (A (G.game.left e))).isSome = true then (1 : ℝ) else 0) :=
        avg_const_mul _ _
    _ = G.definedFrac A / (G.sY : ℝ) := by
        rw [h]
        unfold definedFrac
        ring

/-- **Random right labeling** (column §2, adapted to Label-Cover): for every
left labeling `A` there is a right labeling `B` satisfying at least a
`definedFrac A / sY` fraction of the edges — a uniformly random `B` does so in
expectation, since each defined edge is satisfied with probability `1/sY`. -/
theorem exists_labeling_satFrac_ge (hsY : 0 < G.sY) (A : Fin G.nX → Fin G.sX) :
    ∃ B : Fin G.nY → Fin G.sY,
      G.definedFrac A / (G.sY : ℝ) ≤ G.satFrac (A, B) := by
  classical
  have : Nonempty (Fin G.sY) := Fin.pos_iff_nonempty.mp hsY
  have hprodR : eventProb (fun p : (Fin G.nY → Fin G.sY) × Fin G.nE =>
        G.game.SatisfiesEdge (A, p.1) p.2)
      = Probability.avg (fun B : Fin G.nY → Fin G.sY => G.satFrac (A, B)) := by
    rw [eventProb_prod_eq_avg_right]
    exact Probability.avg_eq_of_const fun B => (G.satFrac_eq_eventProb (A, B)).symm
  have hprodL : eventProb (fun p : (Fin G.nY → Fin G.sY) × Fin G.nE =>
        G.game.SatisfiesEdge (A, p.1) p.2)
      = Probability.avg (fun e : Fin G.nE =>
          eventProb (fun B : Fin G.nY → Fin G.sY => G.game.SatisfiesEdge (A, B) e)) :=
    eventProb_prod_eq_avg_left _
  have hlow : G.definedFrac A / (G.sY : ℝ)
      ≤ Probability.avg (fun B : Fin G.nY → Fin G.sY => G.satFrac (A, B)) := by
    rw [← hprodR, hprodL, ← G.avg_defined_indicator_div A]
    exact avg_le_avg fun e => G.indicator_div_le_eventProb_satisfiesEdge hsY A e
  obtain ⟨B, hB⟩ := exists_avg_le (fun B : Fin G.nY → Fin G.sY => G.satFrac (A, B))
  exact ⟨B, hlow.trans hB⟩

/-- A NO instance bounds the defined fraction of every left labeling:
`definedFrac A / sY ≤ ε`. -/
theorem definedFrac_div_sY_le_of_no (hsY : 0 < G.sY) {ε : ℝ} (hno : G.No ε)
    (A : Fin G.nX → Fin G.sX) :
    G.definedFrac A / (G.sY : ℝ) ≤ ε := by
  obtain ⟨B, hB⟩ := G.exists_labeling_satFrac_ge hsY A
  exact hB.trans (hno (A, B))

/-- If some left labeling makes every projection defined, a NO instance forces
`1/sY ≤ ε`: the random-assignment floor for projection games. -/
theorem one_div_sY_le_of_no (hsY : 0 < G.sY) {ε : ℝ} (hno : G.No ε)
    (A : Fin G.nX → Fin G.sX)
    (hA : ∀ e : Fin G.nE, (G.game.project e (A (G.game.left e))).isSome = true) :
    1 / (G.sY : ℝ) ≤ ε := by
  have h := G.definedFrac_div_sY_le_of_no hsY hno A
  rw [G.definedFrac_eq_one A hA] at h
  exact h

/-- Column §2: "the alphabet size must be at least polynomially large in 1/ε".
Under the hypotheses of `one_div_sY_le_of_no` with `ε > 0`, the right alphabet
has size at least `1/ε`. -/
theorem one_div_error_le_sY (hsY : 0 < G.sY) {ε : ℝ} (hε : 0 < ε) (hno : G.No ε)
    (A : Fin G.nX → Fin G.sX)
    (hA : ∀ e : Fin G.nE, (G.game.project e (A (G.game.left e))).isSome = true) :
    1 / ε ≤ (G.sY : ℝ) := by
  have h := G.one_div_sY_le_of_no hsY hno A hA
  exact one_div_le_of_one_div_le (by exact_mod_cast hsY) hε h

end BundledProjectionGame

/-! ## 4. The ε₀ floor: error is at least `2^{-r}` -/

section RandomnessFloor

variable {Stmt Proof Rand : Type*} [Fintype Rand]

/-- **The randomness floor** (column §2: "The lowest the error probability ε can
be is exponentially small in the randomness r").  If a verifier with soundness
`ε` accepts some proof of a no-instance on even one random string, then
`1/|Rand| ≤ ε`. -/
theorem pcpVerifier_one_div_card_rand_le_error
    (V : PCPVerifier Stmt Proof Rand) {ε : ℝ} (hs : V.Soundness ε) {φ : Stmt}
    (hno : ¬ V.HasValidProof φ) {π : Proof} {R₀ : Rand}
    (hacc : V.accepts φ π R₀) :
    1 / (Fintype.card Rand : ℝ) ≤ ε := by
  have h1 : 1 / (Fintype.card Rand : ℝ) ≤ V.acceptanceProb φ π :=
    one_div_card_le_eventProb R₀ hacc
  exact h1.trans (hs φ hno π)

/-- `2^r` form of the randomness floor: with `r` random bits
(`|Rand| ≤ 2^r`), the error probability is at least `2^{-r}`. -/
theorem pcpVerifier_error_floor_two_pow
    (V : PCPVerifier Stmt Proof Rand) {ε : ℝ} (hs : V.Soundness ε) {φ : Stmt}
    (hno : ¬ V.HasValidProof φ) {π : Proof} {R₀ : Rand}
    (hacc : V.accepts φ π R₀) {r : ℕ} (hr : Fintype.card Rand ≤ 2 ^ r) :
    1 / (2 : ℝ) ^ r ≤ ε := by
  have : Nonempty Rand := ⟨R₀⟩
  refine le_trans ?_ (pcpVerifier_one_div_card_rand_le_error V hs hno hacc)
  apply one_div_le_one_div_of_le
  · exact_mod_cast Fintype.card_pos
  · exact_mod_cast hr

/-- The randomness floor for a `QueryPCPVerifier`: if it accepts some proof of a statement
without a valid proof on one random string, then `1/|Rand| ≤ ε`. -/
theorem queryVerifier_one_div_card_rand_le_error
    {proofSize answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    {ε : ℝ} (hs : V.Soundness ε) {φ : Stmt} (hno : ¬ V.HasValidProof φ)
    {π : QueryProof proofSize answerBits} {R₀ : Rand}
    (hacc : V.accepts φ π R₀) :
    1 / (Fintype.card Rand : ℝ) ≤ ε := by
  have h1 : 1 / (Fintype.card Rand : ℝ) ≤ V.acceptanceProb φ π :=
    one_div_card_le_eventProb R₀ hacc
  exact h1.trans (hs φ hno π)

end RandomnessFloor

end

end PCP.SlidingScale
