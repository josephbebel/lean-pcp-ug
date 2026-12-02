import Probability.FDist.Uniform
import Probability.FDist.TotalVariation.Basic
import Games.MoshkovitzSSE.CoordinateCount

/-!
# The take-it-or-leave-it construction, and what its completeness argument gives

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn.

The *construction* (Section 3.1 of the paper) is an independent definition and its uniqueness is
immediate.  This file gives the construction, and gives the completeness bound in the exact form
the random-cutoff argument yields.  It does not prove the paper's
`Pr[1_A(X) ≠ 1_A(Y)] = O(γδ)` (Lemma 3.1): the module `Games.MoshkovitzSSE.CutoffObstruction`
records the two places where the published derivation of that bound breaks (entry E14 of the
component's `ERRATA.md`).  That bound is in fact disproved for the `disagreement` and
`takenMeasure` defined below: `Games.MoshkovitzSSE.GameCubeBridge` identifies the label marginal
of `pairLaw` with a noisy hypercube, and `manuscript_strategy_completeness_false` (in
`Games.MoshkovitzSSE.BallVolume`) concludes.

## The construction

Fix a Boolean unique game `G` on a vertex set `V`: an edge law `μ_E` on `V × V` together with,
for each edge, a permutation of `{0,1}`.  Over `{0,1}` a permutation is the identity or the flip,
so it is recorded by a single bit `twist e`, and `π_e σ = twist e ⊕ σ`.

The take-it-or-leave-it verifier draws `l` independent coordinates.  Each coordinate carries an
edge `e = (u, v)`, a suggested label `σ` for `u`, and a noise bit.  The first prover receives the
suggestion `(u, σ)`, the second receives `(v, σ')` with `σ' = π_e σ` perturbed by the noise.  Each
prover takes or leaves its whole `l`-tuple, and they win iff they decide alike.

**Noise model.**  The paper resamples `σ'` uniformly with probability `δ`.  That is the same
joint law as *flipping* `π_e σ` with probability `δ/2`, which is what `noise` records here.  Read
`ε = δ/2` throughout.

## What is proved here

* `takeItOrLeaveIt_unique`: the game is a unique game (its constraint is the identity).
* `leftDiffers_iff_rightDiffers_of_not_coordBad`: a coordinate whose base edge accepts the fixed
  labeling and whose noise did not fire contributes equally to the two provers' Hamming
  distances.
* `dist_le_badCount`: hence the two Hamming distances differ by at most the number of bad
  coordinates.
* `expected_badCount_le`: the expected number of bad coordinates is at most `l · (ε + (1 − val))`.
* `exists_cutoff_ball_disagreement_le`: the derandomized random-cutoff bound; some cutoff `t`
  in the window has relative disagreement at most `l·(ε + (1 − val))` divided by the window sum
  of take probabilities.
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

/-! ## Auxiliary probability lemmas -/

variable {α β : Type*} [Fintype α] [Fintype β]

/-- An event depending only on the second coordinate of a product law. -/
theorem prob_prod_snd (μ : FDist α) (ν : FDist β) (E : β → Prop) [DecidablePred E] :
    (μ.prod ν).prob (fun c => E c.2) = ν.prob E := by
  classical
  have hmass : ∑ a : α, (μ.p a : ℝ) = 1 := by
    have := μ.mass_one
    exact_mod_cast congrArg (fun t : NNReal => (t : ℝ)) this
  rw [FDist.prob_prod_fiberwise_fst]
  calc ∑ a : α, (μ.p a : ℝ) * (ν.prob fun b => E (a, b).2)
      = ∑ a : α, (μ.p a : ℝ) * ν.prob E := by
        refine Finset.sum_congr rfl ?_
        intro a _
        congr 1
    _ = 1 * ν.prob E := by rw [← Finset.sum_mul, hmass]
    _ = ν.prob E := one_mul _

/-- An event depending only on the first coordinate of a product law. -/
theorem prob_prod_fst (μ : FDist α) (ν : FDist β) (E : α → Prop) [DecidablePred E] :
    (μ.prod ν).prob (fun c => E c.1) = μ.prob E := by
  classical
  have hmass : ∑ b : β, (ν.p b : ℝ) = 1 := by
    have := ν.mass_one
    exact_mod_cast congrArg (fun t : NNReal => (t : ℝ)) this
  rw [FDist.prob_prod_fiberwise_snd]
  calc ∑ b : β, (ν.p b : ℝ) * (μ.prob fun a => E (a, b).1)
      = ∑ b : β, (ν.p b : ℝ) * μ.prob E := by
        refine Finset.sum_congr rfl ?_
        intro b _
        congr 1
    _ = 1 * μ.prob E := by rw [← Finset.sum_mul, hmass]
    _ = μ.prob E := one_mul _

/-- Complementary events. -/
theorem prob_not (μ : FDist α) (E : α → Prop) [DecidablePred E] :
    μ.prob (fun a => ¬ E a) = 1 - μ.prob E := by
  classical
  have hsum : μ.prob (fun a => ¬ E a) + μ.prob E = 1 := by
    rw [prob_eq_sum, prob_eq_sum, ← Finset.sum_add_distrib]
    have hstep : ∀ a : α,
        ((if ¬ E a then (μ.p a : ℝ) else 0) + (if E a then (μ.p a : ℝ) else 0))
          = (μ.p a : ℝ) := by
      intro a
      by_cases h : E a <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ => hstep a)]
    have := μ.mass_one
    exact_mod_cast congrArg (fun t : NNReal => (t : ℝ)) this
  linarith

/-- Two-event union bound. -/
theorem prob_or_le (μ : FDist α) (E F : α → Prop) [DecidablePred E] [DecidablePred F] :
    μ.prob (fun a => E a ∨ F a) ≤ μ.prob E + μ.prob F := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro a _
  by_cases hE : E a <;> by_cases hF : F a <;> simp [hE, hF]

/-- The Bernoulli law on `Bool` with success probability `ε`. -/
def bern (ε : NNReal) (hε : ε ≤ 1) : FDist Bool where
  p := fun b => if b then ε else 1 - ε
  mass_one := by
    rw [Fintype.sum_bool]
    simpa using add_tsub_cancel_of_le hε

@[simp]
theorem bern_prob_true (ε : NNReal) (hε : ε ≤ 1) :
    (bern ε hε).prob (fun b => b = true) = (ε : ℝ) := by
  classical
  rw [prob_eq_sum, Fintype.sum_bool]
  simp [bern]

/-! ## Boolean unique games -/

/-- A **Boolean unique game**: an edge law together with, for each edge, the permutation of
`{0,1}` it imposes — recorded by a single bit, since a permutation of `{0,1}` is the identity or
the flip. -/
structure BoolUniqueGame (V : Type*) [Fintype V] where
  /-- The law of the verifier's edge. -/
  edges : FDist (V × V)
  /-- `twist e = true` means the edge constraint is the flip, `false` means the identity. -/
  twist : V × V → Bool

namespace BoolUniqueGame

variable {V : Type*} [Fintype V]

/-- The constraint permutation of an edge. -/
def pi (G : BoolUniqueGame V) (e : V × V) (σ : Bool) : Bool := xor (G.twist e) σ

theorem pi_injective (G : BoolUniqueGame V) (e : V × V) : Function.Injective (G.pi e) := by
  intro σ τ h
  unfold pi at h
  revert h
  cases G.twist e <;> cases σ <;> cases τ <;> simp

/-- An edge is satisfied by the labeling `L`. -/
def accepts (G : BoolUniqueGame V) (L : V → Bool) (e : V × V) : Prop :=
  G.pi e (L e.1) = L e.2

instance (G : BoolUniqueGame V) (L : V → Bool) : DecidablePred (G.accepts L) := by
  intro e; unfold accepts; infer_instance

/-- The value of the labeling `L`: the probability that a random edge is satisfied. -/
def valueOf (G : BoolUniqueGame V) (L : V → Bool) : ℝ :=
  G.edges.prob (G.accepts L)

theorem valueOf_le_one (G : BoolUniqueGame V) (L : V → Bool) : G.valueOf L ≤ 1 :=
  G.edges.prob_le_one _

theorem valueOf_nonneg (G : BoolUniqueGame V) (L : V → Bool) : 0 ≤ G.valueOf L :=
  G.edges.prob_nonneg _

end BoolUniqueGame

/-! ## One coordinate of the verifier's randomness -/

variable {V : Type*} [Fintype V]

/-- One coordinate of the take-it-or-leave-it verifier's randomness: an edge, a suggested label
for its left endpoint, and a noise bit. -/
abbrev Coord (V : Type*) := (V × V) × Bool × Bool

/-- The edge of a coordinate. -/
def cEdge (c : Coord V) : V × V := c.1

/-- The suggested label of a coordinate (sent to the left endpoint). -/
def cSug (c : Coord V) : Bool := c.2.1

/-- The noise bit of a coordinate: `true` means the transported label was flipped. -/
def cNoise (c : Coord V) : Bool := c.2.2

/-- The law of one coordinate: a random edge, a uniform suggested label, and an independent
noise bit that fires with probability `ε`. -/
def coordDist (G : BoolUniqueGame V) (ε : NNReal) (hε : ε ≤ 1) : FDist (Coord V) :=
  G.edges.prod ((FDist.uniform Bool).prod (bern ε hε))

/-- The suggestion the first prover receives in this coordinate. -/
def leftSug (c : Coord V) : V × Bool := ((cEdge c).1, cSug c)

/-- The label the second prover receives in this coordinate. -/
def rightLabel (G : BoolUniqueGame V) (c : Coord V) : Bool :=
  xor (cNoise c) (G.pi (cEdge c) (cSug c))

/-- The suggestion the second prover receives in this coordinate. -/
def rightSug (G : BoolUniqueGame V) (c : Coord V) : V × Bool :=
  ((cEdge c).2, rightLabel G c)

/-! ## The take-it-or-leave-it game -/

/-- The law of the pair of `l`-tuples of suggestions received by the two provers. -/
def pairLaw (G : BoolUniqueGame V) (ε : NNReal) (hε : ε ≤ 1) (l : ℕ) :
    FDist ((Fin l → V × Bool) × (Fin l → V × Bool)) :=
  (FDist.iid (coordDist G ε hε) l).map
    fun ω => (fun i => leftSug (ω i), fun i => rightSug G (ω i))

/-- The provers win iff they make the same take-or-leave decision. -/
def tlAccept (_x _y : Fin l → V × Bool) (a b : Bool) : Prop := a = b

omit [Fintype V] in
/-- **The take-it-or-leave-it game is a unique game.**  For every question pair and every answer
of one prover there is exactly one accepting answer of the other; here the constraint is the
identity permutation of `{0,1}`. -/
theorem takeItOrLeaveIt_unique {l : ℕ} (x y : Fin l → V × Bool) (a : Bool) :
    ∃! b : Bool, tlAccept x y a b := by
  refine ⟨a, rfl, ?_⟩
  intro b hb
  exact hb.symm

/-! ## The threshold ("Hamming ball") strategy -/

/-- The Hamming distance from an `l`-tuple of suggestions to the fixed labeling `L`. -/
def sugDist {l : ℕ} (L : V → Bool) (s : Fin l → V × Bool) : ℕ :=
  count fun i => (s i).2 ≠ L (s i).1

/-- The **taken set** of the threshold strategy with cutoff `t`: take exactly those suggestions
within Hamming distance `t` of the fixed labeling. -/
def ballTaken {l : ℕ} (L : V → Bool) (t : ℕ) (s : Fin l → V × Bool) : Prop :=
  sugDist L s ≤ t

instance {l : ℕ} (L : V → Bool) (t : ℕ) : DecidablePred (ballTaken (l := l) L t) := by
  intro s
  unfold ballTaken
  infer_instance

/-- The measure of the taken set (the fraction `γ` of taken suggestions). -/
def takenMeasure (G : BoolUniqueGame V) (ε : NNReal) (hε : ε ≤ 1) {l : ℕ}
    (A : (Fin l → V × Bool) → Prop) [DecidablePred A] : ℝ :=
  (pairLaw G ε hε l).prob fun z => A z.1

/-- The disagreement probability `Pr[1_A(X) ≠ 1_A(Y)]` — the completeness error. -/
def disagreement (G : BoolUniqueGame V) (ε : NNReal) (hε : ε ≤ 1) {l : ℕ}
    (A : (Fin l → V × Bool) → Prop) [DecidablePred A] : ℝ :=
  (pairLaw G ε hε l).prob fun z => ¬ (A z.1 ↔ A z.2)

/-! ## The per-coordinate analysis -/

variable (G : BoolUniqueGame V) (L : V → Bool)

/-- This coordinate's suggestion to the first prover disagrees with the fixed labeling. -/
def leftDiffers (c : Coord V) : Prop := cSug c ≠ L (cEdge c).1

/-- This coordinate's suggestion to the second prover disagrees with the fixed labeling. -/
def rightDiffers (c : Coord V) : Prop := rightLabel G c ≠ L (cEdge c).2

/-- A coordinate is **bad** when its noise fired or its base edge rejects the fixed labeling.
These are the paper's "two sources for difference between `Diff₁` and `Diff₂`". -/
def coordBad (c : Coord V) : Prop := cNoise c = true ∨ ¬ G.accepts L (cEdge c)

instance : DecidablePred (leftDiffers L (V := V)) := by
  intro c; unfold leftDiffers; infer_instance

instance : DecidablePred (rightDiffers G L) := by
  intro c; unfold rightDiffers; infer_instance

instance : DecidablePred (coordBad G L) := by
  intro c; unfold coordBad; infer_instance

/-- Across an accepting edge, "differs from the fixed labeling" is preserved: `xor τ ·` is a
bijection of `{0,1}`. -/
theorem bool_diff_transport (τ σ u v n : Bool) (hn : n = false) (hacc : xor τ u = v) :
    (σ ≠ u) ↔ (xor n (xor τ σ) ≠ v) := by
  subst hn
  subst hacc
  cases τ <;> cases σ <;> cases u <;> simp

/-- **The deterministic heart of the completeness argument.**  A coordinate that is not bad
contributes equally to the two provers' Hamming distances: the base edge accepts, so the
constraint carries the fixed labeling across, and the constraint is a bijection of `{0,1}`, so it
preserves "differs from the fixed labeling". -/
theorem leftDiffers_iff_rightDiffers_of_not_coordBad (c : Coord V)
    (h : ¬ coordBad G L c) :
    leftDiffers L c ↔ rightDiffers G L c := by
  unfold coordBad at h
  push Not at h
  obtain ⟨hnoise, hacc⟩ := h
  simp only [Bool.not_eq_true] at hnoise
  unfold BoolUniqueGame.accepts BoolUniqueGame.pi at hacc
  unfold leftDiffers rightDiffers rightLabel BoolUniqueGame.pi
  exact bool_diff_transport _ _ _ _ _ hnoise hacc

/-! ## The two Hamming distances -/

/-- The first prover's Hamming distance, read off the verifier's randomness. -/
def leftDist {l : ℕ} (ω : Fin l → Coord V) : ℕ := count fun i => leftDiffers L (ω i)

/-- The second prover's Hamming distance, read off the verifier's randomness. -/
def rightDist {l : ℕ} (ω : Fin l → Coord V) : ℕ := count fun i => rightDiffers G L (ω i)

/-- The number of bad coordinates. -/
def badCount {l : ℕ} (ω : Fin l → Coord V) : ℕ := count fun i => coordBad G L (ω i)

omit [Fintype V] in
theorem sugDist_leftSug {l : ℕ} (ω : Fin l → Coord V) :
    sugDist L (fun i => leftSug (ω i)) = leftDist L ω := rfl

theorem sugDist_rightSug {l : ℕ} (ω : Fin l → Coord V) :
    sugDist L (fun i => rightSug G (ω i)) = rightDist G L ω := rfl

/-- **The distance discrepancy is bounded by the number of bad coordinates.**  This is the
paper's "there are two sources for difference between `Diff₁` and `Diff₂`", made exact. -/
theorem dist_le_badCount {l : ℕ} (ω : Fin l → Coord V) :
    Nat.dist (leftDist L ω) (rightDist G L ω) ≤ badCount G L ω := by
  classical
  refine le_trans (dist_count_le_count_ne _ _) ?_
  refine count_mono _ _ ?_
  intro i hi
  by_contra hbad
  exact hi (leftDiffers_iff_rightDiffers_of_not_coordBad G L (ω i) hbad)

/-! ## The expected number of bad coordinates -/

variable (ε : NNReal) (hε : ε ≤ 1)

theorem prob_coordNoise :
    (coordDist G ε hε).prob (fun c => cNoise c = true) = (ε : ℝ) := by
  classical
  unfold coordDist cNoise
  rw [prob_prod_snd G.edges _ (fun z : Bool × Bool => z.2 = true)]
  rw [prob_prod_snd (FDist.uniform Bool) (bern ε hε) (fun b => b = true)]
  exact bern_prob_true ε hε

theorem prob_coordReject :
    (coordDist G ε hε).prob (fun c => ¬ G.accepts L (cEdge c)) = 1 - G.valueOf L := by
  classical
  unfold coordDist cEdge
  rw [prob_prod_fst G.edges _ (fun e => ¬ G.accepts L e)]
  rw [prob_not, BoolUniqueGame.valueOf]

/-- The probability that a coordinate is bad is at most `ε + (1 − val)`. -/
theorem prob_coordBad_le :
    (coordDist G ε hε).prob (coordBad G L) ≤ (ε : ℝ) + (1 - G.valueOf L) := by
  classical
  have hor := prob_or_le (coordDist G ε hε)
    (fun c => cNoise c = true) (fun c => ¬ G.accepts L (cEdge c))
  rw [prob_coordNoise G ε hε, prob_coordReject G L ε hε] at hor
  refine le_trans (le_of_eq ?_) hor
  rfl

/-- **The expected number of bad coordinates** is `l` times the per-coordinate bad probability;
in particular it is at most `l · (ε + (1 − val))`.  For the paper's parameters
(`ε = δ/2`, `val ≥ 1 − δ`, `l = Θ(log(1/δ)/δ)`) this is `Θ(δ·l) = Θ(log(1/δ))`. -/
theorem expected_badCount_le (l : ℕ) :
    ∑ ω : Fin l → Coord V,
        ((FDist.iid (coordDist G ε hε) l).p ω : ℝ) * (badCount G L ω : ℝ)
      ≤ (l : ℝ) * ((ε : ℝ) + (1 - G.valueOf L)) := by
  classical
  have hexp := expected_count_iid (coordDist G ε hε) l (coordBad G L)
  refine le_trans (le_of_eq hexp) ?_
  exact mul_le_mul_of_nonneg_left (prob_coordBad_le G L ε hε) (by positivity)

/-- The expected distance discrepancy is at most the expected number of bad coordinates. -/
theorem expected_dist_le (l : ℕ) :
    ∑ ω : Fin l → Coord V,
        ((FDist.iid (coordDist G ε hε) l).p ω : ℝ)
          * (Nat.dist (leftDist L ω) (rightDist G L ω) : ℝ)
      ≤ (l : ℝ) * ((ε : ℝ) + (1 - G.valueOf L)) := by
  classical
  refine le_trans (Finset.sum_le_sum ?_) (expected_badCount_le G L ε hε l)
  intro ω _
  have hcast : (Nat.dist (leftDist L ω) (rightDist G L ω) : ℝ) ≤ (badCount G L ω : ℝ) := by
    exact_mod_cast dist_le_badCount G L ω
  exact mul_le_mul_of_nonneg_left hcast (by positivity)

/-! ## The threshold strategy at the level of the game -/

theorem takenMeasure_ballTaken (l : ℕ) (t : ℕ) :
    takenMeasure G ε hε (ballTaken (l := l) L t)
      = takeProb (FDist.iid (coordDist G ε hε) l) (leftDist L) t := by
  classical
  unfold takenMeasure pairLaw takeProb
  rw [FDist.prob_map_preimage]
  rfl

theorem disagreement_ballTaken (l : ℕ) (t : ℕ) :
    disagreement G ε hε (ballTaken (l := l) L t)
      = sepProb (FDist.iid (coordDist G ε hε) l) (leftDist L) (rightDist G L) t := by
  classical
  unfold disagreement pairLaw sepProb
  rw [FDist.prob_map_preimage]
  rfl

/-- **Take-it-or-leave-it completeness, in the form the random-cutoff argument gives.**

For a window `[a, b)` of cutoffs (`a < b`) with positive total take probability, some cutoff
`t` in the window satisfies

`Pr[1_A(X) ≠ 1_A(Y)] ≤ (l·(ε + (1 − val)) / W) · Pr[X ∈ A]`,

where `A` is the Hamming ball of radius `t` around the fixed labeling and
`W = ∑_{s ∈ [a,b)} Pr[X ∈ ball(s)]` is the window sum of take probabilities.  This is an
explicit derandomization of the shared cutoff.

The numerator is `Θ(δ·l) = Θ(log(1/δ))` at the paper's parameters.  The paper asserts the
stronger conclusion `O(δ)·Pr[X ∈ A]`, which would need `W ≥ (b − a)·Pr[X ∈ ball(t)]` for the
chosen `t`, i.e. take probabilities roughly constant across the window.  They are not: see the
module `Games.MoshkovitzSSE.CutoffObstruction`. -/
theorem exists_cutoff_ball_disagreement_le (l : ℕ) {a b : ℕ} (hab : a < b)
    (hpos : 0 < ∑ s ∈ Finset.Ico a b, takenMeasure G ε hε (ballTaken (l := l) L s)) :
    ∃ t ∈ Finset.Ico a b,
      disagreement G ε hε (ballTaken (l := l) L t)
        ≤ ((l : ℝ) * ((ε : ℝ) + (1 - G.valueOf L))
            / (∑ s ∈ Finset.Ico a b, takenMeasure G ε hε (ballTaken (l := l) L s)))
          * takenMeasure G ε hε (ballTaken (l := l) L t) := by
  classical
  set μ := FDist.iid (coordDist G ε hε) l with hμ
  have hmeas : ∀ s : ℕ,
      takenMeasure G ε hε (ballTaken (l := l) L s) = takeProb μ (leftDist L) s := fun s =>
    takenMeasure_ballTaken G L ε hε l s
  have hpos' : 0 < ∑ s ∈ Finset.Ico a b, takeProb μ (leftDist L) s := by
    rw [← Finset.sum_congr rfl (fun s _ => hmeas s)]
    exact hpos
  obtain ⟨t, htmem, ht⟩ :=
    exists_threshold_sep_le μ (leftDist L) (rightDist G L) hab hpos'
  refine ⟨t, htmem, ?_⟩
  rw [disagreement_ballTaken G L ε hε l t]
  refine le_trans ht ?_
  rw [hmeas t, Finset.sum_congr rfl (fun s _ => hmeas s)]
  refine mul_le_mul_of_nonneg_right ?_ (takeProb_nonneg μ (leftDist L) t)
  gcongr
  exact expected_dist_le G L ε hε l

end

end Games.MoshkovitzSSE
