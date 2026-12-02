import UniqueGames.KMS.Outer.OneShot
import Probability.FDist.IidEvents
import Probability.FDist.Pi.Update
import Probability.FDist.TotalVariation.Basic

/-!
# Hard-coordinate dilution for repeated games

Let `H` be an event of probability `δ` on the question pair of a two-prover game `G`. If, for
every strategy of the `(n+1)`-fold repetition and every fixed question vector on the first `n`
coordinates, the last coordinate lies in `H` and is won with probability at most `c * δ`, then
every strategy of the `n`-fold repetition wins with probability at most
`1 - (1 - c) * (1 - (1 - δ) ^ n)`
(`Games.Game.parallelRepeat_winProb_le_of_last_coordinate_bound`). The hypothesis concerns only
the last coordinate, but it is required for arbitrary repeated strategies, so strategies that
correlate their answers across coordinates are covered.

The second half applies this to the one-coordinate point game `pointBaseGame` of the
Khot–Minzer–Safra (KMS) outer PCP. The hard event `pointBaseHardEvent` is that the variable
prover receives a single variable and the all-zero advice list; it has probability `β / 2 ^ q`,
and when every assignment satisfies at most an `s`-fraction of the equations, the conditional
winning probability on it is at most `1 - (1 - s) / 3`. At the block length
`outerBlockLen β q` the repeated game has value at most `1 - (1 - s) / 6`
(`pointBaseGame_parallelRepeat_value_le_outerBlockLen_gap`).
-/

noncomputable section

namespace UniqueGames.KMS

open scoped BigOperators

section
open Probability

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The real probability of an event split into its `H` and `¬H` pieces. -/
theorem _root_.Probability.FDist.prob_split_event
    (μ : FDist α) (E H : α → Prop)
    [DecidablePred E] [DecidablePred H] :
    μ.prob E =
      μ.prob (fun a => ¬ H a ∧ E a) + μ.prob (fun a => H a ∧ E a) := by
  classical
  unfold FDist.prob FDist.probNNReal
  simp only [NNReal.coe_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a ha
  by_cases hH : H a <;> by_cases hE : E a <;> simp [hH, hE]

/-- Fubini's formula for the left coordinate of a finite product distribution. -/
theorem _root_.Probability.FDist.prob_prod_left
    (μ : FDist α) (ν : FDist β) (E : α × β → Prop)
    [DecidablePred E] :
    (μ.prod ν).prob E =
      ∑ a, (μ.p a : ℝ) * ν.prob (fun b => E (a, b)) := by
  classical
  unfold FDist.prob FDist.probNNReal
  simp only [NNReal.coe_sum]
  rw [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b, ((if E (a, b) then (μ.prod ν).p (a, b) else 0 : NNReal) : ℝ)) =
        ∑ a, ∑ b, ((if E (a, b) then μ.p a * ν.p b else 0 : NNReal) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [FDist.prod_apply]
    _ = ∑ a, (μ.p a : ℝ) *
        ∑ b, ((if E (a, b) then ν.p b else 0 : NNReal) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b hb
      by_cases hE : E (a, b) <;> simp [hE]

/-- Fubini's formula for the right coordinate of a finite product distribution. -/
theorem _root_.Probability.FDist.prob_prod_right
    (μ : FDist α) (ν : FDist β) (E : α × β → Prop)
    [DecidablePred E] :
    (μ.prod ν).prob E =
      ∑ b, (ν.p b : ℝ) * μ.prob (fun a => E (a, b)) := by
  classical
  unfold FDist.prob FDist.probNNReal
  simp only [NNReal.coe_sum]
  rw [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b, ((if E (a, b) then (μ.prod ν).p (a, b) else 0 : NNReal) : ℝ)) =
        ∑ a, ∑ b, ((if E (a, b) then μ.p a * ν.p b else 0 : NNReal) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [FDist.prod_apply]
    _ = ∑ b, (ν.p b : ℝ) *
        ∑ a, ((if E (a, b) then μ.p a else 0 : NNReal) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a ha
      by_cases hE : E (a, b) <;> simp [hE, mul_comm]

theorem _root_.Probability.FDist.prob_decidable_irrel
    (μ : FDist α) (E : α → Prop) (d₁ d₂ : DecidablePred E) :
    @FDist.prob α _ μ E d₁ = @FDist.prob α _ μ E d₂ := by
  unfold FDist.prob FDist.probNNReal
  simp only [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hE : E a <;> simp [hE]

end

section
open Games Probability Games.Game

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The `n`-fold strategy obtained from an `(n+1)`-fold strategy by fixing the last question
pair to `z` and keeping the answers on the first `n` coordinates. -/
def _root_.Games.Game.restrictLastStrategy
    {n : ℕ}
    (σ : Strategy (Fin (n + 1) → X) (Fin (n + 1) → Y)
      (Fin (n + 1) → A) (Fin (n + 1) → B))
    (z : X × Y) :
    Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) :=
  (fun xs i => σ.1 (fun j => FDist.finSnoc xs z.1 j) i.castSucc,
    fun ys i => σ.2 (fun j => FDist.finSnoc ys z.2 j) i.castSucc)

/-- The one-coordinate strategy obtained by fixing the questions `r` on the first `n` coordinates
and reading the answer on the last coordinate. -/
def _root_.Games.Game.lastCoordinateStrategy
    {n : ℕ}
    (σ : Strategy (Fin (n + 1) → X) (Fin (n + 1) → Y)
      (Fin (n + 1) → A) (Fin (n + 1) → B))
    (r : Fin n → X × Y) : Strategy X Y A B :=
  (fun x => σ.1
      (fun j => FDist.finSnoc (fun i => (r i).1) x j)
      ⟨n, Nat.lt_succ_self n⟩,
    fun y => σ.2
      (fun j => FDist.finSnoc (fun i => (r i).2) y j)
      ⟨n, Nat.lt_succ_self n⟩)

/-- The question pair `z` on the last coordinate lies in the hard event `H` and is won by
`lastCoordinateStrategy σ r`. -/
def _root_.Games.Game.lastCoordinateHardWin
    (G : Game X Y A B) (H : X × Y → Prop)
    {n : ℕ}
    (σ : Strategy (Fin (n + 1) → X) (Fin (n + 1) → Y)
      (Fin (n + 1) → A) (Fin (n + 1) → B))
    (r : Fin n → X × Y) (z : X × Y) : Prop :=
  H z ∧ G.wins z.1 z.2
    ((lastCoordinateStrategy σ r).1 z.1)
    ((lastCoordinateStrategy σ r).2 z.2)

/-- A win on an appended question vector is the prefix win together with the last-coordinate win. -/
theorem _root_.Games.Game.rawRepeatWins_finSnoc_iff
    (G : Game X Y A B) {n : ℕ}
    (σ : Strategy (Fin (n + 1) → X) (Fin (n + 1) → Y)
      (Fin (n + 1) → A) (Fin (n + 1) → B))
    (qs : Fin n → X × Y) (z : X × Y) :
    G.rawRepeatWins (n + 1) σ (FDist.finSnoc qs z) ↔
    G.rawRepeatWins n (restrictLastStrategy σ z) qs ∧
        G.wins z.1 z.2
          ((lastCoordinateStrategy σ qs).1 z.1)
          ((lastCoordinateStrategy σ qs).2 z.2) := by
  have hqx : qx (FDist.finSnoc qs z) = FDist.finSnoc (qx qs) z.1 := by
    funext i
    by_cases hi : (i : ℕ) < n <;> simp [qx, FDist.finSnoc, hi]
  have hqy : qy (FDist.finSnoc qs z) = FDist.finSnoc (qy qs) z.2 := by
    funext i
    by_cases hi : (i : ℕ) < n <;> simp [qy, FDist.finSnoc, hi]
  have hqxf : FDist.finSnoc (qx qs) z.1 =
      FDist.finSnoc (fun i => (qs i).1) z.1 := by
    rfl
  have hqyf : FDist.finSnoc (qy qs) z.2 =
      FDist.finSnoc (fun i => (qs i).2) z.2 := by
    rfl
  have hlastx : FDist.finSnoc (fun i => (qs i).1) z.1 (Fin.last n) = z.1 := by
    simp [Fin.last]
  have hlasty : FDist.finSnoc (fun i => (qs i).2) z.2 (Fin.last n) = z.2 := by
    simp [Fin.last]
  have hlastx' : FDist.finSnoc (fun i => (qs i).1) z.1
      ⟨n, Nat.lt_succ_self n⟩ = z.1 :=
    FDist.finSnoc_last (fun i => (qs i).1) z.1
  have hlasty' : FDist.finSnoc (fun i => (qs i).2) z.2
      ⟨n, Nat.lt_succ_self n⟩ = z.2 :=
    FDist.finSnoc_last (fun i => (qs i).2) z.2
  rw [G.rawRepeatWins_iff, G.rawRepeatWins_iff]
  constructor
  · intro h
    constructor
    · intro i
      have hi := h i.castSucc
      simpa [rawCoordinateWins, restrictLastStrategy, hqx, hqy, qx, qy] using hi
    · have hi := h ⟨n, Nat.lt_succ_self n⟩
      simpa [rawCoordinateWins, lastCoordinateStrategy, hqx, hqy, hqxf, hqyf, qx, qy] using hi
  · intro h i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [rawCoordinateWins, lastCoordinateStrategy, hqx, hqy, hqxf, hqyf,
        hlastx, hlasty, hlastx', hlasty', Fin.last] using h.2
    · simpa [rawCoordinateWins, restrictLastStrategy, hqx, hqy, hqxf, hqyf, qx, qy] using h.1 j

section

open Classical
local instance _root_.Games.Game.propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Hard-coordinate dilution: if the last coordinate of every `(n+1)`-fold strategy, with the
other questions fixed, is in `H` and won with probability at most `c * δ`, where `δ` is the
probability of `H`, then every `n`-fold strategy wins with probability at most
`1 - (1 - c) * (1 - (1 - δ) ^ n)`. -/
theorem _root_.Games.Game.parallelRepeat_winProb_le_of_last_coordinate_bound
    (G : Game X Y A B) (H : X × Y → Prop) {δ c : ℝ}
    (hδ : G.q.prob H = δ)
    (hhard : ∀ (n : ℕ)
      (σ : Strategy (Fin (n + 1) → X) (Fin (n + 1) → Y)
        (Fin (n + 1) → A) (Fin (n + 1) → B))
      (r : Fin n → X × Y),
      G.q.prob (fun z => lastCoordinateHardWin G H σ r z) ≤ c * δ) :
    ∀ (n : ℕ)
      (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)),
      (G.parallelRepeat n).winProb σ ≤
        1 - (1 - c) * (1 - (1 - δ) ^ n) := by
  have hδ0 : 0 ≤ δ := by
    rw [← hδ]
    exact G.q.prob_nonneg H
  have hδ1 : δ ≤ 1 := by
    rw [← hδ]
    exact G.q.prob_le_one H
  intro n
  induction n with
  | zero =>
      intro σ
      rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]
      simpa [Game.rawRepeatWinProb] using
        (FDist.iid G.q 0).prob_le_one (fun qs => G.rawRepeatWins 0 σ qs)
  | succ n ih =>
      intro σ
      rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]
      change
        (((FDist.iid G.q n).prod G.q).map
          (fun z => FDist.finSnoc z.1 z.2)).prob
          (fun qs => G.rawRepeatWins (n + 1) σ qs) ≤
        1 - (1 - c) * (1 - (1 - δ) ^ (n + 1))
      rw [FDist.prob_map_preimage]
      let μ : FDist (Fin n → X × Y) := FDist.iid G.q n
      let Eall : (Fin n → X × Y) × (X × Y) → Prop :=
        fun z => G.rawRepeatWins (n + 1) σ (FDist.finSnoc z.1 z.2)
      have hsplit :
          (μ.prod G.q).prob Eall =
            (μ.prod G.q).prob (fun z => ¬ H z.2 ∧ Eall z) +
              (μ.prod G.q).prob (fun z => H z.2 ∧ Eall z) := by
        exact FDist.prob_split_event (μ.prod G.q) Eall (fun z => H z.2)
      have hmiss :
          (μ.prod G.q).prob (fun z => ¬ H z.2 ∧ Eall z) ≤
            (1 - (1 - c) * (1 - (1 - δ) ^ n)) * (1 - δ) := by
        rw [FDist.prob_prod_right]
        calc
          ∑ z, (G.q.p z : ℝ) *
                μ.prob (fun qs => ¬ H z ∧ Eall (qs, z)) ≤
              ∑ z, (G.q.p z : ℝ) *
                (if ¬ H z then
                  1 - (1 - c) * (1 - (1 - δ) ^ n) else 0) := by
            refine Finset.sum_le_sum ?_
            intro z hz
            apply mul_le_mul_of_nonneg_left
            · by_cases hHz : H z
              · simp [hHz, FDist.prob, FDist.probNNReal]
              · have hprefix := ih (restrictLastStrategy σ z)
                rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb] at hprefix
                have hle :
                    μ.prob (fun qs => Eall (qs, z)) ≤
                      1 - (1 - c) * (1 - (1 - δ) ^ n) := by
                  apply le_trans ?_ hprefix
                  apply μ.prob_mono
                  intro qs hqs
                  exact (rawRepeatWins_finSnoc_iff G σ qs z).mp hqs |>.1
                simpa [hHz] using hle
            · exact NNReal.coe_nonneg _
          _ =
              (1 - (1 - c) * (1 - (1 - δ) ^ n)) *
                G.q.prob (fun z => ¬ H z) := by
            unfold FDist.prob FDist.probNNReal
            simp only [NNReal.coe_sum]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro z hz
            by_cases hHz : H z <;> simp [hHz] ; ring
          _ =
              (1 - (1 - c) * (1 - (1 - δ) ^ n)) * (1 - δ) := by
            rw [G.q.prob_not_eq_one_sub_prob H, hδ]
      have hhit :
          (μ.prod G.q).prob (fun z => H z.2 ∧ Eall z) ≤ c * δ := by
        rw [FDist.prob_prod_left]
        calc
          ∑ qs, (μ.p qs : ℝ) *
                G.q.prob (fun z => H z ∧ Eall (qs, z)) ≤
              ∑ qs, (μ.p qs : ℝ) * (c * δ) := by
            refine Finset.sum_le_sum ?_
            intro qs hqs
            apply mul_le_mul_of_nonneg_left
            · apply le_trans ?_ (hhard n σ qs)
              apply G.q.prob_mono
              intro z hz
              exact ⟨hz.1,
                (rawRepeatWins_finSnoc_iff G σ qs z).mp hz.2 |>.2⟩
            · exact NNReal.coe_nonneg _
          _ = c * δ := by
            rw [← Finset.sum_mul]
            simp [μ, FDist.sum_real_p_eq_one]
      calc
        (μ.prod G.q).prob Eall =
            (μ.prod G.q).prob (fun z => ¬ H z.2 ∧ Eall z) +
              (μ.prod G.q).prob (fun z => H z.2 ∧ Eall z) := hsplit
        _ ≤
            (1 - (1 - c) * (1 - (1 - δ) ^ n)) * (1 - δ) + c * δ :=
          add_le_add hmiss hhit
        _ = 1 - (1 - c) * (1 - (1 - δ) ^ (n + 1)) := by
          rw [pow_succ]
          ring

end

end

end UniqueGames.KMS

namespace UniqueGames.KMS
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open UniqueGames.KMS

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)]

/-- The hard event of the one-coordinate point game: the variable prover's question is a single
variable together with the all-zero advice list. -/
def pointBaseHardEvent (q : ℕ)
    (z : PointBaseLeftQuestion ι E q × PointBaseRightQuestion ι q) : Prop :=
  z.2.1.card = 1 ∧ z.2.2 = zeroAdvice q

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] in
open Classical in
theorem pointBaseHardEvent_on_payload_iff
    (inst : ThreeLin ι E) (q : ℕ) (e : E)
    (z : SinglePointPayload inst q e) :
    pointBaseHardEvent q (pointBaseQuestion (inst := inst) q e z) ↔
      ∃ x : ι, z.1 = some x ∧ liftAdvice z.2 = zeroAdvice q := by
  rcases z with ⟨o, xs⟩
  cases o with
  | none =>
      simp [pointBaseHardEvent, pointBaseQuestion, keptVars,
        inst.card_vars]
  | some x =>
      simp [pointBaseHardEvent, pointBaseQuestion, keptVars]

open Probability
omit [DecidableEq ι] in
open Classical in
theorem uniform_liftAdvice_zero_prob
    (q : ℕ) (V : Finset ι) :
    (FDist.uniform (PointAdvice ι q V)).prob
        (fun a => liftAdvice a = zeroAdvice q) =
      1 / (Fintype.card (PointAdvice ι q V) : ℝ) := by
  have hinj : Function.Injective
      (liftAdvice : PointAdvice ι q V → Advice ι q) := by
    intro a b hab
    funext i
    apply Subtype.ext
    exact congrFun hab i
  have hiff (a : PointAdvice ι q V) :
      liftAdvice a = zeroAdvice q ↔ a = zeroPointAdvice q V := by
    constructor
    · intro ha
      apply hinj
      rw [ha, liftAdvice_zero]
    · intro ha
      rw [ha, liftAdvice_zero]
  unfold FDist.prob FDist.probNNReal
  rw [Finset.sum_eq_single (zeroPointAdvice q V)]
  · simp [FDist.uniform_apply]
  · intro a _ha hne
    simp [hiff, hne]
  · simp

open Probability
omit [Fintype E] in
open Classical in
theorem singlePointPayloadDist_hard_some_prob
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (e : E) (x : ι)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (singlePointPayloadDist inst β q e hβ0 hβ1).prob
        (fun z => z.1 = some x ∧ liftAdvice z.2 = zeroAdvice q) =
      (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
        (1 / (2 : ℝ) ^ q) := by
  have hinner :
      (∑ a : PointAdvice ι q
          (keptVars inst (singleRestriction e (some x)) e),
        ((if liftAdvice a = zeroAdvice q then
            Real.toNNReal (stepWeight inst β e (some x)) *
              (FDist.uniform (PointAdvice ι q
                (keptVars inst (singleRestriction e (some x)) e))).p a
          else 0 : NNReal) : ℝ)) =
        (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
          (1 / (2 : ℝ) ^ q) := by
    let V : Finset ι := keptVars inst (singleRestriction e (some x)) e
    have hV : V = {x} := by
      dsimp [V]
      rw [keptVars_some]
      exact singleRestriction_apply_self e (some x)
    have hcard : Fintype.card (PointAdvice ι q V) = 2 ^ q := by
      rw [pointAdvice_card_eq_two_pow, hV, Finset.card_singleton]
      simp
    have hmass := uniform_liftAdvice_zero_prob (ι := ι) q V
    change
      (∑ a : PointAdvice ι q V,
        ((if liftAdvice a = zeroAdvice q then
            Real.toNNReal (stepWeight inst β e (some x)) *
              (FDist.uniform (PointAdvice ι q V)).p a
          else 0 : NNReal) : ℝ)) = _
    calc
      (∑ a : PointAdvice ι q V,
          ((if liftAdvice a = zeroAdvice q then
              Real.toNNReal (stepWeight inst β e (some x)) *
                (FDist.uniform (PointAdvice ι q V)).p a
            else 0 : NNReal) : ℝ)) =
          (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
            (FDist.uniform (PointAdvice ι q V)).prob
              (fun a => liftAdvice a = zeroAdvice q) := by
        unfold FDist.prob FDist.probNNReal
        simp only [NNReal.coe_sum]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _ha
        by_cases ha : liftAdvice a = zeroAdvice q <;> simp [ha]
      _ = (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
            (1 / (Fintype.card (PointAdvice ι q V) : ℝ)) := by
        rw [hmass]
      _ = (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
            (1 / (2 : ℝ) ^ q) := by
        rw [hcard]
        norm_num [Nat.cast_pow]
  unfold FDist.prob FDist.probNNReal
  simp only [NNReal.coe_sum]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single (some x)]
  · simpa [singlePointPayloadDist] using hinner
  · intro o _ho hne
    simp [hne]
  · simp

open Probability
omit [Fintype E] in
open Classical in
theorem singlePointPayloadDist_hard_some_inner
    (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (e : E) (x : ι) :
    (∑ a : PointAdvice ι q
        (keptVars inst (singleRestriction e (some x)) e),
      ((if liftAdvice a = zeroAdvice q then
          Real.toNNReal (stepWeight inst β e (some x)) *
            (FDist.uniform (PointAdvice ι q
              (keptVars inst (singleRestriction e (some x)) e))).p a
        else 0 : NNReal) : ℝ)) =
      (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
        (1 / (2 : ℝ) ^ q) := by
  let V : Finset ι := keptVars inst (singleRestriction e (some x)) e
  have hV : V = {x} := by
    dsimp [V]
    rw [keptVars_some]
    exact singleRestriction_apply_self e (some x)
  have hcard : Fintype.card (PointAdvice ι q V) = 2 ^ q := by
    rw [pointAdvice_card_eq_two_pow, hV, Finset.card_singleton]
    simp
  have hmass := uniform_liftAdvice_zero_prob (ι := ι) q V
  change
    (∑ a : PointAdvice ι q V,
      ((if liftAdvice a = zeroAdvice q then
          Real.toNNReal (stepWeight inst β e (some x)) *
            (FDist.uniform (PointAdvice ι q V)).p a
        else 0 : NNReal) : ℝ)) = _
  calc
    (∑ a : PointAdvice ι q V,
        ((if liftAdvice a = zeroAdvice q then
            Real.toNNReal (stepWeight inst β e (some x)) *
              (FDist.uniform (PointAdvice ι q V)).p a
          else 0 : NNReal) : ℝ)) =
        (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
          (FDist.uniform (PointAdvice ι q V)).prob
            (fun a => liftAdvice a = zeroAdvice q) := by
      unfold FDist.prob FDist.probNNReal
      simp only [NNReal.coe_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _ha
      by_cases ha : liftAdvice a = zeroAdvice q <;> simp [ha]
    _ = (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
          (1 / (Fintype.card (PointAdvice ι q V) : ℝ)) := by
      rw [hmass]
    _ = (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
          (1 / (2 : ℝ) ^ q) := by
      rw [hcard]
      norm_num [Nat.cast_pow]

omit [Fintype E] in
open Classical in
theorem singlePointPayloadDist_hard_some_prob_step
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (e : E) (x : ι)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (singlePointPayloadDist inst β q e hβ0 hβ1).prob
        (fun z => z.1 = some x ∧ liftAdvice z.2 = zeroAdvice q) =
      if x ∈ inst.vars e then (β / 3) * ((2 : ℝ) ^ q)⁻¹ else 0 := by
  have hbranch := singlePointPayloadDist_hard_some_prob
    (ι := ι) inst β q e x hβ0 hβ1
  by_cases hxmem : x ∈ inst.vars e
  · have hβ3 : 0 ≤ β / 3 := by positivity
    simpa [hxmem, hβ3, max_eq_left hβ3, stepWeight_some,
      keptVars_some, singleRestriction_apply_self] using hbranch
  · simpa [hxmem, hβ0, stepWeight_some, keptVars_some,
      singleRestriction_apply_self] using hbranch

open Games
open Classical in
theorem pointBaseGame_hard_payload_win_iff
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (τ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι)) (e : E) (x : ι)
    (z : SinglePointPayload inst q e)
    (hz : z.1 = some x) (ha : liftAdvice z.2 = zeroAdvice q) :
    (pointBaseGame inst β q hβ0 hβ1).wins
        (pointBaseQuestion (inst := inst) q e z).1
        (pointBaseQuestion (inst := inst) q e z).2
        (τ.1 (pointBaseQuestion (inst := inst) q e z).1)
        (τ.2 (pointBaseQuestion (inst := inst) q e z).2) ↔
      pointsAccepts inst {e} {x}
        (τ.1 (e, zeroAdvice q))
        (τ.2 ({x}, zeroAdvice q)) := by
  have hinj : Function.Injective
      (liftAdvice : PointAdvice ι q
        (keptVars inst (singleRestriction e z.1) e) → Advice ι q) := by
    intro a b hab
    funext i
    apply Subtype.ext
    exact congrFun hab i
  have hzzero : z.2 = zeroPointAdvice q
      (keptVars inst (singleRestriction e z.1) e) := by
    apply hinj
    rw [ha, liftAdvice_zero]
  have hV : keptVars inst (singleRestriction e z.1) e = {x} := by
    rw [hz, keptVars_some]
    exact singleRestriction_apply_self e (some x)
  simpa [Game.wins, pointBaseQuestion, hz, hzzero, hV] using
    (pointBaseGame_accept_on_payload inst β q hβ0 hβ1 e z
      (τ.1 (pointBaseQuestion (inst := inst) q e z).1)
      (τ.2 (pointBaseQuestion (inst := inst) q e z).2))

open Probability
omit [Fintype E] in
open Classical in
theorem prob_exists_some_singlePointPayload
    [Nonempty E] (inst : ThreeLin ι E) (q : ℕ) (e : E)
    (μ : FDist (SinglePointPayload inst q e))
    (P : ι → SinglePointPayload inst q e → Prop) :
    μ.prob (fun z => ∃ x, z.1 = some x ∧ P x z) =
      ∑ x, μ.prob (fun z => z.1 = some x ∧ P x z) := by
  unfold FDist.prob FDist.probNNReal
  simp only [NNReal.coe_sum]
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_option]
  simp
  conv_rhs =>
    rw [Finset.sum_comm, Fintype.sum_sigma, Fintype.sum_option]
    simp
  apply Finset.sum_congr rfl
  intro x _hx
  apply Finset.sum_congr rfl
  intro a _ha
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _hy hne
    by_cases hxy : x = y
    · exact (hne hxy.symm).elim
    · simp [hxy]
  · simp

open Probability
open Classical in
/-- The hard event of `pointBaseGame` has probability `β / 2 ^ q`. -/
theorem pointBaseGame_hardEvent_prob
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (pointBaseGame inst β q hβ0 hβ1).q.prob (pointBaseHardEvent q) =
      β / (2 : ℝ) ^ q := by
  change (pointBaseQuestionDist inst β q hβ0 hβ1).prob (pointBaseHardEvent q) = _
  rw [show pointBaseQuestionDist inst β q hβ0 hβ1 =
      (FDist.uniform E).bind (fun e =>
        (singlePointPayloadDist inst β q e hβ0 hβ1).map
          (pointBaseQuestion (inst := inst) q e)) by rfl]
  rw [FDist.prob_bind]
  simp only [FDist.prob_map_preimage]
  simp only [FDist.uniform_apply]
  have hlocal : ∀ e : E,
      (singlePointPayloadDist inst β q e hβ0 hβ1).prob
          (fun z => pointBaseHardEvent q
            (pointBaseQuestion (inst := inst) q e z)) =
        β / (2 : ℝ) ^ q := by
    intro e
    have hinner (x : ι) :
        (∑ a : PointAdvice ι q
            (keptVars inst (singleRestriction e (some x)) e),
          ((if liftAdvice a = zeroAdvice q then
              Real.toNNReal (stepWeight inst β e (some x)) *
                (FDist.uniform (PointAdvice ι q
                  (keptVars inst (singleRestriction e (some x)) e))).p a
            else 0 : NNReal) : ℝ)) =
          (Real.toNNReal (stepWeight inst β e (some x)) : ℝ) *
            (1 / (2 : ℝ) ^ q) := by
      have hx := singlePointPayloadDist_hard_some_prob
        (ι := ι) inst β q e x hβ0 hβ1
      unfold FDist.prob FDist.probNNReal at hx
      simp only [NNReal.coe_sum] at hx
      rw [Fintype.sum_sigma] at hx
      rw [Finset.sum_eq_single (some x)] at hx
      · simpa [singlePointPayloadDist] using hx
      · intro o _ho hne
        simp [hne]
      · simp
    rw [FDist.prob_congr _ (pointBaseHardEvent_on_payload_iff inst q e)]
    unfold FDist.prob FDist.probNNReal
    simp only [NNReal.coe_sum]
    rw [Fintype.sum_sigma]
    rw [Fintype.sum_option]
    simp only [singlePointPayloadDist]
    simp
    calc
      _ = ∑ x, (if x ∈ inst.vars e then β / 3 else 0) *
          ((2 : ℝ) ^ q)⁻¹ := by
        apply Finset.sum_congr rfl
        intro x _hx
        have hxinner := hinner x
        by_cases hxmem : x ∈ inst.vars e
        · have hβ3 : 0 ≤ β / 3 := by positivity
          simpa [hxmem, hβ3, max_eq_left hβ3, FDist.uniform_apply,
            stepWeight_some, keptVars_some, singleRestriction_apply_self] using hxinner
        · simp [hxmem]
      _ = β / (2 : ℝ) ^ q := by
        rw [← Finset.sum_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [Finset.sum_const, inst.card_vars e, nsmul_eq_mul]
        field_simp
        norm_num
        ring
  simp_rw [hlocal]
  simp

open Games Probability
open Classical in
/-- If every assignment satisfies at most an `s`-fraction of the equations, then any strategy
wins and lands in the hard event with probability at most `(1 - (1 - s) / 3) * (β / 2 ^ q)`. -/
theorem pointBaseGame_hardEvent_winProb_le
    [Nonempty E] {s β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (inst : ThreeLin ι E) (q : ℕ)
    (hsat : ∀ g : Space ι, inst.satFrac g ≤ s)
    (τ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι)) :
    (pointBaseGame inst β q hβ0 hβ1).q.prob (fun z =>
        pointBaseHardEvent q z ∧
          (pointBaseGame inst β q hβ0 hβ1).wins z.1 z.2
            (τ.1 z.1) (τ.2 z.2)) ≤
      (1 - (1 - s) / 3) * (β / (2 : ℝ) ^ q) := by
  have hlocal : ∀ e : E,
      (singlePointPayloadDist inst β q e hβ0 hβ1).prob (fun z =>
          pointBaseHardEvent q (pointBaseQuestion (inst := inst) q e z) ∧
            (pointBaseGame inst β q hβ0 hβ1).wins
              (pointBaseQuestion (inst := inst) q e z).1
              (pointBaseQuestion (inst := inst) q e z).2
              (τ.1 (pointBaseQuestion (inst := inst) q e z).1)
              (τ.2 (pointBaseQuestion (inst := inst) q e z).2)) =
        ∑ x, if pointsAccepts inst {e} {x}
            (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then
          (if x ∈ inst.vars e then β / 3 else 0) * ((2 : ℝ) ^ q)⁻¹
        else 0 := by
    intro e
    have hevent (z : SinglePointPayload inst q e) :
        (pointBaseHardEvent q (pointBaseQuestion (inst := inst) q e z) ∧
          (pointBaseGame inst β q hβ0 hβ1).wins
            (pointBaseQuestion (inst := inst) q e z).1
            (pointBaseQuestion (inst := inst) q e z).2
            (τ.1 (pointBaseQuestion (inst := inst) q e z).1)
            (τ.2 (pointBaseQuestion (inst := inst) q e z).2)) ↔
          ∃ x, z.1 = some x ∧ liftAdvice z.2 = zeroAdvice q ∧
            pointsAccepts inst {e} {x}
              (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) := by
      constructor
      · rintro ⟨hhard, hwin⟩
        obtain ⟨x, hx, ha⟩ :=
          (pointBaseHardEvent_on_payload_iff inst q e z).mp hhard
        exact ⟨x, hx, ha,
          (pointBaseGame_hard_payload_win_iff inst β q hβ0 hβ1 τ e x z hx ha).mp hwin⟩
      · rintro ⟨x, hx, ha, hacc⟩
        refine ⟨(pointBaseHardEvent_on_payload_iff inst q e z).mpr ⟨x, hx, ha⟩, ?_⟩
        exact
          (pointBaseGame_hard_payload_win_iff inst β q hβ0 hβ1 τ e x z hx ha).mpr hacc
    rw [FDist.prob_congr _ hevent]
    let P : ι → SinglePointPayload inst q e → Prop := fun x z =>
      liftAdvice z.2 = zeroAdvice q ∧
        pointsAccepts inst {e} {x}
          (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q))
    have hsplit :
        (singlePointPayloadDist inst β q e hβ0 hβ1).prob
            (fun z => ∃ x, z.1 = some x ∧ P x z) =
          ∑ x, (singlePointPayloadDist inst β q e hβ0 hβ1).prob
            (fun z => z.1 = some x ∧ P x z) := by
      convert prob_exists_some_singlePointPayload inst q e
        (singlePointPayloadDist inst β q e hβ0 hβ1) P using 1
      · apply FDist.prob_decidable_irrel
      · apply Finset.sum_congr rfl
        intro x _hx
        apply FDist.prob_decidable_irrel
    calc
      _ = ∑ x, (singlePointPayloadDist inst β q e hβ0 hβ1).prob
          (fun z => z.1 = some x ∧ P x z) := hsplit
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _hx
        by_cases hacc : pointsAccepts inst {e} {x}
            (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q))
        ·
          have heq (z : SinglePointPayload inst q e) :
              (z.1 = some x ∧ P x z) ↔
                (z.1 = some x ∧ liftAdvice z.2 = zeroAdvice q) := by
            by_cases hz : z.1 = some x
            · simp [P, hacc, hz]
            · simp [hz]
          have htarget :
              (singlePointPayloadDist inst β q e hβ0 hβ1).prob
                  (fun z => z.1 = some x ∧ liftAdvice z.2 = zeroAdvice q) =
                if x ∈ inst.vars e then (β / 3) * ((2 : ℝ) ^ q)⁻¹ else 0 := by
            exact singlePointPayloadDist_hard_some_prob_step
              (ι := ι) inst β q e x hβ0 hβ1
          have hfinal :
              (singlePointPayloadDist inst β q e hβ0 hβ1).prob
                  (fun z => z.1 = some x ∧ liftAdvice z.2 = zeroAdvice q) =
                (if pointsAccepts inst {e} {x}
                    (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then
                  (if x ∈ inst.vars e then β / 3 else 0) * ((2 : ℝ) ^ q)⁻¹
                else 0) := by
            by_cases hxmem : x ∈ inst.vars e
            · simpa only [ite_eq_left hacc, ite_eq_left hxmem] using htarget
            · simpa only [ite_eq_left hacc, ite_eq_right hxmem, zero_mul] using htarget
          exact (FDist.prob_congr _ heq).trans hfinal
        · have heq (z : SinglePointPayload inst q e) :
              (z.1 = some x ∧ P x z) ↔ False := by
            simp [P, hacc]
          have htarget :
              (singlePointPayloadDist inst β q e hβ0 hβ1).prob (fun _ => False) =
                (0 : ℝ) := by simp [FDist.prob, FDist.probNNReal]
          calc
            _ = (singlePointPayloadDist inst β q e hβ0 hβ1).prob
                (fun _ => False) := FDist.prob_congr _ heq
            _ = 0 := htarget
            _ = _ := by simp [hacc]

  change (pointBaseQuestionDist inst β q hβ0 hβ1).prob (fun z =>
      pointBaseHardEvent q z ∧
        (pointBaseGame inst β q hβ0 hβ1).wins z.1 z.2
          (τ.1 z.1) (τ.2 z.2)) ≤ _
  rw [show pointBaseQuestionDist inst β q hβ0 hβ1 =
      (FDist.uniform E).bind (fun e =>
        (singlePointPayloadDist inst β q e hβ0 hβ1).map
          (pointBaseQuestion (inst := inst) q e)) by rfl]
  rw [FDist.prob_bind]
  simp only [FDist.prob_map_preimage, FDist.uniform_apply]
  simp_rw [hlocal]
  simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have hE : 0 < Fintype.card E := Fintype.card_pos
  have hEreal : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
  let s₂ : Finset ι → Advice ι q → Space ι := fun V a => τ.2 (V, a)
  let g : Space ι := pointSingledAssign s₂ ∅
  let rejectCount : E → ℝ := fun e =>
    ∑ x ∈ inst.vars e,
      if pointsAccepts inst {e} {x}
          (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then 0 else 1
  have hreject_nonneg : ∀ e, 0 ≤ rejectCount e := by
    intro e
    dsimp [rejectCount]
    positivity
  have hreject_fail : ∀ e, ¬ inst.Satisfies g e → 1 ≤ rejectCount e := by
    intro e hfail
    let s₁ : Finset E → Advice ι q → Space ι := fun _ a => τ.1 (e, a)
    have hbranch := one_le_sum_point_zero_reject_of_not_satisfies
      (inst := inst) (e₀ := e) (U := ({e} : Finset E)) (V₀ := (∅ : Finset ι))
      (by simp) s₁ s₂ hfail
    simpa [rejectCount, s₁, s₂] using hbranch
  have hfail_count :
      ((Finset.univ.filter fun e => ¬ inst.Satisfies g e).card : ℝ) ≥
        (Fintype.card E : ℝ) - s * Fintype.card E := by
    exact le_card_filter_not_satisfies (inst := inst) (hsat (g)) hE
      (Finset.univ : Finset E)
  have hpoint : ∀ e,
      (∑ x, if pointsAccepts inst {e} {x}
          (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then
        (if x ∈ inst.vars e then β / 3 else 0) * ((2 : ℝ) ^ q)⁻¹
      else 0) ≤
        (β / 3) * ((2 : ℝ) ^ q)⁻¹ * (3 - rejectCount e) := by
    intro e
    let c₀ : ℝ := (β / 3) * ((2 : ℝ) ^ q)⁻¹
    have hsum :
        (∑ x, if pointsAccepts inst {e} {x}
            (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then
          (if x ∈ inst.vars e then β / 3 else 0) * ((2 : ℝ) ^ q)⁻¹
        else 0) = c₀ * ((inst.vars e).card - rejectCount e) := by
      calc
        _ = ∑ x, if x ∈ inst.vars e then
              (if pointsAccepts inst {e} {x}
                  (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then c₀ else 0)
            else 0 := by
          apply Finset.sum_congr rfl
          intro x _hx
          by_cases hxmem : x ∈ inst.vars e <;>
            by_cases hacc : pointsAccepts inst {e} {x}
              (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) <;>
            simp [hxmem, hacc, c₀]
        _ = ∑ x ∈ inst.vars e,
            if pointsAccepts inst {e} {x}
                (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then c₀ else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = c₀ * ((inst.vars e).card - rejectCount e) := by
          calc
            _ = ∑ x ∈ inst.vars e,
                (c₀ - c₀ * (if pointsAccepts inst {e} {x}
                  (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then 0 else 1)) := by
              apply Finset.sum_congr rfl
              intro x _hx
              by_cases hacc : pointsAccepts inst {e} {x}
                (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) <;>
                simp [hacc]
            _ = c₀ * ((inst.vars e).card - rejectCount e) := by
              change
                (∑ x ∈ inst.vars e,
                  (c₀ - c₀ * (if pointsAccepts inst {e} {x}
                    (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then 0 else 1))) =
                  c₀ * ((inst.vars e).card -
                    ∑ x ∈ inst.vars e,
                      if pointsAccepts inst {e} {x}
                        (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then 0 else 1)
              rw [Finset.sum_sub_distrib]
              have hconst :
                  (∑ x ∈ inst.vars e, c₀) = (inst.vars e).card * c₀ := by
                rw [Finset.sum_const, nsmul_eq_mul]
              have hreject :
                  (∑ x ∈ inst.vars e,
                    c₀ * (if pointsAccepts inst {e} {x}
                      (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then 0 else 1)) =
                    c₀ * ∑ x ∈ inst.vars e,
                      (if pointsAccepts inst {e} {x}
                        (τ.1 (e, zeroAdvice q)) (τ.2 ({x}, zeroAdvice q)) then 0 else 1) := by
                rw [Finset.mul_sum]
              rw [hconst, hreject]
              ring
    rw [hsum]
    rw [inst.card_vars e]
    simp [c₀]
  let c₀ : ℝ := (β / 3) * ((2 : ℝ) ^ q)⁻¹
  let failIndicator : E → ℝ := fun e =>
    if ¬ inst.Satisfies g e then 1 else 0
  have hreject_lower : ∀ e, failIndicator e ≤ rejectCount e := by
    intro e
    by_cases hsat_e : inst.Satisfies g e
    · have hnonneg := hreject_nonneg e
      simpa [failIndicator, hsat_e] using hnonneg
    · simpa [failIndicator, hsat_e] using hreject_fail e hsat_e
  have hfail_sum :
      ∑ e : E, failIndicator e =
        ((Finset.univ.filter fun e => ¬ inst.Satisfies g e).card : ℝ) := by
    dsimp [failIndicator]
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro e _he
    split_ifs <;> simp
  calc
    _ ≤ ∑ e, (1 / (Fintype.card E : ℝ)) *
        ((β / 3) * ((2 : ℝ) ^ q)⁻¹ * (3 - rejectCount e)) := by
      apply Finset.sum_le_sum
      intro e _he
      have hprobFactor : 0 ≤ (Fintype.card E : ℝ)⁻¹ := by positivity
      simpa only [one_div] using
        (mul_le_mul_of_nonneg_left (hpoint e) hprobFactor)
    _ ≤ ∑ e, (1 / (Fintype.card E : ℝ)) *
        (c₀ * (3 - failIndicator e)) := by
      apply Finset.sum_le_sum
      intro e _he
      have hinner :
          c₀ * (3 - rejectCount e) ≤ c₀ * (3 - failIndicator e) := by
        apply mul_le_mul_of_nonneg_left
        · linarith [hreject_lower e]
        · dsimp [c₀]
          positivity
      have houter : 0 ≤ (1 / (Fintype.card E : ℝ)) := by positivity
      exact mul_le_mul_of_nonneg_left hinner houter
    _ = c₀ *
        (3 - ((Finset.univ.filter fun e => ¬ inst.Satisfies g e).card : ℝ) /
          Fintype.card E) := by
      calc
        _ = ((1 / (Fintype.card E : ℝ)) * c₀) *
            ∑ e : E, (3 - failIndicator e) := by
          calc
            _ = ∑ e : E,
                ((1 / (Fintype.card E : ℝ)) * c₀) *
                  (3 - failIndicator e) := by
              apply Finset.sum_congr rfl
              intro e _he
              ring
            _ = _ := by rw [Finset.mul_sum]
        _ = ((1 / (Fintype.card E : ℝ)) * c₀) *
            (3 * (Fintype.card E : ℝ) - ∑ e : E, failIndicator e) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.card_univ]
          ring
        _ = ((1 / (Fintype.card E : ℝ)) * c₀) *
            (3 * (Fintype.card E : ℝ) -
              ((Finset.univ.filter fun e => ¬ inst.Satisfies g e).card : ℝ)) := by
          rw [hfail_sum]
        _ = c₀ *
            (3 - ((Finset.univ.filter fun e => ¬ inst.Satisfies g e).card : ℝ) /
              Fintype.card E) := by
          field_simp [ne_of_gt hEreal]
    _ ≤ (1 - (1 - s) / 3) * (β / (2 : ℝ) ^ q) := by
      have hfrac : 1 - s ≤
          ((Finset.univ.filter fun e => ¬ inst.Satisfies g e).card : ℝ) /
            Fintype.card E := by
        apply (le_div_iff₀ hEreal).2
        linarith [hfail_count]
      have hshape : 3 -
          ((Finset.univ.filter fun e => ¬ inst.Satisfies g e).card : ℝ) /
            Fintype.card E ≤ 2 + s := by
        linarith [hfrac]
      have hc₀ : 0 ≤ c₀ := by
        dsimp [c₀]
        positivity
      calc
        c₀ * (3 -
            ((Finset.univ.filter fun e => ¬ inst.Satisfies g e).card : ℝ) /
              Fintype.card E) ≤ c₀ * (2 + s) :=
          mul_le_mul_of_nonneg_left hshape hc₀
        _ = (1 - (1 - s) / 3) * (β / (2 : ℝ) ^ q) := by
          dsimp [c₀]
          ring

open Games
open Classical in
/-- If every assignment satisfies at most an `s`-fraction of the equations, with `s < 1`, and
`0 < β ≤ 1`, then the `outerBlockLen β q`-fold repetition of `pointBaseGame` has value at most
`1 - (1 - s) / 6`. -/
theorem pointBaseGame_parallelRepeat_value_le_outerBlockLen_gap
    [Nonempty E] {s β : ℝ} (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (inst : ThreeLin ι E) (q : ℕ)
    (hsat : ∀ g : Space ι, inst.satFrac g ≤ s) :
    ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat (outerBlockLen β q)).value ≤
      1 - (1 - s) / 6 := by
  let δ : ℝ := β / (2 : ℝ) ^ q
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδle : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)).2
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    nlinarith
  have hδprob :
      (pointBaseGame inst β q hβ0 hβ1).q.prob (pointBaseHardEvent q) = δ := by
    simpa [δ] using pointBaseGame_hardEvent_prob inst β q hβ0 hβ1
  have hhard : ∀ (n : ℕ)
      (σ : Strategy (Fin (n + 1) → PointBaseLeftQuestion ι E q)
        (Fin (n + 1) → PointBaseRightQuestion ι q)
        (Fin (n + 1) → Space ι) (Fin (n + 1) → Space ι))
      (r : Fin n →
        PointBaseLeftQuestion ι E q × PointBaseRightQuestion ι q),
      (pointBaseGame inst β q hβ0 hβ1).q.prob
          (fun z => Games.Game.lastCoordinateHardWin
            (pointBaseGame inst β q hβ0 hβ1) (pointBaseHardEvent q) σ r z) ≤
        (1 - (1 - s) / 3) * δ := by
    intro n σ r
    unfold Games.Game.lastCoordinateHardWin
    convert (pointBaseGame_hardEvent_winProb_le hβ0 hβ1 inst q hsat
      (Games.Game.lastCoordinateStrategy σ r)) using 1
    · apply Probability.FDist.prob_decidable_irrel
  have hbound :=
    Games.Game.parallelRepeat_winProb_le_of_last_coordinate_bound
      (G := pointBaseGame inst β q hβ0 hβ1)
      (H := pointBaseHardEvent q) (δ := δ) (c := 1 - (1 - s) / 3)
      hδprob hhard
  let m : ℕ := outerBlockLen β q
  have hmδ : 1 ≤ δ * (m : ℝ) := by
    have hceil : (2 : ℝ) ^ q / β ≤
        (⌈(2 : ℝ) ^ q / β⌉₊ : ℝ) := Nat.le_ceil _
    have hceil_mul : δ * ((2 : ℝ) ^ q / β) ≤
        δ * (⌈(2 : ℝ) ^ q / β⌉₊ : ℝ) :=
      mul_le_mul_of_nonneg_left hceil hδpos.le
    have hprod : δ * ((2 : ℝ) ^ q / β) = 1 := by
      dsimp [δ]
      field_simp [ne_of_gt hβpos]
    dsimp [m, outerBlockLen]
    push_cast
    nlinarith [hceil_mul, hprod]
  have hpowhalf : (1 - δ) ^ m ≤ (1 : ℝ) / 2 := by
    have hbase : 1 - δ ≤ Real.exp (-δ) := by
      have hexp := Real.add_one_le_exp (-δ)
      linarith
    have hpowbase : (1 - δ) ^ m ≤ (Real.exp (-δ)) ^ m :=
      pow_le_pow_left₀ (sub_nonneg.mpr hδle) hbase m
    have hexppow : (Real.exp (-δ)) ^ m = Real.exp ((m : ℝ) * (-δ)) := by
      rw [← Real.exp_nat_mul]
    have hexpbound : Real.exp ((m : ℝ) * (-δ)) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.2
      nlinarith [hmδ]
    have hexpone : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
      have htwo : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        norm_num at h ⊢
        exact h
      rw [Real.exp_neg, one_div]
      apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2
      exact htwo
    calc
      (1 - δ) ^ m ≤ (Real.exp (-δ)) ^ m := hpowbase
      _ = Real.exp ((m : ℝ) * (-δ)) := hexppow
      _ ≤ Real.exp (-1) := hexpbound
      _ ≤ (1 : ℝ) / 2 := hexpone
  apply ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat m).value_le_of_forall_strategy
  intro σ
  have hσ := hbound m σ
  have hmul : (1 - s) / 6 ≤
      ((1 - s) / 3) * (1 - (1 - δ) ^ m) := by
    have hhit : (1 : ℝ) / 2 ≤ 1 - (1 - δ) ^ m := by
      linarith [hpowhalf]
    have hfactor : 0 ≤ (1 - s) / 3 := by positivity
    have hprod := mul_le_mul_of_nonneg_left hhit hfactor
    nlinarith
  calc
    ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat m).winProb σ ≤
        1 - (1 - (1 - (1 - s) / 3)) * (1 - (1 - δ) ^ m) := hσ
    _ ≤ 1 - (1 - s) / 6 := by
      nlinarith [hmul]

end OuterPoints
end UniqueGames.KMS
