import UniqueGames.DKKMS.Soundness.OuterGameSetup
import UniqueGames.KMS.Outer.BaseGame
import UniqueGames.KMS.Outer.Projection
import UniqueGames.KMS.Outer.HardCoordinate
import UniqueGames.KMS.Outer.ValueComparison
import UniqueGames.KMS.Outer.LegitimateMass
import UniqueGames.KMS.Outer.Soundness
import UniqueGames.KMS.Outer.Points

/-!
# DKKMS Section 5.2: the outer block game and the soundness of the outer PCP

This file proves the soundness of the outer PCP game used in Section 5.2 of Dinur, Khot,
Kindler, Minzer and Safra (DKKMS), *Towards a Proof of the 2-to-1 Games Conjecture?*: the
paper's Lemma (Soundness of outer PCP), which it takes from Khot, Minzer and Safra (KMS), *On
Independent Sets, 2-to-2 Games and Grassmann Graphs*, Section 3.4.  The main results are
`outer_soundness` and `outer_soundness_bundled`: every pair of strategies has value at most
`4·(exp(-cβk/exp q) + η)` with `η = 241k(k-1)/(2|E|)`.

DKKMS send a uniform `q`-dimensional subspace as advice where KMS send `q` i.i.d. points; the two
models are compared through the independent-span identity, and the probability that the point
advice list is dependent is at most `2^q / 2^k`.  Conditioning on legitimate tuples costs
`η = legitimacyLoss k |E|`.  Both losses enter multiplicatively.  The gap of a block of
`outerBlockLen β q` coordinates (KMS Remark 3.2), the projection encoding of the point game, and
Rao's parallel repetition theorem for projection games are composed in `outer_soundness_core`.
-/

namespace UniqueGames.DKKMS
namespace ThreeLin
open Grassmann

open ConstantRegime Grassmann.Pseudorandom
open scoped BigOperators
open Games
open UniqueGames.KMS.OuterPoints Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## Grassmann advice window versus `q` i.i.d. points

DKKMS (§5.2) restate KMS's outer game with a uniform `q`-dimensional subspace
`Q ∈ Gr(X_V, q)` where KMS use `q` i.i.d. uniform points of `℘(V)`.  The two are not the same
model, and the difference is exactly computable: pushing forward the point law along `span` puts
mass `1 - dependentTupleDensity q |V|` on the Grassmann law and the remaining mass on the
dependent lists, which have no span of the right dimension.
`UniqueGames.KMS.OuterPoints.adviceAvg_independent_span_ambient` is that identity; the lemmas
here integrate it through `outerExp`'s two outer stages.
-/

/-- A scalar factors out of a finite uniform average. -/
theorem mul_avgOn {α : Type*} [DecidableEq α] (S : Finset α) (c : ℝ) (f : α → ℝ) :
    c * Probability.avgOn S f = Probability.avgOn S (fun x => c * f x) := by
  classical
  unfold Probability.avgOn
  by_cases hc : S.card = 0
  · rw [dite_eq_left hc, dite_eq_left hc, mul_zero]
  · have hsum : (∑ x ∈ S, c * f x) = c * ∑ x ∈ S, f x := (Finset.mul_sum _ _ _).symm
    rw [dite_eq_right hc, dite_eq_right hc, hsum, mul_div_assoc]

/-- A scalar factors out of a weighted expectation. -/
theorem mul_wexp {α : Type*} (S : Finset α) (w : α → ℝ) (c : ℝ) (f : α → ℝ) :
    c * wexp S w f = wexp S w (fun x => c * f x) := by
  unfold wexp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

open Boolean Grassmann
omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- A point-advice list is linearly independent exactly when its ambient lift is, so the two
`dite`s that `spanEventExp` and `adviceAvg_independent_span_ambient` respectively use agree. -/
theorem adviceAvg_liftIndep_congr {q : ℕ} {V : Finset ι} (φ : GrVertex q (Space ι) → ℝ) :
    (fun x : PointAdvice ι q V =>
        if hx : LinearIndependent F2 (liftAdvice x) then φ (adviceVertex (liftAdvice x) hx) else 0)
      = fun x : PointAdvice ι q V =>
          if hx : LinearIndependent F2 x then
            φ (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx)) else 0 := by
  funext x
  by_cases hx : LinearIndependent F2 x
  · rw [dite_eq_left (liftAdvice_linearIndependent x hx), dite_eq_left hx]
  · have hxl : ¬ LinearIndependent F2 (liftAdvice x) := by
      intro h
      exact hx (LinearIndependent.of_comp (coordSpace V).subtype h)
    rw [dite_eq_right hxl, dite_eq_right hx]

open Boolean Grassmann
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Grassmann versus point advice, at one legitimate tuple and one valid restriction.**  A
legitimate `k`-tuple keeps `|V| ≥ k` variables (`le_card_restrictVars`), so the dependent-list
mass is at most `2^q/2^|V| ≤ 2^q/2^k` (`UniqueGames.KMS.dependentTupleDensity_le`). -/
theorem mul_avgOn_zoom_le_adviceAvg
    {q k : ℕ} {U : Finset E} {p : ∀ e ∈ U, Option ι}
    (hU : U ∈ legitTuples inst k) (hqk : q ≤ k)
    (hvalid : inst.ValidRestriction U (toRestriction U p))
    (φ : GrVertex q (Space ι) → ℝ) (hφ0 : ∀ Q, 0 ≤ φ Q) :
    (1 - (2 : ℝ) ^ q / 2 ^ k)
        * Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
            (coordSpace (restrVars inst U p))) φ
      ≤ adviceAvg q (restrVars inst U p) (fun x =>
          if hx : LinearIndependent F2 (liftAdvice x) then
            φ (adviceVertex (liftAdvice x) hx) else 0) := by
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hVcard : k ≤ (restrVars inst U p).card := by
    simpa [restrVars, hcard] using le_card_restrictVars hlegit hvalid
  have hqV : q ≤ (restrVars inst U p).card := hqk.trans hVcard
  have hid := adviceAvg_independent_span_ambient (V := restrVars inst U p) hqV φ
  rw [adviceAvg_liftIndep_congr φ, hid]
  have hA0 : 0 ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
      (coordSpace (restrVars inst U p))) φ :=
    Probability.avgOn_nonneg_of_nonneg _ _ fun Q _ => hφ0 Q
  have hdep : KMS.dependentTupleDensity q (restrVars inst U p).card
      ≤ (2 : ℝ) ^ q / 2 ^ k := by
    refine (KMS.dependentTupleDensity_le hqV).trans ?_
    have hpow : (2 : ℝ) ^ k ≤ 2 ^ (restrVars inst U p).card :=
      pow_le_pow_right₀ (by norm_num) hVcard
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) hA0

open Grassmann Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Grassmann versus point advice.**  For every event `P`, its outer-game mass with DKKMS's
Grassmann advice window, multiplied by `1 - 2^q/2^k`, is at most its mass with KMS's `q` i.i.d.
advice points (`spanEventExp`); `2^q/2^k` bounds the probability of a dependent advice list. -/
theorem outerExp_mul_le_spanEventExp
    {β : ℝ} {q k : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hqk : q ≤ k)
    (P : Finset E → Finset ι → GrVertex q (Space ι) → Prop) :
    (1 - (2 : ℝ) ^ q / 2 ^ k)
        * outerExp inst β q k (fun U V Q => if P U V Q then (1 : ℝ) else 0)
      ≤ spanEventExp inst β q k P := by
  classical
  unfold outerExp spanEventExp pointsExp
  rw [mul_avgOn]
  refine KMS.avgOn_le_avgOn _ ?_
  intro U hU
  rw [mul_wexp]
  unfold wexp
  refine Finset.sum_le_sum ?_
  intro p _
  by_cases hw : restrictionWeight inst β U p = 0
  · rw [hw]; simp
  refine mul_le_mul_of_nonneg_left ?_ (restrictionWeight_nonneg hβ0 hβ1 U p)
  have hvalid : inst.ValidRestriction U (toRestriction U p) :=
    validRestriction_of_restrictionWeight_ne_zero hw
  exact mul_avgOn_zoom_le_adviceAvg hU hqk hvalid
    (fun Q => if P U (restrVars inst U p) Q then (1 : ℝ) else 0)
    (fun Q => by split <;> norm_num)

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The outer game's value is nonnegative** (compare `outerValue_le_one`). -/
theorem outerValue_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (q k : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    0 ≤ outerValue inst β q k s₁ s₂ := by
  classical
  simp only [outerValue, outerExp]
  refine Probability.avgOn_nonneg_of_nonneg _ _ fun U _ => ?_
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_nonneg fun p _ => ?_
  refine Probability.avgOn_nonneg_of_nonneg _ _ fun Q _ => ?_
  split <;> norm_num

open Grassmann
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Grassmann versus point advice, on values.**  `(1 - 2^q/2^k) · outerValue ≤ pointsValue`.
`outerAccepts` and `UniqueGames.KMS.OuterPoints.pointsAccepts` are the same predicate, so the
span-indexed strategies `UniqueGames.KMS.OuterPoints.spanAdviceStrategyFirst`/`Second` transport
`(s₁, s₂)` into the points model with no further loss
(`UniqueGames.KMS.OuterPoints.spanEventExp_le_pointsValue`). -/
theorem mul_outerValue_le_pointsValue
    {β : ℝ} {q k : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hqk : q ≤ k)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    (1 - (2 : ℝ) ^ q / 2 ^ k) * outerValue inst β q k s₁ s₂
      ≤ pointsValue inst β q k (spanAdviceStrategyFirst s₁) (spanAdviceStrategySecond s₂) := by
  classical
  have h1 := outerExp_mul_le_spanEventExp (inst := inst) (β := β) (q := q) (k := k) hβ0 hβ1 hqk
    (fun U V Q => outerAccepts inst U V (s₁ U Q) (s₂ V Q))
  have h2 := spanEventExp_le_pointsValue (inst := inst) (β := β) (q := q) (k := k) hβ0 hβ1 s₁ s₂
    (fun U V Q => outerAccepts inst U V (s₁ U Q) (s₂ V Q)) (fun _ _ _ h => h)
  exact h1.trans h2

/-! ## The legitimacy loss -/

/-- **The KMS legitimacy loss** `η = 241k(k-1)/(2|E|)`: the mass a uniformly random `k`-subset of
the equations of a *regular* instance puts outside the pairwise-legitimacy event
(`card_legitTuples_ge` in the unordered model,
`UniqueGames.KMS.OuterPoints.iid_uniform_legitImage_prob_ge_of_regular` in the
ordered/`FDist.iid` one).  This is DKKMS's `O(k²/|X|)` with the constant pinned by
`card_notExtends_le`.  It is the same quantity as `KMS.kmsLegitimacyLoss`. -/
noncomputable def legitimacyLoss (k m : ℕ) : ℝ :=
  241 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * (m : ℝ))

theorem legitimacyLoss_nonneg (k m : ℕ) : 0 ≤ legitimacyLoss k m := by
  unfold legitimacyLoss; positivity

/-- **The legitimacy loss is negligible once the instance is cubically large in `k`.**  This is
the quantitative form of DKKMS's "the instance is large relative to `k`" (H3 of
`UniqueGames/DKKMS/ERRATA.md` E2): `241k(k-1)/(2m) ≤ 241k²/(2k³) = 241/(2k)`, so `k ≥ 964/ε`
forces `η ≤ ε/8`.

The linear clause H4 (`482k ≤ (1-s)|E|`) does not suffice (it only bounds `η` by
`(1-s)(k-1)/4`), and neither does the quadratic `k² ≤ |X|`, which bounds `η` only by the
constant `241/2`.  The cube makes the loss vanish as `k → ∞`, and it is affordable in `lem_s`
because the source instance is quantified after `k`. -/
theorem legitimacyLoss_le_of_cube_le {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (hk1 : 1 ≤ k)
    (hk3 : k ^ 3 ≤ m) (hk : (964 : ℝ) / ε ≤ (k : ℝ)) :
    legitimacyLoss k m ≤ ε / 8 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hmR : (k : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hk3
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hmR
  have hsub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    have h : (k - 1 : ℕ) ≤ k := Nat.sub_le _ _
    exact_mod_cast h
  have hsub0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (964 : ℝ) ≤ ε * (k : ℝ) := by
    rw [div_le_iff₀ hε] at hk; linarith
  have h3 : (964 : ℝ) * (k : ℝ) ^ 2 ≤ ε * (k : ℝ) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
  have h4 : ε * (k : ℝ) ^ 3 ≤ ε * (m : ℝ) := by nlinarith
  have h1 : 241 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ 241 * (k : ℝ) ^ 2 := by nlinarith
  unfold legitimacyLoss
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Combining the two multiplicative losses.**  `hA` is the comparison of the two advice
models, `hB` the conditioned points bound, `hmass` the legitimacy mass.  The conclusion is stated
multiplicatively rather than as `ov ≤ (V + η)/((1-η)(1-δ))` so that it needs no `η < 1` side
condition: when `η ≥ 1` the left-hand side is nonpositive and the right-hand side nonnegative. -/
theorem legitLoss_combine {δ η ov pv V Pr : ℝ} (hδ : 0 ≤ 1 - δ) (hov : 0 ≤ ov)
    (hV0 : 0 ≤ V) (hPr : 0 < Pr)
    (hA : (1 - δ) * ov ≤ pv) (hB : pv ≤ (V + (1 - Pr)) / Pr) (hmass : 1 - η ≤ Pr) :
    (1 - η) * ((1 - δ) * ov) ≤ V + η := by
  have hX : 0 ≤ (1 - δ) * ov := mul_nonneg hδ hov
  have hpv0 : 0 ≤ pv := hX.trans hA
  have hB' : pv * Pr ≤ V + (1 - Pr) := (le_div_iff₀ hPr).1 hB
  rcases le_or_gt 0 (1 - η) with h | h
  · have h1 : (1 - η) * pv ≤ Pr * pv := mul_le_mul_of_nonneg_right hmass hpv0
    have h2 : (1 - η) * ((1 - δ) * ov) ≤ (1 - η) * pv := mul_le_mul_of_nonneg_left hA h
    nlinarith
  · have hle : (1 - η) * ((1 - δ) * ov) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hX
    linarith

/-! ## The outer block game -/

open Boolean Grassmann Probability Games.Rao
open Classical in
/-- **A block game with a uniform gap, for regular instances** (KMS Remark 3.2, plus the
comparison of the two advice models).  For fixed `s < 1` there is `0 < ε₀ ≤ 1` such that the
`outerBlockLen β q`-fold repetition of the base game has value at most `1 - ε₀`, and the outer
game is dominated by the `k`-fold repetition of the point game.
The game is `pointBaseProjectionGame`, with questions
`PointBaseRightQuestion ι q = Finset ι × (Fin q → Space ι)` and
`PointBaseLeftQuestion ι E q = E × (Fin q → Space ι)`.

The hypotheses include `0 < β ≤ 1`, `q < k`, regularity, the satisfaction bound, and
`241 * k ≤ |E|`.  The size condition gives legitimate tuples and the legitimacy-mass
estimate.  In the points model, advice on the disjoint coordinate sets of a legitimate tuple
factors across its equations; a shared Grassmann advice window is compared to this model
through the independent-point span identity.

Writing `η = legitimacyLoss k |E|`, the comparison keeps both losses:
`(1 - η) * ((1 - 2^q / 2^k) * outerValue) ≤ (G.parallelRepeat k).value + η`.
The factor `1 - 2^q / 2^k` bounds the loss from dependent advice lists, and `η` bounds the
loss from removing the legitimacy conditioning.  The multiplicative form requires no
assumption `η < 1`.

The condition `q < k` gives `2^q / 2^k ≤ 1/2`.  Making `|E|` large relative to `k²` controls
`η`; making `k` large relative to fixed `q` also controls the advice-list loss. -/
theorem exists_outerBlockGame_of_isRegular (s : ℝ) (hs1 : s < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
        [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
        (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 < β → β ≤ 1 → q < k →
        inst.IsRegular → (∀ x : Space ι, inst.satFrac x ≤ s) →
        241 * k ≤ Fintype.card E →
        ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
          (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
          ∃ G : ProjectionGame (PointBaseRightQuestion ι q) (PointBaseLeftQuestion ι E q)
              (Space ι) (Space ι),
            (G.parallelRepeat (outerBlockLen β q)).value ≤ 1 - ε₀ ∧
            (1 - legitimacyLoss k (Fintype.card E))
                * ((1 - (2 : ℝ) ^ q / 2 ^ k) * outerValue inst β q k s₁ s₂)
              ≤ (G.parallelRepeat k).value + legitimacyLoss k (Fintype.card E) := by
  refine ⟨min 1 ((1 - s) / 6), lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
  intro ι E _ _ _ _ _ _ inst β q k hβpos hβ1 hqk hreg hsat hsmall s₁ s₂
  have hβ0 : (0 : ℝ) ≤ β := hβpos.le
  have hk1 : 1 ≤ k := by omega
  have hcardE : 0 < Fintype.card E := by omega
  have : Nonempty E := Fintype.card_pos_iff.1 hcardE
  refine ⟨pointBaseProjectionGame inst β q hβ0 hβ1, ?_, ?_⟩
  · -- the gap: KMS's single-coordinate rejection, diluted over a block of length `⌈2^q/β⌉ + 1`
    have hgap := pointBaseGame_parallelRepeat_value_le_outerBlockLen_gap hs1 hβ0 hβ1 hβpos
      inst q hsat
    rw [← pointBaseGame_parallelRepeat_value_eq_projection inst β q (outerBlockLen β q) hβ0 hβ1]
    have hmin : min 1 ((1 - s) / 6) ≤ (1 - s) / 6 := min_le_right _ _
    linarith
  · -- the domination: compare the two advice models, then remove the legitimacy conditioning
    have hne : (legitTuples inst k).Nonempty := legitTuples_nonempty_of_isRegular hreg k hsmall
    have hsmallR : (241 : ℝ) * (k : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast hsmall
    have hmass := iid_uniform_legitImage_prob_ge_of_regular (inst := inst) (k := k) hreg hsmallR
    have hLnn := iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty (inst := inst) (k := k) hne
    have hLpos : 0 < (FDist.iid (FDist.uniform E) k).prob
        (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
      unfold FDist.prob
      exact_mod_cast (pos_iff_ne_zero.mpr hLnn)
    have hupper := pointsValue_le_repeatedGame_value_conditioned inst β q k hβ0 hβ1 hne
      (spanAdviceStrategyFirst s₁) (spanAdviceStrategySecond s₂)
    rw [pointBaseGame_parallelRepeat_value_eq_projection inst β q k hβ0 hβ1] at hupper
    have hA := mul_outerValue_le_pointsValue (inst := inst) hβ0 hβ1 hqk.le s₁ s₂
    have hδ : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ q / 2 ^ k := by
      have hle : (2 : ℝ) ^ q ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hqk.le
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      rw [sub_nonneg, div_le_one h2]
      exact hle
    have hov := outerValue_nonneg (inst := inst) hβ0 hβ1 q k s₁ s₂
    have hV0 : 0 ≤ ((pointBaseProjectionGame inst β q hβ0 hβ1).parallelRepeat k).value :=
      ProjectionGame.value_nonneg _
    exact legitLoss_combine hδ hov hV0 hLpos hA hupper (by simpa [legitimacyLoss] using hmass)

/-- **A block game with a uniform gap** (KMS Remark 3.2, plus the comparison of the two advice
models), stated with the regularity hypothesis `inst.IsRegular`.

The same statement without regularity is false (`exists_outerBlockGame_counterexample`).  This
is `exists_outerBlockGame_of_isRegular`, under the name that `outer_soundness_core` uses.

See `exists_outerBlockGame_of_isRegular` for why the game lives over the KMS points-model question
types and why the domination bound has two multiplicative losses. -/
theorem exists_outerBlockGame (s : ℝ) (hs1 : s < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
        [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
        (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 < β → β ≤ 1 → q < k →
        inst.IsRegular → (∀ x : Space ι, inst.satFrac x ≤ s) →
        241 * k ≤ Fintype.card E →
        ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
          (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
          ∃ G : ProjectionGame (PointBaseRightQuestion ι q) (PointBaseLeftQuestion ι E q)
              (Space ι) (Space ι),
            (G.parallelRepeat (outerBlockLen β q)).value ≤ 1 - ε₀ ∧
            (1 - legitimacyLoss k (Fintype.card E))
                * ((1 - (2 : ℝ) ^ q / 2 ^ k) * outerValue inst β q k s₁ s₂)
              ≤ (G.parallelRepeat k).value + legitimacyLoss k (Fintype.card E) :=
  exists_outerBlockGame_of_isRegular s hs1

/-! ## Composition with Rao's parallel repetition theorem -/

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **H4 implies the greedy threshold.**  `satFrac` is a nonnegative ratio, so `hs` forces
`0 ≤ s`, hence `482k ≤ (1-s)|E| ≤ |E|`, and in particular `241k ≤ |E|`.  This is the arithmetic
of `legitTuples_nonempty_of_size_clause`, stated separately because `exists_outerBlockGame` asks
for the threshold itself rather than for the nonemptiness it implies. -/
theorem greedy_threshold_of_size_clause {s : ℝ} {k : ℕ}
    (hs : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * (Fintype.card E : ℝ)) :
    241 * k ≤ Fintype.card E := by
  have hs0 : (0 : ℝ) ≤ s := le_trans (satFrac_nonneg inst 0) (hs 0)
  have hEnn : (0 : ℝ) ≤ (Fintype.card E : ℝ) := Nat.cast_nonneg _
  have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hR : (241 : ℝ) * k ≤ (Fintype.card E : ℝ) := by nlinarith
  exact_mod_cast hR

/-- **The final absorption of the two losses.**  `ov ≤ 1`, `0 ≤ ov`, `δ ≤ 1/2` and `0 ≤ η` turn
the multiplicative domination bound into the additive `ov ≤ 4(v + η)`: either `η ≥ 1/2`, in which
case `ov ≤ 1 ≤ 2η` already, or `(1-η)(1-δ) ≥ 1/4`. -/
theorem le_four_mul_of_mul_le {δ η ov v : ℝ} (hov0 : 0 ≤ ov) (hov1 : ov ≤ 1)
    (hδ : δ ≤ 1 / 2) (hv0 : 0 ≤ v)
    (h : (1 - η) * ((1 - δ) * ov) ≤ v + η) :
    ov ≤ 4 * (v + η) := by
  rcases le_or_gt (1 / 2 : ℝ) η with hbig | hsmall
  · nlinarith
  · have h1 : (1 / 2 : ℝ) ≤ 1 - η := by linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
    have hd0 : (0 : ℝ) ≤ 1 - δ := by linarith
    have h3 : (1 / 2 : ℝ) * ov ≤ (1 - δ) * ov := by nlinarith
    have hnn : (0 : ℝ) ≤ (1 - δ) * ov := mul_nonneg hd0 hov0
    have h4 : (1 / 2 : ℝ) * ((1 - δ) * ov) ≤ (1 - η) * ((1 - δ) * ov) := by nlinarith
    nlinarith

/-- **Soundness of the outer PCP, uniform in the ambient types.**  This is the common core of
`outer_soundness` and `outer_soundness_bundled`: its `c` is produced before `ι` and `E`, which is
the uniformity the bundled form needs and which `outer_soundness` cannot provide (its `ι`, `E` are
section variables bound outside the `∃ c`).  Both corollaries are then direct instantiations;
Rao's constant `raoTheorem4Alpha` is likewise a numeral fixed before its type binders.

The proof splits at `βk/2^q = 6`: below it the single-coordinate rejection bound of KMS
suffices (`1 - a·x ≤ exp(-a·x)`), above it the `⌊k/⌈2^q/β⌉⌋` whole blocks of KMS Remark 3.2 are
fed to Rao's theorem.  `q < k` is a hypothesis (see `UniqueGames/DKKMS/ERRATA.md` E2).

## The legitimacy loss in the conclusion

The domination bound of `exists_outerBlockGame` has the two multiplicative losses of the advice
comparison and of removing the legitimacy conditioning.  Neither can be absorbed into `c`:
`1 - 2^q/2^k ≥ 1/2` and (in the useful range) `1 - η ≥ 1/2` cost a factor `4`, and a factor
cannot be traded for a rate at `x = βk/2^q` bounded away from `∞`.  So the conclusion is the
DKKMS/KMS one with its error term visible, `outerValue ≤ 4·(exp(-cβk/exp q) + η)`,
`η = 241k(k-1)/(2|E|)`, the paper's own `2^{-Ω(βk/2^q)} + O(k²/|X|)`.  The `c` is halved
relative to a loss-free bound (`α ε₀²/24` instead of `α ε₀²/12`) so that the block bound reads
`exp(-2cx)`, leaving `exp(-cx)` of room for the factor `4`; the small regime is unaffected
because there the bound is `1 - a·min(1,x) ≤ exp(-cx) ≤ 4(exp(-cx) + η)`.

The instance-size clause `482k ≤ (1-s)|E|` (H4, `UniqueGames/DKKMS/ERRATA.md` E2) is used in both
regimes: in the small regime by `outerValue_le_one_sub_linear`, and in the block regime by
`greedy_threshold_of_size_clause`, which turns it into the `241k ≤ |E|` hypothesis of
`exists_outerBlockGame`. -/
theorem outer_soundness_core (s : ℝ) (hs1 : s < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
        [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
        (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 ≤ β → β ≤ 1 → q < k →
        inst.IsRegular → (∀ x : Space ι, inst.satFrac x ≤ s) →
        (482 : ℝ) * k ≤ (1 - s) * Fintype.card E →
        ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
          (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
          outerValue inst β q k s₁ s₂
            ≤ 4 * (Real.exp (-(c * β * k) / Real.exp q)
                + legitimacyLoss k (Fintype.card E)) := by
  obtain ⟨a, ha0, ha1, hsmall⟩ := outerValue_le_one_sub_linear s hs1
  obtain ⟨ε₀, hε0, hε1, hblock⟩ := exists_outerBlockGame s hs1
  have hα := raoTheorem4RealAlpha_pos
  refine ⟨min (a / 6) (raoTheorem4RealAlpha * ε₀ ^ 2 / 24), lt_min (by linarith) (by positivity),
    ?_⟩
  intro ι E _ _ _ _ _ _ inst β q k h0 h1 hqk hreg hs hsize s₁ s₂
  set c : ℝ := min (a / 6) (raoTheorem4RealAlpha * ε₀ ^ 2 / 24) with hc
  have hcpos : 0 < c := lt_min (by linarith) (by positivity)
  set x : ℝ := β * k / 2 ^ q with hx
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have hxnn : 0 ≤ x := div_nonneg (by positivity) h2q.le
  have hη0 : 0 ≤ legitimacyLoss k (Fintype.card E) := legitimacyLoss_nonneg _ _
  -- Replace the right-hand side by `exp (-(c * x))`, using `2 ^ q ≤ exp q`.
  have hstep : Real.exp (-(c * x)) ≤ Real.exp (-(c * β * k) / Real.exp q) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    have hnn : 0 ≤ c * β * (k : ℝ) := by positivity
    have hle : c * β * (k : ℝ) / Real.exp q ≤ c * β * (k : ℝ) / 2 ^ q := by
      gcongr
      exact two_pow_le_exp q
    have hdiv : c * β * (k : ℝ) / Real.exp q ≤ c * x := by
      refine hle.trans (le_of_eq ?_)
      rw [hx]; ring
    linarith
  have hgoal : outerValue inst β q k s₁ s₂
      ≤ 4 * (Real.exp (-(c * x)) + legitimacyLoss k (Fintype.card E)) := by
    rcases lt_or_ge x 6 with hlt | hge
    · -- small regime: the single-coordinate rejection probability of KMS
      have h := hsmall inst β q k h0 h1 hqk hreg hs hsize s₁ s₂
      have hmin6 : x / 6 ≤ min 1 x := le_min (by linarith) (by linarith)
      have hexp : 1 - a * min 1 x ≤ Real.exp (-(a * min 1 x)) := by
        have := Real.add_one_le_exp (-(a * min 1 x)); linarith
      have hmono : Real.exp (-(a * min 1 x)) ≤ Real.exp (-(c * x)) := by
        apply Real.exp_le_exp.mpr
        have hca : c ≤ a / 6 := min_le_left _ _
        nlinarith
      have hpos := Real.exp_pos (-(c * x))
      linarith
    · -- block regime: Rao's theorem applied to the `⌊k / ⌈2^q/β⌉⌋` blocks of constant gap `ε₀`
      have hβpos : 0 < β := by
        rcases h0.lt_or_eq with h | h
        · exact h
        · exfalso; rw [hx, ← h] at hge; simp at hge; linarith
      have hnat : 241 * k ≤ Fintype.card E := greedy_threshold_of_size_clause hs hsize
      obtain ⟨G, hgap, hdom⟩ := hblock inst β q k hβpos h1 hqk hreg hs hnat s₁ s₂
      have hbg := parallelRepeat_value_le_exp_of_block_gap G hε0 hε1 hgap k
      -- the block bound, in the form `exp (-(2 c x))`
      have hbg2 : (G.parallelRepeat k).value ≤ Real.exp (-(c * x)) * Real.exp (-(c * x)) := by
        refine hbg.trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hr : x / 6 ≤ ((k / outerBlockLen β q : ℕ) : ℝ) :=
          outerBlockLen_div_lower hβpos h1 q k (by rw [hx] at hge; exact hge)
        have hccl : c ≤ raoTheorem4RealAlpha * ε₀ ^ 2 / 24 := min_le_right _ _
        nlinarith [hα, sq_nonneg ε₀]
      have hexp1 : Real.exp (-(c * x)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      have hexppos := Real.exp_pos (-(c * x))
      have hv0 : (0 : ℝ) ≤ (G.parallelRepeat k).value := ProjectionGame.value_nonneg _
      have hvle : (G.parallelRepeat k).value ≤ Real.exp (-(c * x)) := by nlinarith
      have hδ2 : (2 : ℝ) ^ q / 2 ^ k ≤ 1 / 2 := by
        have hle : (2 : ℝ) ^ (q + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [pow_succ] at hle
        linarith
      have hδ0 : (0 : ℝ) ≤ (2 : ℝ) ^ q / 2 ^ k := by positivity
      have hov0 := outerValue_nonneg (inst := inst) h0 h1 q k s₁ s₂
      have hov1 := outerValue_le_one (inst := inst) h0 h1 q k s₁ s₂
      have hdom' : (1 - legitimacyLoss k (Fintype.card E))
          * ((1 - (2 : ℝ) ^ q / 2 ^ k) * outerValue inst β q k s₁ s₂)
            ≤ Real.exp (-(c * x)) + legitimacyLoss k (Fintype.card E) := by
        linarith
      exact le_four_mul_of_mul_le hov0 hov1 hδ2 hexppos.le hdom'
  refine hgoal.trans ?_
  have : (0 : ℝ) ≤ 4 := by norm_num
  nlinarith [hstep]

/-- **Soundness of the outer PCP** (DKKMS Lemma (Soundness of outer PCP), from KMS Section 3.4)
for a regular instance.  For fixed `s < 1`, there is `c > 0` such that, under `0 ≤ β ≤ 1`,
`q < k`, the satisfaction bound `satFrac ≤ s`, and `482 * k ≤ (1-s) * |E|`, every strategy pair
has value at most `4 * (exp(-c * β * k / exp(q)) + 241k(k-1)/(2|E|))`.
The constant precedes the instance and the parameters `β`, `q`, and `k`.

Each hypothesis excludes a different counterexample.  At `q = k = 2`, the advice window can
reveal the restricted-variable space (`outerValue_le_exp_of_dim_le_counterexample`).
Without regularity, legitimacy conditioning can hide all unsatisfied equations, as shown
by `outerValue_le_one_sub_linear_counterexample` on `ceInst` at `β = 1`, `q = 1`, `k = 2`.
Without `s < 1`, satisfiable instances admit value-one strategies, so no exponential
rejection estimate holds.  Outside `β ∈ [0,1]`, the weights `1-β` and `β/3` are signed, and the
averaging expression need not be a probability or have value at most one.

The additive legitimacy term is the mass removed by conditioning on legitimate tuples.  It is
controlled by instance size, separately from the exponential rate.  The linear size premise
gives the rejection estimate; making the error small requires control of `k²/|E|`.

The proof specializes `outer_soundness_core`, which composes the rejection bound, the
point-advice block game and model comparison, and `rao_parallelRepeat_value_le_exp`. -/
theorem outer_soundness (s : ℝ) (hs1 : s < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 ≤ β → β ≤ 1 → q < k →
      inst.IsRegular → (∀ x : Space ι, inst.satFrac x ≤ s) →
      (482 : ℝ) * k ≤ (1 - s) * Fintype.card E →
      ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
        (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
        outerValue inst β q k s₁ s₂
          ≤ 4 * (Real.exp (-(c * β * k) / Real.exp q)
              + legitimacyLoss k (Fintype.card E)) := by
  obtain ⟨c, hc, h⟩ := outer_soundness_core s hs1
  exact ⟨c, hc, fun inst β q k h0 h1 hqk hreg hs hsize s₁ s₂ =>
    h inst β q k h0 h1 hqk hreg hs hsize s₁ s₂⟩

/-- **Soundness of the outer PCP, with a constant uniform over bundled instances.**  As
`outer_soundness`, for every `I : BundledThreeLin`.

Here `c > 0` is chosen before the instance, hence before its ambient variable and equation
types.  In `outer_soundness`, those types are fixed section parameters, and moving its
existential quantifier outside the type binders would not give this stronger uniformity; both
results instead specialize `outer_soundness_core`, whose constant precedes all types.  This order
lets the proof of `lem_s` choose its target `β * k` before choosing an instance.

The hypotheses keep `0 ≤ β ≤ 1`, `q < k`, regularity and the satisfaction bound.
`BundledThreeLin.regular` gives regularity for a bundled instance.  The linear size clause
`482 * k ≤ (1-s) * I.m` is separate from control of the error `legitimacyLoss k I.m`.
The former follows from the squared-size regime and a large enough lower bound on `k`
via `size_clause_of_sq_le_card`; the latter uses control of the quadratic ratio `k²/I.m`. -/
theorem outer_soundness_bundled (s : ℝ) (hs1 : s < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : BundledThreeLin) (β : ℝ) (q k : ℕ), 0 ≤ β → β ≤ 1 → q < k →
      I.inst.IsRegular → (∀ x : Space (Fin I.n), I.inst.satFrac x ≤ s) →
      (482 : ℝ) * k ≤ (1 - s) * Fintype.card (Fin I.m) →
      ∀ (s₁ : Finset (Fin I.m) → GrVertex q (Space (Fin I.n)) → Space (Fin I.n))
        (s₂ : Finset (Fin I.n) → GrVertex q (Space (Fin I.n)) → Space (Fin I.n)),
        outerValue I.inst β q k s₁ s₂
          ≤ 4 * (Real.exp (-(c * β * k) / Real.exp q)
              + legitimacyLoss k (Fintype.card (Fin I.m))) := by
  obtain ⟨c, hc, h⟩ := outer_soundness_core s hs1
  exact ⟨c, hc, fun I β q k h0 h1 hqk hreg hs hsize s₁ s₂ =>
    h I.inst β q k h0 h1 hqk hreg hs hsize s₁ s₂⟩

end ThreeLin

end UniqueGames.DKKMS
