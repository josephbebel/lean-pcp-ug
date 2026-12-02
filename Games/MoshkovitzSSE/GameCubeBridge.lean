import Games.MoshkovitzSSE.TakeItOrLeaveIt
import Games.MoshkovitzSSE.NoisyCube.Kernel
import Games.MoshkovitzSSE.ProductPushforward

/-!
# The label-coordinate marginal of the take-it-or-leave-it game *is* a noisy hypercube

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn. The results
here are part of entry E14 of the component's `Games/MoshkovitzSSE/ERRATA.md`.

The module `Games.MoshkovitzSSE.NoisyCube.Boundary` refutes the published take-it-or-leave-it
completeness bound *for the label graph*, the `(1−δ)`-noisy hypercube `{0,1}^l`.  The module
`Games.MoshkovitzSSE.TakeItOrLeaveIt` models the *game*, whose sample space is much bigger: a
coordinate carries an edge of `G`, a suggested label and a noise bit, and the two provers receive
tuples in `Fin l → V × Bool`, which also record the vertex tuple of `G^{⊗l}` and (through the
constraint) the edge twists.

This file relates the two models.  Write

* `sugBit L (v, σ) = σ ⊕ L v`, the bit "this suggestion disagrees with the fixed labeling";
* `labelOf L s = (i ↦ sugBit L (s i))`, the induced point of the cube `{0,1}^l`.

Then `labelOf L` maps the first prover's tuple to `X` and the second prover's tuple to `Y`, and
the main theorem `game_expectation_eq_pairExp` says that `(X, Y)` is exactly a `ρ`-correlated
pair on `{0,1}^l`, with

`ρ = 1 − 2·flipProb`,  `flipProb = val·ε + (1 − val)·(1 − ε)`,

where `val = valueOf L` is the value of the fixed labeling and `ε` is the per-coordinate flip
probability of the noise (`ε = δ/2` in the paper's resampling model; see the module docstring of
`Games.MoshkovitzSSE.TakeItOrLeaveIt`).  The identification needs no hypothesis: it holds for
every Boolean unique game, every labeling and every noise level.  When `L` is a *perfect*
labeling (`valueOf L = 1`, the completeness setting of the paper) this is `ρ = 1 − 2ε = 1 − δ`,
the manuscript's own label graph.

## Why this is an identification and not an assumption

The content is the deterministic per-coordinate computation `leftBit ⊕ rightBit = noise ⊕ badEdge`
(`xor_bits_eq`, the Boolean form of `leftDiffers_iff_rightDiffers_of_not_coordBad`), together with
the fact that the suggested label `σ` is uniform and independent of the edge and the noise, which
makes `X` uniform and the flip pattern `X ⊕ Y` independent of `X`. The rest is the coordinatewise
pushforward of a product weight (`Games.MoshkovitzSSE.sum_prod_comp`) and the explicit flip kernel
of `Boolean.Cube.Tρ` (`Games.MoshkovitzSSE.NoisyCube.Tρ_eq_flipKern`).

## Consequences

* `takenMeasure_labelPullback`: the game's `γ` is the cube measure of the label set;
* `disagreement_labelPullback`: the game's completeness error is the cube's relative boundary;
* `ballTaken_eq_labelPullback`: the manuscript's Hamming-ball strategy *is* a pullback, so the
  refutation applies to the strategy the manuscript uses;
* `game_published_bound_forces_large_constant` and
  `game_paper_parameters_refute_published_bound`: the game-level refutation.
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {V : Type*} [Fintype V]

/-! ## The label bit of a suggestion -/

/-- The label bit of a suggestion `(v, σ)` relative to the fixed labeling `L`: `true` exactly when
the suggested label disagrees with `L v`. -/
def sugBit (L : V → Bool) (s : V × Bool) : Bool := xor s.2 (L s.1)

omit [Fintype V] in
lemma sugBit_eq_true_iff (L : V → Bool) (s : V × Bool) :
    sugBit L s = true ↔ s.2 ≠ L s.1 := by
  unfold sugBit
  cases s.2 <;> cases L s.1 <;> simp

/-- The point of the cube `{0,1}^l` recorded by an `l`-tuple of suggestions. -/
def labelOf (L : V → Bool) {l : ℕ} (s : Fin l → V × Bool) : Boolean.Cube.Ω (Fin l) :=
  fun i => sugBit L (s i)

/-- The pullback of a set of label patterns to a set of suggestion tuples: the strategies of the
form "take iff the label pattern lies in `A`". -/
def labelPullback (L : V → Bool) {l : ℕ} (A : Finset (Boolean.Cube.Ω (Fin l)))
    (s : Fin l → V × Bool) : Prop := labelOf L s ∈ A

instance (L : V → Bool) {l : ℕ} (A : Finset (Boolean.Cube.Ω (Fin l))) :
    DecidablePred (labelPullback L A) := by
  intro s; unfold labelPullback; infer_instance

/-! ## Per-coordinate label bits -/

variable (G : BoolUniqueGame V) (L : V → Bool)

/-- The first prover's label bit in this coordinate. -/
def leftBit (L : V → Bool) (c : Coord V) : Bool := sugBit L (leftSug c)

/-- The second prover's label bit in this coordinate. -/
def rightBit (G : BoolUniqueGame V) (L : V → Bool) (c : Coord V) : Bool :=
  sugBit L (rightSug G c)

/-- The edge is "bad" for `L`: its constraint is violated by the fixed labeling.  As a Boolean,
`badEdge e = twist e ⊕ L e.1 ⊕ L e.2`. -/
def badEdge (G : BoolUniqueGame V) (L : V → Bool) (e : V × V) : Bool :=
  xor (G.twist e) (xor (L e.1) (L e.2))

lemma badEdge_eq_false_iff (e : V × V) :
    badEdge G L e = false ↔ G.accepts L e := by
  unfold badEdge BoolUniqueGame.accepts BoolUniqueGame.pi
  cases G.twist e <;> cases L e.1 <;> cases L e.2 <;> simp

omit [Fintype V] in
lemma leftBit_eq_true_iff (c : Coord V) : leftBit L c = true ↔ leftDiffers L c :=
  sugBit_eq_true_iff L (leftSug c)

lemma rightBit_eq_true_iff (c : Coord V) : rightBit G L c = true ↔ rightDiffers G L c :=
  sugBit_eq_true_iff L (rightSug G c)

/-- **The per-coordinate identity, in Boolean form.**  The two provers' label bits differ exactly
when either the coordinate's noise fired or its base edge rejects `L`, but not both.  (This is
`leftDiffers_iff_rightDiffers_of_not_coordBad` sharpened from an implication to an identity.) -/
lemma xor_bits_eq (c : Coord V) :
    xor (leftBit L c) (rightBit G L c) = xor (cNoise c) (badEdge G L (cEdge c)) := by
  unfold leftBit rightBit badEdge sugBit leftSug rightSug rightLabel BoolUniqueGame.pi
  cases cNoise c <;> cases cSug c <;> cases G.twist (cEdge c) <;>
    cases L (cEdge c).1 <;> cases L (cEdge c).2 <;> simp

/-- The pair of label data contributed by one coordinate: the first prover's bit, and the flip
bit relating it to the second prover's. -/
def coordLabel (G : BoolUniqueGame V) (L : V → Bool) (c : Coord V) : Bool × Bool :=
  (leftBit L c, xor (cNoise c) (badEdge G L (cEdge c)))

lemma coordLabel_apply (e : V × V) (σ n : Bool) :
    coordLabel G L ((e, σ, n) : Coord V) = (xor σ (L e.1), xor n (badEdge G L e)) := rfl

/-! ## The flip probability of one coordinate -/

variable (ε : NNReal) (hε : ε ≤ 1)

/-- The probability that one coordinate flips the label bit: its noise fires *or* its base edge
rejects the fixed labeling, but not both.  For a perfect labeling (`valueOf L = 1`) this is `ε`;
in the paper's resampling parameterization, `ε = δ/2` and `1 − 2·flipProb = 1 − δ`. -/
def flipProb (G : BoolUniqueGame V) (L : V → Bool) (ε : NNReal) : ℝ :=
  G.valueOf L * (ε : ℝ) + (1 - G.valueOf L) * (1 - (ε : ℝ))

lemma flipProb_of_value_one (hval : G.valueOf L = 1) :
    flipProb G L ε = (ε : ℝ) := by
  unfold flipProb
  rw [hval]; ring

/-- The correlation of the induced label pair. -/
def labelRho (G : BoolUniqueGame V) (L : V → Bool) (ε : NNReal) : ℝ :=
  1 - 2 * flipProb G L ε

lemma labelRho_of_value_one (hval : G.valueOf L = 1) :
    labelRho G L ε = 1 - 2 * (ε : ℝ) := by
  unfold labelRho
  rw [flipProb_of_value_one G L ε hval]

/-! ## The point masses of one coordinate -/

lemma coordDist_apply (e : V × V) (σ n : Bool) :
    (((coordDist G ε hε).p ((e, σ, n) : Coord V)) : ℝ)
      = (G.edges.p e : ℝ) * ((1 / 2) * (if n = true then (ε : ℝ) else 1 - (ε : ℝ))) := by
  classical
  unfold coordDist
  rw [FDist.prod_apply, FDist.prod_apply]
  have hb : (((bern ε hε).p n) : ℝ) = if n = true then (ε : ℝ) else 1 - (ε : ℝ) := by
    cases n
    · simp [bern, NNReal.coe_sub hε]
    · simp [bern]
  have hu : (((FDist.uniform Bool).p σ) : ℝ) = 1 / 2 := by
    simp [FDist.uniform_apply]
  push_cast
  rw [hb, hu]

/-! ## The fibre sums of the per-coordinate label map -/

/-- The `coordLabel`-fibre sum, before evaluating the edge average. -/
lemma fibreSum_coordLabel_eq_sum (b f : Bool) :
    fibreSum (fun c : Coord V => (((coordDist G ε hε).p c) : ℝ)) (coordLabel G L) (b, f)
      = ∑ e : V × V, (G.edges.p e : ℝ)
          * ((1 / 2) * (if xor f (badEdge G L e) = true then (ε : ℝ) else 1 - (ε : ℝ))) := by
  classical
  unfold fibreSum
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases hb : b <;> cases hf : f <;> cases hL : L e.1 <;> cases hbad : badEdge G L e <;>
    simp [coordLabel_apply, coordDist_apply G ε hε, hL, hbad]

/-- The edge average of the fibre sum: `Pr[flip] = val·ε + (1 − val)·(1 − ε)`. -/
lemma sum_edges_flip (f : Bool) :
    ∑ e : V × V, (G.edges.p e : ℝ)
        * ((1 / 2) * (if xor f (badEdge G L e) = true then (ε : ℝ) else 1 - (ε : ℝ)))
      = (1 / 2) * (if f = true then flipProb G L ε else 1 - flipProb G L ε) := by
  classical
  have hval : G.valueOf L = ∑ e : V × V, if G.accepts L e then (G.edges.p e : ℝ) else 0 := by
    unfold BoolUniqueGame.valueOf
    exact prob_eq_sum G.edges (G.accepts L)
  have hmass : ∑ e : V × V, (G.edges.p e : ℝ) = 1 := by
    have := G.edges.mass_one
    exact_mod_cast congrArg (fun t : NNReal => (t : ℝ)) this
  have hrej : (1 : ℝ) - G.valueOf L
      = ∑ e : V × V, if G.accepts L e then 0 else (G.edges.p e : ℝ) := by
    rw [hval, ← hmass, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.accepts L e <;> simp [h]
  have hsplit : ∀ e : V × V,
      (G.edges.p e : ℝ)
          * ((1 / 2) * (if xor f (badEdge G L e) = true then (ε : ℝ) else 1 - (ε : ℝ)))
        = (1 / 2) * ((if G.accepts L e then (G.edges.p e : ℝ) else 0)
              * (if f = true then (ε : ℝ) else 1 - (ε : ℝ))
            + (if G.accepts L e then 0 else (G.edges.p e : ℝ))
              * (if f = true then 1 - (ε : ℝ) else (ε : ℝ))) := by
    intro e
    by_cases hacc : G.accepts L e
    · have hbad : badEdge G L e = false := (badEdge_eq_false_iff G L e).mpr hacc
      cases hf : f
      all_goals simp [hacc, hbad]
      all_goals ring
    · have hbad : badEdge G L e = true := by
        have := (badEdge_eq_false_iff G L e)
        cases hb : badEdge G L e
        · exact absurd (this.mp hb) hacc
        · rfl
      cases hf : f
      all_goals simp [hacc, hbad]
      all_goals ring
  rw [Finset.sum_congr rfl (fun e _ => hsplit e), ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← hval, ← hrej]
  unfold flipProb
  cases hf : f
  all_goals simp
  all_goals ring

/-- **The fibre sums of `coordLabel`.**  The first prover's bit is uniform, and the flip bit is
independent of it with probability `flipProb`. -/
lemma fibreSum_coordLabel (b f : Bool) :
    fibreSum (fun c : Coord V => (((coordDist G ε hε).p c) : ℝ)) (coordLabel G L) (b, f)
      = (1 / 2) * (if f = true then flipProb G L ε else 1 - flipProb G L ε) := by
  rw [fibreSum_coordLabel_eq_sum G L ε hε b f, sum_edges_flip G L ε f]

/-! ## The product of fibre sums is the flip kernel -/

open Probability
open Games.MoshkovitzSSE.NoisyCube in
lemma prod_fibreSum_eq (l : ℕ) (x z : Boolean.Cube.Ω (Fin l)) :
    (∏ i : Fin l, fibreSum (fun c : Coord V => (((coordDist G ε hε).p c) : ℝ))
        (coordLabel G L) ((x i, z i) : Bool × Bool))
      = (1 / 2 : ℝ) ^ l * flipKern (labelRho G L ε) z := by
  classical
  have hstep : ∀ i : Fin l,
      fibreSum (fun c : Coord V => (((coordDist G ε hε).p c) : ℝ))
          (coordLabel G L) ((x i, z i) : Bool × Bool)
        = (1 / 2 : ℝ)
          * (if z i = true then (1 - labelRho G L ε) / 2 else (1 + labelRho G L ε) / 2) := by
    intro i
    rw [fibreSum_coordLabel G L ε hε (x i) (z i)]
    unfold labelRho
    cases hz : z i
    all_goals norm_num
    all_goals ring
  rw [Finset.prod_congr rfl (fun i _ => hstep i), Finset.prod_mul_distrib]
  unfold flipKern
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## The master identity -/

/-- The expectation of a function of the two provers' *label patterns*, under the verifier's own
randomness. -/
def gameExp (G : BoolUniqueGame V) (L : V → Bool) (ε : NNReal) (hε : ε ≤ 1) {l : ℕ}
    (F : Boolean.Cube.Ω (Fin l) → Boolean.Cube.Ω (Fin l) → ℝ) : ℝ :=
  ∑ ω : Fin l → Coord V, (((FDist.iid (coordDist G ε hε) l).p ω) : ℝ)
    * F (fun i => leftBit L (ω i)) (fun i => rightBit G L (ω i))

open Games.MoshkovitzSSE.NoisyCube in
/-- The cube-level functional attached to `F`: read the first prover's pattern off the first
components and the second prover's pattern off the XOR with the second components. -/
def pairFun {l : ℕ} (F : Boolean.Cube.Ω (Fin l) → Boolean.Cube.Ω (Fin l) → ℝ)
    (u : Fin l → Bool × Bool) : ℝ :=
  F (fun i => (u i).1) (xorPt (fun i => (u i).1) (fun i => (u i).2))

open Games.MoshkovitzSSE.NoisyCube in
lemma pairFun_pair {l : ℕ} (F : Boolean.Cube.Ω (Fin l) → Boolean.Cube.Ω (Fin l) → ℝ)
    (x z : Boolean.Cube.Ω (Fin l)) :
    pairFun F (fun i => (x i, z i)) = F x (xorPt x z) := rfl

lemma sum_pair_reindex {l : ℕ} (g : (Fin l → Bool × Bool) → ℝ) :
    ∑ u : Fin l → Bool × Bool, g u
      = ∑ x : Boolean.Cube.Ω (Fin l), ∑ z : Boolean.Cube.Ω (Fin l), g (fun i => (x i, z i)) := by
  classical
  have hprod : (∑ p : Boolean.Cube.Ω (Fin l) × Boolean.Cube.Ω (Fin l), g (fun i => (p.1 i, p.2 i)))
      = ∑ x : Boolean.Cube.Ω (Fin l), ∑ z : Boolean.Cube.Ω (Fin l), g (fun i => (x i, z i)) :=
    Fintype.sum_prod_type (fun p : Boolean.Cube.Ω (Fin l) × Boolean.Cube.Ω (Fin l) => g (fun i => (p.1 i, p.2 i)))
  rw [← hprod]
  exact Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin l) (fun _ => Bool) (fun _ => Bool)) _ _ fun _ => rfl

open Games.MoshkovitzSSE.NoisyCube in
/-- Reading the second prover's label pattern off the per-coordinate label data. -/
lemma pairFun_coordLabel {l : ℕ} (F : Boolean.Cube.Ω (Fin l) → Boolean.Cube.Ω (Fin l) → ℝ)
    (ω : Fin l → Coord V) :
    pairFun F (fun i => coordLabel G L (ω i))
      = F (fun i => leftBit L (ω i)) (fun i => rightBit G L (ω i)) := by
  have h2 : xorPt (fun i => (coordLabel G L (ω i)).1) (fun i => (coordLabel G L (ω i)).2)
      = (fun i => rightBit G L (ω i)) := by
    funext i
    have h := xor_bits_eq G L (ω i)
    show xor (leftBit L (ω i)) (xor (cNoise (ω i)) (badEdge G L (cEdge (ω i))))
        = rightBit G L (ω i)
    rw [← h]
    cases leftBit L (ω i) <;> cases rightBit G L (ω i) <;> simp
  unfold pairFun
  rw [h2]
  rfl

open Probability
open Games.MoshkovitzSSE.NoisyCube in
/-- **The modelling identification.**

The pair of *label patterns* produced by the take-it-or-leave-it verifier is exactly a
`ρ`-correlated pair on the cube `{0,1}^l`, with `ρ = 1 − 2·flipProb`: the game expectation of any
`F` of the two label patterns equals `NoisyCube.pairExp ρ F`.  This holds for every Boolean unique
game `G`, every labeling `L` and every noise level `ε ≤ 1`. -/
theorem game_expectation_eq_pairExp {l : ℕ} (F : Boolean.Cube.Ω (Fin l) → Boolean.Cube.Ω (Fin l) → ℝ) :
    gameExp G L ε hε F = NoisyCube.pairExp (labelRho G L ε) F := by
  classical
  set ρ := labelRho G L ε with hρ
  set w : Coord V → ℝ := fun c => (((coordDist G ε hε).p c) : ℝ) with hw
  -- Step 1: the i.i.d. mass is a product of per-coordinate masses.
  have hmass : ∀ ω : Fin l → Coord V,
      (((FDist.iid (coordDist G ε hε) l).p ω) : ℝ) = ∏ i, w (ω i) := by
    intro ω
    rw [FDist.iid_apply_pointwise]
    push_cast
    rfl
  -- Step 2: rewrite the game expectation in terms of the per-coordinate label data.
  have hgame : gameExp G L ε hε F
      = ∑ ω : Fin l → Coord V, (∏ i, w (ω i)) * pairFun F (fun i => coordLabel G L (ω i)) := by
    unfold gameExp
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hmass ω, pairFun_coordLabel G L F ω]
  -- Step 3: push the product weight forward along the per-coordinate label map.
  rw [hgame, sum_prod_comp w (coordLabel G L) (pairFun F), sum_pair_reindex]
  -- Step 4: identify the resulting weight with the flip kernel.
  have hstep : ∀ x : Boolean.Cube.Ω (Fin l),
      (∑ z : Boolean.Cube.Ω (Fin l),
          (∏ i, fibreSum w (coordLabel G L) ((fun j => (x j, z j)) i))
            * pairFun F (fun i => (x i, z i)))
        = (1 / 2 : ℝ) ^ l * ∑ z : Boolean.Cube.Ω (Fin l), flipKern ρ z * F x (xorPt x z) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [prod_fibreSum_eq G L ε hε l x z, pairFun_pair F x z, mul_assoc]
  rw [Finset.sum_congr rfl (fun x _ => hstep x)]
  -- Step 5: compare with `pairExp`.
  rw [NoisyCube.pairExp_eq_sum]
  unfold Boolean.Cube.avg
  rw [← Finset.mul_sum]
  congr 1
  have hcard : ((Fintype.card (Boolean.Cube.Ω (Fin l)) : ℝ)) = 2 ^ l := by
    rw [NoisyCube.card_cube_eq, Fintype.card_fin]
  rw [hcard, div_pow, one_pow]

/-! ## Transporting the game's own quantities to the cube -/

/-- `FDist.prob` only depends on the event up to logical equivalence. -/
lemma prob_congr {α : Type*} [Fintype α] (μ : FDist α) (E F : α → Prop)
    [DecidablePred E] [DecidablePred F] (h : ∀ a, E a ↔ F a) :
    μ.prob E = μ.prob F := by
  classical
  rw [prob_eq_sum, prob_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a
  · rw [ite_eq_left hE, ite_eq_left ((h a).mp hE)]
  · rw [ite_eq_right hE, ite_eq_right (fun hF => hE ((h a).mpr hF))]

lemma takenMeasure_congr {l : ℕ} (A B : (Fin l → V × Bool) → Prop)
    [DecidablePred A] [DecidablePred B] (h : ∀ s, A s ↔ B s) :
    takenMeasure G ε hε A = takenMeasure G ε hε B :=
  prob_congr _ _ _ fun z => h z.1

lemma disagreement_congr {l : ℕ} (A B : (Fin l → V × Bool) → Prop)
    [DecidablePred A] [DecidablePred B] (h : ∀ s, A s ↔ B s) :
    disagreement G ε hε A = disagreement G ε hε B :=
  prob_congr _ _ _ fun z => by
    constructor
    · intro hz hiff
      exact hz (by rw [h z.1, h z.2]; exact hiff)
    · intro hz hiff
      exact hz (by rw [← h z.1, ← h z.2]; exact hiff)

omit [Fintype V] in
lemma labelOf_leftSug {l : ℕ} (ω : Fin l → Coord V) :
    labelOf L (fun i => leftSug (ω i)) = fun i => leftBit L (ω i) := rfl

lemma labelOf_rightSug {l : ℕ} (ω : Fin l → Coord V) :
    labelOf L (fun i => rightSug G (ω i)) = fun i => rightBit G L (ω i) := rfl

/-- `pairExp` of a function of the first argument only is the plain cube average. -/
lemma pairExp_of_fst {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (h : Boolean.Cube.Ω ι → ℝ) :
    NoisyCube.pairExp ρ (fun x _ => h x) = Boolean.Cube.avg h := by
  unfold NoisyCube.pairExp
  congr 1
  funext x
  rw [NoisyCube.Tρ_const]

/-- **The game's `γ` is the cube measure of the label set.** -/
theorem takenMeasure_labelPullback {l : ℕ} (A : Finset (Boolean.Cube.Ω (Fin l))) :
    takenMeasure G ε hε (labelPullback L A) = NoisyCube.meas A := by
  classical
  have h1 : takenMeasure G ε hε (labelPullback L A)
      = gameExp G L ε hε (fun x _ => NoisyCube.ind A x) := by
    unfold takenMeasure pairLaw gameExp
    rw [FDist.prob_map_preimage, prob_eq_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [labelPullback, labelOf_leftSug, NoisyCube.ind]
    by_cases hmem : (fun i => leftBit L (ω i)) ∈ A <;> simp [hmem]
  rw [h1, game_expectation_eq_pairExp, pairExp_of_fst]
  rfl

/-- The `0/1` disagreement indicator is the squared difference of indicators. -/
lemma disagree_indicator {ι : Type*} [Fintype ι] (A : Finset (Boolean.Cube.Ω ι)) (x y : Boolean.Cube.Ω ι) :
    (if ¬ (x ∈ A ↔ y ∈ A) then (1 : ℝ) else 0)
      = (NoisyCube.ind A x - NoisyCube.ind A y) ^ 2 := by
  classical
  unfold NoisyCube.ind
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- **The game's completeness error is the cube's relative boundary.** -/
theorem disagreement_labelPullback {l : ℕ} (A : Finset (Boolean.Cube.Ω (Fin l))) :
    disagreement G ε hε (labelPullback L A)
      = NoisyCube.disagree (labelRho G L ε) A := by
  classical
  have h1 : disagreement G ε hε (labelPullback L A)
      = gameExp G L ε hε (fun x y => (NoisyCube.ind A x - NoisyCube.ind A y) ^ 2) := by
    unfold disagreement pairLaw gameExp
    rw [FDist.prob_map_preimage, prob_eq_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [labelPullback, labelOf_leftSug, labelOf_rightSug G L ω]
    rw [← disagree_indicator A (fun i => leftBit L (ω i)) (fun i => rightBit G L (ω i))]
    by_cases hiff : ((fun i => leftBit L (ω i)) ∈ A ↔ (fun i => rightBit G L (ω i)) ∈ A) <;>
      simp [hiff]
  rw [h1, game_expectation_eq_pairExp]
  rfl

/-! ## The manuscript's Hamming-ball strategy is a pullback -/

/-- The Hamming ball of radius `t` around the all-`false` point of the cube — the image of the
manuscript's "take iff within distance `t` of the fixed labeling". -/
def hammingBall (l t : ℕ) : Finset (Boolean.Cube.Ω (Fin l)) :=
  Finset.univ.filter (fun z => (Finset.univ.filter (fun i => z i = true)).card ≤ t)

omit [Fintype V] in
lemma sugDist_eq_card {l : ℕ} (s : Fin l → V × Bool) :
    sugDist L s = (Finset.univ.filter (fun i => labelOf L s i = true)).card := by
  classical
  unfold sugDist count
  congr 1

omit [Fintype V] in
/-- **The manuscript's Hamming-ball strategy is exactly the pullback of a Hamming ball of the
label cube.**  So the cube-level refutation applies to the strategy the manuscript uses. -/
theorem ballTaken_eq_labelPullback {l : ℕ} (t : ℕ) (s : Fin l → V × Bool) :
    ballTaken L t s ↔ labelPullback L (hammingBall l t) s := by
  classical
  unfold ballTaken labelPullback hammingBall
  rw [sugDist_eq_card L s]
  simp

theorem takenMeasure_ballTaken_eq_meas {l : ℕ} (t : ℕ) :
    takenMeasure G ε hε (ballTaken (l := l) L t) = NoisyCube.meas (hammingBall l t) := by
  rw [takenMeasure_congr G ε hε _ _ (ballTaken_eq_labelPullback L t),
    takenMeasure_labelPullback]

theorem disagreement_ballTaken_eq_disagree {l : ℕ} (t : ℕ) :
    disagreement G ε hε (ballTaken (l := l) L t)
      = NoisyCube.disagree (labelRho G L ε) (hammingBall l t) := by
  rw [disagreement_congr G ε hε _ _ (ballTaken_eq_labelPullback L t),
    disagreement_labelPullback]

/-- The Hamming ball is nonempty (it contains the all-`false` pattern), so it has positive
measure. -/
theorem meas_hammingBall_pos (l t : ℕ) : 0 < NoisyCube.meas (hammingBall l t) := by
  classical
  have hmem : (fun _ : Fin l => false) ∈ hammingBall l t := by
    unfold hammingBall
    simp
  unfold NoisyCube.meas Boolean.Cube.avg
  have hcard : (0 : ℝ) < (Fintype.card (Boolean.Cube.Ω (Fin l)) : ℝ) := NoisyCube.card_pos_real
  have hsum : 0 < ∑ x : Boolean.Cube.Ω (Fin l), NoisyCube.ind (hammingBall l t) x := by
    refine Finset.sum_pos' (fun x _ => NoisyCube.ind_nonneg _ x)
      ⟨(fun _ : Fin l => false), Finset.mem_univ _, ?_⟩
    unfold NoisyCube.ind
    rw [ite_eq_left hmem]
    norm_num
  positivity

/-! ## The game-level lower bound on the completeness error -/

/-- **The game's completeness error is at least `2·γ·(1 − d)`**, where `d = 2·flipProb` is the
effective per-coordinate noise of the induced label pair and `γ` is the fraction of suggestions
taken — provided the taken set is small in the sense `μ(A)^{d/4} ≤ d`.

This is `NoisyCube.disagree_ge_of_small` transported along the modelling identification.  The
manuscript's completeness lemma asserts the *opposite*, that the error is `O(γ·δ)`. -/
theorem game_disagreement_ge_of_small {d : ℝ}
    (hd : 2 * flipProb G L ε = d) (h0 : 0 ≤ d) (h1 : d < 1)
    {l : ℕ} (A : Finset (Boolean.Cube.Ω (Fin l)))
    (hsmall : (NoisyCube.meas A) ^ (d / 4) ≤ d) :
    2 * takenMeasure G ε hε (labelPullback L A) * (1 - d)
      ≤ disagreement G ε hε (labelPullback L A) := by
  rw [disagreement_labelPullback G L ε hε A, takenMeasure_labelPullback G L ε hε A]
  have hρ : labelRho G L ε = 1 - d := by
    unfold labelRho
    rw [hd]
  rw [hρ]
  exact NoisyCube.disagree_ge_of_small h0 h1 A hsmall

/-- The same for the manuscript's own Hamming-ball strategy. -/
theorem game_ball_disagreement_ge_of_small {d : ℝ}
    (hd : 2 * flipProb G L ε = d) (h0 : 0 ≤ d) (h1 : d < 1)
    {l : ℕ} (t : ℕ)
    (hsmall : (NoisyCube.meas (hammingBall l t)) ^ (d / 4) ≤ d) :
    2 * takenMeasure G ε hε (ballTaken (l := l) L t) * (1 - d)
      ≤ disagreement G ε hε (ballTaken (l := l) L t) := by
  rw [takenMeasure_congr G ε hε _ _ (ballTaken_eq_labelPullback L t),
    disagreement_congr G ε hε _ _ (ballTaken_eq_labelPullback L t)]
  exact game_disagreement_ge_of_small G L ε hε hd h0 h1 (hammingBall l t) hsmall

/-! ## The game-level refutation of the published completeness bound -/

/-- **The published take-it-or-leave-it completeness bound is false for the game itself.**

Let `G` be *any* Boolean unique game, `L` *any* labeling, and let `δ = 2·flipProb` be the
effective per-coordinate flip probability of the induced label pair, with `0 < δ < 1` (for a
perfect labeling `L`, `δ = 2ε`, which is the manuscript's `δ`; see `flipProb_of_value_one` and the
noise model in the module docstring of `Games.MoshkovitzSSE.TakeItOrLeaveIt`).  If the
manuscript's bound

`Pr[one prover takes, the other does not] ≤ C·δ·Pr[take]`

holds for the strategy "take iff the label pattern lies in `A`", for a set `A` of positive
measure with `μ(A)^{δ/4} ≤ δ`, then `C ≥ 2(1 − δ)/δ`.  As `δ → 0` this forces `C → ∞`, so no
absolute constant works.

Unlike the cube-level `NoisyCube.published_bound_forces_large_constant`, this is a statement
about `disagreement`/`takenMeasure`, the game's own quantities. -/
theorem game_published_bound_forces_large_constant {δ C : ℝ}
    (hδ : 2 * flipProb G L ε = δ) (h0 : 0 < δ) (h1 : δ < 1)
    {l : ℕ} (A : Finset (Boolean.Cube.Ω (Fin l)))
    (hpos : 0 < NoisyCube.meas A)
    (hsmall : (NoisyCube.meas A) ^ (δ / 4) ≤ δ)
    (hpub : disagreement G ε hε (labelPullback L A)
      ≤ C * δ * takenMeasure G ε hε (labelPullback L A)) :
    2 * (1 - δ) ≤ C * δ := by
  rw [disagreement_labelPullback G L ε hε A, takenMeasure_labelPullback G L ε hε A] at hpub
  have hρ : labelRho G L ε = 1 - δ := by
    unfold labelRho
    rw [← hδ]
  rw [hρ] at hpub
  exact NoisyCube.published_bound_forces_large_constant h0 h1 A hpos hsmall hpub

/-- The same, for a **perfect** labeling, where the effective flip probability is exactly the
noise level `ε` and the correlation is exactly the manuscript's `1 − δ`.

`G.valueOf L = 1` is a hypothesis on the *input game* (it has a satisfying labeling) — this is
the completeness setting, and it is the case most favourable to the manuscript: the refutation
holds even when the base unique game is perfectly satisfiable. -/
theorem game_published_bound_forces_large_constant_of_perfect {δ C : ℝ}
    (hval : G.valueOf L = 1) (hδ : 2 * (ε : ℝ) = δ) (h0 : 0 < δ) (h1 : δ < 1)
    {l : ℕ} (A : Finset (Boolean.Cube.Ω (Fin l)))
    (hpos : 0 < NoisyCube.meas A)
    (hsmall : (NoisyCube.meas A) ^ (δ / 4) ≤ δ)
    (hpub : disagreement G ε hε (labelPullback L A)
      ≤ C * δ * takenMeasure G ε hε (labelPullback L A)) :
    2 * (1 - δ) ≤ C * δ := by
  refine game_published_bound_forces_large_constant G L ε hε ?_ h0 h1 A hpos hsmall hpub
  rw [flipProb_of_value_one G L ε hval]
  exact hδ

/-- **The published completeness bound fails at the manuscript's own parameters, for the game.**

`l ≥ 10·log₂(1/δ)/δ` is the manuscript's choice of the number of coordinates, and
`μ(A) ≤ 2^{−0.9 l}` is its bound on `γ`.  The conclusion `C ≥ 2(1 − δ)/δ` diverges as `δ → 0`. -/
theorem game_paper_parameters_refute_published_bound {δ C : ℝ}
    (hδ : 2 * flipProb G L ε = δ) (h0 : 0 < δ) (h1 : δ < 1)
    (lr : ℝ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ lr)
    {l : ℕ} (A : Finset (Boolean.Cube.Ω (Fin l)))
    (hpos : 0 < NoisyCube.meas A)
    (hA : NoisyCube.meas A ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * lr))
    (hpub : disagreement G ε hε (labelPullback L A)
      ≤ C * δ * takenMeasure G ε hε (labelPullback L A)) :
    2 * (1 - δ) ≤ C * δ :=
  game_published_bound_forces_large_constant G L ε hε hδ h0 h1 A hpos
    (NoisyCube.meas_rpow_le_of_paper_parameters h0 h1 lr hl A hA) hpub

/-- **The refutation for the manuscript's own Hamming-ball strategy.**

Same as `game_paper_parameters_refute_published_bound`, but the taken set is `ballTaken L t`,
"take iff the received tuple is within Hamming distance `t` of the fixed labeling", which is the
strategy the manuscript's completeness argument analyses.  Its positivity is automatic
(`meas_hammingBall_pos`); the remaining hypothesis is the manuscript's bound on the ball volume
`γ ≤ 2^{−0.9 l}`, which `meas_hammingBall_le` (module `Games.MoshkovitzSSE.BallVolume`) proves for
`100·t ≤ l`. -/
theorem game_ball_paper_parameters_refute_published_bound {δ C : ℝ}
    (hδ : 2 * flipProb G L ε = δ) (h0 : 0 < δ) (h1 : δ < 1)
    (lr : ℝ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ lr)
    {l : ℕ} (t : ℕ)
    (hA : NoisyCube.meas (hammingBall l t) ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * lr))
    (hpub : disagreement G ε hε (ballTaken (l := l) L t)
      ≤ C * δ * takenMeasure G ε hε (ballTaken (l := l) L t)) :
    2 * (1 - δ) ≤ C * δ := by
  have hpub' : disagreement G ε hε (labelPullback L (hammingBall l t))
      ≤ C * δ * takenMeasure G ε hε (labelPullback L (hammingBall l t)) := by
    rw [← disagreement_congr G ε hε _ _ (ballTaken_eq_labelPullback L t),
      ← takenMeasure_congr G ε hε _ _ (ballTaken_eq_labelPullback L t)]
    exact hpub
  exact game_paper_parameters_refute_published_bound G L ε hε hδ h0 h1 lr hl
    (hammingBall l t) (meas_hammingBall_pos l t) hA hpub'

end

end Games.MoshkovitzSSE
