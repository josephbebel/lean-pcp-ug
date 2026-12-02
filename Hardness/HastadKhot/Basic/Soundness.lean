import Hardness.HastadKhot.ProjShrink.Bridge
import Hardness.HastadKhot.Basic.Fourier
import Hardness.HastadKhot.TwoProver
import PCP.Hastad.GlobalSoundness

/-!
# Lemma 3.2 of Håstad–Khot: the outer average, the truncation, and the prover strategy

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*, §3.1,
Lemma 3.2 (soundness of the basic test).

The module `Hardness.HastadKhot.Basic.Fourier` proves the paper's chain
`(equ1) → (eq extra accept) → (eq 4 terms) → (eq cs standard) → (eq pi sum)` at a fixed question
pair, i.e. for one projection `π : R → L`.  This file takes the outer average over the question
pair and reads off a prover strategy, which is what Lemma 3.2 asserts:

> if the verifier in the basic test accepts with probability `(1+δ)/2` then there exists a strategy
> for `P₁` and `P₂` in `2PP(u)` that makes the verifier accept with probability `δ^{O(1)}`.

## Layout

* `outerAcceptProb`, `outerBias`: the verifier's acceptance probability of the basic PCP, with the
  average over `(U, W)` included.  `outerAcceptProb_eq` is `(eq extra accept)` with its outer
  average, `outerBias_le_outerBetaSum` is `(eq pi sum)` with its outer average.
* `outerDecodedSum`: the paper's `(eq success 1)`,
  `E_{U,W}[∑_β B̂_β² Â_{π₂(β)}² |β|⁻¹]`, the success probability of the randomized decoding
  strategy "pick `β` with probability `B̂_β²` and answer a uniform `y ∈ β`".
  `outerDecodedSum_le_value` and `exists_strategy_outerDecodedSum_le` are the extraction step; both
  follow from results in `PCP.Hastad`: the fixed-edge bound and the fact that independent
  randomized strategies do not beat the value.
* The `S_δ` truncation of `(eq pi sum)` (`hkTrunc`, `outerBetaSum_le_kept_add`) and its
  justification `twoPP_outerBigBetaSum_le`, which is proved here from three pieces: the aggregation
  over `β` and `W` (`outerBigBetaSum_le_of_edge`, Parseval), the Markov step (`markov_geom_bound`
  and the constants `two_rpow_neg_hkThreshold`, `markov_moment_const`), and `hastad_lemma_6_9`,
  Håstad's Lemma 6.9 (a theorem of a different paper), proved at the `ε = 1` specialisation used
  here in the `Hardness.HastadKhot.ProjShrink` modules.
  `twoPP_outerBigBetaSum_le` needs `B_W` to be *conditioned upon `φ_W`* as well as folded:
  it is false without that (module `Hardness.HastadKhot.Basic.RepairCollapse`), because the
  game's projection repairs `P₁`'s answer.
* `basicTest_soundness` (explicit bound `δ²/(64 S_δ)`) and `basicTest_soundness_pow` (the paper's
  `δ^{O(1)}`, with an absolute exponent), the two readings of Lemma 3.2.

## The projection game

Everything is stated for an arbitrary `G : ProjectionGame X Y A B` together with a proof
`P : PCP.Hastad.InnerProof G`, i.e. a table `P.left x : BoolCube A → Bool` for every question of
`P₂` and a table `P.right y : BoolCube B → Bool` for every question of `P₁`.  That is the data of
§3: "for each possible set `U` we ask the prover to write a table `A_U`… similarly a table
`B_W`".  Instantiating `G := twoPP φ u` gives the paper's `2PP(u)`.

The identification with `Hardness.HastadKhot.Basic.Fourier` is `L := A`, `R := B`,
`π := G.proj x y`, `A_U := P.left x`, `B_W := P.right y`.
-/

namespace Hardness.HastadKhot

open PCP Games
open scoped BigOperators
open Probability

noncomputable section

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-! ## The outer average -/

/-- **The acceptance probability of the basic PCP**, Håstad–Khot §3.1: the probability that the
verifier accepts, over the choice of the question pair `(U, W)` *and* of the four query functions
`f, f', g, g'`.

The inner factor is `Hardness.HastadKhot.acceptProb`, which equals `(1 + δ_{U,W})/2`
(`acceptProb_eq`); the outer sum is over the two-prover protocol's question distribution
`G.q`. -/
def outerAcceptProb (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) *
    acceptProb (G.proj xy.1 xy.2) (P.left xy.1) (P.right xy.2)

/-- **The paper's `δ`**, Håstad–Khot display `(eq extra accept)`:
`E_{f,f',g,g',U,W}[B(h)B(g)A(f)(B(g') ∧ A(f'))]`. -/
def outerBias (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) * bias (G.proj xy.1 xy.2) (P.left xy.1) (P.right xy.2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem sum_q_eq_one (G : ProjectionGame X Y A B) :
    (∑ xy : X × Y, (G.q.p xy : ℝ)) = 1 := by
  exact_mod_cast G.q.mass_one

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem q_nonneg (G : ProjectionGame X Y A B) (xy : X × Y) : 0 ≤ (G.q.p xy : ℝ) :=
  (G.q.p xy).coe_nonneg

omit [DecidableEq X] [DecidableEq Y] in
/-- **`(eq extra accept)` with its outer average.**  The verifier accepts with probability
`(1 + δ)/2` where `δ` is the outer bias. -/
theorem outerAcceptProb_eq (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) :
    outerAcceptProb G P = (1 + outerBias G P) / 2 := by
  unfold outerAcceptProb outerBias
  have hpt : ∀ xy : X × Y,
      (G.q.p xy : ℝ) * acceptProb (G.proj xy.1 xy.2) (P.left xy.1) (P.right xy.2)
        = (G.q.p xy : ℝ) / 2
          + (G.q.p xy : ℝ) * bias (G.proj xy.1 xy.2) (P.left xy.1) (P.right xy.2) / 2 := by
    intro xy
    rw [acceptProb_eq]
    ring
  rw [Finset.sum_congr rfl fun xy _ => hpt xy, Finset.sum_add_distrib]
  rw [← Finset.sum_div, ← Finset.sum_div, sum_q_eq_one]
  ring

/-! ## `(eq pi sum)` with its outer average -/

/-- One summand of `(eq pi sum)`: `B̂_β² |Â_{π₂(β)}| 2^{1 − |π(β)|/2}`. -/
def betaTerm (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (β : Finset B) : ℝ :=
  Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
    * |Boolean.Cube.fhat (BoolCube.signEval (P.left x)) (PCP.Fourier.parityImage (G.proj x y) β)|
    * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card))

omit [DecidableEq X] [DecidableEq Y] in
theorem betaTerm_nonneg (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (β : Finset B) : 0 ≤ betaTerm G P x y β := by
  unfold betaTerm
  have h3 : (0 : ℝ) ≤ 2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card) := by
    positivity
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) h3

/-- The right-hand side of `(eq pi sum)` at one question pair, for a folded table `B_W`:
`∑_{β ≠ ∅} B̂_β² |Â_{π₂(β)}| 2^{1 − |π(β)|/2}`. -/
def edgeBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (x : X) (y : Y) : ℝ :=
  ∑ β ∈ Finset.univ.filter (fun β : Finset B => β.Nonempty), betaTerm G P x y β

/-- **Håstad–Khot, display `(eq pi sum)`**, in full:
`δ ≤ E_{U,W}[∑_{β ≠ ∅} B̂_β² |Â_{π₂(β)}| 2^{1−|π(β)|/2}]`. -/
def outerBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) * edgeBetaSum G P xy.1 xy.2

omit [DecidableEq X] [DecidableEq Y] in
theorem edgeBetaSum_nonneg (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) : 0 ≤ edgeBetaSum G P x y :=
  Finset.sum_nonneg fun β _ => betaTerm_nonneg G P x y β

omit [DecidableEq X] [DecidableEq Y] in
/-- The fixed-edge folded bound `abs_bias_le_folded_two_pow`, read in the game's notation. -/
theorem abs_bias_le_edgeBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (hy : BoolCube.Folded (P.right y)) :
    |bias (G.proj x y) (P.left x) (P.right y)| ≤ edgeBetaSum G P x y :=
  abs_bias_le_folded_two_pow (G.proj x y) (P.left x) (P.right y) hy

omit [DecidableEq X] [DecidableEq Y] in
/-- **`(eq pi sum)` with its outer average.**  If every `B_W` is folded, the outer bias is at most
`outerBetaSum`. -/
theorem outerBias_le_outerBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (hright : ∀ y : Y, BoolCube.Folded (P.right y)) :
    outerBias G P ≤ outerBetaSum G P := by
  unfold outerBias outerBetaSum
  refine Finset.sum_le_sum fun xy _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (q_nonneg G xy)
  exact le_trans (le_abs_self _) (abs_bias_le_edgeBetaSum G P xy.1 xy.2 (hright xy.2))

omit [DecidableEq X] [DecidableEq Y] in
/-- **The soundness inequality of the basic PCP, with the outer average.**  If the verifier accepts
with probability `(1 + δ)/2` and every `B_W` is folded over true, then `δ` is at most the paper's
`(eq pi sum)` expression. -/
theorem le_outerBetaSum_of_outerAcceptProb (G : ProjectionGame X Y A B)
    (P : PCP.Hastad.InnerProof G) (hright : ∀ y : Y, BoolCube.Folded (P.right y))
    {δ : ℝ} (h : outerAcceptProb G P = (1 + δ) / 2) :
    δ ≤ outerBetaSum G P := by
  have hb : outerBias G P = δ := by
    rw [outerAcceptProb_eq] at h
    linarith
  calc δ = outerBias G P := hb.symm
    _ ≤ _ := outerBias_le_outerBetaSum G P hright

/-! ## The prover strategy: `(eq success 1)`

`P₁`, on receiving `W`, picks `β` with probability `B̂_β²` and answers a uniformly random `y ∈ β`;
`P₂`, on receiving `U`, picks `α` with probability `Â_α²` and answers a uniformly random `x ∈ α`.
Folding makes both choices land on nonempty sets, so this is well defined
(`PCP.Hastad.Fourier.sum_decodedLabelMass_eq_one`).

Both halves of this step are proved in `PCP.Hastad`:
`PCP.Hastad.fixedEdgeDecodedSatisfaction_ge_decodingOddLowerBound` is the fixed-edge bound
`∑_{β odd} B̂_β² Â_{π₂β}² |β|⁻¹ ≤ Pr[the two decoded answers agree]`, and
`PCP.Hastad.globalDecodedSatisfaction_le_value` is the averaging step: independent randomized
strategies do not beat the value of a finite projection game. -/

/-- **Håstad–Khot, display `(eq success 1)`**: the success probability of the decoding strategy,
`E_{U,W}[∑_β B̂_β² Â_{π₂(β)}² |β|⁻¹]` (restricted to odd `β`, which carry all the Fourier mass of
a folded table). -/
def outerDecodedSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) * PCP.Hastad.fixedEdgeDecodingOddLowerBound G P xy.1 xy.2

/-- **The extraction step.**  For folded tables, `(eq success 1)` is a lower bound for the value of
the two-prover game. -/
theorem outerDecodedSum_le_value (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (P : PCP.Hastad.InnerProof G)
    (hleft : ∀ x : X, BoolCube.Folded (P.left x))
    (hright : ∀ y : Y, BoolCube.Folded (P.right y)) :
    outerDecodedSum G P ≤ G.value := by
  refine le_trans ?_ (PCP.Hastad.globalDecodedSatisfaction_le_value G P hleft hright)
  unfold outerDecodedSum PCP.Hastad.globalDecodedSatisfaction
  refine Finset.sum_le_sum fun xy _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (q_nonneg G xy)
  exact PCP.Hastad.fixedEdgeDecodedSatisfaction_ge_decodingOddLowerBound G P xy.1 xy.2
    (hleft xy.1) (hright xy.2)

/-- The same, in the "there exists a strategy" form of Lemma 3.2. -/
theorem exists_strategy_outerDecodedSum_le (G : ProjectionGame X Y A B)
    [Nonempty A] [Nonempty B] (P : PCP.Hastad.InnerProof G)
    (hleft : ∀ x : X, BoolCube.Folded (P.left x))
    (hright : ∀ y : Y, BoolCube.Folded (P.right y)) :
    ∃ σ : Strategy X Y A B, outerDecodedSum G P ≤ G.winProb σ := by
  obtain ⟨σ, hσ⟩ := PCP.Hastad.exists_strategy_winProb_eq_value G
  exact ⟨σ, by rw [hσ]; exact outerDecodedSum_le_value G P hleft hright⟩

/-! ## The `S_δ` truncation

Håstad–Khot, the two paragraphs after `(eq pi sum)`.  Two families of terms are discarded:

* those with `|β| ≥ S_δ`.  These are small *on average over `U`*, by Håstad's Lemma 6.9; see
  `twoPP_outerBigBetaSum_le` below.
* those with `|Â_{π₂(β)}| ≤ θ`.  These contribute at most `2θ`, because `∑_β B̂_β² = 1`
  (Parseval) and the geometric factor is at most `2`.

What survives is `outerKeptBetaSum`, and on it the *analytic* bound `(eq pi sum)` converts into the
*combinatorial* bound `(eq success 1)` at a cost of `2 S_δ / θ`. -/

/-- Parseval bounds every Fourier coefficient of a `±1` table by `1` in absolute value. -/
theorem abs_fhat_signEval_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : BoolCube α → Bool) (T : Finset α) :
    |Boolean.Cube.fhat (BoolCube.signEval f) T| ≤ 1 := by
  have hpar := PCP.Hastad.Fourier.signEval_parseval (α := α) f
  have hle : Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 ≤ 1 := by
    rw [← hpar]
    exact Finset.single_le_sum (f := fun S => Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2)
      (fun S _ => sq_nonneg _) (Finset.mem_univ T)
  nlinarith [abs_nonneg (Boolean.Cube.fhat (BoolCube.signEval f) T),
    sq_abs (Boolean.Cube.fhat (BoolCube.signEval f) T)]

/-- The geometric factor of `(eq pi sum)` is at most `2`. -/
theorem geom_factor_le_two (k : ℕ) :
    2 * Real.sqrt ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : Real.sqrt ((1 / 2 : ℝ) ^ k) ≤ 1 :=
    (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
  linarith

/-- The geometric factor `2^{1 − |π(β)|/2}` of `(eq pi sum)`.  It is the only part of a summand
that depends on the question of `P₂`, and the only part Håstad's Lemma 6.9 speaks about. -/
def geomFactor (G : ProjectionGame X Y A B) (x : X) (y : Y) (β : Finset B) : ℝ :=
  2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card)

omit [DecidableEq X] [DecidableEq Y] in
theorem betaTerm_eq_geomFactor (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (β : Finset B) :
    betaTerm G P x y β
      = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
        * |Boolean.Cube.fhat (BoolCube.signEval (P.left x)) (PCP.Fourier.parityImage (G.proj x y) β)|
        * geomFactor G x y β := rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq B] in
theorem geomFactor_nonneg (G : ProjectionGame X Y A B) (x : X) (y : Y) (β : Finset B) :
    0 ≤ geomFactor G x y β := by
  unfold geomFactor; positivity

omit [DecidableEq X] [DecidableEq Y] [DecidableEq B] in
theorem geomFactor_le_two (G : ProjectionGame X Y A B) (x : X) (y : Y) (β : Finset B) :
    geomFactor G x y β ≤ 2 :=
  geom_factor_le_two _

/-- The `β` kept by the truncation at the question pair `(x, y)`: nonempty, of size at most `S`,
and with a non-negligible left coefficient. -/
def keptBetas (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) (θ : ℝ) (x : X) (y : Y) : Finset (Finset B) := by
  classical
  exact Finset.univ.filter fun β => β.Nonempty ∧ β.card ≤ S ∧
    θ ≤ |Boolean.Cube.fhat (BoolCube.signEval (P.left x)) (PCP.Fourier.parityImage (G.proj x y) β)|

/-- The `β` discarded because they are too big. -/
def bigBetas (S : ℕ) : Finset (Finset B) := by
  classical
  exact Finset.univ.filter fun β : Finset B => S ≤ β.card

/-- The `β` discarded because their left coefficient is negligible. -/
def smallABetas (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (θ : ℝ) (x : X) (y : Y) : Finset (Finset B) := by
  classical
  exact Finset.univ.filter fun β : Finset B =>
    |Boolean.Cube.fhat (BoolCube.signEval (P.left x)) (PCP.Fourier.parityImage (G.proj x y) β)| < θ

/-- The surviving part of `(eq pi sum)` at one question pair. -/
def keptBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) (θ : ℝ) (x : X) (y : Y) : ℝ :=
  ∑ β ∈ keptBetas G P S θ x y, betaTerm G P x y β

/-- The discarded big-`β` part at one question pair. -/
def bigBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) (x : X) (y : Y) : ℝ :=
  ∑ β ∈ bigBetas (B := B) S, betaTerm G P x y β

/-- The surviving part of `(eq pi sum)`, averaged over the question pair. -/
def outerKeptBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) (θ : ℝ) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) * keptBetaSum G P S θ xy.1 xy.2

/-- The discarded big-`β` part, averaged over the question pair. -/
def outerBigBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (S : ℕ) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) * bigBetaSum G P S xy.1 xy.2

omit [DecidableEq X] [DecidableEq Y] in
/-- **Discarding the negligible left coefficients costs at most `2θ`.** -/
theorem smallABetaSum_le (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    {θ : ℝ} (hθ : 0 ≤ θ) (x : X) (y : Y) :
    (∑ β ∈ smallABetas G P θ x y, betaTerm G P x y β) ≤ 2 * θ := by
  classical
  have hstep : ∀ β ∈ smallABetas G P θ x y,
      betaTerm G P x y β ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * (2 * θ) := by
    intro β hβ
    have hlt : |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
        (PCP.Fourier.parityImage (G.proj x y) β)| < θ := by
      simpa [smallABetas, Finset.mem_filter] using hβ
    have hgeom := geom_factor_le_two (k := (projImage (G.proj x y) β).card)
    have hgeom0 : (0 : ℝ) ≤ 2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card) := by
      positivity
    have hinner : |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
          (PCP.Fourier.parityImage (G.proj x y) β)|
        * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card)) ≤ 2 * θ := by
      nlinarith [abs_nonneg (Boolean.Cube.fhat (BoolCube.signEval (P.left x))
        (PCP.Fourier.parityImage (G.proj x y) β))]
    unfold betaTerm
    calc Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
          * |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
              (PCP.Fourier.parityImage (G.proj x y) β)|
          * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card))
        = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * (|Boolean.Cube.fhat (BoolCube.signEval (P.left x))
                  (PCP.Fourier.parityImage (G.proj x y) β)|
              * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card))) := by ring
      _ ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * (2 * θ) :=
          mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
  have hpar : (∑ β : Finset B, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2) = 1 :=
    PCP.Hastad.Fourier.signEval_parseval (α := B) (P.right y)
  calc (∑ β ∈ smallABetas G P θ x y, betaTerm G P x y β)
      ≤ ∑ β ∈ smallABetas G P θ x y,
          Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * (2 * θ) :=
        Finset.sum_le_sum hstep
    _ ≤ ∑ β : Finset B, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * (2 * θ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro β _ _
        exact mul_nonneg (sq_nonneg _) (by linarith)
    _ = (∑ β : Finset B, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2) * (2 * θ) :=
        (Finset.sum_mul _ _ _).symm
    _ = 2 * θ := by rw [hpar, one_mul]

omit [DecidableEq X] [DecidableEq Y] in
/-- Every nonempty `β` is either kept, or too big, or has a negligible left coefficient. -/
theorem nonempty_subset_kept_union (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) (θ : ℝ) (x : X) (y : Y) :
    (Finset.univ.filter (fun β : Finset B => β.Nonempty))
      ⊆ keptBetas G P S θ x y ∪ (bigBetas (B := B) S ∪ smallABetas G P θ x y) := by
  classical
  intro β hβ
  have hne : β.Nonempty := (Finset.mem_filter.mp hβ).2
  by_cases hkept : β.card ≤ S ∧
      θ ≤ |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
        (PCP.Fourier.parityImage (G.proj x y) β)|
  · exact Finset.mem_union_left _ (by
      simp only [keptBetas, Finset.mem_filter]
      exact ⟨Finset.mem_univ β, hne, hkept.1, hkept.2⟩)
  · refine Finset.mem_union_right _ ?_
    rcases not_and_or.mp hkept with h | h
    · exact Finset.mem_union_left _ (by
        simp only [bigBetas, Finset.mem_filter]
        exact ⟨Finset.mem_univ β, le_of_lt (not_le.mp h)⟩)
    · exact Finset.mem_union_right _ (by
        simp only [smallABetas, Finset.mem_filter]
        exact ⟨Finset.mem_univ β, not_le.mp h⟩)

/-- A nonnegative sum over a union is at most the sum of the two sums. -/
theorem sum_union_le_of_nonneg {κ : Type*} [DecidableEq κ] (s t : Finset κ) (F : κ → ℝ)
    (hF : ∀ k, 0 ≤ F k) : (∑ k ∈ s ∪ t, F k) ≤ (∑ k ∈ s, F k) + ∑ k ∈ t, F k := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := F)
  have hint : 0 ≤ ∑ k ∈ s ∩ t, F k := Finset.sum_nonneg fun k _ => hF k
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- **The truncation of `(eq pi sum)` at one question pair.** -/
theorem edgeBetaSum_le_kept_add (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (x : X) (y : Y) :
    edgeBetaSum G P x y ≤ keptBetaSum G P S θ x y + bigBetaSum G P S x y + 2 * θ := by
  classical
  have hF : ∀ β : Finset B, 0 ≤ betaTerm G P x y β := betaTerm_nonneg G P x y
  have h1 : edgeBetaSum G P x y
      ≤ ∑ β ∈ keptBetas G P S θ x y ∪ (bigBetas (B := B) S ∪ smallABetas G P θ x y),
          betaTerm G P x y β :=
    Finset.sum_le_sum_of_subset_of_nonneg (nonempty_subset_kept_union G P S θ x y)
      (fun β _ _ => hF β)
  have h2 : (∑ β ∈ keptBetas G P S θ x y ∪ (bigBetas (B := B) S ∪ smallABetas G P θ x y),
        betaTerm G P x y β)
      ≤ keptBetaSum G P S θ x y
        + ∑ β ∈ bigBetas (B := B) S ∪ smallABetas G P θ x y, betaTerm G P x y β :=
    sum_union_le_of_nonneg _ _ _ hF
  have h3 : (∑ β ∈ bigBetas (B := B) S ∪ smallABetas G P θ x y, betaTerm G P x y β)
      ≤ bigBetaSum G P S x y + ∑ β ∈ smallABetas G P θ x y, betaTerm G P x y β :=
    sum_union_le_of_nonneg _ _ _ hF
  have h4 := smallABetaSum_le G P hθ x y
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- **The truncation of `(eq pi sum)`, averaged over the question pair.** -/
theorem outerBetaSum_le_kept_add (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    outerBetaSum G P ≤ outerKeptBetaSum G P S θ + outerBigBetaSum G P S + 2 * θ := by
  unfold outerBetaSum outerKeptBetaSum outerBigBetaSum
  have hstep : ∀ xy : X × Y,
      (G.q.p xy : ℝ) * edgeBetaSum G P xy.1 xy.2
        ≤ (G.q.p xy : ℝ) * keptBetaSum G P S θ xy.1 xy.2
          + (G.q.p xy : ℝ) * bigBetaSum G P S xy.1 xy.2
          + (G.q.p xy : ℝ) * (2 * θ) := by
    intro xy
    have h := edgeBetaSum_le_kept_add G P S hθ xy.1 xy.2
    nlinarith [q_nonneg G xy]
  calc (∑ xy : X × Y, (G.q.p xy : ℝ) * edgeBetaSum G P xy.1 xy.2)
      ≤ ∑ xy : X × Y, ((G.q.p xy : ℝ) * keptBetaSum G P S θ xy.1 xy.2
            + (G.q.p xy : ℝ) * bigBetaSum G P S xy.1 xy.2
            + (G.q.p xy : ℝ) * (2 * θ)) := Finset.sum_le_sum fun xy _ => hstep xy
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_q_eq_one]
        ring

/-! ## From `(eq pi sum)` to `(eq success 1)` on the kept `β`

Håstad–Khot: "If we restrict summation to `|β| ≤ S_δ` and `|Â_{π₂(β)}| ≥ δ/4`, `(eq success 1)`
is at least `S_δ^{-1} δ/4 · E_{U,W}[∑ B̂_β² |Â_{π₂(β)}|]`."  On a kept `β` the two defining
inequalities `|β| ≤ S` and `θ ≤ |Â_{π₂(β)}|` turn the *linear* weight `|Â|` of `(eq pi sum)` into
the *quadratic* weight `Â²` of `(eq success 1)`, at a cost of `S/θ`; the geometric factor costs a
further `2`. -/

/-- The arithmetic of the conversion: from `θ ≤ a` and `1 ≤ k ≤ S`,
`2 b² a ≤ (2 S / θ) · (b² a² / k)`. -/
theorem two_mul_sq_mul_le (b a θ k Sr : ℝ) (hθ : 0 < θ) (ha : θ ≤ a)
    (hk : 0 < k) (hkS : k ≤ Sr) :
    2 * b ^ 2 * a ≤ (2 * Sr / θ) * (b ^ 2 * a ^ 2 / k) := by
  have ha0 : 0 < a := lt_of_lt_of_le hθ ha
  have hSa : θ * k ≤ Sr * a := by nlinarith
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hSa (by positivity : (0 : ℝ) ≤ 2 * b ^ 2 * a)]

/-- One summand of `(eq success 1)`. -/
def oddTerm (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (β : Finset B) : ℝ := by
  classical
  exact if Odd β.card then
    Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
      Boolean.Cube.fhat (BoolCube.signEval (P.left x)) (PCP.Fourier.parityImage (G.proj x y) β) ^ 2 /
        (β.card : ℝ)
  else 0

omit [DecidableEq X] [DecidableEq Y] in
theorem oddTerm_nonneg (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (β : Finset B) : 0 ≤ oddTerm G P x y β := by
  classical
  unfold oddTerm
  split_ifs
  · positivity
  · exact le_rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem fixedEdgeDecodingOddLowerBound_eq_sum (G : ProjectionGame X Y A B)
    (P : PCP.Hastad.InnerProof G) (x : X) (y : Y) :
    PCP.Hastad.fixedEdgeDecodingOddLowerBound G P x y = ∑ β : Finset B, oddTerm G P x y β := rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- **The conversion, one kept `β` at a time.** -/
theorem betaTerm_le_scaled (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) {θ : ℝ} (hθ : 0 < θ) (x : X) (y : Y) (hy : BoolCube.Folded (P.right y))
    {β : Finset B} (hβ : β ∈ keptBetas G P S θ x y) :
    betaTerm G P x y β ≤ (2 * (S : ℝ) / θ) * oddTerm G P x y β := by
  classical
  have hmem : β.Nonempty ∧ β.card ≤ S ∧
      θ ≤ |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
        (PCP.Fourier.parityImage (G.proj x y) β)| := by
    simpa [keptBetas, Finset.mem_filter] using hβ
  obtain ⟨hne, hcard, hab⟩ := hmem
  by_cases hodd : Odd β.card
  · -- odd `|β|`
    have hk : (0 : ℝ) < (β.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    have hkS : (β.card : ℝ) ≤ (S : ℝ) := by exact_mod_cast hcard
    have hgeom := geom_factor_le_two (k := (projImage (G.proj x y) β).card)
    have hgeom0 : (0 : ℝ) ≤ 2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card) := by
      positivity
    have habs0 : (0 : ℝ) ≤ |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
        (PCP.Fourier.parityImage (G.proj x y) β)| := abs_nonneg _
    have hba : (0 : ℝ) ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
        * |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
            (PCP.Fourier.parityImage (G.proj x y) β)| :=
      mul_nonneg (sq_nonneg _) habs0
    have hstep1 : betaTerm G P x y β
        ≤ 2 * Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
                (PCP.Fourier.parityImage (G.proj x y) β)| := by
      unfold betaTerm
      calc Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
                (PCP.Fourier.parityImage (G.proj x y) β)|
            * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card))
          ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
              * |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
                  (PCP.Fourier.parityImage (G.proj x y) β)| * 2 :=
            mul_le_mul_of_nonneg_left hgeom hba
        _ = _ := by ring
    have hstep2 := two_mul_sq_mul_le
      (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β)
      |Boolean.Cube.fhat (BoolCube.signEval (P.left x)) (PCP.Fourier.parityImage (G.proj x y) β)|
      θ (β.card : ℝ) (S : ℝ) hθ hab hk hkS
    have hsq : |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
          (PCP.Fourier.parityImage (G.proj x y) β)| ^ 2
        = Boolean.Cube.fhat (BoolCube.signEval (P.left x))
            (PCP.Fourier.parityImage (G.proj x y) β) ^ 2 := sq_abs _
    rw [hsq] at hstep2
    have hodd' : oddTerm G P x y β
        = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
            Boolean.Cube.fhat (BoolCube.signEval (P.left x))
              (PCP.Fourier.parityImage (G.proj x y) β) ^ 2 / (β.card : ℝ) := by
      unfold oddTerm; rw [ite_eq_left hodd]
    rw [hodd']
    linarith
  · -- even `|β|`: a folded table has no Fourier mass there, so both sides vanish
    have hzero : Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β = 0 :=
      folded_fhat_eq_zero_of_even hy (Nat.not_odd_iff_even.mp hodd)
    have hL : betaTerm G P x y β = 0 := by
      unfold betaTerm; rw [hzero]; ring
    have hR : oddTerm G P x y β = 0 := by
      unfold oddTerm; rw [ite_eq_right hodd]
    rw [hL, hR, mul_zero]

omit [DecidableEq X] [DecidableEq Y] in
/-- **The conversion at one question pair.** -/
theorem keptBetaSum_le_scaled (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) {θ : ℝ} (hθ : 0 < θ) (x : X) (y : Y) (hy : BoolCube.Folded (P.right y)) :
    keptBetaSum G P S θ x y
      ≤ (2 * (S : ℝ) / θ) * PCP.Hastad.fixedEdgeDecodingOddLowerBound G P x y := by
  classical
  have hscale : (0 : ℝ) ≤ 2 * (S : ℝ) / θ := by positivity
  calc keptBetaSum G P S θ x y
      ≤ ∑ β ∈ keptBetas G P S θ x y, (2 * (S : ℝ) / θ) * oddTerm G P x y β :=
        Finset.sum_le_sum fun β hβ => betaTerm_le_scaled G P S hθ x y hy hβ
    _ = (2 * (S : ℝ) / θ) * ∑ β ∈ keptBetas G P S θ x y, oddTerm G P x y β :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (S : ℝ) / θ) * ∑ β : Finset B, oddTerm G P x y β := by
        refine mul_le_mul_of_nonneg_left ?_ hscale
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun β _ _ => oddTerm_nonneg G P x y β)
    _ = _ := by rw [fixedEdgeDecodingOddLowerBound_eq_sum]

omit [DecidableEq X] [DecidableEq Y] in
/-- **The conversion, averaged over the question pair.** -/
theorem outerKeptBetaSum_le_scaled (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) {θ : ℝ} (hθ : 0 < θ) (hright : ∀ y : Y, BoolCube.Folded (P.right y)) :
    outerKeptBetaSum G P S θ ≤ (2 * (S : ℝ) / θ) * outerDecodedSum G P := by
  unfold outerKeptBetaSum outerDecodedSum
  have hscale : (0 : ℝ) ≤ 2 * (S : ℝ) / θ := by positivity
  calc (∑ xy : X × Y, (G.q.p xy : ℝ) * keptBetaSum G P S θ xy.1 xy.2)
      ≤ ∑ xy : X × Y, (G.q.p xy : ℝ) *
          ((2 * (S : ℝ) / θ) * PCP.Hastad.fixedEdgeDecodingOddLowerBound G P xy.1 xy.2) := by
        refine Finset.sum_le_sum fun xy _ => ?_
        exact mul_le_mul_of_nonneg_left
          (keptBetaSum_le_scaled G P S hθ xy.1 xy.2 (hright xy.2)) (q_nonneg G xy)
    _ = (2 * (S : ℝ) / θ) * ∑ xy : X × Y, (G.q.p xy : ℝ) *
          PCP.Hastad.fixedEdgeDecodingOddLowerBound G P xy.1 xy.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun xy _ => by ring

/-! ## Aggregating the discarded tail

Nothing useful is true of the discarded `β` at an *individual* question pair: the estimate that
justifies discarding them is an average over the question of `P₂` (Håstad–Khot: "Note that the
expectation is taken only over `U` and is true for any `W`").  The three lemmas below reduce
`outerBigBetaSum G P S ≤ c` to exactly that statement — one `y`, one Fourier set `β` of `B_W`,
and only the geometric factor — which is the shape in which Håstad's Lemma 6.9 is applied.

The reduction uses only `|Â_{π₂(β)}| ≤ 1` and `∑_β B̂_β² = 1`, both Parseval. -/

omit [DecidableEq X] [DecidableEq Y] in
/-- Bounding `|Â_{π₂(β)}| ≤ 1` leaves the geometric factor, weighted by `B̂_β²`. -/
theorem sum_x_betaTerm_le (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (y : Y) (β : Finset B) {c : ℝ}
    (h : (∑ x : X, (G.q.p (x, y) : ℝ) * geomFactor G x y β)
        ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ)) :
    (∑ x : X, (G.q.p (x, y) : ℝ) * betaTerm G P x y β)
      ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
          * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) := by
  have hstep : ∀ x : X, (G.q.p (x, y) : ℝ) * betaTerm G P x y β
      ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
          * ((G.q.p (x, y) : ℝ) * geomFactor G x y β) := by
    intro x
    have habs := abs_fhat_signEval_le_one (P.left x) (PCP.Fourier.parityImage (G.proj x y) β)
    have hg := geomFactor_nonneg G x y β
    have hq := q_nonneg G (x, y)
    have hcoef : (0 : ℝ) ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
        * ((G.q.p (x, y) : ℝ) * geomFactor G x y β) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hq hg)
    rw [betaTerm_eq_geomFactor]
    calc (G.q.p (x, y) : ℝ)
          * (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
                (PCP.Fourier.parityImage (G.proj x y) β)| * geomFactor G x y β)
        = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * ((G.q.p (x, y) : ℝ) * geomFactor G x y β)
            * |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
                (PCP.Fourier.parityImage (G.proj x y) β)| := by ring
      _ ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * ((G.q.p (x, y) : ℝ) * geomFactor G x y β) * 1 :=
          mul_le_mul_of_nonneg_left habs hcoef
      _ = _ := by ring
  calc (∑ x : X, (G.q.p (x, y) : ℝ) * betaTerm G P x y β)
      ≤ ∑ x : X, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
          * ((G.q.p (x, y) : ℝ) * geomFactor G x y β) := Finset.sum_le_sum fun x _ => hstep x
    _ = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
          * ∑ x : X, (G.q.p (x, y) : ℝ) * geomFactor G x y β := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Parseval over the discarded `β`. -/
theorem sum_bigBetas_fhat_sq_le_one (G : ProjectionGame X Y A B)
    (P : PCP.Hastad.InnerProof G) (y : Y) (S : ℕ) :
    (∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2) ≤ 1 := by
  classical
  calc (∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2)
      ≤ ∑ β : Finset B, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun β _ _ => sq_nonneg _)
    _ = 1 := PCP.Hastad.Fourier.signEval_parseval (α := B) (P.right y)

omit [DecidableEq X] [DecidableEq Y] in
/-- **The discarded tail at one question of `P₁`.** -/
theorem sum_x_bigBetaSum_le (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) (y : Y) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ β : Finset B, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ≠ 0 → S ≤ β.card →
      (∑ x : X, (G.q.p (x, y) : ℝ) * geomFactor G x y β)
        ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ)) :
    (∑ x : X, (G.q.p (x, y) : ℝ) * bigBetaSum G P S x y)
      ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ) := by
  classical
  have hQ : (0 : ℝ) ≤ ∑ x : X, (G.q.p (x, y) : ℝ) :=
    Finset.sum_nonneg fun x _ => q_nonneg G (x, y)
  have hcQ : (0 : ℝ) ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ) := mul_nonneg hc hQ
  have hswap : (∑ x : X, (G.q.p (x, y) : ℝ) * bigBetaSum G P S x y)
      = ∑ β ∈ bigBetas (B := B) S, ∑ x : X, (G.q.p (x, y) : ℝ) * betaTerm G P x y β := by
    unfold bigBetaSum
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hterm : ∀ β ∈ bigBetas (B := B) S,
      (∑ x : X, (G.q.p (x, y) : ℝ) * betaTerm G P x y β)
        ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) := by
    intro β hβ
    by_cases hz : Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β = 0
    · have hzero : ∀ x : X, (G.q.p (x, y) : ℝ) * betaTerm G P x y β = 0 := by
        intro x
        rw [betaTerm_eq_geomFactor, hz]
        ring
      rw [Finset.sum_congr rfl fun x _ => hzero x, Finset.sum_const_zero, hz]
      simp
    · refine sum_x_betaTerm_le G P y β (h β hz ?_)
      simpa [bigBetas, Finset.mem_filter] using hβ
  rw [hswap]
  calc (∑ β ∈ bigBetas (B := B) S, ∑ x : X, (G.q.p (x, y) : ℝ) * betaTerm G P x y β)
      ≤ ∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
          * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2)
          * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_bigBetas_fhat_sq_le_one G P y S) hcQ
    _ = _ := one_mul _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem sum_y_sum_x_q_eq_one (G : ProjectionGame X Y A B) :
    (∑ y : Y, ∑ x : X, (G.q.p (x, y) : ℝ)) = 1 := by
  rw [← sum_q_eq_one G, Fintype.sum_prod_type]
  exact (Finset.sum_comm).symm

omit [DecidableEq X] [DecidableEq Y] in
/-- **The discarded tail, aggregated.**  This is the only way Håstad's Lemma 6.9 is used. -/
theorem outerBigBetaSum_le_of_edge (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (y : Y) (β : Finset B), Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ≠ 0 →
      S ≤ β.card →
      (∑ x : X, (G.q.p (x, y) : ℝ) * geomFactor G x y β)
        ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ)) :
    outerBigBetaSum G P S ≤ c := by
  have hswap : outerBigBetaSum G P S
      = ∑ y : Y, ∑ x : X, (G.q.p (x, y) : ℝ) * bigBetaSum G P S x y := by
    unfold outerBigBetaSum
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hswap]
  calc (∑ y : Y, ∑ x : X, (G.q.p (x, y) : ℝ) * bigBetaSum G P S x y)
      ≤ ∑ y : Y, c * ∑ x : X, (G.q.p (x, y) : ℝ) :=
        Finset.sum_le_sum fun y _ => sum_x_bigBetaSum_le G P S y hc (h y)
    _ = c * ∑ y : Y, ∑ x : X, (G.q.p (x, y) : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = c := by rw [sum_y_sum_x_q_eq_one, mul_one]

/-! ## Markov: from `E[|π(β)|⁻¹] ≤ M` to `E[2^{1−|π(β)|/2}] ≤ c`

Håstad–Khot, the paragraph after `(eq size pi)`: "Since `E[|π(β)|^{-1}] ≤ δ/4(6+2log δ^{-1})`
we conclude that the probability that `|π(β)| ≤ 6+2log δ^{-1}` is upper bounded by `δ/4`.  Thus
`E_U[2^{1−|π(β)|/2}] ≤ Pr[|π(β)| ≤ 6+2 log δ^{-1}] + 2^{-2-log δ^{-1}} ≤ δ/4 + δ/4`."

This subsection is that derivation, in the weighted (unnormalized) form the aggregation above
uses.  Nothing here is specific to the two-prover protocol. -/

theorem half_rpow_eq (s : ℝ) : (1 / 2 : ℝ) ^ s = (2 : ℝ) ^ (-s) := by
  rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]

theorem sqrt_half_pow_eq_rpow (n : ℕ) :
    Real.sqrt ((1 / 2 : ℝ) ^ n) = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 / 2 : ℝ) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), half_rpow_eq]
  congr 1
  ring

/-- Above the Markov threshold the geometric factor is small: if `t ≤ n` then
`2·2^{−n/2} ≤ 2·2^{−t/2}`. -/
theorem two_sqrt_half_pow_le {t : ℝ} {n : ℕ} (h : t ≤ (n : ℝ)) :
    2 * Real.sqrt ((1 / 2 : ℝ) ^ n) ≤ 2 * (2 : ℝ) ^ (-t / 2) := by
  rw [sqrt_half_pow_eq_rpow]
  have hmono : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ (2 : ℝ) ^ (-t / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- **Markov's inequality**, in the weighted form: if the average of `|π(β)|⁻¹` is at most `M`
then the weight carried by the questions with `|π(β)| ≤ t` is at most `t M` times the total. -/
theorem markov_small_mass {ι : Type*} [Fintype ι] (w : ι → ℝ) (k : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, 1 ≤ k i) {t M : ℝ} (ht : 0 < t)
    (hmom : (∑ i, w i * ((k i : ℝ))⁻¹) ≤ M * ∑ i, w i) :
    (∑ i ∈ Finset.univ.filter fun i => (k i : ℝ) ≤ t, w i) ≤ t * (M * ∑ i, w i) := by
  classical
  have hstep : ∀ i ∈ Finset.univ.filter fun i => (k i : ℝ) ≤ t,
      w i / t ≤ w i * ((k i : ℝ))⁻¹ := by
    intro i hi
    have hle : (k i : ℝ) ≤ t := (Finset.mem_filter.mp hi).2
    have hk1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk i
    have hkpos : (0 : ℝ) < (k i : ℝ) := by linarith
    have hinv : 1 / t ≤ ((k i : ℝ))⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hkpos hle
    calc w i / t = w i * (1 / t) := by ring
      _ ≤ w i * ((k i : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (hw i)
  have h1 : (∑ i ∈ Finset.univ.filter fun i => (k i : ℝ) ≤ t, w i) / t
      ≤ ∑ i ∈ Finset.univ.filter fun i => (k i : ℝ) ≤ t, w i * ((k i : ℝ))⁻¹ := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hstep
  have h2 : (∑ i ∈ Finset.univ.filter fun i => (k i : ℝ) ≤ t, w i * ((k i : ℝ))⁻¹)
      ≤ ∑ i, w i * ((k i : ℝ))⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (hw i) (by positivity))
  have h3 := le_trans (le_trans h1 h2) hmom
  rw [div_le_iff₀ ht] at h3
  linarith

/-- **The Markov step.**  Splitting the questions at the threshold `t`, the geometric factor is at
most `2` below it (where the weight is small, by `markov_small_mass`) and at most `2·2^{−t/2}`
above it. -/
theorem markov_geom_bound {ι : Type*} [Fintype ι] (w : ι → ℝ) (k : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, 1 ≤ k i) {t M c : ℝ} (ht : 0 < t)
    (hmom : (∑ i, w i * ((k i : ℝ))⁻¹) ≤ M * ∑ i, w i)
    (h1 : 2 * (t * M) ≤ c / 2) (h2 : 2 * (2 : ℝ) ^ (-t / 2) ≤ c / 2) :
    (∑ i, w i * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (k i)))) ≤ c * ∑ i, w i := by
  classical
  have hW : (0 : ℝ) ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hγ : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (-t / 2) := by positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
    (fun i => (k i : ℝ) ≤ t) (fun i => w i * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (k i))))
  -- below the threshold: the geometric factor is at most `2`
  have hlow : (∑ i ∈ Finset.univ.filter fun i => (k i : ℝ) ≤ t,
        w i * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (k i))))
      ≤ 2 * ∑ i ∈ Finset.univ.filter fun i => (k i : ℝ) ≤ t, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := geom_factor_le_two (k := k i)
    calc w i * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (k i))) ≤ w i * 2 :=
          mul_le_mul_of_nonneg_left this (hw i)
      _ = 2 * w i := by ring
  -- above the threshold: the geometric factor is at most `2·2^{−t/2}`
  have hhigh : (∑ i ∈ Finset.univ.filter fun i => ¬ ((k i : ℝ) ≤ t),
        w i * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (k i))))
      ≤ (2 * (2 : ℝ) ^ (-t / 2)) * ∑ i, w i := by
    have hstep : ∀ i ∈ Finset.univ.filter fun i => ¬ ((k i : ℝ) ≤ t),
        w i * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (k i))) ≤ (2 * (2 : ℝ) ^ (-t / 2)) * w i := by
      intro i hi
      have hgt : t ≤ (k i : ℝ) := le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2)
      calc w i * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (k i)))
          ≤ w i * (2 * (2 : ℝ) ^ (-t / 2)) :=
            mul_le_mul_of_nonneg_left (two_sqrt_half_pow_le hgt) (hw i)
        _ = _ := by ring
    calc (∑ i ∈ Finset.univ.filter fun i => ¬ ((k i : ℝ) ≤ t),
          w i * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (k i))))
        ≤ ∑ i ∈ Finset.univ.filter fun i => ¬ ((k i : ℝ) ≤ t),
            (2 * (2 : ℝ) ^ (-t / 2)) * w i := Finset.sum_le_sum hstep
      _ = (2 * (2 : ℝ) ^ (-t / 2))
            * ∑ i ∈ Finset.univ.filter fun i => ¬ ((k i : ℝ) ≤ t), w i :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (2 : ℝ) ^ (-t / 2)) * ∑ i, w i := by
          refine mul_le_mul_of_nonneg_left ?_ hγ
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => hw i)
  have hmass := markov_small_mass w k hw hk ht hmom
  nlinarith [hW, hγ]

/-- `1/2 ≤ log 2`, from `log x ≤ x − 1` at `x = 1/2`.  (Enough for the estimate below; it avoids
importing the numerical bounds of `Mathlib.Analysis.Complex.ExponentialBounds`.) -/
theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

theorem log_two_pos' : (0 : ℝ) < Real.log 2 := by
  have := half_le_log_two; linarith

theorem log2_inv_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 ≤ log2 δ⁻¹ := by
  have h1 : (1 : ℝ) ≤ δ⁻¹ := by
    rw [← one_div, le_div_iff₀ hδ0]; linarith
  have h2 := Real.log_nonneg h1
  have h3 := log_two_pos'
  unfold log2
  positivity

/-! ## Håstad's Lemma 6.9

The remaining ingredient of Lemma 3.2 is the estimate that justifies the big-`β` truncation.  It is
a theorem of a different paper, proved at the `ε = 1` specialisation this file needs in the
`Hardness.HastadKhot.ProjShrink` modules. -/

/-- The paper's `S_δ`.  Håstad–Khot takes `S_δ = (4(6 + 2 log δ^{-1})/δ)^{1/c}` with
`c = 1/35` the constant of Håstad's Lemma 6.9; we round up to a natural number, take the slightly
larger numerator `8` that the constants below need, and force `S_δ ≥ 1`. -/
def hkTrunc (δ : ℝ) : ℕ :=
  max 1 ⌈(8 * (6 + 2 * log2 δ⁻¹) / δ) ^ (35 : ℕ)⌉₊

theorem one_le_hkTrunc (δ : ℝ) : 1 ≤ hkTrunc δ := le_max_left _ _

theorem hkTrunc_pos (δ : ℝ) : 0 < hkTrunc δ := one_le_hkTrunc δ

/-! ### The two constants of the truncation

`S_δ` is chosen so that the two halves of the Markov step each contribute `δ/4`. -/

/-- The paper's Markov threshold `t = 6 + 2 log₂ δ^{-1}`. -/
def hkThreshold (δ : ℝ) : ℝ := 6 + 2 * log2 δ⁻¹

theorem hkThreshold_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 < hkThreshold δ := by
  have := log2_inv_nonneg hδ0 hδ1
  unfold hkThreshold
  linarith

theorem two_rpow_neg_log2_inv {δ : ℝ} (hδ0 : 0 < δ) : (2 : ℝ) ^ (-(log2 δ⁻¹)) = δ := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos'
  have h : -(log2 δ⁻¹) = Real.log δ / Real.log 2 := by
    unfold log2
    rw [Real.log_inv]
    ring
  rw [h, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    show Real.log 2 * (Real.log δ / Real.log 2) = Real.log δ by field_simp]
  exact Real.exp_log hδ0

/-- **The far half of the Markov step is exactly `δ/4`**: `2·2^{−t/2} = δ/4` at the paper's
threshold `t = 6 + 2 log₂ δ^{-1}`. -/
theorem two_rpow_neg_hkThreshold {δ : ℝ} (hδ0 : 0 < δ) :
    2 * (2 : ℝ) ^ (-(hkThreshold δ) / 2) = δ / 4 := by
  have hsplit : -(hkThreshold δ) / 2 = (-3 : ℝ) + -(log2 δ⁻¹) := by
    unfold hkThreshold; ring
  have h8 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [hsplit, Real.rpow_add (by norm_num), two_rpow_neg_log2_inv hδ0, h8]
  ring

/-- `S_δ ≥ (8t/δ)^{35}`: this is what `hkTrunc` was defined to be. -/
theorem hkTruncBase_pow_le (δ : ℝ) :
    (8 * hkThreshold δ / δ) ^ (35 : ℕ) ≤ ((hkTrunc δ : ℕ) : ℝ) := by
  have hceil : ((⌈(8 * (6 + 2 * log2 δ⁻¹) / δ) ^ (35 : ℕ)⌉₊ : ℕ) : ℝ)
      ≤ ((hkTrunc δ : ℕ) : ℝ) := by
    have : (⌈(8 * (6 + 2 * log2 δ⁻¹) / δ) ^ (35 : ℕ)⌉₊ : ℕ) ≤ hkTrunc δ := le_max_right _ _
    exact_mod_cast this
  exact le_trans (Nat.le_ceil _) hceil

/-- Raising to the power `−1/35` turns `R^{35} ≤ N` into `N^{−1/35} ≤ R^{-1}`. -/
theorem rpow_neg_inv_le {R N : ℝ} (hR : 0 < R) (hN : R ^ (35 : ℕ) ≤ N) :
    N ^ (-(1 : ℝ) / 35) ≤ R⁻¹ := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hstep : (R ^ (35 : ℕ)) ^ ((1 : ℝ) / 35) ≤ N ^ ((1 : ℝ) / 35) :=
    Real.rpow_le_rpow (by positivity) hN (by norm_num)
  have hsimp : (R ^ (35 : ℕ)) ^ ((1 : ℝ) / 35) = R := by
    rw [← Real.rpow_natCast R 35, ← Real.rpow_mul (le_of_lt hR)]
    norm_num
  rw [hsimp] at hstep
  have hpow0 : (0 : ℝ) < N ^ ((1 : ℝ) / 35) := Real.rpow_pos_of_pos hN0 _
  have hneg : N ^ (-(1 : ℝ) / 35) = (N ^ ((1 : ℝ) / 35))⁻¹ := by
    rw [show (-(1 : ℝ) / 35) = -((1 : ℝ) / 35) by ring, Real.rpow_neg (le_of_lt hN0)]
  rw [hneg, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le hR hstep

/-- **The near half of the Markov step is at most `δ/4`.**  This is where `S_δ` is used: a `β` of
size at least `S_δ` has `|β|^{−1/35} ≤ δ/(8t)`. -/
theorem markov_moment_const {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {N : ℝ}
    (hN : ((hkTrunc δ : ℕ) : ℝ) ≤ N) :
    2 * (hkThreshold δ * N ^ (-(1 : ℝ) / 35)) ≤ (δ / 2) / 2 := by
  have ht := hkThreshold_pos hδ0 hδ1
  have hR : 0 < 8 * hkThreshold δ / δ := by positivity
  have hle := rpow_neg_inv_le hR (le_trans (hkTruncBase_pow_le δ) hN)
  have hinv : (8 * hkThreshold δ / δ)⁻¹ = δ / (8 * hkThreshold δ) := by
    rw [inv_div]
  rw [hinv] at hle
  have hmul : hkThreshold δ * N ^ (-(1 : ℝ) / 35)
      ≤ hkThreshold δ * (δ / (8 * hkThreshold δ)) :=
    mul_le_mul_of_nonneg_left hle (le_of_lt ht)
  have hval : hkThreshold δ * (δ / (8 * hkThreshold δ)) = δ / 8 := by
    field_simp
  rw [hval] at hmul
  linarith

/-! ### Håstad's Lemma 6.9 -/

/-- **The paper's `φ_W`**: the answers of `P₁` that satisfy all `u` chosen clauses.  Håstad–Khot
§3: "let `φ_W` be the conjunction of the clauses chosen … we assume that `B` is folded over true
and conditioned upon `φ_W`". -/
def satAnswers {Var : Type*} (φ : CNF3 Var) {u : ℕ} (y : Fin u → Fin φ.numClauses) :
    BoolCube (Fin u → Fin 3 → Bool) :=
  fun b => decide (∀ j, (φ.clause (y j)).SatBy (b j))

/-- **The honest proofs satisfy the conditioning hypothesis.**  The long code of an answer of `P₁`
that satisfies its `u` clauses is conditioned upon `φ_W`.  Together with
`PCP.Hastad.InnerProof.dictator_right_folded` this shows that the proofs used for completeness
satisfy the hypotheses of `basicTest_soundness`. -/
theorem conditioned_dictator {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] {u : ℕ}
    (σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
      (Fin u → Fin 3 → Bool))
    (hσ : ∀ (y : Fin u → Fin φ.numClauses) (j : Fin u), (φ.clause (y j)).SatBy (σ.2 y j))
    (y : Fin u → Fin φ.numClauses) :
    Conditioned ((PCP.Hastad.InnerProof.dictator (twoPP φ u) σ).right y) (satAnswers φ y) := by
  intro f
  have hy : satAnswers φ y (σ.2 y) = true := by
    simpa [satAnswers] using hσ y
  show f (σ.2 y) = (f (σ.2 y) && satAnswers φ y (σ.2 y))
  rw [hy, Bool.and_true]

/-- **Håstad, *Some optimal inapproximability results*, JACM 48 (2001), Lemma 6.9**, displayed as
`(eq size pi)` in Håstad–Khot:

`E_U[|π(β)|^{-1}] ≤ |β|^{-c}` for an absolute constant `c` (`c = 1/35` suffices), the expectation
being over the choice of `U` for any fixed `W`.  Here it is written unnormalized, with the weights
`q(x, y)` of the question distribution of `2PP(u)` on both sides; that is the form the Markov step
`markov_geom_bound` uses, and it avoids naming the conditional distribution of `U` given `W`.

This is a theorem of a different paper, about how the projection of the two-prover protocol
shrinks a set of assignments; it is proved in the `Hardness.HastadKhot.ProjShrink` modules,
following Håstad's Appendix A.  The paper states it with a parameter `ε`, in terms of
`S^U_ε(β) = ε ∑_x min(s_x, ε⁻¹)`; what is proved, and all that is used here, is the case
`ε = 1`, where `S^U_1(β) = |π_U(β)|` exactly.  `Hardness.HastadKhot.ProjShrink.sum_inv_projCard_le`
is that statement for the coordinate restriction, and `hastad_lemma_6_9_of_core` transports it to
the question distribution of `2PP(u)`.

**Encoding.**  In the paper `W` is the *variable set* of the `u` chosen clauses and an answer of
`P₁` is an assignment to `W`; here (as in `ProjectionGame.parallelRepeat`) an answer is a `u`-tuple
of per-clause assignments, so `β ⊆ ∏_{j<u} {−1,1}^{3}` and `hsat` confines it to `∏_j Sat(C_{y_j})`.
The `u` positions read are independent and uniform, and `Clause3.posOf_var` makes the queried
variable `x j` determine the position read in clause `y j`.  This is the case of Lemma 6.9 in which
the `u` chosen clauses are variable-disjoint; the general case of the paper's statement is
stronger, since sharing a variable only constrains `P₁`'s answers further.

**The `hsat` hypothesis.**  `(twoPP φ u).proj x y` is not a coordinate restriction: it *repairs*
`P₁`'s answer into a clause-satisfying one first (`Clause3.repair`), and `repair` is two-to-one
over `C.val`: it identifies the unique falsifying assignment of a clause with `C.val`.  Without
`hsat` the statement is false, and so is the aggregated bound below: see
`Hardness.HastadKhot.repair_refutes_unconditioned_outerBigBetaSum_le` for an explicit `β` of size
`2^u − 1` whose image is a single point.  On answers that satisfy their clauses `repair` is the
identity (`Clause3.repair_of_satBy`), so on those the projection is the paper's coordinate
restriction and Lemma 6.9 applies verbatim.  `hsat` is what conditioning `B_W` upon `φ_W` gives,
via `Conditioned.true_of_fhat_ne_zero`. -/
theorem hastad_lemma_6_9 {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (y : Fin u → Fin φ.numClauses) (β : Finset (Fin u → Fin 3 → Bool))
    (hne : β.Nonempty)
    (hsat : ∀ b ∈ β, ∀ j, (φ.clause (y j)).SatBy (b j)) :
    (∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ)
        * (((projImage ((twoPP φ u).proj x y) β).card : ℝ))⁻¹)
      ≤ (β.card : ℝ) ^ (-(1 : ℝ) / 35)
          * ∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ) :=
  hastad_lemma_6_9_of_core φ u y β hne hsat

/-- **The `S_δ` truncation is legitimate**: the `β` of size at least `S_δ` contribute at most
`δ/2` to `(eq pi sum)`.

The hypotheses are the paper's: `B_W` is folded over true and conditioned upon `φ_W`
(Håstad–Khot §3).  Conditioning confines the Fourier support of `B_W` to sets of *satisfying*
answers (`Conditioned.true_of_fhat_ne_zero`, the paper's lemma on conditioned tables), on which
the game's repaired projection agrees with the paper's coordinate restriction.  It cannot be
dropped: without it the statement is false, see `repair_refutes_unconditioned_outerBigBetaSum_le`.

The only input from another paper is Håstad's Lemma 6.9 (`hastad_lemma_6_9`), used in the form
Håstad–Khot cites it, `E_U[|π(β)|^{-1}] ≤ |β|^{-1/35}`. -/
theorem twoPP_outerBigBetaSum_le {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hcond : ∀ y, Conditioned (P.right y) (satAnswers φ y))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    outerBigBetaSum (twoPP φ u) P (hkTrunc δ) ≤ δ / 2 := by
  classical
  refine outerBigBetaSum_le_of_edge _ _ _ (by linarith) ?_
  intro y β hne0 hcard
  have hβne : β.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (hkTrunc_pos δ) hcard)
  have hk : ∀ x : Fin u → Var, 1 ≤ (projImage ((twoPP φ u).proj x y) β).card := by
    intro x
    refine Finset.card_pos.mpr ?_
    obtain ⟨b, hb⟩ := hβne
    exact ⟨_, Finset.mem_image_of_mem _ hb⟩
  have hsat : ∀ b ∈ β, ∀ j, (φ.clause (y j)).SatBy (b j) := by
    intro b hb
    have h := (hcond y).true_of_fhat_ne_zero hne0 b hb
    have h' : satAnswers φ y b = true := h
    simpa [satAnswers] using h'
  have hmom := hastad_lemma_6_9 (Var := Var) φ u y β hβne hsat
  have hcardR : ((hkTrunc δ : ℕ) : ℝ) ≤ (β.card : ℝ) := by exact_mod_cast hcard
  have h1 := markov_moment_const hδ0 hδ1 hcardR
  have h2 : 2 * (2 : ℝ) ^ (-(hkThreshold δ) / 2) ≤ (δ / 2) / 2 := by
    rw [two_rpow_neg_hkThreshold hδ0]
    linarith
  exact markov_geom_bound (fun x => ((twoPP φ u).q.p (x, y) : ℝ))
    (fun x => (projImage ((twoPP φ u).proj x y) β).card)
    (fun x => q_nonneg _ (x, y)) hk (hkThreshold_pos hδ0 hδ1) hmom h1 h2

/-! ## Lemma 3.2 -/

/-- The bookkeeping of the final chain, isolated: from `δ ≤ K + T + 2θ`, `T ≤ δ/2`,
`θ = δ/8` and `K ≤ (2S/θ) D` we get `δ²/(64 S) ≤ D`. -/
theorem decoded_lower_bound_arith {δ K T D Sr : ℝ} (hδ0 : 0 < δ) (hS : 1 ≤ Sr)
    (h1 : δ ≤ K + T + 2 * (δ / 8)) (h2 : T ≤ δ / 2)
    (h3 : K ≤ (2 * Sr / (δ / 8)) * D) :
    δ ^ 2 / (64 * Sr) ≤ D := by
  have hS0 : (0 : ℝ) < Sr := lt_of_lt_of_le one_pos hS
  have hK : δ / 4 ≤ K := by linarith
  have hrw : (2 * Sr / (δ / 8)) * D = 16 * Sr * D / δ := by
    field_simp
    ring
  rw [hrw] at h3
  have hD : δ / 4 ≤ 16 * Sr * D / δ := le_trans hK h3
  rw [le_div_iff₀ hδ0] at hD
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 64 * Sr)]
  nlinarith

/-- **Håstad–Khot, Lemma 3.2.**

If the verifier of the basic PCP accepts the folded tables `(A_U)_U`, `(B_W)_W` with probability
`(1 + δ)/2`, then there is a pair of strategies for `P₁` and `P₂` in `2PP(u)` that the verifier of
`2PP(u)` accepts with probability at least `δ²/(64 S_δ)`, the paper's `S_δ^{-1}(δ/4)²`, which is
`δ^{O(1)}`.

The strategy is the paper's: `P₁`, on `W`, picks `β` with probability `B̂_β²` and answers a
uniformly random `y ∈ β`; `P₂`, on `U`, picks `α` with probability `Â_α²` and answers a uniformly
random `x ∈ α`.  Folding makes both sets nonempty, so this is well defined.

The hypotheses on the tables are the paper's (§3): every `A_U` is folded over true, and every `B_W`
is folded over true and conditioned upon `φ_W`; the verifier enforces both by how it reads the
tables (§2.3).  Conditioning is needed: without it `twoPP_outerBigBetaSum_le` is false
(`repair_refutes_unconditioned_outerBigBetaSum_le`), because the game's projection repairs `P₁`'s
answer and so identifies each clause's falsifying assignment with `C.val`.

The only input from another paper is Håstad's Lemma 6.9 (`hastad_lemma_6_9`), which enters only
through `twoPP_outerBigBetaSum_le`. -/
theorem basicTest_soundness {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    (hcond : ∀ y, Conditioned (P.right y) (satAnswers φ y))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hacc : outerAcceptProb (twoPP φ u) P = (1 + δ) / 2) :
    ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
        (Fin u → Fin 3 → Bool),
      δ ^ 2 / (64 * (hkTrunc δ : ℝ)) ≤ (twoPP φ u).winProb σ := by
  classical
  have hθ : (0 : ℝ) < δ / 8 := by linarith
  have hSr : (1 : ℝ) ≤ ((hkTrunc δ : ℕ) : ℝ) := by exact_mod_cast one_le_hkTrunc δ
  have h1 : δ ≤ outerKeptBetaSum (twoPP φ u) P (hkTrunc δ) (δ / 8)
      + outerBigBetaSum (twoPP φ u) P (hkTrunc δ) + 2 * (δ / 8) :=
    le_trans (le_outerBetaSum_of_outerAcceptProb (twoPP φ u) P hright hacc)
      (outerBetaSum_le_kept_add (twoPP φ u) P (hkTrunc δ) (le_of_lt hθ))
  have h2 : outerBigBetaSum (twoPP φ u) P (hkTrunc δ) ≤ δ / 2 :=
    twoPP_outerBigBetaSum_le φ u P hcond hδ0 hδ1
  have h3 : outerKeptBetaSum (twoPP φ u) P (hkTrunc δ) (δ / 8)
      ≤ (2 * ((hkTrunc δ : ℕ) : ℝ) / (δ / 8)) * outerDecodedSum (twoPP φ u) P :=
    outerKeptBetaSum_le_scaled (twoPP φ u) P (hkTrunc δ) hθ hright
  have hD : δ ^ 2 / (64 * ((hkTrunc δ : ℕ) : ℝ)) ≤ outerDecodedSum (twoPP φ u) P :=
    decoded_lower_bound_arith hδ0 hSr h1 h2 h3
  obtain ⟨σ, hσ⟩ := exists_strategy_outerDecodedSum_le (twoPP φ u) P hleft hright
  exact ⟨σ, le_trans hD hσ⟩

/-! ### `δ²/(64 S_δ)` is `δ^{O(1)}` -/

/-- `2 δ log₂(1/δ) ≤ 4` for `0 < δ ≤ 1`: from `log x ≤ x − 1` at `x = δ⁻¹` and `log 2 ≥ 1/2`. -/
theorem two_mul_log2_inv_mul_le {δ : ℝ} (hδ0 : 0 < δ) :
    2 * log2 δ⁻¹ * δ ≤ 4 := by
  have hL := log_two_pos'
  have hLge := half_le_log_two
  have hlog : Real.log δ⁻¹ ≤ δ⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hmul : Real.log δ⁻¹ * δ ≤ (δ⁻¹ - 1) * δ :=
    mul_le_mul_of_nonneg_right hlog (le_of_lt hδ0)
  have hexp : (δ⁻¹ - 1) * δ = 1 - δ := by field_simp
  rw [hexp] at hmul
  have hrw : 2 * log2 δ⁻¹ * δ = (2 * Real.log δ⁻¹ * δ) / Real.log 2 := by
    unfold log2; ring
  rw [hrw, div_le_iff₀ hL]
  nlinarith

theorem hkTrunc_base_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    8 * (6 + 2 * log2 δ⁻¹) / δ ≤ 80 / δ ^ 2 := by
  have ht := two_mul_log2_inv_mul_le hδ0
  rw [div_le_div_iff₀ hδ0 (by positivity)]
  nlinarith [hδ0, hδ1, log2_inv_nonneg hδ0 hδ1]

theorem hkTrunc_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((hkTrunc δ : ℕ) : ℝ) ≤ 2 * (80 / δ ^ 2) ^ 35 := by
  have hb0 : (0 : ℝ) ≤ 8 * (6 + 2 * log2 δ⁻¹) / δ := by
    have := log2_inv_nonneg hδ0 hδ1
    positivity
  have hb := hkTrunc_base_le hδ0 hδ1
  have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
  have hMbase : (1 : ℝ) ≤ 80 / δ ^ 2 := by
    rw [le_div_iff₀ hδ2]
    nlinarith
  have hM1 : (1 : ℝ) ≤ (80 / δ ^ 2) ^ 35 := one_le_pow₀ hMbase
  have hrM : (8 * (6 + 2 * log2 δ⁻¹) / δ) ^ 35 ≤ (80 / δ ^ 2) ^ 35 :=
    pow_le_pow_left₀ hb0 hb 35
  have hr0 : (0 : ℝ) ≤ (8 * (6 + 2 * log2 δ⁻¹) / δ) ^ 35 := by positivity
  have hceil := Nat.ceil_lt_add_one (R := ℝ) hr0
  unfold hkTrunc
  push_cast
  refine max_le (by linarith) ?_
  linarith

/-- **The explicit bound `δ²/(64 S_δ)` of `basicTest_soundness` is `δ^{O(1)}`**, with `C = 252`.
The exponent is absolute: it is quantified before `δ`, and (in `basicTest_soundness_pow` below)
before the variable type, the formula, the number of repetitions and the tables.

The bound is `(δ/2)^C`, not `δ^C`: at `δ = 1` the latter would demand a strategy winning with
probability `1`, which the argument does not give.  A constant factor is allowed by `δ^{O(1)}`.

The chain: `log x ≤ x − 1` at `x = δ⁻¹` together with `log 2 ≥ 1/2` gives `2 δ log₂ δ⁻¹ ≤ 4`, so
`6 + 2 log₂ δ⁻¹ ≤ 10/δ` and the base of `hkTrunc` is at most `80/δ²`; `Nat.ceil_lt_add_one` and
`(80/δ²)^35 ≥ 1` give `hkTrunc δ ≤ 2 · 80^35/δ^70`, whence
`δ²/(64 · hkTrunc δ) ≥ δ^72/(128 · 80^35) ≥ δ^72/2^252 ≥ (δ/2)^252`, the last step because `δ ≤ 1`
and `252 ≥ 72`. -/
theorem exists_absolute_exponent :
    ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (δ / 2) ^ C ≤ δ ^ 2 / (64 * (hkTrunc δ : ℝ)) := by
  refine ⟨252, ?_⟩
  intro δ hδ0 hδ1
  have hSpos : (0 : ℝ) < ((hkTrunc δ : ℕ) : ℝ) := by exact_mod_cast hkTrunc_pos δ
  have hS := hkTrunc_le hδ0 hδ1
  have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
  have hMbase : (1 : ℝ) ≤ 80 / δ ^ 2 := by
    rw [le_div_iff₀ hδ2]; nlinarith
  have hM1 : (1 : ℝ) ≤ (80 / δ ^ 2) ^ 35 := one_le_pow₀ hMbase
  -- replace `hkTrunc δ` by its explicit upper bound
  have hstep1 : δ ^ 2 / (64 * (2 * (80 / δ ^ 2) ^ 35)) ≤ δ ^ 2 / (64 * (hkTrunc δ : ℝ)) := by
    apply div_le_div_of_nonneg_left (le_of_lt hδ2) (by positivity)
    linarith
  -- compute the explicit bound
  have hstep2 : δ ^ 2 / (64 * (2 * (80 / δ ^ 2) ^ 35)) = δ ^ 72 / (128 * 80 ^ 35) := by
    rw [div_pow]
    field_simp
    ring
  -- and compare with `(δ/2)^252`
  have hstep3 : (δ / 2) ^ 252 ≤ δ ^ 72 / (128 * 80 ^ 35) := by
    have hpow : δ ^ 252 ≤ δ ^ 72 :=
      pow_le_pow_of_le_one (le_of_lt hδ0) hδ1 (by norm_num)
    have hden : (128 : ℝ) * 80 ^ 35 ≤ 2 ^ 252 := by norm_num
    have hnum : (0 : ℝ) ≤ δ ^ 72 := by positivity
    calc (δ / 2) ^ 252 = δ ^ 252 / 2 ^ 252 := by rw [div_pow]
      _ ≤ δ ^ 72 / 2 ^ 252 := by
          apply div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ δ ^ 72 / (128 * 80 ^ 35) := by
          apply div_le_div_of_nonneg_left hnum (by positivity) hden
  rw [hstep2] at hstep1
  linarith

/-- **Lemma 3.2 of Håstad–Khot in the paper's `δ^{O(1)}` form.**

There is an absolute constant `C` such that: for every 3-CNF formula `φ`, every number `u` of
repetitions, and every pair of folded table families for `2PP(u)`, if the basic PCP's verifier
accepts with probability `(1 + δ)/2` then some strategy makes the verifier of `2PP(u)` accept with
probability at least `(δ/2)^C`.

The tables carry the paper's §3 hypotheses: `A_U` folded, `B_W` folded and conditioned upon `φ_W`.

The constant `C` is quantified before the variable type, the formula, `u`, the tables and `δ`;
otherwise the statement would be trivial.  `twoPP_value_le` has the same quantifier order. -/
theorem basicTest_soundness_pow :
    ∃ C : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u : ℕ) (P : PCP.Hastad.InnerProof (twoPP φ u)),
      (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
      (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → outerAcceptProb (twoPP φ u) P = (1 + δ) / 2 →
        ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
            (Fin u → Fin 3 → Bool),
          (δ / 2) ^ C ≤ (twoPP φ u).winProb σ := by
  obtain ⟨C, hC⟩ := exists_absolute_exponent
  refine ⟨C, ?_⟩
  intro Var _ _ φ _ u P hleft hright hcond δ hδ0 hδ1 hacc
  obtain ⟨σ, hσ⟩ := basicTest_soundness φ u P hleft hright hcond hδ0 hδ1 hacc
  exact ⟨σ, le_trans (hC δ hδ0 hδ1) hσ⟩

end

end Hardness.HastadKhot
