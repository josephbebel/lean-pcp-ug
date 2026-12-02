import PCP.Max3Lin.Basic

/-!
# The basic query-efficient PCP with perfect completeness

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005) 119–148, §3 "Our basic test".

The paper builds PCPs that read few bits and accept correct proofs of correct theorems with
probability exactly one (perfect completeness), which the long-code test of Håstad's 3-bit PCP
does not give.  The basic test is:

1. the verifier picks `U`, `W` and the projection as in the two-prover protocol;
2. it picks `f, f' : {−1,1}^U → {−1,1}` uniformly;
3. it picks `g, g' : {−1,1}^W → {−1,1}` uniformly and sets
   `h(y) = g(y) · f(π(y)) · (g'(y) ∧ f'(π(y)))`;
4. it accepts iff `B_W(h) = B_W(g) · A_U(f) · (B_W(g') ∧ A_U(f'))`.

Working in `Bool` rather than `{−1,1} ⊆ ℝ`, the `±1` product is `xor` and the paper's `∧` is
`&&`.  This file defines the test and proves the completeness lemma: honest long codes are accepted
with probability one (`basicTest_complete`).  Soundness is proved in the module
`Hardness.HastadKhot.Basic.Soundness`; see the closing section.
-/

namespace Hardness.HastadKhot

open PCP

noncomputable section

variable {U W L R : Type*}

/-! ### Assignment spaces

`L` and `R` below stand for the two *assignment spaces* the tables are long codes of: in the
paper's notation `L = {−1,1}^U` and `R = {−1,1}^W`, so that a table is a function
`BoolCube L → Bool` (a `±1` value for every query function `f : L → {−1,1}`) and the projection is
a map `π : R → L`.

Keeping them abstract, rather than fixing `L = BoolCube U` and `R = BoolCube W`, lets the
analysis be run on a `Games.ProjectionGame`, whose answer spaces are arbitrary finite
types and whose projection `G.proj x y : B → A` is an arbitrary function.  Take
`L := BoolCube U`, `R := BoolCube W`, `π := proj ι` to get the paper's setting verbatim. -/

/-- **Long-code evaluation.**  The long code of an assignment `z` is the table `f ↦ f z`; this is
what an honest prover writes down. -/
def longCodeEval (z : L) : BoolCube L → Bool := fun f => f z

/-- The long code of `z` is folded (`f ↦ f z` anticommutes with negating the query). -/
theorem folded_longCodeEval (z : L) :
    ∀ f : BoolCube L, longCodeEval z (fun x => ! f x) = ! longCodeEval z f :=
  fun _ => rfl

/-- The projection of a `W`-assignment to a `U`-assignment, along an inclusion of variables
`ι : U → W`.  This is the map `π` of the two-prover protocol, in the special case where the
projection is a coordinate restriction. -/
def proj (ι : U → W) (y : BoolCube W) : BoolCube U := fun a => y (ι a)

/-- **The third query `h`** built by the verifier in step 3:
`h(y) = g(y) · f(π(y)) · (g'(y) ∧ f'(π(y)))`.

`π : R → L` is the map taking an assignment of the `W`-variables to the induced assignment of the
`U`-variables.  It is kept abstract rather than fixed to be the coordinate restriction `proj ι`:
in the projection-game model of `Hardness.HastadKhot.TwoProver` the answer of `P₁` is first
*repaired* into a clause-satisfying assignment, so the protocol's projection is not a coordinate
map.  Nothing in the analysis uses more than that `π` is a function. -/
def thirdQuery (π : R → L) (f f' : BoolCube L) (g g' : BoolCube R) : BoolCube R :=
  fun y => xor (g y) (xor (f (π y)) (g' y && f' (π y)))

/-- For the coordinate restriction `proj ι` this is the third query of the paper's basic test,
verbatim. -/
theorem thirdQuery_proj (ι : U → W) (f f' : BoolCube (BoolCube U))
    (g g' : BoolCube (BoolCube W)) :
    thirdQuery (proj ι) f f' g g'
      = fun y => xor (g y) (xor (f (proj ι y)) (g' y && f' (proj ι y))) := rfl

/-- **The acceptance predicate of the basic test** (step 4), for arbitrary proof tables
`A : BoolCube L → Bool` and `B : BoolCube R → Bool`. -/
def BasicTestAccepts (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f f' : BoolCube L) (g g' : BoolCube R) : Prop :=
  B (thirdQuery π f f' g g') = xor (B g) (xor (A f) (B g' && A f'))

/-- **Perfect completeness of the basic PCP** (Håstad–Khot, the completeness lemma of §3).

If the two tables are honest long codes of a *single* global assignment `z` (`A` of its
restriction to `U`, `B` of its restriction to `W`), then the test accepts for every choice of
`f, f', g, g'`.  So the completeness is exactly `1`, not `1 − o(1)`.

The proof is the paper's: `B(h) = h(z)`, and `h` was defined to make that equal the right-hand
side.  In this formalization it holds by unfolding the definitions. -/
theorem basicTest_complete (π : R → L) (z : R) (f f' : BoolCube L) (g g' : BoolCube R) :
    BasicTestAccepts π (longCodeEval (π z)) (longCodeEval z) f f' g g' := by
  unfold BasicTestAccepts longCodeEval thirdQuery
  rfl

/-- The same statement in the form "the test never rejects an honest pair of tables". -/
theorem basicTest_never_rejects (π : R → L) (z : R) :
    ∀ f f' : BoolCube L, ∀ g g' : BoolCube R,
      BasicTestAccepts π (longCodeEval (π z)) (longCodeEval z) f f' g g' :=
  fun f f' g g' => basicTest_complete π z f f' g g'

/-- Perfect completeness for the paper's coordinate restriction `π = proj ι`, verbatim: the tables
are the long codes of the restrictions of a single global assignment `z` of the `W`-variables. -/
theorem basicTest_complete_proj (ι : U → W) (z : BoolCube W)
    (f f' : BoolCube (BoolCube U)) (g g' : BoolCube (BoolCube W)) :
    BasicTestAccepts (proj ι) (longCodeEval (proj ι z)) (longCodeEval z) f f' g g' :=
  basicTest_complete (proj ι) z f f' g g'

/-! ## Soundness

Håstad–Khot Lemma 3.2: if the verifier accepts with probability `(1 + δ)/2` then there is a
strategy for the two provers in the two-prover protocol accepting with probability bounded below
in terms of `δ`.  The proof is the Fourier analysis of §3, using folding and conditioning to
remove the low-degree coefficients.

This file does not state soundness.  The module `Hardness.HastadKhot.Basic.Fourier` sets up the
probability space over `(f, f', g, g')` at a fixed question pair and proves the paper's chain
`(equ1) → (eq extra accept) → (eq 4 terms) → (eq cs standard) → (eq pi sum)`, in the form for
folded tables (`Hardness.HastadKhot.le_foldedBetaSum_of_acceptProb`).  The module
`Hardness.HastadKhot.Basic.Soundness` then takes the outer average over the question pair,
performs the `S_δ` truncation and reads off the prover strategy, ending at
`Hardness.HastadKhot.basicTest_soundness` and `Hardness.HastadKhot.basicTest_soundness_pow`.  Its
one input from another paper, Håstad's Lemma 6.9, is `Hardness.HastadKhot.hastad_lemma_6_9`,
proved in the `Hardness.HastadKhot.ProjShrink` modules. -/

end

end Hardness.HastadKhot
