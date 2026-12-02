import Hardness.HastadKhot.Basic.Soundness

/-!
# The basic PCP of Håstad–Khot §3 is a gap test

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.

The module `Hardness.HastadKhot.Basic.Test` proves perfect completeness pointwise
(`basicTest_complete`), and `Hardness.HastadKhot.Basic.Soundness` proves Lemma 3.2: an acceptance
probability of `(1 + δ)/2` yields a strategy for `2PP(u)` of value `δ^{O(1)}`.  This file combines
them with the decay of the value of the repeated two-prover protocol
(`Hardness.HastadKhot.twoPP_value_le`: the value of `2PP(u)` is at most `d^u`) into soundness and
completeness statements about the PCP:

* `basicTest_sound`: for every `δ`, once `u` is large enough, no folded and conditioned proof
  makes the verifier accept with probability more than `(1 + δ)/2`, provided the formula is at
  most `c`-satisfiable for a fixed `c < 1`.
* `outerAcceptProb_honest_eq_one`: on a satisfiable formula the honest long-code proof is
  accepted with probability exactly `1`.
* `basicTest_gap`: the two together, a `3`-query test with perfect completeness and soundness
  `1/2 + δ/2`.

The soundness argument is the contrapositive of Lemma 3.2.  It uses the `δ^{O(1)}` form
`basicTest_soundness_pow` rather than the explicit `δ²/(64 S_δ)`: the extraction is applied at the
bias `δ' = 2·acceptProb − 1` of the given proof, and comparing the resulting bound with the one at
`δ` needs monotonicity in the parameter, which is immediate for `(δ/2)^C` and would need an
argument about `S_δ` for the explicit form.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-! ## The acceptance probability is a probability -/

theorem cube_avg_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {f : BoolCube ι → ℝ}
    (h : ∀ x, f x ≤ 1) : Boolean.Cube.avg f ≤ 1 :=
  le_trans (Boolean.Cube.avg_le_avg h) (le_of_eq (PCP.Hastad.Fourier.cube_avg_const 1))

theorem acceptProb_le_one (π : R → L) (A' : BoolCube L → Bool) (B' : BoolCube R → Bool) :
    acceptProb π A' B' ≤ 1 := by
  classical
  unfold acceptProb
  refine cube_avg_le_one fun f' => cube_avg_le_one fun g' => cube_avg_le_one fun f =>
    cube_avg_le_one fun g => ?_
  split <;> norm_num

omit [DecidableEq X] [DecidableEq Y] in
omit [DecidableEq X] [DecidableEq Y] in
theorem outerAcceptProb_le_one (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) :
    outerAcceptProb G P ≤ 1 := by
  classical
  unfold outerAcceptProb
  calc ∑ xy : X × Y, (G.q.p xy : ℝ) * acceptProb (G.proj xy.1 xy.2) (P.left xy.1) (P.right xy.2)
      ≤ ∑ xy : X × Y, (G.q.p xy : ℝ) * 1 := by
        refine Finset.sum_le_sum fun xy _ => ?_
        exact mul_le_mul_of_nonneg_left (acceptProb_le_one _ _ _) (q_nonneg G xy)
    _ = 1 := by simpa using sum_q_eq_one G

/-! ## Soundness -/

/-- **The basic PCP is sound.**

Fix `c < 1` and `δ > 0`.  For all large `u`, every folded and conditioned proof for a formula that
is at most `c`-satisfiable is accepted with probability at most `(1 + δ)/2`.

This is Lemma 3.2 read backwards and composed with `twoPP_value_le`: a proof accepted with
probability `(1 + δ')/2` yields a strategy for `2PP(u)` of value at least `(δ'/2)^C`, while
`2PP(u)` has value at most `d^u` with `d < 1`; taking `u` with `d^u < (δ/2)^C` forces `δ' ≤ δ`. -/
theorem basicTest_sound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u : ℕ), u₀ ≤ u →
      (∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
      ∀ P : PCP.Hastad.InnerProof (twoPP φ u),
        (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
        (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
        outerAcceptProb (twoPP φ u) P ≤ (1 + δ) / 2 := by
  obtain ⟨C, hC⟩ := basicTest_soundness_pow
  obtain ⟨d, hd0, hd1, hval⟩ := twoPP_value_le hc0 hc1
  obtain ⟨u₀, hu₀⟩ : ∃ n : ℕ, d ^ n < (δ / 2) ^ C :=
    exists_pow_lt_of_lt_one (by positivity) hd1
  refine ⟨u₀, ?_⟩
  intro Var hFin hDec φ hNZ u hu hsat P hleft hright hcond
  by_contra hgt
  rw [not_le] at hgt
  have hle1 := outerAcceptProb_le_one (twoPP φ u) P
  obtain ⟨σ, hσ⟩ := hC Var hFin hDec φ hNZ u P hleft hright hcond
    (2 * outerAcceptProb (twoPP φ u) P - 1) (by linarith) (by linarith) (by ring)
  have h1 : (twoPP φ u).winProb σ ≤ (twoPP φ u).value :=
    ProjectionGame.strategyValue_le_value _ _
  have h2 : (twoPP φ u).value ≤ d ^ u := hval Var hFin hDec φ hNZ u hsat
  have h3 : d ^ u ≤ d ^ u₀ := pow_le_pow_of_le_one hd0 (le_of_lt hd1) hu
  have h4 : (δ / 2) ^ C ≤ ((2 * outerAcceptProb (twoPP φ u) P - 1) / 2) ^ C :=
    pow_le_pow_left₀ (by positivity) (by linarith) C
  linarith

/-! ## Completeness, at the level of the whole proof -/

omit [DecidableEq X] [DecidableEq Y] in
omit [DecidableEq X] [DecidableEq Y] in
/-- **A proof made of honest long codes of a winning strategy is always accepted.**

`basicTest_complete` says the test accepts pointwise whenever the two tables are the long codes of
an answer and *its projection*; the hypothesis here is exactly that the strategy wins at every
question pair the verifier can ask. -/
theorem outerAcceptProb_dictator_eq_one (G : ProjectionGame X Y A B) (σ : Strategy X Y A B)
    (hwin : ∀ x y, G.q.p (x, y) ≠ 0 → σ.1 x = G.proj x y (σ.2 y)) :
    outerAcceptProb G (PCP.Hastad.InnerProof.dictator G σ) = 1 := by
  classical
  unfold outerAcceptProb
  have hterm : ∀ xy : X × Y, (G.q.p xy : ℝ)
      * acceptProb (G.proj xy.1 xy.2) ((PCP.Hastad.InnerProof.dictator G σ).left xy.1)
          ((PCP.Hastad.InnerProof.dictator G σ).right xy.2) = (G.q.p xy : ℝ) := by
    rintro ⟨x, y⟩
    by_cases hq : G.q.p (x, y) = 0
    · rw [hq]
      simp
    · have hone : acceptProb (G.proj x y) (longCodeEval (σ.1 x)) (longCodeEval (σ.2 y)) = 1 := by
        rw [hwin x y hq]
        unfold acceptProb
        have hcomp : ∀ f' : BoolCube A, ∀ g' : BoolCube B, ∀ f : BoolCube A, ∀ g : BoolCube B,
            (if BasicTestAccepts (G.proj x y) (longCodeEval (G.proj x y (σ.2 y)))
                (longCodeEval (σ.2 y)) f f' g g' then (1 : ℝ) else 0) = 1 := by
          intro f' g' f g
          rw [ite_eq_left (basicTest_complete (G.proj x y) (σ.2 y) f f' g g')]
        simp only [hcomp]
        simp [PCP.Hastad.Fourier.cube_avg_const]
      show (G.q.p (x, y) : ℝ) * acceptProb (G.proj x y) (longCodeEval (σ.1 x))
          (longCodeEval (σ.2 y)) = (G.q.p (x, y) : ℝ)
      rw [hone, mul_one]
  rw [Finset.sum_congr rfl fun xy _ => hterm xy]
  exact sum_q_eq_one G

/-- The honest proof for `2PP(u)`: the long codes of the coordinatewise honest strategy read off a
satisfying assignment. -/
def honestProof {Var : Type*} [Fintype Var] [DecidableEq Var] (φ : CNF3 Var)
    [NeZero φ.numClauses] (τ : Var → Bool) (u : ℕ) :
    PCP.Hastad.InnerProof (twoPP φ u) :=
  PCP.Hastad.InnerProof.dictator (twoPP φ u)
    (Games.ProjectionGame.coordinatewiseStrategy (honestStrategy φ τ) u)

/-- **The honest proof is a legal proof**: both table families are folded, and the right-hand ones
are conditioned upon `φ_W`, the two hypotheses `basicTest_sound` imposes.  So those hypotheses are
satisfiable. -/
theorem honestProof_folded_conditioned {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] {τ : Var → Bool} (hτ : φ.SatBy τ) (u : ℕ) :
    (∀ x, BoolCube.Folded ((honestProof φ τ u).left x)) ∧
      (∀ y, BoolCube.Folded ((honestProof φ τ u).right y)) ∧
      (∀ y, Conditioned ((honestProof φ τ u).right y) (satAnswers φ y)) := by
  refine ⟨fun x => PCP.Hastad.InnerProof.dictator_left_folded _ _ x,
    fun y => PCP.Hastad.InnerProof.dictator_right_folded _ _ y, ?_⟩
  refine conditioned_dictator φ _ ?_
  intro y j
  exact hτ (y j)

/-- **Perfect completeness of the basic PCP.**  On a satisfiable formula the honest long-code proof
is accepted with probability exactly `1` — for every `u`, and with no error term.

The support of the question distribution is what makes this work: the verifier only ever asks `P₂`
about a variable that occurs in the clause it asks `P₁` about (`twoPP_q_eq_zero`), and there
`Clause3.posOf_var` and `Clause3.repair_of_satBy` make the projection read exactly the value `τ`
gives that variable. -/
theorem outerAcceptProb_honest_eq_one {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] {τ : Var → Bool} (hτ : φ.SatBy τ) (u : ℕ) :
    outerAcceptProb (twoPP φ u) (honestProof φ τ u) = 1 := by
  refine outerAcceptProb_dictator_eq_one (twoPP φ u) _ ?_
  intro x y hq
  have hsupp : ∀ j, ∃ i, (φ.clause (y j)).var i = x j := by
    by_contra hcon
    exact hq (twoPP_q_eq_zero φ u hcon)
  funext j
  show τ (x j)
      = (φ.clause (y j)).repair (fun i => τ ((φ.clause (y j)).var i))
          ((φ.clause (y j)).posOf (x j))
  rw [Clause3.repair_of_satBy _ (hτ (y j))]
  exact congrArg τ ((φ.clause (y j)).var_posOf (hsupp j)).symm

/-- **The basic PCP of §3 is a gap test: perfect completeness, soundness `1/2 + δ/2`.**

For every `c < 1` and every `δ > 0` there is a repetition count `u₀` such that for all `u ≥ u₀`:

* if `φ` is satisfiable, the honest long-code proof (which is folded and conditioned, so it meets
  the hypotheses of the second item) is accepted with probability `1`;
* if `φ` is at most `c`-satisfiable, every folded and conditioned proof is accepted with
  probability at most `(1 + δ)/2`.

The verifier reads three bits. -/
theorem basicTest_gap {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u : ℕ), u₀ ≤ u →
      (∀ τ : Var → Bool, φ.SatBy τ →
          (∀ x, BoolCube.Folded ((honestProof φ τ u).left x)) ∧
          (∀ y, BoolCube.Folded ((honestProof φ τ u).right y)) ∧
          (∀ y, Conditioned ((honestProof φ τ u).right y) (satAnswers φ y)) ∧
          outerAcceptProb (twoPP φ u) (honestProof φ τ u) = 1) ∧
      ((∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
        ∀ P : PCP.Hastad.InnerProof (twoPP φ u),
          (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
          (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
          outerAcceptProb (twoPP φ u) P ≤ (1 + δ) / 2) := by
  obtain ⟨u₀, hu₀⟩ := basicTest_sound hc0 hc1 hδ0
  refine ⟨u₀, ?_⟩
  intro Var hFin hDec φ hNZ u hu
  refine ⟨fun τ hτ => ?_, fun hsat P hleft hright hcond => hu₀ Var hFin hDec φ hNZ u hu hsat P
    hleft hright hcond⟩
  obtain ⟨h1, h2, h3⟩ := honestProof_folded_conditioned φ hτ u
  exact ⟨h1, h2, h3, outerAcceptProb_honest_eq_one φ hτ u⟩

end

end Hardness.HastadKhot
