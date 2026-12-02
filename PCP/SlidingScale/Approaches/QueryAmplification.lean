import PCP.Repetition.Independent
import PCP.SlidingScale.Conjectures

/-!
# Query amplification: the naive `Θ(log 1/ε)`-query baseline

This file formalizes the elementary observation made in passing at the start of §2 of
Moshkovitz, *Sliding Scale Conjectures in PCP*:

> "It is easy to amplify existing PCP Theorems to achieve error `ε` using `Θ(log(1/ε))`
> queries, but then the number of queries is not a universal constant."

This is not the Sliding Scale Conjecture; it is the baseline the conjecture improves on, and
unlike the conjecture it is provable: independently repeating a verifier `t` times raises its
acceptance probability on unsatisfiable instances to the `t`-th power, so
`t = Θ(log(1/ε))` repetitions drive the soundness error below any target `ε`, at the cost of a
`t`-fold blow-up in the query count. Contrast `PCP.SlidingScale.SlidingScaleConjecture`, which
requires the query count to be a single constant independent of `ε`.

## Main definitions and results

* `PCP.QueryPCPVerifier.repeatIndependently`: the `t`-fold independent repetition of a
  query-bounded verifier, with query index `Fin (queryCount * t)` identified with
  `Fin queryCount × Fin t` by `finProdFinEquiv`. Its acceptance probability is the `t`-th power
  of the base one (`repeatIndependently_acceptanceProb`), by the finite product law
  `PCP.HitterSampler.independent_all_eventProb_eq_pow` (`PCP.Repetition.Independent`).
* `PCP.SlidingScale.repetitionCount`: the number of repetitions `⌈log(1/ε) / log(1/s)⌉` needed to
  drive soundness `s` down to error `ε`, with `pow_repetitionCount_le` (it suffices) and
  `repetitionCount_le` (it is `O(log(1/ε))`).
* `PCP.SlidingScale.VariableQueryPCPFamily`: a variant of `PCPVerifierFamily` whose query count
  may depend on the input size (and, through the target error function, on `ε`), whereas
  `PCP.SlidingScale.PCPVerifierFamily.queryCount` is a single constant. Naive amplification
  produces a family of this weaker kind, not a `PCPVerifierFamily`.
* `PCP.SlidingScale.exists_variableQuery_amplification`: a `PCPVerifierFamily` with constant
  soundness `s < 1` amplifies to every target error function `eps` with values in `(0,1)`, with
  query count `O(log(1/eps n))`.
* `PCP.SlidingScale.SlidingScaleQueryCountIsO1`: the Sliding Scale Conjecture, under a name that
  records its contrast with this baseline: the `Θ(log 1/ε)` query count should be `O(1)`.
-/

noncomputable section

namespace PCP.SlidingScale
section
section
open PCP.QueryPCPVerifier Probability

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ} [Fintype Rand]
variable (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)

/-! ## `t`-fold independent repetition -/

/--
The `t`-fold independent repetition of a query-bounded verifier: draw `t` independent copies of
the randomness, query all of `V`'s positions under each copy, and accept iff every copy accepts.

The proof format and the predicate `validProof` are unchanged; the query count becomes
`queryCount * t` and the randomness type becomes `Fin t → Rand`, with the query index
`Fin (queryCount * t)` identified with `Fin queryCount × Fin t` by `finProdFinEquiv`.
-/
def _root_.PCP.QueryPCPVerifier.repeatIndependently (t : ℕ) :
    QueryPCPVerifier Stmt proofSize answerBits (queryCount * t) (Fin t → Rand) where
  query := fun φ ω k =>
    V.query φ (ω (finProdFinEquiv.symm k).2) (finProdFinEquiv.symm k).1
  acceptLocal := fun φ ω ans =>
    ∀ j : Fin t, V.acceptLocal φ (ω j) (fun i : Fin queryCount => ans (finProdFinEquiv (i, j)))
  validProof := V.validProof

/-- Repetition does not change the `validProof` predicate: the proof table
(`QueryProof proofSize answerBits`) is the same, as in the column's baseline, where only the
verifier, not the proof format, changes under amplification. -/
@[simp] theorem _root_.PCP.QueryPCPVerifier.repeatIndependently_validProof (t : ℕ)
    (φ : Stmt) (π : QueryProof proofSize answerBits) :
    (V.repeatIndependently t).validProof φ π = V.validProof φ π := rfl

/-- Since `validProof` is unchanged, so is the set of statements with a valid proof. -/
theorem _root_.PCP.QueryPCPVerifier.repeatIndependently_hasValidProof (t : ℕ) (φ : Stmt) :
    (V.repeatIndependently t).HasValidProof φ ↔ V.HasValidProof φ :=
  Iff.rfl

/-- The repeated verifier's local view at the position `finProdFinEquiv (i, j)` agrees with the
`j`-th copy's local view at `i`. This is the reindexing computation behind
`repeatIndependently_accepts_iff`. -/
theorem _root_.PCP.QueryPCPVerifier.repeatIndependently_localView (t : ℕ)
    (φ : Stmt) (π : QueryProof proofSize answerBits) (ω : Fin t → Rand) (j : Fin t) :
    (fun i : Fin queryCount =>
        (V.repeatIndependently t).localView φ π ω (finProdFinEquiv (i, j)))
      = V.localView φ π (ω j) := by
  funext i
  show π ((V.repeatIndependently t).query φ ω (finProdFinEquiv (i, j))) = π (V.query φ (ω j) i)
  congr 1
  show V.query φ (ω (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = V.query φ (ω j) i
  rw [Equiv.symm_apply_apply]

/-- The repeated verifier accepts iff every one of the `t` independent copies accepts. -/
theorem _root_.PCP.QueryPCPVerifier.repeatIndependently_accepts_iff (t : ℕ)
    (φ : Stmt) (π : QueryProof proofSize answerBits) (ω : Fin t → Rand) :
    (V.repeatIndependently t).accepts φ π ω ↔ ∀ j : Fin t, V.accepts φ π (ω j) := by
  show (∀ j : Fin t, V.acceptLocal φ (ω j)
      (fun i : Fin queryCount =>
        (V.repeatIndependently t).localView φ π ω (finProdFinEquiv (i, j))))
      ↔ ∀ j : Fin t, V.accepts φ π (ω j)
  refine forall_congr' fun j => ?_
  rw [repeatIndependently_localView V t φ π ω j]
  rfl

/-! ## The exact product law for acceptance probability -/

/--
The repeated verifier's acceptance probability on a fixed proof is the `t`-th power of the base
acceptance probability. This follows from the finite product law
`PCP.HitterSampler.independent_all_eventProb_eq_pow`.
-/
theorem _root_.PCP.QueryPCPVerifier.repeatIndependently_acceptanceProb (t : ℕ)
    (φ : Stmt) (π : QueryProof proofSize answerBits) :
    (V.repeatIndependently t).acceptanceProb φ π = (V.acceptanceProb φ π) ^ t := by
  have hEq : (fun ω : Fin t → Rand => (V.repeatIndependently t).accepts φ π ω)
      = fun ω : Fin t → Rand => ∀ j : Fin t, V.accepts φ π (ω j) :=
    funext fun ω => propext (repeatIndependently_accepts_iff V t φ π ω)
  show eventProb (fun ω : Fin t → Rand => (V.repeatIndependently t).accepts φ π ω) = _
  rw [hEq, HitterSampler.independent_all_eventProb_eq_pow]
  rfl

/-- Perfect completeness is preserved by independent repetition. -/
theorem _root_.PCP.QueryPCPVerifier.repeatIndependently_completenessOne (t : ℕ) (hV : V.CompletenessOne) :
    (V.repeatIndependently t).CompletenessOne := by
  intro φ hvalid
  obtain ⟨π, hπ⟩ := hV φ hvalid
  exact ⟨π, fun ω => (repeatIndependently_accepts_iff V t φ π ω).2 fun j => hπ (ω j)⟩

/-- Soundness `s` becomes soundness `s ^ t` after `t`-fold independent repetition. -/
theorem _root_.PCP.QueryPCPVerifier.repeatIndependently_soundness (t : ℕ) {s : ℝ} (hV : V.Soundness s) :
    (V.repeatIndependently t).Soundness (s ^ t) := by
  intro φ hno π
  have hle : V.acceptanceProb φ π ≤ s := hV φ hno π
  rw [repeatIndependently_acceptanceProb]
  exact pow_le_pow_left₀ (eventProb_nonneg _) hle t

/-! ## Randomness-cardinality accounting -/

/-- The randomness space of the repeated verifier has cardinality `(Fintype.card Rand) ^ t`
(`r ↦ t · r` random bits). -/
theorem _root_.PCP.QueryPCPVerifier.card_repeatIndependently_rand (t : ℕ) :
    Fintype.card (Fin t → Rand) = Fintype.card Rand ^ t := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- The `log₂` consequence of `card_repeatIndependently_rand`: repetition multiplies the number
of random bits used by exactly `t`. -/
theorem _root_.PCP.QueryPCPVerifier.log_card_repeatIndependently_rand (t : ℕ) :
    Real.log ((Fintype.card (Fin t → Rand) : ℝ)) / Real.log 2
      = (t : ℝ) * (Real.log ((Fintype.card Rand : ℝ)) / Real.log 2) := by
  rw [card_repeatIndependently_rand]
  push_cast
  rw [Real.log_pow]
  ring

end
end
end PCP.SlidingScale

namespace PCP.SlidingScale

open Probability Probability

/-! ## The `Θ(log 1/ε)` repetition count -/

/-- Some finite number of repetitions drives soundness `s < 1` below any target error `ε > 0`.
This follows from `exists_pow_lt_of_lt_one`; it is the fact the column calls "easy". -/
theorem exists_repetition_count {s ε : ℝ} (hs1 : s < 1) (hε : 0 < ε) :
    ∃ t : ℕ, s ^ t ≤ ε :=
  (exists_pow_lt_of_lt_one hε hs1).imp fun _ ht => ht.le

/-- For `x ∈ (0,1)`, `log(1/x) > 0`. -/
theorem log_one_div_pos_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.log (1 / x) := by
  rw [one_div, Real.log_inv]
  have hlt : Real.log x < 0 := Real.log_neg hx0 hx1
  linarith

/-- The number `⌈log(1/ε) / log(1/s)⌉` of independent repetitions of a soundness-`s` verifier that
drives the error down to `ε`, as in the column's baseline. -/
noncomputable def repetitionCount (s ε : ℝ) : ℕ :=
  ⌈Real.log (1 / ε) / Real.log (1 / s)⌉₊

/-- For `0 < s < 1`, `log (1/ε) ≤ repetitionCount s ε * log (1/s)`. -/
theorem repetitionCount_mul_log_ge {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.log (1 / ε) ≤ (repetitionCount s ε : ℝ) * Real.log (1 / s) := by
  have hlogs_pos : 0 < Real.log (1 / s) := log_one_div_pos_of_lt_one hs0 hs1
  have hc_le : Real.log (1 / ε) / Real.log (1 / s) ≤ (repetitionCount s ε : ℝ) :=
    Nat.le_ceil _
  have := mul_le_mul_of_nonneg_right hc_le hlogs_pos.le
  rwa [div_mul_cancel₀ _ hlogs_pos.ne'] at this

/-- For `0 < s < 1` and `ε > 0`, `repetitionCount s ε` repetitions of a soundness-`s` verifier
achieve soundness at most `ε`: `s ^ repetitionCount s ε ≤ ε`. -/
theorem pow_repetitionCount_le {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε) :
    s ^ repetitionCount s ε ≤ ε := by
  have hc_le2 := repetitionCount_mul_log_ge (ε := ε) hs0 hs1
  have hlogs_eq : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
  have hloge_eq : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  rw [hlogs_eq, hloge_eq, mul_neg] at hc_le2
  have hgoal_log : (repetitionCount s ε : ℝ) * Real.log s ≤ Real.log ε := by linarith
  have hlog_pow : Real.log (s ^ repetitionCount s ε) ≤ Real.log ε := by
    rw [Real.log_pow]; exact hgoal_log
  exact (Real.log_le_log_iff (pow_pos hs0 _) hε0).1 hlog_pow

/-- **`t = O(log(1/ε))`.** For `0 < s < 1` and `0 < ε < 1`, `repetitionCount s ε` is at most
`log(1/ε) / log(1/s) + 1`, which is `O(log(1/ε))` (with a constant depending only on `s`) once
`ε` is bounded away from `1`. This is the `Θ(log(1/ε))` query bound the column asserts. -/
theorem repetitionCount_le {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (repetitionCount s ε : ℝ) ≤ Real.log (1 / ε) / Real.log (1 / s) + 1 := by
  have hloge_pos := log_one_div_pos_of_lt_one hε0 hε1
  have hlogs_pos := log_one_div_pos_of_lt_one hs0 hs1
  have hc_nonneg : 0 ≤ Real.log (1 / ε) / Real.log (1 / s) := div_nonneg hloge_pos.le hlogs_pos.le
  exact (Nat.ceil_lt_add_one hc_nonneg).le

/-! ## Verifier families with a variable query count -/

/--
A family of query-bounded PCP verifiers for a sized promise problem, with error `eps n` at
input size `n`, whose query count `queryCount n` is a function of the input size rather than
a single universal constant, unlike `PCP.SlidingScale.PCPVerifierFamily.queryCount`.

Independent repetition (`VariableQueryPCPFamily.ofRepetition`) produces a family of this kind,
with `queryCount n = Θ(log(1/eps n))`. Turning it into a `PCPVerifierFamily` would require a
constant query count, which is what the Sliding Scale Conjecture asks for.
-/
structure VariableQueryPCPFamily (P : SizedPromiseProblem) (eps : ℕ → ℝ) where
  /-- The number of queries, allowed to depend on the input size (unlike
  `PCPVerifierFamily.queryCount`, a single constant). -/
  queryCount : ℕ → ℕ
  /-- `log₂` of the alphabet size at each input size. -/
  answerBits : ℕ → ℕ
  /-- The proof length for each instance. -/
  proofSize : ∀ {n : ℕ}, P.Inst n → ℕ
  /-- The randomness space for each instance. -/
  Rand : ∀ {n : ℕ}, P.Inst n → Type
  /-- Randomness spaces are finite. -/
  randFintype : ∀ {n : ℕ} (x : P.Inst n), Fintype (Rand x)
  /-- Randomness spaces are nonempty, so that acceptance probabilities are meaningful. -/
  randNonempty : ∀ {n : ℕ} (x : P.Inst n), Nonempty (Rand x)
  /-- The verifier for each instance. -/
  verifier : ∀ {n : ℕ} (x : P.Inst n),
    @QueryPCPVerifier Unit (proofSize x) (answerBits n) (queryCount n) (Rand x) (randFintype x)
  /-- **Completeness.** A YES instance has a proof the verifier always accepts. -/
  completeness : ∀ {n : ℕ} (x : P.Inst n), P.Yes x →
    ∃ π : QueryProof (proofSize x) (answerBits n),
      ∀ R : Rand x,
        @QueryPCPVerifier.accepts Unit (Rand x) (proofSize x) (answerBits n) (queryCount n)
          (randFintype x) (verifier x) () π R
  /-- **Soundness.** On a NO instance every proof is accepted with probability at most
  `eps n`. -/
  soundness : ∀ {n : ℕ} (x : P.Inst n), P.No x →
    ∀ π : QueryProof (proofSize x) (answerBits n),
      @QueryPCPVerifier.acceptanceProb Unit (Rand x) (proofSize x) (answerBits n)
        (queryCount n) (randFintype x) (verifier x) () π ≤ eps n

/-- Every `PCPVerifierFamily` is a `VariableQueryPCPFamily` whose `queryCount` function is
constant. -/
def PCPVerifierFamily.toVariableQuery {P : SizedPromiseProblem} {eps : ℕ → ℝ}
    (F : PCPVerifierFamily P eps) : VariableQueryPCPFamily P eps where
  queryCount := fun _ => F.queryCount
  answerBits := F.answerBits
  proofSize := F.proofSize
  Rand := F.Rand
  randFintype := F.randFintype
  randNonempty := F.randNonempty
  verifier := F.verifier
  completeness := F.completeness
  soundness := F.soundness

/-- The `queryCount` function of `PCPVerifierFamily.toVariableQuery` is constantly the original
family's query count. -/
@[simp] theorem PCPVerifierFamily.toVariableQuery_queryCount
    {P : SizedPromiseProblem} {eps : ℕ → ℝ} (F : PCPVerifierFamily P eps) (n : ℕ) :
    F.toVariableQuery.queryCount n = F.queryCount := rfl

/-! ## The amplification theorem -/

/--
Independent repetition turns a `PCPVerifierFamily` with constant soundness `0 < s < 1` into a
`VariableQueryPCPFamily` achieving any target error function `eps > 0`, with query count
`F.queryCount * repetitionCount s (eps n)`, which is `Θ(log(1/eps n))`. This is the column's
baseline: amplifying to error `eps` is easy, but only with a non-constant query count.
-/
def VariableQueryPCPFamily.ofRepetition {P : SizedPromiseProblem} {s : ℝ}
    (F : PCPVerifierFamily P (fun _ => s)) (hs0 : 0 < s) (hs1 : s < 1)
    (eps : ℕ → ℝ) (heps0 : ∀ n, 0 < eps n) :
    VariableQueryPCPFamily P eps where
  queryCount := fun n => F.queryCount * repetitionCount s (eps n)
  answerBits := F.answerBits
  proofSize := F.proofSize
  Rand := fun {n} x => Fin (repetitionCount s (eps n)) → F.Rand x
  randFintype := fun {n} x =>
    @Pi.instFintype (Fin (repetitionCount s (eps n))) (fun _ => F.Rand x) inferInstance
      inferInstance (fun _ => F.randFintype x)
  randNonempty := fun {n} x => ⟨fun _ => (F.randNonempty x).some⟩
  verifier := fun {n} x =>
    @QueryPCPVerifier.repeatIndependently Unit (F.Rand x) (F.proofSize x) (F.answerBits n)
      F.queryCount (F.randFintype x) (F.verifier x) (repetitionCount s (eps n))
  completeness := fun {n} x hx => by
    obtain ⟨π, hπ⟩ := F.completeness x hx
    refine ⟨π, fun ω => ?_⟩
    exact (@QueryPCPVerifier.repeatIndependently_accepts_iff Unit (F.Rand x) (F.proofSize x)
      (F.answerBits n) F.queryCount (F.randFintype x) (F.verifier x)
      (repetitionCount s (eps n)) () π ω).2 fun j => hπ (ω j)
  soundness := fun {n} x hx π => by
    have hbase :
        @QueryPCPVerifier.acceptanceProb Unit (F.Rand x) (F.proofSize x) (F.answerBits n)
          F.queryCount (F.randFintype x) (F.verifier x) () π ≤ s :=
      F.soundness x hx π
    have hpow := @QueryPCPVerifier.repeatIndependently_acceptanceProb Unit (F.Rand x)
      (F.proofSize x) (F.answerBits n) F.queryCount (F.randFintype x) (F.verifier x)
      (repetitionCount s (eps n)) () π
    have hnonneg :
        (0 : ℝ) ≤
          @QueryPCPVerifier.acceptanceProb Unit (F.Rand x) (F.proofSize x) (F.answerBits n)
            F.queryCount (F.randFintype x) (F.verifier x) () π :=
      @eventProb_nonneg (F.Rand x) (F.randFintype x) _
    rw [hpow]
    calc
      (@QueryPCPVerifier.acceptanceProb Unit (F.Rand x) (F.proofSize x) (F.answerBits n)
          F.queryCount (F.randFintype x) (F.verifier x) () π) ^ repetitionCount s (eps n)
          ≤ s ^ repetitionCount s (eps n) := pow_le_pow_left₀ hnonneg hbase _
      _ ≤ eps n := pow_repetitionCount_le hs0 hs1 (heps0 n)

/-- **The amplification theorem.** A `PCPVerifierFamily` with constant soundness `0 < s < 1`
amplifies to every error function `eps` with values in `(0,1)`: there is a
`VariableQueryPCPFamily` with error `eps` and query count at most
`F.queryCount * (log(1/eps n) / log(1/s) + 1)` at size `n`. -/
theorem exists_variableQuery_amplification {P : SizedPromiseProblem} {s : ℝ}
    (F : PCPVerifierFamily P (fun _ => s)) (hs0 : 0 < s) (hs1 : s < 1)
    (eps : ℕ → ℝ) (heps0 : ∀ n, 0 < eps n) (heps1 : ∀ n, eps n < 1) :
    ∃ G : VariableQueryPCPFamily P eps,
      ∀ n, (G.queryCount n : ℝ) ≤
        (F.queryCount : ℝ) * (Real.log (1 / eps n) / Real.log (1 / s) + 1) := by
  refine ⟨VariableQueryPCPFamily.ofRepetition F hs0 hs1 eps heps0, fun n => ?_⟩
  have hq : (VariableQueryPCPFamily.ofRepetition F hs0 hs1 eps heps0).queryCount n
      = F.queryCount * repetitionCount s (eps n) := rfl
  rw [hq]
  push_cast
  exact mul_le_mul_of_nonneg_left (repetitionCount_le hs0 hs1 (heps0 n) (heps1 n))
    (Nat.cast_nonneg _)

/-! ## The closing contrast -/

/--
The Sliding Scale Conjecture for `P`, under a name recording its contrast with the baseline of
this file: `SlidingScaleQueryCountIsO1 P` is by definition `SlidingScaleConjecture P`, which asks
for the `Θ(log 1/ε)` query count of `VariableQueryPCPFamily.ofRepetition` to be replaced by a
single universal constant (a `PCPVerifierFamily`, satisfying `IsSlidingScaleShaped`).

Like `SlidingScaleConjecture`, it is an open conjecture, recorded as a `Prop` and neither proved
nor used here.
-/
def SlidingScaleQueryCountIsO1 (P : SizedPromiseProblem) : Prop :=
  SlidingScaleConjecture P

end PCP.SlidingScale
