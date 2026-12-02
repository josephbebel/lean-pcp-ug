import PCP.HarshaSudan.PCPClass

/-!
# Harsha–Sudan, Definition 3: the class `MIP_{c,s}[p,r,a]`

Definition 3 of Harsha–Sudan, *Small PCPs with low query complexity* (ECCC TR00-061):

> Definition 3 For integer `p`, and functions `r, a : ℤ⁺ → ℤ⁺`, an MIP verifier `V` is
> `(p,r,a)`-restricted if it interacts with `p` mutually-non-interacting provers
> `π₁, ..., π_p` in the following restricted manner. On input `x` of length `n`, `V` picks a
> random `r(n)`-bit string `R` and generates `p` queries `q₁, ..., q_p` and a circuit `C` of size
> at most `a(n)`. The verifier then issues query `q_i` to prover `π_i`. The provers respond with
> answers `a₁, ..., a_p` each of length at most `a(n)` and the verifier accepts `x` iff
> `C(a₁, ..., a_p) = 1`. Language `L` belongs to `MIP_{c,s}[p,r,a]` if there exists a
> `(p,r,a)`-restricted MIP verifier `V` such that on input `x`:
>
> Completeness If `x ∈ L` then there exist `π₁, ..., π_p` such that `V` accepts with probability
> at least `c`.
>
> Soundness If `x ∉ L` then for every `π₁, ..., π_p`, `V` accepts with probability less than `s`.

## Formalization choices

* **Bit-counted randomness.** As in `PCP.HarshaSudan.PCPClass`, "`r(n)`-bit string" is modeled by
  `PCP.HarshaSudan.RandTape r`.
* **Answers as bit strings.** "each of length at most `a(n)`" together with the paper's
  `𝒜 = {+1,-1}^a` answer alphabet convention (§4) is modeled
  by `Answer a := Fin a → Bool`, exactly `a`-bit answers (the completeness/soundness clauses only
  ever need the tight case; padding to a larger `a` is what `MIPMembership.mono` is for).
* **Provers are functions of the question alone.** Definition 3 calls the provers "mutually
  non-interacting": each `π_i` receives only its own query `q_i`, never the shared randomness or
  the other provers' queries/answers. `Provers` is accordingly typed `Fin p → Question → Answer a`
  — a strategy answers a question, not a `(Stmt, Rand, Fin p)` triple. This is what makes the
  trivial containment into `PCP` (`mip_subset_pcp`, module `PCP.HarshaSudan.TrivialContainment`)
  work: the PCP proof table is indexed by
  `(prover, question)` pairs, one table entry per pair, and re-deriving that same table entry from
  two random strings that happen to produce the same question for that prover is only consistent
  because the prover's answer cannot depend on which random string produced the question.
* **`Bool`-valued acceptance.** `accept` returns `Bool`, not `Prop`, matching the paper's own
  `C(a₁,...,a_p) = 1` phrasing (`accept` computes the literal Boolean answer of the paper's
  circuit `C`; `accepts` below turns that into the `Prop` used to build `eventProb`).
* **`[Fintype Question]`.** Definition 3's text does not itself require a finite question space.
  It is added here as a hypothesis of `MIPVerifier` (the same way `PCP.QueryPCPVerifier`
  already requires `[Fintype Rand]`) because `mip_subset_pcp` needs it to lay the `p` provers'
  truth tables out as one finite PCP proof table.
* **The circuit-size clause is separate.** Definition 3 bounds both the *answer length* and the
  *verification circuit's size* by the same function `a(n)`; `MIPVerifier` and `MIPMembership`
  capture only the former (`Answer a`), so `MIPMembership` is weaker than the paper's
  Definition 3 and `mip_subset_pcp` applies to this broader class of verifiers. The circuit-size
  clause is the separate predicate `MIPVerifier.DecisionSizeLE`, and the class with it is
  `MIPMembershipCS` (module `PCP.HarshaSudan.CircuitSize`).

## A note on multi-prover structures in this library

`PCP.BSVW03.ProverOneRound` (module `PCP.BSVW03.ShortPCP`) is a second, independent `p`-prover,
one-round MIP structure in this library, used for Ben-Sasson–Sudan–Vadhan–Wigderson's citation of
this Harsha–Sudan MIP. The two differ: `ProverOneRound.decide` is `Prop`-valued while
`MIPVerifier.accept` here is `Bool`-valued (to match Definition 3's
`C(a₁,...,a_p) = 1` circuit-output phrasing), and `ProverOneRound` takes an arbitrary randomness
type and answer type, where `MIPVerifier` uses `RandTape r` and `a`-bit answers.
-/

namespace PCP.HarshaSudan
section

open Probability Probability

noncomputable section

/-- The paper's answer alphabet `𝒜` (Definition 3), represented as `a`-bit
strings. -/
abbrev Answer (a : ℕ) : Type := Fin a → Bool

/-- A `p`-prover, one-round MIP verifier (Definition 3): on a random
`r`-bit string `R`, the verifier derives one `Question` per prover and a Boolean decision from
the `p` returned `a`-bit answers. See the module docstring for the `[Fintype Question]` and
missing circuit-size-clause choices. -/
structure MIPVerifier (p : ℕ) (Stmt Question : Type*) [Fintype Question] (r a : ℕ) where
  /-- Prover `i`'s question under statement `φ` and randomness `R`. -/
  query : Stmt → RandTape r → Fin p → Question
  /-- The verifier's Boolean decision given the statement, randomness, and every prover's
  `a`-bit answer (the paper's circuit `C`). -/
  accept : Stmt → RandTape r → (Fin p → Answer a) → Bool

namespace MIPVerifier

variable {p : ℕ} {Stmt Question : Type*} [Fintype Question] {r a : ℕ}

/-- A prover strategy profile: each prover answers using only its own question (never the shared
randomness or the other provers' questions), matching Definition 3's "mutually non-interacting"
provers. -/
abbrev Provers (p : ℕ) (Question : Type*) (a : ℕ) := Fin p → Question → Answer a

/-- Whether a fixed strategy profile makes the verifier accept on a given random string. -/
def accepts (V : MIPVerifier p Stmt Question r a) (φ : Stmt) (strat : Provers p Question a)
    (R : RandTape r) : Prop :=
  V.accept φ R (fun i => strat i (V.query φ R i)) = true

/-- Acceptance probability of a fixed strategy profile. -/
def acceptanceProb (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat : Provers p Question a) : ℝ :=
  eventProb fun R : RandTape r => V.accepts φ strat R

/-- Completeness: valid statements admit a strategy profile accepted with probability at least
`c` (Definition 3). -/
def CompletenessAtLeast (V : MIPVerifier p Stmt Question r a) (c : ℝ) (L : Stmt → Prop) : Prop :=
  ∀ φ, L φ → ∃ strat : Provers p Question a, c ≤ V.acceptanceProb φ strat

/-- Soundness: invalid statements are accepted by every strategy profile with probability
strictly less than `s` (Definition 3, same strict convention as `PCP.HarshaSudan.SoundnessBelow`).
-/
def SoundnessBelow (V : MIPVerifier p Stmt Question r a) (s : ℝ) (L : Stmt → Prop) : Prop :=
  ∀ φ, ¬ L φ → ∀ strat : Provers p Question a, V.acceptanceProb φ strat < s

end MIPVerifier

/-- A language family `L n : Stmt n → Prop` belongs to `MIP_{c,s}[p,r,a]` (Definition 3): for
every `n` there is a finite-question, `(p, r n, a n)`-restricted MIP verifier witnessing
completeness `c` and soundness `s` against `L n`. -/
structure MIPMembership (p : ℕ) (Stmt : ℕ → Type) (L : ∀ n, Stmt n → Prop) (c s : ℝ)
    (r a : ℕ → ℕ) where
  /-- The (finite) question space used at input size `n`. -/
  Question : ℕ → Type*
  [questionFintype : ∀ n, Fintype (Question n)]
  /-- The `(p, r n, a n)`-restricted verifier at input size `n`. -/
  verifier : ∀ n, MIPVerifier p (Stmt n) (Question n) (r n) (a n)
  /-- Completeness at threshold `c`. -/
  completeness : ∀ n, (verifier n).CompletenessAtLeast c (L n)
  /-- Strict soundness below threshold `s`. -/
  soundness : ∀ n, (verifier n).SoundnessBelow s (L n)

attribute [instance] MIPMembership.questionFintype

namespace MIPVerifier

/-! ## Padding machinery for `MIPMembership.mono`

Just as `PCP.QueryPCPVerifier.padRandTape`/`padQueryCount` (module `PCP.HarshaSudan.PCPClass`) run
an `(r,q)`-restricted PCP verifier with more randomness or queries without changing its
acceptance behaviour, a `(p,r,a)`-restricted MIP verifier can be run with more random bits and
longer answers: extra random bits are sampled and ignored, and every answer is truncated back to
its first `a` bits before being handed to the original `accept`. -/

variable {p : ℕ} {Stmt Question : Type*} [Fintype Question] {r r' a a' : ℕ}

/-- Run an MIP verifier with an `r'`-bit tape (`r ≤ r'`) by feeding it only the first `r` bits and
ignoring the rest. -/
def padRand (h : r ≤ r') (V : MIPVerifier p Stmt Question r a) :
    MIPVerifier p Stmt Question r' a where
  query := fun φ R i => V.query φ (fun j => R (Fin.castLE h j)) i
  accept := fun φ R answers => V.accept φ (fun j => R (Fin.castLE h j)) answers

theorem padRand_accepts (h : r ≤ r') (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat : Provers p Question a) (R : RandTape r') :
    (V.padRand h).accepts φ strat R = V.accepts φ strat (fun j => R (Fin.castLE h j)) := rfl

theorem padRand_acceptanceProb (h : r ≤ r') (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat : Provers p Question a) :
    (V.padRand h).acceptanceProb φ strat = V.acceptanceProb φ strat := by
  unfold acceptanceProb
  simp only [padRand_accepts]
  exact eventProb_restrict_randTape h (fun R => V.accepts φ strat R)

/-- Truncate an `a'`-bit strategy profile down to its first `a` bits (`a ≤ a'`). -/
def truncStrat (h : a ≤ a') (strat' : Provers p Question a') : Provers p Question a :=
  fun i q j => strat' i q (Fin.castLE h j)

/-- Extend an `a`-bit strategy profile up to `a'` bits (`a ≤ a'`) by padding with `false`. -/
def extendStrat (_h : a ≤ a') (strat : Provers p Question a) : Provers p Question a' :=
  fun i q j => if hj : (j : ℕ) < a then strat i q ⟨j, hj⟩ else false

omit [Fintype Question] in
theorem truncStrat_extendStrat (h : a ≤ a') (strat : Provers p Question a) :
    truncStrat h (extendStrat h strat) = strat := by
  funext i q j
  simp [truncStrat, extendStrat, j.isLt]

/-- Truncate an `a'`-bit answer vector down to its first `a` bits (`a ≤ a'`). -/
def truncAnswers (h : a ≤ a') (answers' : Fin p → Answer a') : Fin p → Answer a :=
  fun i j => answers' i (Fin.castLE h j)

/-- Run an MIP verifier with `a'`-bit answers (`a ≤ a'`) by truncating every answer back to its
first `a` bits before consulting the original `accept`. -/
def padAnswer (h : a ≤ a') (V : MIPVerifier p Stmt Question r a) :
    MIPVerifier p Stmt Question r a' where
  query := V.query
  accept := fun φ R answers' => V.accept φ R (truncAnswers h answers')

theorem padAnswer_accepts (h : a ≤ a') (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat' : Provers p Question a') (R : RandTape r) :
    (V.padAnswer h).accepts φ strat' R = V.accepts φ (truncStrat h strat') R := rfl

theorem padAnswer_acceptanceProb (h : a ≤ a') (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat' : Provers p Question a') :
    (V.padAnswer h).acceptanceProb φ strat' = V.acceptanceProb φ (truncStrat h strat') := by
  unfold acceptanceProb
  apply congrArg eventProb
  funext R
  exact propext (by rw [padAnswer_accepts h V φ strat' R])

end MIPVerifier

namespace MIPMembership

open PCP.HarshaSudan.MIPVerifier Probability

variable {p : ℕ} {Stmt : ℕ → Type} {L : ∀ n, Stmt n → Prop} {c s c' s' : ℝ} {r a r' a' : ℕ → ℕ}

/-- `MIPMembership` is monotone: a weaker completeness threshold, a weaker (larger) soundness
threshold, and larger randomness and answer-length bounds only make membership easier. -/
def mono (M : MIPMembership p Stmt L c s r a) (hc : c' ≤ c) (hs : s ≤ s')
    (hr : ∀ n, r n ≤ r' n) (ha : ∀ n, a n ≤ a' n) :
    MIPMembership p Stmt L c' s' r' a' where
  Question := M.Question
  questionFintype := M.questionFintype
  verifier := fun n => ((M.verifier n).padRand (hr n)).padAnswer (ha n)
  completeness := fun n φ hφ => by
    obtain ⟨strat, hstrat⟩ := M.completeness n φ hφ
    refine ⟨extendStrat (ha n) strat, ?_⟩
    rw [padAnswer_acceptanceProb, truncStrat_extendStrat, padRand_acceptanceProb]
    exact hc.trans hstrat
  soundness := fun n φ hφ strat' => by
    rw [padAnswer_acceptanceProb, padRand_acceptanceProb]
    exact lt_of_lt_of_le (M.soundness n φ hφ _) hs

end MIPMembership

/-! ## Splicing an eventually-defined verifier family into an `MIPMembership`

`MIPMembership` demands a verifier at *every* input length, while an asymptotic construction
(`PCP.HarshaSudan.lemma4`) only produces one once `n` is large enough for its parameter schedule
to be satisfiable.  Below that threshold the language `L n` is a fixed predicate on a fixed type,
so the verifier that *decides* it has completeness `1` and soundness `0`; splicing the two gives
the required total family.  This is the standard "for sufficiently large `n`" reading of the proof
of Lemma 4: the small-`n` verifier ignores its random bits and its answers, so it fits any
randomness and answer-length bounds. -/

namespace MIPVerifier

variable {p : ℕ} {Stmt Question Question' : Type*} [Fintype Question] [Fintype Question']
  {r a : ℕ}

/-- Relabel a verifier's question space along an equivalence.  The decision circuit is untouched;
only the queries are transported. -/
def transportQuestion (e : Question ≃ Question') (V : MIPVerifier p Stmt Question r a) :
    MIPVerifier p Stmt Question' r a where
  query := fun φ R i => e (V.query φ R i)
  accept := V.accept

theorem transportQuestion_acceptanceProb (e : Question ≃ Question')
    (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat : Provers p Question' a) :
    (V.transportQuestion e).acceptanceProb φ strat =
      V.acceptanceProb φ (fun i q => strat i (e q)) := rfl

theorem transportQuestion_completenessAtLeast (e : Question ≃ Question')
    (V : MIPVerifier p Stmt Question r a) {c : ℝ} {L : Stmt → Prop}
    (h : V.CompletenessAtLeast c L) : (V.transportQuestion e).CompletenessAtLeast c L := by
  intro φ hφ
  obtain ⟨strat, hstrat⟩ := h φ hφ
  refine ⟨fun i q => strat i (e.symm q), ?_⟩
  rw [transportQuestion_acceptanceProb]
  simpa using hstrat

theorem transportQuestion_soundnessBelow (e : Question ≃ Question')
    (V : MIPVerifier p Stmt Question r a) {s : ℝ} {L : Stmt → Prop}
    (h : V.SoundnessBelow s L) : (V.transportQuestion e).SoundnessBelow s L := by
  intro φ hφ strat
  rw [transportQuestion_acceptanceProb]
  exact h φ hφ _

/-- The exact decision verifier: it ignores its random bits, asks a single dummy question, ignores
every answer, and runs the supplied decision procedure. Completeness `1`, soundness `0`. -/
def exactVerifier (p : ℕ) (Stmt : Type*) (L : Stmt → Prop)
    [instDecide : DecidablePred L] (r a : ℕ) :
    MIPVerifier p Stmt PUnit r a where
  query := fun _ _ _ => PUnit.unit
  accept := fun φ _ _ => @decide (L φ) (instDecide φ)

theorem exactVerifier_completenessAtLeast (p : ℕ) (Stmt : Type*) (L : Stmt → Prop)
    [DecidablePred L] (r a : ℕ) :
    (exactVerifier p Stmt L r a).CompletenessAtLeast 1 L := by
  classical
  intro φ hφ
  refine ⟨fun _ _ _ => false, ?_⟩
  have : (exactVerifier p Stmt L r a).acceptanceProb φ (fun _ _ _ => false)
      = eventProb (fun _ : RandTape r => True) := by
    apply congrArg eventProb
    funext R
    exact propext ⟨fun _ => trivial, fun _ => by simpa [exactVerifier, accepts] using hφ⟩
  rw [this, eventProb_const]
  simp [propIndicator]

theorem exactVerifier_soundnessBelow (p : ℕ) (Stmt : Type*) (L : Stmt → Prop)
    [DecidablePred L] (r a : ℕ)
    {s : ℝ} (hs : 0 < s) : (exactVerifier p Stmt L r a).SoundnessBelow s L := by
  classical
  intro φ hφ strat
  have : (exactVerifier p Stmt L r a).acceptanceProb φ strat
      = eventProb (fun _ : RandTape r => False) := by
    apply congrArg eventProb
    funext R
    exact propext ⟨fun h => hφ (by simpa [exactVerifier, accepts] using h), fun h => h.elim⟩
  rw [this, eventProb_false]
  exact hs

end MIPVerifier

/-- The question space of the spliced family: the given one above the threshold, a point below. -/
def spliceQuestion.{u} (N : ℕ) (Q : ∀ n, N ≤ n → Type u) (n : ℕ) : Type u :=
  if h : N ≤ n then Q n h else PUnit

/-- Above the threshold the spliced question space *is* the given one. -/
def spliceQuestionEquiv.{u} {N : ℕ} {Q : ∀ n, N ≤ n → Type u} {n : ℕ} (h : N ≤ n) :
    Q n h ≃ spliceQuestion N Q n :=
  Equiv.cast (by simp only [spliceQuestion, dite_eq_left h])

/-- Below the threshold the spliced question space is a point. -/
def spliceQuestionEquivSmall.{u} {N : ℕ} {Q : ∀ n, N ≤ n → Type u} {n : ℕ} (h : ¬ N ≤ n) :
    PUnit ≃ spliceQuestion N Q n :=
  Equiv.cast (by simp only [spliceQuestion, dite_eq_right h])

instance spliceQuestionFintype.{u} (N : ℕ) (Q : ∀ n, N ≤ n → Type u)
    [inst : ∀ n h, Fintype (Q n h)] (n : ℕ) : Fintype (spliceQuestion N Q n) := by
  unfold spliceQuestion
  split
  · exact inst _ _
  · infer_instance

open scoped Classical in
/-- The spliced verifier at input length `n`. -/
def spliceVerifier.{u} {p : ℕ} {Stmt : ℕ → Type} (L : ∀ n, Stmt n → Prop)
    [instDecide : ∀ n, DecidablePred (L n)]
    {N : ℕ} {Q : ∀ n, N ≤ n → Type u} [∀ n h, Fintype (Q n h)] {r a : ℕ → ℕ}
    (V : ∀ n (h : N ≤ n), MIPVerifier p (Stmt n) (Q n h) (r n) (a n)) (n : ℕ) :
    MIPVerifier p (Stmt n) (spliceQuestion N Q n) (r n) (a n) :=
  if h : N ≤ n then (V n h).transportQuestion (spliceQuestionEquiv h)
  else (@MIPVerifier.exactVerifier p (Stmt n) (L n) (instDecide n) (r n) (a n)).transportQuestion
    (spliceQuestionEquivSmall h)

/-- **Splice.** A verifier family defined only for `n ≥ N`, with perfect completeness and
soundness below `s > 0` there, extends to a full `MIPMembership` with the same randomness and
answer lengths. -/
def MIPMembership.ofLarge.{u} {p : ℕ} {Stmt : ℕ → Type} (L : ∀ n, Stmt n → Prop)
    [instDecide : ∀ n, DecidablePred (L n)]
    {N : ℕ} {Q : ∀ n, N ≤ n → Type u} [∀ n h, Fintype (Q n h)] {r a : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (V : ∀ n (h : N ≤ n), MIPVerifier p (Stmt n) (Q n h) (r n) (a n))
    (hcomplete : ∀ n (h : N ≤ n), (V n h).CompletenessAtLeast 1 (L n))
    (hsound : ∀ n (h : N ≤ n), (V n h).SoundnessBelow s (L n)) :
    MIPMembership p Stmt L 1 s r a where
  Question := spliceQuestion N Q
  verifier := spliceVerifier L V
  completeness := fun n => by
    unfold spliceVerifier
    split
    · exact MIPVerifier.transportQuestion_completenessAtLeast _ _ (hcomplete n ‹_›)
    · exact MIPVerifier.transportQuestion_completenessAtLeast _ _
        (MIPVerifier.exactVerifier_completenessAtLeast p (Stmt n) (L n) (r n) (a n))
  soundness := fun n => by
    unfold spliceVerifier
    split
    · exact MIPVerifier.transportQuestion_soundnessBelow _ _ (hsound n ‹_›)
    · exact MIPVerifier.transportQuestion_soundnessBelow _ _
        (MIPVerifier.exactVerifier_soundnessBelow p (Stmt n) (L n) (r n) (a n) hs)

end

end
end PCP.HarshaSudan
